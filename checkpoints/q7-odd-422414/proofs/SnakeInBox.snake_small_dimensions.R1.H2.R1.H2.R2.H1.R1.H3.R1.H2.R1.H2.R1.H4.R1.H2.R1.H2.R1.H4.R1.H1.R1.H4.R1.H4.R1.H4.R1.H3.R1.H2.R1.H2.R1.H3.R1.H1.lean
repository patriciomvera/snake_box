import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2386730 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133056611369066) (lf 90119) (lf 90119)) (lf 7852171315) (lf 193520556802136) (lf 3424599)) (node (lf 43433863553039) (lf 1876169) (lf 68726792478765) (lf 9664380944)) (node (lf 120407060603019) (lf 114912858300615) (lf 9150688575524852891828) (lf 1335360)) (node (lf 15637749927) (lf 5839151175) (lf 3522841) (lf 704579))) (node (node (lf 2617368583) (lf 1466519) (lf 1876195) (lf 3309923)) (node (lf 7674638247921714299016) (lf 4899528713) (lf 8855504637150434525356) (lf 10201251864)) (node (lf 15100780697) (lf 53331750395921) (lf 8120901689) (lf 16241279011)) (node (lf 1417261) (lf 1794139) (lf 3260709) (lf 131955220676686))) (node (node (lf 9740205152083657170950) (lf 1414163272303001626) (lf 1908841) (lf 3408241)) (node (lf 14161436819) (lf 99740291233316286277107722) (lf 1990771) (lf 113260167282716)) (node (lf 10773348927599370633250) (lf 132506252353737) (lf 139104664527037) (lf 15704342574)) (node (lf 15906349229) (lf 53332555816989) (lf 3326259) (lf 15369715802))) (node (node (lf 13624254603) (lf 35738222010417) (lf 1925227) (lf 3219847)) (node (lf 10330573028832560988168) (lf 7315497035) (lf 133605831098546) (lf 13825064990)) (node (lf 15503532199) (lf 1744981) (lf 3514795) (lf 16241279034)) (node (lf 62126769446929) (lf 139103053766861) (lf 3178821) (lf 15436914790)))) (node (node (node (node (lf 9518817198302440800262) (lf 136355548954736) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094074901) (lf 15101296848) (lf 3473755)) (node (lf 43432789794823) (lf 125358554317000) (lf 110016824868412175078228012) (lf 15369109520)) (node (lf 51129237069837) (lf 114363102478478) (lf 991335) (lf 1335382)) (node (lf 15637749897) (lf 53332287348821) (lf 3391773) (lf 15704342595))) (node (node (lf 11208302727) (lf 35737953542169) (lf 1892455) (lf 3309929)) (node (lf 3422724115) (lf 5973286921) (lf 1657386792527921232) (lf 126454038577176)) (node (lf 15033663632) (lf 123709085573325) (lf 16712106216) (lf 16912449571)) (node (lf 7315234859) (lf 1558295504352788506) (lf 3211559) (lf 14630469718))) (node (node (lf 756688309946753158) (lf 35738222026805) (lf 108807456308923179341512744) (lf 3539313)) (node (lf 1237015) (lf 129207314784459) (lf 7718330451) (lf 10469810204)) (node (lf 1417385) (lf 8265082710607389065360) (lf 139104597278908) (lf 16912449582)) (node (lf 1360113478899417102) (lf 68725987057749) (lf 3473723) (lf 133055537627226))) (node (node (lf 11476885643) (lf 175926222979120) (lf 1630362445917274154) (lf 3473789)) (node (lf 1269787) (lf 14832738507) (lf 112434528969722038816768052) (lf 827422)) (node (lf 1384489) (lf 7852466261) (lf 3211529) (lf 13825065024)) (node (lf 131953275011216) (lf 123709890928797) (lf 3342661) (lf 16241279077)))) (node (node (node (node (lf 1204363) (lf 138555109113976) (lf 1204363) (lf 1204363)) (lf 12685090997) (lf 133606435250403) (lf 3318163)) (node (lf 113809185431687) (lf 127007486189767) (lf 132507057873069) (lf 133050571571216)) (node (lf 14832345237) (lf 53331750412365) (lf 843863) (lf 1335397)) (node (lf 58827026571307) (lf 53332287348761) (lf 3408159) (lf 16912449603))) (node (node (lf 13355835527) (lf 66524816023577) (lf 6912794663) (lf 3457387)) (node (lf 3422773267) (lf 15638077641) (lf 132507057856721) (lf 136349643374616)) (node (lf 417827) (lf 132505178595529) (lf 16712007864) (lf 548910)) (node (lf 7315365933) (lf 120960977617098) (lf 3244331) (lf 15435874390))) (node (node (lf 1812045835) (lf 68723570860061) (lf 132506789404841) (lf 3211639)) (node (lf 47830836371475) (lf 129206509461643) (lf 134706483716307) (lf 133051376877596)) (node (lf 1876141) (lf 50033618214931) (lf 3187075) (lf 704570)) (node (lf 35737416622125) (lf 68725987057693) (lf 3350935) (lf 15369764960))) (node (node (lf 9887797121271134789642) (lf 811075) (lf 129758144512202) (lf 85771570872336)) (node (lf 32437539397651) (lf 15906611405) (lf 139104664576213) (lf 16107044894)) (node (lf 7046766631) (lf 14832804051) (lf 3293453) (lf 1876032)) (node (lf 16308936883) (lf 139103053717661) (lf 3342667) (lf 16912449637)))) (node (node (node (lf 1105927) (lf 12416606375) (lf 827491) (lf 3490145)) (node (lf 10035389090457605750796) (lf 113263121064070) (lf 139104396091597) (lf 10200924184)) (node (lf 157232243359758) (lf 62128917192783) (lf 8121131097) (lf 15704342563)) (node (lf 90068884532266470469812234) (lf 53332287332377) (lf 3522847) (lf 13825253454))) (node (node (lf 7305658333200028598407) (lf 16711622809) (lf 127558852821190) (lf 3309933)) (node (lf 12013723795) (lf 58829979639883) (lf 1085497268139327664) (lf 10469359644)) (node (lf 1466531) (lf 132505178595473) (lf 1711436585663037500) (lf 15033172014)) (node (lf 11611234445) (lf 1810525) (lf 3506479) (lf 16643981398))) (node (node (lf 2885902347) (lf 95509714816837451367415836) (lf 136905372803241) (lf 3342711)) (node (lf 10268893319) (lf 1053962173263995018) (lf 134156727894226) (lf 376862)) (node (lf 56628003282983) (lf 133605361344659) (lf 3293443) (lf 1876026)) (node (lf 62126769446959) (lf 139103322218715) (lf 3473729) (lf 133055940280416))) (node (node (lf 112711552966797) (lf 696393) (lf 1941613) (lf 9664151568)) (node (lf 50029859659787) (lf 1504246261309063238) (lf 139104933028021) (lf 376867)) (node (lf 7046897705) (lf 16443416725) (lf 3490065) (lf 16241279040)) (node (lf 1482805) (lf 9298167940976408625308) (lf 3490127) (lf 133056342933606))))) (node (node (node (node (node (lf 155655) (lf 136355146301546) (lf 155655) (lf 155655)) (lf 4094107701) (lf 193520556802128) (lf 3539287)) (node (lf 25840603750411) (lf 1745101) (lf 68727060930637) (lf 119856431841296)) (node (lf 85772310036618) (lf 114912858267791) (lf 9298262528114529304756) (lf 1335363)) (node (lf 12416589993) (lf 5839151127) (lf 3244315) (lf 14630469699))) (node (node (lf 2617434119) (lf 1368215) (lf 1908965) (lf 3342691)) (node (lf 1204243) (lf 5973352521) (lf 9298226494919463764140) (lf 119856968712216)) (node (lf 15100780689) (lf 62127843418129) (lf 66527500640313) (lf 16241680498)) (node (lf 3288703019) (lf 1558296054712647754) (lf 3309861) (lf 133054732320846))) (node (node (lf 84122371432583) (lf 1414163272302936090) (lf 66528037642313) (lf 3457393)) (node (lf 7748434236364146507923) (lf 120410416455883) (lf 7852679251) (lf 10469687324)) (node (lf 1384611) (lf 123709085524113) (lf 139104127525053) (lf 16107044910)) (node (lf 15906218125) (lf 68725718605909) (lf 3211577) (lf 126458467762266))) (node (node (lf 10403045515) (lf 1441187618913452080) (lf 59930564976683) (lf 3375485)) (node (lf 10330573028832560971784) (lf 5436448781) (lf 2007157) (lf 704542)) (node (lf 127004935774343) (lf 6241820755) (lf 3547567) (lf 16643981370)) (node (lf 132503030833297) (lf 121510733389981) (lf 3195205) (lf 15704342629)))) (node (node (node (node (lf 1138823) (lf 138554572243056) (lf 1138823) (lf 1138823)) (lf 7852236853) (lf 1859683) (lf 3490139)) (node (lf 43433863667727) (lf 1630279) (lf 110016824881924623227781164) (lf 126453501706256)) (node (lf 10478164998020038606868) (lf 114363102445710) (lf 991319) (lf 14630469667)) (node (lf 8560118009301034123400) (lf 48934106603545) (lf 3490077) (lf 16107044931))) (node (node (lf 13355786375) (lf 66524816023605) (lf 7047274567) (lf 3342697)) (node (lf 1812127763) (lf 14027399367) (lf 1657386792527921200) (lf 128653061865496)) (node (lf 15033630864) (lf 132505178595533) (lf 136905574121656) (lf 16912769148)) (node (lf 4094042157) (lf 121510733439179) (lf 3309863) (lf 15033172054))) (node (node (lf 900812294652502150) (lf 35738222026797) (lf 108807751456828358694338600) (lf 3277173)) (node (lf 17044108140563) (lf 120410282221707) (lf 7718330419) (lf 126454307012636)) (node (lf 1482921) (lf 8855378520966094717072) (lf 139104060407996) (lf 524346)) (node (lf 1360113478899384334) (lf 53332555767837) (lf 3506491) (lf 136354072559706))) (node (node (lf 13624369291) (lf 581699) (lf 1630361895557480490) (lf 3506557)) (node (lf 17044376608779) (lf 15906480331) (lf 139104933028083) (lf 1875998)) (node (lf 3288670247) (lf 5973385237) (lf 3227913) (lf 704576)) (node (lf 131953274978448) (lf 139103322218701) (lf 3162443) (lf 16242221170)))) (node (node (node (lf 1335435) (lf 16443187381) (lf 1053968771944571042) (lf 3375457)) (node (lf 79174434898054) (lf 113812943986823) (lf 139104127639757) (lf 136349106503696)) (node (lf 8117414155484147122316) (lf 62127843434573) (lf 1684412238985478230) (lf 1876131)) (node (lf 32438747488267) (lf 48934106505241) (lf 3440927) (lf 13825130574))) (node (node (lf 11208417415) (lf 11511308765289616048152) (lf 128108608643271) (lf 3506539)) (node (lf 5570453523) (lf 15638012041) (lf 132506789224625) (lf 138548666662936)) (node (lf 811043) (lf 114912858284177) (lf 2072701) (lf 13825065006)) (node (lf 7315234829) (lf 120960977617050) (lf 3359023) (lf 15704342614))) (node (node (lf 1812062219) (lf 68723839311925) (lf 136904835915977) (lf 3252619)) (node (lf 47830836371463) (lf 129207314768011) (lf 134706483716275) (lf 136349911810076)) (node (lf 1876149) (lf 102158438002440724053245970) (lf 3195139) (lf 14630469690)) (node (lf 35737416622121) (lf 105180088500219139439820828) (lf 3375425) (lf 126458870415456))) (node (node (lf 86321394720907) (lf 598083) (lf 129758144512170) (lf 9663922192)) (node (lf 50031738724379) (lf 8707854109071898132620) (lf 139104664576181) (lf 16241279006)) (node (lf 3825606697) (lf 16443416787) (lf 3326221) (lf 15435874368)) (node (lf 133602810945683) (lf 139103053652125) (lf 3359055) (lf 16913309820)))) (node (node (node (lf 1006706695) (lf 12416606359) (lf 860261) (lf 3514795)) (node (lf 10035389090457605750792) (lf 126457260597382) (lf 139104396091565) (lf 10201022488)) (node (lf 157232243326990) (lf 53331750412305) (lf 8121131065) (lf 15704809578)) (node (lf 129204227498123) (lf 66526963769417) (lf 3178789) (lf 15369617486))) (node (node (lf 1122313) (lf 136901614280857) (lf 127558852821158) (lf 3342701)) (node (lf 14161207443) (lf 58829174300683) (lf 132506990543024) (lf 10469457948)) (node (lf 1859747) (lf 132506252353741) (lf 1711436585662906428) (lf 827438)) (node (lf 15906218155) (lf 53332555817045) (lf 3522863) (lf 16912449622))) (node (node (lf 5033385995) (lf 139100905971869) (lf 132506789159081) (lf 3424633)) (node (lf 83573018345606) (lf 1679437) (lf 134156727894194) (lf 475166)) (node (lf 56628003266567) (lf 119860996235410) (lf 3326211) (lf 15435874362)) (node (lf 62125695688721) (lf 123709890977949) (lf 3506497) (lf 136354475212896))) (node (node (lf 1171471) (lf 11953940565911115726914) (lf 68727060930667) (lf 9664200720)) (node (lf 50031738740763) (lf 1504246261309063182) (lf 136905641074869) (lf 1335342)) (node (lf 7046766601) (lf 5973401683) (lf 3522833) (lf 16643981376)) (node (lf 3825639475) (lf 1843297) (lf 3539279) (lf 136354877866086))))) (node (node (node (node (node (lf 548871) (lf 138554169589866) (lf 548871) (lf 548871)) (lf 3825639445) (lf 193520556769360) (lf 3359067)) (node (lf 43432789794827) (lf 1876173) (lf 68727060930605) (lf 123154966773776)) (node (lf 119857170497674) (lf 114363102478534) (lf 9298276040562678857908) (lf 13825761358)) (node (lf 15637815465) (lf 5839052823) (lf 3277083) (lf 15033172035))) (node (node (lf 4764917767) (lf 101167016493206) (lf 1941733) (lf 3178857)) (node (lf 1543675923) (lf 7047094345) (lf 9298240007367613317292) (lf 123155503644696)) (node (lf 15100747921) (lf 62128917192777) (lf 13872496542763149099064) (lf 16643981347)) (node (lf 4094009387) (lf 1558296054712647706) (lf 3326245) (lf 136353267253326))) (node (node (lf 92918464454791) (lf 1414162721943142426) (lf 66528037642281) (lf 3482023)) (node (lf 86321931657363) (lf 129206509478091) (lf 7852679219) (lf 119857237147676)) (node (lf 1417379) (lf 132505178546321) (lf 139104597410012) (lf 16241279022)) (node (lf 26941189349391) (lf 68725718605901) (lf 3359035) (lf 128657491050586))) (node (node (lf 11476787339) (lf 175926223011896) (lf 1630362445917470794) (lf 3391869)) (node (lf 12416393353) (lf 7315628109) (lf 68727597867123) (lf 14630469662)) (node (lf 15503515783) (lf 7852433491) (lf 3383707) (lf 16912449594)) (node (lf 132503030800529) (lf 139103053766813) (lf 3227973) (lf 16107044965)))) (node (node (node (node (lf 1204359) (lf 136355683172466) (lf 1204359) (lf 1204359)) (lf 12685058227) (lf 63229100089443) (lf 3539291)) (node (lf 81605370651179753903570950) (lf 47834058006599) (lf 139104396091627) (lf 128652524994576)) (node (lf 10478164998020038606860) (lf 113813011087502) (lf 942183) (lf 15033172003)) (node (lf 1400875) (lf 53332287348809) (lf 3522845) (lf 16241279043))) (node (node (lf 10134610055) (lf 35737953443865) (lf 7047274535) (lf 3359083)) (node (lf 3422740499) (lf 15638012103) (lf 1657386792527724592) (lf 131951596797976)) (node (lf 319523) (lf 114912858316945) (lf 16712106168) (lf 475182)) (node (lf 3288702989) (lf 121510733439131) (lf 3326247) (lf 827478))) (node (node (lf 1138699) (lf 35738222026781) (lf 136905372803303) (lf 3309941)) (node (lf 17044108140551) (lf 129207314800843) (lf 7718199347) (lf 128653330300956)) (node (lf 1876137) (lf 1728595) (lf 1139544861982818492) (lf 548922)) (node (lf 1360112928808026126) (lf 68725987057741) (lf 3522875) (lf 138553095848026))) (node (node (lf 13624500363) (lf 614467) (lf 130307900334283) (lf 3539325)) (node (lf 32437673631771) (lf 14832771277) (lf 136905641320661) (lf 15435874334)) (node (lf 3825541159) (lf 7852499029) (lf 3178765) (lf 14630469696)) (node (lf 1466419) (lf 123709890863261) (lf 3195211) (lf 16643981413)))) (node (node (node (lf 1335443) (lf 16443220149) (lf 1089997568963535010) (lf 3408225)) (node (lf 1187857) (lf 127007083520135) (lf 139104127639725) (lf 138548129792016)) (node (lf 17044242358287) (lf 53331750412361) (lf 2039929) (lf 15435874339)) (node (lf 58827831894059) (lf 66526426882073) (lf 3473695) (lf 119860592590926))) (node (node (lf 13355901063) (lf 16711622837) (lf 128108608643239) (lf 3539307)) (node (lf 14161191059) (lf 1044949476249747592) (lf 132506990739664) (lf 10469228572)) (node (lf 1368227) (lf 132506252353743) (lf 68726792364093) (lf 704558)) (node (lf 11879686315) (lf 120960977551514) (lf 3408175) (lf 16107044950))) (node (node (lf 2885804043) (lf 68723839311917) (lf 136904835915945) (lf 3277175)) (node (lf 10256777027746147745798) (lf 981897982156300426) (lf 134706483585203) (lf 138548935098396)) (node (lf 1026919682631073954) (lf 133605361361107) (lf 3227907) (lf 15033172026)) (node (lf 62125695688745) (lf 123709890978005) (lf 3408193) (lf 128657893703776))) (node (node (lf 112709673787531) (lf 630851) (lf 129758144315562) (lf 10939924496)) (node (lf 32437673615379) (lf 1695823) (lf 134706483601589) (lf 16643981342)) (node (lf 3288670217) (lf 14295916693) (lf 3244303) (lf 15704342592)) (node (lf 16308920467) (lf 8265136760400524181660) (lf 3408207) (lf 128658296356966)))) (node (node (node (lf 2617319431) (lf 1515687) (lf 893029) (lf 3539297)) (node (lf 9731956873) (lf 1646665) (lf 132507057627309) (lf 10201071640)) (node (lf 1288046537603203086) (lf 62127843434513) (lf 8121032793) (lf 16107044899)) (node (lf 94569476931722) (lf 53332287234073) (lf 3195173) (lf 126457662455886))) (node (node (lf 13745036271623) (lf 33539064422427) (lf 127558852591782) (lf 3285391)) (node (lf 12013756563) (lf 99739700883462732043010058) (lf 132506722107568) (lf 10469507100)) (node (lf 368681) (lf 123709085556881) (lf 1711436585126035516) (lf 1876014)) (node (lf 12685025453) (lf 53332555817037) (lf 3162419) (lf 123159932829786))) (node (node (lf 9597722763) (lf 139100905906333) (lf 8855486620552901755048) (lf 3449251)) (node (lf 48929945346057) (lf 5436448843) (lf 134156727763122) (lf 524318)) (node (lf 10847144904496058220550) (lf 133055135768722) (lf 3350935) (lf 15704342586)) (node (lf 62126769446957) (lf 139103053766869) (lf 3522881) (lf 138553498501216))) (node (node (lf 25840603766799) (lf 1679561) (lf 62129722712141) (lf 9664225296)) (node (lf 85232590957988797898440714) (lf 1504246261309030414) (lf 139104664330421) (lf 475171)) (node (lf 11879653543) (lf 5973401671) (lf 3277079) (lf 16912449600)) (node (lf 4094074931) (lf 53332555800657) (lf 3342675) (lf 138553901154406))))) (node (node (node (node (node (lf 155659) (lf 133057014022256) (lf 155659) (lf 155659)) (lf 7852204085) (lf 1585320401323098192) (lf 3391835)) (node (lf 25840603750407) (lf 1876181) (lf 110016382146554406048989228) (lf 9664503824)) (node (lf 1286173) (lf 936862535504150670) (lf 991347) (lf 704547)) (node (lf 15637881001) (lf 12617969311018801217558) (lf 3375389) (lf 15435874371))) (node (node (lf 9597689991) (lf 1515577) (lf 2007269) (lf 3211625)) (node (lf 1812111379) (lf 7047159881) (lf 1974385) (lf 15369175064)) (node (lf 10470228112) (lf 62128917192721) (lf 136905641238713) (lf 16644333688)) (node (lf 3020251149) (lf 1558296054712582170) (lf 3162407) (lf 138552290541646))) (node (node (lf 110511187370119) (lf 1548349) (lf 62129453998121) (lf 3506545)) (node (lf 954862087519248530) (lf 113813212455051) (lf 64329148424243) (lf 123155772080156)) (node (lf 1482915) (lf 132506252353681) (lf 139104597409980) (lf 16643981358)) (node (lf 1360113478899417126) (lf 68725718605853) (lf 3391803) (lf 131956025983066))) (node (node (lf 13624270987) (lf 175926223011888) (lf 1630362445917470762) (lf 3416479)) (node (lf 828746454143238280) (lf 14027432139) (lf 68727597867061) (lf 15033171998)) (node (lf 1035920284480454790) (lf 6241853525) (lf 3178761) (lf 548928)) (node (lf 97318323159184) (lf 139103322218709) (lf 3293509) (lf 16108003440)))) (node (node (node (node (lf 1335431) (lf 138554706460786) (lf 1335431) (lf 1335431)) (lf 16443154611) (lf 106994141352965631956762658) (lf 3244381)) (node (lf 113809185431691) (lf 47834057990151) (lf 132507057873101) (lf 131951059927056)) (node (lf 10537361557) (lf 1712209) (lf 942167) (lf 15033720928)) (node (lf 32438747504683) (lf 66526963769431) (lf 3359007) (lf 16643981379))) (node (node (lf 11208351879) (lf 66524816023593) (lf 6913024039) (lf 3391851)) (node (lf 5570224147) (lf 13490512009) (lf 1657386792259289136) (lf 133051108442136)) (node (lf 352291) (lf 123709085573321) (lf 136905574121656) (lf 524334)) (node (lf 7315267629) (lf 120410684874907) (lf 3195179) (lf 1876054))) (node (node (lf 1006739467) (lf 68723839311931) (lf 132506789404873) (lf 3342709)) (node (lf 47830836387863) (lf 120410416439435) (lf 63228563054643) (lf 131951865233436)) (node (lf 1482925) (lf 50033618231379) (lf 3162371) (lf 13825065018)) (node (lf 1450033) (lf 53332555702301) (lf 3277117) (lf 15033213024))) (node (node (lf 7453250302387237781643) (lf 680003) (lf 130307900137643) (lf 3383707)) (node (lf 50029859676187) (lf 15906513101) (lf 136905641320629) (lf 15704342558)) (node (lf 2751782921) (lf 7852433429) (lf 3244301) (lf 15033172032)) (node (lf 11289920812058490978322) (lf 139103322218653) (lf 3244363) (lf 16644874360)))) (node (node (node (lf 89070240874630) (lf 1515699) (lf 1089999767986790562) (lf 3473761)) (node (lf 10035244958226898321416) (lf 127007486173319) (lf 130307900154029) (lf 85772107743256)) (node (lf 157232243359766) (lf 62127843434569) (lf 8121131113) (lf 15436374118)) (node (lf 58827831861259) (lf 66526963769429) (lf 3490079) (lf 123159127523406))) (node (node (lf 13356032135) (lf 16711622825) (lf 127008828350631) (lf 3244397)) (node (lf 10403111059) (lf 1663051) (lf 132506990739632) (lf 10469269532)) (node (lf 1400995) (lf 123709085573265) (lf 1711436585663037532) (lf 14630469678)) (node (lf 12684992683) (lf 120410617757850) (lf 3457327) (lf 16241279062))) (node (node (lf 5033287691) (lf 68723839311901) (lf 136905372803273) (lf 3309943)) (node (lf 10268893331) (lf 1053955576194228362) (lf 133605898215603) (lf 1335326)) (node (lf 1368103) (lf 133604958691475) (lf 3260675) (lf 827450)) (node (lf 35737416622097) (lf 123709890977997) (lf 3440961) (lf 131956428636256))) (node (node (lf 112710479126669) (lf 630857) (lf 129207784521898) (lf 9664053264)) (node (lf 32437673615371) (lf 44535523139599) (lf 139104933028053) (lf 16912449566)) (node (lf 7046832169) (lf 16443482325) (lf 3457297) (lf 16107044928)) (node (lf 1089970077883973778) (lf 9298154428528259072156) (lf 3457359) (lf 131956831289446)))) (node (node (node (lf 1543626759) (lf 1466535) (lf 958565) (lf 3195235)) (node (lf 11879456911) (lf 5973286983) (lf 139104127393965) (lf 113259898847256)) (node (lf 10537345169) (lf 62128917192781) (lf 8121032761) (lf 16107462768)) (node (lf 128654404575394) (lf 66526963769369) (lf 3227941) (lf 128656685744206))) (node (node (lf 9740205152083120300038) (lf 1414163272303001642) (lf 127008761233574) (lf 3375473)) (node (lf 14161240211) (lf 99740291179273090748661770) (lf 1085497268139327664) (lf 10469531676)) (node (lf 434217) (lf 132505178579089) (lf 139104664527069) (lf 15435874350)) (node (lf 15906250925) (lf 68725987057755) (lf 3309875) (lf 14630559834))) (node (node (lf 11476770955) (lf 103915929829532) (lf 9150666052578913616040) (lf 3187075)) (node (lf 10330573028832560988180) (lf 6241755211) (lf 1099011914909499570) (lf 548894)) (node (lf 11342766215) (lf 133055538421906) (lf 3482023) (lf 16107044922)) (node (lf 62126769446953) (lf 121510733455517) (lf 3547567) (lf 15435874405))) (node (node (lf 43432789811215) (lf 1745097) (lf 62129722712109) (lf 113259361976336)) (node (lf 120407060603027) (lf 1504245711217672206) (lf 9298276040563618513076) (lf 1335354)) (node (lf 12416524455) (lf 5973401623) (lf 3424537) (lf 13825065027)) (node (lf 3557187605) (lf 1585320401323098192) (lf 3359063) (lf 131957099724906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cba409c41d0911 0x19ea40ac1db03c2 0x205e40a867703b2 0xc2240cc31905f1) (w 0x1ee240dc30d0556 0x19bc2c7481d8a22 0x174a40fc5d30b1f 0x207c13348218cde)) (q (w 0x209607d81169047 0x209e3e586f50ec6 0x1772414c0650125 0x20b6134882b8ac6) (w 0x165c13485610bb5 0x196e32e865a905f 0x10e2418c0fb0ea9 0x19bc2d948338822))) (q (q (w 0x20de2c78612906b 0x20ee20288398236 0x171241ec8370809 0xc9c34545c58cde) (w 0x18442d1483f8fee 0x45a420c1410bce 0x7d400b4843907a 0x16ce41085b2908b)) (q (w 0x117a410c2cd0761 0x19bc31f48478302 0xcb419982889093 0x213628588029097) (w 0x18da2ccc5630b31 0x9ec24485e50ca6 0x15e630d85788913 0x20d431f484f8c8e)))) (q (q (q (w 0x214e0ec826890a3 0x21562db86450b29 0x1b1242bc24d0d9d 0x202242cc265049a) (w 0x142c3ed485b8a16 0x217e288875a90bb 0x1dea430c3270809 0x142c3d848638a16)) (q (w 0x20743fd48658a12 0x3ec08c481d90ca 0x219e285873490cb 0x6540e448698e8e) (w 0x21b636c86db10d7 0x9a42028523095d 0x148e2e986130c7e 0x7bc2cd865f0b79))) (q (q (w 0x93c13145bd8282 0x75422284aa90df 0x21c642a811883ab 0x21ce0db81bb0a8d) (w 0x8fc43ac5c50ba5 0x21e6127887784ca 0x1db43b783d90ef9 0x21f624684b490f7)) (q (w 0x21fe2af85b70395 0x1792440c11b0b2a 0xf4c13d860f0ca6 0x183e27584dc87a7) (w 0x220e133881f0235 0x100c33286670c29 0x221e22b8528910b 0x1862444c709002d))))) (q (q (q (q (w 0x22362ed888b8c36 0x2246133888f8806 0x17e22fbc6450bed 0x224e2dc85f98c36) (w 0x100a44ac1cb05fa 0x199c2ea4897906e 0x226e13388998cca 0x18642b085db04cd)) (q (w 0x3fc0808016913b 0x18163378604913f 0x15842e548a18c26 0x229633385c69147) (w 0x228c30548a78b22 0x1bfc44f87529147 0x22a63028662913f 0x5a455c72b002d))) (q (q (w 0x1c3c00b47018e02 0x1bfe37f80168e1f 0x22b61eb832f0511 0x22be1f583e70511) (w 0xed2458c50f0dc5 0x16da459c3e10586 0x21fc2ec45b78abe 0x109c12f854690ff)) (q (w 0x22d60a88153084a 0x1da445bc3290511 0x1c4c00b48b98ee2 0x7b412047138512) (w 0x109421385449177 0x180632e8600917b 0x20422ffc66f0bfd 0x192245fc7bb0a16)))) (q (q (q (w 0x17762ee84af0ac6 0xa222ddc5630b75 0x17fc30943e187c2 0x230e33386649183) (w 0x16722b0c5610b2d 0x165e0a085c30cc2 0x55242ec85d0f55 0x9ea384c7af0e12)) (q (w 0x109c2a348c58bc2 0x1cac0aa48c7884a 0x142c3b1472b8fe6 0x142c37a47f38ea2) (w 0x15742d248c98dc6 0x814420455d8282 0x13ac296420584f6 0x108421384da8b4b))) (q (q (w 0x15942f982fc9083 0x1de2465c6130acb 0x5a466c76b0a1e 0x13ac26d48cf817a) (w 0x234e208847291a3 0x17ca43fc87f04cd 0x235e30988d58cde 0x102246cc6670c0d)) (q (w 0x115c45782890676 0x236e296853109ee 0x165246ec4eb0a51 0x238617e88df8bee) (w 0x238e3da844d0f61 0x10f2472c4990975 0x238408d48e788a2 0xc14033809291c3)))))) (q (q (q (q (q (w 0x142c3d740938616 0xb3c1d848e98fde 0x93c12686d491d7 0x1d6c12686ca91db) (w 0x1b44126876091df 0x1ae412b874891e3 0x23d6417811a91e7 0x5a2cbc5970465)) (q (w 0x1c1400b48f78df6 0x59e09a81668e0b 0x23e60be81810979 0x23ee288850d0f6d) (w 0x1d6c37680ed0d95 0x108c213852a91fb 0x24062af864291ff 0x240e39a838f0e8d))) (q (q (w 0x1b1c3ee83c70f79 0x6dc0e08474920b 0x18b6337862c920f 0x90a337c2970615) (w 0x9a2484c251032a 0x2144255490b83ae 0x243e0c181e6921b 0x198a488c89904c9)) (q (w 0xc3c18549138c5a 0x245e21284a2922b 0x153a48cc5d304c9 0x242cd891b8cbe) (w 0x6540e6491d8282 0x7242d98266923f 0x248e0eb824f1243 0x153e2a8854f0011)))) (q (q (q (w 0x19022a8c2ab0535 0xd418549259186 0xc342a88308924f 0x24a633385b48aa3) (w 0xdc41fc492b8b8e 0x21d643a8242925b 0x24be3b181950e8d 0x1732498c3310511)) (q (w 0x108420a45638ac6 0x171433144158276 0x1a403584768b9b 0x24d623c84729267) (w 0x11da49bc2cd0619 0x11ca49cc06500ce 0x21242f9493b891a 0x190c2af85d88be7))) (q (q (w 0x1512321c2690abf 0xf741f04849891a 0x72249ec3b107c3 0x1914318493f921a) (w 0x152c10a85449283 0x2516333862e9287 0xc2a4a3c37306b9 0x11e42a549498662)) (q (w 0x253622784b49297 0x18ba428c8510391 0x11e425a462f9252 0x253e1bb854a9253) (w 0x17842f5c65f0bd5 0x22b24a8c27b057a 0xcd420448ad87aa 0x255616683b692a7))))) (q (q (q (q (w 0x1a3a4abc4f70a91 0x7644acc74303ae 0x256640b895892b7 0xc2a4aec47b0a79) (w 0x11ec256495f8522 0x243648681ca92c3 0x22e63b4832f1171 0x1af24b1c3d70511)) (q (w 0xf54204496584a2 0x25a60ca874a92cf 0x140a4b5c3710511 0x140e29485310426) (w 0x7a24b1c3d512c5 0x17d20f4c1eb0292 0x14c20f5c5c70cce 0x25b611385c78882))) (q (q (w 0x14a4296818708b9 0x22de19788b692df 0xc124b8c8510959 0x246c2f04973866a) (w 0x5a2f0c27b0012 0xd0414441438286 0x25d6220852a9237 0x25de3d480f30d85)) (q (w 0x1002209c4210825 0x186c323489d913a 0x25ee1bb84d892f3 0xc124bec3550766) (w 0xf642a4497f859a 0x14a40c3852c9303 0x70423684a0830f 0x15242a284d905d6)))) (q (q (q (w 0x261606781169307 0x4624c3c6670b21 0x93c1208989914e 0xac4155843c9317) (w 0x263e20884d8931b 0x26144c8c8a70485 0x7042a2499381da 0xec403582d6932b)) (q (w 0x95c13242d78766 0x1024091834a932f 0x128a4ccc28304fe 0x11ec23244a385e2) (w 0xac157804a9337 0x12e22684bc8057 0x1782303c9870c0d 0x246a4c3c351069e))) (q (q (w 0x3bc1d3491b8676 0x6fc251499d8572 0x1822251c4bd096a 0x462318c6310c8a) (w 0x3b408b499f907a 0x14a421984de9343 0x149c10e843a9347 0x269e1df83a6934b)) (q (w 0x26a6185802f0125 0x26ae03580630611 0x26b61d288a10801 0x17c24d7c81704d1) (w 0x2415f855b0ba2 0x26ce24984709363 0x117a30cc9790c31 0x13d427681550922))))))) (q (q (q (q (q (q (w 0x26d6228843a92f3 0xc5420249b782c2 0x26ee288873e9373 0x33c42149bd8e6a) (w 0x199c30a8400937f 0x1d241df85370cca 0x9ea332c4e309e2 0xee420045e98bd2)) (q (w 0x12940b189b49383 0xdc21d416382aa 0x58c0a489790872 0x104426c84f509e2) (w 0x226429e41638506 0x270e03d811a936b 0x12c429449c58612 0x2726127872c938f))) (q (q (w 0x20dc08b49cb8e5e 0x27361878304906f 0x273e18480310609 0x273a4e8c2510481) (w 0xb4442249d3866a 0x25e423b84390532 0x25e620881490376 0x254c39c89030cc9)) (q (w 0x55422884390532 0x11e439b8979094a 0x1bec39e81630506 0x13b4270837709ea) (w 0x26f420884d909e2 0xec403588ce8ccb 0x13841bb866512fa 0x26f4208816309b2)))) (q (q (q (w 0x100a0b1c73d0df6 0x273c14d46658632 0xc6425648cf860a 0xbbc178840892f3) (w 0x11540b0843a93ab 0x83c0aa850513af 0x26f420884d909c2 0x58c1448493092e)) (q (w 0x100a0b1c73d0df6 0x8e434c48a19142 0x2216442853c93b3 0x26b24edc2ef0811) (w 0x277639686d901f6 0x11dc1da80690339 0xa2417582f1092e 0x14b24efc41106aa))) (q (q (w 0x278e26d89e1842e 0x13bc144849702a9 0x10444eb852d06e6 0x1cf437d89de93cb) (w 0x11da4efc9bd02c6 0xbac24b8011033a 0x136a4f3c28906b6 0xdcc4f289e9842e)) (q (w 0x1cf437d89df13ce 0x58e4de841102c6 0x277e27781f109b5 0x9ea4ecc39113b1) (w 0x3041ad45e58bca 0x249429b49e589b6 0xdc14c49e78952 0x27b621c89eb8876))))) (q (q (q (q (w 0x10fa0b1c16310d1 0x14a2423c439108e 0xbc18549ef889a 0x27ce07d86d893e3) (w 0x11d24fac4eb0a89 0x9124fbc18d056e 0x27ee39689f981f6 0x22dc4fec2c5119d)) (q (w 0xf5c1d849ff8512 0x7c426e4a018592 0x3ec1d34a0389de 0x179e2f3827a940b) (w 0x1364270820f0a09 0x28262af8266940f 0x282e17d88d70805 0x1012506c0fb0e59))) (q (q (w 0x186c30548cb9196 0x28461dc8402941f 0x1b640f6818d13f5 0x284e079872c93f7) (w 0xb5250ac3dd0a89 0x285e239847100da 0x13c450cc3e70a89 0x28760f6823e9437)) (q (w 0x27b250fc8af0a89 0x1b40ce814908be 0x288414b88449443 0x138426c84ed108e) (w 0x6dc0ce484580da 0x1fc4c5872e9443 0xd1c39686770db2 0xb541d9840901d2)))) (q (q (q (w 0x254c0f6806d0e66 0x13c41bb88450e92 0x138439e86fb0506 0xb9c204484589b2) (w 0xa24511c2e91317 0x1044238873d108a 0x21160b189bd11a6 0x1364512c4ed10d1)) (q (w 0x182c4f989a6944f 0x27ec39685cb0c36 0x26f42088a268c17 0x182e305874893e7) (w 0x182a4fdc5cd0a75 0xb2417487370a96 0x211439c89f30512 0x1b451082b70e7a))) (q (q (w 0x234c20884e108e2 0x182e37d8163137a 0x104a37dc44d0969 0x4e40fb44138276) (w 0x1406213850083ef 0x67220bc13b082d 0x4dc0cf419d826e 0x13fe21384fe833f)) (q (w 0x1282282c4270a09 0x108c22e44a1884a 0x117e211845e88bb 0x1122252c4250949) (w 0x9b416044498836 0xafe13682be8583 0x66215ec26d0579 0x106c2254199825e)))))) (q (q (q (q (q (w 0x13a620f84e88897 0x122a0f7c13103dd 0x1074243448b883a 0xd4e1378352890f) (w 0x103a0aec12d02b9 0x4c42de41338266 0x16f61f48998881f 0x261a422c26d1361)) (q (w 0x23fc46d498784de 0x15662ac800891b7 0x222adc55b0011 0x155400445538aa6) (w 0x262ab80088aab 0x5022abc59b0281 0x167c0a0459b8b3a 0x167e2d081408b3b))) (q (q (w 0x9ea0a0c5a30281 0x1954289427b8bc6 0x168e32885128b43 0x144a2f1c6570a25) (w 0x199c2c445138cb2 0x15fe32e857e8b13 0x162a2bbc6450aed 0x177c2bd458b8c36)) (q (w 0x16062ef85808af7 0x169a2c6c5df0b19 0x198430f45a78cbe 0x16be33085ae8bbf) (w 0x154a2f6c6610bd9 0x19842cd45538cc2 0x9ee330827a8b37 0x15522b5c6530ad5)))) (q (q (q (w 0x194c2ce45558ca6 0x179632985e48b3b 0x167a004c63d0011 0x18442b8459f8c7a) (w 0x156630885588ae3 0x15ca2f3c6110bcd 0x17442d645738ba2 0x17062e885c08b5b)) (q (w 0x5a2adc5d10ab5 0x51c00b4135826a 0x4ee09d8016828f 0x5a09bc137002d) (w 0x51400b41398272 0x17463818016828b 0x5a308c711002d 0x1c5c00b461b8dae))) (q (q (w 0x18f639180168c3f 0x5a322c71f002d 0x1c6c00b46518e4e 0x5e33a80168ca7) (w 0x552007c00f02a9 0x540aa40138026 0x10641388132802b 0x55621084168267)) (q (w 0x105e14b8165087d 0xd541ab82d5026e 0x234c511806d0512 0x1044238873d0c16) (w 0x274232ac9bd02c6 0x1664412465781e6 0x4c00781388cb3 0x197e12b872e8cbb))))) (q (q (q (q (w 0x12b2330c82b04cd 0x462333c2670abe 0x15642df46758c0e 0xb2c1da46d783de) (w 0x1c0e16188ce8597 0x1382388c37112f5 0x46238bc4db06e6 0x1c7e17f871b91be)) (q (w 0x1b62391c9e110d1 0x19c16c47278232 0x137246fc30b060a 0xdc41bb87238e46) (w 0xa24512872292f7 0x6fc48b47238e7a 0xea24ccc4b5097a 0x33c4d089b18c0e))) (q (q (w 0x1a6436c8a130e5a 0x14b42de82390d72 0x1ccc15c886913de 0x1cdc39a8373069a) (w 0xa24391874106aa 0x274632a89bd0e7a 0x27ce2a481c10941 0x190c2544a199432)) (q (w 0x1104113872f102e 0x11ec43485290a5a 0xcdc3a18a190e92 0xdcc3a089d112a6) (w 0x25ec3918409061e 0x1c8e32a873d0512 0x46c06980d10ab5 0x274612a855c92f7)))) (q (q (q (w 0xe9a510c8f304cd 0xf1c079853d1152 0x13b44f74a2384a2 0x28261278a08944b) (w 0x14f2513c9010959 0x267430286630cbe 0x1ae41dc847b0db2 0x1984306465f87da)) (q (w 0x284c39783a711e6 0x197c3a184bb039e 0xbc41f682ed0d72 0x197e15c85330772) (w 0x235431f88150959 0x11ec36c807f05f6 0xcf419d86770e86 0xae432f8409061e))) (q (q (w 0x197e32a87410e46 0x198629682171345 0x11ec29b886909c6 0x281a4d1c7410e86) (w 0x268c25a844d0866 0x236446183a5069a 0x284c36c81190b22 0xc2418286b900f6)) (q (w 0xee417882e907da 0x14cc141873d0812 0x26d413349a38652 0x197c4d187329427) (w 0x197e32a8723137a 0x103a4d1c24f1045 0x26241214a2982e6 0x5400788f69313)))))))) (q (q (q (q (q (q (q (w 0xd3426e4a2b8026 0x27d2517c1ed145b 0x1c6c17d49db93b6 0x283403fc07f0e37) (w 0x1ccc15c86770db2 0x1d04187833d0652 0xfac20487230caa 0x197e391865f0e92)) (q (w 0x284a506c44d0945 0x12d425e8479039e 0x6f40f34a13889a 0x12d425d854b08a2) (w 0x27241324a318932 0x3a44c286d89467 0x1a640908a20946b 0x19244158599146a))) (q (q (w 0x1d0c4ac847b095a 0xcf4173833b076a 0x1d241eb8741061e 0x276c1eb872f0812) (w 0x1cdc1eb88690e6a 0xcf639186550cbe 0xe9232ac82b04c9 0x143c39a465f9152)) (q (w 0xcf4454c7450e47 0x288630383a493b7 0x944079865f0a75 0x2c14d830a8cbf) (w 0x207c132406780ce 0x17cc17c4a35822e 0x226c29d45f38952 0x28de0dd84a49137)))) (q (q (q (w 0x179c3144a3988ee 0x121c2f386389477 0x26ac4e788f6890f 0xf1c32f43af875e) (w 0x28f623d84a88cbf 0x133426189fb0cad 0x27cc2a244c3878e 0xed251fc4f713e7)) (q (w 0x1512520c2b701d2 0x17741344a4389ee 0x3bc1e383a48bbb 0x291e10a854a948b) (w 0x15142a582150a01 0x29261748470842b 0x292e23281a90915 0x1cba515c73d1455))) (q (q (w 0x91c25d81cf113a 0x12642a2854705da 0xfc41f98288949b 0xe8a527c54b07e7) (w 0x10441a68471056e 0x11ec29b4a518c16 0x2956227843894a7 0x295e15682ab0969)) (q (w 0x296625d82b1096d 0x1002503c411140d 0x10442384a5b9116 0x297e0b0843c94bb) (w 0x29860f884f309b5 0x1cf414483550c15 0x123c164847094c7 0xbe402b82c094cb))))) (q (q (q (q (w 0xc64202405785fa 0x29a62ae862a94cf 0x1002535c2c914c5 0x1872536c265111a) (w 0x9f425246558caa 0x297423b81630376 0xa5421f4a6f8822 0x29ce27184da94e3)) (q (w 0x23dc538c16514e1 0x29de20881f514eb 0x29e621f82ad0875 0x100253dc24d1139) (w 0xba450b4a7d87a2 0x45a53fc41114ba 0x2fc1ae4a81912e 0xb245008a83876a))) (q (q (w 0xd6a542c28307ae 0x276a543c2d50022 0x26621a0c4090682 0xed2544c27d089e) (w 0x102c5394a8b856e 0x2886510811694e7 0x992546c55d0c9d 0xf7c1444a8f844e)) (q (w 0xbc451b43e387c6 0x14aa51bc47108ee 0x99429d822709c6 0x187430a882b1186) (w 0x1134509830f0806 0x28ee51d844a9427 0x22161e882511109 0x2a4621d821d0a61)))) (q (q (q (w 0xa22549c48f08e1 0x114c21c4a9588ae 0x27bc1bb8502952f 0x115c2814a99889a) (w 0x123c25a4a9b84fe 0x2a7e0c18a2a953b 0x46a541ca830761 0x992550c09b01ba)) (q (w 0x3fc1d94aa3849e 0x2a9e1278266954b 0x14aa554c44d1521 0x16aa555c4f9046a) (w 0xb244d94aad8ab2 0x9fc15885029367 0x2abe11a852c8a07 0x9742a544fb89f6))) (q (q (w 0x14c2559c4951563 0x2ade22a8ab5846e 0x14c255cc4f70a51 0x123422c84b70306) (w 0x276e13f89da9577 0x12ba55ec8a30749 0x26bc3974a099412 0x96c12e8a2a935f)) (q (w 0x2b06127889c957f 0x228254ec91b1539 0x1d0c0b18a510632 0x1d241df844d08a6) (w 0x29462778aae9143 0x22a443488a11379 0x2446488853a9143 0x138c113872f1392)))))) (q (q (q (q (q (w 0x22844e4c5290a62 0x22863a48869077e 0x11342298a6b14dd 0x29ae39a85110e7e) (w 0x2a42561c35909c1 0x144439f8a918822 0x1cdc5358ac58e6a 0x22a439c88691142)) (q (w 0x58c53f89f49143 0xe8429489bd08a6 0x27d2535c4eb05ea 0x1cf40b18ac787c2) (w 0x2b2622989bc82c7 0x1cdc0b18acb8a52 0x22a445084eb14d6 0x78c25f416390d2))) (q (q (w 0x93c50944bf893a 0x152455f86b89143 0xe8a535c3b90782 0x235430288190702) (w 0xffe18c83ff0c26 0x113422a874314d6 0x152255fc5110e7e 0x12fc33b4acd8382)) (q (w 0x12fe187831b1332 0x2b3e1df89c910d1 0x11ec1ff837d0be5 0x110422687430632) (w 0x144439f83bf0572 0x21a43a48735159e 0x276455f43ff8e82 0x13ac294852d0e6a)))) (q (q (q (w 0x21a445482b907fe 0xffe0b187410e72 0x9e627482790895 0xec22f9c21709b9) (w 0x18ca55fc2f105d6 0xa22567c4051116 0x8e42964ad185da 0x1a641c8840495a7)) (q (w 0x272c29c4ad58472 0x1904461852d09c6 0x12a4323888b15aa 0x1d0c18c844108f6) (w 0x2b5e39f8869089a 0x1cbc30e882b1465 0x28ce434822715aa 0x144456b83190a62))) (q (q (w 0x1d043a488690e6a 0x28cc25f8a2a95ab 0x1d0c2988ab714a2 0x144439f8ad715aa) (w 0x21a445487490e6a 0x2b344fa44bf8e82 0x29442298a2b07c2 0x61c39a85110e7e)) (q (w 0x1cdc25f84eb0a52 0x22a439e816307fe 0x24a20b1c73910d2 0x94c13243ff861e) (w 0x12f42488a9e897f 0x126c2a34929896a 0xa2424c89f49467 0x2b361aa83e1153f))))) (q (q (q (q (w 0xcf24f2c9e509b1 0x21a445481631592 0x21a456288a89593 0x1cbc479891095ab) (w 0x166c129891091e7 0x2adc515872f0342 0x144439f844b0c4e 0x240425681770e6a)) (q (w 0x11ec4f385370cd2 0x1be439d8ac50e82 0x138c3a4829d0a2a 0x14c4113852909de) (w 0x21a4454833d1592 0x48c479466982c6 0x1d24334831d0cee 0x14c4113852909c6))) (q (q (w 0x19a643481631592 0x14c427789291331 0x1d0c48d84570a52 0x9f44ed873d0cd2) (w 0x21a40b188a9067a 0xcf415884088cd3 0x26ba33bc1631152 0x2b52479c4090686)) (q (w 0x19de33483b90cee 0xd0c2ec8817144d 0x23d21a1c40911e6 0x11ec1a148f3819e) (w 0x14c411386770e82 0x1d0c204830f0562 0x1d2433483b90682 0x21a40b188a9067a)))) (q (q (q (w 0xcf42758aca8683 0xd040b188691152 0xd06247828882c7 0x2a0a1a1c07b0e4d) (w 0x6ec0ce46698586 0x9fc27b896e8cef 0x24a6047830c8e4f 0xafa4d7c3730511)) (q (w 0x1d0a2f5c8c50bd6 0x279e220844d147a 0xa22562c2390a61 0xa0c3344a3f947e) (w 0xf8452182888cd3 0x2b26113852e9487 0xed2565c6190959 0x1941844ad587c6))) (q (q (w 0x2b66148830495af 0xeba549c2c51525 0x77c2ae43af817e 0x7ec20741dd83ba) (w 0x182c53b84e083bf 0xb4439b83a3069a 0x104453782b7059a 0x1cd453bc5110e7e)) (q (w 0x181445481630e66 0xd5c1444adb8c26 0xa4447b860b15bb 0x100256fc73d052e) (w 0x9e256dc73915b6 0x6ac2ae862b0c9e 0x82c25484ad02ee 0x230c4e5853c82ef))))))) (q (q (q (q (q (q (w 0x1d243a0847b0c2a 0x179c32684e884f3 0x2b6c13c84008c9b 0x209213cc7430e72) (w 0x1b6439689dd0706 0xf844c183b093bb 0x137410b852b08a6 0x874295498389d6)) (q (w 0x2b6e2298291087a 0x22cc570c2ef075d 0x2b6c1f0828913ea 0x277439b898306aa) (w 0x18742cc84eb0e7a 0x10044dd81630e66 0x1ce43a382790e6a 0xb3453742799152))) (q (q (w 0x20cc158830493bb 0xb344d98a630522 0x219c13c4a638822 0x82c18f864c84f3) (w 0x11ec29e853702ee 0x1cc439d8a770e82 0x13040b187330df2 0x184c30287490e86)) (q (w 0x185446186171202 0x10a439a838d0712 0xd5c0b288f682ef 0x10fc229860b0512) (w 0xb141688adf1066 0x82e39e841114de 0x14f436c86590cd9 0x185623d89cb0e5a)))) (q (q (q (w 0x271232cc07b0611 0x19b414485990586 0x14f427684530db2 0x1cf44e5852d0a62) (w 0x100c18781630e66 0xdfc11c86150e6e 0x11ec39a83910d32 0x1d0c10587410e92)) (q (w 0x58c399874702ee 0x82e54684e882ef 0x22a413c81771379 0xab418241778e72) (w 0x1be616883088c2b 0x1cd2396c4ed09b1 0x13ac296873913b2 0x1d1c13c88a902ee))) (q (q (w 0x5dc28a890282ef 0x12d20bbc73904f2 0xcac498427985d6 0xcc422b89988e77) (w 0x11344e449318512 0x26f63a485110e7e 0x27f24e2c44d1521 0xd5426c49c984fa)) (q (w 0x5dc4de87349397 0x20b430e49bd8e8e 0x60e0c184bc905b 0x182e42483710c15) (w 0x104c16c8acd09b1 0x233c14480670c16 0x19e275873d149a 0x27d430584130e21))))) (q (q (q (q (w 0x1cf419589c70512 0x13ac294845713de 0x115c4f780668c17 0x1ccc30584eb0a52) (w 0x6f42a3406782c6 0x8ec515849b0976 0x19c39a83910d32 0x13ac29681870c16)) (q (w 0x22a439c8747137a 0x19e0b1873302ee 0xc320bbc2791331 0x219c0334279856e) (w 0x13cc0f984dc80cf 0x23e40178a2b11ee 0x113c25a843d0936 0x182e174896a83e7))) (q (q (w 0x1a6618685991385 0x11aa433c2bd08c9 0x27744dd4197832e 0x1cdc45481630e66) (w 0x1ce40338749077e 0x29d414448f98e6a 0x25f416782c306b2 0x26f639e83b50766)) (q (w 0x40407f841711ed 0x59421e49bd937a 0xa2447b84530526 0xb3c161835506b2) (w 0x270e39e83b50766 0x222c1a189150809 0x1ccc31a86330b32 0x20f41a1491582c6)))) (q (q (q (w 0xadc4e7830d061e 0x23dc14b89151336 0x270c074810101fe 0x144439f89bd0816) (w 0xf4435c83b910d2 0x19c3a483bf0e6e 0x22a40b187330e72 0x23e43a087430e6a)) (q (w 0x1d0e1ac8aa48687 0x20f60b282970879 0x11344e1810111ee 0x1ae43a188690686) (w 0x1d241df873707a2 0x1ccc03383b90e72 0x10f21a1c8a902c6 0xa5c198844f13e2))) (q (q (w 0xb0c1aa88f70512 0x1cf41da83b3059e 0x1cd41a189ba91f3 0x165448089e68687) (w 0xa5c0b28117087a 0x4043a088f70db2 0x26f44e1841101d2 0x1d0c288837f0e7e)) (q (w 0xff448181630e66 0x1ae445487350686 0x1d241df83d10e6e 0xd0e03383b90e72) (w 0xc3235cc2d10339 0xa4454b474180c6 0x240e17782888e93 0x245622a82370a55)))))) (q (q (q (q (q (w 0x1ce443484eb14d6 0x1cdc1a188a900ce 0x13ac0c38a6a937b 0x26f439f85090e8e) (w 0x1ce403383431152 0x2b8451f47378e6e 0x27d44e18adb1306 0x298c39e886909d6)) (q (w 0x22cc1d783b08e73 0xee439c49838586 0x1cdc454834300ce 0x239a39cc1630e66) (w 0x28ac473c29702ca 0x137405e820d11ee 0xeba47bc8eb0766 0xd6414488f90662))) (q (q (w 0x126c24c88f706aa 0xebe39e85450a92 0x10e416784d103e5 0xa4422783050616) (w 0x13c439e89830512 0x1ce41d784f10e76 0xd0c03383b90e7a 0x22a40b187330e6e)) (q (w 0x7ce30c84ae80cf 0x26ea1a1c2930615 0x1022033c73500ce 0x228c12143af916e) (w 0x1ce610e843c8e6f 0x1cfc22982910a62 0xcf439a851110d2 0x58c39987230e8a)))) (q (q (q (w 0xddc144406780ce 0xc9c565886082c7 0x7ce0f98404867b 0x211a391c0f30749) (w 0x2ec09a473d8822 0xefc56040338066 0xb8c1b582048e7f 0x4340858173035a)) (q (w 0xbf41be8404835b 0xdae2fd861d040b 0x211e12b83d11139 0x2a9a434c24d04cd) (w 0x11da451c3bf111e 0x94429e48a98822 0x23e64da8aa691ef 0x14924c1c55f12c1))) (q (q (w 0x3dc2ad44498892 0x8ac25f452581ea 0x994103853a897f 0x74c2ab49bb84a6) (w 0x21d455349bd83a2 0xfa414449c3849e 0xfb620483e987da 0x9924ecc3c114f5)) (q (w 0x255a4eec2490452 0xcfc47249e787e2 0x7440e9814091cb 0x28ae117855c93fb) (w 0xec2106c20d0a91 0x28e2526c3b5017e 0x12ea51cca5d0822 0x3cc4844a63837a))))) (q (q (q (q (w 0x29be077811894d7 0x22cc53ac2910511 0x24242e6895c9167 0xf841d945cd84a2) (w 0x29ee198830494ef 0x21464b0819510a1 0x4e2546c87504cd 0xdc456840b98172)) (q (w 0x2472548c3b7076a 0x260c5534a97834a 0x24ac121498383c2 0x11dc33b84709257) (w 0x2b063178468954b 0xc3418482ab1521 0x56c0ac891c9597 0x258430c840682b3))) (q (q (w 0x7dc107852a82b7 0x2b3623c8474880f 0x71a492c925095d 0xadc2354ad18b66) (w 0x2b7e22084aa95b7 0x2b32570c1d7154d 0x2522566c4ad031a 0xd5453b49498526)) (q (w 0xab41854a778512 0x10ea571c3311332 0xa444574ae5889a 0x2ba6156829a95cf) (w 0x11da575c4570969 0x24fa576c47305d6 0x14443b9493f83b2 0x1ed428887f695df)))) (q (q (q (w 0x204045867295e3 0x1b8403e867e95e7 0x3b43604af395e6 0x1b3a57ac74f0dc2) (w 0x2bde3af86f101da 0x190a57cc49108e5 0xc6417d464383b2 0x1ad257ec79315f7)) (q (w 0x1eaa57fc6dd132e 0x22c36e4b018a22 0x3c31e4b038ed2 0x1bfa582c7eb0026) (w 0x543ac8013001e 0x3c009861a960f 0x2c2637580150dd6 0x3c00980150e01))) (q (q (w 0xbbc48b4b0b8ee2 0xe248bc4b7097a 0x29e414c4b0d852e 0x2c46208843e961f) (w 0xd6a589c4110875 0x253c2804b1586e2 0xf0436a44ff89fe 0x246c25e4501877e)) (q (w 0x1d541e086ba929f 0x2c6624684b6962f 0x2c6e2ae86230265 0x1f3217cc2b905f1) (w 0x140628086c507a2 0x22da58ec4eb0a8d 0x169c3124b1f89da 0x128617884a09643))))))))) (q (q (q (q (q (q (q (q (w 0x2412516c4e31459 0x11ec37745018a02 0x151c2508548920b 0x2c8e0dd8b088943) (w 0xbb445783e107e9 0x226a592c37707e6 0x226e36c86dd03b2 0x76154801d0081)) (q (w 0x1022593c2391191 0x7945844b298e22 0x134c20a4b2b83c6 0x9fc48d8a88965b) (w 0x123452388489513 0x151c592854a9093 0x2c9622684b6948f 0x298a55ec0f31579))) (q (q (w 0x1ac0814a638936 0x2ad622c8ab4965f 0x1022598c4590305 0x12342a34b339236) (w 0x2abe27c8aae966b 0x1b9259bc5110dc5 0xae41d34b398572 0x2cf61a282889677)) (q (w 0x278a59fc25b0a91 0x10444f44b4188da 0x57409f81ee93d3 0x2c42ac85ab0b7e) (w 0x72411f82430042 0x174c41a85c5038e 0x90a5a1c19504c6 0x20d42e281c900a6)))) (q (q (q (w 0x98c5a185d3168b 0x6545a24b43832a 0x2d1e0ca8466968b 0x2d2626d841112dd) (w 0x1b7412783b91135 0xc3c504489b8db6 0x5240ce805f05e6 0x1b6c52e847508ba)) (q (w 0x1bc436e86d903b2 0x249429d405f8882 0x102437383bf0632 0xb2417386e10dca) (w 0x1b640ec805f058a 0x1b7412784410de2 0xa2444d805f8db6 0x138c27584ed0dee))) (q (q (w 0x226e37886eb1692 0x136427781611611 0x275c58449258822 0x2d2e20884ef1693) (w 0x2d2c26d81f11691 0xb1456e4b4b8822 0x6ec0cd8a5d0c36 0xa4414b86eb1696)) (q (w 0xa241ab861a95bb 0x2b7423b8aed05a2 0xa4414b84110dd6 0x2c2422a843a95bb) (w 0x297424b8925924a 0x13b42778289058a 0x10443758add09b2 0x44c35a44978522))))) (q (q (q (q (w 0x129451181c30382 0x232256ec6f708f2 0x341ad4497892e 0x2d2e14482c90532) (w 0x2a1c1ac82d30c35 0xb540058298950f 0x11dc0dd8b48969b 0x9f414a8a8714ba)) (q (w 0x13bc27684970822 0x11545914b4f9192 0x2d2c4f68aed14ba 0x10443758b4f0512) (w 0x232427784ed092e 0x29740dd89249647 0x186a492c8c90822 0x10ec01b8b4b83ea))) (q (q (w 0xba417586fb00be 0xa24576892505ce 0x13bc27684e30dd6 0x17e20884e11192) (w 0x138402f82951695 0x17e37b84111646 0x232402f841113c5 0x125443988d280bf)) (q (w 0x136c0f889d71612 0x11da14ac41109d6 0x17c0cd84731682 0x21ce20888c9052a) (w 0x114c53c82190a61 0x2bb443984ed0512 0x7c44eb8b090336 0x232414a805f0dd6)))) (q (q (q (w 0x2bb454348738822 0x17c005849708ee 0x1c5c27088c9052a 0x2d2224bc41110e6) (w 0x136c27784970336 0x232414a805f10e6 0x113c144405f8822 0x9f451c4295891e)) (q (w 0x13bc279829508be 0x2c240f884db0e2e 0x1bac036819b14ba 0x20cc208843f0302) (w 0x125e33b819b80be 0x66c33bc14f0339 0x114c226889a90e7 0x125c1b984d50a0a))) (q (q (w 0x125e02f883310e6 0x304439c1650c35 0x226c24b84da9137 0x104421f85330336) (w 0x7d4439449780be 0xee42a54873887e 0x1bdc27588c89137 0x21cc27084db092e)) (q (w 0x66e02f84110336 0x60424a8a611611 0x11cc02f8833087e 0x243224bc4110336) (w 0x2843398af303b6 0x1104439893905a2 0x17c21f81571066 0x66c239847908ee)))))) (q (q (q (q (q (w 0x141426d86d90822 0x117c13f82b10566 0x17c419843f0302 0x70c0df814f0de2) (w 0x11cc24b8aed094a 0x2b7236cc4110336 0x1b9436d887300d6 0x1c5c26c835506ea)) (q (w 0x114c14484ed0e22 0x17c41986eb0db2 0x11dc15b8aed08e6 0x125e24b84110336) (w 0xa5458481f10e2d 0x604375849715f2 0x11cc02f8833087e 0x41202fc4110336))) (q (q (w 0xb34184419b80d6 0xfcc12e854c892f 0x21ce158845e8db3 0xe561c783950d49) (w 0xe5435883910fb5 0x1eac1cf86a0872b 0x135406081f6873f 0xe7c3dc40c1841e)) (q (w 0xe443c94395872a 0xe443ec439f8d3e 0xc3c20444d58d5e 0x249645b8308921b) (w 0x278e19a834715e5 0x2b8a543c05f0de5 0xb6440d4add84fa 0x116448b4ae384fa)))) (q (q (q (w 0x109c2118528922f 0x9ec002815c9613 0x112c31286270b4e 0x152a312c41b02e2) (w 0xbbc23a4b238926 0x13f627e82889683 0x72448c24d1121 0x13c450a401d82de)) (q (w 0x197600a865c942b 0x2a6a5a4c33115d5 0x109414a4a9b8502 0x1c9e1438726852b) (w 0x17aa326c41f0c99 0x54436c45eb84da 0x245e0a489168db3 0x562381c27d0e05))) (q (q (w 0x9442614159825a 0x2c1e3ac8b068987 0x141638b850509b5 0x40e005800d0205) (w 0x27ae419841113d5 0x12da5a5c2cd1595 0x117a5a7c423084a 0xb2a5a8c43b14f2)) (q (w 0x672165ca7707c2 0x2d4e239847100da 0x297403681b50339 0x29a42254b5591a6) (w 0x11cc57684a494d3 0x4c00a865096af 0x10fa3f7c7ef001e 0xb442a84b0f961e))))) (q (q (q (q (w 0xae41d44b598016 0x2d7615c846a96b7 0x11aa26fc4f509bd 0x13fc51946318c62) (w 0x213c04d4b5f8936 0x4c00a813a909f 0x4d25b0c421001e 0x167c2e74b63802a)) (q (w 0x117415886148b9f 0x1856158853088bb 0x19ca5b2c4790955 0x5845874b6783b6) (w 0xe94516853a961f 0x2da616688ce945b 0x1bcc5b5c05f0ddd 0x8d411b8b6096db))) (q (q (w 0x2dc61c2811a96df 0x98a4cac9950a91 0x4da131c1c90b66 0x1c125b9c015001e) (w 0x1e6c00a8013001e 0x2dd628687c28e0b 0x21945bbc0ed0d89 0x14343ad4b798232)) (q (w 0x654560886a96f7 0x2df628687b09583 0x1ef25bfc4eb0a55 0xbf25c0c7970572) (w 0x14343fa4b838862 0x2dde07d8b76970b 0x1c3a5c3c0810f45 0x2e260098015001e)))) (q (q (q (w 0x1d425c5c0ef0d75 0x2e3634d86db019e 0x2e3e0e4885510c9 0x187a5c4c7d11711) (w 0x1f840098015001e 0x2c1600a8b049723 0x224e0e4889305f5 0x2e3a5c9c2b708d1)) (q (w 0x1f44324b8f80fa 0x2e5e0ca8b8e972b 0x20e25ccc3390979 0xbfa41cc6650116) (w 0x7641334b9b8116 0x10b40b8844a973b 0x2e860458796973f 0x17aa5d1c08b1101))) (q (q (w 0x22c08d4ba585be 0x75c03e88f4974f 0x13a42e0864e9753 0x1dda2e0c20103de) (w 0x21ba5d5c95b102e 0x11ec5a349b5936a 0x1cde39b83a6975b 0x1424124822b1685)) (q (w 0x55c5a84baf8a0e 0x6340ce81c70292 0x104452e88d300da 0xfcc55387ba9763) (w 0x224430e86c31056 0x2ece3d783b90806 0x1daa5dac07d0231 0x12f40e78bb7954e))))))) (q (q (q (q (q (q (w 0x21925dcc973055a 0x1ea42e986e30b1e 0xc2403d83db1772 0x19b44158bb69773) (w 0x2ee436182510a7a 0xee40e78a5708f2 0xa2415684bd1666 0x25ce3d7891b12e6)) (q (w 0x27425dbc3c90bcd 0x48435049d184a6 0x2eee09186c29773 0x17a25dec5d3154d) (w 0x26e25dfc3cd0792 0xf345db439b8736 0x13942738b1a9373 0x5e453444e58a72))) (q (q (w 0x724010815c9637 0x48c3404bb7838e 0x12a415384049783 0x6a440944a9864a) (w 0x92c1248a2a9787 0x28ae0ec826710a6 0xf341e4831912a1 0x25744b084a9077e)) (q (w 0x176c46189011116 0x11ec13385d50bb2 0x2f1653c828892a3 0x2f1e2ab85a7176d) (w 0x16b431c8bc3176d 0xe5c17285e90bce 0x101420184450886 0x240444584af095a)))) (q (q (q (w 0x1eda221c5d90bb6 0x1ee440e85070822 0x16b6048866e888b 0x1b0a244c2e50911) (w 0xefc1e887a90e86 0x273c44446398772 0x2f2616689ce9787 0x2444335852114b5)) (q (w 0x1464536466b8a76 0x11aa28cc66b0a36 0x171431682431482 0x23c16783088cd7) (w 0x29b607b854e94b7 0x14aa5e5c2cd13a5 0xd1c25d4bcd889a 0x3ec4d34bcf8d02))) (q (q (w 0x269e15b82cd0f52 0x18e41da81011785 0x2f0e1df87a90772 0x1ea436183550e76) (w 0x138c1df83d109ba 0x11d423c85390a7a 0x175430288c3134e 0x93c3d782650ba6)) (q (w 0x233c13f897297a3 0x73c4374973866a 0x19b4155882b097a 0xa2414a85391066) (w 0x123c26d871709c6 0x93c469841108f2 0x21be4158a8e852b 0x2f0c37d82eb1331))))) (q (q (q (q (w 0xf44361844d0a66 0x2f4e512873a951f 0x284e3d78a13151e 0x2a3e2d682cf1111) (w 0xd6a5d9cbb31041 0x246a5eac4e10e2e 0x23645164bd7944a 0xca43814a2d9186)) (q (w 0x90c453811c97b3 0x7c15185e097b7 0xb8c027836f014a 0x45c20084030a76) (w 0x198c086810b0232 0x17142c585611116 0x3b41e882410b96 0x974384404f84a2))) (q (q (w 0x114458c40a584b6 0x152c52c83f285c7 0x11e444d458b8936 0x240444584ad0806) (w 0x17a22f0c5d90bb6 0x181c4ce4397872e 0x2f7652c83e0933b 0x3a407d83b50f51)) (q (w 0x2f861e0872297bf 0x15225f1c0ed0481 0x238c2984be589d6 0x14e427189ee97cf) (w 0x1ec43da8b2508f2 0x2fae045879297d3 0x1ed44718a25129d 0x2b2a5f6c7b10f5e)))) (q (q (q (w 0x1ec0458793134e 0x3ec3d480e90f5e 0x2d1c5398538934f 0x2fbe56d8aca94e7) (w 0x12aa536c0f514d9 0x29b42ab4bf188f6 0x2fd61df853a97e7 0x1cea5fbc4990511)) (q (w 0x114c2944bf989ee 0x2fee2758be507e6 0x2a925fec7b10f5e 0xb344548acb00d2) (w 0x1ebc03d808b0f26 0x2bf25ffc4110e6a 0x28fa57ec2b7059a 0x300613f82830e22))) (q (q (w 0x2b7a601c3e10a91 0x20c2ac4adf88f2 0x13c42a44c05810e 0x302624684ba980f) (w 0x75c3da8681068e 0x2f02605c1cf03b2 0x13c45e24c0d83ae 0xfbc3614bc58822)) (q (w 0x303e123824d17ca 0x28b242ac8550391 0x1492608c3bf01f6 0x304e08b811b0112) (w 0xb4c1448a711111 0x3a45ef897d0592 0x1ebc2228bff0232 0x103a538c81d0ea2)))))) (q (q (q (q (q (w 0x3d4205850503f2 0x19ac0e981d103da 0x6545a188790486 0x18e43d48a710f66) (w 0x142428c83b9077e 0x1ee438387ad0f02 0x17142c787350982 0x1eec12782650ba6)) (q (w 0x1cda60ac7ab0ea2 0x30543714c178572 0x306628387b8982b 0x1eda60dc5070f6d) (w 0x305660a8c199832 0x11dc49c80691595 0xce45478bc2983b 0x7640eb87b50d02))) (q (q (w 0xefc3d483d10d86 0x6545e34a8f8c72 0x29c429c87b30902 0x17542c788351186) (w 0x2a3c133851b0ba6 0x1c1c3d6881d0852 0xee439a822b045e 0x146431c83bf0f52)) (q (w 0x1d4412787b90dc6 0x146e3dd8c150f56 0xe6c547c9b913f9 0x2f0e2e98613154e) (w 0x21ac11f81d1081d 0x4643d980ab032a 0x20d42e28a710236 0x1e4c0458bc30b1e)))) (q (q (q (w 0x1eb43c086390a36 0x1304115822f0e0e 0xefc3d483b90e6a 0x1ee43718c150a32) (w 0x1eec3d58751049e 0x22ec608451b9832 0x17542e2863981f6 0x8dc38448bb8ba6)) (q (w 0x3342924bc3846a 0xe761ce8bbf1826 0xa2438483551405 0x1244247845908ae) (w 0x30463d784bb097a 0x2812609c4ed0a59 0x14f415b86630c0a 0x12ec22b8479119e))) (q (q (w 0x73c34083391732 0x22ec4508aa715c2 0x233e3d5824f077e 0x85c5e181b517a1) (w 0x115c2984bd18ea2 0x12cc2984b6996d2 0x129c5f3842916d2 0x12cc1138bd08967)) (q (w 0x3a42178bee8967 0x1ec44e181c700f6 0x1ecc509819510d6 0x174c41a862d0966) (w 0x93c3d781cf04ce 0x1cd446787a90f56 0x1d443dd851b0dc6 0xd540eb8bb28967))))) (q (q (q (q (w 0xce439d83310d02 0x1d443d78c11061e 0x25f439d4b698f56 0x11e407484130976) (w 0x230c53982431426 0x17540f685c50c5a 0x1ebc13288790ba6 0x233c3d487ab049e)) (q (w 0x71a43cc7b3032a 0x3d4207815903a6 0x8fc12181fb01ee 0x65412788350b8a) (w 0x272e27689ca9427 0x2e6438184570512 0x174c57086810672 0x277c38481a11426))) (q (q (w 0x89c5f384290826 0x2da43d9891710f2 0x129c46787a90966 0x1d443d787ad0f02) (w 0x1b8c260851b0f76 0x6fc23a44b38e6a 0x25442344879836a 0x18b40ca847b168a)) (q (w 0x93c0ec82670ba6 0xee423c89b4919f 0x4640c68bdf08ea 0x99c2e9858f04c6) (w 0xc3c5664263849e 0x1ec4d384971386 0x176448085d30c0a 0xb3412781d904ce)))) (q (q (q (w 0x89426b895492a3 0x324074822708ee 0x4641318157031a 0x25440e589210236) (w 0x1ea446787b3059a 0x174c45d858f106a 0x12cc3da81d904ce 0x1eec12787ad0f02)) (q (w 0x1cd43d586e30ea2 0xd9405985c08967 0x230c12083a50a76 0x21942c888a511b2) (w 0x98a059c3bf01f6 0x10c411482ff056e 0x15f42d080d502b2 0x72c07a80230012))) (q (q (w 0x163c41a88d50232 0x220c2e98193031e 0x1eb43c082671242 0x12cc3c9808b0e0e) (w 0x145426086e30e6a 0x1d443dd824f0a36 0xd544f084dc81eb 0x1686144815989da)) (q (w 0x3044340833f068a 0x1ebc07a81cf03ae 0x1e4c04580b30f52 0x130437187350966) (w 0x1eec127851b0a2a 0x19aa07ac7510f56 0x10bc3618a5907c6 0x29cc5f480ed08f2)))))))) (q (q (q (q (q (q (q (w 0x18b44618119039a 0x174c2ea858f106a 0x1ebc113821704ca 0x65449081cf094e) (w 0x2cc3d480f50f66 0x1cd425987930116 0x146c28a84c10dc6 0x1d443d587bb049e)) (q (w 0x12f424e8a948b83 0xcfc59e449d8976 0x304c24ec49d1177 0x10a420989df0e12) (w 0x1ebc48b85c117ce 0x24840e784a70a36 0x6544918681049e 0x1d443dd80f50f66))) (q (q (w 0x1b8c25987930116 0xee45ef40f58e6a 0x46457e86650b83 0x1ecc2c788d51116) (w 0x99c42885d30bb6 0x3d43da81d90632 0x1e4c04580b30f52 0x130437187350966)) (q (w 0x1eec127851b0a2a 0x8fa059c7510f56 0x2c40ef40f5832a 0x2f9a0efc243047e) (w 0x14345f444b38a1a 0x248e12785d51186 0x89c4d3c8fb17cd 0x2f0c0f1812a936b)))) (q (q (q (w 0x12cc3b5851b0472 0x1dac05987b70a36 0x2c945be412b8f6a 0x1edc28d8bc30922) (w 0x1ed409589a70166 0x4ae3b580b30a36 0x20c056831f1089 0x28143328241010e)) (q (w 0x3ec43288251146 0x18142e2858f077e 0x99c2ed888b0ba6 0x2bf2259c24f03b2) (w 0x1012422c2cd17d6 0xc643328119073a 0x2544131439d8116 0x8e4350839d0f26))) (q (q (w 0x146c3d68781044e 0x21142ed888b0b1e 0x1c1c23084b30f52 0x76413385d311aa) (w 0x1cd43a887bb049e 0x30429642638f56 0x3a40ab822512aa 0x46c08c81cb0192)) (q (w 0x20d42c7851b12a2 0x1ea412782670ba6 0x1eac3dd84610966 0xe760ec87070ea2) (w 0x22c33285c10231 0x2114131839d0f26 0x235444584b30f52 0x99c2e985db0b1e))))) (q (q (q (q (w 0x1c1c230812b03b2 0x1d443dd824f0f56 0x4ae371876b0e6a 0x78c435807d0d01) (w 0x174c4918835039e 0x93c1138bc304ca 0x1edc28d87510f76 0x2f7a131c7b50166)) (q (w 0x98c4d3439d856e 0x1cd43d980b30a36 0x1b8c09587b3119e 0x1eac3a887ad0f02) (w 0x2ce3b587350f76 0x23ea095c0d71111 0x10445304263963a 0x90c4fb83a68967))) (q (q (w 0x99c2e985c50c0a 0x1ea44bb86c3049a 0xee43d783e107e6 0x17061a2894c8a37) (w 0x222605984b31835 0x296438481b7148d 0x2d544698c0905c6 0x222460d848d0f5e)) (q (w 0x222605987b9103a 0x1e4c46986b914b9 0x110c255831908f2 0x174c2ec88351202) (w 0x10a423087ad0f02 0x15242498bc48887 0x93436183f30a96 0x11042218267048e)))) (q (q (q (w 0x1c240b0843b14f2 0x76429987510f5e 0xe5a221c4b30822 0x1004515831f064a) (w 0xee444585d30a46 0x71c2a585b9106a 0x234c0ab818d036e 0x110c0a4849516a2)) (q (w 0x1c1c3d687810822 0x1ed40ec87b90ea2 0x1eac444881d1836 0x1ee439a80b30ed6) (w 0x110e03e86e2872f 0xb7417b85ed0579 0x10144ec846b0b52 0x18b45a2888b176e))) (q (q (w 0x176c1178521106a 0x24845a186c30ba6 0x1e0412380a504ce 0xb763a881950e0e) (w 0x222c13485210801 0x2d1c31a86331056 0x151c2a484790772 0x13cc530840b05ba)) (q (w 0xb7626087510296 0x222c20283ff168d 0x174c2ed85210c5a 0x122a17bc2671686) (w 0xb865a3846b05c2 0x16a45db85b5128a 0x92c2ae859b0c76 0x58421d840b05ee)))))) (q (q (q (q (q (w 0xb74384816908a2 0x1c1c3d68781175e 0x6543dc85330f56 0x130425384290ea2) (w 0x8bc2e281de85bb 0x6541338b430ba6 0x110c15c889285ef 0xc3c19886810f26)) (q (w 0x162c4a687a903c6 0x152c36183f307ca 0x126c17b8247049a 0x1e0426082dd0342) (w 0x1ee438387af0f5a 0x306c2148751032a 0x3c420742dd8f72 0xb82078c23f0486))) (q (q (w 0x18ec07885c91282 0x96c2ae840b0d86 0x1c1c3d681f914c2 0x13043a881950a66) (w 0x18d4437818a81e3 0xa642058b47008a 0x10ec21e8479131a 0x58425b84bd1732)) (q (w 0xd1425e404588a2 0x12644b5418b889e 0x3c426e85470a92 0x11438481f109e6) (w 0x62c25387510f5e 0x1264278828881e3 0x1b0c1f9854b0a92 0xa663d78247049a)))) (q (q (q (w 0x1ea44bb83b9182d 0xa242788a150a8a 0xce419f825d0f26 0x3c424d84bb148e) (w 0x1d440ca87af0532 0x1a0460d80f18316 0x73c0eb81d303a2 0x20743d987b905ba)) (q (w 0x11fc28f84aa8533 0x141c48082f71686 0xb760ec82670bb2 0x11e429089c10a95) (w 0x222c2e98b4704d2 0x16d42dc8835128a 0x188c2d48133176e 0x13040ca855d0b36))) (q (q (w 0xa4415b830685c3 0x152c20583f308d6 0x1ec0ab847916a2 0x21ac0e381d50f26) (w 0x18b4480830f0632 0x174c2ec85e1106a 0xb840b4822f04d2 0x91c0ec81950f5e)) (q (w 0x93436182490496 0x1ee43da842905ba 0x1e043d687070ea2 0x1ecc40e82991836) (w 0x1eac3b587b9072e 0x30220eac7350166 0x100c5e1830f037a 0x99c2ed888b0b4a))))) (q (q (q (q (w 0x2c744fa82470772 0xa663d888fb091a 0x14b420182270ca9 0x1ea427b86c30782) (w 0x290c14480a5048e 0xc3c19f8459148e 0x302458c8a590d02 0x123414c81cf03ae)) (q (w 0x287446842998f5e 0x99c2e988fb0b8a 0x16945198bc285c3 0xcfe12388fb09d6) (w 0x16940f6822710ed 0x65447d875111a2 0x104c19f83458ea2 0xa663d882990f66))) (q (q (w 0x6f419fcbc30a61 0x100c113882c872f 0x152c52383b90c2a 0x2c6418781cf072e) (w 0x11343d7848d10fa 0x130428943978532 0x2c421d855b02aa 0x90c11f81570042)) (q (w 0x20d42e28b45038e 0x10a413389210ba6 0x11438443ff832a 0x75c59286810936) (w 0x1c1c3c083ff039e 0x113455585150ea2 0x2fe436c40458f66 0x126c37d8a5713da)))) (q (q (q (w 0x5544eb84390e12 0x91c12686c317fa 0x11345558397008a 0x1d443d782990852) (w 0x1c9c1fa42998f56 0xee43328793059a 0x125448389f505d2 0x169411b8bc3014a)) (q (w 0x1ed43d8850d0f6e 0x91c13385db1116 0x6dc46943978f56 0xfd62d28bc3092a) (w 0x13e4229851b0a89 0xe5c55b87091556 0x1cd414c87b503b2 0x7543a8876b0166))) (q (q (w 0x15044ba84aa8887 0x24045e1844308f2 0x76412382670bb2 0x2cc0ea82990f6a) (w 0x1b8a221c76b0e6a 0x122e361875101da 0x2f843d488450dc5 0x1b0c2458241099a)) (q (w 0x1edc221825d120e 0x2354302839707ea 0x91c13385d30b8a 0x1ed40ec87ab0ea2) (w 0x1cd43b581d50532 0x16943db43978166 0xfd63d88bc30a1a 0x1ec41fa849504c5))))))) (q (q (q (q (q (q (w 0x13e455b870884c7 0x171c25543f58a8e 0x176448083f508f2 0xfcc4ab44439786) (w 0xcfc22985238512 0x93436183f50926 0x1d443d7844304ce 0x1e4c1488738867f)) (q (w 0x99c2f083190a62 0xe9a221c45303b2 0x71c0c9823d0bd6 0xe64148843d02ae) (w 0xc6418f84010f26 0x178441a86051116 0x9a435085d30bb6 0x1d443d682270472))) (q (q (w 0x14c4229829d03b2 0x93436183e50f52 0xee428d84530886 0x98c19f84950a96) (w 0x1eac3a88461072e 0x75414c87b503b2 0x64e39a876b0166 0x98e3d8841305c1)) (q (w 0xc6436180f30579 0x12bc052846b08fa 0x110422a84cb0956 0x98c21483ff0bc6) (w 0x2c42ac85550bde 0x71c121823f0042 0x17143168b451202 0x24842e985d9106a)))) (q (q (q (w 0x1c1c3c0824704ce 0x1ecc0ca81d90a2a 0xf944f242e18ea2 0x23ec2758c0117ca) (w 0x104c131824d0d86 0x1ed40ec87af0f62 0xfd2131c7b3032a 0x110448084ab08f2)) (q (w 0x1e0413383ff0bb2 0x1ecc0ec85150e0e 0x128219fc2e10ea2 0x5544eb870909f2) (w 0xcfc12686c317fa 0x1ed417082630852 0xcfe3a887ab0532 0x23423580fb0579))) (q (q (w 0x178c2ba85ef0996 0xc6419385590aaa 0x12bc01080b108fa 0x71c121823f0956) (w 0x17143168b451202 0x174c2ec8441106a 0x764133892107fe 0x14c2046c429032a)) (q (w 0x20d42e98269044e 0x76421d8157038e 0x293a1cbc2990f6a 0xe5e3d7839708a6) (w 0x9a425584a91635 0x20d444585d30c7e 0x29e429143998b72 0x127c1cc81c702ae))))) (q (q (q (q (w 0x2ff40aa839708f2 0x23412682490d86 0x98c214833f0342 0x64c3d9819505c2) (w 0x145414c87b503b2 0x1eb43c0873503aa 0x1eac3a887070f5e 0x293a046c0b30ed6)) (q (w 0x114c29840b38b82 0x8c53641938472 0xa5411581ee83ab 0x30140c681ed0b7e) (w 0x21941218241015a 0x130412780fb104a 0x10220f7c5c50b1e 0x25f4361891b07b6))) (q (q (w 0x2ffc08c80e901da 0x1e042c781ef0f52 0x1dac3a887070f5e 0x7be3718411011a) (w 0x62c59483410975 0x2b840e78681068e 0x1ebc0f785d3154e 0x1044046876b0ea2)) (q (w 0x14e428b84aa83df 0x230c4808bb108f2 0x174c2ea85d9106a 0x7bc3da81d9154e) (w 0x1ee43b58751049e 0x75c5e741ef903a 0x11e424082f7039e 0x23438387ad0f02)))) (q (q (q (w 0x98e3b58751049e 0x250433184e5168d 0x17242e281d303a2 0x65412782431386) (w 0xecc1aa8b32852b 0x3b43d486c307c6 0xa5407486e301f6 0xb743da8a8904c6)) (q (w 0x1e0426081ef0f66 0x23438387af0f5a 0x1ee43b58751049e 0x1eec39a881d0852) (w 0x21920f7c7b91836 0x2e545e042638116 0x2a9c0e28118852b 0x1cdc306882b0b32))) (q (q (w 0xee43d480fb140a 0x25cc4a982b7059a 0xa6612783351392 0x28b41a383b90811) (w 0x2b8447d81ed0d02 0x163c45285d30482 0x93c07d88650b22 0xa643c9808b0f62)) (q (w 0xf6c1ce82fe85bb 0x4640e5848b0862 0x174c2c7883511aa 0x2343b58751154e) (w 0x1cd4371808b0f76 0x123c4b3828885c3 0xd1c25e84bb08ae 0xb840e781d70d02)))))) (q (q (w 0xa643c982dd0f52 0x1dac3a887af0f62 0x1cd40f787bb011a 0x278c2b242998dc6) (w 0x174c1458793061e 0x99421e89530812 0x2714113821d1532 0x1ebc14c844d0a62)) (q (w 0x1d443dd824f011a 0xa6639a81ef0ed6 0x1b0c0f683c71459 0xb7607d82950482) (w 0x1ec1ed848b0231 0x17bc4970812 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(14,1188999232510689289),(21,109412682498185),(25,116009685147786),(34,5132066196709851485022255470575663),(37,1121528813870252208),(39,2535548817783202240660741470543901),(43,827043686533867342118183862342),(47,133606435250206),(51,46),(63,2951834876848101343249),(70,1835094),(73,936862535235272838),(82,1139514620849135702),(89,626470506366937860168507170961),(92,98416425255046),(96,16443400371),(120,2821375062122450025028510306109025066355621928),(122,11585037196439035723823),(129,10470252679),(149,689133765377704022),(153,194621209362531),(154,91819019944070),(155,94018043199622),(156,98416089710726),(157,124804368777350),(160,14905419600110310195234),(161,92918531571846),(162,95117554827398),(163,99515601338502),(170,16242262243),(172,136905506906325),(173,309519165923789313520106602544),(174,1324114368224616454),(177,1103507267864068296),(179,126455112851590),(187,9298244509318241714379),(193,1085495067505270953),(195,16712106153),(197,1085494517279621265),(201,136904701452441),(203,13355924648406880313355),(204,10994736881380184383498),(205,119860391796882),(206,11544125578),(207,15704883371),(214,25942769225122153660684405521167855167062856146970),(234,963137300016940955029874106391),(238,123616834470152191827386402),(239,6368958896100940945220405467365416),(244,16107577488),(245,2744635),(247,16913465430),(249,4169432588351825379376),(251,133052988022930),(258,106397794988025603334725646),(261,2434178864865468816020628893401122),(262,1139544860908757171),(266,9335169527061367455956),(305,10551947481162623344671),(316,113812742193227),(317,14499591248083033849922),(330,708169710341278354127226003487),(332,138554640261206),(350,12175256455500821782538),(351,12175328513094859710474),(352,12175328519691929477130),(357,76473524235186243129000075),(363,8634067138824709456076),(366,4650132816071317655675537038557084100671692831),(368,9298145358098628993072),(369,9335137998015349260457),(379,708172735165161112557106937887),(380,12322906976431257542726),(414,4169450602750334599185),(417,936862535436583047),(418,5132066192171693612011921535893551),(425,12470512451469814947858),(437,15938423776683032698894),(458,136354475475033),(461,1585333595798102089),(463,927825092632322126),(471,1026944424864284879),(489,2028478672963555933725056765018140),(496,1139536064883155144),(497,1026942225773822109),(500,1026944424931295389),(502,1026944424058880157),(505,1139536064882999453),(511,21377048646848332356327996027207152134279357915170),(515,9187568547372878684306),(519,34458075442046894512341010),(521,15705358563),(522,16242229475),(523,127008761307271),(546,136355214286934),(548,62481017768964913116192491671568973864),(549,13282196222757367775272),(558,8855486620551492485288),(559,1117024664621220008),(579,2271899778577775247328590166507564),(580,2515288693821595332952751874785324),(581,10469687323),(587,1058466322915647630),(590,75264524628591469214933137),(593,76171219020335037466517712),(594,1135039063399170220),(596,13578388967448719925321),(601,1139544312159985845),(607,1441220608355999797),(609,4612203982417885093917),(618,8929233021562488823895),(623,8966135550450710519986),(628,13724918087124272185396),(637,16711852213),(638,9335156008563756302517),(639,9150688575525389566132),(640,1135030266030686301),(641,9298280542513038762185),(642,9298276039463032750258),(649,1837534626316075094),(652,4612231007314788229180),(658,123615100291544634567647238),(679,14351864145614343323654),(680,1035941727305842822),(681,14499438098204019736582),(682,14647012050793696149510),(683,14315123789751604543522),(684,14942159955973048975366),(685,15089733908562725388294),(686,15089887040847405711394),(687,3023169),(688,3514655),(689,3547451),(690,1860030631871299598),(693,3252489),(696,3318029),(697,3350797),(699,3481873),(700,3514641),(701,3547409),(703,3449113),(704,3547417),(708,3416349),(710,3547421),(711,3383583),(715,297135834677144667480610062360),(716,3547423),(717,14499591230488700059682),(718,14647165183078376472610),(719,14794739135668052885538),(720,9187573048775831814344),(721,1765477032278147158),(722,139104933011640),(723,3186983),(726,1040445877024596103),(727,3219755),(729,2629935),(731,3481903),(733,3547439),(734,1080987619922919581),(738,3383611),(739,16711614569),(742,309519165923766777377276010522),(743,11695686131284848214050),(744,80273610948675),(750,4169432579004432842800),(751,3219811),(754,14647165200672710262850),(755,14942313105852063088706),(756,15052993570294320398402),(757,262473514573395310948597170186),(758,3219787),(761,134156727763129),(763,3481935),(764,3514703),(767,3383639),(768,3449175),(770,3383643),(771,2842911),(773,1026942225236975816),(775,1139547611231568050),(776,80273610948709),(778,136903225057464),(780,3023201),(781,80273610948638),(783,1035908187906162790),(786,36271648864107700828045351),(790,3383659),(791,2973999),(792,1562807901146923050),(796,8458542304514273450104985848602655),(798,1089951383434608754),(801,1661890389269217327),(802,1080944184179867760),(806,297140974714950986839901093940),(808,1116972981198831736),(809,1053922586415644778),(811,11585118278274758623261),(812,114363102478351),(813,3449209),(814,1026919683100868776),(815,4612208486017445355549),(816,9187577560622601748679),(818,1585329197751697487),(819,4169450593402942357552),(820,1089992070801252557),(821,1022604971449958754996294475818),(823,1040445877024571527),(826,190767348006926),(827,12148105354),(844,15975812724019299606550),(875,282270278151781429998077952006),(892,1058460275534053515),(893,1121528814205984976),(895,80273610948666),(896,80273610948672),(897,1035948324778795213),(898,927840490828922958),(900,98967590600790),(903,1008886590141939808),(904,133605831188693),(905,7822338331537795268742),(907,133605831123122),(909,2951834876848101343246),(911,2914918868503522131982),(913,12765561280206010277917),(915,1139547611030405333),(917,1135006073687965820),(918,1121529913046376658),(923,27808651491857247890653210),(925,1085492868750647503),(926,614091710584585833374241325254),(927,37782510941183410327478320),(928,932356186828923019),(929,1094495670428213395),(932,1121523315976560841),(1015,1116991675178483832),(1017,2031674),(1033,13429788191944845393964),(1034,7583703057),(1035,9664602161),(1036,12322934001327489499206),(1037,113813011112078),(1038,2031846),(1039,2629919),(1040,1058466873409683663),(1041,157784281153584),(1042,1288079525166702614),(1043,1288165847500521494),(1044,94017909022854),(1045,3547457),(1047,157784281120816),(1048,1008859099196284955),(1049,1094503917638443206),(1050,3383599),(1051,194065882890262),(1052,34155733486838173420216342),(1053,3579064711049407283214),(1054,127558852665479),(1055,8855473062466563088465),(1056,16309330098),(1057,3579064711049407315990),(1059,4612122915974116933661),(1060,1139543212648267957),(1061,1026937277300465809),(1062,136355146186839),(1063,13614057440757258764296),(1064,309519165923712734181814820878),(1065,1441214007528063023),(1066,1292559484488859662),(1067,8855139778499468304443),(1068,96722109052197495596605496),(1069,136355548889175),(1070,16644833376),(1071,15435751482),(1072,1585329197751664657),(1073,16643711040),(1074,1288079525166702606),(1075,7343049349592778218679346689310730),(1076,1441187618846277661),(1077,11142315338119512449038),(1078,1360145914559447054),(1080,166578092195854),(1081,1117024664621293736),(1082,1445688469694529562),(1084,129206173704365),(1085,995363693812990016),(1087,2398346971951317434382),(1088,1771099121151404851214),(1089,2398346971950243561486),(1090,4612172460518827057181),(1091,136905574195401),(1093,3514721),(1094,2892097),(1095,176478126571600),(1096,29319845686888028321480733),(1097,24181431311148993462222862),(1098,24181431293134594952708110),(1099,157786428899408),(1100,3121473),(1101,139104060145757),(1102,3579082729848245289008),(1103,707150362641645626),(1104,616566985867709923647262564411),(1105,37782510941179012280967216),(1106,3416379),(1107,2580767),(1108,1094503917571096746),(1109,1134987379708313724),(1110,8412728729038447321295),(1111,1139536065151606984),(1112,942110),(1113,626467483757186866425871523994),(1114,16980418716),(1115,1026944424327389391),(1116,1013426478417297472),(1117,1085492868750647441),(1118,16980418780),(1119,16913465468),(1120,2892119),(1121,3416445),(1122,14315123807345938333762),(1123,16980418748),(1124,2031646),(1125,3579064711052628901902),(1126,1982528),(1127,2535581007247792759327058047754287),(1128,1139547611231699122),(1129,1094504467595583658),(1130,3383631),(1131,2892111),(1132,3416411),(1133,1139547611097473208),(1134,139104933011688),(1135,8634058125577939419334),(1136,2951834874649078054926),(1137,1121524407836917846),(1138,1139543210634641553),(1139,1085494517682217095),(1140,2031845),(1141,990912328639307915),(1142,1134992872366907451),(1143,1035913683047817277),(1144,1089956879381569597),(1145,26296534905575736283963406),(1146,2398328957551734079502),(1147,14020088505352482938909),(1148,37782916774043986845720624),(1149,1982567),(1150,126454307012635),(1151,16711983288),(1152,3481969),(1153,1067478470241165512),(1154,1053911039865626654),(1155,129206173802669),(1156,94905289007684416478355482),(1157,1441187618644942865),(1158,15101296721),(1159,101716705247376),(1160,4612208486566060326968),(1161,3121515),(1162,136905574113449),(1163,9298280541963685331113),(1164,226503757889592),(1165,1085492869623087313),(1166,2028404384168011861222355525255174),(1167,11142315338119445266446),(1168,2398346971951317467150),(1170,8412728724089839632526),(1171,936862532081139847),(1172,932356186828841099),(1173,1364623676401860634),(1174,9298167940976341516444),(1175,136347495784491),(1176,623997044324487280414646984908),(1177,129207784136843),(1178,129207784259693),(1179,1058466322848465038),(1180,129207784038539),(1181,1139543212648317098),(1182,9335079442422691348680),(1183,34156139369243293977493518),(1184,3481963),(1185,139104060407989),(1186,3416427),(1187,134706416476306),(1188,1085481323139809415),(1189,139102986403949),(1191,8892375604000980631728),(1193,132506252443855),(1194,1058466323049865370),(1196,131951059542065),(1197,1080943079768596527),(1198,14020088508102268911676),(1199,1040445877025054862),(1200,13577366650333239574576),(1201,1026944424931451080),(1202,702630265642000443),(1204,58828167438379),(1206,16710967353),(1207,9187577558973267345608),(1208,34156139261147557071765518),(1212,13577312604388260962352),(1213,1012721393541574235948121702410),(1214,1094498968963555482),(1215,1058466322915647686),(1216,1139544861244612796),(1217,37783101309046965024546833),(1218,1288077324264357913),(1219,2028466291749516060052333485178886),(1220,2213875024314985824270),(1221,123709823754443),(1222,127007620407462),(1223,1099011915513651410),(1224,1292566082363932698),(1225,26296350451642499535708185),(1226,139104597278893),(1227,1441220604597829661),(1228,9298244509318241714380),(1229,13356005721448725102666),(1230,86744375574962615928217629),(1231,3579064711049407315982),(1232,1288061931101593622),(1233,1292601816894627888),(1234,1121531012893655225),(1236,936862535235461264),(1237,114363102093451),(1238,3579082731499056414746),(1239,1103507267192979656),(1240,1292583126337929242),(1241,1139539913509396685),(1242,1121529355639111737),(1243,132506655146153),(1244,122408351372412926619615298),(1245,14020966716625669070901),(1246,117269494144196338226946082),(1247,29319698144468880494641177),(1249,4611978784841981575194),(1250,1121529914053189863),(1251,1121530463809020113),(1253,1121529913046425813),(1254,113813011087441),(1255,114363102478471),(1256,123617277192009961460531234),(1257,1085491219147604103),(1258,15906644173),(1259,136904701657257),(1260,29319808829428677921341469),(1261,15101239342),(1262,1441187618846318617),(1263,136905506963637),(1266,1099011914909565140),(1267,1139547609218121885),(1268,1099011915513651385),(1269,8966176093294126809288),(1270,1044962122311254216),(1271,136905574195431),(1272,936862535235461255),(1273,9335151511563212128460),(1274,1139547611231781084),(1276,11584965138294637936671),(1277,1418702609883824188),(1278,122105197422654854925770786),(1279,71032878431577794735104200),(1280,1058469622188753101),(1281,136905506832565),(1282,12765561280205473407007),(1283,623996742166823858302160109778),(1284,37783101295536166142435376),(1285,3579082725451138416654),(1286,623997044324487282064988283088),(1287,3514715),(1288,193528878342224),(1290,1139544312226996437),(1291,8707921672962785788108),(1292,626471413208890032881827225804),(1293,1139544312227045589),(1295,9335151509363786260680),(1296,3394610782210705539094),(1297,4612172457219889520669),(1298,1121529914053157077),(1299,1914091971287842864),(1300,282280554205720108030715330578),(1303,134156726722611),(1304,76473450461721297466007696),(1305,1139544862318100653),(1306,2398346976348290105366),(1307,9298240006267967611082),(1308,76171292834334579537576138),(1309,2434149150677748508063339809095720),(1310,13577366650333239771216),(1311,626472924366164552817562976456),(1312,120960976511003),(1313,76473745632148873740386504),(1314,12765709898993713274909),(1315,9335115476167445512380),(1316,1062978719844114637),(1317,7383693401798483610300883088785451),(1318,120960977551507),(1320,16712097973),(1321,14020088509751939129436),(1322,1085494518957547718),(1323,132506990485703),(1324,132506990485680),(1325,986402681496150155),(1326,1094504467595583690),(1327,127558852591785),(1328,139104530219189),(1329,1139543210836074669),(1330,1085496717980950733),(1331,1585329197751664719),(1332,2434149150677748454006948261855266),(1333,94905289007702009469853725),(1334,117570471193471488694116358),(1335,1288079523287638030),(1336,5801383238354777792080954029424671),(1338,8523422699330979070151),(1339,76473524235186243397812378),(1340,127008761258150),(1341,1085481323207401670),(1342,1585335794821431325),(1343,73450951463264434129682638),(1344,3579082725447916797974),(1345,1089992070801293514),(1346,1090000317541212365),(1347,129208119345182),(1348,76171219020334487710736585),(1349,120960977158219),(1350,2398346977998698528794),(1351,170157800778040553344717729201773397532706),(1352,8412701700842472407194),(1353,1085496717980852429),(1355,16616688737389691836617105506075492358),(1356,76171514204273961842016477),(1357,1135044011537342665),(1358,72846451646456524242059469),(1359,626472924476876542457211945160),(1360,5801442612927300169785577878724622),(1361,1441220604597854264),(1362,129207784521866),(1363,1441220604597854256),(1364,136905372786914),(1365,139104932921525),(1366,10883876259756947619846),(1367,16980582581),(1368,1139540462862180509),(1369,1139539913106366621),(1370,16712081577),(1371,16711999657),(1372,139104932921557),(1373,1139547611097555113),(1374,11621863147636018077725),(1375,130306826453197),(1376,32644945066125572801159182),(1377,1094498968963268755),(1378,16712007833),(1379,76473745663678469782593736),(1380,136905574121529),(1381,8412701699742960402574),(1383,199567870722128),(1384,1445681871819456550),(1385,16712106137),(1386,8412701696994047139994),(1387,936862535503929483),(1388,1040445877025063113),(1389,1630414672719790122),(1390,9298244509316563935374),(1391,1657454970637525040),(1392,11806479192865622056977),(1393,8634058125027780444298),(1394,1121528813870399654),(1395,76473081513331774044364999),(1396,128108541304966),(1397,1121528814205796553),(1398,129207784546474),(1399,15435751488),(1400,16108011632),(1401,113259361722383),(1402,113260167282715),(1403,131951865233435),(1404,1085496717980573866),(1405,12322934001327489499150),(1407,1441237651054592030),(1408,15033229408),(1409,113253993013263),(1410,8929251051358054056050),(1411,98967590600762),(1412,2040037),(1413,98967590600768),(1414,69823103782471361639809159),(1415,1040455772562333830),(1416,1094503917571063974),(1417,1094503917638443174),(1418,121510666330258),(1419,1008892084679827514),(1422,1139547611231781052),(1423,75264672270106852683555023),(1424,2957607),(1425,1139539913106628796),(1426,1121528814205984944),(1427,12416393246),(1428,1094498969366208720),(1429,1085466478122246174),(1430,134705611301043),(1431,111610900471954),(1432,1121528812326559913),(1433,1085492869623152852),(1434,1139544862318485692),(1435,843806),(1436,981843547941068830),(1437,12765628834750780792858),(1439,1139544860908757149),(1440,1058460825156141226),(1441,155186539809360769894013406616960666820642),(1443,13355929156955920621615),(1444,1121528814205788361),(1445,8670996655768945770638),(1446,8043708269824413597895),(1447,16175112368),(1448,9150666051479267508390),(1449,129758144512172),(1451,9298240006267967209642),(1452,1058472370161959051),(1453,12765628834200420999194),(1454,13355924648408021327914),(1455,76473708765689468830515373),(1456,124806650757288),(1457,68915413320611904489603206),(1458,1657454962584387632),(1459,648580472037040158),(1461,133606165790750),(1462,127001244287006),(1463,136904432885932),(1464,1288077326948753422),(1465,8412526040113959207050),(1466,126458467868762),(1467,981870484633411611),(1468,10552519480646496935950),(1469,15435980858),(1471,1139547611231748280),(1472,8265123242997524987979),(1473,12322888955985366671374),(1474,128658296430698),(1475,8929151935873978343439),(1476,1008905284121591904),(1477,702611573541429275),(1478,10201022487),(1479,27505239328232134907518993),(1480,1035926881885814886),(1481,1630414672786972714),(1482,10551947470166701629457),(1483,32342123247851515010080785),(1484,1085495067438088337),(1485,12322780866295170981919),(1486,1441214007528095791),(1487,1621361843598065703),(1488,8265069139324829949967),(1489,2914801762269296582678),(1490,262473514905463726972644950026),(1491,1288072927291629590),(1492,2398328957001978265617),(1493,131951059410991),(1494,109412398870107956040917039),(1498,1288055334031802385),(1499,91284746525813397331984424),(1500,123705594920984),(1501,123704789614620),(1502,1855551770315939888),(1503,123315045737123898500644930),(1505,136901614207062),(1507,50180425894263872336332128754988285986),(1508,1058466322915647623),(1509,8892389113150192607367),(1510,1121530463808970936),(1513,75264598474125008059375823),(1514,1094498968896159890),(1515,75264598474125008059506897),(1516,1035951624051876045),(1517,18136064199188363872485390),(1518,76473450484243694521901232),(1519,8117477166839891222555),(1520,12765583798204147130397),(1521,11584825526706189361181),(1522,1139547611231649980),(1526,75264598402037169666179158),(1528,13577366650333239771184),(1529,16616688732437931716369072554770653190),(1530,14020088509750865256508),(1531,9335137999114659856584),(1532,76473745672688417816322255),(1533,76473745663675721003270301),(1535,73450914551755282070102031),(1537,9335151504965135564988),(1538,122406174417886809864421391),(1539,1139544311153205436),(1540,1139543212648169648),(1541,76473229073697138310258735),(1542,8301741945594157867055),(1543,626472924476804406787445334075),(1545,136905506857144),(1548,16644980822),(1550,71032804635591001771688075)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2386730,get4 s2386730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2386730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b445b83551041 0xd063d782f7067f 0x1ea41a082e10f25 0x2343d888fb05ba) (w 0x163c2ea86e3049e 0x76455385d30b8a 0x1eec39a82990f6a 0x1c8a170c76b0ea2)) (q (w 0x1b0c3db84cd078e 0x3ec14a82dd0482 0x72c011852485bb 0x2ffc28988830232) (w 0x1d4438387810982 0x1a021a0c4290e6a 0x22b419b8bdf176a 0x1d443d782cd05ee))) (q (q (w 0x1024281828885ef 0x46424583db0b7a 0x2a1417b87930116 0xb8416e87a90682) (w 0x163c41a85c50c0a 0x76455385d30baa 0x1ebc37182990f6a 0x1d443dd824f011a)) (q (w 0x1cd40f785150ed6 0x122c1ed8bde8533 0x1f443542dd8ea2 0x1b0c0918681181a) (w 0x20d42e2824301da 0x127438442e1832a 0x245c20989df1652 0x2fb43da83470852)))) (q (q (q (w 0x2b840e781d90d02 0x1ebc17085d3154e 0x1d443dd824f011a 0xa643d981ef0ed6) (w 0x2c940e783fe8683 0x2eb423c87b511c6 0x1ec426284cb0a72 0x18b428688c3047e)) (q (w 0x1e042e985d50b8a 0x65428a824f0e0e 0x26d21cbc7b30ea2 0xe5c553826503b2) (w 0x1d443dd824f0f6e 0x7be14c81ef0ed6 0x1cd40f783410dc5 0x8c45dc86c283df))) (q (q (w 0xa661338269049a 0x156c2fe850706a5 0xea45028363015e 0x1e4c19b8309056e) (w 0x20c04580870d02 0x21944128b9500f6 0x163c383878101f6 0xa642e986e30c0a)) (q (w 0x1ee40f7808d1816 0x2be3a887350ed6 0x21c12480ad0dad 0x209412182450106) (w 0x141c37180fb10ca 0x1c1c3c0858f0b8a 0x2eea056c751032a 0x2e3c1338681049a))))) (q (q (q (q (w 0x1c2422d82888683 0x126c2098a611652 0x12ec25e88e501e2 0x7443da8681068e) (w 0x73c0ec81d703a6 0x1ebc28387b70682 0x174c3a88195011a 0x1cd405787b3015a)) (q (w 0x1b8c3b581ef0f72 0x2be0fa8ac2815b 0x141c22287b714e2 0x163c04683d90f72) (w 0x7bc05687a90ba6 0x22c492879281e3 0x11a443582b700f6 0x1b0c2788479181a))) (q (q (w 0x91c12689810a96 0x65428387b705c2 0x1d443d780f10f66 0xf6439a876b0f72) (w 0x7bc04680ad0f52 0x1b8c2e9862d106a 0xd061a3840881e3 0x7640eb87b50d02)) (q (w 0x1ea41ec80f10532 0x1d443dc8735015a 0x2b60f7808d0ed6 0xadc20483b91409) (w 0x1e4c34083370612 0x1cd403d808b00fa 0x163c3a886e310ca 0x3c604687a90c0a)))) (q (q (q (w 0xbec08c82b705b9 0x10243c9830f0116 0x1cd437183d905ee 0xb7660782e08533) (w 0x13dc23c8b931505 0xb861ec89810a96 0x1b0c3d889d70149 0x90c33580ed081a)) (q (w 0x1edc0aa82e1048e 0xa643d9819505ba 0x3c41ec86e30e6a 0x163c2e288d50c5a) (w 0x7bc046876b0ea2 0x185420440a5815a 0xfbc4f38b230512 0x91c12682270d86))) (q (q (w 0x302c3d7826704d2 0x2343b587510e6a 0x1143d840f183de 0x99c0ec87b5068a) (w 0x1e417940458f66 0x13e414488b70e12 0xfbc3d7854d09ee 0xae423c87930e92)) (q (w 0xea45a389d7056e 0x23ec26684cb0f62 0x229446c8945048a 0x1b8c14a80fb0b22) (w 0x114123824d0d86 0x2343b587b702aa 0x1cd40ca81ef0f52 0x174c07887b30ea2)))))) (q (q (q (q (q (w 0x1ed203cc0ad014a 0x7641138413179a 0x303c1338265008a 0x1dac3a8807909d6) (w 0x174c07881ef011a 0x1e639a80ad014a 0xa5624d8bc311b5 0x554209842917d9)) (q (w 0x99c02281cf03b2 0x174c078808d0ed6 0x2b40f78735014a 0x5b41528a68808b) (w 0x23ec0e384ab095a 0x30342dd87b504d2 0x1b0c31a8479052a 0x92460782e10a96))) (q (q (w 0x114123824b049a 0x14543b587070f5a 0x65404683d90c7e 0x1d440f780790e6a) (w 0x2942e980f10f66 0x24ac4354045815a 0x2040e44079832a 0x143c406408d83ae)) (q (w 0x142c3e540a58a16 0x3c61be82fc815b 0x1a4a0f7c28b0879 0x11445cc42958a16) (w 0xb7618f864c8533 0xb862aa858301f9 0x220217bc50d0ff5 0x207c08c434580fa)))) (q (q (q (w 0x10041c18836868f 0xdfc5104353935a 0xbf21a9c35306f6 0x166446a836396e2) (w 0x23821bdc61d0c26 0xdec202837f06fa 0x9662e7825886f7 0x2c921bec07d1105)) (q (w 0xdf21cbc1c1037a 0x55c0f7437d83ae 0xe660678ba683df 0x14b21cec01316e5) (w 0x279211dc4f90476 0x157c25543f589d6 0x10363f58b0487ff 0x110e0eb80811241))) (q (q (w 0x25e2222ca270b29 0x1864332445b83b2 0xefc341446188b6 0x95c40544818d2a) (w 0x2674537448b8d9e 0xf3c1e585e8893f 0x132e07d83528943 0x1a2a266c5110f85)) (q (w 0x3cc36044e58a22 0x14443e945038f2a 0xf0428586d28a2f 0x148e2b5856e8a37) (w 0x172c13381c50485 0x113429841c58bb6 0x2440b28b0c8a8f 0x1972021c04301b2))))) (q (q (q (q (w 0x13dc296454d841e 0x15ae0eb8b968aab 0x200a2b7c3bf0995 0x79414c4575925e) (w 0x7e60fc89fc8533 0x3062103c2070a71 0x35c30d4583814a 0x104c0b2813a81af)) (q (w 0x1e7c23d87a08b17 0x97412d8b068b7f 0x1ec428787f88b83 0xefc3e245cf91f6) (w 0x6544fc45e1900a 0x17f61e086bc8bc7 0xe7230cc2390a8d 0x188e0c2861b836a))) (q (q (w 0x2f5232ac0ed0231 0x1a32350c65d002a 0x1ae63ae86ef172a 0x1b661e0889714dd) (w 0x2f52383cb670de1 0x29ac3e547358cba 0x1d8c40188110da6 0x1d3c435879e8e73)) (q (w 0x1d7c0ca87fe8f57 0x1d3c04586da8f5b 0x63423c89708f5f 0x1ae635c87c48f73) (w 0x146c2658b8b06a5 0x545b0873486a7 0x142c06786b08a37 0x1e7428687a28e6b)))) (q (q (q (w 0x1e942858792905b 0x1fbc28587088f27 0x16642bd8aa0906f 0x21be2868778908b) (w 0x2972056c0ad0f51 0x261243bc8a90376 0x268243ec69f15ea 0xf443674889819e)) (q (w 0xe443dd48979016 0xa5434048e18d66 0x133626687a8852b 0x1a063dd85110ff9) (w 0x14443d4c3910d51 0x1b4c28586c28f77 0x216e42d87b491c7 0x23963d385bf0a79))) (q (q (w 0x181e08c86071675 0x2d4a48bc65d11a1 0x3ec3e64923891a 0x3ec33c49258eca) (w 0x46c08b807d0d06 0x141c28487f89257 0x1e8c18d86908a13 0x204402786d2925f)) (q (w 0x1d8c3c787250fda 0x1d940ca8804809f 0x142417b880c929b 0x22c18c883a85ef) (w 0x254628687f69077 0x2d8a4abc50d0ff9 0x7da4b3c013001e 0x2c5c3a9496b841e))))))) (q (q (q (q (q (q (w 0x1aec077875292e3 0x25d608c8b7912e7 0x24221a9c3530f95 0x72a4bbc591114a) (w 0x18fc2dd88d51706 0xdc0b349798c92 0x26761668aa49303 0x269e4d088250d89)) (q (w 0x6160b081850875 0x7224dac13708ed 0x14443d9487190e2 0xe443da47b38fea) (w 0xc9c36749c18d5a 0x144436149c98ce2 0xe443a846c38d96 0x11ec44249e18d36))) (q (q (w 0x278e55e8656910b 0x2a224f3cb870d21 0xa1454e49f78502 0xf9e1f38a18850b) (w 0x2d7a4fcc41b14d1 0x10742434a05829e 0x122620e8488890f 0xf9a24ec1510939)) (q (w 0x78c24e43e789e2 0xe760dd839c893b 0x2792509c47b0fa9 0x25dc08c4a1987b2) (w 0x1b4403e8a6e92ef 0x287637986910f92 0x1732428c31d10a1 0x286445e45cd81e6)))) (q (q (q (w 0x1d52143c427050e 0x1bd21c7c751071e 0x1bb2027c7db009e 0x1d6c35486cb1112) (w 0xefc20047518f62 0xaf62f882bc9433 0x28863fb81db0d15 0x18141208a2f0e45)) (q (w 0x76c42847238b8a 0x289e1288be290a3 0x1ad437283c70b99 0x21c22e6c6db0dde) (w 0x17343784a2b80fa 0x16a4001815c8b9b 0xe098859b081e 0xc20c841d168d))) (q (q (w 0x7340d581fd02d6 0x65443585e30486 0x22944a285b70007 0x4c607d85910b2a) (w 0x1b820b5c86d0ddd 0xe3c3b141fd90fa 0x22c0988262871f 0x21b609b8b568833)) (q (w 0x2b5243ec2cd1499 0x2b441334a2d8202 0x293e4158852945f 0x293a37cc08f0df1) (w 0x10140f9861d0a3e 0x190c257451f83b2 0x14860ec851d0a42 0xe9c1d283650bd5))))) (q (q (q (q (w 0x17ae2fe876c86cb 0x90a2fec11f0d59 0x10b444a46438aea 0x81c132442b8856) (w 0x1ac608f86b0840f 0x1aba036c06d15ad 0x24ec2824895823e 0x4ec09b81470272)) (q (w 0x273615b89cc949f 0x248e49d81b71245 0x2a3a2a1c54317b9 0x83c10644bf897e) (w 0x29a61268242841b 0x1382535c73b0609 0x296a537c0bd017e 0x21d44344a5b8672))) (q (q (w 0x7c426f4875832a 0x29c6091809289bf 0x29ce21184250969 0x2a1616789ab0769) (w 0xec2544c1d90955 0x22da547c2d705a6 0xcd454ac32907ce 0x260e18e8982953b)) (q (w 0xb5a428c08110a1 0x21b2550c28306aa 0x2442436c13b028a 0x14c4294822709c6) (w 0x2af653989309223 0xc32541c2cd1505 0x1f9c1444ac385b2 0x2b364b18aa08fcf)))) (q (q (q (w 0xe92568c48d142d 0x94439b4ad581f6 0x2b5e15c873781e6 0x19a277c4ef13dd) (w 0x18342cc8af584c6 0x98a57ec0fb1676 0x2c1603385d30b1e 0x2a9a586c08b00cd)) (q (w 0x2c244b74b1792b2 0x18e6452863892df 0x24143784b198b22 0x2c6e0ec8066920b) (w 0x1f5a591c1230d29 0xc643e34a139426 0xae44cd4b3d8f2a 0x147e290851e968b))) (q (q (w 0x2962290c24d1231 0x215c3bb4919891a 0x2966079872290af 0x2c1a5aac8991739) (w 0x25725abc1e303ca 0x284c3ee49139226 0x2d565aa895c9427 0x2d7e0ec87af0391)) (q (w 0x2d8e35e849f0ee9 0x245a59ccb390ddd 0x207c5ce491796c2 0x22f645e8a9e96cf) (w 0x12ea39bc3c70e6d 0x22ba43cc49110f2 0x13ac584852908ae 0x1d7424f86ba953f)))))) (q (q (q (q (q (w 0x102224fc7530e9e 0x264c3654b6992c6 0x285a5b9c75b0dda 0x1aa219dc33b0962) (w 0x20945c54b7396e6 0x6c44fc4b79822e 0x14ea5bec4af095a 0x7bc17e4b8384ae)) (q (w 0x174c41a88d50396 0xc3c3a289e704d2 0x2c9437d81cf03c6 0x1e8c4f681550922) (w 0x89c109840d12a6 0x2ad454d8a990ef2 0x11343f5853113de 0x84e04f81e683df))) (q (q (w 0x103448d849b0df5 0x2aac4f78ab509ee 0x7be3f5844d03de 0x279e432881f1545) (w 0x1d820f7c1ef0b9d 0x243425748899112 0x14c450e844112c6 0x22243578193024a)) (q (w 0x174c2ec858f1202 0x1edc3a281d90fd6 0x7bc40386f30b9e 0x1aba50ec6d10ef2) (w 0x28742c782391112 0x1b4437987b70ba6 0x28765ce80669113 0x201c3bc88f11112)))) (q (q (q (w 0xdf4033488983de 0x25c19180709533 0x574000803d0136 0x155c0a085a70ae2) (w 0x15dc2db81c9034a 0x2204101822d0b2a 0x1d1403e8ba90236 0x1a4406781e11532)) (q (w 0x48409187790d5e 0x1edc47d8889020e 0x7bc40387210fd2 0xd3c160403d8de6) (w 0x12ac1c58463070e 0xc5c189844b0bd2 0x414782fd05fe 0x17c431585a702ba))) (q (q (w 0x7240d2855d0aae 0x180448085b70bee 0x164c2ca816d0406 0xe645d1888311ea) (w 0x25e0ec808b019e 0x6c40b682030b2d 0x12ac0e5826704d2 0x163c48085b70ba6)) (q (w 0x28720f7c1d90b2a 0x89c2ee42c19056 0x3b41a388688647 0xe2e047830a868f) (w 0x1de201ec03d0b05 0x171c257457183b2 0x165e08b85951202 0xc2433782cf0c79))))) (q (q (q (q (w 0xb940bd8a3a8b8f 0x12b4257809b0806 0x163c48085770c26 0x18ae193811b0b2a) (w 0x2054315807d00cd 0x1f643c687e90d22 0x8e42a38807007a 0x2c343d148158b9e)) (q (w 0x251c1bb88ea90d3 0xcb419982890a5a 0xcb62e787eb0b8e 0x3ec2b883fd0b2d) (w 0x1f643b087450996 0x8e42a3880706fe 0x2942e7803d09aa 0x165e08f86d08667))) (q (q (w 0x18f419683330f91 0x20542e782390086 0x29426a838906fe 0x142c01e87d9071a) (w 0x2df2196c6f30a22 0x5c43128203063e 0x15c444081ef10a6 0x24042e98a1d0e8a)) (q (w 0x1fa408d85950b1e 0x8e42a388070e42 0x7be01e87d90ef2 0x7bc03d832d10d1) (w 0xe3428585110de6 0xdfc3ec83890722 0x29401e84d50b9e 0x100c17284ac865b)))) (q (q (q (w 0xb9618f86130c7e 0xb942c789a10b2d 0x21c041854f118a 0x1c843c687e903de) (w 0x201c2b887610146 0x1f6411c87450a8e 0x1f431541ef807a 0x1d142b881ef0d22)) (q (w 0x8e42a38807065a 0xe441c4837f0b9e 0x142c1c680a509aa 0x1f643c687e90a22) (w 0x26ba052c6f3007a 0x7be298852d08ae 0x892172c08b05f9 0x1eda17ec52d0182))) (q (q (w 0xc9c04d40a5814a 0xcce42a811a865b 0x4406d44d580fa 0x8d42a345978016) (w 0x18960b681c68b8f 0x2a5a315c24b0ec1 0x2ac02c802302da 0x46c08c81cb0392)) (q (w 0x18f610185990b76 0x155c2a780d10f6d 0x1ede390878d0fd2 0x1052315c62b0ef1) (w 0x203c400893b0c32 0x1d143bc8aa7032a 0x71c4068761031a 0x8b40b6822f0d5e)))))))) (q (q (q (q (q (q (q (w 0x20ac13485bb0e8a 0x29b43b046198ef2 0x1edc2ab8843102b 0x21c041862b0c32) (w 0x9a413382030c7a 0x1de4390878d0fd2 0x101430e882b0e8a 0x2e6242ac03d0fb2)) (q (w 0x73c2e78583089a 0x1de43a281d70d22 0x38c150803e8d23 0x35411482650412) (w 0x242b389bd0afa 0x2dc4012805b0a9e 0xb9417d81190156 0x1a443d1808b174e))) (q (q (w 0x235442a81d703a6 0x184c41585990b02 0x1e343f484050c3a 0x1de401e87d90e42) (w 0x9243b040258e8a 0x235c17f403f8ef2 0x5745df84310802 0x3ac02d81cd04b2)) (q (w 0x22c536855900b2 0x16645d380ab0b76 0x1d8202dc5a70aba 0x16c01181cd047a) (w 0x99401f89fd137a 0x22c390878d0fd2 0xf43ec8025062a 0x16ec3bc81d103a6)))) (q (q (q (w 0x1e8c3a28599174e 0x16e5df8518807f 0x203c25d818b17ed 0x1fa43f5850900b6) (w 0x1de401e87d90f1a 0x8cc066881480b7 0x179c2e1836100b6 0x27f44de855d0b36)) (q (w 0x73c390878d0fd2 0x9843a281d103a6 0x12c2e7405b8ef2 0x16c115880d019b) (w 0x1de42cc8ba7007e 0xc543a2892f061e 0x1f6401287a30622 0x33201fc1cf007a))) (q (q (w 0x179c0fc405b839e 0xa242288361081a 0x62c25e849b0932 0x12fc40780cd8976) (w 0x100402d82f7101a 0x1fa43f5803f0c3a 0x1d143bc87210f1a 0xc4418a892f061e)) (q (w 0xf43ec80250f46 0x1fac066403f839e 0x1de4390878d0fd2 0x1122066c1cf0e8a) (w 0x1574314822b09ce 0x3344078bbf1372 0x1fa417b880d0852 0xf43ec87210f1a))))) (q (q (q (q (w 0x1d140e881d3094e 0x13ec14440cd8ef2 0x35624d8499081a 0x222c200805b0199) (w 0xfc2eb85db0cb6 0xc4418a892f061e 0xf43ec80250f46 0x115c3f580d4807f)) (q (w 0x2744103405b88b2 0x16c4078bbf0aba 0x1c843c687e908f2 0x12ec3bc803d0fb2) (w 0x1de43a281d103a6 0x73c01e87d90802 0x184c20080cd097a 0x163c461865b0ba6))) (q (q (w 0xfc08c85910b26 0x22c497830f039e 0x1e8c18883150e8a 0xfe01e87d9004a) (w 0x6545608a4110e1 0x12841dd82590f92 0xf43ec855d0bd2 0x99c10185330772)) (q (w 0x1c843a2877904d2 0x2032066c7e90f1a 0x8bc20686af0476 0x3563bc8169045a) (w 0xadc15c83b50f91 0x694438846901d2 0x18f431a80d5019a 0x1e343f4826904ce)))) (q (q (q (w 0x1d1404587790e42 0xeec07e40cd8772 0x156c2c285e90942 0x2ac01180590012) (w 0x4640e581c910d6 0x174c2c78835174e 0x123424d8801019a 0x1f64390878d0fd2)) (q (w 0x11e43a2808b007a 0x8c02c855a8013 0x4640e581c90156 0x22c2c78835174e) (w 0x3565538760819b 0x203c5df80cd0ba6 0x1c843c687e90012 0xc4418a87450ef2))) (q (q (w 0xf43ec80250f46 0x8b444a4009807e 0x1fa442389d10da2 0x99c01e87d90e42) (w 0x203c5df877904d2 0x1fa413382470a96 0x1de401e87d90f1a 0x1bec20a40e38772)) (q (w 0x21ac40082151276 0xd841dd880f05c2 0x2ac011818d00b2 0x7242f484a1177e) (w 0x3345d381190396 0x38c2e9858f106a 0x1e343f483b90012 0x22c497830f0e42)))))) (q (q (q (q (q (w 0x1e8c18883150e8a 0xfc01e87d9004a 0x20ac31e82688013 0x24200889d0c3a) (w 0x1fa43d1808b007e 0xf43ec87210f1a 0x45a004c7450ef2 0x18643db8557102a)) (q (w 0x18f431580870106 0x1a4444e82690406 0x100430e882b0b32 0x1f64390878d0fd2) (w 0x243a28779007a 0x9a41138546807f 0x14c2066c5830ef2 0x38e17b854b00b6))) (q (q (w 0x33407180d5101d 0x9a41338227048e 0x1bcc01f83b90ef2 0x19ac21781c6819b) (w 0x2a144ce8801032a 0x1fe420a88350e8a 0x1f243b0824f0ec2 0x1de401e87d9077e)) (q (w 0x126c20640d58772 0x38c2a58235046e 0x250c20640e385ee 0x3ae53184b508b2) (w 0x16c07ec5410a51 0x35440780e301d6 0x103202dc3b905ee 0x126c555815513ae)))) (q (q (q (w 0x35637d844d091a 0x2f3411a82370819 0x1d84127853909c6 0x35423c81bf101e) (w 0x16c2c186fb0096 0x3342e985d51186 0x24012830f0ef2 0x2434886f3007e)) (q (w 0x115c25e40098de6 0xfe27b89ee804b 0x12a004c0a50011 0x204a02dc6fb037e) (w 0x1d84066c195154e 0x2df42ae82770c76 0x80c0bc81b1178e 0x24041348267095a))) (q (q (w 0x187430b882b0b76 0x1c843f481f3080a 0x15c43bc803d0fb2 0x3563a28009100e) (w 0x12aa071c17913f1 0x9a407180eb9296 0x1de439088350ba6 0x1d1400488070ae2)) (q (w 0x5a44fc41798852 0x13e423c840d0956 0x15c439085490a96 0x69640684290e8a) (w 0x2f1c0e3817101d5 0x6945598801032a 0x1d142b887210fd2 0x5e4075c7610852))))) (q (q (q (q (w 0x1f6421480d5064a 0x91c0048807007a 0x203c124824b11e2 0xee43bc8761049e) (w 0x6963128bc682f3 0x152427c8ab70819 0x6940ca88011566 0x192441585bb04d2)) (q (w 0x1c843f483b902f2 0x201c21487450ae2 0x92c47882470012 0x1d84127880f0492) (w 0x16720bcc80d0ef2 0x64c31b86af045a 0x3ac25583f3019a 0x240413480e3034a))) (q (q (w 0x187430b882b0b76 0x92440781790802 0x1d84478824f0496 0x1c843f487eb048e) (w 0x20343a285710ef2 0x10a406a831f064a 0x24403803d0fb2 0xeec16687c8819b)) (q (w 0x1e34299848908ea 0x11d2075c4791002 0x203c39f87c9059a 0xf43ec847901d6) (w 0x2440385710ef2 0x1d140ca8801031a 0x2aac559840c81d7 0x1cfc4ec880f0da2)))) (q (q (q (w 0x72c03d84970f92 0x11044fc817102d2 0x65440080eb0956 0x1d142b887790e42) (w 0x1e8c192830f101a 0xf43ec80d50632 0x5a61dc8009100e 0x14c05880210dad)) (q (w 0x90c11f8a2f1242 0x2274390878d02d2 0x20d42b8803d0fb2 0x176448085d30b8a) (w 0x244038779173a 0x8455641698e8a 0x24845db80530162 0x14e121823f145e))) (q (q (w 0xd841dd8a830f91 0x12ac225862704f6 0x14c0ca80eb1002 0x1e343f48169027e) (w 0x1e8c18f83250e42 0x22741dc80d50632 0x20d42b8803d0fb2 0x176448085d30b8a)) (q (w 0x244038779173a 0x63c029403d8e8a 0x1c843c6803d027a 0x174c2e288350ae2) (w 0x244038779173a 0x10a406687610e8a 0x2428a85828013 0x18f41334009814a))))))) (q (q (q (q (q (q (w 0x45a01ec82b04d2 0x14e06580df014e 0x1c7a004c0090b9d 0x95c5ce40a58116) (w 0x2c601e8648814f 0x19ea065c33500b5 0x3ec3a540cd8246 0x3ae06686bc81ab)) (q (w 0x90a09ecae711bd 0x246a09fc1b10352 0x27b20b4c6fb084e 0x126c5584179889a) (w 0x275c55d81548353 0x21920d8c45911ba 0x5a20fcc0fb1362 0xbea0b4c9ef007e))) (q (q (w 0xee42fb8409061e 0xae408c86070b2a 0x222c44d8402840f 0x1e5c399890b0bb6) (w 0xe5c0b4830f0cfe 0x1c1424d805b093a 0x13e40d8803f0ed2 0x5a62a3822713de)) (q (w 0x3c24c87490e25 0x1bec5b080150026 0x13e40b4873b00b6 0x27bc01f81b1084e) (w 0x10342868b90801f 0x14a424d8b3109f2 0x4e46e84b50a62 0x2e44468850d0819)))) (q (q (q (w 0x126c00acb610cba 0xfe009845914e6 0x4c22c8a730029 0x298c58e85ce8027) (w 0x3c557803f0026 0x184c391886e8027 0x1dbc06a84030e96 0x1b743b9876d0d7a)) (q (w 0x14343ec4015848e 0x1f4c363875514b2 0x176c44584030f7a 0x91c00a82650ba6) (w 0x2c2439d8a4309ee 0xcd41958331061e 0x3f200ac00f0026 0x223c132403f8962))) (q (q (w 0x5412e8b0b1712 0xcd401f8247061e 0x155439d40158026 0x99c0e78b4f007f) (w 0xfa06ac2471616 0x187441580d502a2 0xfa06ac30f0806 0x5411380d50fa2)) (q (w 0x2ae200ac013066a 0x231c523873b0962 0x2ad400980150662 0x269c5bc8752802b) (w 0x565578014807f 0x151206ac42717f1 0x541dc80d5138e 0x123452340158026))))) (q (q (q (q (w 0x11c41738a1681ab 0x222c1cf840081fb 0x22bc3cb82650bb6 0x28cc2a282470772) (w 0x14b422b82270472 0x1c1424d879b0a52 0x20b20b4cab5155e 0x543b4816909d6)) (q (w 0xaac21c400f801e 0x784256416993da 0x7861c181168363 0x127a10ac4510979) (w 0xb0c53a422992e2 0x8ae42583090616 0xc12117c3270805 0x55c4c6423385d2))) (q (q (w 0x100c30e85bb0396 0x98642c876c847b 0x9de1c4838d0bd1 0x6c0d582091239) (w 0x9a402980df02ea 0x185a00dc11b01c2 0x14e04c84050aee 0x37e1d88b2f0765)) (q (w 0x27401380e50091 0xad421e830b02fe 0x9e22982910a62 0x1bda00dc01b04c9) (w 0x9843a940498b9a 0x1f1c07d875e813b 0x5d60ec81c681cb 0x4620bfc55f08b5)))) (q (q (q (w 0x6ae03e8327088a 0x2e720e3c2cd1839 0x11c073417f82fe 0x82618985e6808f) (w 0xb8a095c0d90255 0xc3c3374261839e 0xad6425895e8543 0xb861da892d076d)) (q (w 0x6fe0df8aeb03d1 0x2fd20f4c50f0011 0x2582171c2671132 0x143c3b542e583b2) (w 0x1bdc48284aa85ef 0x1c9c45b42ff8de2 0xe7e1738b40872f 0x1dbc3eb8a131511))) (q (q (w 0x10be4e087d6881b 0x10c63bb848b04cd 0x1dcc376837d0d15 0x1acc0ec8bf0888b) (w 0xbfa224c6ad0d56 0x291217fc6f103b2 0x18142c780ef03c2 0x78402f890483c3)) (q (w 0x174c2ea88c30a7a 0x138c4f783c703d2 0x1b743768b8304ae 0x17540f088c30dea) (w 0xf1c28585110ba6 0x28742a386f080bf 0x167c50e871c8897 0x138c2748bcd0c96)))))) (q (q (q (q (q (w 0x14f40d9836f083e 0x4340858b831376 0x3bc0f085870cc6 0xf1c285850f0896) (w 0x95c1338173044e 0xdbc105444b932e 0x2e0c4dd81d10417 0x161c33180670216)) (q (w 0x1fb439280ef03c2 0x142c287844b0dea 0x95c1338173078e 0x6cc105436f932e) (w 0x42c5c189bb0a7a 0x7842c38663021a 0x1c5437687df01de 0x265c133817306de))) (q (q (w 0x142c288850f04ae 0x1cdc3a540ef878e 0x234c52e818d056e 0x11ec4f787768417) (w 0x11e4271820b0eea 0x1dec1e3853d0a76 0x82c128874a8417 0x1b743b981e10cc6)) (q (w 0x14440f4805f01de 0x66c089405f8a16 0x27941ba835706e2 0x182a077c411131e) (w 0x2d458181130e92 0xd341ad81f9017e 0xadc36e87710742 0x45c1c183a8816b)))) (q (q (q (w 0x9142e58561141e 0x13b405a84e103da 0x19c3a580fb01de 0x1b740c681b9036e) (w 0x1dc43508877056e 0x1dec20889df13ae 0x14443b983a10a16 0x29403340b583d2)) (q (w 0x1d2441987690516 0x13b407d828908a6 0x70c0e080ef0e96 0xadc05a847315da) (w 0x275c4ef86a110ee 0x1dec1d081e90822 0x1dcc36e87710a16 0x4c408c40a58a22))) (q (q (w 0x1f406640b581f6 0x1cbc2878511016a 0x1d2c3ba856f0ede 0x17c35e86dd014a) (w 0x5445eb805a814b 0x12ac15280e2817f 0x66423d82e5019b 0x16a42d8815d0002)) (q (w 0x94c0b6859b0b3a 0x214c5ce83331102 0x174c2ca890103b2 0x14aa000c11b0b1e) (w 0x146a0e1c22509a6 0x7863ac8a51156e 0x19e20fcc1230ea9 0x1ebc03e830b1096))))) (q (q (q (q (w 0x13b43af800100f6 0x14c429685470866 0x7a411280c900ce 0x1bf436d85110eb6) (w 0x1d643ab850b0ec6 0x1ebc13c899a8417 0x18fc01e862d00f6 0x10cc0ec84ab0c92)) (q (w 0x8840e180670882 0x134c5e6875f08f6 0x1d8c37e86db0416 0x102c3ab874d0a16) (w 0x1d6c0f484110eba 0x119a0e1c1a10a22 0x18b408d801b00aa 0x184c41585990b02))) (q (q (w 0xefc4f084010c3a 0x1a6c3ab874d0dfa 0x48c5d4867880ab 0x11ec02a875500ce) (w 0x70c11c8b8d044e 0x10443ae83a103c2 0x142c3b1840b03d2 0x1d6c02f86bb0db6)) (q (w 0x6a105c0a50a22 0x3e441585990b02 0x27842018a810c3a 0x2fc1878755077e) (w 0x1d5c3a686fd00b6 0x82c3af401b8d36 0x89c11c8b8d0036 0x78436d80a50386)))) (q (q (q (w 0x14443ad850b0ec6 0x7e205fc1e90742 0x1d7c33c847b00aa 0x8e45c6801b1752) (w 0x102c36d80a5044e 0x1d8c0f084110eba 0xe8402f86bb0a16 0x14443ad806703d2)) (q (w 0x142c29887628037 0x1d6c05f84350036 0x16c583401b8a22 0x26dc226816914a2) (w 0x2c1c5e9805a80ab 0x1d644db805509de 0x12b449a875c80ab 0x100430b890102b6))) (q (q (w 0xe1c08a89ac817f 0x2fc18f8325130e 0x6940438083031a 0x16ec01e85ff04d2) (w 0x187430982531056 0x1bf41df8401113a 0x10e414587570e9a 0x1543af806703b2)) (q (w 0x14443ad850b0ec6 0x2c7c1f640bf83d2 0x2b144f041158a52 0x1b6c08a8755017e) (w 0x1d8c3a481e90eb2 0x2fe288875b0a16 0x1d3c04b8ac50d35 0x1d343b186fd0db6))))))))) (q (q (q (q (q (q (q (q (w 0x68458340978eae 0x19c04b80bf13ae 0x14443ad80550ebe 0x7a4285876313be) (w 0x1ebc05884aa812f 0x1d3437e86db03b2 0xe3416e40b18eae 0x286420185370712)) (q (w 0x19e40918755077e 0x230c50e807d04a6 0x1904415803d1116 0x143c25586490c8e) (w 0x1d5c3a6850b0dfa 0x3ba05fc75f03b2 0x6e40db828909da 0x1d7443b8473058a))) (q (q (w 0x3be3ac847908f6 0x1b6c07780bf00cd 0x114c22080550ebe 0x1d6c04b8455160e) (w 0x142c3b189df0a22 0x21da05fc1e90742 0xe143ae8b9b056e 0xf4000847b0bf6)) (q (w 0x19c0ec87af0162 0x2c1c0d080bf0e9e 0x277c04b844108aa 0x1d5c00d80550ebe) (w 0x1b6c37e87630e9a 0x14440f4875b0d76 0x6052805f0a16 0x118c1c3828d057d)))) (q (q (q (w 0x13a42f485390726 0x2b541d483c3078a 0x17c4327800706a2 0x5cc0d1855d081e) (w 0x174c5518aa713ba 0x163c46c88c30c02 0x33c4c285910b26 0x93c07d850b0a1e)) (q (w 0x164445282430482 0x1b0c09086a9130a 0x1f4c3b9805f049e 0x1e1c38a80fb0ade) (w 0x1e28887df0dda 0x6e45b834313fd 0x144426680070ff9 0xc34173830a800f))) (q (q (w 0x1b340ca84d480ab 0x135437b40978ce2 0x27c2052c94d0d2a 0x28aa058c1671302) (w 0x131c5fa40bf81da 0x2364461824115aa 0x219407d8591114a 0x8e402340ef877e)) (q (w 0x4560488948808f 0x24a0adc4250739 0xa0c14240938716 0x35e06c80d682cf) (w 0x9a0d0c4eb09b1 0xa0c1f34027865e 0x6e621082868347 0x2b5a0e1c8eb151d))))) (q (q (q (q (w 0xbd400941e1878e 0x7e653984a28027 0x24a105c27f0569 0x107c1b240938016) (w 0x6ae0ed81aa84a7 0xcea105c2810415 0x3640234279866a 0xe07d8002808f)) (q (w 0x1f40eb88230231 0xa160eb84d48503 0x1022063c10f018d 0xc22087c953152a) (w 0x2642143c81b1206 0x2d72146c65501da 0x1b6a15ac3a9099e 0x33c35142bf9582))) (q (q (w 0x2e0407d807e85bb 0x1aea03fc2f50f7a 0xee41e883b5113e 0x2cdc37642e78742) (w 0xd0e003885e8677 0xd4635480cf0889 0x1a121b2c5110c3d 0x1444222407f80fe)) (q (w 0x23841df86a286df 0xdc620284030722 0x2d8a1c1c4ed0cc1 0x1db43b787690bd6) (w 0xe4e33a83a48717 0xe761278b1910c9 0x3f425d86230969 0x1d921e1caed091e)))) (q (q (q (w 0x1bdc40287cd0832 0x3ec5ad43c58f4e 0x103e46b866487cf 0x41220fc9330209) (w 0x1fc3aa410580c6 0x1fe37387970faa 0x2f944fa81c10cb9 0xf0c568442591a2)) (q (w 0x22ec1558348886b 0x10e625b84bd0932 0x112e5798bab10e1 0x7065f281c113e9) (w 0x1e8222acba10dcd 0x1d9222dc6f10116 0x11ce47686bb04ae 0x44a245c4f3167d))) (q (q (w 0x4a202ec05d020a 0x93c47c4105811e 0xcfe19f897e8253 0x56e238815b08ed) (w 0xaa247c2cf1459 0x1daa015c0a1023e 0x58c204449f8a22 0xcd40b389ef004e)) (q (w 0x22d41f04163889a 0xc643b4416787ca 0x241c58e44a18eee 0xc643af44a3892a) (w 0x12c60fd855c8957 0x56a063c0c7008d 0xc545df44b593be 0x244225fc401080a)))))) (q (q (q (q (q (w 0xa8c0d644c7849e 0x188410482f8835b 0xe8c0998381069e 0xf6c37282b9168a) (w 0x2354302862d15fe 0x294c33686631056 0x14a437b822709c6 0xa7422988dd0a62)) (q (w 0xee426086e90dbe 0x1b6a104cb6b0a22 0x1ad415c847b1446 0x22bc1f486e50dee) (w 0x2dac10486eb12c6 0x1bdc02f86b48413 0x258c45783e90dca 0x232410486e1004e))) (q (q (w 0x1bc437586e30676 0xbe65bb89728413 0x61a1a7c453115d 0x143c022418789d6) (w 0x1b0412687688703 0xfa60ca879e8747 0x2072267c1e90089 0xc740d844e7936e)) (q (w 0x100c0d684008363 0x174c309826704ca 0x9342c8858f0b12 0x2a40ff8a28835b) (w 0x42c1328267034e 0x2a62c6882b021a 0x2a2085c4c11535 0x14ec262867b0d0e)))) (q (q (q (w 0x18142b186630cae 0x7840798b3b0c1a 0x2a633d8257078e 0x93434a8bfb0ce1) (w 0x91c33d8689049e 0xbbc02540f38cf2 0x1cec012410d964a 0x56439d40258512)) (q (w 0x1f41a3876e82b3 0x1f5c36386e703b6 0x184c53e880a834f 0x19544cf858f064e) (w 0x1b720f0c07d01da 0x78438386f7108e 0x7542b641e1812a 0x14403881cb0236))) (q (q (w 0x14c4cf85bb0b32 0x1f430e84850906 0x1adc43081db067a 0x272435a86d50d7e) (w 0x2540d381e10d9e 0xc84151848680a3 0x100c0c7878b06d2 0x90c11788f70a76)) (q (w 0x3b412883d11212 0x184c2c888c3114a 0x14e03e86550b1e 0x4fc1e582a70911) (w 0x6ac11784af10d6 0x1e44405832703b6 0x24042db861300a6 0x16442ca858f114a))))) (q (q (q (q (w 0x14e03e80ed0caa 0xf4419388910db9 0x14c38386f70de2 0x29b42b34053812a) (w 0x464196801d0046 0x15ec42281cb0236 0x1f40ed85bb0b32 0x2e7c43f86bc827f)) (q (w 0xa9c29a89b90c52 0x8bc25784ad0a3a 0x1f409f861d0c92 0x1afc36486b703b6) (w 0x1b3c4e486b50daa 0x2540d3805100a6 0x14e28e8b9e80a3 0xa9c154884f095d))) (q (q (w 0x1dbc1a38754827f 0x245a0d3c6c70dce 0x16940c38b090422 0x7643a3418797ca) (w 0x2b7c58941ab8ef6 0x19240c6857511a6 0x19c045803d10e2 0x1e3c3f68583103a)) (q (w 0x11428587250ef6 0x7862088a6e83ab 0x93412185c50a41 0x20240d581d483ff) (w 0x232414b879301d2 0x24cc3288165087e 0x20742c181e10822 0x2e6c0f582448357)))) (q (q (q (w 0x2be415b8067031a 0x137c0f6865d02b6 0x299414483550e2e 0x232420f81ab09ce) (w 0xa2c14b87f30f26 0x19440b28a79087e 0x2074208893303c2 0x6ae07488e90b06)) (q (w 0x301a0eac88d1439 0x29941e141eb87e2 0x70412f8be48423 0x27ec121425194c2) (w 0xaa6283877a8547 0xc424f8b110ee5 0x2bc38042ef805e 0x14443b984111272))) (q (q (w 0x61a177c76b05de 0x292456841878382 0xcd45d54321891a 0x22c376432d866e) (w 0x163c47e8118867b 0x1b2c3fe80a70ba6 0x243c29843478dda 0x125c25e8491013e)) (q (w 0x1fdc55e84571692 0x27e3f088b7068e 0x1fd456e8b550fed 0x27a1b4c7fd092e) (w 0xee445b836900f6 0x1f841eb896307aa 0x1b2c1ec87fd04ae 0xcf41a3409f87b6))))))) (q (q (q (q (q (q (w 0x27c3ce83db07b2 0x1fdc22b8910813f 0x1ff43658257013e 0x1f841ec83db12c6) (w 0x1ee423b409f8772 0x2734257425788e2 0x20d44a2863f08d6 0x1f40ca886b0b6a)) (q (w 0x19ec3a58067102e 0x102c58887750882 0x1ddc14b8165087e 0x14443b9883d089a) (w 0x2b3a19ec50b0ef6 0x6543b7846b0722 0x19c1878337056e 0x102c2d6830d0e96))) (q (q (w 0x24414b8165087e 0x1b7419e80430d3a 0x59414b8b110eea 0x1dac46685110ee6) (w 0xf8c41040438e02 0x9fc5a583550206 0xd1e07d83a8867b 0xda60eb807d0079)) (q (w 0x1a2c3c387150fbe 0xf5e09086a88787 0x7da1f8c2e9139d 0x8ee006823b0b4a) (w 0x105c20fc3430089 0x11de1628aa488e3 0xd0a241c2c3083d 0x134c20b84830762)))) (q (q (q (w 0x8ec022852d05fa 0x120e11c80d9044a 0x273a238c15508e1 0x67423882c5073e) (w 0x120c0fb8669029e 0x89411d800b001a 0xd0a1cfc23901b2 0x105c14480c70766)) (q (w 0x83c0fb84d309da 0x341cf852d05fa 0x89411d88ff008a 0xfc2063c23901b2) (w 0x44402341f785da 0x14b41bb828907f2 0x23fc11d80c703ee 0x11e11c80d9044a))) (q (q (w 0x31e02285110fc1 0x185429683790511 0x15406380e781ce 0xbc11c80d90162) (w 0xa401b815f02ca 0x233c3fe4047808e 0x1e1c3ef87d30eb6 0x11457887b30a22)) (q (w 0x3944c286ac818f 0x29b44c241118de2 0x27745f98984841f 0x1f9438e875f0de2) (w 0x20f211dc6ad0f16 0x83c4de42fd889a 0x1ca437b86b30f22 0x83e55182490fe2))))) (q (q (q (q (w 0x217a1bcc2f50029 0x8ec17e8379041e 0x9a413281d303a2 0x34021801910a6) (w 0x11c03380450016 0x8ec17e885e841f 0x8ee00c81d103b2 0x1d7c150c2a103e5)) (q (w 0x1d6c41e82fd0882 0x46c03d823b0a22 0x27845c686db045a 0x34021869b0eaa) (w 0x11c03380450016 0x1104150420f841e 0x3402181d9107a 0x2d92116c0670016))) (q (q (w 0x165422085451202 0x20942758b7f0772 0x7a426680070996 0x93c42584448477) (w 0x31c3fe8497067a 0x8b43f0823b0b4a 0x3402184a703b2 0x19c28881e90016)) (q (w 0x114067839107f6 0x7141238be4845b 0x132c2b081310772 0x11c3eb80670222) (w 0x143c005800d0086 0x2c443ff875f0a22 0x1140f48165052e 0x44617e80e50f8e)))) (q (q (q (w 0x22dc18282eb0fcd 0x13ac08881a3143e 0xa5c58882fd08a6 0x108c02281e902ca) (w 0x1e40334111907a 0x1542d6807b12b2 0x279a03cc2970652 0xc34296807b044e)) (q (w 0x1e414482d909da 0x1f1c3ff82970016 0x15bc3eb4079849e 0x394088880b00f2) (w 0x114c005800d0086 0x7a40b282971622 0x1d7c41e8423008a 0xbf437882fd0f8e))) (q (q (w 0xd5427684dc80f3 0xb411080550512 0x20f42118453052e 0x1f5c4df86ac8223) (w 0x1542d041c58de2 0xa5c41e842308a6 0x177421781c48443 0x135c0238225044e)) (q (w 0xec4187832901d2 0x7dc16189cf076a 0x2eac02180450b42 0x19c08882210122) (w 0x114c20b800d0016 0x594211844105fa 0x1f72088c4cf107a 0x222c1078aa706e2)))))) (q (q (q (q (q (w 0x1924323882b0b32 0x20f422081d9095e 0x114005800d0086 0x83e088804700ce) (w 0x1bc421780e50389 0x11c02285a5041e 0x110419182fd0222 0x3402181d9107a)) (q (w 0x8920e2c0670016 0x19bc296802d09a6 0xe2107c41702ca 0xe4410d80e10076) (w 0x103417f84dd019e 0xa0c0e0835b0892 0x110418382d905d2 0xa5c0b28b11008a))) (q (q (w 0x105c5b7883d0a4e 0x176448085d70afe 0xc3c107822710a6 0x2c0068043038a) (w 0xbf4088804700ce 0x1ae40ca8b8c8077 0x2440e4816b0236 0x163c41a803b00f6)) (q (w 0x83c11388530ba6 0x10c0ec81c5061e 0x594588800b001a 0x4440238067052e) (w 0x237a01dc11100f2 0x1e2070c40903ee 0x14b411389590bba 0xc3c19b88b709da)))) (q (q (q (w 0x594588803b01c2 0x20f42118441052e 0x444005800d0086 0xee02281e905fa) (w 0xa4058805501cd 0x894017815f006e 0x8e447f80d90076 0x48417483f68053)) (q (w 0x1cb445b89cf0812 0x2cb4060896b0342 0x8e429688ff0052 0x107a014c03b001a) (w 0xd0a017c4eb0076 0xec00d841307ea 0xfbc1a1401b808a 0x6c0488409024e))) (q (q (w 0x114014803b116e 0x254c30585f28037 0x9fc4b7852d13a6 0x6e017803b0036) (w 0x89c551881f1049 0x6e43e0872b019e 0x1d6435388ff0dd6 0x6c0a9814d02a2)) (q (w 0x2c00680430052 0xec2e7401b808a 0x1b0a00dc01b0053 0xa1405f80cf07ae) (w 0x23bc5b9402f8a22 0xbc34581250246 0x1d6c033819503b2 0x144419d8af10f66))))) (q (q (q (q (w 0x273c166802f808a 0x34021801b0076 0xc419e40798016 0xbc3f0833f13fe) (w 0x1e419781e90a22 0x2c00680430076 0x2af2017c01b008a 0x254c00a8bd907aa)) (q (w 0x6c0178bcb066a 0x101a00ac03b05ea 0xb448782250b4a 0x252408a81bf1352) (w 0xa24012829308ae 0x1c0c539800d157a 0x6e01d89cf059a 0x7a2012c02d124d))) (q (q (w 0x104c022801b1396 0x6e01d89cf059a 0xec00d8379083d 0x20ac48584e48037) (w 0x6c19c803b0c3a 0x114005800d0086 0x1eec202402f80ce 0xc3c01d8517005e)) (q (w 0x5402380450036 0x89c60981e8805f 0x114584873b005e 0xf0c376401b8036) (w 0x6c41f84050c3a 0x11c3d4402f8076 0xc600a803b008a 0x1444022402f805e)))) (q (q (q (w 0x1332017c02f00f3 0x1ff40638a19092e 0x100418783b90382 0x2e44018888b080a) (w 0x11442985110bb6 0xec00d801515e2 0x8dc11a802f0122 0x1bb2014c2270052)) (q (w 0x1444354875b045a 0xec0238af1008a 0xa4048801b002a 0x2c043e9401b805e) (w 0x19c00a801b0053 0x2c00680430076 0x5615f86ee801b 0x97a00dc1d903e5))) (q (q (w 0x11d2017c549132a 0x1ba018c2d100da 0x26ac163807500da 0x62422f403b811e) (w 0x2d8457240478566 0x60c298407592ce 0x233c380409188b2 0x191430885d10ca6)) (q (w 0x2a433840b19156 0x7c45ea40a98d06 0x3062a98568817f 0x282a070c1c71339) (w 0xedc1d982b70772 0x184c50883b081cf 0x46438d858f056e 0x352073c0e701d2)))))))) (q (q (q (q (q (q (w 0x29ea088cc091232 0x3ec08e41158522 0xd3c46e411d8262 0x2c440044131830e) (w 0xeec1de88c482bf 0x62631c80088307 0x1aea09ec3d90279 0x109c2a64097812e)) (q (w 0x6e603e828c8343 0x220dfc3350611 0x2b3400441c589c2 0x7c653f800883d3) (w 0x4f20f9c60f0011 0x13bc03a413d87d6 0x9e44f541f780b6 0x13d44c7420f8822))) (q (q (w 0x93c077421b940e 0xf8451f87fa8443 0x1d6c44287fd0a16 0xc1c18783370fa6) (w 0x1ec45ac829b0fea 0x2c3f0827f0506 0x296c3fb82cf011e 0x8b44258308845b)) (q (w 0x23c16787e10d96 0x234c004422d8f3a 0x8ee20889de846b 0x22146c4f30011) (w 0x1364004429389b6 0xace26e80088543 0x55215fc4110011 0x134400441558982)))) (q (q (q (w 0xb1e27580088587 0x2216cc4f10011 0xd5c00442e986aa 0xbf6260835c85d7) (w 0x2217fc4c106bd 0x13b4004432386b2 0x7d60fa80088653 0x2219fc4c10829)) (q (w 0x27d4004434392fa 0xd565018008869f 0x221abca1b0011 0x281c00441a38346) (w 0xd76512800886b3 0x221afc8330011 0x1c5c00443918e22 0xf0e50a8008873f))) (q (q (w 0x221ebc9c50011 0x279400443e194ba 0xfc6528800887d7 0x22203c73d0011) (w 0x28e4004440d8e86 0x105653b80088823 0x22213c4c109fd 0x2ca4004444993d2)) (q (w 0x11c6468800888b3 0x22241c5050011 0xb2c004448593d6 0x121e2608a048597) (w 0x22244cb1d0011 0x2b1c004449f96fe 0x13464ef8008899f 0x22269cbe50011))))) (q (q (q (q (w 0x12cc00444d78b4a 0x136653080088967 0x2226dcbd50011 0x13042c144dd9152) (w 0x138626085ce89bf 0x20b2273c8770011 0x263c00444c18982 0x2be057800889d3)) (q (w 0x22275ca4f0011 0x2a8400444ed94de 0x13ce28d800889e3 0x221fac3f50011) (w 0x2a7c00444f591ba 0x13e645e800889ef 0x2227dcb130011 0x43c00444ef89de))) (q (q (w 0x13fe4208008821f 0x221c1c3830011 0x82400445058e5a 0x7060e080088413) (w 0x22251c4a30011 0x122c0044509922e 0x109621280088917 0x22079c0f30011)) (q (w 0xe74004415982b2 0x12d625a8008873b 0x220f5c1eb0011 0x78400440bf817e) (w 0xbbe177800883c3 0x220c3c1870011 0x9440044517953a 0xcf619e800884a3)))) (q (q (q (w 0x22098c1310011 0x83c00441f783ee 0x86e10d8008841f 0x1d7a004c23b0011) (w 0xae415a423b90ae 0x152424c84fc856b 0x1b4a27ec1530a96 0x12b228cc7db17c2)) (q (w 0x11e409440cd819a 0x6f42a1451b839e 0x126c0a881c10912 0x147652b8a54837b) (w 0xffe5ce81d907fd 0x12341e1851d0511 0x221a1e1c2bf14ca 0x133e24684cf058e))) (q (q (w 0x148623989650ef9 0x54c0a6850f0e11 0x86421d452782a2 0x20dc28888ff0fc2) (w 0x54438484230842 0x149c27f814d02a6 0x5461dc8664829b 0x248412784d70149)) (q (w 0x2a1c5b686db032a 0x75c45888c9164e 0x32406d86dd0ce6 0x19c01680bb00f6) (w 0x3446441538676 0x2322210c0bb01b6 0x2ec1ad837315a6 0xc3442581528847)))))) (q (q (q (q (q (w 0xba406b82cf0126 0x53445884210846 0x2b2c0748a8c8877 0xb3c339815303ae) (w 0x9345b68067032a 0x10ec148848f0d6a 0x1b7421188b10676 0x53421080d70db6)) (q (w 0x54c047822a82a7 0x35c19d842305d2 0x35e0a688b10842 0x54e047884b060d) (w 0x26c2183c4d71015 0x19e4495842181f6 0x108441244238d06 0x10ee3b6874b0843))) (q (q (w 0x2ec06d800d1039 0x3641b2812a89ff 0xa22095c0bb09fe 0x1540aa898d05d2) (w 0xb421f8937004a 0x57c5614025829a 0x941ad82ff0506 0x4ac21f813b005a)) (q (w 0x29a2012c0330176 0x1f143a986c5032a 0x229446c83a90eda 0xb601f82f90b22) (w 0x91c211837d0875 0x19c0168113023e 0xadc168806100d6 0x35c2cb834d0192)))) (q (q (q (w 0x941ad8375162a 0x412c402d8176 0xa14101816d0322 0xdf40eb8ba9068a) (w 0x1d2c3ae89290cf2 0x1143a987570dfa 0x4743b6406180ce 0x1f40ca82850a22)) (q (w 0x7ac402406b80ce 0x1dd41be8ae1048e 0x163c2e9806700d6 0xa54079868a823b) (w 0x65407d82430a22 0x229408e868d0d06 0x19c022892b0b22 0x18608f810700c2))) (q (q (w 0x17426e824706dd 0x47c030830d1052 0x17603380450016 0x1863b988ef0889) (w 0x23c41484dd0a22 0x3ce033800b061a 0x41e3e585190fe5 0x142c1a68187021e)) (q (w 0x1ce208ec14d008a 0x19c285811d15a6 0xfc2c888d9114a 0xdd41b9805d01e6) (w 0x1140168b1506b6 0x9405d859705fe 0x69a016c0c901ae 0xc3c45b807b0806))))) (q (q (q (w 0x19c5d58093061a 0x54a02ec14d14d6 0x1a6430e40f3829a 0x1d041da83b900ba) (w 0x207202ec2cf01e6 0x24c1588223087a 0x8e430a8092823b 0xba402e848f023a)) (q (w 0xb406b85970192 0x114287814d004a 0x13742ba8284804b 0x142c40e82950ef6) (w 0x1443a5402d808a 0x29421880a70cf6 0x2eac4b183e3012e 0x1460a68a0d0522))) (w 0x1dcc3ad81ef162d 0x1760a687030ffa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,68725584355386),(1,492781045625923436017268661065435272437774),(3,1135033564565004347),(4,1121525515335147634),(6,16711803015),(7,139104932995150),(9,1139547611097333967),(10,70726145277468491842306062),(11,657604719695413264),(13,34155991763778153507987503),(14,1188999232510689289),(18,116012369887383),(19,1121523315909451977),(20,15436873824),(21,515043206896254627164032450700),(22,614079316511980721206194331670),(23,1139544860908748956),(24,1062978718636040331),(25,116009685147786),(29,936862535705043083),(30,8782530966338704686193726175043598),(31,1288149350664626198),(33,113809252499520),(34,86),(35,136355549880457),(36,76171182126839188632756254),(37,1121528813870252208),(39,9298276029012974174258),(40,239475449687844415737895343643811571701249051942182934),(41,1621353596187115559),(42,113813212414094),(43,827043686533867342118183862342),(45,1121528813870252205),(46,435603305391557968006927264686968350572646),(47,68725584355357),(48,8486204914619946229782),(51,46),(53,539776315462279894166596141073),(54,114363102224523),(58,75264524642111064458494120),(60,103),(63,70730425570698806728327248),(70,11142189240628413808657),(72,136905372598441),(73,114363102445707),(75,579403091805401431041672183830),(78,1441271737995706424),(79,616563661100777467167625453615),(82,76170960360534653360529430),(83,11806479219254303776797),(84,539789010548616072404778049552),(86,16644784218),(87,124259511984242),(88,5111761502066625447662411179319343),(89,626470506366937860168507170961),(90,282282671486287045049010348046),(92,98416425255046),(95,1017933374701060210),(96,9777071615334374522886),(99,76171182126845790266073135),(101,9187564043226247192749),(102,61146921975065661993044060364001869858),(106,76473450479740094089068732),(107,116012369502238),(111,990912328638890130),(112,1058471271926030543),(113,297137347494716231541116469282),(114,1080983764852793371),(115,66196436693305054948745230),(117,123699353321488),(119,309519770017737200168606097422),(120,12322825909438941618190),(121,7822351843439678726283),(122,11585037196439035723823),(126,8707921672962785812686),(129,10470252679),(130,1008920126454620299),(131,104581233990652157318070354),(133,1135044011469906035),(134,1121528813870227632),(135,76473192193796216234565746),(136,9335137998015148032176),(138,1085494517682487497),(148,4612172457769041354800),(152,9335174024613144043634),(153,194621209362531),(154,91819019944070),(155,94018043199622),(156,98416089710726),(157,124804368777350),(158,626468390562272581384421376207),(159,34155438284886500071055374),(160,14905419600110310195234),(161,92918531571846),(162,95117554827398),(163,99515601338502),(166,229),(168,1585388572453380175),(170,15705333875),(172,75264524628595319720501362),(173,1058470170803470504),(174,1324114368224616454),(175,1058472919313989746),(177,75264524660127115457077455),(179,139103053766856),(180,1044962122311278798),(181,1360215733547810830),(186,11142342363015744405542),(187,9298244509318241714379),(188,9187564043226314293448),(191,34156139337725794375401519),(193,117269494288334069109948482),(194,127008761061545),(195,139104932823154),(196,1032479775902164654429017956383),(197,1085494517279621265),(201,136904701452441),(203,13355924648406880313355),(204,10994736881380184383498),(205,119860391796882),(206,11544125578),(207,15704883371),(208,134702188298408),(209,9335133493865563725938),(210,50180425894265383641185104880162127906),(212,1139543211641249949),(213,136355213697144),(214,47688082829932397457944366957449158682),(216,13577312604387052888081),(220,18136064221712409658892305),(222,9335174030110097776754),(223,1085491219147604110),(224,1139547609687761010),(225,990912328639283339),(226,124258908258418),(227,8670996659618042208395),(234,194071386136636),(238,123616834470152191827386402),(239,6368958896100940945220405467365416),(240,1058472916428152946),(244,579424855459297241115255177330),(245,1139527816330846322),(248,71335294367430789385797746),(249,1139547609016713330),(250,12013690994),(251,75264524642111066337509490),(252,9298244509318241820880),(254,10552465437457210073166),(255,2398342472749400956954),(258,106397794988025603334725646),(259,68006025366425663801868302),(260,1080987620459036702),(261,1040445326866129038),(262,139102986346675),(263,4888642616122284800378125843759218),(264,72846451628441024945823924),(265,97318323159183),(266,1085494517749383337),(269,623996741871657937073822146674),(272,309519770017737202917385166862),(276,579423646275164631312976044046),(277,69823878784447326914224270),(278,69521315004386728120991822),(279,1585329197751697425),(281,995409880751382726),(282,1062978720179241074),(285,131951865233469),(286,4685754138132058675247287967801358),(296,9335174021863827538034),(297,57491484122092335728539755907505143818),(299,581900130225930512271197724686),(304,9335137998015349202993),(305,10551947481162623344671),(315,123314123386405015691821122),(316,72846451650959024357851345),(317,14499591248083033849922),(320,2398346971400487780369),(322,2398288421856552861713),(323,8744783628215493673102),(326,139104664068210),(329,134155586650226),(330,16644177936),(332,1085494517682217105),(336,134155586912370),(337,37783211921946417352228890),(340,16643940416),(345,134154512908402),(346,7343088965789655503642497999257626),(350,15052948530999511834634),(351,129208120270962),(352,238051851247676),(353,134705409843314),(355,139104933027954),(357,76472970792321186748522610),(363,8634067138824709456076),(364,139104664330354),(366,8043465012764586795031),(368,76170591763467142023053466),(369,37783211944481458322112560),(370,111225787599529898595065903),(371,66196141712057802028720186),(372,120410819158130),(373,117112149532786),(375,1058466318552809536),(379,942144),(380,119857236664347),(382,116562393710707),(383,119860928594035),(387,9187559513781317812336),(400,76473450479738995382894798),(401,120410684416114),(404,136905641074802),(406,1013424829015400495),(409,1771099123350428106766),(413,1884190),(414,581900735316480047879944200306),(415,15436898419),(416,132506252443793),(417,1017933926604423282),(419,12765556771658043711519),(423,1139547610761887858),(424,569498362565541990585361358879),(425,74961444299150665274023967),(426,136903292002418),(427,1139540463198052466),(428,623996741871657937073956601970),(430,1121528813870293106),(431,1058473471284658290),(433,100955857867288851299688462),(436,1072086299601892661338254336017),(437,15938423776683032698894),(440,106394770266968805148909648),(444,139104932995279),(445,3579060207453001211918),(448,115),(449,9187518997333362139250),(453,579423646275164631313378697230),(455,136354474958906),(456,124259646742642),(457,3394610782210705539086),(458,136354475475033),(459,626472924366146538419389079759),(460,10551929466763308425241),(461,1585333595798102089),(462,309519467786282299260091490318),(463,124259109585010),(465,927827290380279867),(471,1026944424864284879),(481,76473450479741744631734386),(482,623992510003987340193853915183),(489,2028478672963555933725056765018140),(491,1121528814138876018),(496,1062978720179503218),(497,1026942225773822109),(499,104576031409769848825667615),(500,8634004010904221769771),(501,1099002568523808882),(502,1026944424058880157),(504,16711590002),(505,1139536064882999453),(506,9335174021863693779058),(511,4169450606597081890863),(515,614090803705735665615608791154),(518,990912325082046578),(519,1508768004086399055),(520,76171182131349938308202610),(521,15705358563),(522,76472970792323388858908786),(523,127008761307271),(524,282282671486287056044932063263),(527,16913318106),(528,3357676757270472679446),(530,626472923923406661850783613042),(531,9150688572223633391731),(533,31738103154494604124217358),(535,1080987066072694873),(536,11807051246232075632688),(538,626470506330030860124707995828),(540,5132046386948918432420138231324848),(545,2914878330610391531537),(546,8486150848331855028246),(548,1099007517198327922),(549,72543149883980306501066778),(554,1008919572671488015),(556,1017937225139748978),(557,1080977167783157775),(558,8855486620551492485288),(559,1117024664621220008),(560,34156139337732942140547119),(568,1139547610090455154),(569,138548934615101),(571,1058470171139219594),(576,9298140877039728304144),(577,9298276030114096889970),(578,8671014676764458287218),(579,9335169526508390031475),(580,1139547610761625714),(581,1139531664151781490),(583,8412701699742826209419),(587,1058466322915647630),(590,1121528812594897041),(591,1139547610493157490),(592,1080977166776803392),(593,9335174026810422042738),(594,1135039063399170220),(596,13578388967448719925321),(597,1080917242319331386),(600,123616354661143794283773986),(601,1139539913844629618),(602,9187537018878160076914),(607,1010265462141132823407404638274),(608,126457662562382),(609,4612203982417885093917),(611,9187523452546557943867),(613,3579082731498989117471),(614,15436824666),(615,76473745654670720772038770),(616,136904365744242),(617,1139547609687883890),(618,1771099123350428106769),(619,139104932528242),(620,139103388999794),(621,1017933374499733618),(622,1058472919582457970),(623,2031731),(624,1884275),(626,126453501583376),(627,1058472919582482546),(628,1099007517198532722),(629,74962293205176722878677106),(630,124255217016946),(631,1121528813870030962),(632,8634067138824910782578),(633,8412697181297912905842),(634,139104932921458),(635,9335174030110500823154),(636,76473745654662473360932978),(637,1058473471284396146),(638,9335137989766931775669),(640,1135030266030686301),(641,8043708243427744768027),(642,1121520566325100658),(644,76473745596093685287944306),(649,1837534626316075094),(651,76473192193796215496368242),(653,8744553896798023327803),(654,1085497268072366281),(655,4464621025927287545903),(656,138548934582331),(657,2203913),(658,123615100291544634567647238),(675,136905372786872),(679,14351864145614343323654),(680,1035941727305842822),(682,139104932765880),(683,14315123789751604543522),(684,14942159955973048975366),(685,15089733908562725388294),(686,15089887040847405711394),(688,3514655),(689,3547451),(690,1860030631871299598),(693,32342123274879160088256529),(695,4612122917624860860447),(697,3350797),(698,136355146301483),(700,3514641),(701,3547409),(709,1053967118582825098),(711,3383583),(716,3547423),(721,1765477032278147158),(726,1040445877024596103),(727,3219755),(729,2629935),(731,3481903),(733,3547439),(734,1080987619922919581),(735,8855491110951476633678),(736,1139514620849135674),(738,3383611),(739,136905372786869),(744,80273610948675),(751,3219811),(752,9298212975316300472413),(753,94904624852840169098043423),(754,14647165200672710262850),(755,14942313105852063088706),(756,15052993570294320398402),(757,981870487184056384),(758,3219787),(763,3481935),(764,3514703),(766,1080950231963402264),(768,3449175),(770,3383643),(773,1026942225236975816),(781,1026919682966642856),(783,1035908187906162790),(790,3383659),(791,2973999),(792,1562807901146923050),(801,94909827478717237681414170),(802,1080944184179867760),(806,297140974714950986839901093940),(808,1116972981198831736),(809,1053922586415644778),(810,1288061931101593614),(812,114363102478351),(815,4612208486017445355549),(818,1585329197751697487),(819,4169450593402942357552),(821,1022604971449958754996294475818),(823,1040445877024571527),(827,12148105354),(832,16913318012),(856,1116979028982431768),(860,10552591572331100192815),(865,15436316700),(876,3579078221848289452046),(892,1058460275534078091),(893,1121528814205984976),(895,80273610948666),(896,80273610948672),(897,1035948324778795213),(899,1080943078694838302),(903,1008886590141939808),(909,2951834876848101343246),(911,2914918868503522131982),(915,1139547611030405333),(922,1116976276310319127),(925,1085492868750647503),(932,1121523315976560841),(936,1288155947735384166),(969,16644685902),(981,91282533384915406173888526),(982,1080992560945946667),(983,113253590360079),(1015,1116991675178483832),(1017,2031674),(1036,12322934001327489499206),(1037,113813011112078),(1038,2031846),(1039,2629919),(1042,1288079525166702614),(1043,1288165847500521494),(1045,3547457),(1047,157784281120816),(1048,1008859099196284955),(1050,3383599),(1051,136351522848936),(1052,34155733486838173420216342),(1053,34155733468823774910734358),(1054,127558852665479),(1057,3579064711049407315990),(1058,1072082975572320985181528924174),(1060,1139543212648267957),(1061,1026937277300465809),(1062,136355146186839),(1064,37783101309046414865981457),(1065,1441214007528063023),(1069,16644964464),(1070,16644833376),(1071,15435751482),(1072,1585329197751664657),(1073,16643711040),(1074,1288079525166702606),(1075,7343049349592778218679346689310730),(1077,11142315338119512449038),(1078,9298240006262598221958),(1080,1771099123350428139534),(1081,1117024664621293736),(1082,264938815665515144167096033306),(1084,1085496716772851885),(1085,995363693812990016),(1086,1058466873409659027),(1087,2398346971951317434382),(1089,2398346971950243561486),(1093,3514721),(1097,24181431311148993462222862),(1099,9298239962829606887517),(1104,616566985867709923647262564411),(1105,37782510941179012280967216),(1106,3416379),(1107,2580767),(1110,8412728729038447321295),(1111,1139536065151606984),(1112,942110),(1113,626467483757186866425871523994),(1115,1026944424327389391),(1116,1013426478417297472),(1117,1085492868750647441),(1119,16913465468),(1120,2892119),(1121,3416445),(1122,14315123807345938333762),(1124,2031646),(1125,3579064711052628901902),(1127,2535581007247792759327058047754287),(1130,3383631),(1132,3416411),(1133,1139547611097473208),(1135,8634058125577939419334),(1136,1134990677303369817),(1137,16644276252),(1138,940910601039015841510602686524),(1139,1085494517682217095),(1143,1035913683047817277),(1145,26296534905575736283963406),(1146,2398328957551734079502),(1147,14020088505352482938909),(1150,126454307012635),(1152,3481969),(1154,1080992561818869790),(1158,15101296721),(1161,13392899209596144156732),(1162,136905574113449),(1165,1085492869623087313),(1167,11142315338119445266446),(1168,2398346971951317467150),(1169,1139543212648317117),(1170,1135026961186545691),(1173,10552519474048621862934),(1176,623997044324487280414646984908),(1177,129207784136843),(1180,129207784038539),(1181,1139543212648317098),(1182,9335079442422691348680),(1183,34156139369243293977493518),(1184,3481963),(1185,139104060407989),(1186,3416427),(1190,1135035757279698987),(1191,8892375604000980631728),(1192,131956831314032),(1193,132506252443855),(1194,1058466323049865370),(1195,138553901154419),(1196,131951059542065),(1197,1080943079768596527),(1198,14020088508102268911676),(1200,13577366650333239574576),(1201,1026944424931451080),(1203,1026919682631073959),(1204,58828167438379),(1206,16710967353),(1207,1121530463741853896),(1210,1288149350664626190),(1211,309517350763947246979794550798),(1212,111527207249060129654824974),(1213,1012721393541574235948121702410),(1217,37783101309046415268732945),(1218,1288077324264357913),(1220,2213875024314985824270),(1221,123709823754443),(1222,127007620407462),(1224,1292566082363932698),(1225,26296350451642499535708185),(1228,9298244509318241714380),(1229,13356005721448725102666),(1230,1058470171944542346),(1231,3579064711049407315982),(1233,1292601816894627888),(1234,1121531012893655225),(1237,114363102093451),(1241,1139539913509396685),(1242,8670987639219748421766),(1243,132506655146153),(1244,122408351372412926619615298),(1245,14020966716625669070901),(1249,4611978784841981575194),(1256,123617277192009961460531234),(1258,15906644173),(1259,136904701657257),(1261,15101239342),(1262,1441187618846318617),(1265,37782326473739374294351901),(1271,136905574195431),(1273,9335151511563212128460),(1275,9298244509318174744777),(1278,122105197422654854925770786),(1280,1058469622188753101),(1284,37783101295536166142435376),(1286,623997044324487282064988283088),(1289,9298240005718076661856),(1291,8707921672962785788108),(1292,1585335794821455960),(1294,175929444278332),(1296,8855473062466562695215),(1299,11585118260681968443421),(1303,2398346971951317467174),(1304,76473450461721297466007696),(1306,2398346976348290105366),(1307,9298240006267967611082),(1310,13577366650333239771216),(1311,626472924366164552817562976456),(1317,7383693401798483610300883088785451),(1318,120960977551507),(1321,14020088509751939129436),(1325,1085487920612253835),(1327,127558852591785),(1330,1085496717980950733),(1331,1585329197751664719),(1333,8892357580805170086086),(1334,117570471193471488694116358),(1336,8301971695704533606534),(1340,127008761258150),(1344,3579082725447916797974),(1346,990912328505090187),(1347,129208119345182),(1349,120960977158219),(1350,2398346977998698528794),(1352,8412701700842472407194),(1353,1085496717980852429),(1362,129207784521866),(1363,1441220604597854256),(1364,136905372786914),(1370,16712081577),(1375,130306826453197),(1378,16712007833),(1380,136905574121529),(1381,8412701699742960402574),(1385,16712106137),(1386,12765561280206010277919),(1388,1040445877025063113),(1389,1630414672719790122),(1392,11806479192865622056977),(1393,8634058125027780444298),(1394,1121528813870399654),(1396,128108541304966),(1397,1121528814205796553),(1398,129207784546474),(1399,15435751488),(1400,16108011632),(1401,113259361722383),(1402,1288079526509109279),(1403,131951865233435),(1404,1085496717980573866),(1405,12322934001327489499150),(1406,3948017612972643278879),(1409,113253993013263),(1410,1445705513467076639),(1413,98967590600768),(1414,5301854223),(1415,1040455772562333830),(1418,121510666330258),(1421,7583834161),(1424,2957607),(1425,1135030811692597264),(1429,1085466478122246174),(1433,1085492869623152852),(1434,1139544862318485692),(1436,1053962164874338334),(1438,8855419053355559501905),(1441,155186539809360769894013406616960666820642),(1442,109412398870107956041179215),(1443,13355929156955920621615),(1446,8043708269824413597895),(1448,9150666051479267508390),(1449,129758144512172),(1450,37783101309053562094321711),(1451,1085466478122246202),(1452,1058472370161959051),(1454,13355924648408021327914),(1455,91281499948405366939050026),(1456,124806650757288),(1459,1292595219824869423),(1460,1026944424797143240),(1462,127001244287006),(1463,136904432885932),(1466,126458467868762),(1469,15435980858),(1474,128658296430698),(1478,10201022487),(1480,1035926881885814886),(1482,10551947470166701629457),(1485,12322780866295170981919),(1486,1441214007528095791),(1487,1621361843598065703),(1490,262473514905463726972644950026),(1491,1288072927291629590),(1493,131951059410991),(1494,109412398870107956040917039),(1502,1855551770315939888),(1503,123315045737123898500644930),(1508,1058466322915647623),(1517,18136064199188363872485390),(1521,11584825526706189361181),(1537,9335151504965135564988),(1538,122406174417886809864421391),(1540,1139543212648169648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2386730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135c02e84dd00a1 0x14442e9802d0472 0x19408d80670b1e 0xb3c03d808f0606) (w 0xeb41678acb008a 0x8b40304051829a 0x2584053877480bb 0x2eac2188097014a)) (q (w 0xb4187873b069e 0x8ac26e8a85050e 0x24042e9851100ba 0x19c08b85950b1e) (w 0x3a403180690202 0xbd41748051076a 0x143c0a68045059e 0x36c06b80c9008a))) (q (q (w 0xb601280bb006a 0x1fca028c11f007d 0x11cc120405d8c86 0x136c3b6875303da) (w 0x14bc2808433074a 0xbe4083823909ae 0xd34092850b023e 0x9fc14d804506e6)) (q (w 0x142030c2ff06b6 0x186030860d0b32 0x1842e5856100a1 0x93409088e280a3) (w 0x1862c785d3143a 0x1fca01fc121007d 0x218c01f885b00c2 0x2c544a98ad3008a)))) (q (q (q (w 0x2e9201fc35b06e6 0x1fb4210806b071a 0x2b414a885d15aa 0x18041c3838f0a16) (w 0x24ac2c8859311b2 0xd3417a804500ce 0x1861b0804d0516 0x182035c95904cd)) (q (w 0xdcc028803f15a6 0x324016835b05fe 0x2ec01a80db01ae 0xbfc279402d804a) (w 0xb40a381450286 0x53405d8025006a 0x5140a18836807f 0x155417e4051828e))) (q (q (w 0x5140a180b10a12 0x2662030c14d028e 0xce457487030026 0xa1400b806115ca) (w 0x26740338653032a 0x1c3c02882390dfe 0xeba009c13b0086 0x2ba4229837312c6)) (q (w 0xfc0098ac515a6 0xd406d802d0066 0x32405d80d7004a 0x5140a38837029a) (w 0x9401a802d0286 0x11cc3a540138176 0xbe41d240178a42 0xb1c4b740258a02))))) (q (q (q (q (w 0x10144608386805b 0xeac58a40338516 0x2a4c0a68210806b 0x10e0a68288807f) (w 0x22da028c14d115d 0x53448d4061829a 0x29e0a68358812f 0x24c205dc14d1419)) (q (w 0x53451f40d7829a 0x41e0a683e281b7 0xfb208ec14d080d 0x5341f9412b829a) (w 0x5160a68a908287 0x10520a3c14d1595 0x53449e4153829a 0x6460a688b282db))) (q (q (w 0x22b20d3c14d1665 0x53439d41ef829a 0x88e0a6860a8423 0xb2a12cc14d129d) (w 0x5340594285829a 0xa260a68a6a8167 0x22ea145c14d12c5 0x534601429b829a)) (q (w 0xbf60a684f28597 0x186a06ac14d01a9 0x53442542ff829a 0x8ae0a6822a8607) (w 0x259a0e3c14d038d 0x5340874345829a 0xd660a68396821f 0x1422143c14d050d)))) (q (q (q (w 0x5345b44361829a 0xdbe0a6842486cb 0x58a1b9c14d0871 0x5342474163829a) (w 0x5660a6815886fb 0x1d21c7c14d0869 0x5341d74075829a 0xe960a68516872f)) (q (w 0xcf2070c14d01c1 0x534098433d829a 0x7a60a681e88263 0x44210dc14d0435) (w 0x5340fb4111829a 0x4f60a6813c83ef 0x133a1d4c14d0785 0xda43ba414d829a))) (q (q (w 0xed41dc822f0c3a 0x8be3f187190f12 0x26408c810900e1 0x72a038c5790ac2) (w 0x189c03885b900a6 0x11f42f4827b0ae6 0x12b4257841d08fe 0x14e0ed813f06ce)) (q (w 0x8c05580c10039 0x46c08c809b025a 0x16642bd88450396 0x100c02986490b76) (w 0x57200ec1db10c2 0x5bc2ac85ab085a 0x12bc09680230156 0x72c08d81190136)))))) (q (q (q (q (q (w 0x16ec2cc857b1202 0x76c00e861d0c2e 0x1c42918040803b 0x12bc0d9817b01ba) (w 0x46c4308403095a 0x222c31f80990136 0x16e441a85790ac2 0x21ac3a6402383b6)) (q (w 0x1413980230083 0x160ed801d04ea 0x251423581950e99 0x104138826d0b6a) (w 0x9bc1368346803b 0x10615f80e08047 0xf643c2840f1031 0x14e136826b0772))) (q (q (w 0xca4038c50b0f1d 0x17440b28a790086 0x1e042748a010386 0x2a9204cc2bf015e) (w 0x59453c80430592 0x26e15f80af0ba2 0x2ae16989330769 0xafc04c82e90136)) (q (w 0x56c26880708133 0x29e404d816105a6 0xafc04c828b07aa 0x244c4cd40718f02) (w 0x27dc3c884730f16 0xee414583d907b6 0x1e243b3827104da 0x4c455387908133)))) (q (q (q (w 0x142c31a878f1056 0x9c4136819508d6 0x7643a687310ece 0x1e2439887810ece) (w 0x9fc0f4409b80e2 0x26c3c581a712a6 0x1c6038809900e2 0x1c43c385110f01)) (q (w 0x2bc0e3813680e3 0x26615f82cd09ba 0x93c4cd82c10c69 0x1e2c3b3827104da) (w 0xa0c1ee80da8137 0x1f433e822b0416 0x1cc40ec801d00f6 0x1e2404d87910dbe))) (q (q (w 0x1dfc006874d0132 0x1e1c285878f0ece 0x763c0878b0a22 0x1e4423c8053069d) (w 0x2514138899b08ca 0x1c43c288190bea 0x1412029c26b04da 0x29e4021807185d2)) (q (w 0xb2416985d102ca 0x2bc4eb84d102b6 0x740298789057e 0x142c288878f0f0e) (w 0x1e0200ec78b0f02 0xfc45b040538a16 0x7da04cc879156a 0x1dfc1ae8ab50422))))) (q (q (q (q (w 0x11ac31985f91736 0x1e1c1eb8789032a 0x1e3c398874d0a22 0x743c086df00a6) (w 0x76138826d04d6 0x12cc49d82ff1811 0x57a029c2bf136e 0x18c4011409b82ca)) (q (w 0x9b43a686df032a 0x30600e878304e2 0x174402181f5073d 0x275c0ad82d1058a) (w 0x1e2415f84d10e92 0x14443c387310182 0x1e04285878f001a 0x2e6c39840c18efe))) (q (q (w 0x1e0c01186090bee 0x9ac060874d003a 0x2f8a00ec6df04da 0x143c3c04023849a) (w 0x23cc352401d803a 0x30637382270472 0x21cc06dc2eb0a09 0xb54185806104f2)) (q (w 0x71206ec181026a 0x4260af82bf043e 0x57c15f821f073d 0x426008810906b6) (w 0x2a1c17c83930159 0xd342a583b907de 0x6dc0e2807b0906 0x7d406e846f029e)))) (q (q (q (w 0x9f409a8aa5033a 0xd7c0c082bf08be 0x376084815f0136 0x71402182231315) (w 0xafc22984b5043e 0x19dc24141378302 0x37413c821f00a6 0xd7c0af82bf026e)) (q (w 0x7d409a40dd8212 0x29c41fb4137873e 0x1841f583970a7e 0x8d426e8aed05aa) (w 0x26c084813701ba 0x29a04dc2bf02be 0x8640d08531092a 0x10c53c823502c2))) (q (q (w 0x102206ec2bf15da 0xd6c06e41098a7e 0xb541f5801109b6 0x13740218291055a) (w 0x37604d82bf15da 0x37419484490a59 0x4d41688484826f 0x5245a8845f006e)) (q (w 0x2d3201bc2bf094a 0x8d4175803712a6 0x9fc04d8aed09ba 0x4dc15f80dd0722) (w 0x2be44db81a0827f 0xafc15080dd073e 0x137411a8037027e 0x37413f809b15da))))))) (q (q (q (q (q (q (w 0x116209bc137057e 0x4dc00882d50602 0x37404d8aed09ba 0x16f412f4137857e) (w 0x152410684090602 0x4dc49d849505b2 0x137406e839f0722 0x37604d82bf046a)) (q (w 0x10c09182d9005d 0x102410682ab0696 0xe4429f83ea805f 0x99c3a5402f805e) (w 0x163c45285d3047e 0x1cd449541378b22 0x276c543832d026e 0xcdc123825f0242))) (q (q (w 0xb6422c820d0a92 0xa440218051008a 0x63415f81ed005e 0x4c424680dd0376) (w 0x10a017c09b0926 0xa4c1cf81090556 0x26c15f8493005e 0x14603080fc805f)) (q (w 0x14407ec1f10811 0x42615f802f06ae 0x4de14882c50085 0xbc1ab83e10212) (w 0x4dc07e402f8136 0xf8404d82bf00a2 0x285c180840880a3 0xf8402882830722)))) (q (q (q (w 0x1162028c09b057e 0x10444a9820f057e 0xafc13f82830722 0x374028846f005e) (w 0x1444ea804281fb 0x440ce410981fa 0xfac0be81a109b6 0x29e4156841104b2)) (q (w 0xbc04d82bf04fa 0x37402881bb08de 0x462017c10901fa 0x462028c08501f2) (w 0x264408b4085905e 0xc84424409b81f6 0x86c14684e881bb 0x3f619482b281f3))) (q (q (w 0x812084c50b0089 0x3741c741378bf6 0x4fe18186f881bb 0x1ed4578850f03c1) (w 0x5863d6846a829f 0xadc03d830d08b5 0x8942358655086e 0x172c11389410ac2)) (q (w 0x102c12181ff0b92 0x78427687ff0f5a 0x1bc405e80b701d2 0x1ddc11d86cf0ebe) (w 0x1ed205bc06701fe 0x2de05b80bd8a1e 0x1434057814f0825 0x19a05bc0b70fee))))) (q (q (q (q (w 0x202c12782a30f5a 0xafc1dc84e3058e 0x2bc1d982b310b6 0x1d7c05b832303ea) (w 0x19a0a7c0bd0eee 0x14ec331862d02c2 0x10341db83b9056e 0xafc3ff84e30816)) (q (w 0x202c1278af1015e 0xc8c0fa82b3058e 0x1d7c3bb80b710b6 0x9940b981de816f) (w 0x586415856304ce 0x2da0b7c1cf1241 0x2bc40a78af7017a 0x53e1408066816f))) (q (q (w 0x19c4ac807d0109 0x2dc11380e5010b 0x48c34787770de2 0x2024118808482f7) (w 0x1bc4072868f0d5a 0x93c1834085816e 0x1d7c0728085029e 0x1ddc09086f1016e)) (q (w 0x2f40bd81230d1e 0x17c098880a810b 0x2dc3e3885b15e2 0x2f43da80850d9e) (w 0xae45258b5c810b 0x202c2b787b4817b 0x1f1c11c875f09ae 0x2143eb86f1016e)))) (q (q (q (w 0x2dbc26b414f90b6 0x216c0e0847102f7 0x100450c83b91016 0x10bc4c2858f0c26) (w 0x7d40a786ad0f6a 0x1f5c37880b70f8e 0x742ad4085810a 0x5f600e897a829f)) (q (w 0x179a0c0c01d0bc9 0x74462419d803a 0x6ce00e85e88343 0x153a0dbc01d04f5) (w 0x7432641bb803a 0x71e00e83d28387 0x2d0a0e5c01d0a49 0x744dc41db803a))) (q (q (w 0x7c600e8bbe83c3 0x3012102c01d119d 0x74536420b803a 0xf600e803c841b) (w 0x12fa107c01d04ed 0x740d64219803a 0x86e00e8368835b 0x11200ec01d0305)) (q (w 0xcd41ac4007800e 0x7fc2198ac88307 0xc343d683770722 0x216c34784dd0456) (w 0x1b3c11d828115e2 0x3a4034810100c6 0x1ddc16783b1076e 0x26aa0ffc6f10ebe)))))) (q (q (q (q (q (w 0x8ec140868f0606 0x19c07487770de2 0x23bc43a87f4843f 0x1b2c1168b591442) (w 0x3a417a875b0ee6 0x88e03380630202 0xdfc08b89050149 0x1741a78a13080a)) (q (w 0x176c2c785c51116 0x19c5ce86670ba6 0x11ca052c0450a16 0x29605282470a96) (w 0x1b743b7807d0009 0x294002c67b0eea 0x8ac18780611756 0x88c26e8309050e))) (q (q (w 0x114167804d0a22 0xeb4031806901d2 0x19c1748101043e 0x2941088308814b) (w 0x29617482cf00c6 0xa543f980ed0501 0x19c10fc8e31192 0x1af40ca81b88447)) (q (w 0x19ec3ba86dd0e96 0xa441be80170446 0xed426e81910176 0xa24108806d14b6) (w 0xb3c03383b705d2 0x93414084e480db 0x114361885f01da 0x2ee0228aef0676)))) (q (q (q (w 0x131c3fe419180ce 0x11442f8511103a 0x6e6005828915d2 0xf940dc82ef03f1) (w 0x51c0368ae90322 0x2c52d82110512 0xed41dc83b705d2 0xc9c002400b859e)) (q (w 0x51c04782ef0cf6 0xb3c026876f0e5e 0x1dca002c00b0eee 0x142c288877b004e) (w 0xb3c02283b50516 0x6d40cf4005800a 0x1cc157806f0142 0x23c181813f01e6))) (q (q (w 0xb3c0a3406d859e 0xc14187823c80df 0x1f72050c0c70522 0x28450987550252) (w 0x2072050c95900ce 0x12940a4845d0a52 0x38423a84110586 0x1bc03d80650142)) (q (w 0x2c1dc83e500da 0xed41db82e9000a 0x1ba032c27d059e 0x1f52032c065020a) (w 0x2d540b5868d045e 0x174c3d6894d106a 0x23c4ac806b1242 0xb3c1da83b900f6))))) (q (q (q (q (w 0xbc4018814700ce 0x5141be8043002e 0x140058065050a 0xb3c1da83b705d2) (w 0x6441488092800b 0x184145806f011e 0xed4174800507b6 0x206a002c2cf076e)) (q (w 0x2e0028063059e 0x1d7c3b28b550eb9 0xbb44d540318e96 0x404052801101be) (w 0x2d642094061800a 0x18c03080430722 0x4408080df0016 0x1dba030c005014a))) (q (q (w 0x222c2e98403143a 0xc412085cb0b8a 0xa2c1dc80e903fe 0x19c26e816d002e) (w 0xacc0f6830f00d2 0xc24176804306ee 0x2c167806300c2 0x294008810101be)) (q (w 0xa043ba4031800a 0x13a032c6ef0d1a 0x7b401889ef0a16 0xbb402183770566) (w 0xa2c0308309008a 0x29406f800b02da 0x44002810100c6 0x26d2002c381059e)))) (q (q (q (w 0x1409d800510fa 0x10ac257400b949a 0xe6434d403192f2 0x52027c74f0db6) (w 0x65a00acb39120a 0x16412040618576 0x25a43ba4059847e 0x2f24166800a80c7)) (q (w 0x1ae5b0815a80d3 0x299c10182a701c5 0x174c309826704d2 0x96c0a184fc80db) (w 0x23e0f2821480df 0x50444181af0a79 0x163c2e989bb13a2 0x24e08d85911186))) (q (q (w 0x59a050c9fd00cd 0x2960c384f508a6 0x862063c24b04cd 0x174c30989dd0aba) (w 0x220c2c781d103a6 0x93c067808b0732 0x38e15f80dc81bf 0x1d7c38e87e501bd)) (q (w 0x2079c0cf1076 0x20c43de41018ade 0x4144e187dc820b 0x2de05b8644820b) (w 0x4a63e285e10995 0x4fe097812d0399 0x114285835310b9 0xdfc1c288ca828b)))))))) (q (q (q (q (q (q (q (w 0xf040d68af4828f 0x1f2c3ed87630da6 0x141c15487ed0e4a 0xf040d6416d85f2) (w 0xc3f186cd0faa 0x229417c82290716 0x16dc09f8591128a 0x56a001c9750b2a)) (q (w 0xd344db82b701f2 0x38c2808025074e 0xbe42148003057e 0x25d42c888d900ce) (w 0x67405082668007 0x93401181fb079e 0x2740d6839b0796 0x1d4c3b687cb0d8a))) (q (q (w 0x4fc00187bf0f7a 0x22942db85d30c26 0x25d42c885950b1e 0xbe417a80670116) (w 0x884408400382da 0x109c0a581e68047 0x121c0888b350166 0x9843f74025891a)) (q (w 0x91c12d825d04ce 0xad42f14025804a 0x1d8c07d88030aea 0x94011409d80ce) (w 0x23644a285d3013a 0x98c2c8858f114a 0x1f6c3b180670116 0xc28382a90f96)))) (q (q (q (w 0x106408488028007 0x10a407187f30047 0x96033800305ea 0x4243bd839d1021) (w 0x9404587f310ba 0x5ba001c00300ce 0x962a584b7048e 0x19a001c0030159)) (q (w 0xbc21487f30046 0xe056800309be 0x8e0d4848b16c1 0x297a001c0030f25) (w 0x248c06a409d88a2 0x14e02982bf0662 0x512050c23311bd 0x28414880b38286))) (q (q (w 0x78c17e40a1827a 0x126451884bb1286 0x1cd206ac09d11be 0x26c10f80e3824a) (w 0x142c4718575049a 0x14c0a2804500ce 0x3e626f80030fe6 0x91c546819500c9)) (q (w 0x28c40e7804303d6 0x6a417e8299042a 0x35414880f900de 0x1fcc03380fb0142) (w 0x14e26f800300a6 0x152412382810529 0xce410882d90166 0x3ec02983350662))))) (q (q (q (q (w 0x137c00187f300ce 0x1aa029c04510c6 0x4416880bf09ce 0x113c1af406b857e) (w 0x7d41cf80430522 0x105c549806b09d6 0x2172035c2bf136e 0x93c2b7809b01c6)) (q (w 0x6542b58295117e 0x114033884d10c6 0x14c001806b0fe6 0x2872001c0ad09be) (w 0x1b42574053960a 0x83c289406b8632 0x92c124806b03ba 0xef448085d3143a))) (q (q (w 0x2a0442185950b1e 0xc6407d8429104a 0x114586814680db 0x2c8c00b406d80da) (w 0x26e2b5806680df 0x3340c684790469 0x214c1258249034a 0x24042db85d3143a)) (q (w 0x76421485950b1e 0x51408f87348143 0x209c5ca8693008a 0x1fb439280670142) (w 0xc26f885b0fe6 0x69442940b38212 0x19c2ba81d9017f 0x174c50e824b0492)))) (q (q (q (w 0x10a42ca858f0b6e 0x6a066c7250fda 0x155c06ac325088e 0x6ec1258249003a) (w 0x3440ec8083151a 0x19c2ba837f0996 0x209c432801f008a 0x1fb439287db019a)) (q (w 0xc42d87f301f6 0x1a4a00ec1090166 0x93436981230136 0x174c2e28642803f) (w 0x200c00f809b943a 0x216c3f9810901f6 0x137c001801d005e 0x4243bd4003815a))) (q (q (w 0x100a001c003003b 0x1aa00fc311079a 0x17ec57d406b8c7e 0x76412b803d056e) (w 0x1bf43ab87af015b 0xaa059c0670632 0x24e434982e100e6 0x13ac0e781d705a6)) (q (w 0x5a40ab816510fe 0x10c2278a7906be 0x26dc0578a650686 0x22c0d583a9057e) (w 0xea44088067049e 0xc02287f30a16 0xc64056402b89be 0x22c3f687251012)))))) (q (q (q (q (q (w 0x137c15f80670212 0x31c035402b8056 0xac42e406b8ba6 0x137c020402b8f26) (w 0xae00e80030056 0x9640ab81cf10fd 0xf6c2278a79002e 0x1c6a056c28b07aa)) (q (w 0xc3c07483b1056e 0x69c204834305d2 0xea415f808b015a 0xac26f80670f26) (w 0x48c08140ad8006 0x21cc0a9834b161e 0x26cc20481690562 0x29a063c2bf07b2))) (q (q (w 0xafc1ea8a37006a 0xdc0a48b52806b 0x5940af8a7916a2 0x2bc552886d0592) (w 0x31c01a80ab057e 0xc01580af015a 0x2b6201ac4df057e 0x47201bc28b03de)) (q (w 0xcbc14b833509be 0xb3401b80690016 0x74001802b006a 0xd610782188057) (w 0x1d8c076824d0135 0x1ac41a81c880d3 0x20242ba808b03b2 0x1c943d287630fb6)))) (q (q (q (w 0x229c02e409b80ce 0x1d8c076824d0caa 0x119c01e8634814f 0x941b98479039e) (w 0x13c40118451013a 0x22c05386d307ca 0x1c943f680670aea 0x9620587a51006)) (q (w 0x13c4021807705e5 0xadc25c844f020e 0x2d1c235830f08f2 0x58430e8635026e) (w 0xa5436981cf03a2 0x22c22180a71242 0x204412780670aea 0x1f6c3b187ed004a))) (q (q (w 0x102c02287a51006 0x96001802b09be 0x29c0b381a90da5 0x19c24d808b0a3a) (w 0x1de4db84d9106e 0xff4107819d0125 0x1ac2049c37f0712 0x7c18a809301be)) (q (w 0x74c0b0861d026e 0x29c49086d303a2 0x15d4221808b052a 0x1dc408824f00ce) (w 0x1e943b187250fda 0xc26f8045004a 0x10a404d802b0fb6 0x250456d40258056))))) (q (q (q (q (w 0x1ec2e483390612 0x934053805d043e 0x200c3b186d301da 0x194202ec57500ce) (w 0xf94206802311ce 0x8e205800500ba 0x11ac03d862f123d 0x10f415b830b02ae)) (q (w 0xa4422781150662 0xa5419c85ac80ef 0x19ac32885d315c2 0x17403b8107081a) (w 0x1d8c0118811049e 0x15d420580051006 0x1de015800300ce 0x1405784170ca1))) (q (q (w 0x72c15e846a8137 0xf4438863501ee 0x3641ca801a813b 0xa5c3378039061e) (w 0x27200dc83d0882 0x6c03d893f08fa 0x6441e8441008e 0xf9420686510b16)) (q (w 0x15d40ec82051022 0x202403486d300ce 0x1404d840b00ee 0xc1d0802505ea) (w 0x1d8c39287ed09be 0x6601588030fb6 0x3b4033845512ed 0x42400c401b8d8e)))) (q (q (q (w 0x960ec8a8c8033 0xe609681750e39 0x69a00cc0190039 0x6401583d909e2) (w 0x69a023c00309be 0x11c4fb81e90516 0xc26f80190056 0x1b4c0908734808f)) (q (w 0x7642ba80a70666 0x1e4c42d850b0116 0x640158067008a 0x1b3200ec01d008e) (w 0x8c04d40478246 0x137c01580450a16 0xa52011c003003a 0x1742e9812315c2))) (q (q (w 0x15d4127840b0cd6 0x22fc3f988030136 0xa2c03380450a16 0x137c015802313ee) (w 0x218c00e80190006 0xf640874023808a 0x137c00e80190056 0x1a4471405d8006)) (q (w 0xf6c022850b10b6 0x8c00180190056 0x174c2ba866a8033 0x26c1278a1d0816) (w 0x22fc3f9885b1006 0x8c00c80450a16 0xc015801d09be 0x2074022886300ba))))))) (q (q (q (q (q (q (w 0x76404580308007 0x1aa4092868a8033 0x6b408c401d8fa6 0xb3419e85508047) (w 0xbd424b88b905de 0x171c03a402b85de 0x2aa202dc05b011e 0x12441a2405d82aa)) (q (w 0x13ec01f8a1713ae 0x262268009057e 0x7da01fc44d09e9 0x1de00180698122) (w 0x176c11c888b06e1 0x151c11381cf04d2 0xd2410e898c811f 0x151c022808f021a))) (q (q (w 0x1dc187807f007e 0x1de00183810012 0x16e03b805b0005 0x16c03fc35d0535) (w 0x16e001838100ee 0x1de2dd813f0079 0x1f743eb824f00a5 0x14e3aa87970f7a)) (q (w 0x61a047c4ab0e9d 0x114048c4cb0772 0x1b0424583608137 0x132c1dc83c10382) (w 0x2cf404d808e813b 0x106405087d4814f 0x1e5c3de87d704c6 0x10a43aa870d0f9e)))) (q (q (q (w 0x100c1dc84d28143 0x1dc35d861d0b82 0x1d7c3d781d90db2 0x1f1a055c7570ea6) (w 0x17dc078409b8136 0x22c2ca899f008a 0x27407d806704c6 0x2e9a04ec2c7122a)) (q (w 0x1ac045858f028e 0x11404e870b0f2a 0x29c055809b03b2 0x145448a80670142) (w 0xe7204dc2c70852 0x276405806708b6 0x93c50e81890ba9 0x23c04e83190f4e))) (q (q (w 0x2d7c03340a1967a 0x1445a282550332 0x16ec2cc862d143a 0x187430981331056) (w 0x168c20185df0b5e 0x1d3c3af83bf0002 0x10a400185150eca 0x29e58d88a280a3)) (q (w 0x1e9c3f8872900d9 0x1454028809d014e 0x28f402b40518006 0x17b40db829f054e) (w 0x684106811680af 0x4dc1c6837f0112 0x7c1e480570b46 0x240444584050806))))) (q (q (q (q (w 0x176c415858f11aa 0x93c50e85d30bb2 0x1efc3ca87cd0f8e 0x28402887530e16) (w 0x26c214851500a6 0x146001805b0702 0x25141f384c90179 0x164457a405391b2)) (q (w 0xeec0c0863700a6 0x14345c287df15fa 0x14e1888315094e 0x2e1415c8b0d0e35) (w 0x2dec260805301f6 0x14e19f853301ba 0x93c0778b0d0981 0x14e0298b7b12ae))) (q (q (w 0x107c022809110bd 0x16e2b7804480af 0xc028805300ad 0x1aa029c051099a) (w 0x14344a8871503b2 0x145403382630b1e 0xc02884c116f6 0x15e0288b7500a6)) (q (w 0x1d3c3d781d90061 0x23c03380318ebe 0x15bc340406b8eb6 0x11426583b9030e) (w 0x14c028800300d6 0x64033405780ae 0x1f0c59e87950f8e 0x66028805300ae)))) (q (q (q (w 0x6600c80510051 0x146001838107ad 0x146028805d0005 0xb1c0de891500e9) (w 0xb0c4f7405389de 0xc3c0b480e700af 0xb0c18780e680bb 0x4da035c9ef00d2)) (q (w 0xf433c861d0636 0x1bf43ab81cf16ae 0x1b402e804a80db 0x13bc03387af008a) (w 0x1d3c001844d00a2 0xb9401e864880a3 0xafc059403d83b2 0x1ebc01e405d8e9e))) (q (q (w 0x1d74052876500ce 0x1d7c047838100ba 0xc3ab86fd00a2 0x8c367403d8032) (w 0x75202ecaf700a3 0xee40838665002e 0x1fc403b864880db 0x22c0ec8a09095e)) (q (w 0xee4083805c80eb 0x14202ec7e50e3a 0x1f9438e8af7112e 0x10c174838280a3) (w 0x21b40b2815f14f2 0xb2416980a507ae 0x275c05784d102b6 0x1ac5544089857e)))))) (q (q (q (q (q (w 0xa035c0670116 0x1b402e408f814a 0x24c07985fc80bb 0x58430e8137062a) (w 0x248434781d303a2 0x1eb4028824f0886 0x22c38e87e51016 0xdaa028c2db00ce)) (q (w 0x76403a841b00ee 0x10c028806d8632 0x19c045805d09e2 0x1ac0478089008a) (w 0x6401e83810006 0x7c049840080a3 0x7440b0861d026e 0x1eb4127892103a6))) (q (q (w 0x22c38e87e51016 0xc640a38838803f 0x77a00fc08b003e 0x184132817d114e) (w 0x58433586350ba6 0x18840e981d10266 0x7c412781e11242 0x1f943ff880b0f5a)) (q (w 0x7c1dc808b0e3a 0xa74033808b00da 0x224035808f00a2 0xe0402284290006) (w 0x2ef200fc019007a 0x102c086866b039e 0x14612781790086 0x9f416b80571551)))) (q (q (q (w 0x6541dc84f100a2 0x14c3d380671142 0x219a028c0890f3e 0x17bc100813300b2) (w 0x7840c081c30c42 0x14e425483cd0792 0x230c480888b11ca 0x17642ed85c50c5a)) (q (w 0x16fc50e85d30baa 0x1e8405287a7049e 0x7c3cf879900a2 0x10a401e83810112) (w 0x641d080030a2a 0x1b2c47e8022803f 0x1b2a011c7df0e2a 0x1ff201ec02307a2))) (q (q (w 0x138201ac7df006a 0xf940114051803e 0x1e43ad40238772 0xdbc11b849e80af) (w 0x94427c825b08ae 0x8c2a4841309e2 0x2e42011c2c7029a 0x16625e849d03ca)) (q (w 0x14441ef810708ae 0x12c401a405d861e 0x184c0c781730482 0x2f6c51a8883114a) (w 0x4641c285910b1e 0xecc15b80e90e3e 0x1f7c1aa805d0762 0xc6c34583110e2a))))) (q (q (q (q (w 0x93c288808b06f6 0x2bac28d84bc80bb 0x1861dc810708ae 0x2bac02c846d09a1) (w 0xed4164804308ae 0x34c1c3405980c2 0x187401a81cb051e 0x74404981610c06)) (q (w 0x1fd40ca892103a6 0x1c543ef80e900b2 0x1a2c18a8311061e 0x1444045837b0636) (w 0x74c2584059849e 0x99c1328035031e 0x174c30982410486 0x4642c8858f114a))) (q (q (w 0x1741a682e900b2 0x8c340824f007a 0x1c5418c831115e2 0x22c288837b0fbe) (w 0xc033804500ae 0x8e00c8051003e 0x7c01180790f39 0xa6c08384f0803f)) (q (w 0x73c342804b0316 0x11540ca89210886 0x1f74033824f0036 0x2243ea879700a6) (w 0x91c22982ca8037 0x6540608921093e 0xb1c033845503b2 0x289a011c0890faa)))) (q (q (q (w 0xc4c0e181c70402 0x19a01ac36d062e 0x257429c803505ca 0x17642e288c31202) (w 0x93c50e85d30baa 0x11401187dd1426 0x2243ea801b0fae 0x1f3c3aa83a10a2a)) (q (w 0x641c080290f2e 0x278a00cc01f0006 0x6e32f83c7098a 0x71200fc3290a59) (w 0x23da009c0130172 0xee44f9402387a2 0x8e23d80228053 0x19c3838af302d5))) (q (q (w 0x6e261801a806b 0x228201bc0370015 0x11dc021403d877e 0xe2028c01101b6) (w 0x5441a74039825e 0x5fc2ed84791116 0x11e42304059973a 0x91c26984890772)) (q (w 0x118c17d405980b2 0x2340d88081063a 0x7042458b0a80bb 0x1bc402c86e080c3) (w 0x1b3a02cc6dd0dce 0x10a036c95b0246 0x1c0c06b40758522 0x2b92038c0710422))))))))) (q (q (q (q (q (q (q (w 0x1d4a040c13b026a 0xb72000c7650002 0x1a5a046c11b10ca 0xbac07e408f8caa) (w 0xe00188c88127 0x38416684a302f5 0x2443e9409b8006 0x11419d84cd0a22)) (q (w 0x15c27080030136 0x63401282ee8123 0x2afc17684750612 0x3a407f801707f2) (w 0x7d4191809312aa 0xb3400580b710da 0xc0068067000a 0x24402b84e1000e))) (q (q (w 0xb4409c84da804b 0x1d24268805102b6 0xe0415f804113ae 0x96001800d004a) (w 0xcec26682f90725 0xc2c0f9807b069a 0xab41dc83ef042e 0x13d40c384d7005a)) (q (w 0xc012809b0306 0x1e404f402d89c2 0x19c166802b0016 0x13840128003001a) (w 0xae03e80ea8017 0x2e005802d083d 0xc00682cd006d 0xb41c0802e805b)))) (q (q (q (w 0x187a005c0250016 0x3400280af00f2 0x138400584130006 0xb603c8772804b) (w 0x104c001872707e9 0xde00584e1004a 0xc9418f860504a5 0x13407d85d305c6)) (q (w 0x1f14553824f1146 0x1f5440286530bc2 0x9401b841e8083 0x1af41dc840c804b) (w 0x18b4331802314a6 0xacc3be84e3175a 0x2bc191840b03e6 0x34002870103ea))) (q (q (w 0xb1c48a80608047 0x4041dc85eb0efa 0x8c3b680450996 0x1ddc3ba876f05ee) (w 0x19c00580030e96 0xadc1734023804a 0x18d4336899b14a6 0x1ec1158678806f)) (q (w 0xca401b80770436 0x7cc159876509c6 0x7d405783230816 0xc00680050dfe) (w 0x1d5c37e806703b2 0x15421984f4806f 0x10e2388ae30086 0x89c11c8b8d11e9))))) (q (q (q (q (w 0xbac02184d700f6 0x3437f81f503e6 0x8c00583810006 0x2c540c3404d804a) (w 0x7cc10b84d680a3 0x44030c05100ab 0x1361c08003009a 0xdc02680010089)) (q (w 0x94005875d0eaa 0x19c01181d90702 0x7d419181f2806f 0x4ec09c8292809b) (w 0x34002804d00f3 0xe04030804d858e 0x207c04640618006 0x89c11c807b10a6))) (q (q (w 0x7cc17584d70086 0x18400881f5008a 0x2c0018067009a 0xdc1c08023004a) (w 0x246058870e80c3 0xee41e8840d0d99 0x2a9c2ea88c30a76 0x24e3ea8805049e)) (q (w 0x3a406180c50d65 0x3240678017049e 0x26e199892110e2 0x1a1c34a82050d09) (w 0x26c03d807d0456 0x138c1948093032a 0x7d419180450566 0xc00680050122)))) (q (q (q (w 0x812049c06703b2 0x26e07d89250f7e 0xc3418780cf0065 0x66c4d588e10d66) (w 0xd6c1ba8113023e 0xce0398045069a 0xc0c185803b00e9 0x1ce00180fd0077)) (q (w 0x17142db85d3017d 0x1cc0f682450b92 0x132c34a83b90066 0x91c00b82490496) (w 0x1f34022807b00fa 0x21c454687290fe2 0x654082809b1386 0x3417a80410122))) (q (q (w 0x19c0ec84290006 0xe0401b80610126 0xce00580250046 0x6ca020c1290fa9) (w 0xef41dd820f01aa 0x92c265814f0282 0x21c041820b0492 0x2a3439487f10f9a)) (q (w 0x41404d89c310e2 0x28c0228041032a 0xdc03080930066 0x94033800b03b2) (w 0x132a019c3810046 0xec02282830052 0x2d4322868f00f6 0x3943e380850ad6)))))) (q (q (q (q (q (w 0xc00682c7009a 0x1ffc3af842900ce 0x16c3e340298016 0x21201bc75f000a) (w 0xdc32280b701ca 0xcc3eb80291016 0xc00680230702 0x16cc0b54023804a)) (q (w 0x10c113807b10a6 0x440fa82eb09ae 0x22c4026805500a2 0x1bbc10281d90dee) (w 0x1ba436e86f10dce 0xc01280230db6 0x1ae2008c0670016 0x440058067008e))) (q (q (w 0x68c20983ea8047 0x7040bd4029858e 0xe94014813d07ea 0xe5a014c1a3009a) (w 0x7d419182b30652 0x269411240338006 0x1e409c81350026 0x1414580330276)) (q (w 0x4e0018027001a 0x11400580290001 0xe0401280130006 0x17c01540018022) (w 0x1dd43be876d016a 0x10a4005802900ce 0x940098003008a 0x9e00080110702)))) (q (q (q (w 0x2014546856b00dd 0x19c49287cd129a 0x1f1402f80228057 0x9400980450016) (w 0x70a011c0110702 0xb7c0fd82a506da 0x76c1ff84690a72 0x11ec5aa80f505ca)) (q (w 0x240401c8023032a 0x20d42e2862d1186 0x174c2ea85d90b1e 0x1454015824f154e) (w 0x10a4001800b0052 0x441c080250026 0x19c01381d90002 0x270c02f806c8047))) (q (q (w 0x1eb407287c71016 0x4c00080270046 0xe040148025008a 0x44033800b0006) (w 0x2e7a009c8b10003 0x84216815d1642 0x24845178171054a 0x241412783ff0cce)) (q (w 0x65400980290dee 0x1b7437886ef03b2 0x145400880010db6 0x6033800b0006) (w 0x262005c00306f2 0xc0ac80e1059a 0x2c20f40118002 0x1c2008c3810022))))) (q (q (q (q (w 0xe04005841f0826 0x2e00080030022 0x35c1088abf0df5 0x7d419182b30652) (w 0x34002808100a6 0x1d940808752800b 0x5dc184400d8eaa 0x15ac03d84810672)) (q (w 0x1f743e680b50996 0x3402080670efa 0x1dbc2b7876c8023 0xde41ae80d68027) (w 0x4001838107ae 0x196449040218016 0x43419581cf02ee 0x4c1278021089a))) (q (q (w 0x3402081950022 0x1141eb800506f2 0xe040058429089a 0x36001800100ce) (w 0xf437b40118676 0x2a1c00283790dca 0x1b7437380111162 0x4001800d0db6)) (q (w 0xd94007810a800b 0x6fa006c33505ea 0x5dc0aa81850426 0x32c0b1804b06f2) (w 0x4ac365400f889a 0x1f0c3fe810b0036 0xcd41bc8b7b0a1a 0xc0008005001a)))) (q (q (q (w 0x1419a8003001e 0x1a4005400d8002 0x1419a8003001a 0x6445840018002) (w 0x112002c00105ee 0x1dbc2508b0306f6 0x19c36e800b8ed2 0x2a1c19d400d8002)) (q (w 0x4002800d0032 0x400c800a801b 0x16437a400b80ce 0xc64102851f0dee) (w 0x1b8437886e70dde 0x2c36d86e90dba 0x4006800500ce 0x41f4874e800b))) (q (q (w 0x2c1d18a8c8017 0x36000874f0a06 0xc2007c9830151 0x1d3c3ad8679063a) (w 0x4603380010ebe 0x114123851106a1 0xf6c16384d315a6 0x1592009c81d0246)) (q (w 0x2a9c22285d3070a 0x1ff200dc511049e 0xc7400d833b0026 0x2bc4288879d0d16) (w 0x2eac5798011008a 0x19c270802d0246 0x1d42008c0050002 0x1b0c288824d16ce))))))) (q (q (q (q (q (w 0x49405d401b808a 0x19c0168af10036 0x4602b8011000a 0x1e74067808b1105) (w 0x14440ec801d049a 0x48c0228af10d86 0x141fd8001012a 0x6e016805700ce)) (q (w 0x1a2c2a482470501 0x144407d82c707de 0x207402284cd000e 0x138402b801b0176) (w 0xb40088067000a 0xbe410340078676 0x1b6c3d787530eba 0x25b425740118002))) (q (q (w 0x6e2e9863f10a6 0x1af200ec089005d 0x1b7434e80631326 0x22c04740218e96) (w 0x24344b040238732 0x8c37782090dee 0x163c48081fd009e 0x7645ce85d30bb2)) (q (w 0x409880170042 0x19c1c0801d008a 0x49400280070006 0x2a2a010c0050246) (w 0x214444980e910f6 0x18c3ba831d0896 0x1d2c36e87690cf6 0x2eac1d0800507f6)))) (q (q (q (w 0x1eaa011c00115e6 0x20d446a803506c6 0x2eac022801b0b1e 0x84011800115e6) (w 0x1c0018381003a 0x49a00dc067000a 0x10241ed828b0326 0xc003801b061e)) (q (w 0x135200dc021000a 0x2c34f867f019e 0x16dc02e400b8002 0x1dc2ca85fb0c92) (w 0x1d5c02786790eba 0x2e005800115e6 0x2c0c3b680b50ee9 0x8e000874b0dba))) (q (q (w 0x4400782f900c9 0x7640068049002e 0x4c41e280210046 0xe0400e84290002) (w 0x19c00280070006 0x268c046400d8036 0x457981d90016 0x2c00a86e08017)) (q (w 0x4c41e2800d0242 0x6c01181d9008a 0xe040028003003a 0x8457980070852) (w 0x2bda005c00100ce 0x110c4c4868f0246 0x4c43d6880b049e 0x1c0028381003a))))) (q (q (q (q (w 0x1e843af87770006 0x2c033845b0de2 0x400c40058002 0x69a005c02d000f) (w 0x1384288809f003e 0x8e446d8045083e 0xc033800b005a 0x2b84340400d800a)) (q (w 0x138409180130d16 0xe642c785d30eb6 0x14443b9879d0d52 0x3403380010016) (w 0xd04093400f808a 0x14001809f001e 0x19c00585110ee6 0x61a006c00d008a))) (q (q (w 0x1384006841f09ee 0xcec00180050016 0x3600382f68017 0x1400080090045) (w 0x1da43b7806b0852 0x40068067000e 0x1e0058003000a 0xe041ae809700d1)) (q (w 0x140058003000e 0x2cac03f804a800f 0x1bdc12784430ce6 0x13bc0338195007e) (w 0x1b74370838116da 0x400580070db6 0x3000a 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h59 h80 h91 h95 h97 h107 h108 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2386730 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4159,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1297 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3719⟩,⟨Z310,(R u98 Z1737 98),Z2762,(R Z3907 u107 107)⟩,⟨Z653,Z1985,Z3015,(R Z3988 u96 96)⟩,⟨(R u82 Z1000 82),(R u59 Z2184 59),Z3439,(R Z4081 u107 107)⟩⟩,⟨⟨(R u1 Z100 1),(R u95 (R u91 Z1379 91) 95),(R u98 (R u82 Z2577 82) 98),Z3773⟩,⟨Z402,(R u34 Z1803 34),Z2802,(R Z3929 u107 107)⟩,⟨(R u80 Z816 80),Z2026,(R u59 Z3081 59),Z4011⟩,⟨Z1076,Z2276,Z3493,Z4110⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1470 u31 31) u61 61),Z2647,Z3827⟩,⟨(R u65 Z452 65),Z1877,Z2912,Z3949⟩,⟨(R u18 (R Z900 u2 2) 18),Z2054,Z3221,(R Z4029 u87 87)⟩,⟨(R u82 Z1120 82),Z2333,Z3561,Z4126⟩⟩,⟨⟨(R u65 Z227 65),Z1617,Z2700,Z3868⟩,⟨(R Z590 u16 16),(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125),(R Z3969 u79 79)⟩,⟨(R u91 Z952 91),Z2117,Z3337,(R Z4062 u93 93)⟩,⟨Z1202,Z2363,Z3632,Z4142⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4163,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1305 18),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3738⟩,⟨Z318,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2778,Z3911⟩,⟨Z680,(R (R Z2008 u111 111) u119 119),(R u63 (R u59 Z3023 59) 63),(R Z3996 u107 107)⟩,⟨(R u82 Z1012 82),Z2224,Z3452,Z4093⟩⟩,⟨⟨(R u65 Z117 65),Z1406,Z2594,Z3799⟩,⟨(R u1 Z414 1),(R u34 Z1814 34),(R (R Z2880 u55 55) u64 64),Z3934⟩,⟨(R (R u80 (R Z827 u79 79) 80) u96 96),Z2039,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4015⟩,⟨(R u18 Z1083 18),(R (R Z2302 u47 47) u61 61),Z3500,(R Z4114 u107 107)⟩⟩,⟨⟨(R Z188 u66 66),Z1501,Z2670,Z3832⟩,⟨Z512,Z1886,(R u59 Z2926 59),Z3953⟩,⟨(R u82 Z906 82),Z2059,(R (R Z3226 u125 125) u128 128),(R Z4033 u87 87)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2341,Z3594,Z4130⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2724 u55 55) u61 61),Z3877⟩,⟨Z618,(R u98 Z1936 98),Z2989,(R Z3973 u79 79)⟩,⟨Z970,(R u34 Z2131 34),Z3352,(R Z4067 u96 96)⟩,⟨(R (R Z1232 u87 87) u96 96),Z2368,Z3641,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4167,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1325 82),Z2525,Z3756⟩,⟨Z333,Z1778,Z2783,Z3915⟩,⟨(R u80 Z710 80),Z2013,(R u63 (R u59 Z3035 59) 63),Z4003⟩,⟨Z1027,Z2230,Z3462,Z4101⟩⟩,⟨⟨(R u65 Z127 65),Z1413,(R u59 Z2614 59),Z3806⟩,⟨(R u1 Z423 1),(R u98 Z1837 98),Z2897,Z3938⟩,⟨(R u18 (R u1 Z838 1) 18),Z2043,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4020 u87 87)⟩,⟨(R u18 Z1094 18),(R (R Z2323 u111 111) u125 125),Z3521,(R Z4118 u107 107)⟩⟩,⟨⟨(R u1 Z199 1),Z1510,Z2680,Z3852⟩,⟨Z525,Z1894,Z2946,Z3958⟩,⟨(R u82 Z912 82),Z2077,Z3318,(R (R Z4054 u93 93) u107 107)⟩,⟨Z1184,Z2345,Z3613,Z4134⟩⟩,⟨⟨(R Z272 u2 2),(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3896⟩,⟨Z624,(R u98 Z1948 98),Z2997,(R Z3977 u79 79)⟩,⟨(R u18 Z974 18),(R u98 Z2148 98),Z3378,(R Z4072 u96 96)⟩,⟨(R u91 Z1265 91),Z2374,Z3670,Z4151⟩⟩⟩,⟨⟨⟨Z88,(R u91 Z1369 91),(R u34 (R u18 Z2551 18) 34),Z3762⟩,⟨(R Z377 u16 16),(R (R Z1794 u97 97) u107 107),Z2793,(R Z3922 u87 87)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2019,(R u59 Z3074 59),Z4007⟩,⟨Z1048,Z2236,Z3467,Z4106⟩⟩,⟨⟨Z139,(R u91 Z1430 91),(R (R Z2641 u119 119) u123 123),Z3816⟩,⟨(R u65 Z446 65),Z1866,(R Z2908 u119 119),(R Z3943 u87 87)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2047,(R (R Z3199 u61 61) u64 64),(R Z4025 u87 87)⟩,⟨(R u82 Z1108 82),Z2329,Z3542,(R Z4122 u107 107)⟩⟩,⟨⟨(R u1 Z211 1),Z1525,Z2691,Z3857⟩,⟨(R u91 Z546 91),(R Z1903 u97 97),(R (R Z2959 u123 123) u125 125),(R (R Z3963 u79 79) u87 87)⟩,⟨Z924,Z2109,Z3325,(R Z4058 u93 93)⟩,⟨Z1191,Z2358,Z3617,Z4138⟩⟩,⟨⟨Z293,(R u34 Z1720 34),Z2753,(R Z3902 u93 93)⟩,⟨Z633,(R (R Z1979 u47 47) u55 55),Z3004,(R Z3981 u87 87)⟩,⟨(R u18 Z985 18),(R u98 Z2163 98),Z3397,(R Z4076 u96 96)⟩,⟨Z1288,Z2381,Z3686,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4160,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1299 18),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3724⟩,⟨Z314,(R u98 Z1739 98),Z2767,Z3908⟩,⟨(R (R Z665 u79 79) u93 93),Z1991,Z3016,Z3991⟩,⟨(R u82 Z1007 82),(R u59 Z2186 59),Z3445,Z4083⟩⟩,⟨⟨(R u1 Z102 1),(R u95 (R u91 Z1384 91) 95),(R u98 (R u82 Z2583 82) 98),Z3774⟩,⟨Z406,(R u34 Z1810 34),Z2804,Z3930⟩,⟨(R u80 Z818 80),Z2027,Z3091,Z4012⟩,⟨(R u18 Z1077 18),(R (R Z2297 u47 47) u61 61),Z3495,Z4111⟩⟩,⟨⟨Z172,(R (R Z1471 u31 31) u61 61),Z2664,Z3829⟩,⟨Z455,Z1880,(R u59 Z2915 59),(R Z3950 u107 107)⟩,⟨(R u82 Z901 82),Z2055,Z3223,(R Z4030 u87 87)⟩,⟨(R u82 Z1121 82),Z2335,Z3582,Z4127⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1628 u31 31) u64 64),Z2710,Z3873⟩,⟨(R Z591 u16 16),(R u34 Z1918 34),Z2965,(R (R Z3970 u79 79) u107 107)⟩,⟨Z953,(R u34 Z2122 34),Z3339,(R Z4063 u93 93)⟩,⟨Z1224,Z2364,Z3633,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4164,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1306 18),Z2488,Z3739⟩,⟨Z320,Z1746,Z2779,Z3912⟩,⟨(R Z694 u16 16),(R (R Z2009 u111 111) u119 119),(R u63 (R u59 Z3024 59) 63),Z3997⟩,⟨Z1021,Z2227,Z3456,Z4095⟩⟩,⟨⟨(R u65 Z118 65),Z1407,(R u59 Z2602 59),Z3800⟩,⟨(R u1 Z417 1),(R u98 Z1826 98),(R (R Z2881 u55 55) u64 64),Z3935⟩,⟨(R (R u80 (R Z828 u79 79) 80) u96 96),Z2040,(R (R Z3119 u123 123) u128 128),Z4016⟩,⟨(R u18 Z1087 18),Z2307,Z3505,(R Z4115 u107 107)⟩⟩,⟨⟨(R Z191 u66 66),Z1502,Z2671,Z3847⟩,⟨Z513,Z1887,(R u59 Z2927 59),Z3955⟩,⟨(R u82 Z907 82),Z2060,(R (R Z3227 u125 125) u128 128),(R (R Z4050 u93 93) u96 96)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2342,Z3595,Z4131⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3878⟩,⟨Z620,(R u98 Z1937 98),Z2992,(R Z3974 u79 79)⟩,⟨(R u18 Z971 18),(R u34 Z2132 34),Z3353,(R (R Z4068 u96 96) u107 107)⟩,⟨(R (R Z1233 u87 87) u96 96),Z2369,Z3661,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1329 82),(R Z2537 u97 97),Z3758⟩,⟨(R (R Z347 u79 79) u87 87),Z1779,Z2787,Z3916⟩,⟨Z722,Z2014,(R u59 (R Z3042 u27 27) 59),Z4004⟩,⟨Z1037,Z2232,Z3463,(R Z4103 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1418 u27 27),Z2623,Z3808⟩,⟨(R u1 Z426 1),(R u98 Z1841 98),Z2904,Z3939⟩,⟨(R u18 (R u1 Z840 1) 18),Z2044,Z3177,(R Z4022 u87 87)⟩,⟨(R u18 Z1095 18),(R (R Z2325 u111 111) u125 125),Z3536,(R Z4119 u107 107)⟩⟩,⟨⟨(R u1 Z205 1),Z1513,Z2681,Z3854⟩,⟨Z530,Z1898,Z2947,Z3959⟩,⟨(R u82 Z914 82),Z2088,Z3319,(R Z4055 u93 93)⟩,⟨Z1187,Z2351,Z3614,Z4135⟩⟩,⟨⟨Z275,(R u34 Z1714 34),(R (R Z2748 u119 119) u125 125),(R Z3897 u79 79)⟩,⟨Z628,Z1955,Z2998,(R Z3978 u79 79)⟩,⟨(R u18 Z981 18),(R u98 Z2151 98),Z3380,(R Z4073 u96 96)⟩,⟨Z1271,Z2375,Z3680,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u91 Z1370 91),(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨(R Z378 u16 16),(R (R Z1796 u97 97) u107 107),Z2794,(R Z3924 u93 93)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2020,(R u59 Z3075 59),Z4008⟩,⟨Z1059,Z2240,Z3488,Z4107⟩⟩,⟨⟨Z141,Z1436,(R (R Z2642 u119 119) u123 123),Z3817⟩,⟨(R u65 Z447 65),Z1868,(R (R Z2909 u119 119) u128 128),(R Z3945 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2051,(R (R Z3200 u61 61) u64 64),(R Z4026 u87 87)⟩,⟨(R u82 Z1109 82),Z2330,Z3543,(R Z4123 u107 107)⟩⟩,⟨⟨(R u1 Z212 1),Z1545,Z2692,Z3860⟩,⟨(R (R Z560 u79 79) u107 107),Z1905,(R (R Z2960 u123 123) u125 125),(R (R Z3965 u79 79) u93 93)⟩,⟨Z936,(R (R Z2112 u97 97) u107 107),Z3327,(R Z4059 u93 93)⟩,⟨Z1192,Z2359,Z3618,Z4139⟩⟩,⟨⟨Z300,(R u34 (R Z1729 u2 2) 34),Z2755,(R Z3903 u96 96)⟩,⟨Z634,(R (R Z1982 u47 47) u55 55),Z3007,(R Z3982 u87 87)⟩,⟨(R u18 Z986 18),(R u59 Z2173 59),Z3399,(R Z4077 u96 96)⟩,⟨(R u18 Z1290 18),Z2435,Z3688,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4161,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z1302 18),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3733⟩,⟨Z315,(R u98 Z1740 98),Z2768,Z3909⟩,⟨(R (R Z670 u79 79) u93 93),(R (R Z2005 u111 111) u119 119),Z3017,Z3994⟩,⟨(R u82 Z1009 82),(R u59 Z2190 59),Z3446,Z4085⟩⟩,⟨⟨(R u1 Z103 1),(R (R u91 Z1391 91) u123 123),(R u98 (R u82 Z2586 82) 98),Z3793⟩,⟨(R u1 Z408 1),(R u34 Z1811 34),Z2805,Z3931⟩,⟨(R u80 Z821 80),Z2028,(R Z3097 u64 64),Z4013⟩,⟨(R u18 Z1081 18),(R (R Z2299 u47 47) u61 61),Z3496,Z4112⟩⟩,⟨⟨Z173,(R (R Z1473 u31 31) u61 61),Z2665,Z3830⟩,⟨Z486,Z1881,(R u59 Z2916 59),Z3951⟩,⟨(R u82 Z902 82),Z2056,(R (R Z3224 u125 125) u128 128),(R Z4031 u87 87)⟩,⟨Z1132,Z2337,Z3589,Z4128⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨(R u80 Z608 80),(R u34 Z1922 34),Z2966,(R Z3971 u79 79)⟩,⟨(R u91 Z963 91),(R u34 Z2125 34),Z3341,(R Z4064 u93 93)⟩,⟨Z1227,Z2365,Z3635,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1319 82),Z2499,Z3741⟩,⟨Z322,Z1751,Z2781,Z3913⟩,⟨(R Z695 u16 16),(R (R Z2010 u111 111) u119 119),(R u63 (R u59 Z3029 59) 63),Z3999⟩,⟨Z1023,Z2228,Z3458,Z4097⟩⟩,⟨⟨(R u65 Z125 65),Z1411,(R u59 Z2603 59),Z3801⟩,⟨(R u1 Z420 1),(R u98 Z1828 98),(R (R Z2883 u55 55) u64 64),Z3936⟩,⟨(R u18 (R u1 Z833 1) 18),Z2041,(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u18 Z1088 18),Z2309,Z3506,(R Z4116 u107 107)⟩⟩,⟨⟨Z194,Z1503,Z2678,Z3848⟩,⟨Z517,Z1892,(R u59 Z2928 59),Z3956⟩,⟨(R u82 Z909 82),Z2064,(R Z3229 u128 128),(R Z4051 u93 93)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2343,Z3596,Z4132⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1666 1) 34),Z2732,Z3879⟩,⟨Z621,(R u98 Z1942 98),Z2994,(R Z3975 u79 79)⟩,⟨(R u18 Z972 18),(R u34 Z2134 34),Z3372,(R Z4069 u96 96)⟩,⟨Z1235,Z2370,Z3663,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1332 82),(R Z2538 u97 97),Z3759⟩,⟨Z353,Z1782,Z2788,Z3917⟩,⟨Z735,Z2016,Z3071,Z4005⟩,⟨Z1038,Z2233,Z3464,Z4104⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1424 91),Z2624,Z3809⟩,⟨(R u65 Z441 65),(R Z1850 u108 108),(R (R Z2906 u119 119) u128 128),(R Z3940 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2045,Z3197,(R (R Z4023 u87 87) u107 107)⟩,⟨(R u82 Z1103 82),(R (R Z2326 u111 111) u125 125),Z3538,(R Z4120 u107 107)⟩⟩,⟨⟨(R u1 Z206 1),Z1515,Z2682,Z3855⟩,⟨(R Z536 u27 27),(R Z1900 u97 97),Z2948,Z3960⟩,⟨(R u82 (R Z916 u66 66) 82),Z2096,Z3321,(R Z4056 u93 93)⟩,⟨Z1189,Z2356,Z3615,Z4136⟩⟩,⟨⟨Z277,(R u34 Z1715 34),(R (R Z2750 u119 119) u125 125),Z3899⟩,⟨Z630,Z1958,Z3001,(R Z3979 u79 79)⟩,⟨(R u18 Z982 18),(R u98 Z2152 98),Z3385,(R Z4074 u96 96)⟩,⟨(R u91 Z1277 91),Z2377,Z3682,Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u95 (R u91 Z1372 91) 95),(R u34 (R u18 Z2560 18) 34),Z3764⟩,⟨(R u80 Z384 80),Z1799,Z2795,(R Z3925 u96 96)⟩,⟨(R (R Z750 u31 31) u47 47),Z2021,(R u59 Z3079 59),Z4009⟩,⟨(R (R Z1070 u87 87) u93 93),Z2241,Z3489,Z4108⟩⟩,⟨⟨Z146,Z1455,(R (R Z2645 u119 119) u123 123),Z3823⟩,⟨(R u65 Z449 65),Z1874,(R (R Z2910 u119 119) u128 128),(R Z3946 u96 96)⟩,⟨(R u18 Z890 18),Z2052,(R (R Z3201 u61 61) u64 64),(R Z4027 u87 87)⟩,⟨(R u82 Z1113 82),Z2331,Z3553,Z4124⟩⟩,⟨⟨(R u65 Z221 65),Z1546,Z2696,Z3861⟩,⟨Z574,(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),(R (R Z3966 u79 79) u96 96)⟩,⟨(R Z941 u27 27),(R (R Z2114 u97 97) u107 107),Z3328,(R Z4060 u93 93)⟩,⟨Z1197,Z2361,Z3619,Z4140⟩⟩,⟨⟨Z308,(R u98 Z1735 98),Z2756,Z3904⟩,⟨Z643,(R (R Z1983 u47 47) u55 55),Z3010,(R Z3985 u93 93)⟩,⟨(R u82 Z997 82),(R u59 Z2178 59),Z3427,(R Z4078 u96 96)⟩,⟨(R u18 Z1293 18),Z2446,Z3706,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4162,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z1303 18),(R (R Z2461 u16 16) u64 64),Z3735⟩,⟨Z317,(R u98 Z1742 98),Z2776,Z3910⟩,⟨Z671,(R Z2006 u111 111),(R u63 (R u59 Z3019 59) 63),(R Z3995 u107 107)⟩,⟨(R u82 Z1011 82),(R Z2192 u47 47),Z3451,Z4091⟩⟩,⟨⟨(R u65 Z115 65),Z1394,(R u98 (R u82 Z2587 82) 98),Z3794⟩,⟨(R u1 Z411 1),(R u34 Z1813 34),Z2859,Z3933⟩,⟨(R (R u80 (R Z824 u79 79) 80) u96 96),Z2031,Z3112,Z4014⟩,⟨(R u18 Z1082 18),(R (R Z2300 u47 47) u61 61),Z3498,Z4113⟩⟩,⟨⟨Z176,Z1500,Z2666,Z3831⟩,⟨(R Z510 u66 66),Z1882,Z2922,Z3952⟩,⟨(R u82 Z903 82),Z2057,(R (R Z3225 u125 125) u128 128),(R Z4032 u87 87)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2339,Z3591,Z4129⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨(R Z615 u108 108),(R u98 Z1932 98),Z2978,(R Z3972 u79 79)⟩,⟨(R Z966 u87 87),(R u34 Z2128 34),Z3351,(R Z4065 u96 96)⟩,⟨(R (R Z1229 u87 87) u96 96),Z2367,Z3639,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4166,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1323 82),Z2512,Z3745⟩,⟨Z330,Z1764,Z2782,Z3914⟩,⟨(R u80 Z698 80),Z2011,(R u63 (R u59 Z3030 59) 63),Z4000⟩,⟨Z1025,Z2229,Z3460,Z4099⟩⟩,⟨⟨(R u65 Z126 65),Z1412,(R u59 Z2609 59),Z3803⟩,⟨(R u1 Z421 1),(R u98 Z1829 98),(R (R Z2884 u55 55) u64 64),Z3937⟩,⟨(R u18 (R u1 Z836 1) 18),Z2042,(R (R Z3121 u108 108) u123 123),(R (R Z4019 u87 87) u96 96)⟩,⟨(R u18 Z1089 18),Z2320,Z3519,(R Z4117 u107 107)⟩⟩,⟨⟨(R u1 Z195 1),Z1504,Z2679,Z3849⟩,⟨Z519,Z1893,Z2932,Z3957⟩,⟨(R u82 Z910 82),Z2065,Z3317,(R Z4053 u93 93)⟩,⟨Z1182,Z2344,Z3602,Z4133⟩⟩,⟨⟨Z244,(R u34 (R u1 Z1668 1) 34),Z2736,Z3881⟩,⟨Z622,(R u98 Z1943 98),Z2995,(R Z3976 u79 79)⟩,⟨(R u18 Z973 18),(R u34 Z2137 34),Z3375,(R Z4070 u96 96)⟩,⟨(R Z1259 u27 27),Z2371,Z3665,Z4150⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u95 (R u91 Z1368 91) 95),(R Z2539 u97 97),Z3761⟩,⟨(R Z374 u16 16),Z1791,Z2789,Z3918⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2017,(R u59 Z3073 59),Z4006⟩,⟨Z1043,Z2235,Z3465,Z4105⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1429 91),Z2636,Z3813⟩,⟨(R u65 Z443 65),Z1852,(R (R Z2907 u119 119) u128 128),Z3941⟩,⟨(R u82 (R u65 Z862 65) 82),Z2046,(R (R Z3198 u61 61) u64 64),(R Z4024 u87 87)⟩,⟨(R u82 Z1107 82),(R (R Z2328 u111 111) u125 125),Z3540,(R Z4121 u107 107)⟩⟩,⟨⟨(R u1 Z207 1),Z1516,Z2690,Z3856⟩,⟨(R u91 Z541 91),(R Z1901 u97 97),Z2958,(R Z3962 u79 79)⟩,⟨Z917,Z2100,Z3323,(R Z4057 u93 93)⟩,⟨Z1190,Z2357,Z3616,Z4137⟩⟩,⟨⟨Z288,(R u34 Z1719 34),(R (R Z2752 u119 119) u125 125),(R Z3900 u87 87)⟩,⟨Z632,Z1962,Z3003,(R Z3980 u79 79)⟩,⟨(R u18 Z983 18),(R u98 Z2160 98),Z3395,(R Z4075 u96 96)⟩,⟨(R Z1286 u93 93),Z2380,Z3684,Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u95 (R u91 Z1378 91) 95),(R u34 (R u18 Z2561 18) 34),Z3767⟩,⟨(R u80 Z387 80),(R u34 Z1801 34),Z2799,Z3928⟩,⟨(R u80 Z814 80),Z2025,(R u59 Z3080 59),Z4010⟩,⟨(R (R Z1071 u87 87) u93 93),Z2242,Z3491,Z4109⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1469 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3826⟩,⟨(R u65 Z450 65),Z1875,(R Z2911 u128 128),Z3947⟩,⟨(R u18 Z891 18),Z2053,Z3220,(R Z4028 u87 87)⟩,⟨(R u82 Z1115 82),Z2332,Z3560,Z4125⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1547 u93 93) u96 96),Z2699,Z3866⟩,⟨(R Z588 u16 16),(R u34 Z1910 34),(R Z2962 u123 123),(R Z3967 u79 79)⟩,⟨(R u91 Z951 91),(R (R Z2116 u97 97) u107 107),Z3335,(R Z4061 u93 93)⟩,⟨Z1200,Z2362,Z3620,Z4141⟩⟩,⟨⟨Z309,(R u98 Z1736 98),Z2757,Z3906⟩,⟨Z651,(R (R Z1984 u47 47) u55 55),Z3013,(R Z3986 u93 93)⟩,⟨(R u82 Z998 82),(R u59 Z2180 59),Z3434,Z4079⟩,⟨(R u18 Z1296 18),(R (R Z2456 u47 47) u64 64),Z3716,Z4158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
