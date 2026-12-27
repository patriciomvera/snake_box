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
private def s2386730 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16241279034) (lf 155655) (lf 155655)) (lf 62125695688745) (lf 51133398278171) (lf 3277079)) (node (node (lf 43432789811215) (lf 128658296356966) (lf 43432789811215) (lf 43432789811215)) (lf 35738222026797) (lf 1876069) (lf 3195211)) (node (lf 828746454143238280) (lf 5973286921) (lf 68727060930605) (lf 3219847)) (node (lf 11342766215) (lf 53331750395921) (lf 9150688575524852891828) (lf 524318))) (node (node (node (lf 2617368583) (lf 14630469699) (lf 2617368583) (lf 2617368583)) (lf 16308920467) (lf 53332555817037) (lf 3178789)) (node (lf 9731956873) (lf 138551150149804) (lf 128108608643271) (lf 3277145)) (node (lf 85772310036618) (lf 129206509478091) (lf 9298226494919463764140) (lf 119856431841296)) (node (lf 12416524455) (lf 132505178579089) (lf 13872496542763149099064) (lf 1335354))) (node (node (node (lf 92919001391241) (lf 133054732320846) (lf 92919001391241) (lf 92919001391241)) (lf 16443220149) (lf 121510733455517) (lf 3506479)) (node (lf 10403111059) (lf 11953940565911115726914) (lf 132506789404873) (lf 3195235)) (node (lf 15100780697) (lf 7315529805) (lf 7852679251) (lf 10201096216)) (node (lf 90068884532266470469812234) (lf 16309248211) (lf 139104597410012) (lf 16107044899))) (node (node (node (lf 13624270987) (lf 131956428636256) (lf 13624270987) (lf 13624270987)) (lf 66524816023593) (lf 9298167940976408625308) (lf 3408193)) (node (lf 17044108140551) (lf 13490512007) (lf 1630362445917274154) (lf 3457393)) (node (lf 434221) (lf 1504245711217672206) (lf 68727597867123) (lf 10469507100)) (node (lf 15906218155) (lf 14295916693) (lf 3547567) (lf 15435874350)))) (node (node (node (node (lf 9518817198302440800262) (lf 13825065024) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 62126769446957) (lf 1558296054712582170) (lf 3244315)) (node (node (lf 25840603750407) (lf 138553901154406) (lf 25840603750407) (lf 25840603750407)) (lf 68723570860085) (lf 958565) (lf 3359055)) (node (lf 32437673631771) (lf 15638077641) (lf 110016824881924623227781164) (lf 3473789)) (node (lf 1384489) (lf 101553901283135817486237712) (lf 991335) (lf 15033171998))) (node (node (node (lf 9597689991) (lf 15704342595) (lf 9597689991) (lf 9597689991)) (lf 4094074931) (lf 68725718605853) (lf 3309861)) (node (lf 1204243) (lf 175926223011888) (lf 127558852821158) (lf 3490139)) (node (lf 10478164998020038606868) (lf 129206375243915) (lf 1657386792527921232) (lf 128652524994576)) (node (lf 12416524425) (lf 132506252353681) (lf 16712106168) (lf 13825064995))) (node (node (node (lf 1138699) (lf 14630559834) (lf 1138699) (lf 1138699)) (lf 12416606359) (lf 139103322218709) (lf 3309875)) (node (lf 14161240211) (lf 1745101) (lf 128108608430249) (lf 3211625)) (node (lf 15033663640) (lf 14027432139) (lf 7718330419) (lf 10201374744)) (node (lf 3288703019) (lf 1089990970819895442) (lf 1139544861982818492) (lf 16643981347))) (node (node (node (lf 7453250302387237781643) (lf 15435874405) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12416524441) (lf 193520556802136) (lf 3522881)) (node (lf 1237127) (lf 127007486173319) (lf 129758144512202) (lf 3539315)) (node (lf 1482915) (lf 936862535504150670) (lf 112434528969722038816768052) (lf 123155772080156)) (node (lf 15906349229) (lf 14161600663) (lf 3227913) (lf 16643981358)))) (node (node (node (node (lf 1204363) (lf 1876032) (lf 1204363) (lf 1204363)) (lf 132503030800529) (lf 120410684874907) (lf 3490077)) (node (node (lf 113809185431691) (lf 138554169589866) (lf 113809185431691) (lf 113809185431691)) (lf 68723839311925) (lf 2007269) (lf 3539279)) (node (lf 32437673615379) (lf 50033081294923) (lf 139104127639757) (lf 83572547584016)) (node (lf 7046766631) (lf 123709085573321) (lf 8121131113) (lf 15704342558))) (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (lf 3825639445) (lf 53332555702301) (lf 3309863)) (node (lf 1812127763) (lf 614467) (lf 1908841) (lf 3375457)) (node (lf 103914386186389) (lf 129207314768011) (lf 132507057856721) (lf 138548129792016)) (node (lf 1400875) (lf 1728595) (lf 1711436585663037532) (lf 15033172003))) (node (node (node (lf 5033287691) (lf 131956025983066) (lf 5033287691) (lf 5033287691)) (lf 1466519) (lf 139103322218653) (lf 3391803)) (node (lf 46730922074131) (lf 1630279) (lf 8855486620552901755048) (lf 3457387)) (node (lf 417827) (lf 15906513101) (lf 134706483716307) (lf 131951596797976)) (node (lf 4094042157) (lf 5704933397) (lf 3195139) (lf 475182))) (node (node (node (lf 112709673787531) (lf 16107044965) (lf 112709673787531) (lf 112709673787531)) (lf 136901614182553) (lf 15101305041) (lf 3227973)) (node (lf 48932092846101) (lf 5436416071) (lf 129207784521898) (lf 3211639)) (node (lf 1482925) (lf 1712209) (lf 139104664576213) (lf 131951865233436)) (node (lf 1360113478899417126) (lf 14094483606) (lf 3162383) (lf 13825065018)))) (node (node (node (node (lf 1543577607) (lf 16241279040) (lf 1543577607) (lf 1543577607)) (lf 63225878437907) (lf 120960977551514) (lf 3440927)) (node (node (lf 113259362508934) (lf 136355683172466) (lf 113259362508934) (lf 113259362508934)) (lf 95509714816837451367415836) (lf 7047274535) (lf 3293523)) (node (lf 50031738740763) (lf 99739700883462732043010058) (lf 139104396091565) (lf 9664151568)) (node (lf 3825541129) (lf 123709085573265) (lf 8121032761) (lf 16912449566))) (node (node (node (lf 22541666230281) (lf 15369617486) (lf 22541666230281) (lf 22541666230281)) (lf 12148170901) (lf 123709890977997) (lf 3244331)) (node (lf 5570256915) (lf 630851) (lf 66528037642313) (lf 3490145)) (node (lf 157232243359758) (lf 1679437) (lf 132506722107568) (lf 10939990040)) (node (lf 58827831894059) (lf 16309199059) (lf 139104664527069) (lf 15435874339))) (node (node (node (lf 9597722763) (lf 15033213024) (lf 9597722763) (lf 9597722763)) (lf 1515577) (lf 8265136760400524181660) (lf 3277117)) (node (lf 954862087519248530) (lf 12027736542807803314182) (lf 59930565173323) (lf 3309933)) (node (lf 1466531) (lf 1695823) (lf 134156727763122) (lf 10469228572)) (node (lf 7315365933) (lf 6241820693) (lf 3326211) (lf 14630469678))) (node (node (node (lf 112711552966797) (lf 16643981413) (lf 112711552966797) (lf 112711552966797)) (lf 1414163272302936090) (lf 133606435250403) (lf 3162439)) (node (lf 10330573028832560988168) (lf 5973352521) (lf 62129722712109) (lf 3342711)) (node (lf 1368103) (lf 62128917192783) (lf 139104933028021) (lf 286750)) (node (lf 1450033) (lf 53332287234073) (lf 3522833) (lf 1876026))))) (node (node (node (node (node (lf 286727) (lf 16643981370) (lf 286727) (lf 286727)) (lf 35737416622097) (lf 51133398212635) (lf 3375385)) (node (node (lf 43433863553039) (lf 131956831289446) (lf 43433863553039) (lf 43433863553039)) (lf 35738222026781) (lf 827491) (lf 3244363)) (node (lf 1269787) (lf 14027399367) (lf 68726792233005) (lf 3375485)) (node (lf 15503532199) (lf 62128917192777) (lf 9298262528114529304756) (lf 548894))) (node (node (node (lf 4764852231) (lf 15033172035) (lf 4764852231) (lf 4764852231)) (lf 1089970077883973778) (lf 68725987057755) (lf 3195173)) (node (lf 11879456911) (lf 35738222010417) (lf 128108608413863) (lf 3359067)) (node (lf 119857237680274) (lf 113813212455051) (lf 9298240007367613317292) (lf 123154966773776)) (node (lf 15637749927) (lf 132506252353737) (lf 136905641238713) (lf 524323))) (node (node (node (lf 756688309946753158) (lf 136353267253326) (lf 756688309946753158) (lf 756688309946753158)) (lf 16443154581) (lf 139103053766861) (lf 3522863)) (node (lf 12013723795) (lf 1679561) (lf 132506789404841) (lf 3309923)) (node (lf 15100780689) (lf 5436448781) (lf 7852679219) (lf 113259898847256)) (node (lf 129204227498123) (lf 14698569875) (lf 139104597409980) (lf 16107462768))) (node (node (node (lf 11476885643) (lf 133055940280416) (lf 11476885643) (lf 11476885643)) (lf 66524816023577) (lf 1843297) (lf 3440961)) (node (lf 1252013892092182534) (lf 127007083520135) (lf 1630361895557480490) (lf 3482023)) (node (lf 10773348927599370633250) (lf 114912858300615) (lf 68727329415221) (lf 10469531676)) (node (lf 12685025453) (lf 16443482325) (lf 3383707) (lf 15704342574)))) (node (node (node (node (lf 1138823) (lf 14630469696) (lf 1138823) (lf 1138823)) (lf 62126769446953) (lf 1558295504352788506) (lf 3277083)) (node (node (lf 43432789794823) (lf 131957099724906) (lf 43432789794823) (lf 43432789794823)) (lf 68723570860077) (lf 1876195) (lf 3408207)) (node (lf 50029859676187) (lf 15638012041) (lf 139104396091627) (lf 3506557)) (node (lf 3288670247) (lf 123709085573325) (lf 942183) (lf 827422))) (node (node (node (lf 13355786375) (lf 16107044931) (lf 13355786375) (lf 13355786375)) (lf 3557187605) (lf 68725987057749) (lf 3326245)) (node (lf 1543675923) (lf 175926222979120) (lf 1044962122311188646) (lf 3539291)) (node (lf 10478164998020038606860) (lf 129207314800843) (lf 1657386792527921200) (lf 131951059927056)) (node (lf 15637881001) (lf 8265082710607389065360) (lf 136905574121656) (lf 13825761358))) (node (node (node (lf 1006739467) (lf 15369715802) (lf 1006739467) (lf 1006739467)) (lf 1515687) (lf 123709890928797) (lf 3326259)) (node (lf 14161436819) (lf 1876173) (lf 136905372803273) (lf 3342697)) (node (lf 15033630864) (lf 14832738507) (lf 7718199347) (lf 15369175064)) (node (lf 4094009387) (lf 1744981) (lf 1139544861982818492) (lf 16644333688))) (node (node (node (lf 9887797121271134789642) (lf 15436914790) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 16711622825) (lf 193520556802128) (lf 3547567)) (node (lf 1253401) (lf 15503777927) (lf 129758144512170) (lf 3309941)) (node (lf 1417385) (lf 114363102478478) (lf 139104933028083) (lf 15369207836)) (node (lf 15906218125) (lf 1720518) (lf 3293449) (lf 16912449582)))) (node (node (node (node (lf 1335435) (lf 15435874368) (lf 1335435) (lf 1335435)) (lf 97318323159184) (lf 120960977617098) (lf 3522845)) (node (node (lf 113809185431687) (lf 133057014022256) (lf 113809185431687) (lf 113809185431687)) (lf 35738221912093) (lf 1892455) (lf 3211601)) (node (lf 50029859659795) (lf 58829979623499) (lf 139104127639725) (lf 9663922192)) (node (lf 3825606697) (lf 132505178595529) (lf 8121131097) (lf 16107044894))) (node (node (node (lf 13355901063) (lf 119860592590926) (lf 13355901063) (lf 13355901063)) (lf 7852204085) (lf 68725987057693) (lf 3326247)) (node (lf 3422740499) (lf 680003) (lf 66528037642343) (lf 3408225)) (node (lf 14832345229) (lf 981897982156300426) (lf 132506990739664) (lf 85772107743256)) (node (lf 58827026571307) (lf 50033483997203) (lf 1711436585663037500) (lf 15033720928))) (node (node (node (lf 2885902347) (lf 133055537627226) (lf 2885902347) (lf 2885902347)) (lf 12013854871) (lf 139103053717661) (lf 3473723)) (node (lf 10182981059645284720658) (lf 56630151028807) (lf 9150634525732254580904) (lf 3506539)) (node (lf 811043) (lf 15906611405) (lf 134706483585203) (lf 133051108442136)) (node (lf 3288702989) (lf 6241853525) (lf 3227907) (lf 524334))) (node (node (node (lf 95118293049483) (lf 16108003440) (lf 95118293049483) (lf 95118293049483)) (lf 33539064422427) (lf 15101296848) (lf 3260741)) (node (lf 48932092846089) (lf 5973286983) (lf 1941613) (lf 3252619)) (node (lf 1876141) (lf 53331750412365) (lf 139104664576181) (lf 133051376877596)) (node (lf 1360113478899417102) (lf 66526963769429) (lf 3375377) (lf 14630469690)))) (node (node (node (node (lf 2617319431) (lf 16643981376) (lf 2617319431) (lf 2617319431)) (lf 11289920812058490978322) (lf 120410617757850) (lf 3473695)) (node (node (lf 1187857) (lf 138554706460786) (lf 1187857) (lf 1187857)) (lf 139100905971869) (lf 6913024071) (lf 3342675)) (node (lf 85232590957988797898440714) (lf 99740291179273090748661770) (lf 132507057627309) (lf 9664200720)) (node (lf 7046897705) (lf 132505178595473) (lf 8120901689) (lf 376867))) (node (node (node (lf 40133852274697) (lf 126457662455886) (lf 40133852274697) (lf 40133852274697)) (lf 16443154611) (lf 139103322218715) (lf 3359023)) (node (lf 5570453523) (lf 630857) (lf 66528037642281) (lf 3514795)) (node (lf 157232243326990) (lf 5436448843) (lf 1085497268139327664) (lf 10200924184)) (node (lf 58827026554891) (lf 14295916691) (lf 139104664527037) (lf 15436374118))) (node (node (node (lf 11476770955) (lf 15369764960) (lf 11476770955) (lf 11476770955)) (lf 35737953542169) (lf 9298167940976811344028) (lf 3326269)) (node (lf 954862087519273109) (lf 13893181639) (lf 59930564976683) (lf 3285391)) (node (lf 1859747) (lf 1504246261309063238) (lf 1099011914909499570) (lf 10940022812)) (node (lf 7315234829) (lf 7852433429) (lf 3350935) (lf 15033172014))) (node (node (node (lf 1171471) (lf 16644874360) (lf 1171471) (lf 1171471)) (lf 1414162721943142426) (lf 1053968771944571042) (lf 3211591)) (node (lf 10330573028832560971784) (lf 7047094345) (lf 68726792478797) (lf 3424633)) (node (lf 56628003282983) (lf 53331750412305) (lf 136905641074869) (lf 1335326)) (node (lf 35737416622125) (lf 66526963769369) (lf 3277077) (lf 15435874362))))) (node (node (node (node (node (lf 548871) (lf 16912449594) (lf 548871) (lf 548871)) (lf 62126769446959) (lf 1558296054712647754) (lf 3424537)) (node (node (lf 25840603750411) (lf 133056342933606) (lf 25840603750411) (lf 25840603750411)) (lf 68723839311931) (lf 860261) (lf 3293515)) (node (lf 17044376608787) (lf 15638012103) (lf 110016382146554406048989228) (lf 3391869)) (node (lf 15503515783) (lf 53331750363153) (lf 9298276040562678857908) (lf 13825064990))) (node (node (node (lf 2617434119) (lf 1876035) (lf 2617434119) (lf 2617434119)) (lf 1482805) (lf 53332555816989) (lf 3227941)) (node (lf 14027202705) (lf 1441187618913452080) (lf 127008828350631) (lf 3391835)) (node (lf 119857237680266) (lf 129207314784459) (lf 1974385) (lf 15369109520)) (node (lf 12416589993) (lf 123709085524113) (lf 16712106216) (lf 1335360))) (node (node (node (lf 900812294115631238) (lf 138552290541646) (lf 900812294115631238) (lf 900812294115631238)) (lf 1515699) (lf 121510733389981) (lf 3162419)) (node (lf 14161207443) (lf 1745097) (lf 136904835915977) (lf 3342691)) (node (lf 15100747921) (lf 7315628109) (lf 64329148424243) (lf 119856968712216)) (node (lf 94569476931722) (lf 16309182611) (lf 139104597278908) (lf 16241279011))) (node (node (node (lf 13624369291) (lf 136354475212896) (lf 13624369291) (lf 13624369291)) (lf 11511308765289616048152) (lf 53332555800657) (lf 3473729)) (node (lf 1253527) (lf 15503843527) (lf 130307900334283) (lf 3506545)) (node (lf 1384611) (lf 114912858267791) (lf 68727597867093) (lf 113260167282716)) (node (lf 11879686285) (lf 16443416725) (lf 3178761) (lf 16107044910)))) (node (node (node (node (lf 1204359) (lf 15033172032) (lf 1204359) (lf 1204359)) (lf 62126769446929) (lf 121510733439179) (lf 3375389)) (node (node (lf 43433863667727) (lf 133056611369066) (lf 43433863667727) (lf 43433863667727)) (lf 68723570860061) (lf 1908965) (lf 3457359)) (node (lf 50029725442067) (lf 1044949476249747592) (lf 132507057873101) (lf 3539325)) (node (lf 3825541159) (lf 132505178595533) (lf 205616728391782) (lf 1875998))) (node (node (node (lf 10134610055) (lf 16241279043) (lf 10134610055) (lf 10134610055)) (lf 7852171315) (lf 53332555767837) (lf 3162407)) (node (lf 1812111379) (lf 1441187618913452080) (lf 127558852591782) (lf 3244381)) (node (lf 12684861595) (lf 120410416439435) (lf 1657386792527724592) (lf 133050571571216)) (node (lf 15637749897) (lf 8855378520966094717072) (lf 16712007864) (lf 14630469667))) (node (node (node (lf 1812062219) (lf 126458467762266) (lf 1812062219) (lf 1812062219)) (lf 1515671) (lf 139103322218701) (lf 3211577)) (node (lf 7748434236364146507923) (lf 1876181) (lf 136905372803241) (lf 3359083)) (node (lf 319523) (lf 15906480331) (lf 63228563054643) (lf 126454038577176)) (node (lf 3020251149) (lf 5973385299) (lf 3162371) (lf 16912449571))) (node (node (node (lf 86321394720907) (lf 15704342629) (lf 86321394720907) (lf 86321394720907)) (lf 16711622809) (lf 193520556769360) (lf 3178821)) (node (lf 48929945346057) (lf 1035941177416278150) (lf 129758144315562) (lf 3342709)) (node (lf 1482921) (lf 114363102445710) (lf 136905641320661) (lf 126454307012636)) (node (lf 8707709976289488486540) (lf 1720470) (lf 3244301) (lf 524346)))) (node (node (node (node (lf 1335443) (lf 15704342592) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 990912328639266970) (lf 3359007)) (node (node (lf 79174434898054) (lf 136355548954736) (lf 79174434898054) (lf 79174434898054)) (lf 68723839311917) (lf 7047274595) (lf 3162451)) (node (lf 32437673615371) (lf 58829979639883) (lf 130307900154029) (lf 10939924496)) (node (lf 3288670217) (lf 114912858284177) (lf 8121131065) (lf 16241279006))) (node (node (node (lf 13356032135) (lf 123159127523406) (lf 13356032135) (lf 13356032135)) (lf 4094074901) (lf 105181121517887267174711324) (lf 3162411)) (node (lf 5570224147) (lf 811075) (lf 62129454243913) (lf 3440993)) (node (lf 8117414155484147122316) (lf 1053955576194228362) (lf 132506990739632) (lf 10200793112)) (node (lf 58827831877675) (lf 12470512450370236071954) (lf 1711436585662906428) (lf 1335397))) (node (node (node (lf 5033385995) (lf 136354072559706) (lf 5033385995) (lf 5033385995)) (lf 1368215) (lf 139103053652125) (lf 3506491)) (node (lf 117108525703317) (lf 43435608825863) (lf 9150666052578913616040) (lf 3539307)) (node (lf 1368227) (lf 15906480269) (lf 134156727894226) (lf 136349643374616)) (node (lf 7315267629) (lf 7852466261) (lf 3260675) (lf 548910))) (node (node (node (lf 95118293082253) (lf 16241279077) (lf 95118293082253) (lf 95118293082253)) (lf 1414163272303001642) (lf 1859683) (lf 3293509)) (node (lf 10330573011789929414664) (lf 7047028807) (lf 68727060930667) (lf 3277175)) (node (lf 1876149) (lf 62127843434573) (lf 134706483601589) (lf 136349911810076)) (node (lf 1360113478899384334) (lf 53332287332377) (lf 3457297) (lf 15033172026)))) (node (node (node (node (lf 4764803079) (lf 16912449600) (lf 4764803079) (lf 4764803079)) (lf 12148170899) (lf 1810525) (lf 3490079)) (node (node (lf 10035389090457605750796) (lf 138555109113976) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 139100905906333) (lf 6913024039) (lf 3178841)) (node (lf 120407060603027) (lf 99740291233316286277107722) (lf 139104127393965) (lf 9664225296)) (node (lf 7046766601) (lf 132506252353741) (lf 66528306077785) (lf 1335342))) (node (node (node (lf 9740205152083120300038) (lf 128656685744206) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12685090997) (lf 123709890977949) (lf 3408175)) (node (lf 12013707411) (lf 696393) (lf 108807751456828358694338600) (lf 3539297)) (node (lf 1288046537603203086) (lf 6241755211) (lf 1990771) (lf 10201022488)) (node (lf 90067113590792198824411146) (lf 133605361361107) (lf 139104664395965) (lf 15704342563))) (node (node (node (lf 10403045515) (lf 126458870415456) (lf 10403045515) (lf 10403045515)) (lf 66524816023605) (lf 9298167940976811278492) (lf 3350935)) (node (lf 1237015) (lf 127007486189767) (lf 1630362445917470794) (lf 3375473)) (node (lf 434211) (lf 1504246261309063182) (lf 133605831098546) (lf 10469359644)) (node (lf 11879686315) (lf 14832804051) (lf 3482023) (lf 827438))) (node (node (node (lf 43431850270727) (lf 16912449637) (lf 43431850270727) (lf 43431850270727)) (lf 1548349) (lf 1089997568963535010) (lf 3342663)) (node (lf 12416393367) (lf 5436416009) (lf 68726792478765) (lf 3449251)) (node (lf 56628003266567) (lf 62127843434513) (lf 139104664330421) (lf 376862)) (node (lf 62125695688749) (lf 12691900403601361141784) (lf 3162391) (lf 15704342586))))) (node (node (node (node (node (lf 155659) (lf 548928) (lf 155659) (lf 155659)) (lf 62125695688721) (lf 1558296054712647706) (lf 3522841)) (node (node (lf 43432789794827) (lf 136354877866086) (lf 43432789794827) (lf 43432789794827)) (lf 33539064504349) (lf 893029) (lf 3342667)) (node (lf 17044376608779) (lf 13490512009) (lf 110016824868412175078228012) (lf 3416479)) (node (lf 1035920284480454790) (lf 62128917192721) (lf 991347) (lf 14630469662))) (node (node (node (lf 4764917767) (lf 15435874371) (lf 4764917767) (lf 4764917767)) (lf 3825639475) (lf 51133398229021) (lf 3260709)) (node (lf 7674638247921714299016) (lf 175926223011896) (lf 127558852821190) (lf 3473755)) (node (lf 51129237069837) (lf 120410282221707) (lf 62129722499121) (lf 126453501706256)) (node (lf 15637815465) (lf 132505178546321) (lf 136905574121656) (lf 1335363))) (node (node (node (lf 900812294652502150) (lf 123159932829786) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416606375) (lf 139103053766813) (lf 3277107)) (node (lf 12013756563) (lf 1876169) (lf 136904835915945) (lf 3178857)) (node (lf 10470228112) (lf 7315496973) (lf 7718330451) (lf 123155503644696)) (node (lf 1417261) (lf 133605361344659) (lf 139104060407996) (lf 16241680498))) (node (node (node (lf 13624500363) (lf 138553498501216) (lf 13624500363) (lf 13624500363)) (lf 16711622837) (lf 1585320401323098192) (lf 3506497)) (node (lf 1237139) (lf 13893165191) (lf 130307900334251) (lf 3539313)) (node (lf 1417379) (lf 114363102478534) (lf 68727597867061) (lf 119857237147676)) (node (lf 15906250925) (lf 1098999269653364884) (lf 3211529) (lf 16241279022)))) (node (node (node (node (lf 1335431) (lf 827456) (lf 1335431) (lf 1335431)) (lf 132503030833297) (lf 121510733439131) (lf 3391773)) (node (node (lf 81605370723237347941498886) (lf 136355146301546) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 35738221977629) (lf 1941733) (lf 3490127)) (node (lf 50031738724379) (lf 1663051) (lf 132507057873069) (lf 3383707)) (node (lf 2751782921) (lf 114912858316945) (lf 2039929) (lf 15435874334))) (node (node (node (lf 13355835527) (lf 16643981379) (lf 13355835527) (lf 13355835527)) (lf 4094107701) (lf 68725987057741) (lf 3211559)) (node (lf 5570207763) (lf 581699) (lf 127008761233574) (lf 3318163)) (node (lf 14832345243) (lf 129206509461643) (lf 1657386792259289136) (lf 136349106503696)) (node (lf 8560118009301034123400) (lf 8855446076609772716176) (lf 2072701) (lf 14631067738))) (node (node (node (lf 2885804043) (lf 128657491050586) (lf 2885804043) (lf 2885804043)) (lf 12416508055) (lf 123709890863261) (lf 3359035)) (node (lf 15944596496403) (lf 125358554317000) (lf 136904835670185) (lf 3391851)) (node (lf 352291) (lf 14832771277) (lf 13651113095330339110962) (lf 128653061865496)) (node (lf 7315234859) (lf 7852433491) (lf 3187075) (lf 16912769148))) (node (node (node (lf 95117487743115) (lf 15705350250) (lf 95117487743115) (lf 95117487743115)) (lf 136901614280857) (lf 1585320401323098192) (lf 3195205)) (node (lf 48932092846103) (lf 1646665) (lf 1062978719843958954) (lf 3162487)) (node (lf 1876137) (lf 113813011087502) (lf 136905641320629) (lf 128653330300956)) (node (lf 26941189349391) (lf 1622166) (lf 3326221) (lf 548922)))) (node (node (node (node (lf 89070240874630) (lf 16107044928) (lf 89070240874630) (lf 89070240874630)) (lf 63225878454323) (lf 120960977617050) (lf 3408159)) (node (node (lf 113259362508938) (lf 138554572243056) (lf 113259362508938) (lf 113259362508938)) (lf 68723839311901) (lf 7047274567) (lf 3277139)) (node (lf 50029859659787) (lf 58829174300683) (lf 139104396091597) (lf 9664053264)) (node (lf 7046832169) (lf 132506252353743) (lf 8121032793) (lf 16643981342))) (node (node (node (lf 13745036271623) (lf 13825253454) (lf 13745036271623) (lf 13745036271623)) (lf 7852236853) (lf 123709890978005) (lf 3195179)) (node (lf 3422773267) (lf 598083) (lf 62129454243881) (lf 3473761)) (node (lf 157232243359766) (lf 1053962173263995018) (lf 132506990543024) (lf 10200834072)) (node (lf 32438747488267) (lf 14698586323) (lf 1711436585126035516) (lf 1876131))) (node (node (node (lf 5033517067) (lf 138553095848026) (lf 5033517067) (lf 5033517067)) (lf 101167016493206) (lf 9298167940976811344076) (lf 3522875)) (node (lf 954862087250813074) (lf 56630151012359) (lf 1925227) (lf 3244397)) (node (lf 1400995) (lf 8707854109071898132620) (lf 134156727894194) (lf 138548666662936)) (node (lf 4094009357) (lf 5973385237) (lf 3293443) (lf 13825065006))) (node (node (node (lf 112711552868493) (lf 16242221170) (lf 112711552868493) (lf 112711552868493)) (lf 1414163272303001626) (lf 106994141352965631956762658) (lf 3342661)) (node (lf 10330573028832560988180) (lf 4899528713) (lf 62129722712141) (lf 3309943)) (node (lf 1026919682631073954) (lf 53331750412361) (lf 139104933028053) (lf 138548935098396)) (node (lf 1360112928808026126) (lf 66526963769417) (lf 3490065) (lf 827450)))) (node (node (node (node (lf 1543626759) (lf 13825065027) (lf 1543626759) (lf 1543626759)) (lf 16308936883) (lf 53332555817045) (lf 3522847)) (node (lf 10035389090457605750792) (lf 103915929829532) (lf 6912794663) (lf 3211609)) (node (lf 120407060603019) (lf 120410416455883) (lf 8855504637150434525356) (lf 113259361976336)) (node (lf 11879653543) (lf 123709085556881) (lf 66527500640313) (lf 475171))) (node (node (node (lf 9740205152083657170950) (lf 131955220676686) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 16443187381) (lf 139103053766869) (lf 3457327)) (node (lf 14161191059) (lf 696397) (lf 136905372803303) (lf 3162467)) (node (lf 10537345169) (lf 6241787981) (lf 7852679267) (lf 10201071640)) (node (lf 90068884478223274941366282) (lf 133604958691475) (lf 139104127525053) (lf 15704809578))) (node (node (node (lf 11476787339) (lf 128657893703776) (lf 11476787339) (lf 11476787339)) (lf 35737953443865) (lf 9298154428528259072156) (lf 3375425)) (node (lf 17044108140563) (lf 15503794375) (lf 1630362445917470762) (lf 3408241)) (node (lf 434217) (lf 1504246261309030414) (lf 2007157) (lf 10469457948)) (node (lf 12684992683) (lf 16443416787) (lf 3514795) (lf 1876014))) (node (node (node (lf 25840603766799) (lf 16913309820) (lf 25840603766799) (lf 25840603766799)) (lf 35738222026805) (lf 1089999767986790562) (lf 3162443)) (node (lf 12416393353) (lf 7047159881) (lf 68727060930637) (lf 3187075)) (node (lf 10847144904496058220550) (lf 62128917192781) (lf 9298276040563618513076) (lf 475166)) (node (lf 35737416622121) (lf 1794139) (lf 3211543) (lf 16107044922))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141a44fc3c107d5 0x8343e948a1890e 0x81438d48a3840e 0xd6a452c8a30e2e) (w 0x219442188a786f2 0x162444148a9912a 0xdaa456c8951157 0x7ca457c36f0606)) (q (w 0x1c3c30a48b180fe 0x1d3245ac65f1167 0x1c3c32f48b787f6 0x22ee45a82a89173) (w 0x225443083fb0ea1 0x22fe08c8136917b 0x230642a87971006 0x252461c5890e99))) (q (q (w 0xe3c1b548c580be 0x23262f08668918f 0x22dc42e48cb8556 0x177c33348b7910e) (w 0x1bea466c61d0556 0x4643fa46fb8dfa 0x234623c84a6919f 0x1fea469c70f0c75)) (q (w 0x1ac246ac84d0232 0x236609d88d79166 0x16243cb48db88da 0x237e46b846c91bb) (w 0x1ac4327c70f0c9d 0x220c1c3872691c3 0x1e4c1c3871291c7 0x19d4357862891cb)))) (q (q (q (w 0x23a616088e782c6 0x2172475c8df026d 0x88400b48ed8b12 0x18ee45c863a91df) (w 0x1352478c32b0825 0xf0420948f38346 0x23de016836c91eb 0x1b7247cc5891101)) (q (w 0xe5416748fb8e1e 0xc8c16748fd871e 0x187e2f0861e91ff 0x1894480c6f30dad) (w 0x19c2481c1630a0e 0x141e16085071202 0x1b942fbc6bb0bed 0x24162a884e89203))) (q (q (w 0xaaa483c8d30db9 0x1b8c30d4909840a 0xa0c3b8490b8c7e 0xa9c1418766921b) (w 0x1fec2c48802921f 0x244e1c3846c9223 0x4e248ac5891025 0x6e40f949178232)) (q (w 0x246e3be877f1233 0xaac236859f0a5d 0x167e32f86b10dba 0x213248ec39906d9) (w 0x161c2c4885308f2 0x188437f8644923f 0xa92322c1630436 0x8fc2c24921850a))))) (q (q (q (q (w 0x249618183ee9247 0xc0c176838d059d 0x24a64858138924f 0x24ae0ef81e10b85) (w 0x9d4496c64f0cbd 0x2072497c285054e 0x24c6405880d0876 0x7d2499c50b0a65)) (q (w 0x186c49ac5dd0c7e 0x22d409d49378276 0x185409d49398552 0x2364235493b8bc6) (w 0x1c1438386b291b3 0x1c0a49fc46b127b 0x1aec35c49418bc6 0x11ac4a2c6671287))) (q (q (w 0x1a324a4c2a9128f 0x1aec347468d8dc6 0xd7c4a5c6410d1f 0x250430a494d83ea) (w 0x253e46b846a9283 0x254638287070cc1 0x1ae42ef86670551 0x47408f801692a7)) (q (w 0x255e38786a292ab 0x177c32a49598d62 0x2576383865092b7 0x256c354495f8c2e) (w 0x1e844aa87f292b7 0x1ebe3d7801692ab 0x5a4b0c9570e05 0x1e9400b49638f9e)))) (q (q (q (w 0x1ece3d980168f4b 0x189a3d0c7a1002d 0x34c0b185fb0db6 0x17ee172836681a7) (w 0x25962268449059d 0x259e221831f0831 0x199231fc5dd0c7d 0xa7c2e14935926a)) (q (w 0x5cc0ba848f0922 0x494008812292d3 0x4961c582ce8247 0x1ede16787b7002d) (w 0x17024b5c21504ed 0x18524b6c48f0922 0x1784373496f91f6 0x19a633489718a5e))) (q (q (w 0xb3a4b9c5e10c85 0x1c1c38249758886 0x177e2ef861c92ef 0x18763c089490f11) (w 0x58c32687010c45 0x25ee33682c092f3 0x25f624784910b85 0x1f3e43f87cf02ed)) (q (w 0x176e0b185db0c55 0x18ae160823111cd 0x16a2473c0c5082d 0x12442ab497f8ad6) (w 0xf0c1f649818916 0x261628b85329307 0x261e2f1868906bd 0x261c35849898cbe)))))) (q (q (q (q (q (w 0x263649e846e9317 0x13aa4c7c56b0aad 0x24d4154499188f2 0x265638786889327) (w 0x1c1c35249978d62 0xb3c1ce84729333 0x16b42bb84cb12ca 0xb941b6499b8b52)) (q (w 0x267e16d836c933b 0x186a4d0c56b0b49 0x26961af89a38d1a 0x2524d3c5170a6d) (w 0xdb41b389a980c2 0x26b619684129357 0x26be14282830eed 0x26c63fd82830ed9))) (q (q (w 0x26ce3b982831001 0x26d63ae82970fd5 0x9924dbc8cd0275 0x26e643c897992f2) (w 0x5a4ddc79d002d 0x8e406c47ab8f56 0x122c24885548473 0x26fe4938538937b)) (q (w 0x270622a829d0269 0xb3c493851b0a65 0x27161dd83ec9387 0x14e20c3c155030d) (w 0x1db24e3c19f0346 0x27263fd878f0212 0x272e24684910b4d 0x14bc4e6c5dd0dc1)))) (q (q (q (w 0x194276847e939f 0x219c214884693a3 0x7a427649d38ed2 0xb241d749d583be) (w 0x1c3c36649d7858a 0xa340dc827893b3 0x277610182aa93b7 0x14aa4efc9350555)) (q (w 0x23ec36649e1920e 0x14d2366c4df0a56 0xb9c1b649e389e6 0x279e0d2821293cb) (w 0x14824f4c951054d 0x1bfc2e649eb891e 0x58c004862113db 0x27c60dc81f693df))) (q (q (w 0x27ce0f9863b0551 0x17362e785cd0011 0x18f22e7c9770dbd 0x194632889f58e0e) (w 0xa9c4fbc92d04f1 0x200c0dc87e893f3 0x27f61c982ce93f7 0x16da2f0c5e10cad)) (q (w 0x122c23e465789e6 0x193c381447d82b6 0x18c03284f093ff 0x280e27985b29403) (w 0x281602f806109e1 0x1a22503c50b09d5 0x1774332468991f6 0x23ee15585dd8dc2))))) (q (q (q (q (w 0x9f42e24a098a5a 0x283628585c09417 0x104c4bac43f12e9 0x28464f081f2941f) (w 0x1702509c6e30da1 0x138250ac5c70482 0x1c1c3674a178372 0x286e27985c69433)) (q (w 0x7ca50ec4c10a65 0x27d43674907920e 0x27d61f185c68d9f 0x1a5633686ff0d29) (w 0x19b433fc6ff0cfd 0x11ca50fc2c10632 0xcac20d4a21872e 0x28962bb85c49447))) (q (q (w 0x289e3f282030e55 0x22945134a29840a 0x28ae27a85b6944f 0xfba516c4b10b49) (w 0xf0420d4a2f85b6 0x28ce27a852c9463 0xdba4f0c9e103e9 0xb6c1674a3585ca)) (q (w 0x28e621c82ce946f 0x1d8251dc4370825 0xb6c1b34a3d851a 0x14dc0d384d2947f) (w 0x78c14f4a418a66 0x291617383f09487 0xfbc1a48303059d 0x6e43f64a4788e6)))) (q (q (q (w 0x292e1ee82ce9493 0x16942d6823f0b05 0x28e621b8a38949b 0x293e258855f0b49) (w 0x964528c4b10b59 0x16a40d584d094a7 0xe440924a558b4a 0x295e483852c824b)) (q (w 0x190a52cc39706cd 0x1ce400b464392e2 0x178c38185b68e73 0x244f6866c8bc7) (w 0x59400b466d8582 0x25c61d182ce82cb 0x27b62d284911499 0x11a223dc48b08f5))) (q (q (w 0xb2422e495392a6 0x1aec372445b88b6 0x296e1e083ec88bb 0x297622183250831) (w 0x105c52fc3e30aa9 0x133c2d24a61877a 0x16940d585a8899f 0x39c07480168357)) (q (w 0x299646b846894c7 0x104c081841d026e 0x105a533c3c11462 0x185a534c41b0696) (w 0x257c09c4a6b8e0e 0x29be142827714db 0x29c618483030959 0x9e2539c4790aa9))))))) (q (q (q (q (q (q (w 0x7a42e04a7592be 0x104c032833494ef 0xa5c1534335882e 0x11cc0a183ac94f3) (w 0x148253dc2c9058a 0x178c351452186a6 0x119a53ec4050bc7 0x29fe1bc835d132e)) (q (w 0x11a540c4f509b9 0x6a4015c02b060e 0xc1e25f85388353 0x22fc352ca6b0d49) (w 0x25c2535c1190812 0x42c2044971873a 0x79c2904a83862a 0x1a9a290c5390a66))) (q (q (w 0x4e2368c6d10dc6 0x42409b48df91be 0x1694250855a950b 0x168c12584a88ab7) (w 0xb3c1db8332950f 0x2a2e17283f09513 0xdaa546c4230811 0x11a2547c06500ba)) (q (w 0x2a4e2038a9192b2 0xc6c2ec865d0d0d 0x14442744a958012 0x1ae254cc321152f) (w 0x82c295445d88ba 0x12d41c185288d73 0x12ee25d86b89537 0xd6a35cc3c10fb1)))) (q (q (q (w 0x4ea54ec46d132e 0x14a254fc35d1346 0x16243f04aa186f2 0x12a2552c7e91547) (w 0x11b2553c1830986 0xfec2344aa986ee 0x2ab60cf81869557 0x15b4557c5890fd1)) (q (w 0x1c1c35984689563 0x11742944ab38e0a 0x19dc1604ab588d2 0x2ade12883ec8cef) (w 0x2aee2b68ab98ab2 0x2a9255ec0e50e75 0x25442db4abf9576 0x2b0e14282a71583))) (q (q (w 0x1ac4562c37108d5 0x14c42d24ac786d6 0x2b2e14287d09593 0x1ac42354acd8fa6) (w 0x2b46146875c959f 0xce1f5803307d9 0x2b4e1b5802f06cd 0x2914173802d06dd)) (q (w 0x2b5e146827695ab 0x14a256cc39715a5 0xde44538adb8d12 0x11e455b855c95bb) (w 0xbb41f54abf957e 0xde42354adf8066 0x4e2571c7d715c3 0x4641c3846b11ae))))) (q (q (q (q (w 0x5c048877d0e2e 0x1e741b58ad300f6 0x88456f88d78fa2 0x235a572c4230fca) (w 0x1acc57183ed01ce 0x157c2d887050e0e 0xd342798ae50ab2 0x108c28687e506a2)) (q (w 0x2afc16785110fd6 0xde429647058fbe 0xd441a9847295c7 0x2afc573c2cf15cb) (w 0x1c1638287db0fbe 0xd3438284130fb1 0x1f7c55f82cf06a6 0x131c0c184a88e0b))) (q (q (w 0x8ec0bb858515d3 0x1c1423c85550aba 0x2afc16785110a2a 0x235a382c7df0f3a) (w 0x256423548d7878a 0x2bb608c840715d7 0x16da577c7d10efa 0xde4577493f927e)) (q (w 0x1fac21188d70fae 0x1c141d8851106a2 0xee416748d78fca 0x1c143ef88d715e3) (w 0x1b8c35b846a91af 0x2bd62948af38dc2 0x1b8437186b708d9 0x235c3ed46e18a52)))) (q (q (q (w 0x235c2868af091af 0x2bc246bc7050fbe 0x235c38287df069a 0x2b9a46bc7050d72) (w 0x1f7c38288d70772 0x235e0a2873a8e0b 0x1f443be81191525 0x155c12285a895cf)) (q (w 0x2be6122855695ef 0x2bee2b7821f0aad 0x16c2338c6710581 0x164c57ec5290b9e) (w 0x23cc2574aff8b2e 0x12c429448f3894e 0x2c0e2ca85b29603 0x1df2582c4bf0b49))) (q (q (w 0x15ac2e04b078232 0x2c2e07383ec9613 0x108c5674b0d802e 0x2c2430a87eb0e1e) (w 0xdac1b8834f117e 0x298c02f877d0fa2 0x37419084ed0f3a 0x13b230ac70507da)) (q (w 0xa7a567c1b1061e 0x185456f4b0f93aa 0x2c3230ac7df059e 0x2c363ce8ad5151e) (w 0x2b7a588ca790fa5 0xc94209834f161a 0xb3c30a87d914d2 0x17c53146158fbe)))))) (q (q (q (q (q (w 0x494190836b09da 0x18543ed83ed15be 0x1f7c16787050f3a 0x298e08c827a8c2b) (w 0x10e42094b0d8fa2 0x50c38b4b13864a 0x156258bc37d162b 0x16c258cc56f043e)) (q (w 0x4642044b1b8abe 0x19d633a82c0963b 0x15542ae823b0b09 0x2c8613182a6963f) (w 0x2aba591c5dd0551 0x11aa30ac7e10c2a 0x2c9e1ae8b25932e 0x1f42594c37b0102))) (q (q (w 0x77429b4b2b8232 0x1a5634a82c0965b 0x1aa24c5c98b08d9 0x2aec30a4b2f8d76) (w 0x2cc620e846a8c2b 0xa9c45cc8b90d45 0x8540d88b0c9667 0x43c3e84b0d8efa)) (q (w 0x2cde06a83e6966b 0x46423488e104ed 0x13a4033833291c3 0x98c55e4b3989d6) (w 0x11242e04abd8fa6 0x108c2e087ea9677 0x18545574b3d883a 0x25942e046158fc2)))) (q (q (q (w 0x31c0198016967f 0x19c19984171683 0x2d0c17488ee9687 0xb241f1856d11e6) (w 0x23be033855d0aaa 0x1f4a5a1c1df0389 0x1c5c3be808114de 0x11cc08183a90fa2)) (q (w 0x19c3eb8333082e 0x23bc3f58a21042a 0x1e74164857107c6 0x23be2aa855d0fbe) (w 0xd2c537c34908e5 0x1f7c47782cf168b 0x18544c8847909d2 0x2d0453048ef8e0a))) (q (q (w 0x19c199855d0f3a 0x2c1c5464b418592 0x1f4432a86bb0d52 0xb941f546a9961a) (w 0x13a44c88b41160f 0x2c3630a870508f2 0x16d2354c6a90fd5 0x171c3544b4193fe)) (q (w 0xb3c192834b0fb2 0x1f7c47787db161a 0x13a40338b43061e 0x18544c884790aba) (w 0x14ca30ac79d0e0a 0x26d43e946a9897e 0x1a8c38787030b6a 0x1fac3ae810b080e))))) (q (q (q (q (w 0x1c3e04081388d47 0x1e7604089a50271 0x8e2477c0810e2d 0x56c23d40bd817a) (w 0x88e0ac82228473 0x160a23dc4910b01 0x56c23f45818922 0x7160ab81c488ff)) (q (w 0x248a2bfc4910afd 0x12442c245838922 0x147e247851e8b0b 0x1352268c48d09a1) (w 0x123c29144d5891a 0x134e24684d28a47 0xb620dfc14f037d 0xac418e42d9855e))) (q (q (w 0xc6e158831a863b 0x70218cc2b10631 0x121425e41c1829e 0x15a62448568897b) (w 0x142210dc1510435 0x121c2824509890e 0xed615983b48a0b 0x5fa0dec14f0379)) (q (w 0x54c23b417f829a 0x1e603c89c088ef 0x26e2322c1510c89 0x112c53d49238f92) (w 0x26e61588a94934b 0x266a4e0c15b13a1 0x5cc4e1499b9396 0x175e2eb80089387)))) (q (q (q (w 0x222ecc5d90011 0x174c00445d18ba2 0x262ea80088ba7 0x58a2eac62102c5) (w 0x18940b146218c46 0x189631381628c47 0xb020b1c62902c5 0x19cc16046278cde)) (q (w 0x18a637a858c8583 0x1632337c6f10b19 0x1be42c646738dee 0x1636377858c8de3) (w 0x1812307c7070c1d 0x1b8c2fa46058dfa 0x184635d86108beb 0x181a2fcc66b0bf1))) (q (q (w 0x19ac30946078cd6 0x19ae37f86be8c27 0x17c233cc6ff0cf1 0x1bfc2fe45f18dfe) (w 0x18b637f862c8bfb 0x163231ac6ff0c69 0x1c04360458d8dfe 0x18de38086368d77)) (q (w 0x1742340c7010d01 0x1c0431045d18e02 0x189e38086268c43 0x174a2f4c6f30bd1) (w 0x1bcc31145d38de6 0x19c637986708c47 0x1892004c6db0011 0x1b6c16046258db6)))))))) (q (q (q (q (q (q (q (w 0x17ae35785ea8583 0x1a62342c6af0d09 0x1abc2eb46998d5e 0x19d635786748baf) (w 0x18ca2f7c65d0bdd 0x197432546338cba 0x196e32e865a8c97 0x5a2ecc65d0bb1)) (q (w 0x5a400b415582aa 0x56e0ad801682d3 0x5a0abc157002d 0x59c00b415982b2) (w 0x19763d3801682cf 0x5a357c7b5002d 0x1eec00b46bf8ef6 0x1b6e3e380168d83))) (q (q (w 0x5a371c7c3002d 0x1f2c00b46ef8eb6 0x1bd63df80168de7 0x5da00bc715002d) (w 0x4c0bb400f801e 0x5600a81768027 0x5de24182b508ed 0x28ea23bc48b08fd)) (q (w 0x18c4e0447f876e 0x18543ef8af08def 0x16a412c8b108df3 0x1aac46485890fd2) (w 0x113c3ae8b35080e 0x295455746fd883a 0x1f7c37e8473073a 0x1f7c59f87eb0fc2)))) (q (q (q (w 0x185437c83b10e0a 0x15445a284e88dff 0x1be630a86f90e0a 0x1c061b5805f1375) (w 0xf043ec86f90dfd 0x61425746f98c2a 0x55c174c2e90dff 0xb3c1de83bf0666)) (q (w 0xbac37f470780ce 0x26445a287068dff 0x11e427487df0c2a 0x9da37cc6f90e0a) (w 0x134c29c470792ba 0x134e4f581e702d6 0x155238ac10f15ad 0x2ac43adc6f90472))) (q (q (w 0xee43ef82cf0fc2 0x5623bdc7df059e 0xa9a3d3c013001e 0x43c3ae47b58506) (w 0x1eee20e844f080e 0xec41ce86fd08e5 0xe7423989650fd6 0x1dec3f087df14aa)) (q (w 0x1bf63ec8aa50eb6 0xaaa3adc3530a6d 0x1c543e847bf84c6 0x1fac3ec870d0bc2) (w 0x8e42ae82150ad6 0x1f0e37c86fd154a 0x16d43e3c2970fa5 0x1074227875d0f86))))) (q (q (q (q (w 0x2a942b587eb0abe 0x2b7a3e1c77b0dfa 0x1dec3e184730716 0x113c56885b48f87) (w 0x232415447cb883a 0x1c0c4ab87ba9383 0xec43ec87d10f96 0x9cc27047bb8fd6)) (q (w 0xaa42ee852c8f97 0x1f4c45282851397 0xe743f284f50fa2 0x1eec2398371073e) (w 0x1dec552856b0fd6 0x1f0c2af86f90fc6 0x1a9409c46fd8dfa 0x10e453784128f77))) (q (q (w 0x1dec37e87c38782 0x1c1e38386168dfb 0x297a3bdc5171481 0xf7c2ae49d187ba) (w 0x268c09c4a3b8aae 0x1df2537c36114bf 0x18419b4a7b8272 0x2ae219bc36d06ce)) (q (w 0x2a961ee8a9587c6 0x14cc29c81e713d5 0x1f4445f877c93d7 0xd6c348861f155f) (w 0xfac1f682d101ba 0x1f5c19a87d9062a 0xb3c552847306e2 0x2c1c37c87e30fbe)))) (q (q (q (w 0x1a942054aa58dfa 0x2ae60f4851e9563 0x2b5e59d8ad18b8a 0x1f7c16783b91549) (w 0xe64452852c954b 0xa542ed4b0d86e2 0x22944da82a89623 0x16dc4b084089677)) (q (w 0x2d0e1468429021e 0x2c8a5a3c56d1609 0x22945868b23850a 0xd72586c3990fa6) (w 0x23be1b883a911de 0x14b25a4c4291505 0x1f1c2db4b4b939a 0x1df454189570e06))) (q (q (w 0x113c3ae841d09ea 0x26d44e086aa8f8f 0x7e459a87d30812 0x1d743e387e50a6e) (w 0x10741a9844f069e 0x14b24e0c3150b5e 0xd744ca86dd1146 0x1f9427a877d0102)) (q (w 0xdc41cf839d0e2e 0x270618a89c108e6 0x26d421485e31505 0x28222f1c5af0eba) (w 0x1c5c452826306fa 0x1f4c0a081430e76 0x1f8c4e08aa49413 0x9142ad49c18df2)))))) (q (q (q (q (q (w 0xd2c2fd455b8b52 0xaa259ac38b08e6 0x2cd43eb4b4d9582 0x1bf655286fd1382) (w 0x2c524e0cb170eb9 0x16142ac4b158102 0x2cd623a855c962f 0x2d3e0bb85d90d89)) (q (w 0x178e3be85e30fa5 0x25062db89410271 0x9e25a8c1f90551 0x176434d4a6d94da) (w 0x3c4dd4b53876a 0x15625aac013002a 0x2d6610a8b578762 0xb4425881790959))) (q (q (w 0x297e52f835c96b7 0x1df45958b5d8102 0xe2c3eb83150e2e 0x1be43f18371073e) (w 0xdf452f438b954a 0xec459a46f98102 0xe2c2394b35842a 0x2a9437e87eb089a)) (q (w 0x1bf625f85208717 0x14e427981f91699 0x13725a6c4bf0a66 0xd2447a4b5f9432) (w 0x2a941c587d90872 0x130c0f1821296c3 0x145c29985370b8e 0x39c07489ba96c7)))) (q (q (q (w 0x1f6421c847296cb 0xe2e5b08aa50716 0x16d2552c2eb07e1 0xb441ad4b6192ee) (w 0x1c0c27985b096cf 0x2dae46482a696d3 0x1fa25b6c961080d 0x2dc63f38b6f8b0e)) (q (w 0x2d7c3454b738716 0x13d418a8a7c96bf 0x2dde12683ec96eb 0xb3c1f183dd0b52) (w 0x101a5bccb730fbe 0x162c3f04b7b8d4a 0x2db65b685b496fb 0xd825bfc28d021e))) (q (q (w 0x23241564b818d1a 0x151420342ad8e1a 0xa9a5c1c5b50e2a 0x2e1e09b8b85916a) (w 0x1a26294868906b5 0xfaa5c4c1370ef9 0x7842914b8b96ce 0x13a45c7c4f1171b)) (q (w 0x2c1c1b1847d1723 0x50c4524b9387d6 0x2e5e06e83ee972b 0x2e6628286750db1) (w 0x1844dd4b9b83b2 0xcc06089ba973b 0x1944dd4b9f87da 0xcc20984170182))))) (q (q (q (q (w 0x2e8e1db8ba187da 0x10445478ad31375 0x23bc4d1870e8823 0x2dfa477c3a90e2e) (w 0x13fc4744ad38852 0x25dc2d94b7f8a02 0x2e9e27a8528974b 0x152c2a08b410e29)) (q (w 0x178438a45418852 0x1a8c20385430d56 0x10a408587d10a82 0x1d743be87d3052e) (w 0xb3c1c587e7134a 0x16b2351c5af0fbe 0x2c1425f83df16ee 0x1f9c351858b0fc2))) (q (q (w 0x1f7c1678b730716 0x8f45aa46a38fb2 0x16a42e085c50a26 0x2ea63ef85770356) (w 0x2de45d486a30fd5 0x1a8e3ef82cf16e6 0x1f944d284f50bc5 0x178e3ef82cf0fae)) (q (w 0x178c3be8b2b11dd 0x2de423987d7062a 0x17145648ab88bc7 0x178c3f585770b82) (w 0xb3c5b98b7908e6 0x1f6435187e30fbe 0x1a8e12685a88bc7 0x2e4c17283df07de)))) (q (q (q (w 0x1f9c5d4858b0fc2 0x1f42477c4731442 0x11cc3f284f5161a 0x28841c588ef0fc6) (w 0xb3c5b98b790bc6 0x2b442e04ab98fbe 0x2ae43f58ad18aee 0x178c510838b11de)) (q (w 0x1f7c1678b7316f2 0x23be08184168bc7 0x2ae618781030831 0x178a586c5770b81) (w 0x1f7c1678b791746 0x2dce1958b908bc7 0x16a25bcc3b107d9 0xfb25c8c2590abe))) (q (q (w 0x157c57e4b93849e 0x10a40878b829757 0x19a633482aa9707 0x101a5d6c5430b65) (w 0x1cea5d7c10b0852 0x5043e988a50f7e 0x2ec612085c68f7f 0x1efa5d9c24108f5)) (q (w 0x2ecc2e347bf8286 0x25642054bb38b82 0x1f443be811908da 0xb6415e83b4976b) (w 0x2e42ec867d0d36 0x10142048023009a 0xd2c274469b914e 0x2d465a88534976f))))))) (q (q (q (q (q (q (w 0x142626e81cf0a11 0x250c2364bb989c6 0x2d525a8cb510cce 0xdc45a84b558fbe) (w 0x1f4c5aa84c30a66 0x171c2b9827d053a 0x1d7420e8517167a 0x98c5b54b51884a)) (q (w 0x13743e9873b0daa 0x13cc13e847501aa 0x2cf42e2855507ce 0x2d4416785710772) (w 0x1f7c20e84250eba 0x7e44a987d281ab 0x170c1a7827d0a6e 0xed25ddc5170b82))) (q (q (w 0xc5420246958d2a 0x2efe01182d8977b 0x2f061bc835d114e 0x2f0e2298455059d) (w 0x2cac3be4bc58b8e 0x10125e3c4091657 0xc3c2024bc98762 0x185423c83b109d2)) (q (w 0x1f8c18a8bc69797 0x2b6c5e04bc79796 0x1f8c18a85890b2e 0x2b6e1fb84f30e0a) (w 0x2cde2b883b9166d 0x8c33e80b90bb1 0x10142048bcd80a6 0x138453f8bc1114e)))) (q (q (q (w 0x2ad43f184b9062a 0x1e6c3ea84f30e0a 0x5dc5af4bcf86f2 0x19d433d86c31782) (w 0xec45734b5f8c4e 0x2f461078b549783 0xd741ad867b177d 0x2f4e1fb84650c4e)) (q (w 0x4fc3e988a50b3d 0x10941fd875d0e76 0xfaa5eac46b08da 0x229c20282d10762) (w 0xfac06283c897af 0x1b5c2824bd987de 0xb7c26084a697b7 0x2f7e1d8840697bb))) (q (q (w 0x2bd25f0c2df094d 0x2bd61bc84f30b2e 0x2dbc3f38aeb178d 0x2f9616f83ee97c7) (w 0x16243f080e517c6 0x1fa41fd873b15ea 0x2ce257ac7e506f2 0x11e45ee4be78586)) (q (w 0xc14181853297d3 0x14dc184853497d7 0x2fbe5f4870497db 0xb3c5f8c3b907d9) (w 0x2fce07287df0a2e 0x5dc1da86990d85 0x2a3420284dd0172 0x16c4381895713b2))))) (q (q (q (q (w 0x1fac5f28bf28d33 0x2fbc3f183150d32 0x3943f087e709e6 0xf1437f89ba8d33) (w 0x13a459c86150652 0x1f4a5f9c47917d2 0x23245fac1f90556 0x2f1c1b886ab0a6e)) (q (w 0x1f842cd87e717c6 0x2bd42c485930d32 0x1fa41f983fb0e76 0x2efc1ad4bc796de) (w 0x2fac1f74bbf86ba 0x164c0728699178e 0x1cec5b783f30b12 0x1a6657a87e907f6))) (q (q (w 0x10244538bcd177d 0xc542708a7f080a 0xb7c25888d10fc6 0x13cc5e78ab505de) (w 0x1f841bc879b0faa 0x11e45f38bca956b 0x1a6c53f4af587fe 0x2ad457a87e3062a)) (q (w 0x1f844ca895713b2 0xde423385890d62 0x1fa41ac879b0faa 0x1a6e34c8b6f0fce) (w 0xb3c2d885170fd5 0x13cc3ef83cb079e 0x2ad623c8b1e94ff 0x2d3a57acbef17e5)))) (q (q (q (w 0x137402680230172 0xd6c1ae8409080a 0x1ac44ca895713b2 0x11a25a7c31508ce) (w 0x2acc53f4bc79286 0x102420280b90d2a 0x29fe54887d50fba 0x11d426e8bc70da5)) (q (w 0xddc1b98a7f17ba 0x1e6c3ea84f3169e 0x2bd43f183150d32 0x1f943f485890fc2) (w 0xffc5b787e70d36 0xaf45df4a7f86b2 0x174434b867b076a 0x13401180b90012))) (q (q (w 0xd6c1ae8409080a 0x119c358899512ae 0x95c25183ea8047 0x2d5412c8abd043e) (w 0x12c4261820f0b42 0x2a463f485330a6e 0xf3c23486b50df6 0x101405c83b10d2a)) (q (w 0xc543ea87dd0812 0xffc3f38af50fc6 0x11a4358895706b2 0xddc1b9837b0e2e) (w 0xc5453f802306e2 0x16243f08af50fc6 0x1f5434c869b0fca 0xffc3f483590f36)))))) (q (q (q (q (q (w 0x13a2011cb6f0fce 0xc543f180b988f2 0x1f743f08bd3061e 0x1a6620f84210faa) (w 0x19ec2328be515b5 0x1f543ee83f70c4e 0x1a6e3f0841f0842 0x1a344ca86b717a9)) (q (w 0x11943f2869b0d32 0x28645dc46998fce 0x1f8c18a8bd30d16 0x39434c852515ea) (w 0x1b0c2c487e102ee 0x19c433a873b0dae 0x1f543ee83f707f6 0x1f9c1ff87e906b2))) (q (q (w 0x107c211842116de 0xee42aa46998046 0x11d45ee80d48d37 0x2fbc3f1831509ba) (w 0x29fe21187eb09e6 0xb7c55ec1830959 0x1a6e2b8869a95b7 0x2d3e131813f0e75)) (q (w 0x7e43e982ab0fa6 0x1c5c06a84c10a72 0x10943ae837106f6 0x1f8c18a84230fd6) (w 0x23241ac83ff15ea 0x16243f08a7f0daa 0x2dbc3f380230d32 0x3941f740d58fd2)))) (q (q (q (w 0x250c06a846c95eb 0x8c34c8a7f0da6 0x1f9c3f485890fc2 0xb7c25640d596de) (w 0xb3c2618ada94ff 0xa7414d857116aa 0x2d4406a85c7167a 0x10943ae841d0fbe)) (q (w 0x1f9c01184230fd6 0x16243f0869916de 0x1b7458040d58fd2 0x2efc3f1899511a2) (w 0xde43f087e716be 0x1f543ee86270cf6 0x87c2b985568cf7 0x144c2648b5515b7))) (q (q (w 0xc543f1847911a2 0x1f9c17782df0cf6 0x1b82264c4f30fc2 0x1f8c18a8b5f0972) (w 0x1f7427984c90e0a 0x10845b787e70faa 0x8c21187eb083e 0xde43f485890d32)) (q (w 0x229225cc0d50fca 0x232415482a7169e 0x9f423687d30d7a 0x1fac20e87e90b8e) (w 0x12e4212875d0846 0x1a6406a87e506f2 0x7c2ec40238046 0x3561af835b00a2))))) (q (q (q (q (w 0x26ea25cc29b16a9 0x1ab421a44c9823a 0x2fa430a44358ce2 0xc94274467b8782) (w 0x47c4dd46998a1a 0x1ab620984190786 0xd7c1ad80510639 0x2c061bc846c80a3)) (q (w 0x2e82552c0e91549 0x161c3f38b3d8782 0x1f6420e8b4f8fd2 0xf0c4dd4b518046) (w 0x2e862ed86ca96bf 0x2ee6518811f08c1 0x16d25dfc2df07d5 0x1f4c3e882851566))) (q (q (w 0xa9c4a284689567 0x1f443e98285179b 0x2ad2559cab30b2a 0x2aca55fc7df157e) (w 0x2a42559c7e916a2 0x9542564a918a2e 0x2f3e16f84c107da 0xd245b1855f1521)) (q (w 0x25d419a84131776 0x11a435a86fb179e 0x19ee1e087df0cf6 0x2e2a35acbbf0c29) (w 0x1f42548c413061e 0xfc406e877d150a 0x25d422382df0eba 0x1ac430f89951522)))) (q (q (q (w 0x1f941bc84670d7a 0xf0455987eb0cf6 0x16242c387e10fce 0x1f643f483590fbe) (w 0x2ee233dcb510046 0x185419882c3058a 0x77c0e24a918782 0xb3c2588be09567)) (q (w 0x13a427985110a52 0x2d8e08f8a3096a3 0x161c3f380e514b5 0x1f6433d83fb0e76) (w 0x6ba011c7e90046 0xb0c29141af8082 0x2e4278870503c2 0xc14254467b88f2))) (q (q (w 0xa0c4a94b8b895e 0x2eee12085849773 0x11e405c834b1671 0x2f5617583ee97a7) (w 0x4da5f1cbeb07d5 0x142c5f14be7929e 0x82c130892097c7 0x2afc1878bc89243)) (q (w 0x2cec3e9467b8cf6 0x235c4da8b20957f 0xa9246bc7d3157e 0x15945bf82610416) (w 0x15962db85b50ace 0x14a23dfc7bf11ad 0xe742f144ff89fe 0x2f6246bc4730746))))))))) (q (q (q (q (q (q (q (q (w 0x2f6255fc2c50606 0x1d7259dc2c505be 0x1df45d7813b162a 0xfac1f783b101ba) (w 0x255c2c487e105be 0x1f943df865f1166 0x1fa459e88d70fb2 0x1f6c5b8838b0fd6)) (q (w 0xb7c5514b158046 0x2f263f483c107d6 0x27aa5f7cbe91545 0x2de25f9c2c30982) (w 0x2fcc5514bf781ba 0x2dc41c587e917de 0x8c3ed8b1508e2 0x1f8c33d87e097df))) (q (q (w 0x117c50484f50b12 0x197c4ab8bc90fb2 0x10745f787e50f7e 0xe2c16182c5162a) (w 0x1f6c3f587e916e2 0x130423e467b8046 0x1efe28589331672 0x1f8c0408315153d)) (q (w 0x37446887170efa 0xfbc1b88309074a 0x16243f082df08e6 0x1f6c5b8838b0fd2) (w 0x28265a787d90046 0x4da54fcbf7080d 0x3743be810b16f6 0xb7c1f583ef0762)))) (q (q (q (w 0xe2c3f485890fc2 0x11443ae841d16e2 0x1f6c504843b0fb2 0x1bb2011c67b0046) (w 0x21c4f7467b8bb6 0xa3c10580df01c2 0xaac09b813903a2 0xa3e464861f054e)) (q (w 0xb3a4f1c1f913c5 0x2e32504c4450882 0x2c5627484f106a6 0x16d412c855f0b4d) (w 0x1acc4648977054e 0x2d341b8846b0d7a 0x188c31c81be969b 0x2d3625f8b4c837f))) (q (q (w 0x24fa170c2e107dd 0x1f9249fc433051a 0x1f7c1b883790dfa 0x24fc504875c969f) (w 0xc5c25e81bd05de 0x2a0426f86cb0c72 0x158c29f85db0c46 0x16c42db819703a2)) (q (w 0x1f7c27a85290a5a 0x1ac44ec879b0fba 0x1acc4bb86b7139a 0x6f63f2841d08d6) (w 0xc5e254824b0b59 0x14cc0d28bd10755 0x1434274453f8a6a 0x24fe26582ce8c73))))) (q (q (q (q (w 0x13c428a80630389 0x25dc5014b7189d2 0x26ec30b855f0dee 0x93407481370b52) (w 0x2dc425083ef01ba 0x104c20c83c30206 0x293426282cf064a 0x1f4414287df1746)) (q (w 0x162c3f087d30fd6 0x1f643be87e70046 0x2dee26284a69407 0x2f525c6c4c517c1) (w 0x18c4dd4bc981d2 0x104c20c84f10786 0x1f7c5c682cf064a 0xb7c1e183ea97a3))) (q (q (w 0xc9419882cf1376 0xf8c5264be18fbe 0x2fde25f8b0517df 0x2fe616284cb1499) (w 0x1f825fdc50d0a65 0x8c3ef858b17ee 0x13145264bfd8fce 0x16d45c882a697ff)) (q (w 0x1f4c3e88b91850a 0x1af435988c912ee 0x10743f58c0188d6 0x8c5fe87e506f2) (w 0x2d525feca030fb6 0x16b40f18c03834a 0x12fc2e385350af2 0x12b2602c50b141a)))) (q (q (q (w 0x2f5417584c50062 0x1f7c1928be1059e 0x27564ea85c697c3 0x9341f74c078a26) (w 0x131416f85ad1813 0x1bdc28882cf1817 0x2f4435683c30242 0x2f845e484130832)) (q (w 0x2ea601187df1752 0x2df25e8c511059d 0x2ff43ec87e71752 0x9645fa8bec9753) (w 0x1f7c605897497c3 0x2ff45d48b7d0046 0x2e4a5d4c7d90fce 0x29342d684a9076e))) (q (q (w 0x2d7c1f54bf5897e 0x2b7416782d1064e 0x293418784b1098a 0x2d7e3ef8ba30d5a) (w 0x2ff604f80ed0275 0x1d72605c285054d 0x2f24235843316be 0x2d7e01187eb06f2)) (q (w 0x14a42588ba31499 0xde45af86b7139a 0x8c3ef8bf50fca 0x303608e841696bf) (w 0x1ab419389bb0786 0x1f9427a8b5e981f 0x8c3f587df17ea 0x304614282a896bf)))))) (q (q (q (q (q (w 0x2df43f1847716bd 0x2ea43ed87d90fce 0xfbc12784aa96bf 0x305625f83169827) (w 0x104c20b8327173d 0x305e10c89ee973f 0x4e413b82270116 0x232430f85e1054e)) (q (w 0x153c10b8c169833 0x229c1af84d90116 0x52226cc4f906f2 0xb441f7854f81ca) (w 0x306434886e909b2 0x1f4c3e8820b0212 0x17042e3855f04fa 0x14a429784f309f2))) (q (q (w 0xde43cd87d50fba 0x95a26cc75d0fb6 0xa9c13b8259042a 0xfbc25187d30506) (w 0x187c2f08a8501ba 0x40c37387d11192 0x124193841909b2 0x2e7c1d883c31376)) (q (w 0x13141678c0f0eba 0x2f245d187df0962 0x30543f283170046 0x1df43f3858b0fc2) (w 0x8c5d484770fc6 0x169a26cc7d916be 0x6f2374c57904ce 0x1f7c2498b4f17ea)))) (q (q (q (w 0x11dc3f380230b1e 0x1f9c5be87eb0fc6 0x2d7e60985ac837b 0x25d42c58b8d0fc1) (w 0x2ea423b84d9037a 0x1f643f380230fbe 0xc9454b41bd8fb6 0xb141848a4c89b3)) (q (w 0x187c387877c952f 0x12c408185290dce 0xd2452687170832 0x2a5c2f182c9073e) (w 0x8c23983710fbe 0x1fac50187e309ea 0x6f43ec88d70fca 0x1f842c587e69407))) (q (q (w 0x10dc21c85e317fe 0x8c0de87d91406 0x1bdc4dd4a038fbe 0x27343f08b511792) (w 0x1df4387861b0b16 0x297406487170206 0xc945898511073e 0xdc43f387df0592)) (q (w 0x10ec46b87e508e6 0x2a5e0de87d91406 0x162c3f0824f14e1 0x178c18489250b5a) (w 0x8c23987e7152e 0x6f43ec8a030876 0x2c4e0728146952f 0x1df43ce82d107de))))) (q (q (q (q (w 0x171c20c8103025a 0xe7c1a883490e2e 0x280c21d847306e2 0x2df2096c1bd0fb2) (w 0xc2418185ad1826 0x2a5c23b812d0bc6 0x1f9c501843b08e6 0x4b63ec81bd0046)) (q (w 0x6f64528081136d 0x2d343f283791801 0x1f843e887d3050a 0x108c3f380230b16) (w 0x280e3ed812d0fd6 0x14a254bca9f026d 0x1adc4e685b1149e 0x16a2527c6b312ee))) (q (q (w 0x2d462bd8a9f84ce 0x2a5a5cfc2410b01 0x1af4358861f12ae 0x171a54bc11908d6) (w 0x2fd62898ba9853a 0x14fc235894517c1 0x16b42bc8371069e 0x12fc5828533083a)) (q (w 0x1f6c1ac850b180a 0x6ac25c453f8046 0x9ac2d644b98b8a 0x2d54600c4c717c3) (w 0x1d745fa84b90af2 0x169225cc41d084a 0x2a5c3e84c058aee 0x1f941bc84b90efa)))) (q (q (q (w 0x8c3ed812d0a7e 0x6942d644b99406 0x14fe28584cd0a6a 0x12e63f384b916f9) (w 0x2a5e16282c90bc5 0x14341a5847d09d1 0xc142f188d7097e 0x30664ad8406982f)) (q (w 0x13a2591cb230a5d 0x2b945a28c1b8942 0xffc5ec83050bc6 0x2a5c3ef8a4d025a) (w 0x160260ec4b90046 0x307e52a84d102da 0x2f641828c17183a 0x4b41ff87df149a))) (q (q (w 0x305e25c8a970046 0x2d142c58c1b0fc1 0x1f9c18285e30a22 0x4b41ff8bd9182e) (w 0x275260dc4b9152e 0x25945aa8a470a22 0x2cec600824d0bc6 0x16b42bc858b0fc2)) (q (w 0x2a5c60b8c1b0b4a 0x1f9c01187df0972 0x11aa25cc12d07fe 0xde427a89d5949e) (w 0xa6c14e8b54982f 0x4d4039851e9837 0xf841dd82c91376 0x40c1f58bd91792))))))) (q (q (q (q (q (q (w 0x276426e85470816 0x14a416886dd12ae 0xc541ff84f315ba 0x1f9c2c587e10fc6) (w 0x306c2e387e506f2 0x12c420e84250eba 0x162c3f084c7097e 0x2bac5eb4add8fce)) (q (w 0xde456e8bd7964a 0x162c3f084bf0fca 0x12e43f183150fce 0x8c50187db025a) (w 0x129c1b88b6695bb 0x14742e34b678a66 0x306c5aa8b3b059e 0x1f842bb85791802))) (q (q (w 0x10943ae858b0b4a 0xffc3f387df083a 0x8c50187db025a 0xdc45924c1d95ba) (w 0x2d5428e853316ce 0x15dc16785791802 0x2f5a592c7df0b4a 0x2c943f28b6786f2)) (q (w 0xc5423b83ff1676 0x1f6c09684b90fc6 0x307456e80231406 0x2702501c7e716fa) (w 0xdc434449c18852 0x1f1c5ec847305a2 0x12c425f87e509ea 0x1f7c5ff8a4d0bc6)))) (q (q (q (w 0x12e43f1831507fe 0x280c54b8023025a 0x1a263f38b7d0fd6 0x265436e88a50a5d) (w 0xdc41cf82d106b6 0x178c4b2847317b2 0x12c425f84c50fca 0x1f8c18a83ff0fbe)) (q (w 0x280c54b812d0972 0x1a423e3c0230d12 0x1f941ad88a51196 0x11cc46b8371073e) (w 0x178c4b287d305a2 0x16b412c8b3b1826 0x11dc1ff87df0f8e 0x4b425c87e3062a))) (q (q (w 0x2df434480231406 0x3745c4412d8fce 0x1a2659584068973 0x102a3e3c28512a5) (w 0xb4454e48cb8762 0x10945fa875c9407 0x25c45fd4a9d883a 0x2c961bc8aea95bb)) (q (w 0x18545c4c30507d5 0x2bbe57783b117af 0x15bc54f4bfb86f2 0x14dc107871697ff) (w 0x1012609c37106f6 0x304c5774c1d95d6 0x2fec3f284cd16aa 0xde44ea4bfb97fe))))) (q (q (q (q (w 0x13cc38284cb0fca 0x4b43f5842317f6 0x27a42da4c218046 0x9643e98acb1847) (w 0x2b2e2d285ad0abe 0x1fac01184231842 0x30961e08bd69843 0xf045488b6507d9)) (q (w 0xf1c2ae4c27967a 0x30ae23c83169853 0x1f6c6108c270fb1 0x2a745fd4c21825a) (w 0x16945ff8b550a26 0x2a762b587db0356 0x1f645fdcc250b49 0x4b4610856b153a))) (q (q (w 0xa145994a9d8046 0xec43e984050fa2 0x14ea599c55504b2 0xa145a64c21841e) (w 0x171460d875c984b 0x16a260dc41d084a 0x108c011812d1666 0x305e2118c169667)) (q (w 0x3072616c35915bd 0x108c6098c2d0762 0x2ccc2b682cf0a36 0x132c11c8bff16aa) (w 0x305c3f284bf099a 0xc54011812d0fbe 0x278c26e4b338fc6 0x108c565802293c7)))) (q (q (q (w 0x2d9a599c7eb1666 0x9f45b54b55862a 0x10143e985c30d56 0x155416783b10a2e) (w 0x12fc26582390d36 0xc543ef8b550fca 0x16a412c85a50fc6 0x8c0968b330ad6)) (q (w 0x2ccc2b581ab1836 0x2a743ed8023025a 0x15a415e84bc9667 0xd4c1a68412857b) (w 0x155427a8baa96ab 0x2d3c25f84a10fca 0xd64258830515be 0xfac20e87eb0fc6))) (q (q (w 0x2cf420e89d4969f 0x27563f584f506f2 0x1bf45d5c34f059d 0x9242ae4c1385be) (w 0x15b46098239182f 0x27543f285a50b5a 0xf041f683eb169e 0x4b43f187df167a)) (q (w 0x2e244ba49d58046 0x16943ef8b3d0782 0x2ccc3ec89d50ad6 0x1f6c011812d153a) (w 0x2a761bc8ba693ab 0x300a599c291054d 0x2d3e29985390a1e 0x1c5a5c4c5190b85)))))) (q (q (q (q (q (w 0x1f4c0a1877d037a 0x11cc1f7845f01ba 0x117a0dec259152e 0x6f25cac473172a) (w 0xc2418282c307fe 0x4b44ea838b0b52 0x227c3ec41bd8046 0xe2c18281bd1807)) (q (w 0x117a0dec12d13aa 0x2ce2609c4730286 0xd641f58c1d8aa2 0xffc0de83050586) (w 0x1f8c09689d50716 0x1fac57e84f309ea 0x6f60de855f0962 0x6f41be8c130e2d))) (q (q (w 0xc241618a9707fe 0x300c09689d50716 0x4b44ea838b060a 0x300e23c8b8c837b) (w 0x2324040869106bd 0x304c38b82ab0efa 0x30241688303172a 0xe2c1618a970fa6)) (q (w 0x16b412c89d5025a 0x304e0de8b958046 0x26d63e989b51845 0x157c3f58b3d087a) (w 0x6f42d682590b4a 0x27546098023025a 0x1c5c0a189b49827 0x157c3f58c1306fa)))) (q (q (q (w 0x6f42d682590b4a 0x27aa0dec02313aa 0x16942d6856f169e 0x6f43f289710996) (w 0xe2c1618a970fbe 0x6f601189d5025a 0x4b41c5830908e5 0x27045ca49b593aa)) (q (w 0x10743f587d9136a 0x1f9459e89d5037a 0x4b40de841d11ae 0xa3c35541bd93aa) (w 0x1f4c3be810b080e 0x9643cd87d50fba 0x11443ae84cb0fca 0x1cec239843b0fb2))) (q (q (w 0xc2418283ef01fa 0x6f42b585a90b4a 0x8c09689d50716 0x15ac2d28bd70762) (w 0x3f60de8023025a 0x3f4147c23915f1 0x15ac2d284c50b52 0x4b44ea838b037a)) (q (w 0xc24239841d0046 0xe2c0de856b0b4a 0x8e011812d13aa 0x2df207ec28d1705) (w 0xb94253412d8bf6 0x235e03d8a7a837b 0xd9c1b7809113ad 0x93c2578477065e))))) (q (q (q (q (w 0xf7c5b285a9160a 0x2c1c1728bd907de 0x26d63f3858b0fc2 0xfba4e0c1e10389) (w 0x295247bc2e711ee 0xb3a4eac2c50aee 0x2444dd49d787be 0x19fc18d4a7b8126)) (q (w 0x12fc0c3431b92f6 0xffc4da4b83899a 0x23625cac0230fae 0xd9c1b7837100f6) (w 0x26ec06e832d0efa 0xb945e483c307de 0x1f5c2c587e1160e 0xf7c47848d98046))) (q (q (w 0x9b42d64bd787c6 0x2b4656882ce9827 0x2c364ba8b0d059d 0x1f6c5ca88d90fb1) (w 0x2e741b648d98fce 0x2e5617285fb11ee 0xfba5ceca090831 0x2c1c1728b95018a)) (q (w 0xb1416d8bd8972b 0x30be02f836a985b 0x18e2618c32f09e2 0x32420846398642) (w 0x104619588f10832 0x176a619c2c508b1 0x2dba61ac2090416 0x2f2a46cc7e711b2)))) (q (q (q (w 0x19125b7cc030e0a 0x82c05a8bcb844e 0x82445f88e1054e 0x1f4c3be828512a6) (w 0x14f43ee8ae70fa2 0x1f6435e861f1192 0x23643f587db184e 0x1ad45b786b891c3)) (q (w 0x238647087e48d6b 0x18525b7c30f06d5 0x23842344c3785b6 0x1bb415e48e18fb6) (w 0x65c0e885db0d96 0xaf611b85290a5a 0xaf4365c3711729 0x14f43cd87dd0926))) (q (q (w 0x16c42db86b7139a 0xaf627a86b312ee 0xec41e08ae70fb1 0x16da61cc2390aaa) (w 0x13d43598977159a 0x15a261dc7eb0fc6 0x11a2375c6750dd6 0x1f943ed88e11876)) (q (w 0xb3c19080b891c3 0x1f7c601869b0e0a 0x12e41f64c3b88f2 0x1f4457381190762) (w 0x15ac5fd4ae78efa 0x2fec57387d897f7 0x2b9e23486bd0c3e 0x1ae435889570d11)))))))) (q (q (q (q (q (q (q (w 0x30e4344cb070762 0x2b9c2b580230fae 0x1f6c46c87e911c2 0x1df235cc7db08d2) (w 0x1f5c5b2832d14ce 0xf0454580dd0046 0x132423048e18fb2 0x106c16182c51522)) (q (w 0xcac30a88f115aa 0x37455744c98782 0x1af430f8bc11516 0x11a401187d70fb6) (w 0x23643ed88e10fb6 0x1ae455180230fae 0x1ae65628b948c2b 0x1fa415e86b50fc5))) (q (q (w 0x1fac3f286b112ae 0x1f5a15ec0230fae 0xaf615e80230d72 0x15a235acaef1595) (w 0x1ad43f5467b8cf6 0x74433d46b58fd2 0x14b411b83d5096e 0x13d42db85b10a52)) (q (w 0x1e6c3ee86b50fc6 0x27343f087eb0a7a 0x1ad635989770d6e 0x16dc3e985271821) (w 0x1af44648acd0fa2 0x1fac35a86b312ee 0x8dc1ea86ea8a4f 0x155427a8b1a846f)))) (q (q (q (w 0x309c1e087e30472 0x1fac3f285270fb2 0x1f6c46c8615057a 0xdaa293c6b312ee) (w 0x29ec4dd86b5865e 0x23861e28b0a8f37 0xe1c47b879b0e2d 0x1552533c46b06e2)) (q (w 0x28da548c3b90ada 0x29ec1b5836d0646 0xe1c47b87171376 0x2abe3ef846b06e2) (w 0x8de2db82370b61 0x299c11c8a91155d 0x299e3f487e511c2 0xb3a557cc3707d5))) (q (q (w 0x149c5334ac5871e 0x1f6c01187d7057a 0xc1460442bd91b2 0x16a43ef8a550a4f) (w 0x8c3eb8c3b0b4a 0x1fa446c82bd0ad6 0x1f5c34486b894cf 0x1a2646c87db0046)) (q (w 0xc142ab824907dd 0x1a2452a86b98472 0x15ac2d285a90fbe 0x299c3f488d9057a) (w 0x1a261728af4857b 0x231a533c5890fc2 0x299c39d48c78642 0x185415e8a6787f6))))) (q (q (q (q (w 0xaf63ed80230fae 0x27f230ac34d0a65 0x15440de49fd871a 0x2b2e25f8b05160e) (w 0x13245578bc10fb1 0x132c4f544c98fb6 0x245a566c2cf0726 0x1f6403d877d14ca)) (q (w 0x2a3c1918a3106d6 0x2b341c688f71376 0x1f4426482391522 0x2b2c3ed87df11c2) (w 0x8c3eb88d9057a 0xe3447b87008993 0x1f7c38282cf09da 0x1c0655783c50772))) (q (q (w 0x30aa382c393147d 0x15bc5a74a3f897e 0x1c0256ac5a50b5a 0x2b544dd84cb065e) (w 0x27f455783c511ee 0x1c063ef8aaf0772 0x8dc05d84db04f5 0x11ac1e682f90d2a)) (q (w 0x25dc35884070812 0x185c459895d1332 0x1ec3be8119122e 0xce4518836b0fb2) (w 0x1f445668a8f0646 0x1f7c4708a911376 0x8e429e87d50fba 0x1fa438087e31596)))) (q (q (q (w 0x8c3eb88f70fd6 0xe345488acc8fa3 0x2b2c38082390fa2 0x1fa401187d70fbe) (w 0x1fa446c87db0992 0x69429c44c9857a 0x1f5c380828e834b 0x15ac58285a90046)) (q (w 0xaf446c87e90992 0x2e541dc89fc851f 0xcda264c7df160e 0x1f46161870185b6) (w 0x8c3eb84c91545 0x134e1a684d28fc7 0x290230ac61513d5 0x1f8c46c44d389a6))) (q (q (w 0x235a147c28f057a 0xd2c52542bd9656 0x235e10a85568fc7 0x1fa43f084bf0379) (w 0x137246cc5870b16 0x23643eb43198632 0x2dc45b948d98046 0xdbc0168bd508fa)) (q (w 0xcac20c86ad05ce 0xc460782ce8d5b 0x2e541f784af0612 0x1f8417281bd1746) (w 0x1f7c35684770b16 0x1f64219875d083a 0x1f6c14787eb0846 0x1ab63f380230fae)))))) (q (q (q (q (q (w 0xe341c983b7059d 0x10743ef841111e2 0x1f6c14784230fb2 0x2362208c0230fae) (w 0x1f9c356841108ee 0x3a452244118fd6 0x105c08e89bb0d5b 0x1d7420e83c1135a)) (q (w 0x104401187d70866 0xa3c3f584230fb2 0x61425644118fb6 0x1fae1e38c0c8ebb) (w 0x1f9c2c389b50fd1 0xfbc0628b0691b3 0x29ec4f249b585ca 0x23643eb479b8f36))) (q (q (w 0x145c5d948d98046 0xb45ea49e58592 0x10641b7805d1376 0x1074478832b0786) (w 0x8c3eb82e5051e 0x26ec02e836e91e3 0xb3c018831f12ce 0xc245d189b507de)) (q (w 0x11dc0de84af172a 0x10743ef82e511e2 0x1f5c20888d9051e 0xb745bd48d98046) (w 0x26ee1a882ce91e3 0x23663f388d916f9 0x29ea25cc4b91515 0x1c5c1b686950152)))) (q (q (q (w 0x11b448983710706 0x100425c88b30d62 0x14f43ea87dd0762 0xa3c20f842111b2) (w 0x8c3eb82e50fb6 0x1f6415e836c8153 0xc3c5da440185ca 0xdba25cc3710fb2)) (q (w 0x1f6420084b9057a 0x1b2c23642bd85ca 0x2a415e88b30d62 0x1f643ed80230fae) (w 0x9ac2d340a98fca 0x132405442bd898e 0x2a646c80230fae 0x10062b581ab1835))) (q (q (w 0x2a43f085890fd2 0x1f6c147841111b2 0x299c3f440a98fb2 0x104401187d70802) (w 0x1f6c14787d911b2 0x107459e40a98152 0x2a605488d9051e 0xfaa147c45d0a5d)) (q (w 0x104616d8401878a 0x11ca25cc1430151 0x2a454b84c9824a 0x1b2e3ef80230fae) (w 0x26aa38bc53d1859 0x178c3ecc2db11ee 0x2a5c09286cb089e 0x1f7c01187d70152))))) (q (q (q (q (w 0xd2c09644b98972 0x49423984b908be 0x8c3eb87df152e 0x256c13c412d8152) (w 0xd9c20683ea8d97 0x1f5c54b812505b6 0x10e42f187df0046 0x49423985e38152)) (q (w 0x8c3eb87df152e 0x11ca096c0a9025a 0x1f5c54b812508be 0xb0c25c87df0046) (w 0x2a409687e70716 0x2a5c09284730bc6 0x2a401187d70fbe 0x12e616d83ea825b))) (q (q (w 0x1c5c4b245e38782 0x2a5c09287e708e6 0x4b43ef80230fae 0x1e6c3ec47db8152) (w 0x1f7c54b81250822 0x8c3eb87db0716 0xe2c16187010152 0x1f5c54b81250fb6)) (q (w 0xe2e05487df0046 0x4b41c5843b08e5 0x1f5c0548a97024a 0xb3a011c7df0046) (w 0xa3c23640a987c6 0xe2e0878406825b 0x5523cdc4b10a5d 0xfba018c031018a)))) (q (q (q (w 0x108c3e347d985ce 0x1f6e20e85b48f8f 0xf5c11880af01a5 0x101c0c981d301e2) (w 0xa9c154812b0252 0x1ac4464861312ae 0x18aa069c2830d7a 0x64c0e9834307ae)) (q (w 0x254a0e9c12b0252 0x26221ebc2970866 0xa0c154462b85a2 0x108c4a38c108fbb) (w 0x1f8623c84f08fbf 0x30423f2c28d0b6d 0x177451948d99582 0xfec1318bcc9313))) (q (q (w 0x292e31d81f2948b 0x299e08881150bb1 0x16d2548c25d1665 0x2a5e14882a70466) (w 0x2a8e0fd81ff0ba9 0x2abe14289f71821 0x44e08981170bad 0x2b06227844b059d)) (q (w 0x10945dc4acb88e6 0x9fc12d82a695ab 0x28962298a2495cf 0x58a4d3c3a1134d) (w 0x16b2577c1fb03fe 0xae01581a9035a 0x19120d4c2030fbd 0x3242094b0b8176))))))) (q (q (q (q (q (q (w 0x265c1ae4b1b8832 0x78c0f385c6932f 0x2e423c8b8e9657 0x16762ce85b09667) (w 0x4e259ec1e30a6d 0x27fc5154b4f8216 0xdb25b2c28d13b6 0x105a173c2e70126)) (q (w 0x2fbc2d24b7192ea 0x2dee60f8a4c96e7 0x2df61f5803107dd 0x241a321c64303e9) (w 0xeaa483ca330372 0x27dc1544b8f8692 0x2e56061815893ef 0x106c20c83dd1755))) (q (q (w 0x2eae1e0855c9747 0x30425dac1cb13dd 0x9e24c4c20d1312 0x270427446518ca2) (w 0x1b3c27049c189e2 0x2ee617284ae8d9f 0xdbc1b583031745 0x2f5616f82ce9783)) (q (w 0x27be0be817b13dd 0x11be519845d08dd 0x17142e1835308b1 0x2fee103871897df) (w 0xeba2e7c5cf0a5d 0x25cc0f84c09869e 0x12340de886a981b 0xb941f74c0f8916)))) (q (q (q (w 0x18ee31d81f09837 0xfba60fc2e50959 0x16f45cf4c27860a 0xb0c4928700973f) (w 0x30ae1018c108e03 0xdb261bc37116dd 0x30e61c989eb060a 0x4a261dc4bf0951)) (q (w 0x14ca067c10d019e 0xd34278410d8996 0x8145084c3d89d6 0x20c04687129423) (w 0x1e1403f871e987f 0xdf42974c41987e 0x1b861bc86e09887 0x265e1bc899708d9))) (q (q (w 0x1d92622c205136d 0x311e3f887850212 0x1ffc3c981090ee1 0x312e28784ea9893) (w 0x117a47dc20511f5 0xd72097c473025e 0x2343c04c4d86f2 0x3c36d4c4f9012)) (q (w 0x1e82628c8770026 0x543fc8013001e 0x103c1ee83c898a7 0x3c00986be881f) (w 0x31563c680150f1a 0x3c00980150f49 0xc545934c579022 0x11e42574c5986f6))))) (q (q (q (q (w 0x317623c84a898b7 0x15fe2bf89f508f5 0x27d61bd8387107d 0x317e21184250eed) (w 0x1cca579caf30a5d 0x14e2630c77507f6 0x10943af4c6392e2 0x26541ae4c658fea)) (q (w 0x31a6285853498cf 0x1b162ed86c502ed 0xd721adc31506b5 0xf141f64c6b862a) (w 0xb445c086a698db 0xeec1674b81880a 0x1d9c21988568777 0x15ac2e14c5f98be))) (q (q (w 0x31c631686c698df 0x147a639c9770cad 0x12c4254451f86a6 0x2d5e2af8b5698eb) (w 0x31de16182c508bd 0x1e424e9cc5f13a5 0x147c2e24c5f89ea 0xe94167451f8b86)) (q (w 0x25d422c4c79873e 0xf8c5e1834f12ca 0xcc408f841898f7 0xc0400d803e98fb) (w 0x320616483aa98ff 0x24e04880930d7d 0x16243ca8c6f0f2d 0x12cc2954c838b16)))) (q (q (q (w 0x83c1088c54990b 0xb144b88bf2990f 0x14640cf8c5497e7 0x17520cfc5330a72) (w 0x7416c822f0cf2 0xd7c15582a90332 0x17dc347865f013e 0x31040fa864111a6)) (q (w 0x67c1b889fd0f0a 0x1e3416282ef0982 0x1c4c0bc878b0ef2 0x2ec4506401d8926) (w 0x132c29d419f8a16 0x1624641879703c6 0x2ec628c8a1d0f1e 0x162c3cb89a10f29))) (q (q (w 0x743c04c898b12 0x12b45f681f90efa 0xc0c1d38c890f1e 0x71c0b88bb10612) (w 0x31ec2e3401d8a32 0x152c3224bb18b86 0x9dc0c98231015e 0x178454982a70252)) (q (w 0x1af406988c90c26 0x1094087846b0c3a 0x1e043c4878b0ef2 0x104c1a482ce815f) (w 0x14d2069c3c10ae2 0x1e5c3c78231897e 0x1e1a63dc5870b16 0x34c4b880af815e)))))) (q (q (q (q (w 0x9f41b885bd0ae2 0x2ba069c78d1762 0x34c2e08b3f12ea 0x1dfc3ac8c7b0f2a) (w 0x2ec413e829d03c6 0x14640e3878d06e2 0x34e0878c18815f 0x2bc2dec5191679)) (q (w 0x1e146208c58967b 0x1df427685fb0f22 0x14dc64381dd0e26 0xb3c3c487870696) (w 0xf8c4b289750f1e 0x170c2e38c83083a 0x5c43c680af167a 0x48200ec01d0a32))) (q (q (w 0x13345f040af80ca 0x2cfe26681a4967b 0x170a60cc97108e5 0x15e454f4c598a16) (w 0x2cf463dcc55153f 0x32262c5878e9907 0x1022645c3150f0d 0xe9c1674c8d862a)) (q (w 0x2f6400682ec991f 0xa6c2e2400d8792 0x13962728af69923 0x86a57cc47915f1) (w 0x18c4324817f02be 0x9e401080b70bae 0x193c0f881f304ea 0x6e4152865f11a6)))) (q (q (w 0x7cc02682789927 0x197c026c8d30c9e 0x324e0dc82a51926 0x137a026c1b90099) (w 0xdc45914c958372 0x5ac0e2805b06ae 0x1dfc05c84ed09a2 0x1e4c3c0877d040a)) (q (w 0x173c2da4c978962 0x11cc3c4842306f2 0xc941a487850f0e 0x1df41028c970642) (w 0x1e0414284b10f26 0x108c3c345cf8efe 0x15bc0c18c54992f 0x64cc4790aaa))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(6,73148498570860252624437448),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(14,139104395567134),(17,46),(21,136902553567369),(24,116009685147786),(25,1720455),(38,124825538748690652589318155),(40,827043686533867342118183862342),(60,9334975834338937225364),(73,932325396946477086),(84,1103507267864068296),(87,111610900471954),(92,1094504467595583690),(94,116560246309013),(103,85837127803408787347546131),(105,11621863147636018077725),(106,8296332496021207130562548075782162),(126,940939013525403965817992208413),(134,1121528814205796553),(137,122407096840658888262115334),(145,14631010459),(146,1026944424327389391),(150,4169432588351825379376),(151,76170628652456088264343707),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(187,194621209362531),(191,1324114368224616454),(195,126455112851590),(207,1139543212648267957),(210,1085495067505270953),(212,309514329630138468605683425297),(213,16712106153),(215,70124486732194071539032209),(222,127558852821199),(223,2150183021712667094620374800023562),(224,10994736881380184383498),(226,11544125578),(233,25942769225122153660684405521167855167062856146970),(269,1378164161628233746),(273,133052988022930),(280,1121528814205984944),(283,517249969341432039186687935647780430217282),(284,15705358563),(327,1589832797848731696),(342,1715907196183052336),(350,136905574113449),(352,14794739153262386675778),(364,1468229558448218118),(368,13490110599),(371,114363102011527),(372,127008761307271),(387,1121528813870252208),(395,136904768807138),(396,7343049349592778218679346689310730),(397,2150183031385254387290908018622474),(398,12175328519691929477130),(410,8634067138824709456076),(411,8634058125577939419334),(429,12322906976431257542726),(453,12765561280206010277917),(474,1522279351851835410),(477,1026936727209050259),(491,4612122915974116933661),(512,16309076115),(519,1089992620019769490),(520,133604555956371),(538,2515266406971510306941989988876316),(557,1135030266232520860),(558,3023201),(567,309519165923789313520106602544),(571,16242262243),(573,1117027414004367540),(574,16242229475),(575,123709756711114),(604,14094557385),(605,13577348635934797078569),(606,13282196222757367775272),(612,1026944424864284879),(615,136905573867689),(616,1080992019110232232),(617,5111781311226121239412233716981960),(618,1117024664621220008),(620,1139539913509396685),(626,9187577560623004606667),(639,13577366650333038248013),(642,13429734148749316948012),(643,2515288693821595292415957181939756),(644,7383693401798483610300883088785451),(655,9335151511563211866284),(656,76171219020335037466517712),(657,1135039063399170220),(659,15638012089),(671,1139547611097555113),(672,37783175023967314756722717),(679,15033663639),(685,9187577560622601748679),(690,4237577169922119083631047376055497164277121058),(692,13724918087124272185396),(703,9150688575525389566132),(704,1135041812513849524),(705,1135043461982617785),(706,1135043461982617780),(710,213863065600102),(718,114852565094403134571905113),(719,124523824041332732282282032),(734,1139543210836074669),(742,14351864145614343323654),(743,330794342274256302670892064708705796390942),(744,14499438098204019736582),(745,14647012050793696149510),(746,14315123789751604543522),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(750,3023169),(751,3514655),(752,3547451),(753,133605361311945),(756,3252489),(757,3318025),(759,3350797),(760,3186959),(762,3481873),(763,3514641),(764,3547409),(765,127007553347786),(766,3186967),(770,3449113),(771,3547417),(775,3416349),(776,3514653),(777,3547421),(778,9298244509318241714379),(782,8264555720172089245726),(783,3547423),(784,14499591230488700059682),(785,14647165183078376472610),(786,14794739135668052885538),(787,14499591248083033849922),(788,219910379552870),(789,1445764887162249230),(790,3186983),(793,3350823),(794,3186987),(795,3219755),(796,1085496717980852429),(797,1445681871819456550),(799,3481903),(801,34155991687194967395319822),(802,34458075442046894512341010),(805,3350835),(807,3383611),(808,1364623676401860634),(811,1711498158918041660),(813,3350845),(814,80273610948675),(820,4169432579004432842800),(821,3187043),(822,2028448957264014187361744988487686),(823,215512333041766),(824,14647165200672710262850),(825,222109402808422),(826,14942313105852063088706),(827,15052993570294320398402),(828,3187015),(829,2434178864865468816020628893401122),(831,3187019),(832,3219787),(834,3318091),(836,15503843481),(838,3481935),(839,3514703),(842,282280555201983913344918634514),(844,1085496717980950733),(845,139104530219221),(849,16712106135),(850,2842911),(852,1121528814205984976),(854,14094557319),(855,80273610948709),(858,1058460275534053515),(860,73753441168082623845179577),(861,3219811),(863,80273610948638),(864,1035908187906162790),(866,282281160255261575416230772770),(869,1562782060006162458),(870,34156139382775536758947882),(871,1364650067902414890),(872,2974043),(877,1089951383434608754),(880,4169450606599229603919),(881,1080944184179867760),(884,139104932921525),(885,2434178864865468816033824912195636),(887,702641815480746012),(888,224308426063974),(889,1116972981198831736),(890,1053922586415644778),(891,8929287106547042967691),(892,4169319985712931749905),(893,3449209),(894,623997044324487282064988283088),(895,15503999111),(896,1053962173465305238),(898,132505044336841),(899,1292566082363998234),(903,1288072926217846801),(906,11585118278274758623261),(907,119860660609139),(924,684627416971264024),(941,1085489020191482032),(942,127558852591751),(957,626472622171585122908373622984),(973,1657452763560935472),(974,2951834874649078087697),(976,80273610948666),(978,80273610948672),(979,8412526043962317013138),(981,927821796849270862),(983,981864992377716826),(985,1008886590141939808),(986,1441187618846343197),(987,7822338331537795268742),(989,190767348006926),(991,5132048865549338324706838818947273),(993,133605764063437),(995,37782510941183410327478320),(997,109411771653769707727052827),(999,1135006073687965820),(1000,1053962173532463305),(1004,13892763783),(1005,1711489362825216060),(1006,1441187618846277661),(1007,37782510941179012280967216),(1008,1094503917571096746),(1009,1026942225236975816),(1010,14020088505352482938909),(1013,1094495670428213395),(1103,16309248198),(1104,13429788191944845393964),(1105,7583703057),(1106,9664602161),(1107,12322934001327489499206),(1108,827018908498896205596313862214),(1109,131956831363184),(1110,136355549855856),(1111,113813011112078),(1112,11142049619144025038865),(1113,3383583),(1114,2629919),(1115,9150621011629736509529),(1116,2842945),(1117,157784281153584),(1118,9150666047626010296409),(1119,1288079525166702614),(1120,1288165847500521494),(1121,126454038732824),(1122,94017909022854),(1123,1058459725644046478),(1124,3547457),(1125,1558361475654434842),(1126,157784281120816),(1127,1008859099196284955),(1128,1094503917638443206),(1129,3383599),(1130,1035947767907999771),(1131,134156727894067),(1132,37782916774043986845720624),(1133,3579064711049407283214),(1134,16643842078),(1135,3579064711049407315982),(1136,1990803),(1137,8855473062466563088465),(1138,1080943081916342302),(1139,990912324880752787),(1140,2028448957264014187371642338213922),(1141,3579064711049407315990),(1142,126458870571104),(1143,120960977616923),(1144,1121523315976560841),(1145,74962256293719262832951494),(1146,133605428519114),(1147,13960339591),(1148,128658296479850),(1149,1661890389269217327),(1150,1026937277300465809),(1151,8412670174545636294795),(1152,3023121),(1153,2515288693821595256373964144181282),(1154,9039999100585275711690),(1155,309519165923712734181814820878),(1156,1441214007528063023),(1157,2482463),(1158,8855139778499468304443),(1159,96722109052197495596605496),(1160,16644882490),(1161,1585329197751664657),(1162,15436030016),(1163,1288079525166702606),(1164,11142315338119512449038),(1165,1360145914559447054),(1166,1013423728900579470),(1167,1058470721632542810),(1168,96718677800186443045756969),(1169,74957828291418468139728920),(1170,14027399318),(1171,72846267160992591470190726),(1172,166578092195854),(1173,139104596893867),(1174,2629947),(1175,4611978784842518511658),(1176,995363693812990016),(1177,1139543212648366288),(1178,1445681871819423758),(1179,1771099121151404851214),(1180,2398346971950243561486),(1181,227051231690766),(1182,3121505),(1183,9187564044325960188108),(1184,37782916774041236120223758),(1185,3514721),(1186,2892097),(1187,176478126571600),(1188,3579082725450198777904),(1189,2744623),(1190,24181431293134594952708110),(1191,157786428899408),(1192,3121473),(1193,3579082729848245289008),(1194,707150362641645626),(1195,3383643),(1196,2892123),(1197,2842939),(1198,3416379),(1199,2580767),(1200,3121499),(1201,1134987379708313724),(1202,1139536065151606984),(1203,1139531116141191322),(1204,16980418716),(1205,1414228693312036890),(1206,16980418780),(1207,3023135),(1208,1085492869623087313),(1209,3547439),(1210,1139536064883155144),(1211,3416445),(1212,297135834677144667480610062360),(1213,14315123807345938333762),(1214,16980418748),(1215,139104933011640),(1216,16309330098),(1217,14698070163),(1218,1139543212446843085),(1219,1860030631871299598),(1220,37783101309046965024546833),(1221,3579064711052628901902),(1222,1715924790516842576),(1223,1139547611231699122),(1224,1094504467595583658),(1225,2398346971951317434382),(1226,3383631),(1227,4169401058206027431950),(1228,3416411),(1229,1139547611097473208),(1230,127007553347726),(1231,114363102470286),(1232,139104933011688),(1233,2744607),(1234,1080987619922919581),(1235,1139543210634641553),(1236,111610095067270),(1237,936862535235272838),(1238,990912328639307915),(1239,1134992872366907451),(1240,1035913683047817277),(1241,1089956879381569597),(1242,15503843475),(1243,2398328957551734079502),(1244,262466865186225991416331452422),(1245,1067478470241165512),(1246,16309330130),(1247,596757225119620152176533700742),(1248,129207784521866),(1249,596757225119548087985425981574),(1250,14295416979),(1251,132505111175335),(1252,126454307012635),(1253,4169450593402942357552),(1254,3481969),(1255,1914091971019407408),(1256,133605831188693),(1257,1135030266030686301),(1258,9335174029561080611029),(1259,1103507267192979656),(1260,3383659),(1261,94905289007684416478355482),(1262,1441187618644942865),(1263,2398328957552807952398),(1264,34156139369233948128624654),(1265,109416679050661412314103857),(1266,9335169527061703000269),(1267,101716705247376),(1268,209461327659064),(1269,9298244509318241714380),(1270,1135044011537268948),(1271,17115838850114959986196219847254360074),(1272,11142315338119445266446),(1273,2398346971951317467150),(1274,1080977166776803345),(1275,2398346977998698528794),(1276,2398346977999235399706),(1277,136347495784491),(1278,1085492868750647503),(1279,3121467),(1280,129207784136843),(1281,7342241038884137459786),(1282,129207784038539),(1283,1139543212648317098),(1284,1026942225773822109),(1285,139104597278781),(1286,1139544862318485724),(1287,9335079442422691348680),(1288,34156139369243293977493518),(1289,3481963),(1290,139104060407989),(1291,13355929156954310008879),(1292,3416427),(1293,139102986403949),(1294,1085497268072218825),(1295,2028463814962558657141726528421898),(1296,132506252443855),(1297,1058466323049865370),(1298,1139547609218121885),(1299,131951059542065),(1300,1080943079768596527),(1301,14020088508102268911676),(1302,16712106089),(1303,13893181590),(1304,133605361270938),(1305,13577366650333239574576),(1306,127007486197902),(1307,1026937277166223559),(1308,1026944424931451080),(1309,133605831123122),(1310,702630265642000443),(1311,1121529914053189863),(1312,74962293209726508034818248),(1313,103915929870492),(1314,4464548965583463874585),(1315,8412728728488221696150),(1316,58828167438379),(1317,1445681871819456526),(1318,9298280542513307353300),(1319,106696890622551815101317200),(1320,16711614569),(1321,16710967353),(1322,9187577558973267345608),(1323,34156139261147557071765518),(1324,1085491219147604166),(1325,16309248150),(1326,1139539913039519898),(1327,2951834876848101343246),(1328,1094498968963555482),(1329,11584965138294637936671),(1330,157786428899416),(1331,123615100291544634567647238),(1332,120410617782426),(1333,3394610777814538117142),(1334,2213875024314985824270),(1335,2914918868503522131982),(1336,127007620407462),(1337,1099011915513651410),(1338,1292566082363932698),(1339,1139544860908822701),(1340,1441220604597829661),(1341,932325396946477102),(1342,37782916774058281973399612),(1343,127558852616358),(1344,13356005721448725102666),(1345,104576031414278396255133725),(1346,1288061931101593622),(1347,1121531012893655225),(1348,68916557171886655438127242),(1349,127007687565462),(1350,12765709902292852490266),(1351,114363102093451),(1352,1441220608355999797),(1353,3579082731499056414746),(1354,133605495578834),(1355,14020966716625669070901),(1356,1139539913509298381),(1357,13577312604388663763017),(1358,111225787599529900205940815),(1359,16980582581),(1360,13577312604388730871887),(1361,117269494144196338226946082),(1362,15503868039),(1363,132506655146153),(1364,1585320401054589001),(1365,1585333595798208537),(1366,126455716831366),(1367,4611978784841981575194),(1368,1292583126337929242),(1369,12684976266),(1370,623996742166823858302160109778),(1371,1720499),(1372,120960976511003),(1373,136905506857170),(1374,127558852591785),(1375,133055538405577),(1376,1026944424931295389),(1377,4612172457769041354808),(1378,8412670175645416358033),(1379,15201049472919740883036),(1380,1121530463809020113),(1381,1026944424058880157),(1382,623997044324487280414646984908),(1383,129758143275051),(1384,626472924366164552817562976456),(1385,4612208486017445355549),(1386,29319808829428677921341469),(1387,626471413208890032881827225804),(1388,1085491219147604103),(1389,139104530219189),(1390,72846451646456524242059469),(1391,126457931743432),(1392,1585329197751697487),(1393,13577312604388260962352),(1394,15906644173),(1395,1441187618846318617),(1396,136904701657257),(1397,190771777732688),(1398,29319845736436971480768543),(1399,122105197422654854925770786),(1400,1094500067938238664),(1401,4169432588352093814832),(1402,1622169),(1403,136905574211810),(1404,1099011915513651385),(1405,136905506963637),(1406,37783212016548400826384464),(1407,37783396483989137116569680),(1408,1585329197751664719),(1409,14020088512500382269497),(1410,136905574195431),(1411,15503868111),(1412,1139547611231781084),(1413,34458075581659033186435112),(1414,76473745632148873740386504),(1415,1058456975791521948),(1416,1012672734756945604285477224482),(1417,10470219920),(1418,9298240006267967611082),(1419,76171477315273469722001586),(1420,136905506832565),(1421,120960977551507),(1422,12765561280205473407007),(1423,76171477315282266889027794),(1424,1441218405574606873),(1425,37783101295536166142435376),(1426,1562811199614845007),(1427,3579082725451138416654),(1428,3579082724901046706193),(1429,139102986313901),(1430,1085497266528428203),(1431,3514715),(1432,193528878342224),(1433,76171292834334579537576138),(1434,133597307232307),(1435,9335146996967058677913),(1436,8707921672962785788108),(1437,133056410894537),(1438,16712081577),(1439,1121528812326559913),(1440,1418702609883824188),(1441,4612172457219889520669),(1442,15101173963),(1443,1121529914053157077),(1444,104576695564619044209549341),(1445,1914091971287842864),(1446,616566985867709923647262564412),(1447,1288079523287638030),(1448,16711852213),(1449,282275719461735382393766887430),(1450,130306826453197),(1451,133602609111123),(1452,134156726722611),(1453,127000640020519),(1454,2951834876848101343249),(1455,1121523866068074694),(1456,1878069771875614780),(1457,1094495119531548811),(1458,309519165923766777377276010522),(1459,4169401060405856034890),(1460,1855613346994094172),(1461,238048629981240),(1462,37783211921963461326110746),(1463,114363101986891),(1464,9335079442422691332250),(1465,9298280542513307353309),(1466,309519165923766794971811274812),(1467,1720505),(1468,1228883),(1469,623997044361407791260415721672),(1470,13288923274),(1471,20771479616325677961960456857401491490),(1472,60147454136610015368790030),(1473,1121528814004134022),(1474,157784281153592),(1475,2398346976348290105366),(1476,1139544862318100653),(1477,127008761258150),(1478,136904701657289),(1479,8265082710607321956496),(1480,114859759901061978576658491),(1481,14094377127),(1482,98416425255046),(1483,1622039),(1484,2271899778577775247328590166507564),(1485,2271899778577775247328590166507581),(1486,8412701696994047139994),(1487,1103514964445528253),(1488,13318999609771288756258),(1489,8412701700842472407194),(1490,1878069771875745852),(1491,13577366650333239771216),(1492,1139540462862180509),(1493,133605831172274),(1494,14020088509201847386163),(1495,12765709898993713274909),(1496,9335115476167445512380),(1497,9335169527061367455956),(1498,16616688737389691836617105506075492358),(1499,1062978719844114637),(1500,127008761307302),(1501,1135043461982617789),(1502,12765628834750780817487),(1503,15503868105),(1504,8412701699742960402574),(1505,1139536064882999453),(1506,9335115476166841434269),(1507,235851754471512),(1508,1892487),(1509,34458075464564892649193490),(1510,3579082729848245289016),(1511,132506655015113),(1512,9335119983616638746824),(1513,73450951463264434129682638),(1514,1040456872476901575),(1515,1103511116020621519),(1516,133055538430150),(1517,14610325769466728251436),(1518,132506655146185),(1519,1558361475721682970),(1520,16712007849),(1521,1139543212648186057),(1522,15503794326),(1523,3579082725447916797974),(1524,1094507216374653129),(1525,132506990485703),(1526,132506990485680),(1527,76473561110659443088392348),(1528,16309198998),(1529,76171219020334487710736585),(1530,1139539913106366621),(1531,76171514204273961842016477),(1532,9298280542513911333065),(1533,648580472641036335),(1534,5801442612927300169785577878724622),(1535,16712097973),(1536,16711999657),(1537,1121529913650503881),(1538,139104932921557),(1539,1139539913106604205),(1540,8855446083207178027152),(1541,1441220604597854264),(1542,1950085030084952102),(1543,15369625702),(1544,1441220604597854256),(1545,16712007833),(1546,136905372786914),(1547,1094498968359346327),(1548,1085492869623152852),(1549,15503843478),(1550,606664070201299591987203784908),(1551,127558852665510),(1552,8892393620597372199057),(1553,4612208486566060326968),(1554,616566985867709923647262564411),(1555,15638012054),(1556,1094498968963268755),(1557,11806479192865622056977),(1558,133055538389193),(1559,936862535503929483),(1560,1058470171206344843),(1561,8265136760399987286172),(1562,123616834470152191827386402),(1563,113808983597131),(1564,76171219020321291960393870),(1565,1121528813870399654),(1566,129207784546474),(1567,79170139185167),(1568,113259361722383),(1569,13577312602188029493265),(1570,34154552733070276163715086),(1571,113260167282715),(1572,131951865233435),(1573,1085496717980573866),(1574,12322934001327489499150),(1575,113253993013263),(1576,8929034874177625145458),(1577,1026919682631073850),(1578,98967590600734),(1579,98967590600768),(1580,1139544862318485692),(1581,1094503917571063974),(1582,1094503917638443174),(1583,1053911039865626654),(1584,9150287705671201398812),(1585,8892375604000980631728),(1586,1008892084679827514),(1587,1860030631871332366),(1588,1139543212648366256),(1589,12322906976431257542670),(1590,16308682899),(1591,1139547611231781052),(1592,2957607),(1593,1878131345130750012),(1594,127008760971369),(1595,1135028616763613340),(1596,1026944424327389329),(1597,1139547606466494494),(1598,1058466873409249419),(1599,9740281713278329225225),(1600,8265100726655300206736),(1601,1139547611097038878),(1602,13577348635934797389872),(1603,1085466478122246174),(1604,15435980830),(1605,981843547941068830),(1606,12765628834750780792858),(1607,8892357580805304320145),(1608,1139544860908757149),(1609,155186539809360769894013406616960666820642),(1610,13355929156955920621615),(1611,981853444753825822),(1612,616567590478671127239804117022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2386730,get4 s2386730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2386730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a264dcae918a9 0x326664c8c55098e 0x2ccc0f08aa718a9 0x327623c80b909e2) (w 0x7ac0f481350eb1 0x1e6427985231686 0x328617586be993f 0x1afa651c0670442)) (q (w 0x1574652c2eb078a 0x328e23c80671946 0xef465080c307d9 0xb7c1678a3b0662) (w 0x11e43c68ca3187a 0x312c64f877e9943 0xb3c4e884eb18aa 0x329e23c878d187a))) (q (q (w 0x329c0b58aa70a45 0x1a6c2aa857507ca 0x1e1c19980650772 0x30f416f82cf1942) (w 0x1e341878ca309d6 0x32720b5c2e508f2 0xee434d85550aea 0x187264ec4790592)) (q (w 0x1e041468379040a 0x2b943ac878913a6 0x155c1208243026a 0x1e641a9877d043e) (w 0x28443c042418f26 0x69c0d680a7187e 0x31540c184a90962 0xd4428887930482)))) (q (q (q (w 0x1dfc64e82cf0a1a 0x2814031805b0efa 0x13cc17287850f1a 0x13c40d880b903c2) (w 0x2c7a120c47902d6 0x1e346528c9d17a2 0x18760b580b908f2 0x18c30e42418482)) (q (w 0x5ac27882411462 0x32620b5c2df08f2 0x5ac23c80b903c2 0x187611086be8483) (w 0x1aa42e784a9006a 0x9041a4834b069a 0x157c3c682cf187a 0x15740b5856f0ada))) (q (q (w 0xb8c30e424188f2 0x11e4652855d0482 0x11e457b42418f32 0x2642120c16b0482) (w 0x2ba462a85131256 0x11e42b58557043e 0x13ac27284f085c7 0x5ac17182410386)) (q (w 0x91c2d644e588f2 0x15b416784c51716 0x31540e18c3d09ca 0x9043c6821f15d2) (w 0x91e23c816b05c6 0x28ec3c68c3d17a9 0x326a272c479048e 0x155c2b784e50386))))) (q (q (q (q (w 0x5ac1718241048e 0x1304167416b88f2 0xb0c59942418a1a 0x15bc2b9824109aa) (w 0x315410f85571476 0x1e3403381c30172 0x234423c84af0346 0x61435f424782d6)) (q (w 0x1396257822105c7 0x15722e7c41d0b8d 0x91c272861d878a 0x91c171816b08f2) (w 0x91e0b58479095e 0x68c2898adb18a9 0x13ac0b588d1095e 0x2782171c479048e))) (q (q (w 0x29c3898c41040e 0x12c42728a05065e 0x5ac257817911a2 0x91c27584f309e2) (w 0x16142ab877d08f2 0x135416283090616 0x5ac46884af0346 0x7ac0f381710f26)) (q (w 0x13ac1718c3d0a46 0x327a495c479048e 0x1e1c3bf84e500ca 0x28ec2aa83bd07c2) (w 0x1314167856d13a2 0x5ac468878d1256 0x13c41878c3d09d6 0xb8e1718479048e)))) (q (q (q (w 0x90462a821f1475 0x68c3c682e31896 0x13ac0b588d1095e 0xb3a0b5c479048e) (w 0x9541f74241898a 0xb8e195836a848f 0x13965e1829d0b95 0x1cd2495c30909a9)) (q (w 0x32c111499187f6 0x8ee11d85530197 0xeb616282c90759 0x154e5b98a4d08e6) (w 0x27861f5830515bd 0x1e42508c37108e5 0x246c0f9835d159e 0x1c4c3c28c4106f6))) (q (q (w 0xea4620477d8efa 0xee455b4a4d872e 0x1e525e8ca3b15ef 0x161c3c78c9982d6) (w 0xb0c61c4c9b8b12 0xfac18285ac9873 0x124424685a4993b 0x189c002817e993f)) (q (w 0x12f436386c90c5a 0x13b2650c4850322 0x15ec1674ca38362 0x329e1a884ec994b) (w 0x25222bec57d059d 0xf8c5cf49498506 0x103e064840e973f 0x1e9a63fc18f18fd)))))) (q (q (q (q (q (w 0xe4c08647a7802a 0x1bde24586f69953 0x2c7a5fcc2c717f1 0xacc34a4b1f937a) (w 0x275616689d48d2b 0xc6a375c4890dd5 0x5cc272431b8562 0x2dfe2438b7e89cb)) (q (w 0x2624f7c14d13dd 0x2cda04bc0970016 0xa342a0409988a6 0x1efe16187be8a83) (w 0x155a59bc7f918a5 0x308a629ca3b0b0a 0x157c4028cab852e 0x169420e843b04b2))) (q (q (w 0x162440184730b5a 0xb7c18283030ff6 0x1fb40a181230ebe 0x21141bd8730995b) (w 0x32c618a8b42995f 0x14d2659c48f1671 0x157265ac48d091e 0x2e2c26a4cb78762)) (q (w 0x19c0e244d58952 0x27a65cc4eb09d2 0x2e8425e407d80fa 0x1c8c1be88349743) (w 0x13ac61e85229977 0x4c00a86f2997b 0x102a65fc87b001e 0xc542714cc1862a)))) (q (q (q (w 0x33161ef83ec9987 0x2ebc663c9610b69 0x332e18580469993 0x2e22368c6d109c5) (w 0x27a5c4c5190afe 0x540ad49019202 0x3336245800f0026 0x1602667c01502a9)) (q (w 0x189432c4cd187be 0x334e1f18b7a8cb3 0x155266ac93d15c1 0xf040194cd78782) (w 0x41c08285d899b3 0x336e07085d8820f 0x16b2527ca4f15c1 0x13cc2954cdd8612))) (q (q (w 0x3386072873499bf 0x16d246ec8dd0f1d 0x1e5a5abc40716ae 0x5ac3c84ce38b0e) (w 0x3332673c79519cb 0xca674c26704d6 0x28c2675c58107be 0xa92676c06300ce)) (q (w 0x5439c4935926a 0x1d2c007874b0026 0x29de53b85c499df 0x54009800f0de9) (w 0x125c6214cf190de 0x46430d879d139a 0x33ce040837d122e 0x33d600a800f02ad))))) (q (q (q (q (w 0x54009800f0f55 0x162c3604cf79072 0x33ee2c5884c99f3 0x245c67ec1090ecd) (w 0x162c3fd4cff8272 0x6e436789189a03 0x6e4084876e8d9f 0x185c4ae827504ee)) (q (w 0x15ac2d34d0399fe 0x20d418a88468b4f 0x341e24f835e9a0b 0x33f2684c58b1101) (w 0xc545354cfd8232 0x343604188409a17 0x1eca687c0dd07d9 0x34460098015001e))) (q (q (w 0x2192689c5870ea5 0x4643ac4d158b0e 0x161c42a4d17821e 0x7cc48589169a33) (w 0x347600980169a37 0x1b02688c85b1a21 0x21ac0098015001e 0x314600a8c509a3f)) (q (w 0x34860f9894b06b9 0x346a691c5871005 0x1fc48b4d2580fe 0x34a60dc8d249a4f) (w 0x2782695c305113d 0x12840618159065a 0x274466c889f0ab2 0x28c469582cf07c6)))) (q (q (q (w 0xf0420b8a6914b6 0x29a604683608187 0x7d40f8804f1769 0x34be5ca83ec9a5b) (w 0x148a698c2050551 0x64425e435586aa 0x23441a4d338932 0x34de046813a9a6b)) (q (w 0x34e6101807f136d 0x86c2b4864b0dd9 0x229440b464b845a 0x10a46644d3b9452) (w 0x1b2c2044cc9852e 0x9fc12e8c929a7b 0x19d269fc5870b12 0xa445884d418856))) (q (q (w 0x13fe1bf84fe9623 0x19da376cc350dd9 0x15a26a1c42f0856 0x235a119c2330dda) (w 0xfdc55445698abe 0x235e2178d408ddb 0x15862b085670d89 0x7c40f9802102fd)) (q (w 0x14a417f846c8acf 0x167423345298706 0x10ac1bc8a1e8b3b 0x28cc2948423085e) (w 0x25dc4e689431456 0xaa433086650cce 0xf5423446c589ea 0x17543168566943f))))))) (q (q (q (q (q (q (w 0x350606e81369553 0xa926a2c07b13e5 0x1b7c46489771606 0xab42d94b038dce) (w 0x2c0c29585910b32 0x16464f485b2855b 0x11aa283c3450a0d 0x19f416c49e98846)) (q (w 0xc2581c5d90cfb 0x166c5e34031865a 0x2f1e2da8c230e16 0x2f1c2ca85931799) (w 0x9e455c84e2978f 0xdaa5e6c64f13b2 0x17326a3c091065a 0x188c5ed4d49822a))) (q (q (w 0x352e19084ec97b7 0xc942764d4d8a1a 0x1c1c45f4d4f8a1a 0x35462118c228e0f) (w 0x1a526a9c20d1885 0x157c5b64d5585f2 0xf346aa4b6d8762 0x355e5a389709aab)) (q (w 0x2d5e4bb899916ad 0x356613c895f0279 0x19b26adc38713d1 0xf6c055801f05f2) (w 0x11ac2da83430096 0x4a409c813708d2 0x177c4a187030256 0x9dc32a864f0c22)))) (q (q (q (w 0x12e14681090866 0x2ae08c842317cd 0x1a521a1c4c318d1 0x1a9454143d187a2) (w 0x25d26aec70f0c23 0x22cc09c4d5f97da 0x358e08482769ac3 0x14b2631c4cb18c5)) (q (w 0x10944a44d65870e 0x35a62b585c49acf 0x30264578c0906d5 0x27ca6b5c3710d51) (w 0xd4c1674d6d811a 0x35260888d489adf 0xb3a6b8c4230b69 0x15dc4fe4d738a2e))) (q (q (w 0x35de5388a1c9aeb 0x17126bcc1f903e9 0x2142eb4d7b92ea 0x15c42e24d7d8112) (w 0x14da6c0c2cf1aff 0x242c0f94d838a16 0x108c08c8b569b0b 0x36262118bc69b0f)) (q (w 0x13c450280631781 0x4644b58d869b17 0x363618a8b1c9b0f 0xff26c7c2c10c51) (w 0x13b234fc6270d3e 0x13826c8c1dd03ce 0x6e427a804d0d8a 0x814154865f13b2))))) (q (q (q (q (w 0x146c49f404d850a 0x323a362c5370a72 0x323e362893f8742 0x2e646c9c1b904e9) (w 0xf543758161045a 0x25dc2db85b50682 0x197c33082f90c9e 0xa1415487df0f8e)) (q (w 0x2dc5e54d958846 0x22fa6cbc27904ea 0x5e412b4d9981ba 0x367623c8ada9b37) (w 0x255c13c8acf0811 0x28761d38a1c959f 0x14e26cfc41d0b89 0x14aa6d0c4c1074e))) (q (q (w 0x15e428f4da394a2 0x369612c85ac8a3f 0x16b250eca1d1789 0x245a5e2c26d098a) (w 0x2d45a94da7811a 0x30a61108c2896a7 0x14aa50bc315142d 0x12640fa4495892a)) (q (w 0x6e432889189b53 0x108c5328d268ca3 0x2274211885494cb 0x36b616884ac9b57) (w 0x174e2e986090235 0x182609d890b03ed 0x221a6d7cb570c2d 0x1fc49b4db18b16)))) (q (q (q (w 0x36d645a81389b67 0x19da6dbc20313e5 0x196414c4db98702 0x36ee02d81348cb3) (w 0xb3a6dec07f1271 0x96453c4dbf8672 0x7a40f182309b83 0x36f61018dbc9b87)) (q (w 0x27d438f83790e55 0x3716044811293eb 0x14e25cfcb9f0b51 0x371e1cd84cd0422) (w 0x36b2622c08d1889 0x97c0b14dad82f2 0x344e68987549b93 0x16a267ac01319e9))) (q (q (w 0x352a137c57904de 0x9c40804d4b8a22 0x36408040418082 0x9c628c853681b3) (w 0x17fa6e5c5dd0a55 0x223a6e6c0e30ba2 0x2bba6e7c8950a16 0x21dc6284dd18226)) (q (w 0x80c04189f298a3 0x2d2e5a5861a9ba7 0x1e52571c20515c5 0x11745704dd59912) (w 0x11745504dd795c6 0x814627445d95c2 0xde41478ae09bb3 0x376e18a8a8c851f)))))) (q (q (q (q (q (w 0x377639884230e41 0xeaa147c205051d 0x325c3cc4ddf869e 0x1dc414b8896992f) (w 0x378e2798b4a9bc3 0x1094308c611169d 0x10c421686769bcb 0x37a62198bc69bcf)) (q (w 0x35826f5c61f169d 0x29e26b0c65f0206 0x746414ded916a 0x20cc0878764803b) (w 0x37be0d382129907 0x7ca2f4c5e90bd9 0x361a2f6c2a904e6 0x9e26f8c95d050a))) (q (q (w 0x195415481ef83de 0x12fc2d64df38cce 0x17340cc85d49beb 0x16d41a08b9a8333) (w 0xcbc0344b9b8b62 0x3c00a8d1c9bef 0x329665285a89a3b 0x34a26fcc5770b51)) (q (w 0x4743d54dfb8406 0x27ec4474dfd823e 0x38062c388409bff 0x31ba2ffc5ff01c5) (w 0x1012701c513053a 0x13d441f48b99172 0x2b8444a4e05907a 0x3c00a86ee9c0f)))) (q (q (q (w 0x5437146ef8026 0x23a2704c013001e 0x382e42487ad1042 0x1f04438882b11d1) (w 0x383e20f86769c1b 0x38464488423109d 0x1d82531c1b914c5 0x9b46fa4e13884a)) (q (w 0x385e2fe897a9c2b 0x2c7270cc4251505 0x16c270dc1b90da2 0x77467a4e1d92c2) (w 0x2340fb4e1f834e 0x388e08481389c43 0x1be2712cdeb0d55 0x1c7a37cc3150216))) (q (q (w 0x2d3a713c7851a4e 0x276a714c425129e 0x22743ba87970212 0x246441e4e2b9006) (w 0x6e44454e2d8fe2 0x38945a44e2f8ffe 0x1fc4046877e9c4b 0x2fee5fd87fe9c63)) (q (w 0x32e2639cc730a6d 0x13cc52b4e33891e 0x369c39a4a578362 0x38d63a187450e7a) (w 0x54009800f0f5d 0x38264398e089c6f 0x38e63a183fb1085 0x38ee41d858b1081))))) (q (q (q (q (w 0x200a71bc84b1c6d 0x17e45fe4e3d87f6 0x162c4094bfd8c3e 0x204c2c4881a9c7f) (w 0x390e2c588189c83 0x1c9468e4e459026 0x1d5c1fd889c8e4b 0x38f671e873c9a3b)) (q (w 0x2112723c4330ee9 0x4ea724c7650866 0x10cc3b84e4b80fe 0x391c44e4e4d912e) (w 0x380670088429c8f 0x22f2727c03d01e9 0x11a42358e3906f2 0x20c3904e3988c6))) (q (q (w 0x81c0fa4e519066 0x394642887211ca2 0x394e42185891075 0x39564228e050b6d) (w 0x395e09c86a51919 0x263a72cca8f0de5 0x142c65c4e5b8f4e 0x4dc0468c469cbb)) (q (w 0x16244354e5f8276 0x129625283f09cc3 0x215a257c3e9095d 0x4d2731c8050232) (w 0xd3c22b4e658206 0x1c8408c87189ccf 0x39a609d813700fe 0x39ae07380e902b5)))) (q (q (q (w 0x39b62c385891109 0x1cba715ce2b111d 0x39c63968e6f8b0e 0x1cb2739c11f0829) (w 0x20ca73ac84106f6 0xd7c73bc7f11c4e 0x227402587749cf3 0x200c41787c910f2)) (q (w 0x1ffc48b88508097 0x265e04689969cf7 0x39f640281b91121 0x108c7238c7d10a9) (w 0x17ea73fc89d083a 0x24ac5838b3b0062 0xb9460781bd11e6 0x2262018c4d50926))) (q (q (w 0x3882479ce6d1b62 0xde446d492b8372 0x161c44a48db811a 0x38862c588829b63) (w 0x319e358837b18cd 0x333a740c58b1111 0x3562667c013001e 0x4644194e8381ba)) (q (w 0x4ec09b808d1c62 0x3a1e16f8b969d0b 0x11ea632cc650fe5 0x2f24379447b998a) (w 0x3a2e16883ea9d13 0x3a36297849706bd 0x3a3e3af810b0fe5 0x1d52748c13919fe)))))))) (q (q (q (q (q (q (q (w 0x4743794e938b0e 0x185c4ae89da9d2b 0x265468381f49d2f 0x3a6637386dd12e6) (w 0x1d5274dc2071886 0xd40c348c39186 0x270619589c0806b 0x3a7654288bf0ecd)) (q (w 0x12a274fc3df160d 0x13c20d3c183034e 0x24a40f94ea182ae 0x1bbe3b586ee9253) (w 0x35963978d651129 0x2222751ca2b10a1 0x3a9e44e8ea58b12 0x2152069c0d30e29))) (q (q (w 0x1cb238ac84d0b12 0x6b46654d0d9a1a 0x7ae0f583549997 0x2fca061c48d0185) (w 0xb2c56e4355858e 0x2b5e2248ad695bb 0x2e225d0c4851741 0x121c5cc4b8982e2)) (q (w 0x54e0a985609733 0x318a2b0c48717b5 0x121c2834bdb858a 0x26fe65a89be8a0f) (w 0x1b125f9c15d1a7d 0x5cc64746c582e6 0x2b5e2b88ad698c7 0x318a0a9c48902a5)))) (q (q (q (w 0xdec1ae4c63841e 0x32061628c80991f 0x4e20f0c1e119e9 0x43c3bb4d3f9d2e) (w 0x1dcc03f8b4e8eef 0x3a5e3ca872d10a6 0x1e5a754c37d120d 0x11a2025c8650096)) (q (w 0xb445cb4eab8846 0x12dc25a88e8972f 0x3ab60d8827891d3 0xe2a578caf115bd) (w 0x193c4ab827716b2 0x1e7424f81f496b3 0x306c0d180309d5f 0x3aa2018c1bd1772))) (q (q (w 0xa346b14ea9840e 0x3ace03f89289d63 0x2b7a5dfcbbf059d 0x187c6cc4eb58762) (w 0x3ae64e88b1e9d6f 0x1914317800102fd 0x3252000c1510c42 0x62c0008483090e)) (q (w 0x9e40fb81d10452 0x60dc891914c6 0x186c4ae8a190c7e 0x1e420a8c1190c2e) (w 0x2564646418b9236 0x120e087842515c2 0x246e68b8cfd0f0d 0x256644080011099))))) (q (q (q (q (w 0x3aee04681511b4d 0x260a65ec1571979 0x1624360498381ce 0x29c03681489d7b) (w 0x7c46ec81f69d7f 0x187c09b88dc9bb3 0x22da760c4690d7a 0x47c20b4ec38b12)) (q (w 0x1074426876d0782 0x81452287c707ae 0x204c441874d050a 0x3b1648885891112) (w 0x3af2763c3e30ab1 0x23cc01188e11d8a 0x2c6a75ec4631d86 0xa144004ec58656))) (q (q (w 0x1f1c52d884c9d93 0x24442c480e51112 0x23cc0118915040a 0x47c5ce4ecb9d7a) (w 0x3b2e76588aa9d9b 0x164c1428d511099 0x3a9448885890b36 0x3941f683c1122a)) (q (w 0x164e75e88f31d96 0x16241428d891099 0xde41ad4d519222 0x24546a88ea49d7b) (w 0x25d41ca83689aa3 0xcb420d841907d2 0x98c69c4ecb8122 0x16243a687270f1e)))) (q (q (q (w 0x23449d859e9d9f 0xb3a2cfc20506f2 0xaa249dc2db12ce 0x22d4484463b8c76) (w 0x1d344268263117e 0x259e488858911ba 0x1e3c765859f1075 0x259c767858910d6)) (q (w 0x3740118593122a 0x2324484459f81ca 0x17641c18e0e9d9f 0xfec06f846d08d2) (w 0x199c4a1846d06fe 0x213413180e11212 0x21a445b874d0f1e 0x259c2c487b9104e))) (q (q (w 0x259e024802308c6 0x238a35ac0910d69 0x16647674e0f827e 0x814236812d0d7a) (w 0x1db4768ce0f1d9f 0x3b4e011820515aa 0x22045978df30ca1 0x383c35a84071362)) (q (w 0x1fec1b8846511c6 0x166c47d852e91c7 0x20ea47dc2050b2e 0xec447d837911c6) (w 0x213408c8ed307da 0x259c2c487fb0f1e 0x167c0118915040a 0x111c4d8895291c7)))))) (q (q (q (q (q (w 0x265c41d4e0f883a 0x383c20c830f065a 0xde447d4ed3840a 0xfbc1db893b1076) (w 0x21ac3c78ed307da 0x167c47189150b12 0x39b22cfc0230b26 0x167c2c486c111c2)) (q (w 0x1db476889668b3f 0x1fec102884d15aa 0x238e01189150b12 0x383c20983c11cd9) (w 0x1624032820511c6 0x164c011859f122a 0xde4547883a8b27 0x16242c988fb06e2))) (q (q (w 0x164e2cf89150046 0x238e06080c907d9 0x164c2cf85890d82 0x101c1e7831a8b27) (w 0x164c455431b8812 0x4645bc8a928b27 0x1d344d88a448b3f 0x105c072841d088e)) (q (w 0x1752455c3c114b6 0x9fc00f808f0be2 0x2b84106820b0412 0xaac15388bf122e) (w 0x255c464861f0d62 0x23e08c84070d56 0x17c615585990a5d 0x202a48ac3b90ab1)))) (q (q (q (w 0x111c20b49679c26 0x202c660880895ab 0xa0c5224e0f902a 0xe1c35a872e9c27) (w 0x2b84235884306e2 0x199c44789431cfe 0x20bc44e8c11009a 0x9e273fc20510f2)) (q (w 0x193c35a8ed19bfe 0xde432f872f1086 0x25241548371070e 0x8141418425021e) (w 0x2532769c8030fd2 0x3a6c4a6c4970932 0x127460686aa9dab 0xda41878e1b0812))) (q (q (w 0x10745e182db072a 0x1b409f80d7026a 0x34a468d872f00f6 0x223c6ff869b15b6) (w 0x814443887b0472 0x4440d88950fd2 0x3036401811911e6 0x273427684f31ac9)) (q (w 0x349c692861b0362 0x1a347464d658e5e 0x369c046861b139a 0x2f0c6c04e1b86f2) (w 0x359404888af118e 0x23cc43d8c0d065e 0x386c4218ed30eea 0x206c10288031cfe))))) (q (q (q (q (w 0x303644a88870fd2 0x6c46ff806d1bed 0x349c13c807b0e5e 0x197c459864f122e) (w 0x210c606827d0552 0x1dd43cb81191c36 0x200c10288551da6 0x221c40d88950fd2)) (q (w 0x2346904c0d8b26 0x210c6ff879706f2 0x28c4187832d0662 0x1fa410288f3181a) (w 0x30362c9881b112a 0x1bcc6b2c8e111e5 0x2b1a606c593181a 0x101c16789570646))) (q (q (w 0xfbc1d883b905b6 0x30dc5f34ac787da 0x21ec56380dd14d6 0x215440187970232) (w 0xa0413f88e8958f 0x23a64e682a90a5e 0x255c5efcbdf07d9 0x2b845f386b101ba)) (q (w 0x23a430d4d8186f2 0x1d52474c8b30cbe 0x36044214df7827e 0x23cc02e8797158e) (w 0x2254606810310aa 0x22bc5624d818b26 0x386c3978843151e 0x1fa46ff82051a4a)))) (q (q (q (w 0x174032888710f6 0x8e434d87971006 0x3604211889d11e6 0x225440d8c0d10aa) (w 0x343c4604ac58b26 0xdc416788e90772 0x13b454788af0a22 0x21ec43c882f0f92)) (q (w 0x200c031805d00ca 0xde44748da69183 0x1f2410288c11086 0x21544018879105e) (w 0x23cc56287e90f2e 0x107c2108423113a 0x303444388551b02 0x23062c988951036))) (q (q (w 0xf044598d0f1509 0x81415488f30cbe 0x1fa43ba8283112a 0x200c460811f0f2e) (w 0x230660685931036 0x164c46088e30de5 0x19c6174593981a 0x23a609f87529183)) (q (w 0x2462562c5891099 0x1dec1674c0d8406 0x30be1428bc68ef7 0x1f443bd4d818846) (w 0x237475d883b13fa 0x222434d888110d6 0x24442c488131b02 0x14f42c980230fa3))))))) (q (q (q (q (q (q (w 0x1af270dc23911e6 0x39fe234859f1d6e 0xfac746c9270ef5 0x2fd472e855117c6) (w 0x1094506876d0ae2 0x3a3275bc86b083a 0xfb41f783b917d6 0x3adc73f88b701ca)) (q (w 0x3604444850b11ba 0x24442c4881310d6 0x164c70d88f308c6 0x1d3c6068710916f) (w 0x5645038c52981b 0x386e0ad815702d2 0xb0c165834d1481 0x2b1219bc33706ce))) (q (q (w 0x77c72e48b7916e 0x16fc6af4e7f940e 0x3a361bd87189abf 0x22dc47983c1082d) (w 0x204c61788889d6f 0x3042769c9110b12 0x10747694ed783f2 0x22ac4094eb79d6e)) (q (w 0x22dc4798eb70b12 0x3ade4fe83669157 0x3b4e40e84330ec1 0x164a76cc23d053d) (w 0x8c11c853d0fa2 0x15723e8c8f3158a 0x3b02064c0c70192 0xfb406e80e51d86)))) (q (q (q (w 0x5640328413083a 0x40c23183c11756 0x23cc11c87d10192 0x2a5423040c99156) (w 0x142c28683c10826 0x194031811f09da 0x164c45584631c36 0x238c45b88f30192)) (q (w 0xe6c35a40659156 0x1f4628584ec8193 0x111c1988239163d 0x115a455c4170836) (w 0xe6c6a348b793a2 0x227419787d091c7 0x24a46ca888f0362 0x149403f82031a52))) (q (q (w 0x1e5c08c8879105e 0xb3c34d889c8fa3 0x8e419182db0846 0x3241b5836d158e) (w 0x1f44397839b0122 0x200c42a853d10f6 0x80c1bd8eae8fa3 0x8a45854a95811a)) (q (w 0x298c20581d103fe 0x37fc18a891904f2 0x200c08c8879111e 0x29ba114c7e9011a) (w 0x6c424f84ed061e 0x2b1e04681f303ea 0x7e44d38bed15e1 0x37c444e8dcf158e))))) (q (q (q (q (w 0x2a54397822909ae 0x186c4ae89990c7e 0x1f444218da70c2e 0x149442a88030232) (w 0x1e5c443887b0b26 0x1943f486f31036 0x29ba114c8f30a7a 0x18243ba849f0212)) (q (w 0x210c530808d1156 0xcb406e82391bfe 0x28c452d830f0662 0x200c44387e90782) (w 0x1bcc3cb88f30452 0x296a114cd6500ca 0x96461147d181ce 0x122c0b98e328fd3))) (q (q (w 0x24562b889149157 0x2952530c06106d9 0x35c09a4a958ada 0x2bc65f88124958f) (w 0xfb230ec2210c39 0x104a1ddca2f0776 0x123430a4b0b864e 0x4d40a344d389a6)) (q (w 0x12342478532826b 0x2f605e82569a8f 0x35961968a8f0831 0x26d45be815b1771) (w 0x2c2c19a49b585ca 0x1d9475887f09617 0x91c2564b7d8f0a 0x1304719c2df1b9f)))) (q (q (q (w 0xcd419884129d5f 0x3b0e1dc8b069d83 0xf044de85e3059d 0x103620683689db7) (w 0x274458f87e31629 0x334e6698a549dbb 0x1fca754c0831d51 0xcd25b2c84f16ca)) (q (w 0x32f276fc2c9077a 0x28aa65ec15b02ce 0x2f5444f4ee1852e 0x9642af8c2297ab) (w 0xfaa771c5ad0b4a 0x351c566440d881a 0x1ffc77088049dcb 0x2b7a770c75f0ffa))) (q (q (w 0x3ba65a38ee78772 0xf741f18b0714a9 0xc0c1f54eeb993e 0x3bbe43982ce9ddb) (w 0x35a778ca391dbd 0x81433440bf817e 0x3bce2858b3881af 0x22444228c8d10ad)) (q (w 0x1dde3bb88569deb 0x101c751cea3109d 0x3bde4bb89991dea 0x122434b81930c49) (w 0xed46088a970392 0xed615385b5079e 0xb6017802d07dd 0x22cc4278da71079)))))) (q (q (q (q (q (w 0xaa4557865f0372 0x189627a8cb0805f 0x202c40a8809103a 0x1e4a34bc8170ec2) (w 0x1e143c887590c4a 0x2ec1da46258f0e 0x3be608c84069963 0x1c5477dc8bf0d4a)) (q (w 0xfac06e83b111ba 0xc1461384cb0982 0x11c46a385211582 0xec477d4efd883a) (w 0xa145224eff81ba 0x3c0e6408e669e03 0x1e043cb8f010e69 0x34a438f4f018f12))) (q (q (w 0x34a63c2883d1066 0x89c782c0b30c89 0x22fc13b81930412 0x187c2f08c11054e) (w 0xa1472a870d1192 0x20fc41988090232 0x28aa783c785106e 0x1e241428b1d12c2)) (q (w 0x2184423885f1a0a 0x20445604f09901a 0x345c69e46978d2e 0xa3469e4f0b862a) (w 0x3c3e18a8f0d821e 0x1f1c40b837908dd 0xf3c27e867a88df 0x16dc0c987c110e2)))) (q (q (q (w 0x2a5c6058a2b1ae2 0x13d43e543cf850a 0x11bc1e788171456 0x23246468315080a) (w 0x1ac44ec89570d7a 0xf3e23486b312ee 0x11be40582851d45 0x214423783791319)) (q (w 0x263678388448f8f 0xf3c58e8d810f01 0x11a43588957062a 0x9e405a83b49d47) (w 0x46445f8ef9050a 0x3a8c3c887bd102a 0x187c2f0895712ee 0x1af435886b31192))) (q (q (w 0x1e4a1dac7c708d2 0x32326c6c8511b1a 0x27644ab83150f96 0x3b844b08b488f97) (w 0x258640287fd0ebe 0x11e41a989d108bd 0x23e44474b4997a6 0x6e41428dd291f3)) (q (w 0x3a8e427880b0e42 0x308c32f855f16b1 0x3322770c28d1816 0x3941f683b10b2a) (w 0x3c1e42182630e86 0x157c25f8eb51991 0x96478385a90b5a 0x1d9464188091dc2))))) (q (q (q (q (w 0x3ad642288330f0a 0x36ba770c1b91e15 0x2346818da7042a 0xa1468b8ee10f22) (w 0x31dc75a8d038046 0x3b840114daf883a 0x20543b0828d1dc3 0x107463b8eb51b5e)) (q (w 0x276c4af8cfe9b5f 0x1d9c0118cfd011a 0x3ad46d78787109e 0x3b826d7c41d18ee) (w 0x207420e8891135e 0x107475a8daf10ae 0x99c6664daf98ee 0x13342a881dd0b52))) (q (q (w 0x290427484ed0a6e 0xb2c572834b15ba 0x2b7c1ee845f08e2 0x36be63b8daf1692) (w 0x34f46e981190e25 0x3ad60dc8315050a 0x1e0448b86a51639 0xba75ac3151d6a)) (q (w 0x1ca408c82850406 0x310475a8791102a 0x22d4615402f9d46 0x50c38f80231c4e) (w 0x389e42288331012 0x432659c48b1965 0x198446e89770cae 0x3a8e14287131856)))) (q (q (q (w 0x257475ac96b16ad 0x3a8c08c8da70c2e 0x139c0344ea3850a 0x9445f587a50aba) (w 0xec41f683eb0066 0x266458e8ef9061e 0x3a8c3c08da70c2e 0x2faa273c8e117d2)) (q (w 0x19841f789770cae 0xa146de8c2b01ba 0x139c3c3880b0e42 0x25c420e8023012e) (w 0x2b0409981430896 0x2c5a04bc44f1966 0x84c128816d17c2 0x27845f589bf0a1e))) (q (q (w 0xec41f683eb0066 0x1c3c30b89991df2 0x215c3cc87310232 0x2fa420e8e27012e) (w 0x50c2258971025e 0x113c77e8cb31582 0x36046ca40979b5e 0xb0c1628456825f)) (q (w 0x138c59a84048267 0x193c18a81b91b26 0x4ba273c9d912ae 0x1224273885f1052) (w 0x197c33089770b6a 0x4be142853d1822 0xdec0418c6708d5 0x195e2b78b0489cf))))))))) (q (q (q (q (q (q (q (q (w 0x14dc29981dd1bdd 0x1f8c22b835309da 0x26fe6a3813307ba 0x202438f82031a51) (w 0xbe20e8023005e 0x2c5e41a8bc71085 0x36043cb4b35850a 0x37c430b4c678f12)) (q (w 0x2c5c75d8da710be 0x8c142853d18ce 0x10746a386fd162f 0x2d1c58b4c678926) (w 0x124c633834f08ae 0x33da58bc097083a 0x83c5ff8023025e 0x14dc52081f90422))) (q (q (w 0x115c165834f06a6 0x107458b823913a2 0xbc04b81330a4a 0x187c6f98916805f) (w 0x46477c86ab165e 0x8c0dc8d6c825f 0xd4c29b8b1783f2 0x8e44e88457069e)) (q (w 0x20cc5e38855184a 0xbc4238787109e 0xbe04b841d050a 0x187c633cda70045) (w 0x34a66468cb38d56 0x1e0440a8d6d8232 0x1074017880b1012 0x11e41a988b6805f)))) (q (q (q (w 0x31cc35948b797a6 0xdec3ef846b03f2 0xa143c487850e26 0x17844b5855898e7) (w 0x115c38683dd07c6 0x107427983530b6e 0x19843278eb492d7 0x7e46088d818cbe)) (q (w 0x31cc08c896b0a6e 0x31ce142841d1e06 0x31526d7c13f1e01 0x14e429b84cd0a1e) (w 0x16a412c8c0a9bdf 0x1af41f188c91c4f 0xdc41a7846b08ae 0x36bc5ff8c871bde))) (q (q (w 0x31cc22d841d0f12 0x197c4598da698e7 0x7e46088daf8046 0x3a8e1ee8ade9bdf) (w 0x14dc1a78eb588ae 0x25c0998e531bde 0x20dc40f8d949dc3 0x7e46f78023106a)) (q (w 0x24b46054d958a4a 0x16a410a825904ee 0x115c1ee83e30ab2 0x163c6ca8537069e) (w 0x31cc08c896b1dc2 0x25c01788b70a7a 0x253c387492d850a 0x266477c496b86f6))))) (q (q (q (q (w 0x369c56f86170762 0x4cc20e8c738046 0x25c01788b71012 0x2b7a496c92d0f02) (w 0x22dc0998f03137e 0x38da4dfc097005e 0x1d6a6cac211041e 0x365475a875b869e)) (q (w 0x2f1c42a89bf17fe 0x24b4423880b050a 0xbc45b8133083a 0x1b2c77c402f812e) (w 0x11d475c46cb8232 0x1bf45a38e66925b 0x32343528da6937f 0xd3c1a98a408d4b))) (q (q (w 0xd2c6c8875a9bdf 0x4646598ef49ccf 0x1074422879910ae 0x32cc45b8c729967) (w 0x211404b8133083a 0xbe01788570f32 0x25e40482851ca9 0xec44dec9bd177d)) (q (w 0x112c227828516ea 0x18943c987810f22 0x2efe017841d0f0a 0x19141f182250b09) (w 0x85405d83b10ab2 0x9e413b8ef9036a 0x23242f089571242 0x25c142870d0e06)))) (q (q (q (w 0x20fc41e88091086 0x46429e841d106e 0x161620e8d02836b 0x4f4490c08d0045) (w 0x2b0416f83ef01ba 0x8542af85570916 0x178438182770b6a 0x3bdc35589570c2e)) (q (w 0x113c4de83b11df2 0x107414285850896 0x8a09ec119005e 0x32343538a13142e) (w 0x4f440b881509ea 0x10745df8119036a 0x15a42da413d805e 0xa1472041b584ee))) (q (q (w 0x255c2f08703036a 0x237408c8ef90d56 0x8e44e88b1f0762 0x8a09ec41d027a) (w 0x15a667e876716ca 0x3943a282631815 0x15a456082df07de 0x23242c4884d0f0e)) (q (w 0x202c23788550e1a 0x107409e884b10a2 0xb441ad413d805e 0xec438183eb132a) (w 0x15a61bc8b751456 0x1e5c27a837915fd 0x381a2c2c7910f26 0x16146f88bc70d66)))))) (q (q (q (q (q (w 0xa1459a8f09076a 0xed22c2c41d0a7a 0x20541bc84f515fe 0x202440688171036) (w 0xed629e841d0b0a 0x1c244e685971539 0x11bc42a884f0f8e 0xed4423883310a2)) (q (w 0x4f6017841d027a 0xed61d8830f14f9 0x232466485951815 0xec41c586ab1936) (w 0x2d2456f876d1026 0x4f42c4841d18ee 0x2ccc27983b48717 0xa145e98ab5076b))) (q (q (w 0x107443988171106 0x2f4c1da89bc8b0b 0x36641f643b5883a 0x255c20387098762) (w 0x1f1e38687030c3e 0x1ee441388690aca 0x4646c088130232 0x21ac56082ef1936)) (q (w 0x113c2c2841d076a 0x4f42c4838b0896 0x94c62943b5805e 0x148c5c583ef02e2) (w 0x16165e9847905be 0xa1440888131582 0x16241c5844f076a 0x1c1a1c5c02f027a)))) (q (q (q (w 0xfb42ac80dd042a 0x64c78243b58232 0x1c1e6058c11117e 0x187c2f08277045a) (w 0xed41d88ef90d56 0x360443c853d0abe 0xed620e82850232 0x1c3438185e1159d)) (q (w 0x13cc28083b50b6a 0xed608c8285083a 0x4641da87c70b6d 0x225440d82850f2e) (w 0x4f4017841d0716 0x16246a8885c8717 0x37c43598ae0876b 0x210c44a881b0f2e))) (q (q (w 0xe2c45b83b510ca 0xe2e09e802f083a 0x8c0f380a71ca1 0xc244b9833300c2) (w 0x148c468870d0616 0x7ac16f81790b6e 0x2c545c584f306a6 0x16244268bd31dba)) (q (w 0x212c20e8285123e 0x4f41c5880b10aa 0x9042d2413d805e 0x7ae225844f193e) (w 0x1c1a120c2051821 0x2df413c822b039a 0x184c2f081290256 0x25c3b2870d0c3e))))) (q (q (q (q (w 0xa1468b8625106e 0x1a5c1428d811a06 0x107463b8b491a2e 0x129a0e6c02f0a7a) (w 0x26f426282df0aa2 0x8ae22781eb1582 0x4f464f81cd0896 0xc2e17f8ba0839b)) (q (w 0x9da199c04d0045 0x178477b82791962 0x24f457086bd0d66 0xddc34a438b95c2) (w 0x250c202846b076b 0x140632f866712ae 0x304454b81930cf5 0xf3c1ea85011816))) (q (q (w 0x16d427d84fd062a 0xdcc1da43d58b6e 0x250c202846b079a 0xf54381870b12ae) (w 0xc2a1dac315079e 0x28cc2338a9d032e 0x1f2c1bc86b10dba 0x205c40a880d09ea)) (q (w 0xa2414587a31012 0x2cc13b4197850a 0x185c45f83b50bc2 0x363408c8df10d56) (w 0x14f43e088710f26 0xe2a185c569102e 0x20543c881191b02 0xc2c29e87bd1116)))) (q (q (q (w 0x65c784898d0617 0x107424981cd116e 0x4f42c7802f0a7a 0x7362a88b14832f) (w 0xec42af8cc71df1 0x31dc3128adf14aa 0x32da1c5cc9f083a 0x255c13b8ef9042a)) (q (w 0x1c3438181190bc2 0x6d204bc0970f0a 0x1aac4ab85e10e06 0x1e4c6c68119036b) (w 0xfb460b8c9c876b 0xed65ba83b4879f 0x1e4408c81b51df1 0x25c1e783b1076a))) (q (q (w 0x107411c838b1582 0x4f464f8197005e 0x255c3848ef8812f 0x16d438687030c3e) (w 0x360471381b58abe 0x107440487850232 0x2db452a438b827a 0x107463b8d1715be)) (q (w 0x354c38943b5993e 0x273408c81430f26 0x389c25886651b02 0x1fa464e43d58b4a) (w 0x10141878b1488cf 0x255c23383b10aa2 0xf542af85b50e06 0xf5664f8ac1083a))))))) (q (q (q (q (q (q (w 0x119e6138eff13c1 0x1e0423381b50b49 0xe2c1da8ac107aa 0x65c017841d012e) (w 0x323204bc13d193e 0x3bea0dac4f51c3a 0x30741f6838b81ba 0x255c5b443b58f02)) (q (w 0x2ddc1d88407076a 0x16b42af81b5102a 0x113c56084670b4a 0x205c3c087610232) (w 0x25c142828d1012 0x4f4017841d193e 0x4fc3a14097832e 0x11a46ad80ef0e3e))) (q (q (w 0x185c3598c0b117e 0xa1408c8df11b02 0x20d441f88090f0a 0xc2c78441b5883a) (w 0x73456f428d8b1e 0x4cc1f184570696 0x25c22d81b5051a 0x1074017813d032e)) (q (w 0xa3664f8a54839b 0x4cc0cb813d039a 0x2b820e6c02f012e 0x2c9477c430b9286) (w 0x4cc56f841d0762 0x1e04406802f102e 0x116c0da81cd050a 0x25e0178197012e)))) (q (q (q (w 0x185c0cbc95d1b0d 0x73662f8792836b 0x30441dac2050045 0xf8c2ad83ea87ab) (w 0x23241ea446787ba 0x2d2423783d58e1a 0x8ac4058851083a 0x212c09e802f08ce)) (q (w 0x3354237422b812e 0x10741158847116e 0x25c01788511066 0x157c1ea85b48457) (w 0x214420e8c77051a 0x8ac4058285005e 0x261a09ec13d012e 0x2c8c1eac65f092e))) (q (q (w 0x204106837d1822 0x4f40a187870e42 0x202c01788511066 0x4f604b822b109a) (w 0x82c1048ca31b2d 0x25dc6088c0b08de 0x1af435988c90bc2 0xa14428884908d6)) (q (w 0x1f8c22b83531016 0x14f420e8adf07ba 0xde4099822b1096 0x2144419813d108e) (w 0x8a04bc02f012e 0x224418a8d3d1cfa 0x10745a48777135e 0x4f604b884510ae))))) (q (q (q (q (w 0xfbc06e8efb0f31 0x2b044de82df0762 0x107409e844b089e 0x4f604b885710fe) (w 0xc543cc8aeb1639 0x219c42283791122 0x107409e88b710ae 0xbc04b8897103a)) (q (w 0x8ae0978022827b 0x26bc56f83b10f32 0x207442b841d18ee 0x33ca233c097027a) (w 0x1e640a18731041a 0x207442b884508ce 0x4f4444802f112e 0x2bb43cc4467812e))) (q (q (w 0x219c56f83790762 0x215c20e84670266 0xbc04b8897108a 0x714276402f827a) (w 0x4f65de8790812f 0x119e419837910a1 0x2a02237c1b11a49 0x369c3c44497862a)) (q (w 0x6e44fc44fb908e 0x20f427ec28304c6 0x210c64187650e86 0x16243ba45019012) (w 0x8a2b4c9b10506 0x323444745018a02 0x18fc4ac858910aa 0x186c4ae89991432)))) (q (q (q (w 0x8c0468cff0c2e 0x189672988dd19fa 0x259429e841d1d5e 0x19ee017845112d2) (w 0x1a5e4198efb0f09 0x1e4c46482831a61 0x3bec35587590f02 0x3112383cd17080e)) (q (w 0x202c3c3885104c6 0x8c38388550e8a 0xec41f780dd0d2e 0x1c52383c9bd05be) (w 0x237467e88f91a52 0x1c1e38387099ca6 0x1c1c38482df15e9 0x1124226841d0cf6))) (q (q (w 0xbc228896912ca 0x43c1418d3c8cf7 0x217c3b48d050372 0x1c2647d8ece8e0f) (w 0x20543b08483102d 0xfb41d8812e8907 0xa0c28080e50046 0x140640487650f0a)) (q (w 0x1c1e40687070045 0xa9c71a80f10251 0x232430f86130506 0x101c54986ab18c2) (w 0xd3c29940f19a2e 0x156422c84a10b72 0xfac12889150aba 0x3aec40a461387da)))))) (q (q (q (q (q (w 0x184c1d880f10f02 0x1c1c249853d0046 0x321a078c41d0a02 0x369c250877d15b6) (w 0x187c346853303f2 0xd3c1a9875b12e6 0x101c22c86ab0d4e 0x8c1f783b107ba)) (q (w 0x345c07880e50c26 0x3c620e85010e0e 0x269c22c83dd0c25 0x33f44b58721162e) (w 0x211c42787870506 0x3c4419880b0ece 0x14f420e8625083a 0x23a078c67b005e))) (q (q (w 0xec42cf812f0b36 0x3943d583ed0092 0x394c3a18bc911c2 0x1e1441f8283148a) (w 0x1ea440488430eca 0x1d3a047c835106e 0x32343b7888f1c26 0x4be71c86b112ae)) (q (w 0x2254141859b054d 0x23243588ae10ee2 0x101c54986ab12ae 0x4bc07283ed0762) (w 0x23c68b87070906 0xde41da8948811f 0x202c3b3884710a2 0x1074078808f1066)))) (q (q (q (w 0x3abc729408f8cf6 0x2f0a078c8391786 0x8a097ceaf1a8e 0x1e242c484839d76) (w 0x4f2280c86510be 0x1ac430f89571b4e 0xec41b8846b0d7a 0x115420e89bd025e)) (q (w 0x464352459f88a6 0x8c2cf88dd11f2 0x3c429e841d0a02 0x3c6017867b011e) (w 0x4bc16f824714e1 0x21545e18589109a 0x23c01780f11096 0x2f0c7438d0a81e3))) (q (q (w 0x216c41a885f0f12 0x3a1c5e1412f883a 0x140620e88390d2e 0x3bba09ecef90279) (w 0x38e457080e517ca 0x140409e89570d62 0x114c4de83b1025e 0x4be20e802f08aa)) (q (w 0x162442e88a71105 0xfbc34682d11152 0x342c64680dd0d4e 0x237447c8119062a) (w 0x19ec20e812f1ca6 0x17c2047c0f1011e 0x1adc46489cd076a 0x21441bc8ae10d7a))))) (q (q (q (q (w 0x20cc42a880b108e 0x107433d80f1011e 0xec41c583ee811f 0x5ac4de82df01e3) (w 0x123c1a9869b059e 0xbc20e8bd308f2 0x33c18883d0825f 0x183c20384090252)) (q (w 0xa9c32f866112ae 0x1db44d8874d04c6 0xf4209ec58910d2 0xc443078129019e) (w 0x37474e8a6b0c2e 0xa0c11583b107da 0x4f443c87550eea 0x2b7c07282ef0a7a))) (q (q (w 0x15a411583b107da 0x4bc46e8e411ca6 0x33e047841d1a2e 0x23b209ec50b17d9) (w 0x33c2288865025e 0x1162067c08f005e 0x2f4c23c83530d36 0xb7c1238b8a825f)) (q (w 0x2b141e8c4790717 0x212c42a884712ca 0x33e047802f019e 0x8aa22ac2c31865) (w 0x1c5472088dd0ad2 0x4bc22a8adf0762 0x118c047802f083a 0xe2c5e1422b819e)))) (q (q (q (w 0xbc5e98479091e 0x1406730887a8717 0x142c5f18beb01e1 0xb8607482e081e3) (w 0x164c03280f110a9 0x23742808bc305c2 0xbc20e822b0716 0x1ae2047c0cf011e)) (q (w 0x25fc4b280cf898a 0x3c62b585a5193e 0x3c44bf826d0291 0x2f0a115c02f011e) (w 0x327c4bf822b019e 0xbc047856b0b4a 0x8ae2b58af8819f 0x1e04355828316d5))) (q (q (w 0x345c77d84070eb2 0xa0c5c28a848717 0xe2c40587670f0e 0x10744b28c2701ba) (w 0x9642b585a5193e 0x8f4587438b92fe 0xe2c22a8bef0fc6 0xec44bf8c9f0ad6)) (q (w 0x149c5e1438b87ba 0x33c11589e10716 0x15ac2d28c9f12fe 0x37ba017c02f011e) (w 0x205a047c455025e 0x6e401140cf921a 0xe2e0878b588457 0x197c4ab8a830efd)))))))) (q (q (q (q (q (q (q (w 0x1cf4131841d14f2 0x20143af88030fda 0x167e01787f10ffa 0x1dfc38c810b1ab9) (w 0x5143f887fd0ebe 0x116c017841d0b3e 0x184e01789108b3f 0x1fca2cfc59f1692)) (q (w 0x16a22cfc59f005e 0x1c0c2da855f1b82 0x101435589571192 0x1d7c3f68315052e) (w 0x1fcc3f887fd100a 0x25c437e8adf0762 0x10740178ee9193e 0x116e63b845b0b3e))) (q (q (w 0x1fc43f689610efd 0x19ee45c89088c4b 0x116c017841d0c49 0x18964a88d3088b7) (w 0x116e017845b0fe5 0x1ffc3bf86f90e31 0x1a5e3f887fd0ebe 0x15446c88ce90b51)) (q (w 0x2b7c3f184e90eb6 0x3a8c22f8353193e 0x167c63b845b1692 0x1a94482828c8d4b) (w 0x3a8c3f1845f06a6 0x327c22d8b4915be 0xb3a22dcc770b3e 0x113c1aa84711a8e)))) (q (q (q (w 0xc5427343558896 0x1ff401187190fea 0xc5459444e78fe2 0x1a9664f89be8b3f) (w 0xd54017841d09cd 0x38408946b988b6 0xaac742813915de 0x11a435e88c90c3e)) (q (w 0x2f1c71e82630522 0x38c43fa873d1006 0x1fdc3f787ed0efe 0xf7476346f98f3e) (w 0x1ae409f86f88dfb 0xd54352802f083a 0xbc3f9802308b6 0x2cda1aac02f100a))) (q (q (w 0x2e02352c20f0422 0x1ae61f683ef0762 0x34e2309c3550c25 0x1c6435c825901ba) (w 0x50c3bf8e310b5a 0x1fe420e8ac10996 0x1a943ad46f98fe2 0x1be422b84e715f6)) (q (w 0x1ff43f68023062a 0x116c017841d0fe2 0x184c1aa823913a2 0x54a1aac02f0fe6) (w 0x1c0c24b85b10976 0x1a9c4ab89cd1426 0xc545ba8405052a 0x113c4de415389ea))))) (q (q (q (q (w 0x167454e44bb8896 0x27644a186dd0e06 0x139e1bc84f50da6 0x1fd4273892d092d) (w 0x200c0a983b10976 0x1ff440287ed0ffe 0xd54249841d0fe2 0x2b020a9c02f08b6)) (q (w 0x26f464f8551171a 0x7ae225844f03d6 0x211441e8e0509bd 0x8c27a8dd68977) (w 0x20143f687ff0fea 0x28aa273c7f10ffa 0x7ac273459d8c4a 0x116c017841d02a6))) (q (q (w 0x12c422e415386aa 0xbc0a987f288bb 0x139e017891102a7 0x16a42d28249184d) (w 0x1c0c2d8855f0aae 0xf3c1d8840512ae 0x125a1e7c41d1582 0x26544ec88a70936)) (q (w 0xc5420e8ae10d62 0x20143ff87f10ffa 0xc5427a83cf0fea 0x1ff440287ff0ff6) (w 0x139c11c87f90fe2 0x54c017845b06aa 0x24420a9c02f0fe6 0xd560178153116e)))) (q (q (q (w 0x54a1e7cbe91221 0x2b041e789110b0a 0x1fe40a9845b089e 0x7ca1aac355005e) (w 0x143c4f343cf9882 0x4345ed85ad0286 0x113e64f89710996 0x50c38c837d1da9)) (q (w 0x1fb422787ff040a 0x2b043fd87f10896 0x327c0a980231c62 0xbc1aa845b03d6) (w 0x2b7c2a8828c83d7 0xc2e18586408897 0x115c227c3e30519 0x2ffc59b445b8266))) (q (q (w 0x14cc6c884cd09cf 0xd3c1a9834b0eb6 0xd540178ea308ae 0x54c0f588b70266) (w 0x6c418581f288af 0x107422584ef1c62 0x1ffc01182050fe2 0x38c40f9430b8fda)) (q (w 0xd2c185444b840a 0x1fd422b845b06a6 0x22dc0998355005e 0x3792099c1eb02a6) (w 0x54e3f8877f1c62 0x13cc468845d0ffd 0x10745e982df17d2 0xbc3fc8bc30fe2)))))) (q (q (q (q (q (w 0x184440a41eb8266 0x8344db430b8ec2 0x181433143558102 0xa3e259828e88af) (w 0x1e4222dc3150d71 0x333472d445d9916 0x1616757891089df 0x26f401183b10cf5)) (q (w 0xc5439e82631222 0x1fc43fe88030fda 0x1a5a309c5850ffe 0x25942c28613028a) (w 0x1fe420e844d0892 0x54e0a980228b0b 0x4cc3af85850fea 0x161601787fd0fe6))) (q (q (w 0x200c1708eaf00c9 0x2d9c3ff46138fea 0x1ff418a87f50c26 0x1fc42c284511786) (w 0xbc20e87f90fe6 0xf4448845858266 0x16143fc813312ca 0xa3c3ff43d1805e)) (q (w 0x1fec7518459011e 0xf443fa8455025e 0x1614099841d0046 0x1fb440187f10ff2) (w 0x7ac488408f805e 0x4cc04784510fea 0x34c2047c02f0b0a 0x98c5c241eb916a)))) (q (q (q (w 0x1d7c0a987f2851f 0x3c43fe802f0fea 0x3c60178133011e 0x309c11c8249131d) (w 0x2f0c4bf85a5098a 0x4cc047856b01e2 0x26da078c02f0ff2 0x374102877f1c62)) (q (w 0x9642658c270ffe 0x15ac4b2897f0b4a 0x27ca0a9c7ed0ff2 0x13b40fc8e310362) (w 0x16fc146834b0eb6 0x3a8c5f7845904fa 0x15ac0a98455025e 0x3c4011802f0fda))) (q (q (w 0x139a097c133011e 0x15ac7018bc3099e 0xbc078812f0ff2 0x32017c133011e) (w 0x23e0178adf1d46 0x2b7a078cb3b1581 0x218c1d88473157e 0x2a0c70c840b083a)) (q (w 0x214c42083150216 0x187c4908b4e825f 0x2104429812f0d56 0x171411e8c50825f) (w 0xb3c2bb81ab0b52 0x4ce43b85170a32 0x2fdc0a9ca39011d 0xf4643b847317f2))))) (q (q (q (q (w 0xb142bb81330b81 0x11562148f0c8267 0x133e2878d910a6d 0x51a087c10f1a79) (w 0x18443af44e78122 0x16163f987f10ffa 0x11ca2dfca3908e5 0x1d6c22f4611973e)) (q (w 0x20409d445f9832 0x189601689b48c27 0xd7a331c2970b69 0x8fc668467b972e) (w 0x3c234bcb051bea 0x1ae643b80f1887a 0x1b4e1fa83f90ced 0x1be618a81b91a41))) (q (q (w 0xd7a383cb930951 0x234c4ca81f51b5a 0x1f9c68682ab0cbe 0x1aa40fc820f06e2) (w 0x1c1c23b850f0462 0x8fc6288a211082 0x1a5c5fb881904b2 0x21dc2d68b05167a)) (q (w 0x28c1094707897e 0x25c428c86a88e17 0x2c1459e857718a2 0x21dc25f87070dd2) (w 0x11cc08689648e0f 0x99c628851910ee 0x4ca3bbcb3d1336 0x21dc3bb897108e2)))) (q (q (q (w 0x245c45a8c0a8267 0x1e5404088010eef 0x214c2d4881904b2 0x210439683b707be) (w 0xe5c1d4897115be 0x4cc5fc889b10ee 0x1ec6f547078e0e 0x1f8c5d7836b0d56)) (q (w 0x139c1b5477d8762 0x185c4cc8409061e 0x39c07281370db6 0x42c3be83ed01ba) (w 0x28e43b988530f2a 0x11cc56588f7083a 0x226c5fc870707a2 0x362085c8770266))) (q (q (w 0x13441ef816d035a 0x28bc1f685a90b5a 0x254072826d0022 0x2dea06cc02d028e) (w 0xeec4e28c2d089a 0x1b6c239898301ce 0x42c43b80910732 0x36608580d9005a)) (q (w 0x18941f780911625 0x51a06cc0d905ca 0x306c1b680e50732 0xfb2099c0d905ca) (w 0x49452a83df1626 0x4cc08588770722 0x21dc4b28cd287a3 0xb6c2068c2c89cf))))))) (q (q (q (w 0xf42206c47309ce 0x364099840d0732 0x96c5bf40d98216 0x14b415584b7096a) (w 0x22cc4e6865f0a5e 0x22fc40041338c36 0x1b6c73988530266 0xfac06e80e706c6)) (q (w 0xf7c44d8ceb07da 0x29541e589d50af6 0xdc41c8812508e2 0x1d4c3e2882d10ee) (w 0x1cb440c820d0282 0x221408588930286 0x2b2c21e8c2c8267 0x19a21e8c87708e6))) (q (q (w 0x16a42d282590962 0x4940998b0707be 0x1cb410683d106e2 0x21dc06c81431032) (w 0x3663ca810b1126 0x25e2099cd310045 0xaac0ec818d045e 0x197c29581f50552)) (q (w 0x186c45989cd0c7e 0x97c2ed43d1840a 0x24e44db822f0526 0x29bc02b8928881b) (w 0xfbc08385d905a2 0x103406e80e101be 0x57811a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787853464871448045751810342926),(4,14794586003383372562438),(6,73148498570860252624437448),(7,1026919682631073927),(9,1026919682631073931),(10,1026919682631073939),(11,657604719695413264),(14,139104932995102),(17,46),(21,136902553567369),(22,1171591),(23,133605495619790),(24,9150675063626660593871),(25,1720455),(26,126457193234599),(32,9187239741167089385617),(37,9298276029012974174258),(38,2535581007247792759327058047754287),(40,827043686533867342118183862342),(43,556718569235076424094975456891422304870425),(50,1117019160418656353),(60,9334975834338937225364),(62,82209907568657337390530567),(71,1035949424961503432),(73,932325396946477086),(75,1062978718233100426),(76,1139544310682984601),(84,1103507267864068296),(85,37782510941179011878084630),(87,111610900471954),(92,1094504467595583690),(94,7822248240854221373589),(95,954879131560116373),(97,133606300934298),(100,1085496716705276043),(101,133055068405939),(103,1080949679992578107),(105,37782326473739374294351901),(106,8296332496021207130562548075782162),(107,4169432579004432842799),(108,1121529363223404658),(120,8929264588548772438173),(126,940939013525403965817992208413),(133,1121529364297293938),(134,1121528814205796553),(135,27808651491857247890653213),(137,122407096840658888262115334),(145,14631010459),(146,1026944424327389391),(150,4169432588351825379376),(151,599232500292460114568668241949),(153,175929444278332),(154,66497856748214234832306316),(158,1139543212648112304),(168,5821333838919515698717910129434638),(169,8486529218331325087944),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(181,133606435250206),(187,194621209362531),(191,1324114368224616454),(195,126455112851590),(197,1360215733547810830),(203,1032515439619671655611281924127),(204,16616688727486171559200521059907477510),(207,1139543212648267957),(210,1085495067505270953),(211,127008761061545),(212,309514329630138468605683425297),(213,16712106153),(215,70124486732194071539032209),(218,710651029405472784137509625887),(222,127558852821199),(223,2150183021712667094620374800023562),(224,10994736881380184383498),(226,11544125578),(230,1080992561818869790),(233,25942769225122153660684405521167855167062856146970),(240,1067478468093370536),(245,1292595219824869423),(247,94902890714776554564698127),(269,1378164161628233746),(273,133052988022930),(276,1117019161760940129),(277,7181131819),(280,1121528814205984944),(281,19940793260981850140194676532354359330),(283,517249969341432039186687935647780430217282),(284,15705358563),(285,16443400371),(288,11806479219254303875119),(291,1622183),(311,139104932503705),(312,1139543210835968173),(326,1121530463741853896),(327,1292599617871380505),(342,37783396483989135304392752),(350,136905574113449),(352,14794739153262386675778),(364,1468229558448218118),(368,1646727),(369,1058466322915647630),(371,114363102011527),(372,127008761307271),(387,1121528813870252208),(389,579403089887133719754256408590),(395,136904768807138),(396,7343049349592778218679346689310730),(397,470970237928200221631537325737655631298570),(398,12175328519691929477130),(409,309519165923802827066291265595),(410,8634067138824709456076),(411,614091105900292572028834799814),(417,9335137998015349260457),(426,34155069282441684479819793),(429,12322906976431257542726),(453,1022612225890252600466699935773),(470,1080981022584717456),(474,7583834161),(477,1026934528185385107),(487,11142761241211866308650),(488,47688488517742179780322449001950674958),(490,11843282629912624226318),(491,4612122915974116933661),(512,16309076115),(519,133055739748507),(520,133604555956371),(538,2515266406971510306941989988876316),(549,91281499948405366939050026),(551,9187559539076595622088),(554,4612095886679368613917),(555,2629913),(557,5534505157856636559374),(558,1053962164874338334),(559,623994625993192167345644503196),(563,8855419053355559501905),(567,51684936361685581805379601),(571,16242262243),(573,1117027414004105366),(574,16242229475),(575,123709756711114),(577,34458333921665900396109855),(586,13577312604388663779376),(587,109412398870107956041179215),(594,1040456322586566806),(599,1040455772897853591),(604,14094557385),(605,896344759624742151614636867626),(606,13282196222757367775272),(612,1026944424864284879),(615,1085496716772851885),(616,1080992019110232232),(617,623996742093032377856596467912),(618,9150666051479267508390),(620,1139539913509396685),(626,9335151509361906786461),(627,616567288431679168969604399218),(631,76473745663674068514472104),(637,86446461225628508497600559),(638,299613830671079185656737644569),(639,13577366650333038387277),(640,16644882661),(642,13429734148749316948012),(643,307042076882487431396084695084),(644,7383693401798483610300883088785451),(655,76473745650166568704188588),(656,76171219020335037466517712),(657,1135039063399170220),(659,15638012089),(660,13578388967448719925321),(671,1139547611097555113),(672,4612203982417885093917),(679,15033663639),(681,5111783787408652635012525719142544),(685,9187577560622601748679),(688,277331515939561726010775109666),(690,4237577169922119083631047376055497164277121058),(691,91284746525813397331984424),(692,9150620974240502358075),(702,9335156008563756302517),(703,9150688575525389566132),(704,1135041812513849524),(705,1135043461982617785),(706,579421832443488136434444132366),(710,213863065600102),(712,4612208495362153349176),(713,1117024664419352673),(718,37783101309053562094321711),(719,32342344757422828875407377),(723,1139547611231748280),(734,1139543210836074669),(735,1026944424797143240),(742,14351864145614343323654),(743,139104060145757),(744,14499438098204019736582),(745,1825580289944514897476308764278790),(746,14315123789751604543522),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(750,3023169),(751,3514655),(752,3547451),(753,133605361311945),(756,2203913),(757,3318025),(758,792372901440366748789819793422),(759,3350797),(760,111232981865750740874043440),(762,3481873),(763,3514641),(764,3547409),(765,127007553347786),(766,3186967),(767,1765424249612419078),(770,3449113),(771,3547417),(772,1734183115005848895502),(775,3416349),(776,9187568543526198681784),(777,1288072926217814033),(778,9298244509318241714379),(782,16309305491),(783,3547423),(784,14499591230488700059682),(785,14647165183078376472610),(787,14499591248083033849922),(788,219910379552870),(789,1445764887162249230),(790,3186983),(793,3350823),(794,3186987),(795,3219755),(796,1085496717980852429),(797,2398346971951317467174),(799,3481903),(801,34155991687194967395319822),(802,34458075442046894512341010),(805,4427745561524495081490),(807,3383611),(808,32340979549718945017839630),(811,1121529914053157045),(812,2515266397298923014271456770277404),(813,3350845),(814,80273610948675),(817,14020088509750529499165),(820,4169432579004432842800),(821,3187043),(822,2028448957264014187361744988487686),(823,215512333041766),(824,14647165200672710262850),(825,222109402808422),(826,14942313105852063088706),(827,15052993570294320398402),(828,3187015),(829,1504246261308645390),(830,1837524727892598790),(831,3187019),(832,3219787),(834,3318091),(836,15503843481),(838,3481935),(839,3514703),(842,34458075586179676921987090),(843,9298280542513911357651),(844,1085496717980950733),(845,139104530219221),(847,297135835857880420980431011864),(849,16712106135),(850,1085466478122246202),(852,1121528814205984976),(854,14094557319),(855,80273610948709),(858,1058460275534078091),(860,8929264586899236036722),(861,3219811),(863,80273610948638),(864,1035908187906162790),(866,9187564032779745624237),(869,27808651527886044909617183),(870,34156139382775536758947882),(871,32644945066125572801159182),(872,1562807901146923050),(873,123314123386405014953541657),(877,1089951383434608754),(880,4169450606599229603919),(881,1080944184179867760),(884,139104932921525),(885,297140974714950986839901093940),(886,1585333595798102089),(887,810742502202245148),(888,224308426063974),(889,1116972981198831736),(890,1053922586415644778),(891,1090000867430719627),(892,264946674421302480245042307086),(893,3449209),(894,133605495578802),(895,15503999111),(896,1053962173465305238),(898,132505044336841),(900,4464621025927287545903),(901,97318323159183),(903,1288072926217846801),(906,136354878668890),(907,119860660609139),(914,810742502202146832),(924,684627416971264024),(941,132505983885488),(942,127558852591751),(955,37782289463144991978414094),(957,626472622171585122908642083016),(973,1657452763560935472),(974,2951834874649078087697),(976,80273610948666),(978,80273610948672),(979,1026919683100868776),(981,927821796849270862),(983,981864992377716826),(985,1008886590141939808),(986,1441187618846343197),(987,7822338331537795268742),(989,190767348006926),(991,626470808782878213465190285513),(993,133605764063437),(999,1135006073687965820),(1000,16309248147),(1004,13892763783),(1005,1711489362825216060),(1006,1441187618846277661),(1007,37782510941179012280967216),(1008,1094503917571096746),(1009,1026942225236975816),(1010,14020088505352482938909),(1013,1094495670428213395),(1103,16309248198),(1104,13429788191944845393964),(1105,7583703057),(1106,9664602161),(1109,1925349),(1110,136355549855856),(1111,113813011112078),(1112,11142049619144025038865),(1113,3383583),(1114,2629919),(1117,157784281153584),(1118,9150666047626010296409),(1119,1288079525166702614),(1120,114363102224523),(1121,136354878128152),(1122,94017909022854),(1123,1058459725644046478),(1124,3547457),(1125,1558361475654434842),(1126,157784281120816),(1127,1008859099196284955),(1129,3383599),(1130,1035947767907999771),(1131,122408351372412926619615298),(1132,37782916774043986845720624),(1133,34155733468823774910734358),(1134,16644882462),(1135,3579064711049407315982),(1136,1990803),(1137,1085487920612253835),(1138,1080943081916342302),(1139,990912324880752787),(1140,1089957431218159640),(1141,3579064711049407315990),(1142,126458870571104),(1143,120960977616923),(1144,1121523315976560841),(1145,16644980966),(1146,133605428519114),(1147,13960339591),(1148,136355147202666),(1149,4464621021529241034799),(1150,1026937277300465809),(1151,8412670174545636294795),(1152,13614057440757258764296),(1153,2515288693821595256373964144181282),(1155,309519165923712734181814820878),(1156,1441214007528063023),(1157,2482463),(1159,96722109052197495596605496),(1160,16644882490),(1161,1585329197751664657),(1162,139104530112690),(1163,1288079525166702606),(1164,11142315338119512449038),(1165,119857236893723),(1166,1013423728900579470),(1168,5301854223),(1169,74957828291418468139728920),(1170,14027399318),(1171,72846267160992591470190726),(1172,1771099123350428139534),(1173,91277847339953085844078623),(1175,4611978784842518511658),(1176,995363693812990016),(1177,1139543212648366288),(1178,19647258430254539801411598),(1179,1771099121151404851214),(1180,2398346971950243561486),(1181,76472970792327787375550618),(1183,1085492868750647441),(1184,37782916774041236120223758),(1185,3514721),(1186,2892097),(1187,176478126571600),(1189,2744623),(1190,31738103154494604124217358),(1191,157786428899408),(1192,3121473),(1193,3579082729848245289008),(1194,707150362641645626),(1195,3383643),(1197,2842939),(1198,3416379),(1199,2580767),(1201,1134987379708313724),(1202,1139536065151606984),(1203,981870487184056384),(1204,16980418716),(1206,16980418780),(1207,3023135),(1208,1085492869623087313),(1209,3547439),(1210,1139536064883155144),(1211,3416445),(1213,14315123807345938333762),(1214,16980418748),(1215,139104933011640),(1216,16309330098),(1217,1794195),(1218,1139543212446843085),(1220,37783101309046965024546833),(1221,3579064711052628901902),(1223,1139547611231699122),(1224,684613670324084766),(1225,2398346971951317434382),(1226,3383631),(1227,34155733468823776722804767),(1228,3416411),(1230,127007553347726),(1231,114363102470286),(1232,139104933011688),(1233,2744607),(1234,1080987619922919581),(1235,1139543210634641553),(1236,111610095067270),(1237,936862535235272838),(1238,990912328639307915),(1239,1134992872366907451),(1240,1035913683047817277),(1241,1089956879381569597),(1242,127007485673606),(1243,2398328957551734079502),(1244,262466865186225991416331452422),(1245,1067478470241165512),(1248,1058470171944542346),(1249,596757225119548087985425981574),(1250,14295416979),(1251,132505111175335),(1252,126454307012635),(1253,4169450593402942357552),(1254,3481969),(1255,1914091971019407408),(1256,133605831188693),(1257,1135030266030686301),(1258,1139547611030405333),(1259,1103507267192979656),(1260,3383659),(1261,94905289007684416478355482),(1262,1441187618644942865),(1263,2398328957552807952398),(1264,128108541395150),(1265,109416679050661412314103857),(1266,9335169527061703000269),(1267,101716705247376),(1268,1585335794821455952),(1269,9298244509318241714380),(1270,1135044011537268948),(1271,2089335797133173826439968242941962),(1272,11142315338119445266446),(1273,2398346971951317467150),(1274,1080977169931051089),(1275,2398346977998698528794),(1277,136347495784491),(1278,1085492868750647503),(1279,3121467),(1280,129207784136843),(1281,7342241038884137459786),(1282,129207784038539),(1283,1139543212648317098),(1284,1026942225773822109),(1285,139104597278781),(1286,1139544862318485724),(1287,9335079442422691348680),(1288,15101296721),(1289,3481963),(1290,139104060407989),(1291,109411771653779054783848495),(1292,3416427),(1293,139102986403949),(1294,626470506366937860168507170961),(1295,1585331396774953045),(1296,132506252443855),(1297,1058466323049865370),(1298,1139547609218121885),(1299,131951059542065),(1300,1080943079768596527),(1301,14020088508102268911676),(1302,16712106089),(1303,13893181590),(1304,133605361270938),(1305,13577366650333239574576),(1306,127007486197902),(1307,1026937277166223559),(1308,1026944424931451080),(1309,133605831123122),(1310,702630265642000443),(1311,1121529914053189863),(1312,74962293209726508034818248),(1313,103915929870492),(1315,8412728728488221696150),(1316,58828167438379),(1317,1445681871819456526),(1318,1085491219280551951),(1319,616531922665432936812076728399),(1320,16711614569),(1321,16710967353),(1322,9187577558973267345608),(1323,71635164107590728847581198),(1324,1085491219147604166),(1325,16309248150),(1326,1139539913039519898),(1327,2951834876848101343246),(1328,936862535571259531),(1329,94904624852840169098043423),(1330,309514329630174494103362068497),(1331,123615100291544634567647238),(1332,12322780866295170981919),(1333,3394610777814538117142),(1334,2213875024314985824270),(1335,2914918868503522131982),(1336,127007620407462),(1337,1099011915513651410),(1338,1292566082363932698),(1339,139104597278893),(1340,1441220604597829661),(1341,932325396946477102),(1342,37782916774058281973399612),(1343,127558852616358),(1344,13356005721448725102666),(1346,1288061931101593622),(1347,1121531012893655225),(1348,68916557171886655438127242),(1349,127007687565462),(1350,12765709902292852490266),(1351,114363102093451),(1352,1441220608355999797),(1353,3579082731499056414746),(1354,75264598469620858676224200),(1355,14020966716625669070901),(1356,1139539913509298381),(1357,13577312604388663763017),(1359,16980582581),(1360,13577312604388730871887),(1361,117269494144196338226946082),(1362,15503868039),(1363,132506655146153),(1364,50180425894263872336332128754988285986),(1365,1585333595798208537),(1366,126455716831366),(1367,4611978784841981575194),(1368,1292583126337929242),(1369,12684976266),(1370,623996742166823858302160109778),(1371,1720499),(1372,120960976511003),(1373,136905506857170),(1374,127558852591785),(1375,133055538405577),(1376,1026944424931295389),(1377,4612172457769041354808),(1378,126458467917914),(1379,4462655056206179551408873255616652),(1380,1121530463809020113),(1381,1026944424058880157),(1382,623997044324487280414646984908),(1384,626472924366164552817562976456),(1385,4612208486017445355549),(1386,1139531116342124698),(1387,76473524289237686672859340),(1388,1085491219147604103),(1389,139104530219189),(1390,8892389116998885998797),(1391,126457931743432),(1392,1585329197751697487),(1393,111225344855148633803726895),(1394,15906644173),(1395,1441187618846318617),(1396,136904701657257),(1397,190771777732688),(1399,122105197422654854925770786),(1400,8966144564246968131734),(1401,4169432588352093814832),(1402,1622169),(1403,16309199027),(1405,136905506963637),(1406,37783212016548400826384464),(1408,1585329197751664719),(1409,252561531298705554139634548742),(1410,136905574195431),(1411,15503868111),(1412,1139547611231781084),(1413,8634067138824709456011),(1414,76473745632148873740386504),(1416,123617277192009961460531234),(1420,136905506832565),(1421,120960977551507),(1423,9298276039463033012434),(1424,1441218405574606873),(1425,37783101295536166142435376),(1427,3579082725451138416654),(1429,139102986313901),(1430,1085497266528428203),(1431,3514715),(1432,193528878342224),(1435,98967590600762),(1436,8707921672962785788108),(1437,133056410894537),(1438,16712081577),(1439,1121528812326559913),(1440,1418702609883824188),(1441,4612172457219889520669),(1442,15101173963),(1443,1121529914053157077),(1445,1292595222710714416),(1446,616566985867709923647262564412),(1447,1288079523287638030),(1448,16711852213),(1449,282275719461735382394102431750),(1450,130306826453197),(1451,1032515441575152628765896966170),(1452,8377239354492949303023205873852442),(1453,127000640020519),(1454,2951834876848101343249),(1455,1121523866068074694),(1456,1878069771875614780),(1457,1094495119531548811),(1463,114363101986891),(1464,9335079442422691332250),(1465,9298280542513307353309),(1468,1228883),(1469,623997044361407791260415721672),(1470,11585483105583132950578),(1473,1121528814004134022),(1474,157784281153592),(1475,2398346976348290105366),(1476,9335169527061702738093),(1477,127008761258150),(1478,136904701657289),(1479,8265082710607321956496),(1480,114859759901061978576658491),(1482,98416425255046),(1484,277331515939597768003812868140),(1485,517249969260297448407461202620828797698114),(1486,8412701696994047139994),(1488,297137347494716228791800496162),(1489,8412701700842472407194),(1490,1878069771875745852),(1491,13577366650333239771216),(1492,1139540462862180509),(1493,133605831172274),(1494,14020088509201847386163),(1496,9335115476167445512380),(1497,9335169527061367455956),(1498,16616688737389691836617105506075492358),(1499,1062978719844114637),(1500,127008761307302),(1501,1135043461982617789),(1504,8412701699742960402574),(1505,1139536064882999453),(1506,136904701452441),(1507,4612231007314788229180),(1508,1892487),(1509,34458075464564892649193490),(1510,1022604971449958754996294475818),(1511,132506655015113),(1512,16309305557),(1513,73450951463264434129682638),(1514,8966158076695788814540),(1515,1103511116020621519),(1516,133055538430150),(1518,132506655146185),(1519,1558327940617035802),(1520,16712007849),(1521,1139543212648186057),(1522,15503794326),(1523,3579082725447916797974),(1526,132506990485680),(1528,16309198998),(1529,299613830707999702000601530415),(1530,1139539913106366621),(1531,76171514204273961842016477),(1532,1135044011537342665),(1533,1080943079298834479),(1534,1072082975572320985181528924174),(1535,16712097973),(1536,16711999657),(1537,1121529913650503881),(1538,139104932921557),(1539,1139539913106604205),(1540,72543814313632103021019278),(1541,1441220604597854264),(1542,6125867102185684126416274194628622),(1543,15369625702),(1544,1441220604597854256),(1545,16712007833),(1546,136905372786914),(1548,1085492869623152852),(1549,15503843478),(1551,127558852665510),(1552,8892393620597372199057),(1553,4612208486566060326968),(1554,616566985867709923647262564411),(1555,15638012054),(1556,133605831172243),(1557,11806479192865622056977),(1558,133055538389193),(1559,4612231007314788229179),(1560,1058470171206344843),(1562,123616834470152191827386402),(1563,113808983597131),(1564,9298244509316563935374),(1565,1121528813870399654),(1566,129207784546474),(1567,79170139185167),(1568,113259361722383),(1569,13577312602188029493265),(1571,113260167282715),(1572,131951865233435),(1573,1085496717980573866),(1574,12322934001327489499150),(1575,113253993013263),(1576,1089970077414260850),(1577,9298276039463032750258),(1578,98967590600734),(1579,98967590600768),(1580,1139544862318485692),(1581,1094503917571063974),(1582,1094503917638443174),(1585,1121528812594897041),(1586,1008926173768163386),(1587,1288079526509109279),(1588,1139543212648366256),(1589,12322906976431257542670),(1590,16308682899),(1591,1139547611231781052),(1592,2957607),(1594,127008760971369),(1596,1026944424327389329),(1597,1139547606466494494),(1598,1058466873409249419),(1599,1188999232510689289),(1600,1008923428546789520),(1601,8043708243427744768027),(1602,13577348635934797389872),(1603,1085466478122246174),(1604,15435980830),(1607,12322861933837510909966),(1608,1139544860908757149),(1609,155186539809360769894013406616960666820642),(1610,13355929156955920621615),(1611,1135026959375114270),(1612,129208119345182),(1613,15771574302),(1614,136903292166328),(1615,2040037),(1616,36271648864107700828045351),(1617,129758144315435),(1618,9187505481586006491317),(1619,1058460825156141226),(1620,1121528814205788361),(1621,4612208486566060294173),(1622,8301940166106209722426),(1623,9298086833846011830353),(1626,16175112368),(1628,129758144512172),(1629,8265069165717538734161),(1630,9298240006262598221958),(1631,1116991675178483832),(1632,12765628834200420999194),(1633,13355924648408021327914),(1634,16443416726),(1637,128103306305670),(1638,124806650757288),(1639,1026919682631073959),(1640,1135041812513841332),(1641,623997044361407791260415795400),(1643,134156727894235),(1644,16309248135),(1645,1012654900665982928595003260938),(1646,136903225057464),(1647,1657454962584387632),(1648,10133684248),(1649,16643940382),(1650,133606165790750),(1651,127001244287006),(1652,136904432885932),(1654,133605361016971),(1655,810742502202212376),(1656,1053941280395296874),(1657,279805582076014257052965920785),(1658,1026919682631098536),(1659,927840490828922958),(1660,1035908187906162803),(1661,126458467868762),(1662,981870484633411611),(1663,10552519480646496935950),(1664,15435980858),(1666,8265123242997524987979),(1667,12322888955985366671374),(1668,128658296430698),(1671,1720343),(1672,1008905284121591904),(1673,136355683434520),(1674,136354475171936),(1676,136354072518746),(1677,27505239328232134907518990),(1678,9298275989428407902297),(1679,1035926881885814886),(1681,16643940410),(1683,10551947470166701629457),(1685,133606300934345),(1686,3367548648892260790728930442054176270729756678),(1687,115460734533766),(1688,1441214007528095791),(1689,1621361843598065703),(1690,8265069139324829949967),(1691,1288072927291629590),(1692,2398328957001978265617),(1693,131951059410991),(1694,27808651491857247890653210),(1695,309517350763947246979794550798),(1696,157240296464410),(1697,123315045737123898500644930),(1698,5276061572045281288234),(1699,16175112400),(1700,117570471193471488694116358),(1701,1139539912234213546),(1702,1085496716705767594),(1703,1085496717511073962),(1705,13577312602188029632529),(1706,34458075608697675394416658),(1707,75264598474125008059506897),(1708,18136064199188363872485390),(1709,12987070839973862924305),(1711,76473450448211049077776560),(1712,176482018385934),(1713,11584825526706189361181),(1714,990912328505090187),(1715,29319808793399880902377501),(1716,1139547611231649980),(1717,1121528814205984849),(1718,3948017612972643278879),(1719,1067478470845169864),(1720,14020088509750865256508),(1721,9335137999114659856584),(1722,76473745672688417816322255),(1723,1085497268072161446),(1724,1360184397399375886),(1725,9335151504965135564988),(1726,122406174417886809864421391),(1727,1139544311153205436),(1729,1139543212648169648),(1730,1292559484488859662),(1732,4612231007314721120316),(1733,71032804635591001771688075),(1735,297140067577936480091343749186),(1737,11585037196439035723823),(1738,8892312527214696603738),(1739,6368958896100940945220405467365416),(1741,101167016362023),(1742,1139544312159985845),(1743,139104597016669),(1744,1085494517279621265),(1745,13577925135720099184688),(1746,16712007737),(1747,10551947481162623344671),(1748,11142306355109513519118),(1749,9298276025712023183453),(1751,1445705513467076639),(1752,136355548913776),(1753,1771099121151404851217),(1754,176473696845838),(1755,2398346971401225904142),(1756,1010189298781407367250458460177),(1757,66497856824778177679360139),(1758,2398346971400487747601),(1759,125358554284109),(1761,1121528813870096557),(1762,1002758937318736161087940681743),(1763,1121528812259319953),(1764,1000285777286411091199117246489),(1765,1445717610041507888),(1766,19948530510337430280814598),(1767,15571148998),(1768,136128068075627420567365118791552516448262),(1769,2914878330610391531537),(1770,16242229278),(1771,34156139337732942140547119),(1772,11142761224169368928294),(1773,104576695564622343550132250),(1774,9298140877039728304144),(1775,8265136755452319170704),(1776,9298239962829606625341),(1777,1292663392767180848),(1779,123314123386407213708361757),(1780,4612231007312976248861),(1782,1292601816894603293),(1785,129357461045743320324849679),(1786,136905372786872),(1787,1116979028982431768),(1788,139104932765880),(1789,32342123274879160088256529),(1790,8080601732130087682126),(1791,136355146301483),(1792,136355683876942),(1793,9335174031210683146397),(1794,8855491110951476633678),(1796,1080962878159519856),(1797,539769061058762446553242501160),(1798,594245071879327059109264850984),(1799,104580717454789893650120730),(1800,9298212975316300472413),(1802,136905372786841),(1803,10293733599277256081474),(1805,74962367019223544285446278),(1807,1049464069583937707),(1808,131956831314032),(1809,1288061931101593614),(1810,37782879876059934434238478),(1812,3579078221848289452046),(1813,94909975115782900746747951),(1814,91282533384915406173888526),(1815,1080992560945946667),(1816,113253590360079),(1817,15571149001),(1819,981883686357368922),(1820,106394622792125097779667036),(1821,133056343687246),(1822,1116976276981882938),(1823,15435980864),(1824,16644882496),(1825,16241188928),(1826,16242229312),(1827,9298275991627162722397),(1828,9298086840441269624910),(1829,1288055334031769617),(1830,9298239962829606887517),(1831,46528334626506628647457288874960748550),(1833,136354878570574),(1834,940910601039015841510602686524),(1835,32342160285471891861487630),(1836,74961075593972016821092472),(1838,1139543212648317100),(1839,10552465437450163183638),(1841,1135026961186545691),(1842,8117414155483744403483),(1843,1085496717645291693),(1844,10552519474048621862934),(1845,15234949258),(1846,16242229369),(1847,136349106462736),(1848,136355683368976),(1849,8117553796212875042955),(1850,8929151952371149709393),(1851,10552519508139992268847),(1852,6775032975216187035233614089805838),(1853,10552618593926716317710),(1854,1135035757279698987),(1855,1139543212648317117),(1856,138553901154419),(1857,45639163565476566330982414),(1858,10552519508133482323990),(1860,1117019710979915896),(1861,1720391),(1862,648571678091763770),(1863,981870484566302747),(1864,1288149350664626190),(1865,136349643333656),(1866,74961481197161656525832312),(1867,86447125308448151752818735),(1868,111527207249060129654824974),(1869,279805884750195533073965260814),(1871,134705678295247),(1872,8670987639219748421766),(1873,1035949424625959112),(1874,138553901154425),(1875,138555109982332),(1876,37783101309046414865981457),(1877,1585335794821455960),(1878,1414224295265525786),(1879,16175128777),(1880,11585118260681968443421),(1881,1771099123350428139537),(1883,8892357580805170086086),(1885,282282671486287056044932063263),(1886,100949475383920686996774982),(1887,554660008236408864685138469000),(1888,8117553796213143863435),(1889,133606166667471),(1890,1058466873409659027),(1892,1089939836951339069),(1893,626466576730726687042094375051),(1894,8412701696994047139979),(1896,94909827478717237681414170),(1897,1134992874514653248),(1899,1441249195926757435),(1900,103916265373852),(1901,1094495120203047116),(1903,8966171583096624423118),(1905,9187523452546557943868),(1906,623997044324487271618285527244),(1907,1094501167584100552),(1909,9187559534128256377032),(1910,14094573769),(1911,1080980472493310064),(1912,601709589665870997346227699912),(1913,76473450479738995181469900),(1916,12765561280206010277919),(1917,3394610782212584628246),(1927,309517351981630540618521722909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2386730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28e425883d11d2d 0x2f1413681450b5a 0x1ae43b980570ea6 0x1f14416887510ee) (w 0x81406c8841011a 0x163c378810b1126 0x402083c7950926 0x1141d684a3017a)) (q (w 0x9b40a285ad07de 0x15c3a98bc501ca 0x1f1441688750ee6 0x224c10280d91082) (w 0x124c2c786f10216 0x11cc3ca8c011792 0x72c1544045820e 0x23244b985db0ace))) (q (q (w 0x19a4373825b04be 0x2f631982051aa6 0x26541f782d101a9 0x34e432f80dd01be) (w 0x12c42d682590556 0x50c3a9872d017a 0x11cc1b880450282 0x21d410286f1020e)) (q (w 0x224c2c787c5105a 0x36442087950216 0x11640c80230926 0xf7c74d8c790e59) (w 0x184425889e106e2 0x224c43b85a90b5a 0x23402288850216 0x2f63ca80d91082)))) (q (q (q (w 0x136c18784ed1119 0x27344f983610a56 0x19940ef81e9132a 0x314424c849f0cbe) (w 0x99c1358935054a 0x23410280bd04b2 0x21043ca810b1126 0x2064022888501b2)) (q (w 0x2ec205ec02304fa 0x33745bd82cf06a2 0x232409940d590ee 0x1dcc14b85b50e1a) (w 0x2f6421d843d1136 0x11cc20e84e7060a 0x157c4f083df01aa 0x42c44985a90b5a))) (q (q (w 0x2f440c804501b2 0x1142738527017b 0x2ce444640d58216 0x10ec2288773025e) (w 0x3542d28b730b72 0x42c43b84e70586 0x1e54022847d01b2 0x1cb406e835481ab)) (q (w 0x19a2080c3a5124a 0x20410682ab07aa 0x29541ef8c790e5a 0x11cc1b8810115be) (w 0x206405e825901aa 0x3644208045110a 0x42c44988770f2a 0x10641db8a46808b))))) (q (q (q (q (w 0x4e4429810307da 0x197c06e88b31a4e 0x98c35c89dd1a72 0x23cc43b8753028e) (w 0x1e5403f88011132 0x11440c8e710fce 0x4246da87dc817b 0x2f40a0877301ab)) (q (w 0x20043f3807f0406 0x1e5402288191ce2 0x23448e8840817b 0x2441b640d980f6) (w 0x41e33d813a8203 0x2102085c8b3132a 0x36604680d905ca 0x26cc0848db5054d))) (q (q (w 0x1d4c13181430ee6 0x20043f380d9028a 0x226440c8795017a 0x4e2022c04511e6) (w 0x197c459864f03de 0x1dcc4d98109054e 0x1e543f388011032 0x2344ce8840817b)) (q (w 0x367c44d40d980f6 0x302c234855f04fa 0x197c35885a1054e 0x218c30c88b30df6) (w 0xd34167412f808a 0x214c1f68b9d076e 0x4ec48b810301ba 0xfec09782a58272)))) (q (q (q (w 0x21dc05e813f0ea6 0x200440c804510c6 0x360c44d412f8f2a 0x25dc64a85b3111a) (w 0x42409c86171432 0x4fc335877302ee 0x9742ca87531546 0x36409782630546)) (q (w 0x23cc44c84931b42 0x1e5440087c510ea 0x14e4258853709e6 0x20643f382051126) (w 0x14346528c50825f 0x6c40dc888d1896 0x894065435590ee 0x3744f7825707da))) (q (q (w 0x4ec0bc80b1022a 0x18fc2ef81f70272 0xd546cb86530caa 0x20b443a82590546) (w 0x7ec0ff87951002 0x20643f382051126 0xa9643b82a486ab 0x9f444d8a251ae5)) (q (w 0x22cc32f82a71816 0x21dc1aa80bd054a 0x81444987951002 0x95a152c8190fce) (w 0x31440738267043a 0x29c75f80750db6 0x876022813f0056 0x9b40728cc50b51)))))) (q (q (q (q (q (w 0x2e0c167821d0292 0xdb41b582e7069a 0xa9403d808d1082 0x132c266847d110a) (w 0x14dc29c812f097e 0x1f9c3ca82051126 0x4be02288771032 0x206210ec0e71389)) (q (w 0x1d40a442a5840a 0xf3434a4075814e 0x2734528852e86ab 0x14b21d2c1370c36) (w 0x1ac436e846b068a 0x2c407143ad86fe 0x4ec0fa8139004a 0x16ac02084d0879b))) (q (q (w 0xb6c16783df07c2 0x1fc046872d1082 0xeb445988d3079a 0x163416084930672) (w 0xfbc34e86a10bfa 0x9b407283fd07da 0x20b443a887701d6 0x149402288630f2a)) (q (w 0x3a43ec40418b1e 0x352406f813687a3 0xb3c19c897b0b9a 0xb6c400828d07be) (w 0x21dc1f68c1b07de 0x1d4c3e2882d10ea 0x23442080850112 0x226a1eac8b30f2a)))) (q (q (q (w 0x1264591840d9d96 0xdfc03481b103e2 0x25ec378806d065a 0x3524533877310a6) (w 0x21d443b8a85117e 0x22403d87c5105a 0x234420807f0e5a 0x206406e81370206)) (q (w 0x1b6c400804510c6 0x22cc46983d501ce 0x21041e8858f0a4a 0x368a036c795011a) (w 0x96c12f816303b2 0x2424698867504b2 0x21d432f86dd075a 0x218c40c87c5105a))) (q (q (w 0xdfc4e743d5808a 0x1b1c4bd86651a66 0x3bc02985cd0556 0x4e40f980df01c2) (w 0x234c036813b03ea 0x1043a983d51166 0x1f1441688750b1e 0x11443187951032)) (q (w 0x1d4c34488408083 0x226447d83fb06f2 0x218c40c804111e6 0xcec70b4041808a) (w 0x2341b083cd0216 0x265416882e51082 0x197c1f788b311a6 0x166c3a982ab01ca))))) (q (q (q (q (w 0x21d4479889907f6 0x218c3ca8819105a 0x36fc16043cd808a 0xfb426586a107be) (w 0x3942d683fd0b52 0xf562c780eb04da 0x16b42d484cb13ad 0x101419d846a87fb)) (q (w 0xdcc085433b8842 0xb3c16d8841011a 0x250c19d8853076e 0xaac32f866712ae) (w 0x21dc19c83fd04b2 0xfbc02288631032 0xd7a19dc3ed0762 0x10746b244e7811a))) (q (q (w 0x21dc1f683b713fa 0x214c4c183d10db6 0x1fc5fe86bc8a4f 0x238c293872d08d6) (w 0x218c42989830db6 0x21dc02283d50ea6 0x21d43ca80411126 0x149e1e883cd105a)) (q (w 0x32a2cacef91001 0x32e2d482570af2 0x172c1ef85a31385 0x99c6288519053a) (w 0x108c3b9889b0196 0x149c2ca841d084a 0x21041e8818705b6 0x218c4ca895709ce)))) (q (q (q (w 0xfb41d88b3d008a 0x19cc24983ef05a2 0x104449833b0cea 0x163c41688750f2a) (w 0x71c62840cb879a 0x16a42ed889b0af2 0x96412d825f1622 0x1f1443a82ab0552)) (q (w 0x16a411d82568a4f 0x334428c85328477 0x29da2cac3710b46 0xe2404d8e9712ea) (w 0x1464272877300ae 0x1f14416887510ee 0x2cf4293865f1166 0x169426588190f2a))) (q (q (w 0x6ec2e640579126 0x34e40f980df01c2 0x136c0f941bb80fe 0x6ec1c4808d06c2) (w 0x15c44d82370a0a 0x99c62881c70b2a 0x119401a823b04b2 0x234c4ca80cb12ee)) (q (w 0x124c293865f0cc2 0x19dc36c86730d26 0xcec33a897b0c4e 0x1f141f683ef05a2) (w 0x163c43187951032 0xf341ea8753167a 0x20b402280411126 0x314202bc87710ea))))))) (q (q (q (q (q (q (w 0xc8c10782cf0af6 0x21041cd836b1d7e 0x1e5443b807b011a 0x31441078ebe8197) (w 0x27842bd839b0122 0x19dc19c83fd059e 0x4ec459865f0a4e 0x20b443a88770196)) (q (w 0x2cf402287951032 0x132c2d48df50ea6 0x149c6dc41bb8b5a 0x22cc2fa865f013e) (w 0x34e409d80f30c36 0x332c0dd872d00fe 0x39c36d824d0b5a 0x206402b80dd01d2))) (q (q (w 0x1d4c59e88630f2a 0x10444983cd07aa 0x21dc43a882d008a 0xdcc210846a8083) (w 0x3a407386da80af 0x6ee0568e4e81e7 0x176219dcc2709a1 0x26dc3ca436181be)) (q (w 0x4ea1c4c81901ba 0xf5603f83cd9b0a 0x6c1fd826301f1 0x1b425a852e8037) (w 0xa944a186b10dca 0xfe4020406d8fce 0xf2c036c06d08da 0xe3c44982cf054a)))) (q (q (q (w 0x230445783710736 0x3cc07280670ea6 0x218c43b888511e6 0x210403f872d008a) (w 0x11963ca87e7011a 0x134607980671469 0x15e42bb827d158d 0x226c3b98d591786)) (q (w 0x2ac71481190b52 0xdc4479846510a6 0x23042688bc1115e 0x374022886310ee) (w 0x1e54400824d0362 0x16c02f80e501ce 0x1196079806700c6 0x127c2738371025d))) (q (q (w 0x1cb40fc8795110a 0x13463f388190406 0x124c2c6801b02fd 0x7fc551862d09a2) (w 0x1a3432f81f315ce 0x186c45986050c7e 0x23469b86090c32 0x3943a984651082)) (q (w 0x1f1443a88010f2a 0x1f9c40c804510c6 0x37d200dc1b101ba 0x6340f8446584ce) (w 0x19cc08983a489a3 0xc45dc858f049e 0xcb4197885308ee 0x1f144168493146a))))) (q (q (q (q (w 0x22403d80f301ba 0xa943ca808d1082 0x23ca018c7e71126 0xf2c018888500da) (w 0xe3c44982cf054a 0x21dc1b8839b072a 0x3943a9804510c6 0x1e543f3808d1082)) (q (w 0xfe41fa80408063 0x1b63f3804510c6 0x72c13981050cb1 0x7c4519822f1a5a) (w 0x25cc4e682ab0552 0x1adc24c84b71192 0x11b4475812d0d7a 0x17ac0dd8d7c820b))) (q (q (w 0xa0440041bb8112 0x97c0dd816304e7 0xaac1548137045e 0x21d4464861f0c0e) (w 0x1f9c40c87c5105a 0x1d4c036809b01ba 0x137a0ddc79501ca 0x6ce0d984f9092a)) (q (w 0x44c46b840d10a5 0x1f14416887510ee 0x2b433643958206 0x115c07b40ad87b2) (w 0x96c6e443a59212 0x21d41ca80ad074a 0x37440c87c5105a 0x210404480f30092)))) (q (q (q (w 0x6ec35e8469011a 0x1d4c3f382a500da 0x114431879501ca 0xf406880f4815b) (w 0x58c2f58d7d0cea 0x197c155825b04be 0x4dc30c88b30c0a 0x1b5437381b3015a)) (q (w 0x4141c1837f0376 0x20b443a82a500da 0x206402288630f8a 0x3943a9809b01ba) (w 0xc435a888d0112 0x1f9c046884101e6 0x32c351409b8f2a 0x238c6e38c2d008e))) (q (q (w 0x2214479809b1126 0x39407480f3008a 0x1e543f3808d1082 0x1e543f3803101b2) (w 0x224c152806c8063 0xdb41b8839b08da 0x114431809105ca 0x3943a980f30fce)) (q (w 0xc409d88b30d62 0x363a023c79501ba 0xfec1fc809b87ea 0xd74236846b067a) (w 0x26e1fd809a815b 0x32e07b823515dd 0x19cc1318b210712 0x18143f388190f8a)))))) (q (q (q (q (q (w 0xdcc04d865f0c32 0x22cc35880ad06ee 0x37409d861b0d1a 0x11c42080310f2a) (w 0x218c07287530926 0x34643a882d008a 0x9641318df51131 0x34433a83d901ee)) (q (w 0xdcc449809b08d2 0x2104056837906ee 0x20b443a8493008e 0x1d4c40c804510c6) (w 0x1a3430c860501ca 0x4ec45986b10c36 0x11e3ca80dd0062 0xc9c46d83fd1125))) (q (q (w 0x96476584191082 0x3dc44d811f15aa 0xf6421588530ee6 0x1f9c43b841f085a) (w 0x1814072875301e6 0x107402388f30c32 0x4ec45986b108d2 0x218c3ca80dd0062)) (q (w 0x72c1e6409b808a 0x97c57781631272 0x32c15340ad84b6 0x1f1443a80ad0712) (w 0x3943a987e71032 0x22cc32f86190c0a 0x1e5406e80310276 0x16a42bb889a8197)))) (q (q (q (w 0x214c1918423059e 0x24412c88e306d6 0xe0c42080f91126 0x19d4177837705fa) (w 0xdc419f809b0196 0x21d443b846d08d2 0x3cc0228863105a 0x186430280e50ea6)) (q (w 0xc409d88b30d62 0x11c479879501ba 0x226c6a185b48137 0x157c19c82cf0aee) (w 0x16a42ed86750996 0x96c05682a30b5a 0x20b443a887704b2 0x4ec30b89770f8a))) (q (q (w 0xfd41fc80dd0062 0x7ec0ff804510c6 0x1b415288931032 0x1e5407287530136) (w 0x2b602388f30fce 0x24429c8ccb1d7d 0x218c1b883731082 0x238c42040cb808a)) (q (w 0x108419e885306ba 0x11443180cb08d6 0x186c34680e901e6 0xc409d88b30d62) (w 0xa9444981f901ba 0x3943a9809b00da 0x7b2065c7e70f2a 0x226c628851900de))))) (q (q (q (q (w 0x1b4c2ed8b11044a 0x2b4153827d0196 0x7fc0fd8893167a 0x26c03681f9054a) (w 0x22cc32f804711e6 0x3943a980310276 0x1f14416887501e6 0x1f9c40c804510c6)) (q (w 0x6e3ca801b01ba 0xf2c20f893b10a5 0x19dc44d89ab151e 0xdc473a838511ae) (w 0x1d4c036846d08d2 0x21dc07980e901ca 0x176c0228863105a 0x24dc0c6822f02c6))) (q (q (w 0xf540e587c51a72 0x21d440c8dbd0406 0x1fc09d88b30d62 0x3743f3801b0e5a) (w 0x10423640318f2a 0xc415d82bf0702 0x1fc09d88b30d62 0x1e5400d872d0406)) (q (w 0x2064022886301ba 0x640cc401b8fce 0x940c68bb48033 0x7d40f980b100a6) (w 0x187c4b9813b0272 0x306c7364031845e 0x173432680df04ca 0x20b443a85d50c42)))) (q (q (q (w 0x2062023c01b0f8a 0x385423e406f84e6 0x6e444d888d140e 0x6c43f388191822) (w 0x1d4c0f888991002 0x1f9c12f818d04c2 0x206446482ab12e6 0x2b66a488008137)) (q (w 0x26c02385d511d6 0x234042884100de 0xaa411780310112 0x1f1441688750556) (w 0x1af446487e71032 0x32e022886308da 0xe6c068c1f9025d 0x20643f382030e5a))) (q (q (w 0x3ce1e18a8a81b3 0x8d407d82f70079 0x1804071825b054e 0x173400485e51546) (w 0x4e4058802700aa 0x23469b84e706ba 0x80c0ff80d91082 0x187c30389950196)) (q (w 0x11b435e86b11192 0x218c3e2882d10ea 0xf63f38819008a 0x8ea065cd43178d) (w 0x2d4416740e3806a 0x3d628c851718a2 0xf473a837101a1 0x3d2068c04510c6)))))))) (q (q (q (q (q (q (q (w 0x3d626684cb10ee 0x6e43678ab91251 0x379c20f865910a6 0x11443185db0cee) (w 0xaa411785af083a 0x1f143f388190556 0x226207dc875105a 0x984628875304de)) (q (w 0x41640c818904be 0xc3c18a841910a5 0x72c49484e10206 0xc436a810501f6) (w 0x20b443a82ab0552 0x1f9c04688190f8a 0x107c08d40fb883a 0x176430586771bce))) (q (q (w 0x2c401280530012 0x4e40fa81f31232 0x197c45988d31a6e 0x142c28c888d01f6) (w 0x218c3e2882d10ea 0x13cc3f3808d008a 0x9402985d881f7 0x4e40fa81f30162)) (q (w 0x23445988d31a6e 0x46e6088800820b 0x226c6a181050cbe 0x1f14416887501f6) (w 0xdcc1bb87e71032 0x114431803d1082 0x97c47440fb81a2 0x21d41eb8b110ee6)))) (q (q (q (w 0xaa402288630f8a 0x226c6a188190556 0x21d4154827d0b8e 0x20640228863105a) (w 0x1aa423e412f883a 0x24644468bb3140e 0xf2c20f889b0ba6 0x2c401281b100a6)) (q (w 0x7cc33b8de71a86 0x41469b813903ea 0x4bc32f88b311a6 0x20b443a841d01f6) (w 0x23473a83710f8a 0x21041b983770fce 0x3440228863007a 0x232401882aa81f7))) (q (q (w 0x3ec23489530d7a 0x21d4420808d01a2 0x11443187c5105a 0x4da068c7e71032) (w 0x26c02385d5015a 0xc40378089010a 0x3644a982ab045e 0x11a435e88c90c3e)) (q (w 0x218c3e2882d10ea 0x3443f38819008a 0x1be00d8c1a808f 0x16b204dc79501a2) (w 0x2b647985c701ea 0x26c056811b1135 0xaac154825904fa 0x1e54023841d1032))))) (q (q (q (q (w 0x2f3424e81f08137 0x35944e0888d0372 0x221423e88d30fce 0x214c40082851002) (w 0x206402288630846 0x2d4c20540fb883a 0x224042836b061e 0x245c45f811900f6)) (q (w 0x46e4ab88b3083e 0x99c135851918a1 0x2b647980ad0b8e 0x14cc2668a1518a1) (w 0x16ec2d2412f8b7a 0x2b409780f50333 0x107447980fb1136 0x11dc5748c50815b))) (q (q (w 0x12fc28585190dd2 0x1bc05640f58d52 0xf41b8809b0cbe 0x3643ca804701a2) (w 0x1b201ec79501a2 0x8ec136875301b2 0xb944798b3d030e 0x6c1e883ef07da)) (q (w 0x132c29c4047807a 0xac03a802d05da 0x8ec133826d18a2 0x1141f783ed006a) (w 0x7e44798b3d0036 0x20643f382030e5a 0x38c1f6402b808e 0x1d4c136803587de)))) (q (q (q (w 0x23cc59e802b00da 0x1a5a015c03d0036 0xfcc020406f81ea 0xfb4037889907ee) (w 0x6c3f3804510c6 0x214c211845a80df 0x143c167888d076e 0x11443188770a36)) (q (w 0x32a04dc01b07da 0x314411285db1d92 0x218c3e2882d10ea 0x14da056c819008a) (w 0x11c420808d0136 0xfbc16f87e70f2a 0xac00d806f03f2 0x9a40d7409b807a))) (q (q (w 0x214a065c1830986 0xb3c40083b71d76 0x360c29b8517111a 0x1e5443b80ad1136) (w 0x7fc24980471082 0xb7c1f683f703f6 0x1d4c065801b07de 0x218c183889907f6)) (q (w 0x1f9c101872d008a 0xf403781f91032 0x9c444d40ad8056 0x1bc0fc80ad0136) (w 0x2f2015c03d0056 0xfcc020847b09ca 0x2fb444c859b07ee 0x6c02288630462)))))) (q (q (q (q (q (w 0x14640b887e7007a 0xaa401886908083 0xb4432f84e70556 0x20b443a83ef0216) (w 0x23400d88190f8a 0x214a037c7950fce 0x42c1db86b113d2 0x6c022886307da)) (q (w 0x1e5404dc7e7011a 0x1bc101872d127e 0x1f9c023884106e2 0x2b643b802b1032) (w 0x19d205ec5771609 0x8944298aef00ae 0x42c62883b70d62 0xfdc3a980cb07da))) (q (q (w 0x10405e889907f6 0x20b443a80ad1136 0x6c02288630f8a 0xf2c0fc8795011a) (w 0x1bc101872d127e 0xf4023884106e2 0x21dc01588190fce 0x13947148772807b)) (q (w 0x99c5868c5110a6 0x21dc2bb85a91592 0x2cf41b8804510c6 0x10404d889a8083) (w 0xe8449f803d11e6 0x1bc101872d074e 0x2104046802b06e2 0x206443b8795008e)))) (q (q (q (w 0x79c183402b8fce 0x143c118403d8d52 0x6e460888a08083 0x26e0cd8ba0808f) (w 0x2102056c4d11551 0xde403740cb9836 0x224c152804510c6 0x6c06587e70056)) (q (w 0x8ec0d1833a80df 0x1d4a065c3ed0b5a 0x6c065826d00da 0x1f9c0158893054a) (w 0xd5a068c06f11e6 0x214c28e8077063e 0xf7c2c0811b059e 0x1cb414688010f2a))) (q (q (w 0x11a44898371083a 0x197c333894308da 0x99c135890918a2 0xfb416d80cb04b2) (w 0x1f14416887707de 0x1f9c40c804510c6 0x23cc01588930036 0xaa203bc0d100de)) (q (w 0xc646482ab0062 0x32a068c4990a55 0x1af423640cb84da 0x1e54036808d0062) (w 0x20643e2882d10ea 0x21041bc87e7054a 0x1d4c449886300ee 0xac03788f30196))))) (q (q (q (q (w 0x262a015c0450036 0xa5c698404586f2 0x1be10388b080db 0xf203bc4230809) (w 0xb4427340d9872e 0x3d608c87ec81c7 0x9ea07dc07b0ca1 0x9e2085c1b9042a)) (q (w 0x169208dc1d9039e 0x68e582812f93c2 0x6be354849112e1 0x10ec4b284710f7d) (w 0xc3c0818a5e8367 0x29ba0ddc41316e2 0x104c5b8830f0206 0x7b628c8ba883cf))) (q (q (w 0x2684574853f08ed 0x2ac448b4225899a 0x2f40d742658232 0xdc41ae41af960a) (w 0x186c20e868d08e6 0x9a618a81391cae 0x199c4a185cf08d5 0x1c7c41a87d713ba)) (q (w 0x318c6e181af06e2 0x202467b8519007a 0x2c142bc8225017a 0x1eda137cdf504b2) (w 0x4c007851711e2 0xf43548ccd002a 0x12442bc826f13fa 0x3e58280bd044a)))) (q (q (q (w 0x15e4628858b1a3d 0x16b42d28519167e 0x314200ac9a10a66 0x1e9c68f898f0b16) (w 0x351c28c8225999a 0x892137c015099a 0x89600a84cd1a8e 0x162c3c789b11271)) (q (w 0x88c12b80dd0036 0x2f0c547806900f6 0x168c167832306ae 0x7e42e18c6f0aee) (w 0x14dc0ee8aad03ca 0x9bc11285bd02ce 0x39146a380150996 0x9bc11285bd18de))) (q (q (w 0xd2c04a836a8037 0x170c2e38577059e 0x6c00884cb1a8e 0x8942de8015041e) (w 0x2a7c47b826f0a6e 0x2d647214015801e 0x3d423587ed0d62 0x204c4058761101a)) (q (w 0x218a00dc27d0f02 0x1da43fa838b0b16 0x250c235884710ba 0x6c153865f0cce) (w 0x27f4586857704fa 0xe341c98371193e 0x6e0078015072e 0xa9a0ccc5310331))))))) (q (q (q (q (q (q (w 0xa7462b8d11128e 0x66413e83710036 0x27f200dc015072e 0x7e465a81999bf2) (w 0x79613e8c570552 0x23240f281730331 0x7961b8846b0d7a 0x9640f2885b0331)) (q (w 0x6e00a83970036 0x2ec44fe85311809 0x5400d839312fa 0x35d200dca9f167a) (w 0x2b242e041998922 0x5400d841d0332 0x6e2858bb0802b 0x66627483491671))) (q (q (w 0x16942e084cb12e9 0x169426585c1011e 0x2a7c67b85191072 0x15ac71d408f967a) (w 0x3e0078015011e 0x14e2047c20d0a59 0x31942c241e58986 0x9be25085a4844b)) (q (w 0x814484808d1495 0x9ce0b8851e84e3 0x105a152c90f1015 0x10a057c413015e) (w 0x684050802901fe 0x16b418684ad06da 0x2d72014c4c505ba 0x222c41f89f5062a)))) (q (q (q (w 0x3a437140438e56 0xa943f940a181ce 0x214408c87fe81ff 0xa9610281f08343) (w 0xac415a84dd1051 0xafe2c5802a8577 0x13aa176c5dd15c5 0x28320efc5c703be)) (q (w 0xe4c4fe897517ae 0xe1c5a5813885ef 0xcac6c5430d80fe 0xd5e06088e6867f) (w 0xd0a176c2ed1a61 0x22ec387434383f2 0x34ec1e74381841a 0xe2e1be8e9a8713))) (q (q (w 0xe4e15489511ae1 0x4921cac2051465 0xd2465343a193aa 0xf2e1ef83c8874b) (w 0xf3e40b8de10551 0x1e221e5c3cb0b51 0x268c53443d7992e 0x8141c943f39a6e)) (q (w 0x211441a88091066 0x32ec43043f7907e 0xcbc23b43fd93ea 0x297a206cbb9146a) (w 0x20d442f8457862a 0x11ee211859e88b7 0x54608c81510271 0xf224ac8b31a81))))) (q (q (q (q (w 0xd7a268c1731aae 0xbec04d44db86fa 0xd241b644dd8a56 0xf543cc44df86de) (w 0x3aca270ce7d0e62 0x15146b844e58212 0x25dc13b85059df2 0x46430b895d1332)) (q (w 0x2f9a28dc423122e 0xb94200451f81ba 0xb142bb8d7a8803 0xb141db8b708a4f) (w 0xb8617082ce8a63 0x8e20f0c48f03c1 0x12965d583c1094a 0x38ba29fc1011355))) (q (q (w 0xb2456e4545840a 0x16062b585548af7 0x2b5a014c3910051 0x110c4f245858592) (w 0x149e16685268887 0x3b022cac9ad1615 0x10a4787459f935a 0x16e61628eea8b43)) (q (w 0x1482298c2cd0a61 0x351c52045219a8e 0x16f664f8b728b77 0x2a522e1c97d1761) (w 0xb1475145cb858a 0x6fe0a781be8b9f 0x2dea29fc00b0a7d 0x327c66945d3993e)))) (q (q (q (w 0x11e0e780468bbb 0xc3218dc4890635 0x20c1c5430d840e 0x6ee4ba81ba8717) (w 0x172a032c58f00c9 0x39406542cd859a 0x608c80008197 0x1fc10188bb0271)) (q (w 0xf5610183d48b97 0x17962e2835318dd 0x17ae45789bb06d5 0x12b22fec55107d5) (w 0x29d2300c4c3138e 0x330a302ce230212 0x2d722a6c40b0a9a 0xd644238d050232))) (q (q (w 0x10644aa875e8c0f 0x182e1ff841d0866 0x11ca308c58b10b9 0x181c391461982a6) (w 0x188612485588c0f 0x59e07480e702cd 0xc2a2adc56d0ab5 0x202c406880912ce)) (q (w 0x1e2455587968617 0x18b63dd84068c4b 0x6d614281b5122d 0x66429b8e1f0a65) (w 0x2012326cc3d0a1a 0x1e6444888571d76 0x98c4014653908a 0x1f7c390466b8e7a)))))) (q (q (q (q (q (w 0x19b638c871b0e62 0x1dfc3cc87df0f01 0x4643f846898f0e 0x2142349c7851066) (w 0x46466040438086 0x33f453a8cfe8d2b 0x217c30387f48d3b 0x3bca303c789106a)) (q (w 0x25bc57146a18c9a 0x116c42346b99b4e 0x9c4430445b8f12 0x24a2367c789106a) (w 0x2c2236ccc411a76 0x19b20f4cd6903d2 0x330a336c72313ea 0x1e1c3bf8ce50372))) (q (q (w 0x374401846db8f0a 0x3a1404680e10272 0x2f1c35e82910c3e 0x1cf471e84231d56) (w 0x1fc43cf87ef0fee 0x1c4a37dc58f0fe6 0x1c1e3c08793041a 0x6c449446898d12)) (q (w 0x1cb669a87888e1f 0x20fa3a9c4231089 0x1cfa3b9c793011a 0xa5c402477d87f6) (w 0x32423dbc9af0ebe 0x1d4c41947bb8ae6 0x1ef614288d88ea7 0x228c09d8de309d9)))) (q (q (q (w 0x1e943c0871b00be 0x1ec016837111fa 0x205c408836f06ce 0x3741f583c50772) (w 0x13c23dfc80907de 0x3b320f0c4e903c2 0xe5c46047c5865a 0xa405484728f8f)) (q (w 0x12fc1cb857b160a 0x2a655984ec8053 0x15ee223896912e9 0x1f2e40b83791011) (w 0x1ffa3ebc33116c5 0x56c2ae47d986f2 0xfb420b8b950182 0x23d41e080330662))) (q (q (w 0x11b41bb8d428fbb 0x1c0df47e788d2 0x98c3cb40078c8a 0xbe40e941bf8e6a) (w 0x27f4530870483a7 0x145c2e342f985b6 0x9e23f4cbc3059e 0x1e5a400c5b713fe)) (q (w 0x36da40ccc9b04da 0x24c01187130372 0x8e42ae482d80f6 0x100611083c50802) (w 0x124c3cc8239131d 0x8b40bf87970b6a 0x18bc10d815f17e6 0x2dc00485d10c8e))))) (q (q (q (q (w 0x25dc13a8279042a 0x197c33080210c9e 0x80c15489f30c76 0x14f43bc87830372) (w 0x12438980230f22 0x2dbc22a4009883a 0x2b043c387990eb2 0x6e43c68a3912ca)) (q (w 0x1d620afc77f0f22 0x1e1c1878143021e 0xb1416d8edb06d2 0x6e4049815f0586) (w 0x10743bf87910802 0x1afa087c0230732 0x43c35a82e711c2 0x29842fd410f8732))) (q (q (w 0xb9458383dd024a 0xd4c276800882bf 0x259456082cf0f6e 0x1dfc3c0853f05b6) (w 0x24c462878d024a 0x23841e886bf00c2 0xdb41a58a368013 0x11563c6812506d6)) (q (w 0x5ac46e85b90011 0x1dfc3db882c82d7 0x14fe3c884010f02 0xbc560896502d6) (w 0x11520b5c78d1472 0x1f8c58345b98b72 0xb9451a836d0722 0xe463c685b911ba)))) (q (q (q (w 0xe440b582c50011 0x157c65587808013 0x23742d685a504b2 0x1e646958bd50eb2) (w 0x28e421c8437087a 0x1e34004802f0876 0x2f8462a4009883a 0x2432b84bf09a2)) (q (w 0xfb4251823a82d7 0xe46072826d07de 0x255c4bb80fd0efd 0x4cc32f86610c9e) (w 0x5ac3ca8bf70f26 0x1e0414b8a390f0e 0x25943cc8ac10eb2 0x57c4da416b8f1a))) (q (q (w 0x338c3ca802f1792 0x5ae3c68a3902d6 0x43c0a344a39baa 0x1e0414b8819005e) (w 0x1d644b287991472 0x43e251878d1582 0x13341678e6718a9 0x16a42d6856d0ade)) (q (w 0x43e251878d021e 0x2744017853f08a9 0x259451c810f0472 0x128c0b5878d1582) (w 0x128c004816b11ba 0x11443b58964821f 0x115667e8e8e82d7 0x6aa251c4c512c9))))))))) (q (q (q (q (q (q (q (q (w 0xa0c40441ab8ad6 0x6e441e453f8eca 0x16e60a187208adf 0x13ba323c8bf0e89) (w 0x34ec018476b8356 0x205c3e088711056 0x125624a865e8f1b 0x26d23cac2050a59)) (q (w 0x23dc2fd836d00c2 0x11ac0e984688bf7 0x197c35882a9054e 0xa0c30b88b30c1e) (w 0x2066518802e83a7 0x77a416c53d17f1 0xd4418341df8a26 0x165c69948418462))) (q (q (w 0xc04480852e8b2f 0x3543fa430185fe 0x214e3b48789101a 0x13ba431c4990135) (w 0x25fc0d58c9f047a 0x34bc51d423d9ad2 0x114c6bf48758772 0x193634c864c88a7)) (q (w 0x185c4bb87e50fd9 0x1d844058781169e 0x2884565847f083a 0x143428582cf103a) (w 0x1ec40884ed09e6 0x2cb223fc39706d6 0x39c1dd81c50a1a 0x2b6423f87c702ae)))) (q (q (q (w 0x9e223fc811072e 0x161c40d47c79682 0x21de4c187a48fcb 0x22160168a3100c2) (w 0x1743d280c114b5 0x1e92442c02d110a 0xfb4016888d81ce 0x224e01687a5078a)) (q (w 0x206c239844f1add 0x11fc3df83650b12 0xd961ac88131022 0xd9438282db0f7d) (w 0x3d4186436586b2 0x8c442880b102e 0xee455d444f8e36 0x20443dfc2cf08ff))) (q (q (w 0x113c6a687051c82 0x13b42798365101a 0xb404a88c500c2 0x244449402d8f02) (w 0x7a411e402d805a 0x142c5db8ef280c3 0xd96046878e847b 0x197c45989c90271)) (q (w 0x1e3c3b6888900da 0x28c4f385ac80db 0x32a417185390a1e 0x1b44418ee50996) (w 0x220a227c86b024a 0xb8c4408c390b3a 0x1ec22742e39112 0x10dc20e812505c6))))) (q (q (q (q (w 0xa5c43584391472 0x10f43b6843b1112 0x10ec1b2806c85c7 0x1b6171883b087a) (w 0x1b444184cb1dc5 0x28e4444876d052e 0x1074435843b087a 0x13a452b84f080db)) (q (w 0xb8e08c840a852f 0xd96101807f0061 0x113e395807f0f25 0x2222278c56b0bc9) (w 0x21a442e87fb009a 0xd6400a45e5904e 0x302c45a88be802b 0x20ee1e082be9023))) (q (q (w 0x4b2449c9fd066d 0x29dc14f4899840a 0x2304276489b8b8a 0x230403448a1865e) (w 0x244547832300e2 0x1c628784ec80d3 0x228e3c989890f01 0xff2453c9451815)) (q (w 0x2f72454c37108e6 0x27ac16783030bfa 0x2c144d082cf1806 0x12fc65a8841168e) (w 0x333c6668c3a8607 0x210626f82ce8bfb 0xbc2fdc2e50bf5 0x22c476189fc9163)))) (q (q (q (w 0x133c0e248b7805e 0x7161c68d4d0642 0x69626681a50b59 0x22e64b883a31dcd) (w 0x2b7a45dc2c51dcd 0x1ec46348d19dda 0x239e4c4871091b3 0x197437a804d0f49)) (q (w 0x1abe4b186e30d5e 0xee41728c0f1081 0x9bc1f542e5960e 0x188631085aa84df) (w 0x2106167855b07d5 0x179a01bc03700f9 0xcfc4e0407d8ba2 0xc3c20e8b26867f))) (q (q (w 0x104a2f3c41b082e 0x22cc18786b11662 0x179c081813914be 0x2c408b80188bcf) (w 0x4e404f8a97052a 0x25dc4ee82a90276 0x1acc464861f0bf2 0x80c211846b0d7a)) (q (w 0xd04481401980fe 0x23a64af8e228683 0x4f400d48f19d62 0xd861b086d2827b) (w 0x1dda09ec13d1b05 0x3a444648fb8102 0xa866e182a0911b 0x2342480c5890ea9)))))) (q (q (q (q (q (w 0x28842398c190772 0x104417c87389207 0xbe616282f88823 0x1d343a58903057d) (w 0x1cfc6f68d36920b 0x296c06e87430e76 0x1cd4017843d0e66 0x132c5fc85ad04b2)) (q (w 0x1d5c3a5890502a6 0x10445fc49059186 0x51a486c74b058a 0x117c5a2836b0146) (w 0x16fc5108ac1059e 0x24141cb88f7121a 0x1bf2051c8c30e96 0xf8c1f685a90492))) (q (q (w 0x241451080a307ba 0x28e3a682bf1186 0x22da22fc3970bf5 0x13046e746fd913e) (w 0xf7437e8bd91472 0x3a4a37ec47307d6 0x28e4458802b17ee 0x1d2c23986fd05be)) (q (w 0x23ec39e46fd8146 0x117c3a1873f0e6a 0x1bf41d487110146 0x344c6fa82590eae) (w 0xd5c39c48b18146 0xedc1f680330b3e 0x25c445887451472 0x1bf41ce83a30e96)))) (q (q (q (w 0x187c3098ce09163 0x3bc43a2835b0d22 0x3743a1874b0e9e 0x23ec23c8bd091f7) (w 0xee41f683eb05a2 0x25c41d187111162 0x117c37e83710752 0x22da051c74b0146)) (q (w 0x2bdc48a43a38876 0x10421d1c3a31832 0x1124238802f11ee 0xe8c48189650876) (w 0x1d32208c74b0146 0x1ce215fc411057e 0x167c1f680330182 0x30641ce83b70a62))) (q (q (w 0x28c3a5843b08e6 0x306405e8e928183 0x28c3a58b3b12ca 0x1044060802b057e) (w 0x18425189a08147 0xbc21b8bd48183 0x1144508415f82be 0xa0c15187330a5e)) (q (w 0xafe39f80a30ea2 0x7c02782191b99 0x388c758839d84f2 0x154a208c109150a) (w 0x12c44f685a51d3e 0x11cc10683711646 0x1ccc0a180f10e22 0x197c459864f0822))))) (q (q (q (q (w 0x1cdc3ab82850266 0x28c3a8874b0e82 0x161c3aa87350e7e 0x1046015858b0e9a) (w 0x1d441068a1b0a59 0x8a224c73f0146 0xdc422486e706ca 0x114414e871108e6)) (q (w 0x1d243a087370286 0x2a7c67787350e7e 0xe7413b44499802 0x22cc3278a851c46) (w 0xa0c08481330cbe 0x1d5420884490e66 0x1cdc2c585870e9a 0x1cfc05187510e82))) (q (q (w 0xe7639e802b0e6a 0x10462c284790d35 0x10ec0af89b5005d 0x234c606415f889a) (w 0xc3c32f84f30172 0x1b9c1ae85f10f2a 0x1c4461f83650d22 0x13241b88c790e86)) (q (w 0x10443aa815f08e6 0x1d243a087370182 0x1cf41ce8bc90e96 0x1cfc39d82050e6a) (w 0x296a0afc0a30ea2 0x369c69b874501ba 0x3741e086468823 0x10443a18c1b160e)))) (q (q (q (w 0x1d5c608865f1166 0x1cfc39d820502be 0x1d441ce873d0e6a 0x107477c415f8146) (w 0xe641f683b108e6 0x349c45f871101ba 0x22cc39e87350e8a 0x23bc09b444992ae)) (q (w 0x296c2f180dd1472 0x1d2c45984490782 0x1d52224c39d0e6a 0x9644bf82bf0966) (w 0x304469882ab0eae 0x814224865f0dba 0x1d441ce873d0e7e 0xafe0af874d0146))) (q (q (w 0x8a224c15f1185 0x9242d642bf857e 0xdc463c88e6889b 0x1044011445f8eae) (w 0x1cd445982bf0e86 0x11ca208c39d0e7a 0x1d2c166806108be 0x1cf439f80a30ea2)) (q (w 0x1d34480815f073a 0xe04388445f82be 0x11cc3ab8c79050a 0x46422482cd00c2) (w 0x117c3a787dd0e8a 0x1cfc05187510e96 0x57c1ce873d0e6a 0x8ca224c2bf0e86))))))) (q (q (q (q (q (q (w 0x424094856507b6 0x1edc6088c0b0b6a 0x10ec21e87570e66 0x10740a9802f05de) (w 0x183438182bf0892 0x14f40af84110cbe 0x1d0439b873d073a 0x28c3a8874b0e92)) (q (w 0x184a051c7350e7e 0xaa094c0810cf6 0x10844bd415398b6 0x13c4015415f883e) (w 0x11142208bd48467 0xe765d5802a857f 0x210a0cbc1970055 0x105a040c72f0102))) (q (q (w 0xe5c1b543db8876 0x11262ae802a8823 0xa1e143821704ed 0x117e0178d2b1471) (w 0x1dd2238cbd30055 0x31b401544a38286 0xf432b85fc89e3 0x1c4c451877e8aa7)) (q (w 0xa1413b455d8f32 0x15d453945658232 0xa1428d4575956a 0xcb45048e728b0b) (w 0x184e23c8afa8c1b 0xaa323c9910f2d 0x14f411143c18782 0x87e10f802a8447)))) (q (q (q (w 0xaa2b9c5730055 0x155401545578aae 0x15662ac802a8aab 0x11da23cc4790055) (w 0x154401544778a7a 0xf2629e83c88aa3 0xaa2b5c56b0055 0xee401545718ae2)) (q (w 0xef61de802a8773 0xaa1dfc3bf0055 0xf1401543c7878e 0x15b62b6802a878b) (w 0x1bda110c2210055 0x28c4015467b8a7a 0x11f629e847c8def 0xaa37ec53d13d9))) (q (q (w 0x2c240154711963e 0x1ce658c802a8e67 0xaa39dc7c30055 0x14f45d94741956a) (w 0x1d5629e8bd88e97 0xaa3e1cb470055 0x264015469b8d36 0x228e4e8802a8133)) (q (w 0x2fda458ca3b0055 0x300c01548b78a7a 0x239e51f802a9187 0x2cea05cc0b90055) (w 0x227c01548ef8a7a 0x23de29e8abe913f 0xaa470c8e10055 0x178c01548fb97fe))))) (q (q (q (q (w 0x1fae3f5802a8bc7 0x16f22e9c53d0ba5 0x14f42bf45bd8a7a 0x103e29e840e8aff) (w 0xaa480c98f0055 0x3364015490598a6 0x243e66b802a921b 0xaa48ec53d1711)) (q (w 0x2f44015491f98de 0x169e2d3802a925b 0xaa49acced0055 0x296c01540c38186) (w 0x251657d802a927b 0xaa4a4cd690055 0x3674015495192fe 0x257e56d802a92b3))) (q (q (w 0xaa4b0cb570055 0x14f447947e18fc2 0x259e29e8e3a91e7 0xaa4b4c53d1c01) (w 0xb34015496b94e6 0x187630e802a859b 0xaa4b7cc290055 0x14f42214915922a)) (q (w 0x25d670d802a8887 0xaa4bccaf10055 0xbc01547d18fa2 0x25fe76f802a805f) (w 0xaa47ac8f50055 0x2f5401549879c06 0x177629e85dc9313 0x3234bc53d0d2d)))) (q (q (q (w 0x1604015400d8a7a 0x262e4d0802a8b03 0x33420d9c53d0365 0x3174015498d8a7a) (w 0x195e32b802a931f 0xaa1e5c53d0795 0x129401544d189a2 0x103629e840c894b)) (q (w 0xaa4c0c9810055 0x24015455b8ab6 0x7a60f4802a8013 0xaa36dc6db0055) (w 0x1dac01544ef89de 0x1f763ee802a8ed7 0xaa40cc8190055 0x6ac01547bb8f76))) (q (q (w 0x1f5e3eb802a8357 0xaa200c4010055 0x114c01541b5836a 0x2216442802a88a7) (w 0xaa420c8410055 0x188401548b99172 0xb96172802a8c43 0xaa030c0610055)) (q (w 0x21d4015447f88fe 0x26465f8802a90eb 0xaa181c3030055 0xb401548bb9176) (w 0x3c629e80f0805b 0xaa29ec9030055 0x30401543a38746 0x1efe3df802a8183)))))) (q (q (q (q (q (w 0xaa15fc2bf0055 0x154c015445f88be 0x15d62ba802a8aa7 0x1ffa015c6130055) (w 0x298c40a40cf819e 0x184e40587810fda 0x32c1c8c3910b59 0xc542a6490384da)) (q (w 0x266e0318dba8a9b 0x171c2e285170af9 0x16843b0457d82ea 0x25122d0c8151012) (w 0x14b22e2c6570472 0x1f7419a44dd89ba 0x267647a83c10692 0x1552063c0c70ab1))) (q (q (w 0x13cc3de45558762 0x265409449a183f2 0x10f401749ab9166 0x30643e1853c935f) (w 0x78c6af49b3935e 0x14640b981e9123e 0x7a61d38c2083c7 0x7a20b5c16b0b91)) (q (w 0x2f0c0f643a78996 0x172628c8173074e 0x26ee69882051b95 0x11a457083f51735) (w 0x26f6358870308d6 0x7640cd822f0cb1 0x2b8c4848d311132 0x273435e88c906f2)))) (q (q (q (w 0x21920cdcb010d6e 0x28f440e46599b56 0x1c0c5c849bf8f6e 0x21fa4e1c8c91383) (w 0x9f4142828302d6 0x5ae2478491058e 0x80c29d83a90e49 0x5cc0b7817503f2)) (q (w 0x814439848f091a 0x194459c886e858f 0x1fe4046816b0232 0xb2c24581bd1072) (w 0xb1c425848f091a 0x5bc62a8c570046 0x14020b5c17502e6 0x243a0b5c16b193e))) (q (q (w 0x122c0b584910b0e 0xa7a0b5cc9f10f6 0x294109429f888e 0x123c2468533196a) (w 0x169a163c17302de 0x3af442542cb848a 0x1a3c0de890f1072 0x5e416882a50c82)) (q (w 0x124424584a9094e 0x315c0b5885b091a 0x21cc0b9817502de 0x123416541bd858e) (w 0x6e40de85011302 0x123c2458cb910de 0x6f60b980230ff2 0x5d44be829f12d9))))) (q (q (q (q (w 0x1074570429f82e6 0xa944a5835a8597 0x20e40bc82d106f2 0x21ac60784a9094e) (w 0x1234245884b0b16 0x5cc0ba816f18ae 0xb1c439816b10b6 0x21bc14f80230372)) (q (w 0x5cc247848b1972 0x21ba0dec1bd0ff2 0x6f43e788ab0666 0x315c41284810ff2) (w 0x216c0b9817502de 0x5ae163887302d6 0x22047c387011d 0x5ac239810f05f2))) (q (q (w 0x3141e886bf024a 0x17ec3c7858b02d6 0x6fa0b7c16b024a 0x1e5a0b9c2590b52) (w 0x5cc2c38669145a 0x11cc1b883990e0e 0xf7c1ee8a210f26 0x3943c0816f0772)) (q (w 0x103412785a882df 0x17ec58283af0122 0x162c2c3878f0f2e 0xb1416483b907be) (w 0x3141e886bf02de 0x3940b7814a82e7 0xbe447f8eb682eb 0x92448041bd82d6)))) (q (q (q (w 0x23f4080424992a2 0x8e4124410182d6 0x1c243cb42498b26 0x17ec18480231316) (w 0x404472855d0492 0xcbc16783c90f22 0x1e243c08323065a 0x5cc0de879302de)) (q (w 0xfa406283d10d7e 0x23f41b4410182d6 0x5cc08081750122 0x3141e883e90d7e) (w 0x9044b1410182d6 0x1e8475b84ef0142 0x162432f83b90de6 0x1b0409d88b30b16))) (q (q (w 0x1e940b389b502d2 0x1ec0488a7b02ca 0xf4406280dd06de 0x13d40e0416782d6) (w 0x175424c86350a56 0x53460887f70ff6 0x13b424c8cde82d3 0x14b20b7c4e11112)) (q (w 0x13b41b384f306e2 0x2544488891911f2 0x6340e5816902de 0xf3412c822f0092) (w 0x34c44628095126e 0x18fc4e68a291212 0x4ec459865f0c36 0x92473e416980f6)))))))) (q (q (q (q (q (q (w 0x202c3f6802d0156 0x4940b483cd101a 0x1ec1e880dd06e2 0x22941b3816b1d6e) (w 0x254444b41698046 0x26dc456828504b2 0x5a440b87ff1272 0x8c69d807b01ba)) (q (w 0x307a0b4c16b1d6e 0x38bc4e6816f8f36 0x24dc1e6861b02f2 0x17ec3f083710276) (w 0x1ec06e83c102d2 0x8c69d83d1118a 0x5ac75b810102ce 0x17ec5388ba282d3))) (q (q (w 0x6e4684417382d6 0x11f42c587fb067e 0x5e40b9817582d6 0x1743aa8937079a) (w 0x8c04a8d3b02d2 0x59c1e880dd1d6e 0x5a60b5807b0202 0x39449c827d0269)) (q (w 0x204a09ac0dd0202 0x296409a881702de 0x5e409d861b139a 0x1642c58023126e) (w 0x59c1f083dd00ba 0xee406e807b0202 0x38a43b0405982d2 0x52a09ac80b101a)))) (q (q (q (w 0x59c072837100b2 0x52a02cc3670202 0x8c02c8d3b14b2 0x254080816701ca) (w 0xdbc080816707a2 0x25608c8ab080b3 0xcb439087191cd2 0x1fea00bc30f002e)) (q (w 0x52e684858b1232 0x38bc29785f110c5 0xee416789fd05de 0x5ac0a783710296) (w 0x1e8413287ae8297 0x36cc0a5832f0656 0x8bc18783b107aa 0x197c31f89cd1a72))) (q (q (w 0x17d404e81d71166 0xdc403f8e4b0c36 0xec400b8dbd0406 0x202c13287ec802f) (w 0x1e9438d832d00fe 0x5e18783b1002e 0x124c2068a7105c9 0x5c4da82470297)) (q (w 0xf4402c84df06da 0x5e06e80c50202 0x8a04ac095117d 0x1641e889a9002e) (w 0xf2c0a588f2802f 0xdb447e83b904aa 0x5c048824d018a 0x5e0b58059065a))))) (q (q (q (q (w 0x1e8404a883b0f5d 0xc3c00b89b50d82 0xec406e83d100b2 0xaa200bc101018a) (w 0xfa400b4059944e 0x26fc3db87ec802f 0x1c8c6ee846a818b 0x274c22a84068203)) (q (w 0x59e2b5828c8297 0x19320b4c4cd0b59 0xb3a0b7c63902d6 0x5ac493417382d6) (w 0x6f60b58964831b 0x2a22092c16b0249 0x5ac4b841cb82d6 0x9060b5874083af))) (q (q (w 0x2b32009c16b0025 0x5ac45b424982d6 0xb1e0b58b0c853f 0x2822167c16b15a1) (w 0x5ac56542e582d6 0xcce0b58bc28613 0x1e9a1b4c16b1781 0x5ac507436d82d6)) (q (w 0xe1e0b58c7886df 0x27f21e4c16b1831 0x5ac3f143cb82d6 0xf760b58a1c87ab) (w 0x2e721f0c16b19e9 0x5ac3bd43e982d6 0x12060b58978881b 0x24ea1ddc16b0775)))) (q (q (q (w 0x5ac4c4448b82d6 0x123e0b58a38891b 0x24fa248c16b1581 0x5ac0f344a982d6) (w 0x6e0b5801a83cf 0x6ca0ddc16b0375 0x5ac47e41b382d6 0xbde0b582f6899b)) (q (w 0xe8226fc16b199d 0x5ac30c43a182d6 0x13be0b585ea89c3 0x1daa170c16b05c1) (w 0x5ac2df450182d6 0x15760b587e88a77 0x1f12014c16b0051 0x5ac35045a782d6))) (q (q (w 0x17ae0b588408b7f 0x224a2fac16b0bf9 0x5ac26445fb82d6 0x17f60b588b88993) (w 0x30219fc16b067d 0x5ac29e40c182d6 0x117e0b5845e8a7b 0x1efa1d1c16b0745)) (q (w 0x5ac15f461982d6 0x3c60b580f0857f 0x4f22bac16b0ae9 0x5ac2a9413d82d6) (w 0x18360b5860c8aa7 0x26ca17cc16b05f1 0x49c035416b82d6 0x17dc2ef809d0272)))))) (q (q (q (q (w 0x19042cb81f480d7 0x189c2f786c900d6 0x121c27c84f70cee 0xc041e9852d0a5e) (w 0x1f463f4127840e 0x27c0a680250162 0x2ff40fa813b0272 0x1b9c4b9861f0bf2)) (q (w 0x81c489846b024e 0x18c424c817e80fb 0x94058818f0bae 0x4e404f852f029a) (w 0x17e44e681f50276 0x1af435b89730c3e 0xfa03ec20700fa 0x674076806b0bd2))) (q (q (w 0x11ac296852f03b6 0x27404f813b1226 0x17dc2ef89430dba 0xfe103864111a6) (w 0xfc035c9190fdd 0x1f415c8005056e 0x6e43f74005840e 0xac431e8a1909c6)) (q (w 0x306a01fc06b056a 0xb8a035cb07002e 0x1da03ec2b30562 0xfb203bc2b30562) (w 0x178c1b7409d8a3e 0x1652076c3c10656 0xb7c32e848f0fba 0xf04552889f1306)))) (q (q (q (w 0x63e3998830824f 0x209a0cec589105d 0x93464e41db8b12 0xf0439d83ed0c32) (w 0x49e0938827033a 0x197215bc43f059d 0xdc404e42b991c2 0x40c5478783083a)) (q (w 0x208c19689ad0dee 0x1f5204ec3c1024e 0x1e0c49e80dd07e6 0x27440f82b1055e) (w 0x24344c1865c813b 0x108c575409d813a 0x13441b8882300ee 0x2cf441885f50aa6))) (q (q (w 0x208425f86571316 0x2f2432e4127813a 0x8841b68c4b0386 0xb8e23c8aa7043e) (w 0x107421183c91045 0x5c465c84f314fa 0xa1417188b1120a 0x201c15982b11062)) (w 0x49c3f7809d1042 0x25642df412788f2 0x49e04e8479024e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,492781045625923436017268661065435272437774),(2,2292177233700448645677644880396298),(3,2312457168329683110406533138440232),(4,1080987620459036702),(6,69521278363136448215449715),(7,139104932995150),(9,98967590600843),(10,139104932995279),(11,14161666199),(12,170157800778035604002412226907182364614673),(13,9335137998013873062076),(14,139104932995102),(17,46),(20,9187564045425673248975),(21,1121525515335147634),(22,8671005656366835449920),(23,121510666289266),(24,8782530966338704686193726175043598),(25,1720455),(26,1121522763401855126),(27,82209907568657337927475207),(30,1121528813870252205),(31,481921996989784078),(32,9187564045425672847533),(33,4868357726708844335851576957853722),(34,4169401058206027399182),(35,7383589410300383460056998363914283),(37,9298276029012974174258),(38,2535581007247792759327058047754287),(40,827043686533867342118183862342),(43,1585320401255915597),(44,1441283831818100796),(48,139104932823154),(50,126452830773345),(52,936862535705043083),(53,1892559),(54,616563661100777467167625453615),(55,11142342353119804121105),(56,1085496716369961130),(58,554660008236503444125805297800),(59,1558314197057232963),(60,9334975834338937225364),(62,1558295503346032671),(64,9150512881256066441231),(71,13577312604388260847633),(73,932325396946477086),(74,3357676757270472679446),(75,1062978718233100426),(76,1139527814250438770),(77,297137347494716231541116469282),(78,14697775171),(80,131951529902192),(81,15100739608),(84,1062978718233239690),(85,37782510941179011878084630),(86,50180425894265383641185104880162127906),(87,990912328638890130),(92,1062978720179503218),(94,1139547611097522389),(95,954879131560116373),(96,1139547610426384498),(97,128107802738802),(98,16912711741),(99,1098993768202395762),(100,1085496716705276043),(101,136905305669785),(103,131951865233469),(104,13577312604388663361575),(105,37782326473739374294351901),(106,2398342468350616248334),(107,4169432579004432842799),(108,9187564043226247192749),(113,12323321301549594304543),(118,1139539913039536242),(120,1040455223813054579),(121,1040451924338589843),(122,50032074285083),(125,43223045924703183296651290),(126,940939013525403965817992208413),(127,1441271737995706424),(128,106394770294026689950908432),(130,1022662088029662530512739385375),(131,12323713114717175406606),(133,11585361481450729627674),(134,1121528814205796553),(135,123709890822174),(137,122407096840658888262115334),(141,1414190210337841178),(145,14631010459),(146,123709286916303),(147,8892389116447854313539),(148,12323713114717175406609),(150,4169432588351825379376),(151,1121530463070601422),(153,175929444278332),(154,67707889381440897778180110),(158,1139543212648005808),(165,856730677777242087376860889119),(168,282282671486287045049010348046),(169,1058472919313989746),(170,91819019944070),(171,94018043199622),(172,98416089710726),(173,124804368777350),(175,117269494288334069109948482),(177,14905419600110310195234),(178,92918531571846),(179,9335174029561080381554),(180,136905372401833),(181,9187564039926436831346),(183,1085496717980836020),(185,14228750536),(186,8486488676031959261227),(187,194621209362531),(191,1324114368224616454),(195,126455112851590),(197,1360215733547810830),(198,8892366588004559020166),(199,9187541519174017630275),(203,1032479775902164654429017956383),(204,8707921672962785812686),(205,168798831366707087146609887580291774824476),(206,16643842115),(207,1139543212648267957),(208,1080983764852793371),(209,1121530463808798926),(210,136905372598441),(211,127008761061545),(212,309514329630138468605683425297),(213,139104932405362),(215,9335174030111239102689),(217,76473450479738445626982515),(218,309519467786282299260091490318),(221,626463856315559594915524763662),(222,139103322218696),(223,1116976274834137118),(224,10994736881380184383498),(226,1085496716705767562),(229,7785453852792479875210),(230,1080992561818869790),(233,47688082829932397457944366957449158682),(235,132506252378321),(237,15436030019),(239,1139539913509404845),(240,1058470170803470504),(241,9335174030110097776754),(242,1085494517749383337),(243,5131994389537595341754876398133262),(244,8892393620596902437009),(245,1292595219824869423),(246,1139543211641249949),(247,94902890714776554564698127),(269,1378164161628233746),(270,1745043),(271,12148170866),(272,12013690994),(273,98968060182643),(274,579423646275164631312976044046),(276,1117019161760940129),(277,7181131819),(280,1121528814205984944),(281,1139547608681250930),(283,517249969341432039186687935647780430217282),(284,15705358563),(285,1121512318041374870),(286,76473450479738995382894798),(288,76171477279255118197964914),(291,1622183),(292,76171514199766512648708300),(306,3357676757270472679438),(308,68006025366425663801868302),(311,1121530463137849554),(312,34155069282441685553725471),(313,9335174029561348718773),(323,11585073224685896048666),(326,1121530463741853896),(327,1292599617871380505),(331,581900130225930512271197724686),(335,9298280541963484373107),(336,9298280541963484111028),(338,11142342363015744405542),(342,37783396483989135304392752),(347,626472924366164547869290889416),(348,75875295838275),(349,199027308986435),(350,136905574113449),(351,1040453024655581298),(352,14794739153262386675778),(355,9335174027361318961352),(357,1585388572453380175),(358,1121528264047370354),(359,76473745650166570851860680),(364,1468229558448218118),(368,14228750471),(370,121510733349021),(371,114363102011527),(372,127008761307271),(374,34156139337725794375401519),(379,9335137998014544224463),(380,132505044328587),(385,1121528813869990002),(387,1121528813870252208),(388,123709018407069),(389,579423646275164631313378697230),(390,34156139337708199907377169),(395,136904768807138),(396,7343049349592778218679346689310730),(397,57491484122092335728539755907505143818),(398,12175328519691929477130),(409,139103053611165),(410,8634067138824709456076),(411,614091105900292572028834799814),(413,1080992019109970070),(415,129207784661199),(416,2515288693821595278891962281033762),(417,9335137998015349202993),(426,34458075608697675058839570),(427,120960977133715),(429,12322906976431257542726),(432,136129065463146919049809389030130734678022),(434,1072086299601892661338254336017),(436,986402131404865678),(439,1139531116342493384),(448,34155069282443883503108113),(451,123709286916241),(452,11142914397690499817514),(453,4169432591649756012561),(456,136904701313177),(457,37783211944481458322112560),(458,111225787599529898595065903),(462,124259512238194),(464,76473745650164372164190415),(465,1139543212379873394),(466,129206643695786),(467,9187564045973415370897),(470,1855545175393804336),(474,7583834161),(476,14295916658),(477,113813144912019),(478,120410819158130),(479,117112149532786),(480,14698569842),(482,14161174642),(483,120410684416114),(484,132506252443860),(485,132505379938511),(486,1771099123350428106766),(487,11807051246232075632688),(488,1695879),(490,121510196502728),(491,1135030266030170142),(493,1139534415481421978),(494,76473450484245341574242449),(496,98967590625448),(500,986399382491603098),(505,2914918868504595914774),(507,5111761499046967536007330199470127),(510,1080987069696835665),(512,128656753188978),(518,76473708761179823500034248),(519,121510196109427),(520,1085491219147604110),(538,2515266406971510306941989988876316),(545,9335169526510470668403),(548,124258908258418),(549,91281499948405366939050026),(550,136904768381079),(551,1080943082922696719),(553,1139527816330846322),(554,119857236664347),(555,32342123342444148541308942),(557,579423646275164598329103564814),(558,1053962164874338334),(559,1049462423068196978),(562,136905372786869),(563,8855419053355559501905),(567,51684936361685581805379601),(568,71335294367430789385797746),(571,15705333875),(572,129208120270962),(573,37782879903088132489469969),(574,15436898419),(575,16711852146),(576,1013424829016227954),(577,34458333921665900396109855),(581,9335038906177552965786),(582,1040451924674576498),(583,123709890977992),(584,123709890822301),(586,176481749950490),(587,109412398870107956041179215),(593,1117016412377776156),(594,8634062612682207576178),(596,132505379938449),(599,1040455772897853591),(604,14094557385),(605,896344759624742151614636867626),(606,13282196222757367775272),(612,123709823811791),(614,116562259992721),(615,1085496716772851885),(617,623996742093032377856596467912),(618,9150666051479267508390),(620,1139539913509396685),(621,12322933991431280402446),(622,61146921975065661993044060364001869858),(623,98967590600871),(624,1035951623313670344),(626,17833426938439130755080209),(627,12322785372643577421855),(631,1067469673812541582),(632,10067533938),(637,86446461225628508497600559),(638,299613830671079185656737644569),(639,13577366650333038387277),(640,1139547607003398258),(642,517286689366230118061172669833153459150879),(643,307042076882487431396084695084),(644,7383693401798483610300883088785451),(653,309519770017737200168606097422),(656,9298244509318241820880),(657,1135039063399170220),(659,1139547609620979900),(660,13578388967448719925321),(664,139102919499930),(669,123709756670152),(670,1085493969134780530),(671,927827290380279867),(672,4612203982417885093917),(674,8855491033430806093867),(678,7343088965789655503642497999257626),(679,15033663639),(680,134705409843314),(681,9187564043225106022514),(682,134155586125907),(683,134155586650226),(684,134154512908402),(685,9187518997333362139250),(686,9335137985368885264541),(688,277331515939561726010775109666),(690,94905288935630121780789279),(691,91284746525813397331984424),(692,9150620974240502358075),(693,139104933027954),(694,136905641074802),(695,8634004010904221769771),(696,139104664330354),(697,139104664068210),(698,76171477279255118063509618),(701,139103053766856),(702,9335137989766931775669),(703,9150688572223633391731),(704,1139547610090717298),(705,1135043461982617785),(706,309519770017737202917385166862),(710,213863065600102),(712,4612208495362153349176),(713,1117024664419352673),(714,1053963273782313099),(718,37783101309053562094321711),(719,990912328639283339),(720,579418203821215273038163435562),(723,986402131270672523),(732,1013429773462618128),(733,9150670557827942711496),(734,1135044010866090099),(735,76473450479738995181469876),(737,1139540462124204220),(738,1121528814071357554),(740,9335174030107010637969),(741,2398346971400487780369),(742,14351864145614343323654),(743,126458669998286),(744,14499438098204019736582),(745,76171514195260713998024819),(746,14315123789751604543522),(747,14942159955973048975366),(748,15089733908562725388294),(749,15089887040847405711394),(750,76171514195260714602004595),(751,3514655),(752,3547451),(754,623991301299109810337193926703),(755,66196436693305054948745230),(757,9187518995683692052594),(758,792372901440366748789819793422),(760,111232981865750740874043440),(762,9187564043223227007144),(765,614091105900292572029103235270),(766,8892366595151384658034),(767,1765424249612419078),(768,1085494517749563561),(770,2213875024314985848846),(771,70730425570698806728327248),(772,1734183115005848895502),(773,66196141712057802028720186),(774,8080619774019407945867),(775,3416349),(776,126458870521952),(777,11585609240453465915439),(778,9298244509318241714379),(780,136902889504882),(782,15167807602),(783,3547423),(784,9187577554573878026354),(785,14647165183078376472610),(786,12987624843750588792857),(787,14499591248083033849922),(788,219910379552870),(789,1445764887162249230),(790,3394610782210705539086),(793,3350823),(795,3219755),(797,2398346971951317467174),(799,3481903),(801,34155991687194967395319822),(802,34458075442046894512341010),(803,1116976276981882910),(805,4427745561524495081490),(807,3383611),(809,623992510003987340193853915183),(811,1121528813870030962),(812,9298276029017134923869),(813,3350845),(817,14020088509750529499165),(820,4169432579004432842800),(821,1116976274834145337),(822,623994323614131779299648602128),(823,215512333041766),(824,14647165200672710262850),(825,222109402808422),(826,14942313105852063088706),(827,15052993570294320398402),(828,3187015),(829,1062974317032202355),(830,1837524727892598790),(831,3187019),(832,3219787),(834,3318091),(836,76171182054740908705447966),(838,3481935),(841,119860592492571),(842,104576031409769848825667615),(843,9298280541963484291187),(844,1085496717980950733),(845,139103389261938),(846,65892212823396703455666190),(847,297135835857880420980431011864),(849,16712106135),(850,1085466478122246202),(852,1121528814205984976),(854,14094557319),(855,5111761502066625447662411179319343),(858,1058460275534078091),(860,2292179709580933188941698881151007),(861,3219811),(863,80273610948638),(864,1035908187906162790),(866,9187564032779745624237),(869,27808651527886044909617183),(870,34156139382775536758947882),(871,594278926303371890855812390954),(872,1562807901146923050),(873,123314123386405014953541657),(876,72543149883980306501066778),(877,896338411952406284201147883550),(880,4169450606599229603919),(881,1080944184179867760),(884,139104932921525),(885,297140974714950986839901093940),(886,1585333595798102089),(887,810742502202245148),(888,224308426063974),(889,1116972981198831736),(890,1053922586415644778),(891,120410080493682),(892,264946674421302480245042307086),(893,36225641437888865119903586997034672159),(894,1135044010866016371),(895,15503999111),(896,1053962173465305238),(898,132505044336841),(900,4464621025927287545903),(901,97318323159183),(903,6309002671831384277006),(904,9298276030116244635762),(906,136354878668890),(907,119860660609139),(918,1008919572671488015),(921,1139547610761887858),(924,136903292002418),(925,123709756645490),(933,9335169523761758765171),(937,9298140911124588765262),(938,119860996128883),(941,132505983885488),(942,127558852591751),(953,1080977167783157775),(955,37782289463144991978414094),(958,684613670324084800),(966,130875075059018910893596686),(970,13577312604387119996975),(974,2951834874649078087697),(976,80273610948666),(978,80273610948672),(981,927821796849270862),(983,981864992377716826),(985,1008886590141939808),(986,1441187618846343197),(989,1139531664151781490),(990,4612172457769041354800),(993,1121528813870293106),(995,37783211921946417352228890),(997,1080977166776803392),(999,1135006073687965820),(1000,14698045554),(1003,1058466319492538482),(1004,1080917242319331386),(1005,1711489362825216060),(1006,129207382007922),(1007,37782510941179012280967216),(1010,16643940416),(1011,1010265462141132823407404638274),(1013,990912325082046578),(1024,37782916774041237999403034),(1032,37782289463144991978414102),(1036,995408780903792754),(1046,1135044011469906035),(1065,1008892084880801806),(1082,1017930623036211314),(1083,120405785362496),(1090,120406120742976),(1094,10134569024),(1100,34155991763778153507987503),(1101,1139544860908748956),(1103,14698463346),(1104,1062978718636040331),(1105,124259646742642),(1107,1589839392301080632),(1108,1080984870673580113),(1110,136355549855856),(1111,113813011112078),(1113,3383583),(1114,2629919),(1117,126458133069938),(1118,9150666047626010296409),(1119,1288079525166702614),(1120,114363102224523),(1121,1121525515335311474),(1123,1058459725644046478),(1124,3547457),(1125,1558361475654434842),(1126,157784281120816),(1127,1008859099196284955),(1128,126457931768014),(1129,3383599),(1130,1035947767907999771),(1131,122408351372412926619615298),(1132,1058459725644046351),(1133,34155733468823774910734358),(1134,16644882462),(1135,3579064711049407315982),(1136,1204338),(1137,1085487920612253835),(1138,1080943081916342302),(1139,1121528814138876018),(1140,1418666320295337998),(1141,3579064711049407315990),(1142,126458870571104),(1143,127008224387187),(1144,4611951758295274070030),(1145,16644882547),(1146,120960977551474),(1147,119860794826867),(1148,136355147202666),(1149,16711590002),(1153,16712073369),(1154,9298276030114096889970),(1155,309519165923712734181814820878),(1156,1441214007528063023),(1157,2482463),(1158,14697947250),(1159,134155586986098),(1160,16644882490),(1162,139102516559986),(1163,1288079525166702606),(1164,11142315338119512449038),(1165,119857236893723),(1166,9335169526508390031475),(1167,1139547610761625714),(1168,5301854223),(1169,74957828291418468139728920),(1170,14027399318),(1172,1771099123350428139534),(1173,91277847339953085844078623),(1174,15168348274),(1175,4611978784842518511658),(1176,995363693812990016),(1177,1139543212648366288),(1178,120407999996018),(1179,1771099121151404851214),(1180,2398346971950243561486),(1182,14698070130),(1184,37782916774041236120223758),(1185,3514721),(1186,136904365744242),(1187,176478126571600),(1188,1139547609687883890),(1190,31738103154494604124217358),(1191,157786428899408),(1192,139104932528242),(1193,3579082729848245289008),(1194,707150362641645626),(1195,3383643),(1197,2842939),(1198,3416379),(1199,139103388999794),(1200,1032495794575179479632694444058),(1201,1134987379708313724),(1203,126457662562382),(1204,136353267212366),(1205,1099007517198532722),(1207,124259511984242),(1209,3547439),(1210,74962293205176722878677106),(1211,3416445),(1213,14315123807345938333762),(1215,8634067138824910782578),(1217,1794195),(1218,1139543212446843085),(1219,9335174026808475754610),(1221,139104932921458),(1222,1135041810433212531),(1223,1058473471284396146),(1224,14295416946),(1225,2398346971951317434382),(1226,3383631),(1227,34155733468823776722804767),(1228,3416411),(1229,8117414163180929843339),(1230,990912328572190834),(1231,114363102470286),(1232,8744553896798023327803),(1233,2744607),(1234,1080987619922919581),(1235,1139543210634641553),(1237,1860030631870980113),(1239,1013431426018943090),(1240,1035913683047817277),(1243,2398328957551734079502),(1244,262466865186225991416331452422),(1245,4169450606597081890863),(1246,560806112226162714636802317919660936806425),(1248,124531166457979011974307899),(1249,130881421211865377699012667),(1252,126454307012635),(1253,4169450593402942357552),(1254,3481969),(1257,1135030266030686301),(1258,1139547611030405333),(1260,3383659),(1261,94905289007684416478355482),(1262,1441187618644942865),(1263,2398328957552807952398),(1264,128108541395150),(1265,109416679050661412314103857),(1267,101716705247376),(1271,2089335797133173826439968242941962),(1272,11142315338119445266446),(1273,2398346971951317467150),(1275,2398346977998698528794),(1277,136347495784491),(1280,129207784136843),(1281,7342241038884137459786),(1282,129207784038539),(1283,1139543212648317098),(1285,139104597278781),(1286,1139544862318485724),(1289,3481963),(1290,139104060407989),(1291,109411771653779054783848495),(1292,3416427),(1295,1585331396774953045),(1296,132506252443855),(1297,1058466323049865370),(1299,131951059542065),(1301,14020088508102268911676),(1303,13893181590),(1306,127007486197902),(1313,103915929870492),(1316,58828167438379),(1318,1085491219280551951),(1319,616531922665432936812076728399),(1320,16711614569),(1321,16710967353),(1326,1139539913039519898),(1327,2951834876848101343246),(1329,94904624852840169098043423),(1330,309514329630174494103362068497),(1331,123615100291544634567647238),(1332,12322780866295170981919),(1333,3394610777814538117142),(1334,2213875024314985824270),(1335,2914918868503522131982),(1338,1292566082363932698),(1340,1441220604597829661),(1343,127558852616358),(1344,13356005721448725102666),(1347,1121531012893655225),(1349,127007687565462),(1350,12765709902292852490266),(1351,114363102093451),(1352,1441220608355999797),(1353,3579082731499056414746),(1355,14020966716625669070901),(1356,1139539913509298381),(1357,13577312604388663763017),(1359,16980582581),(1360,13577312604388730871887),(1362,15503868039),(1363,132506655146153),(1367,4611978784841981575194),(1371,1720499),(1374,127558852591785),(1377,4612172457769041354808),(1378,126458467917914),(1385,4612208486017445355549),(1386,1139531116342124698),(1391,126457931743432),(1392,1585329197751697487),(1393,111225344855148633803726895),(1394,15906644173),(1395,1441187618846318617),(1396,136904701657257),(1399,122105197422654854925770786),(1401,4169432588352093814832),(1402,1622169),(1406,37783212016548400826384464),(1408,1585329197751664719),(1409,252561531298705554139634548742),(1410,136905574195431),(1421,120960977551507),(1424,1441218405574606873),(1425,37783101295536166142435376),(1429,139102986313901),(1431,3514715),(1435,98967590600762),(1436,8707921672962785788108),(1438,16712081577),(1441,4612172457219889520669),(1442,15101173963),(1446,616566985867709923647262564412),(1450,130306826453197),(1453,127000640020519),(1455,1121523866068074694),(1456,1878069771875614780),(1468,1228883),(1470,11585483105583132950578),(1474,157784281153592),(1475,2398346976348290105366),(1477,127008761258150),(1478,136904701657289),(1479,8265082710607321956496),(1480,114859759901061978576658491),(1482,98416425255046),(1484,277331515939597768003812868140),(1490,1878069771875745852),(1491,13577366650333239771216),(1494,14020088509201847386163),(1500,127008761307302),(1501,1135043461982617789),(1507,4612231007314788229180),(1508,1892487),(1509,34458075464564892649193490),(1510,1022604971449958754996294475818),(1511,132506655015113),(1518,132506655146185),(1519,1558327940617035802),(1521,1139543212648186057),(1522,15503794326),(1523,3579082725447916797974),(1529,299613830707999702000601530415),(1530,1139539913106366621),(1533,1080943079298834479),(1536,16711999657),(1539,1139539913106604205),(1540,72543814313632103021019278),(1541,1441220604597854264),(1544,1441220604597854256),(1545,16712007833),(1546,136905372786914),(1553,4612208486566060326968),(1554,616566985867709923647262564411),(1555,15638012054),(1557,11806479192865622056977),(1559,4612231007314788229179),(1560,1058470171206344843),(1562,123616834470152191827386402),(1563,113808983597131),(1565,1121528813870399654),(1566,129207784546474),(1568,113259361722383),(1569,13577312602188029493265),(1571,113260167282715),(1572,131951865233435),(1574,12322934001327489499150),(1575,113253993013263),(1578,98967590600734),(1579,98967590600768),(1580,1139544862318485692),(1585,1121528812594897041),(1587,1288079526509109279),(1588,1139543212648366256),(1589,12322906976431257542670),(1592,2957607),(1594,127008760971369),(1597,1139547606466494494),(1598,1058466873409249419),(1600,1008923428546789520),(1601,8043708243427744768027),(1602,13577348635934797389872),(1603,1085466478122246174),(1604,15435980830),(1607,12322861933837510909966),(1609,155186539809360769894013406616960666820642),(1610,13355929156955920621615),(1611,1135026959375114270),(1612,129208119345182),(1613,15771574302),(1616,36271648864107700828045351),(1617,129758144315435),(1622,8301940166106209722426),(1623,9298086833846011830353),(1630,9298240006262598221958),(1631,1116991675178483832),(1633,13355924648408021327914),(1637,128103306305670),(1638,124806650757288),(1645,1012654900665982928595003260938),(1648,10133684248),(1651,127001244287006),(1652,136904432885932),(1656,1053941280395296874),(1657,279805582076014257052965920785),(1659,927840490828922958),(1660,1035908187906162803),(1661,126458467868762),(1664,15435980858),(1667,12322888955985366671374),(1668,128658296430698),(1671,1720343),(1672,1008905284121591904),(1674,136354475171936),(1676,136354072518746),(1677,27505239328232134907518990),(1678,9298275989428407902297),(1679,1035926881885814886),(1681,16643940410),(1683,10551947470166701629457),(1688,1441214007528095791),(1689,1621361843598065703),(1691,1288072927291629590),(1692,2398328957001978265617),(1693,131951059410991),(1694,27808651491857247890653210),(1695,309517350763947246979794550798),(1697,123315045737123898500644930),(1698,5276061572045281288234),(1700,117570471193471488694116358),(1701,1139539912234213546),(1703,1085496717511073962),(1705,13577312602188029632529),(1706,34458075608697675394416658),(1709,12987070839973862924305),(1712,176482018385934),(1713,11584825526706189361181),(1715,29319808793399880902377501),(1717,1121528814205984849),(1718,3948017612972643278879),(1723,1085497268072161446),(1724,1360184397399375886),(1726,122406174417886809864421391),(1732,4612231007314721120316),(1737,11585037196439035723823),(1738,8892312527214696603738),(1739,6368958896100940945220405467365416),(1741,101167016362023),(1744,1085494517279621265),(1746,16712007737),(1747,10551947481162623344671),(1748,11142306355109513519118),(1751,1445705513467076639),(1752,136355548913776),(1762,1002758937318736161087940681743),(1767,15571148998),(1769,2914878330610391531537),(1771,34156139337732942140547119),(1772,11142761224169368928294),(1773,104576695564622343550132250),(1775,8265136755452319170704),(1776,9298239962829606625341),(1779,123314123386407213708361757),(1780,4612231007312976248861),(1785,129357461045743320324849679),(1786,136905372786872),(1787,1116979028982431768),(1788,139104932765880),(1789,32342123274879160088256529),(1790,8080601732130087682126),(1791,136355146301483),(1794,8855491110951476633678),(1796,1080962878159519856),(1797,539769061058762446553242501160),(1798,594245071879327059109264850984),(1799,104580717454789893650120730),(1800,9298212975316300472413),(1808,131956831314032),(1809,1288061931101593614),(1810,37782879876059934434238478),(1812,3579078221848289452046),(1813,94909975115782900746747951),(1814,91282533384915406173888526),(1815,1080992560945946667),(1816,113253590360079),(1817,15571149001),(1819,981883686357368922),(1820,106394622792125097779667036),(1822,1116976276981882938),(1823,15435980864),(1824,16644882496),(1827,9298275991627162722397),(1828,9298086840441269624910),(1830,9298239962829606887517),(1833,136354878570574),(1834,940910601039015841510602686524),(1836,74961075593972016821092472),(1838,1139543212648317100),(1839,10552465437450163183638),(1841,1135026961186545691),(1842,8117414155483744403483),(1844,10552519474048621862934),(1845,15234949258),(1847,136349106462736),(1851,10552519508139992268847),(1852,6775032975216187035233614089805838),(1853,10552618593926716317710),(1854,1135035757279698987),(1855,1139543212648317117),(1856,138553901154419),(1857,45639163565476566330982414),(1858,10552519508133482323990),(1860,1117019710979915896),(1861,1720391),(1862,648571678091763770),(1864,1288149350664626190),(1866,74961481197161656525832312),(1868,111527207249060129654824974),(1872,8670987639219748421766),(1874,138553901154425),(1875,138555109982332),(1876,37783101309046414865981457),(1877,1585335794821455960),(1878,1414224295265525786),(1879,16175128777),(1885,282282671486287056044932063263),(1890,1058466873409659027),(1896,94909827478717237681414170),(1897,1134992874514653248),(1899,1441249195926757435),(1900,103916265373852),(1911,1080980472493310064),(1916,12765561280206010277919),(1917,3394610782212584628246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2386730 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20843ea8ebb0f05 0x49c4148493013a 0x49e035881f0fde 0x1f2171c18502a5) (w 0xc063c181b90da2 0x20bc0308015005d 0x49c413809d0b12 0x201c5c887ee86db)) (q (w 0x1c0c35588c90846 0x274410807712ae 0xdb441881db105e 0x270a03bc823024e) (w 0x107420286ab12ae 0x201c15982b10a7a 0x1dc093809d1042 0x1fbc0ce836d1062))) (q (q (w 0x1e0a03bc127104e 0x6a40c7412784ca 0x1334411871d1812 0xdac2778371024a) (w 0x1dc04e8821100e 0x49a03bc81f0fde 0x208415982b100f6 0x252093c7ef013a)) (q (w 0xee41f6878301ba 0x20843f782b30562 0xcbc15c4095813a 0x207c1e8812700ee) (w 0xc044144077812a 0x1fbc15a82b100ee 0x1de3ea809d1042 0x20bc2c4806b104d)))) (q (q (q (w 0x1f5203bc81f00ee 0x1f4353868d14d2 0x1dc3f7809d1042 0x1de3c182b1055e) (w 0x358a03ec58b104d 0x1f403b40958506 0x105a04ec06b00fb 0xcc4093c3250396)) (q (w 0x63e5f283e905ca 0x40c08488210ec6 0x23406e8a6f04ca 0x1fbc04e881f07e6) (w 0x1e0c15982b1055e 0x81401f419d80fa 0x35e4118403f900e 0xaec61d84f302f2))) (q (q (w 0x20bc4b98a191056 0x161c348868b007e 0x27440f8a69011a 0xabc0ce882908ee) (w 0x1f43c180770562 0x91c0a9403f8faa 0x1f616f817280ef 0x11ca04ec1250331)) (q (w 0xc840b9419988e2 0x11e404e819905ba 0x11ca04ec0b900ee 0xb244518b3906c6) (w 0x1dc23c80b9013a 0x66623c892c813b 0x263c10f818303c1 0x2b940b9418388f2))))) (q (q (q (q (w 0x1da04ec199013a 0x4e203bc09d05be 0x336a043c087022e 0x330a04ec03f01be) (w 0x1a345098a690936 0x390208bc3150d4e 0x1684546880d02d6 0x39020b5c7810232)) (q (w 0x6e40b5881d0b02 0x135c70783b10472 0x5ae3c0811907fe 0x1c6c0ccc38708e5) (w 0x20745468ea9101a 0x205c72085811176 0x383c017816b0762 0xd643c08119022e))) (q (q (w 0x135c11c881307fe 0x45e18a81b91c7e 0x14da0b5c02f00c1 0x300462b419d8952) (w 0x18620d4c513153e 0x150431641db9186 0x1e0408c87610852 0x1f2c52742318fda)) (q (w 0x8c44d2880d0846 0x13cc1ff88ef02e6 0x143c40b81a9103a 0x1f4c62781db1012) (w 0x16f2118c51500d6 0x91e63e82e5098a 0x4e430b89771759 0x1d84062810911e2)))) (q (q (q (w 0x202c4c187a5048e 0x13cc3c08c4f0462 0x2f243f681a9103a 0x1f4c28a81db00d6) (w 0x21da0edcc0118ae 0x108c769880b18fa 0x2b9440687cb15fa 0x148c258855f06a6)) (q (w 0x37d42d685a9102e 0x2074279806b1792 0x76c13381710352 0xbd402a8b0282e3) (w 0x11446f80b1004e 0xde4046899711b6 0x233409c4027807e 0x35dc2bd85c6808b))) (q (q (w 0x7d4154817904fa 0x2c61db817280ab 0x11cc05783b7070d 0x76e008843b0353) (w 0x1cd2118c39b05cd 0x29d409b42478c4a 0xac64728688855f 0x3ca159c119055d)) (q (w 0x2f940b940f381ce 0xae617582e2856b 0xca415dc61d02ad 0xad461e85110172) (w 0xb7615c84790d36 0x441e288750481 0x264415a42e388f2 0x310414b81a0856b)))))) (q (q (q (q (q (w 0x29c1fe8d3b0db2 0x4c0c181a7035a 0x11e45028077120a 0x3a42053cc990046) (w 0xfdc04681f71216 0x2eec121899b018a 0x13542ab81790abe 0x3264053816d043e)) (q (w 0x16c40c80230a1a 0x70c05c83511862 0xb8c0ab806300ce 0x30f40d882c90572) (w 0x16e03b8479056a 0x11e457489450025 0x11e415a8c3d0386 0xae415d82dd00b6))) (q (q (w 0x24f423c82b5187a 0x4ec6e2813680b7 0x8f40cf4067807e 0x15d42b9896a814f) (w 0x55e2b685588173 0x562053c0a70b7d 0x60e2c5839d0c3a 0x25020cfcc2714fd)) (q (w 0x6b644b87931bc2 0x4ac54b83470ac1 0x183c6f087c1035a 0x29e40c9861712ee) (w 0x197c1e78771112e 0x7543c981391166 0x22cc32f83cf035a 0xfb2095c7930272)))) (q (q (q (w 0x6b600883c30142 0xaa415381931b2d 0x27ca0eac8c90bc2 0x3124095423d83f2) (w 0x108c4a38c0a8487 0xaee2e58022856b 0xb8e18a85091985 0x1762180c03f0bad)) (q (w 0xfc21a4329807e 0xd8e01f8670868f 0x19d2160c03f0581 0xfc4bd436d807e) (w 0xfde01f8676879f 0x1732202c03f0c4d 0xfc2e84435807e 0x8de01f8236887f))) (q (q (w 0x44a243c03f0dd5 0xfc5334113807e 0x134601f89ee8937 0x2e6226ac03f1925) (w 0xfc46b44e3807e 0x142601f8bf289f3 0x13228ac03f1a85 0xfc6be404d807e)) (q (w 0x148e01f8d488a3f 0x379a283c03f0a0d 0xfc0184561807e 0x15d601f86d28063) (w 0x1a7a082c03f0209 0xfc3f34597807e 0x74e01f81d28b43 0xd9200cc03f0031))))) (q (q (q (q (w 0xfc0af4365807e 0xd8601f836082bf 0xe8201fc03f1379 0xe5c2fe43a1872e) (w 0x203403f80048b7f 0x1638d88150f02 0x1bda1b4c32d06d1 0xcb445745cd865a)) (q (w 0x1ff22e8c5cd00ba 0x1fb43ff88050b3a 0x123c2a783ec8b3b 0x4408f80af0ba2) (w 0x20522a7c5cd0782 0x17363c887290b96 0x1e0438982030315 0x1c142d3418b8046))) (q (q (w 0x272415d45d1865a 0x222414285d10f1e 0x162c3fd88130e4e 0x174603588e30a9e) (w 0x203439185cb0f11 0x27dc51a81748baf 0xcb43c0877f0bb3 0x178602e81030a9e)) (q (w 0xcb42e585d90e31 0x178402e81030a9e 0x81455745d99a76 0x38840ba87fb1112) (w 0x40c196858b146a 0x8c2e8854f00ba 0x162c51a88128bc3 0x1742a7832d0bc2)))) (q (q (q (w 0x162c035878e8bc3 0x27cc03581748bc7 0x5c40ba45e98a9e 0x13940dc881509da) (w 0x17a43f6871b0ec2 0x1dd20bac54f065a 0x1f942c3880301aa 0x1dc20bac54f02ea)) (q (w 0x35640b87ff01aa 0x8c69d81750bc5 0x153c03d809100be 0x17841b480c50ba2) (w 0xda625c860c82eb 0xb6c1b3c92506cd 0xcb41b480170b4e 0x122c1b3417582ea))) (q (q (w 0x106429880170af6 0xd9e0ba832d0836 0xda620784b90af5 0x9f42ec8005102d) (w 0xf2c26681250b86 0x2a3c45784ef06e2 0xcfc1b48413076e 0xcb40248a3508fa)) (q (w 0x17401181750a9e 0x3b14750400586ce 0x2c6c002815b000a 0x5d61e0841680bb) (w 0x712175c2eb0eb9 0x7161c6850d1142 0xcb674c894d0a5d 0x2f2a1b3c11f07d1))))))) (q (q (q (q (q (q (w 0xc20e4c1930392 0xda60118205011a 0x9da207c55f0aa9 0x16da029c27500a6) (w 0x4da245c28b0236 0xffc30188b30342 0xffc0d087928973 0x108420f8e0c89cb)) (q (w 0xaac23481d1032a 0x22cc11a865f0d62 0x23ac09b8b8705fa 0x12e407c80f709ca) (w 0x3e640b83fb0f26 0x6564c581ab0675 0x17520d5ca491029 0x33340f041d1886a))) (q (q (w 0xbf61bc85e6846b 0x245a19dc2591211 0x26a25cc423129e 0xaac580822f05fe) (w 0x8be32f86b10552 0x139614d83330af9 0x7922a7c38302bd 0x57414c45558422)) (q (w 0x10842ba83610cb6 0xf3a0aec0e10846 0xd7416c83110cf2 0x11ac358899506be) (w 0xaac153820902ba 0x245c09d80e101de 0xfd4464861f010e 0x5761bc8e2907f2)))) (q (q (q (w 0x82425e85071541 0x76411742998416 0xa64154852f0a5a 0xb6445980030cbe) (w 0x100c33c86c90272 0x11ac1e784050846 0xd7c1ae8c6b00ae 0x57434886bd0dce)) (q (w 0xe1bc83f907ea 0x141a0aecaef0045 0x11ac57183f507f2 0xc435e86e71602) (w 0xa661bc808d040a 0xc46133826b1c6d 0x17fa07ac0f51015 0x28c3a34403887e))) (q (q (w 0xc9e19383e88a5b 0x1be2063c3c5018d 0x8e4388457d86fa 0xf0c08e84148b4f) (w 0x170e266836a882b 0x55a2e8c9a309cd 0x5c1f545d58772 0x178651782db0bb3)) (q (w 0x5ca1c8c26d0721 0x1cb422d45e985b6 0x17ac162848c88b7 0x17be0898aee8bd7) (w 0x1844c584c50af5 0x187c69b80228bef 0x17f614082a88bf3 0x15c0ae83d906d9))))) (q (q (q (q (w 0x2b9c15580f708d2 0x3de32f86030d62 0x1da21ecc8a71d55 0x11e405345ff888e) (w 0x183625888988c07 0x219a307c8cf108d 0x1b8a30ec60f155e 0x4fc38c4625835a)) (q (w 0x18c60a0876e8c4f 0x18d60a7814d03ed 0x18e64058da71011 0x15160fb854503e9) (w 0x319a326c41d12c1 0x200c3ba842503a6 0x21e43e4885510ca 0x194622a85870fca))) (q (q (w 0x1dbc42f842503a5 0x894185800110da 0x185c50c895d08aa 0x3a4430d863f0c6a) (w 0xc3c05c81e08003 0x52c20483b1154e 0x423c860313a6 0x266401184550926)) (q (w 0xaa2000ce910c2e 0x89c218836d02ba 0x1bb42168283012a 0x21543b380ff03a6) (w 0x212442387f31016 0x197c35886350002 0x186c459895d0c7e 0x8c0468e910c2e)))) (q (q (q (w 0x6328845506b2 0x227205cc2d114dd 0x5b410940ff8b0a 0x4f462c83dd0afe) (w 0x32fa0a5c50b123a 0xa6c14e82a90686 0x298a0a5c14b04fa 0x4644478dff0a9a)) (q (w 0x3fa0aec0231006 0x286432f815d0296 0x185c459895d1332 0x200c011808d1b4e) (w 0x161c3f2885510ca 0x285466640ff8002 0x28644f1416d83da 0x29a4348868b0062))) (q (q (w 0x130c23a8abd05a2 0x1eec0f68b37154e 0x1e7c3fe802f062a 0x407a81190fee) (w 0xd643018023011a 0xb44300421381fe 0x7b45378371166e 0xbc18a8c6b0f76)) (q (w 0x1a341ac86030ffa 0x1ca2112c1390c36 0xdc41bd81e50422 0x130c55e82d109ce) (w 0xbc3dd81ed19e2 0x1a341128ebb10be 0x180c10981390c36 0x3fc00083590926)))))) (q (q (q (q (q (w 0x189a0f2c023011a 0x39402d87fd08f6 0x46473188030df6 0x8461ac860f01ea) (w 0x201402d80e50df5 0x84e3fa87ed1006 0x89640d81b51139 0x34743ab826301ed)) (q (w 0x1ac437681b510fa 0x20741fd8eaa81ef 0x37407280f70e7e 0x3de358822500b6) (w 0x1ddc07282630a59 0x2034432886700b6 0x2341ac821301ee 0x1fd46ed87fc81ef))) (q (q (w 0x223c7088c2e8427 0x84c75d885f102a 0x18fc31a80f70ca6 0x185c30d88b31332) (w 0x2340f282110272 0x41ac84930046 0x9f411e40f781fe 0x1d120f2c5c70a6a)) (q (w 0x264464827d1642 0x32540b986d508a6 0xb7c0f284f30a2e 0x2a9c0468abd08ea) (w 0x38dc01181b90986 0x180c3dd81ed109e 0x1d1204cc359005e 0x3740728e85051e)))) (q (q (q (w 0x94291827883cb 0x234c3278e8513e2 0x382c548865f1166 0x75435e86ed079e) (w 0x6e44f981ff03f6 0x2340f2805b109e 0x2f1c215842f0046 0xd6404c8857050a)) (q (w 0x21543f988490f5a 0x3fc07b88471016 0x128463440018002 0x170452183df07d6) (w 0x6cc2e38a150e96 0x5740a5850b014e 0x25744cc8a190cbe 0x8c6d386171166))) (q (q (w 0x41ac85870fca 0x3f43ba40259a46 0x25744cc89770286 0x369c2e586171cde) (w 0x1f9444e82850046 0x348c01281190b0e 0xbc433e40258002 0x3845348c6b020a)) (q (w 0x80c69c86910cbe 0x19ac38c836513ba 0x1d7c0a081430e7a 0x2014011808d1c4a) (w 0x1fb43fe83150746 0x1dc24987f70f3e 0x28a04cc001004a 0x1ddc2e68263028a))))) (q (q (q (q (w 0x223c1d18653050a 0x8c0468ebb102a 0xd6424980990232 0x96000802500ee) (w 0x6e434e8dd30b71 0x215c1428023011a 0x213c40587f30746 0x442a858700ee)) (q (w 0x6f42394001804a 0x1ac0008968804b 0xee455b89148133 0x154450582b281ef) (w 0x3fe1f783eb01ba 0xb7c250898502e5 0x83c4d340ff81fe 0x2a9c5ee8cf702e6))) (q (q (w 0x3dc25480ff12be 0x37ec38f81b9005e 0x20f43f888090046 0x3fe00080990c06) (w 0x3fa0aec4c31579 0x1d4c5e340ff80d6 0x13f405141b3908a 0x50c0a2883d0eca)) (q (w 0x1c7c0d9883500ee 0xa1442180230b96 0x1fc43498809108a 0x1ac07f80990002) (w 0x26403588328133 0x73c11740018002 0x273431f852f03e6 0x1f241bc82050d72)))) (q (q (q (w 0x161c6d8861b1166 0x124c011808d1b4e 0x348c68c8d1512d2 0xbd404d40998002) (w 0xa0413f89cd1aa6 0x1e741c0861b008a 0x1cbc48b820d06fa 0x26e3e481190102)) (q (w 0xa0c07fcdaf0265 0x225404d81430eea 0x348c4b485870926 0x26668c80990002) (w 0x11a426e841f0a0d 0xc41c186bd0dce 0x26204dc20511be 0x128c397409980d6))) (q (q (w 0x50c22a41b38506 0x79621389b8839f 0x1f92106c0dd1b35 0x120c44540998132) (w 0x37444b82dd041f 0x1d4413180f907b2 0x1ffc04c8493117a 0x444a886110a2)) (q (w 0x39402d820e81f3 0x1ffc41f849301f2 0x3e604c800110a2 0x222c107c4930905) (w 0x1ffc42880f900ee 0x3e604c8001107e 0xde4108c7090045 0x1fc440187f50427)))))))) (q (q (q (q (q (q (q (w 0xde4117852e847b 0x8bc61a86f0845f 0x197c099828104fe 0x22fc30d88b3139a) (w 0x16c447428f8926 0x219414780dd041e 0xa3e43c87c91086 0x98c02d80e50a59)) (q (w 0x8c75d890910be 0x22fc459865f0426 0xa6e11e828f0926 0x16c109848310bd) (w 0xa3c249829b01ba 0x107c1b64213847a 0x166c130846902c6 0x1c24484837f0706))) (q (q (w 0x4cc140827f0046 0x1ea441b865f0d62 0x86c18086488537 0x21453185090166) (w 0x16c41e8023040a 0x245c45f801f01ba 0x20d414d88b30c9e 0x8f414782130f52)) (q (w 0x211c23382108427 0x264000821310aa 0x2bd4335421181f2 0x8141f989b705a2) (w 0xc5407c80231c62 0x26410880770ffa 0xfc40e788ca8427 0x29a41be82d10e32)))) (q (q (q (w 0xc434886ab06ba 0x3740118e31040a 0x1e7c3fe83150426 0x84403b80f90fee) (w 0x18c43a741cf8132 0x34c444782630506 0x197c0118ebb1212 0x1dc07c84931166)) (q (w 0x319c0e780990422 0x37ec01141cf839e 0x84e29f81430e3e 0x197c327822b04f1) (w 0x1a4c41e82130266 0x1dc07c81cf0fe2 0x16e20e7c0990422 0x1b9c22a85991886))) (q (q (w 0x6e4018892904e2 0x213c0118205011a 0x212441987f310aa 0x1dc07c81cf0f5a) (w 0x3e603580990422 0x73e03d81510045 0x4cc32f864f1da1 0x2c04072877c8423)) (q (w 0x1dc358805b101a 0x3aec6d388151166 0x1fb440584930fa6 0x205c40d80991012) (w 0x6035800101f2 0x26608482830575 0x11ac35e83650045 0x31f474440f9883a))))) (q (q (q (q (w 0xf0c04c877501f2 0x2194040837b0bce 0x39bc43c87c91006 0x206000858712d2) (w 0x2661b9842f08d5 0x176c07cc5750b41 0x37dc109c09904b6 0x7fc0fd889d1816)) (q (w 0x197c35885ed0296 0x21e430d88b30c7e 0x1d2a10dc0230f92 0x8f6223850b0a62) (w 0x96c0bf8aef1325 0xd842d0428f84be 0x199c4a180990537 0xc04317828f1816))) (q (q (w 0xa14070809d087e 0x8f444e8df7051f 0x4443ba821b0276 0x124c0818109022a) (w 0x8c3e4887912d2 0xb54537421b8b0e 0x1a14180836d063a 0x8642168431036e)) (q (w 0x74c13c82a915de 0x25741418287012a 0x4e4459865f0c2e 0x85c1098922847b) (w 0x302c13b81ff03f6 0x52c44e82851822 0x197c358823d0eea 0x4e430b88b312ba)))) (q (q (q (w 0x25a426b83ff0436 0x161c01187c910f2 0x200c4328023011a 0x204000858712d2) (w 0x31f409383e88103 0x52e36e822e824f 0x2f2410bc3c30de5 0x4e210dcc7d082e)) (q (w 0x22cc10d81031242 0xa0c3ba84470296 0x22543e484930502 0xd1c084811a8437) (w 0xbfc1e983450a0e 0x250c2978ae11602 0x1994333864f139a 0x86c09989cb0cbe))) (q (q (w 0x21e42d784d707fe 0x22541da889506f2 0x348c04080010b0e 0x38c256411b92d2) (w 0x264c258869102f2 0x8141428b230062 0x1f2444a889d06f2 0x8c2c3808d10f2)) (q (w 0x25a408d8d230102 0x1a4462640819a2a 0x81414b8031061e 0xde43cf87f71c62) (w 0x123208dc02301c7 0x423c84d90d36 0xf0449682408437 0x86e000821b08f2)))))) (q (q (q (q (q (w 0x17f40a540818102 0x2804061414b8cbe 0xe741298b95131e 0x8be23c805b0572) (w 0x142c17b84cf012d 0x20204bc0050656 0x20610d87e500d6 0x123c1e483b70825)) (q (w 0x260c744423d9d5e 0x125409942418662 0x1dd406283ef0212 0x123c21e843b05be) (w 0x388a129c8030002 0x4cc046865f1166 0x31f43ba82830046 0x260c5e486f304a6))) (q (q (w 0x225400080811006 0x2044218241047a 0x172a040c5870002 0x1c7c422823d850a) (w 0x1ac040821a8483 0x1f1a040c21b0fca 0x12c08485431bfe 0x12e2c3889d0eea)) (q (w 0x4240e989211c45 0x21e43e488650eea 0x1074691858712d2 0x210c495888e8437) (w 0x20423b8bdc84a7 0xa5e0268022850f 0x21e4432888f113a 0xa1c69185871b62)))) (q (q (q (w 0x410d844705ca 0xedc000421b8102 0xa1c5ee8172850f 0x11dc0008443066a) (w 0x391c43242878102 0xa1c06285870096 0x12e10d80811a46 0x47c20b83270161)) (q (w 0x2a9474a8416850f 0x302a10bc287042e 0x197c358829d8426 0x161c37f82168573) (w 0x20410d804b08ee 0x20423b8bdd0002 0x110c05883348097 0x42414182108163))) (q (q (w 0x234c0f942119006 0x37fc04682050296 0x210c4018865112a 0x161c0f9c0230f92) (w 0x1f9402580810926 0xba407986f28097 0x204000800508ee 0x2ee40798154842f)) (q (w 0x85a079c2e9000a 0x12e02582178b0e 0x15ec0468e8b03cd 0x79e1e08bcf0046) (w 0x13e42da8a1f0581 0x1af438686290ce6 0xddc1b981fb03aa 0x37fc04685e713e6))))) (q (q (q (q (w 0x79c44e82850046 0x200c43c84930782 0x4025884310ca 0x20424981f30102) (w 0x3cc7358a8a83e7 0x7cc079c0050782 0x37a20f9c04b0002 0x40f38805018a)) (q (w 0x1fd43f881f30096 0x17e435e421b8ebe 0x39420e8e3d08d2 0x255449e817501ba) (w 0x1fc41ff83c1154a 0x1fd4000804b0436 0xaee71880228437 0xb063f883c10bce))) (q (q (w 0x1fd410d87ff06f2 0x86e000804b0fe2 0xcd416ac34d0a6d 0x166c234841d11ea) (w 0x7e432f86b1054e 0x179c49c88b306e2 0x314011808d1a6e 0xf040f9808103ce)) (q (w 0xaba16ec0010096 0x20f4623853f0456 0x8ae10d808105ba 0x8ac16ec0dd1279) (w 0x1c42115c04b0002 0x25fc3f5859502b6 0x2a940f382bf05d3 0x30bc42242f18782)))) (q (q (q (w 0x37f40ba8ad5083a 0x7cc040822b05e2 0x41e08aa50436 0x1cb469f41f38096) (w 0x8ae3b481090046 0x12b406e81790c11 0x6e426082df07da 0xba401182e50e5a)) (q (w 0x20d40f388670456 0xf0455281f310be 0x86c02580010102 0x388c20e81d283e7) (w 0x6b43b88c49015e 0x179c1bc87c110e2 0x8144fb42f7811a 0x14fc41f81b90603))) (q (q (w 0xc2e17b883d188e 0x16540ac815b0739 0xc9e1e084470fd6 0x8c1e08aa50616) (w 0x21121a1c0810002 0x25dc69b8e55050a 0x38e435e86b30c3e 0x10741f680dd01ca)) (q (w 0xf04552830b05d2 0x404083430046 0xd0e0f9821b0096 0x6e410282dd0799) (w 0x217c43080230e5a 0x410d81f30686 0x1f020f9c04b0102 0x7ca0a6c14d054a))))))) (q (q (q (q (q (q (w 0x7ce000804b01e6 0xbc406286050ec1 0x6e4000804b03ce 0x202404088150fda) (w 0x79e0f987d3189e 0x79c3e583c10bcd 0x202440680010096 0x3cc0f987d3189e)) (q (w 0x38aa025c0010096 0x39bc0a1877511d2 0x8c6ff808d1ba6 0x123c058889d050a) (w 0x200c4b4847717ba 0x13cc3a540b18b0e 0x40c26e889d0a62 0x1b9c140828504fe))) (q (q (w 0x3c401889f31252 0x1dd4046820504e2 0x225410880231bfe 0x21e43e488030162) (w 0x4249858712d2 0x2c63f280810096 0x79e21d899d08e5 0x7ce00080b10096)) (q (w 0x84621b84390919 0x31c252858304ad 0x1c440578e6b0442 0x25fc0ba859505d2) (w 0x31e1e08aa50422 0x2c4025808103e6 0x79c063404b8002 0x2c612988028103)))) (q (q (q (w 0x12a063c2170095 0x600080c701e6 0xfda025c3d100c9 0x14142b240c78842) (w 0x1984327895712ee 0xd02079c2850cbe 0xa8c642852f03b2 0x1d34259825d04c2)) (q (w 0x98c3a887490e6e 0x79e0a1872683b3 0x23ca0f9c4f30b21 0x106407a42118002) (w 0x24c42e342178206 0x1784248421b903a 0x986000891084a7 0x984138c1190e29))) (q (q (w 0x111c0ba42a38002 0x424081889d0eea 0x222456a89c885e3 0xd0608185890782) (w 0xd0e1ed8ad50ed1 0xbc21a3c43b0bfd 0x415182610682 0x3a403242a38422)) (q (w 0x154473f4065927a 0xbc62858a0d0b8e 0xd06266899f02e5 0x16ec2e584a90e5d) (w 0x171c5f1857104fa 0x8c28582f1141a 0x2c424e8cc28747 0x18fc1d188f91bfe))))) (q (q (q (q (w 0x369c30b861b1432 0x21544438843005e 0xf2c54740b18046 0xf4407b822912ea) (w 0xb6c20643b191c2 0x8e434d83cb0bf6 0x21942f081bc87b7 0x2c41ed83a30762)) (q (w 0x814046832c8163 0x8c42188950747 0x210c44a888706f2 0x50c2b48d308763) (w 0x33cc459872f0cbe 0x225444382051b4e 0xec443280231086 0xfee1e8859287bb))) (q (q (w 0x15a422984510991 0x102601185cb04fa 0x3342ac857301b5 0x8841e280e7122a) (w 0xb9c35a81230de6 0x1cbc0a283990286 0xf741fd88650812 0x27da066c0b110aa)) (q (w 0x223c6ff8dfb0366 0x21940118205019a 0x225442a83dd07f6 0x844000889d0162) (w 0x632058c2610546 0xd241f580a90016 0x2f8c2b885bb02e6 0x142c1788a0d0b8e)))) (q (q (q (w 0x3aec426400b805e 0x3362c48e5311f2 0x5ca005c0230016 0xf4407b897505f2) (w 0x36e1ed81c511c2 0x21743a681450e4d 0x406d800a81cf 0x50442e400b8422)) (q (w 0x17c42b481d906f2 0x16241028d311212 0x197c7298023115a 0x135c30d88b3139a) (w 0x4e44908e5281b7 0x33401140db81b6 0x2c4005800101b6 0x33610882a304c2))) (q (q (w 0x1b0446380dd0775 0xb9c35a807b170e 0x50c1cc80450ad2 0x1024073872704c6) (w 0x8c102858910ba 0x50c2b440e7915a 0x37ec0dc872713ee 0x8c10280e711f2)) (q (w 0x22b4426804b10ba 0x2c10880010b12 0x33415182610162 0x2e00080b11d4a) (w 0x12e2858be30b75 0x2f8c02583710375 0x23e4085839c8097 0x185c4ae804b0472)))))) (q (q (q (q (q (w 0x394c1e0808d0272 0x5641ce404b8046 0x25bc00283c10d5a 0x25c066c2390163) (w 0x10ec3ee404b8096 0x36c1d88864812f 0x2344944097812e 0x36e0118dff040a)) (q (w 0x3a418780b907e1 0x1db4223832711ea 0x4e430b895d012a 0x8e41ce82150782) (w 0x25c06d85891242 0x12e02588ad1ca6 0x2c40ad8e6b09e1 0xf0402580050d5a))) (q (q (w 0x11242ca81588097 0x9840258ea6812b 0x2c15182110002 0x2b8420e87dc8017) (w 0x219449082248097 0xbc42a85af0a7a 0x82c003409786b2 0x304469882270412)) (q (w 0x22cc4ae865f0aca 0x204445f82af0c2e 0x4ca003c119050a 0x2252058c8b30cbe) (w 0xa14000809701fe 0x84440188550016 0x8543268a20812f 0x25740cb856510ca)))) (q (q (q (w 0x46414288bf0c2e 0x304405981c88173 0x197c2b282791816 0xa1430b88b312ba) (w 0x238472c40db8232 0x8a4359846b06e2 0x16bc4328659032e 0xf541f640e790aa)) (q (w 0xb6c0738a210822 0x4e403d83d107de 0x21e405c80dd01b6 0x200c42a8119050a) (w 0xc841dd8cbc8173 0x120407bc36b065e 0x4e403d83d101ce 0x225400380dd01b6))) (q (q (w 0x135c04b88430172 0x215408c88790422 0x2c2d78803050a 0x46456240978002) (w 0x362447640b99222 0x42e56280e7850a 0x24441ac802f0a7a 0x22b40f581388247)) (q (w 0xa140918023011a 0x2c04b80b91222 0x25d2091c0010422 0x1c9c11880c911c2) (w 0x8c2e585891ca6 0x32648882850172 0x4e403d83d101ed 0x1c06e80db0902))))) (q (q (q (q (w 0x22b42c48e5310d2 0x42c56285af09ae 0x2e409189110192 0x84404b800b0002) (w 0x2e62698410812f 0x2a3c05c822910c9 0xe6c11886f30e02 0x369c03d88430802)) (q (w 0x36c39788ad0272 0xabc2e5820501ba 0x21544fd8023155e 0x23e414285af10f2) (w 0x3de5d286168193 0x2d0c39381430ed9 0x14f445684f50702 0xa141ac8315005e))) (q (q (w 0x2e2085c589109a 0xe5c19b82db039e 0xed415640b9909a 0x394c05c88ad09ea) (w 0x162442680e70216 0xa142d788f90192 0x2c000826104e2 0x169a04bc211012e)) (q (w 0x1dd437984410662 0x217412989ae8173 0x2e403285891392 0x24f437b817501d2) (w 0x42408183c10fa2 0x25c10885af0002 0x1f72032c00b04c2 0x156411c855f0fb6)))) (q (q (q (w 0x25dc13b8215073a 0x4da05cc3c112ba 0xa1405c861705ba 0x844000826100ca) (w 0x2f7a005c0970016 0x19621186171332 0x5ca04bc1d30271 0x173c23040c9945e)) (q (w 0x24d43eb80af1a9e 0x29aa008c3c10022 0x2be21180ab186e 0x42420b843d0ec1) (w 0x2c72040e78206 0x279c6fa40018002 0x27ca005c03d060e 0x9f40d880231882))) (q (q (w 0xeac0fc801b074a 0x6e4998c6911ee 0x6c0058c810df9 0x12a200dc001097e) (w 0x42e49985a50aee 0xf42aa84650be9 0x29402085f48247 0x37d4582823f167a)) (q (w 0x6e00d80010246 0x17d2020c0bd02e5 0x12fc01e85550dd2 0x29405e84a8814b) (w 0x2f623b8c14814b 0xfb200dc0010036 0x137a0acc69704aa 0x5bc59c8ae90a1e))))))))) (q (q (q (q (q (q (q (q (w 0x12fc0158479131e 0x5be25f898a8057 0x40c6c1a50aa5 0x39dc0948100834b) (w 0x199c45989951286 0x7e415580230cbe 0x5bc6fa82590606 0x400d81a506e2)) (q (w 0x155432b85f48203 0x404000801b007a 0x6963e184a8807b 0x400d8101007a) (w 0x35c0d080448037 0x9640118a271882 0x12c400d83fd0b52 0x77c1f0403d8002))) (q (q (w 0x128427484eb0696 0x15dc0b987550a22 0x131c262803d0af2 0x2fc03c403d8002) (w 0x1141f6810308aa 0x31046748903049a 0x5cc0118a27062e 0x16b412c801b11de)) (q (w 0xf42d285770af2 0x684021403d8002 0x26542738e2c8087 0x14bc37386dd12e6) (w 0xb440118a271882 0x16a42bb84b10eaa 0x289c33440798002 0x10c258807904b2)))) (q (q (q (w 0x11dc54380008087 0x181c02185ad0b4a 0x400d83fd007a 0x25cc31a8030807b) (w 0x1f0443880188087 0x1d4a03cc851112e 0x14bc57986dd1356 0x8c513866d00f2)) (q (w 0xe0205fc01b07fa 0x1c8c4338861050a 0x4063fa88350c1e 0x165c4ef80ef126d) (w 0xd1417f83d31942 0x1b9c3ca846d08d6 0x121402180790d7a 0x289c05f8c410cda))) (q (q (w 0x404249858f0046 0xf4000801b07fa 0x33c19985c6807b 0x107c316407984fa) (w 0x9dc0c9854b1c1a 0x2b9c03c82a70552 0x185c459895d0cbe 0xddc6d381c70a26)) (q (w 0x38243a8877306e6 0x119c0d0883f0ffe 0x176c2ba809a817f 0x814022825f04b6) (w 0x2cac19981488137 0x71c04d807b00ea 0x1ea43498cf70e86 0x163c1bc837f106e))))) (q (q (q (q (w 0x13141b885af0926 0x8c00d8467098e 0x6c05f800109ae 0x426384c5007a) (w 0x152c531409b8046 0xc5430b826512ba 0x1ffc44587731b4e 0xccc5954101907e)) (q (w 0x27dc03d853f00ea 0x33dc41e81b91252 0xde410287f10d26 0x26c01184c506e2) (w 0xe442638bc91996 0x404000803d153e 0xe4466580230136 0x6c2338a9f1792))) (q (q (w 0x1b5c023403d8002 0x96c32f852b0c46 0x11445986e704be 0x13ec10289290062) (w 0x14b40e380230e5a 0x12c454f83911a22 0x21643d887f5098e 0xdd4430860f106a)) (q (w 0x401e883510c2 0x2fc080403d8036 0x57c234404788ce 0x22fc06f8361086a) (w 0x21404488b31286 0x1d0c022865f0cce 0x20dc3f887a90d26 0xde41c182051212)))) (q (q (q (w 0x23bc2338023008e 0x11e0008c010722 0x8c39682050089 0x6c023860f10c2) (w 0xce42bc85ad04b2 0x16942bb88ef02e6 0x66a01ec001007a 0x1e7c3ff873d0006)) (q (w 0x1a8a001c08d0fee 0xb443aa83ef0aee 0x369c30d868d06be 0x124c2c78e290006) (w 0xe04683910b5e 0xa6407781b90799 0x71c44c80d7040a 0x212471b874510a2))) (q (q (w 0x23400187f30f5a 0xe4454f8c010b5e 0x2bcc2ed80c68007 0xfe41fa825f04b6) (w 0x226406b8205038e 0x20fc3d4874319ee 0x30040018833106e 0x39ea001c391153e)) (q (w 0x1a44464861f1212 0x11b2023c08d09ce 0x22cc4a18e8506c2 0x197c33380850112) (w 0x1d0c1028909008a 0x11c41f87a90d26 0x1d540b982d10672 0x16b42d282590aee)))))) (q (q (q (q (q (w 0x23bc00184850962 0x328c68d40038722 0x297c1028513061e 0x183c4308d1108b6) (w 0x1cb43fa8835108e 0x300454f80230006 0xe000801b007a 0x1ffc14289210a35)) (q (w 0x4ca01ec379112e 0x21143a9828501e6 0xf4023c83f0fe2 0xa1407f403d88ce) (w 0x20d4423886710c2 0xda435e40758fea 0x20143ff842308d6 0x26e3fb879f0fe6))) (q (q (w 0x225c05fc9210971 0x1f340a540c790a2 0x8146d387df1166 0x3be249858f0046) (w 0x126c04e808b0275 0xbd428a408b822a 0x81408284e71646 0x26544a1846b0046)) (q (w 0xa14099865f0cce 0x3bc3d6884910ae 0x20ca04dc09b018e 0x1d401e809b008e) (w 0xe00d80010006 0x6d201ec7d90fe1 0x11e44b80230ee6 0x4cc04dc1970cc1)))) (q (q (q (w 0x11c1bc8845050a 0x8a063c467007a 0x125c14a81c10896 0x187c4ec8133010e) (w 0x1ac40bb88c912e6 0x11ac35d86370d7a 0x1fc43ff84230cde 0x124c000858f100a)) (q (w 0x21f41fc815e810f 0x2ac4758be70eae 0x2ae08c80dd01ca 0x16c10780bf1121) (w 0x16e249858d0156 0x2112055c3b50fbd 0x21c02380ab00b6 0x142023c0010b1e))) (q (q (w 0x101417982ff174e 0x264215866f0d02 0x27344a1846d08d6 0x197c3328667132a) (w 0x215c42882850266 0x11c3f988491066 0x124c2c78075018e 0x400d800302d6)) (q (w 0x1a542a382e28007 0x319a00dc9991432 0xd8c36b801b0c2e 0x34244348d6d083e) (w 0xdcc1bb85250b16 0xc544908a5e8037 0x259c00d81191a12 0x11f42d780a71a02))))) (q (q (q (q (w 0x146c49089668037 0x6c6808e81050a 0x2cf447d8b368037 0xdec38c8c63008f) (w 0x17ba028c8bb0fe2 0x139c018813905ae 0x1fc43cf87f71c62 0x25dc54b80230c3e)) (q (w 0x1ac435988c9132a 0x1fec028846b0d7a 0x1460b588050846 0x318c59e88fb0f9d) (w 0x2bba02dc8bb195e 0x165c1b681f515ce 0x237c20f849f05a6 0x15c02d846b09ce))) (q (q (w 0x18fc346865f0d62 0x2346d3861b1166 0x211408c858f0046 0x5ac3e6887d1112) (w 0x3745bc8ef880af 0x185c6f988bf165e 0x4640da81970046 0x14402b8423050a)) (q (w 0x6e00080030036 0x14600d800319f5 0x14e428684cb0c31 0x87c10640578a6e) (w 0x7e46ca89391326 0x1c84631831100ae 0x8c046837106f6 0x264c3488d0680eb)))) (q (q (q (w 0x1c82043c08d0086 0x7e410180570952 0x213445d8075010e 0x215c14288331092) (w 0x1d601187f302d6 0xd2055c23b07d9 0x2fe072803582d2 0x1eb412c82130e8a)) (q (w 0x126c14d40c79092 0x2cc08a817d0806 0x234c742813913e2 0x302c497865f1166) (w 0x75435e8099018e 0x6e44f981ff03f6 0x1eb44268023011a 0x215c14288331092))) (q (q (w 0x1d442787f302d6 0x6c000800300a2 0x1ee4102814a8037 0x369c459858b1c42) (w 0x259c680858f0046 0x33ec00d80010006 0x187c08340518006 0x1d635889950d7a)) (q (w 0x1fc471882050659 0xf401180c78ffe 0x18444b40ef8ff6 0x814196814a81ff) (w 0x18fc31a80ff06f2 0x23430d88b3036a 0x304207fc58f1b4e 0x211404dc2850136))))))) (q (q (q (q (q (q (w 0x3fc41f820500c2 0x4077802f0046 0x146028801b0006 0x20cc42883a30045) (w 0x6c028884d08ce 0x12a402b401b8006 0xa1460885d703f2 0x197c45d816b10ce)) (q (w 0x184401184fb1166 0x20d400187f50002 0x8a028c01b0c1e 0x219c00380db09f6) (w 0x21842c5802f00c2 0x1fd400084d700a2 0x20d442c800310ba 0xaca003c01b108e))) (q (q (w 0x8c27d81b901b6 0x1fd40b58867050a 0x217c423883510b2 0x6c00386110002) (w 0x57411a40038006 0xc3c168841d180e 0x1af464784e708d6 0x1c641b880310d22)) (q (w 0x42c49986e903f2 0x12fc3cf87f718d2 0x1a5c20b40078046 0x2f244aa401b853e) (w 0x1464028b4d018a 0x10cc3af82eb12a9 0x12fc1ff801b00a2 0x400388050002)))) (q (q (q (w 0x1fc40118e3111ce 0x26341f640078002 0x2f40004051960a 0x1a947464007800e) (w 0x195c3f883030582 0x78c15e85f481b7 0x36a077c6570ad6 0x2942003c001000e)) (q (w 0x1b9c0e3852f19d2 0x81439e80310532 0x8c4818e3101c6 0x1fc43cf87f70b5e) (w 0x36e26b803d0ffe 0x11ac1878bc90c15 0xc434886bd06ba 0x1e7c3fb8023040a))) (q (q (w 0x36c40282bb0ffe 0x1c01e87f10002 0x12c45af40db8006 0x1b9c273852f05a2) (w 0x38c410280310d22 0x1fc43cf87f70046 0xe5401886e681c7 0x11dc07140ff840a)) (q (w 0xf43ff800101b6 0x46a06dc003000e 0x3fa071c7f108f2 0x17dc40280231c62) (w 0xf406d80e30ffa 0x1fdc3cf80070ffe 0x373a003c0030002 0xf634884e705a2))))) (q (q (q (q (w 0xf4464897300a9 0x31a449981f906e2 0x2f4011808d0a16 0x48c0054055897e) (w 0x4e430f803d06e2 0x6c0818023011a 0x40018055097e 0x6c1758dfc8017)) (q (w 0x56461d4055897e 0x15472440db88ee 0x2c0078845184a 0x2e00380010006) (w 0x382402ac331180d 0x6b45e48a9f0dc6 0x56c02a8ccc81c7 0x15ec5e48983153e))) (q (q (w 0x15ea02ac4c5098e 0x38c125824d033e 0x3fe1bc8c010b5a 0x2f9452e82051ddd) (w 0x4e406e81030bda 0x23244b9861f1a6e 0x3fc2f3803d076e 0xc011808d000e)) (q (w 0x72c17e403d8002 0x77c07181e10026 0x1542bd8a9f09b2 0x23401e84c5098e) (w 0x4e00080030046 0x1b8c01ec2870291 0x6b42bd86ff01c7 0x131423b890306f2)))) (q (q (q (w 0x12bc11d40ff8002 0x35c321825902f2 0x8c37f80e3040a 0xc1e180010af6) (w 0x12c426280ff0bce 0xc011808d1206 0x4005801308ee 0x3fe04b877081c7)) (q (w 0x38c18b41019892 0x2c000801308ee 0x107417282428027 0x3124726812a81c7) (w 0xa1c5e48624820f 0x131426b80e3020e 0x10c37340e39242 0x814591852f10fa))) (q (q (w 0xde4011810b811a 0x38e00084b101c6 0x16ac459855f007d 0x12b406e824f1a6e) (w 0x107417282df17ca 0x41c63e803f89ae 0x8c609808d0ea2 0x6b443888970dc6)) (q (w 0xbac26b837906ee 0xd9c177803e8237 0x2343a8810718fa 0x1b8c19880231826) (w 0x135c0d68871112e 0xf3a01fc00105d6 0xcf418e83d30cfe 0xd74236846b05e6)))))) (q (q (q (q (q (w 0x1a4435e804909ce 0x12141e18043197a 0x234102810b05fa 0xbac08d803f0046) (w 0x1c00083ff01c6 0xc26b80130016 0x10741728100807f 0x3fa071c8710f82)) (q (w 0x21c43e08c491c9a 0x40637f862481ff 0x402083c0df051d 0x11dc07180ff050e) (w 0x8c0468001098a 0x1c0058013007e 0xde408540e38006 0x1c258802301c6))) (q (q (w 0x22cc15c40e38026 0x41c0ff81fb1a6e 0x1d44142804913e6 0x21c471788970202) (w 0x23423b84930f82 0x139c16884a681ff 0x42c24280430d22 0x23407f8379040a)) (q (w 0x38c23b80231826 0xc0008013007e 0x33da009c00b000e 0x1542bd81df153e) (w 0x16b201fc4c5098e 0xcc460380e399d2 0x3fc57481e081ff 0x1ba44c187ab0662)))) (q (q (q (w 0x15ea07fc03f05d6 0xfe01f80ff1c66 0x3fe2da854316f9 0x311a080c41d05ca) (w 0x2262083c103024e 0x16d401185150706 0x864194840306c2 0x9dc027801f0a86)) (q (w 0x41c09c8279026e 0x12c426284ff0202 0x193c45987a9106e 0x273433089770cbe) (w 0x211414281330cca 0x93c2d5401f807e 0xb7c5f2855f095a 0x211420e81010b6a))) (q (q (w 0x392407f404f807e 0x13c4c18cbd18fa 0x193c4bb801f05d6 0xa14099865f0cc2) (w 0x7e41f803f108a 0x9cc2e3851d19ed 0x2f342a48d92807f 0x9f4099865f0c9e)) (q (w 0x20fc2bd82cf007e 0x20f40dc847715d2 0xfe23b8023171a 0x20f401f82971089) (w 0x4c41f8837003e 0x1c00180010016 0x2d546b585e68017 0x2f3c0118619011a))))) (q (q (q (q (w 0xc2c01140138782 0x7e11783c1057e 0x1654312892105f9 0xf045528013003e) (w 0x156a00fc001045e 0x54c5c58173077a 0x17dc4738cbd030a 0x25140f083250662)) (q (w 0xfe23c8ae912de 0xc003800b003d 0x5d45528dfc803f 0x309420e8e490782) (w 0xc62027c0ef108a 0x1a0c116817700a6 0x13e41b184870d86 0x16cc294842f0856))) (q (q (w 0x25dc4e689431caa 0x1994333864f13b2 0x3814099865f0cc2 0x20fc2fb8845050a) (w 0x7c41e8837009e 0x124c003800b007e 0xc1ff80010b1e 0x39740ee813c800f)) (q (w 0x25a005ce7f140e 0x21a43dc876d1392 0x1074223858b003f 0x26c4293855c809f) (w 0x60412b405384fa 0x347c360826b01d2 0x13942e482870446 0x272453a8e22812f)))) (q (q (q (w 0x374c39380970eda 0x6e42c5808d00a6 0x8c23e800b1a12 0x26c46e9872680a7) (w 0x347c28c81ed03d2 0x14c2658b3d153e 0x8c2c58d090372 0x260c027847d0016)) (q (w 0x4011808d1a02 0x14e1db8ade809f 0x7e00f84330ed9 0xb9420c834d0339) (w 0x7e4536810302e6 0x7c6e989f30e4e 0x342444481b9050a 0x14c0b986990b16))) (q (q (w 0x8c046847d105a 0x1c0278d010002 0xcf418e404f8006 0x31343438ae1022a) (w 0x41435e81391232 0x10c45988d3132a 0x8c04682050296 0x162c71088690f72)) (q (w 0x34041ff80010b1e 0x259c0018007009e 0x30c226404f800e 0xe9c56f4053927a) (w 0x11e2d884f3008e 0x11c20e890d0129 0x40c09c861712ee 0x11242af880500a6)))))))) (q (q (q (q (q (w 0x15c11c890f0b02 0xdc41bd87190d4a 0x1ce417e85e70ffe 0x11e04683c111c2) (w 0x2561e0856b0345 0x3741f982d1113d 0xf0420d893d061e 0x15c76b805a812f)) (q (w 0xa1473e405b86e2 0x112410a827704f6 0xf0404a805b0472 0x23d41878a6880b7) (w 0xb841f8844505a2 0x47c31280a10187 0x1a3432f805b05ee 0x185c30d88b312ba))) (q (q (w 0x179c04b81030272 0x2341e088bb05fa 0x268429c4047808e 0x107417284cb021a) (w 0x4023802280b7 0x11e001804f000e 0xe743d580110471 0x238449e805301d2)) (q (w 0x15c41e40a1812a 0x9e415481b903f2 0x185c459895d0cbe 0x343c09b40ff8fe2) (w 0x1c7c25480ff0203 0xa1405081030b96 0x1fc404a8023108a 0x4ba050c3c11176)))) (q (q (q (w 0x395207fc3c10ad6 0x1eac30b87d712ee 0x374074841d0276 0x40c623893d02ea) (w 0x41c0588138820f 0x1fc44228285107e 0x1343eb883c8163 0x24f407480230f56)) (q (w 0x23843f88837188e 0x402074c0ff108a 0x3a40118df30bbe 0x3fc42282850162) (w 0xf0447080a1107e 0x13c02387f10002 0x592003c003000e 0x111c0b6898318fa))) (q (q (w 0x142c17581f910a6 0x2f425f800b18d2 0x2e00080230e5a 0xcc4500807101c5) (w 0xbac4c187b300c6 0x142023c4bf0036 0x5e4304846501ba 0x217c23b81b91876)) (q (w 0x2c011872d008e 0x1c3fa80010006 0xf0c63e87b28017 0x4241a18769068e) (w 0x369402240478206 0x8c10282eb008e 0x136427982c6808f 0x12c426280550a56))))) (q (q (w 0x81402186e7008e 0x742023c02310b2 0xa0408a811101c2 0x24a41e6825b04be) (w 0x217c0dc86cf13e6 0x1cb41028747008e 0x21643d880231206 0x63c42f404790c2)) (q (w 0x246406e81030ed2 0x81469b81391c46 0x22cc46980230e5a 0x219c14281330cbe) (w 0x40058861008e 0x1c41a87f50006 0x5c0070c22 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031647),(1,1008926177123377183),(2,14698537099),(3,1008919572738744351),(4,1080987620459036702),(5,1008919573946703903),(6,69521278363136448215449715),(7,139104932995150),(8,5111763978252034913687305989480562),(9,616566985868133271358419886111),(10,139104932995279),(11,14161666199),(12,20771215915287549316696197796276199441),(13,76171514199764863850594419),(14,139104932995102),(15,4665340483914836671786736723157006),(17,46),(18,139103322112200),(19,2292172283452076152647312891723807),(20,9187564045425673248975),(21,75264524660127114785833074),(22,8671005656366835449920),(23,121510666289266),(24,1072086299564922611997169934350),(25,1720455),(26,1121528813802946710),(27,82209907568657337927475207),(30,8265132257349846892683),(31,1121525515335458930),(32,9335174030110903337160),(33,130869909614858717284786190),(34,2398328957551734112270),(37,106394143082153009004421199),(38,309519165923802827066224107567),(41,1121516715752243314),(42,76473745627648023697580251),(43,9187564045424129343602),(44,1441283831818100796),(45,5050916745209433633302956179202107),(46,8670960626971927199878),(48,139104932823154),(50,10589106706979375243290),(51,122414291183444772698447894),(52,936862535705043083),(53,1892559),(54,616563661100777467167625453615),(55,11142342353119804121105),(58,1589814654228750350),(59,1058472921126355058),(60,9335133494963396804669),(62,127007821758663),(64,74962034932788728581177458),(67,2089335801365410400344740660109343),(69,1012721393246394805571377389593),(71,13577312604388260847633),(73,932325396946477086),(74,9335174030110098047090),(75,8080367521304863432735),(76,1585335794821357645),(77,309519467786282299260091629599),(78,15089589791725851959306),(81,15100739608),(82,1139547611097522321),(83,9335137998015014060238),(84,1062978718233239690),(85,136901547049110),(86,50180425894265383641185104880162127906),(87,512550097742866670766921080854),(92,1032511514078871907357809926170),(94,1121528814071767155),(95,1121528813802946713),(96,1139547610426384498),(97,454653634123149217505616257984327542235167),(98,16912711741),(99,72543149699350865264459823),(100,116562125750422),(101,136905305669785),(102,1053968771340427378),(103,131951865233469),(104,13577312604388663361575),(105,37782326473739374294351901),(106,8855139778498327207950),(107,4169432579004432842799),(108,9187564043226247192749),(109,9298280541963685781619),(115,68010157973018285940400155),(118,1139539913039536242),(119,9335174030110903459954),(120,1040455223813054579),(121,6510963002542203947807878729392159),(122,119851062648859),(123,1292601820317581372),(124,1010265462141132823406800633881),(125,43223045924703183296651290),(126,940939013525403965817992208413),(127,9335174024062784094322),(130,124836680667673518697365535),(135,123709890822174),(137,14942272545964605792262),(139,69517182640943952485113903),(146,123709286916303),(148,12323713114717175406609),(150,4169432588351825379376),(151,1121530463070601422),(153,175929444278332),(154,67707889381440897778180110),(165,68457675951880885720917222854052151330),(166,11142914320168420458531),(168,282282671486287045049010348046),(170,91819019944070),(171,1121513419297931378),(173,124804368777350),(174,132506654916777),(177,14905419600110310195234),(179,9335174029561080381554),(181,1139547609553813618),(183,1139547611097522290),(184,1121526615115620416),(185,14228750536),(186,120960977158258),(187,194621209362531),(191,1324114368224616454),(193,1017933921571094631),(195,126455112851590),(197,1360215739990261774),(198,1121528813870252146),(202,9335174029561079971954),(203,1032479775902164654429017956383),(204,123709823811729),(206,1085497266796888209),(208,1080983764852793371),(210,9187564043225172942962),(211,127008761061545),(212,8302025745494313156753),(213,128647155802155),(215,9335174030111239102689),(218,309519467786282299260091490318),(222,139103322218696),(223,1116976274834137118),(226,132506923425997),(230,1080992561818869790),(235,132506252378321),(237,9335065931620184891531),(242,17614157433571938891911315331521527814),(243,1035951619890266128),(246,1139543211641249949),(247,94902890714776554564698127),(249,8744319704667785756728),(265,479138343840596640478417246265181223534617),(267,990902972991135771),(269,8707709947697018126400),(270,1745043),(272,12013690994),(277,554659403035507676338421456927),(281,1139547608681250930),(282,1058456975187476648),(283,63140865398124028221031242144504447048),(284,15705358563),(286,37781330205424962569977873),(288,5111677294940614014476529269202970),(291,12987624843754615832606),(292,76171514199766512648708300),(297,123709890879645),(308,68006025366425663801868302),(311,1121530463137849554),(326,1121530463741853896),(334,3925366737142264389427441521291632739199762457),(335,9298280541963484373107),(336,9298280541963484111028),(338,11142342363015744405542),(344,9298239996916614832158),(346,37782510941179012280967224),(347,626472924366164547869290889416),(355,9335174027361318961352),(357,1585388572453380175),(358,1121528264047370354),(359,76473745650166570851860680),(362,1085481873164558512),(364,1468229558448218118),(370,121510733349021),(372,41875712484228992996991608041315025010),(373,15571148935),(374,34156139337725794375401519),(380,132505044328587),(382,66196436765371994835509262),(384,34154552751091272816869402),(387,1121528813870252208),(388,123709018407069),(390,34156139337708199907377169),(395,136904768807138),(397,57491484122092335728539755907505143818),(403,9335106464016898244722),(406,34155954793723862473629710),(409,139103053611165),(410,8634067138824709456076),(413,1441253593167962159),(415,129207784661199),(416,954876934147416206),(426,34458075608697675058839570),(427,120960977133715),(429,12322906976431257542726),(432,16617317561419300461217300369379508230),(434,130869909614858166656557073),(439,1139531116342493384),(448,34155069282443883503108113),(451,123709286916241),(452,11142914397690499817514),(453,4169432591649756012561),(456,16711999641),(457,37783211944481458322112560),(462,124259512238194),(464,9335174024063186772175),(465,34155954793723863614480415),(466,129206643695786),(467,9187564045973415370897),(470,1855545175393804336),(476,14295916658),(479,117112149532786),(480,14698569842),(483,120410684416114),(484,132506252443860),(485,132505379938511),(488,1695879),(491,1135030266030170142),(492,37782510941183410327478328),(496,98967590625448),(500,986399382491603098),(507,1837523629186318408),(512,128656753188978),(519,124252666609747),(520,1085491219147604110),(522,990912328102027411),(538,1751918947952836614),(548,124258908258418),(551,1080943082922696719),(554,119857236664347),(555,32342123342444148541308942),(558,1053962164874338334),(559,1049462423068196978),(567,51684936361685581805379601),(568,71335294367430789385797746),(571,15705333875),(574,15436898419),(575,16711852146),(579,36272091640008665385730100),(581,114859537981668596111482906),(583,123709890977992),(596,132505379938449),(604,37782510941179011878084622),(605,896344759624742151614636867626),(606,13282196222757367775272),(612,123709823811791),(616,255045873156951779398740230154),(618,18943669410322057190275958781101072418),(620,1139539913509396685),(621,12322933991431280402446),(622,61146921975065661993044060364001869858),(624,1035951623313670344),(625,33853944816845430664527916),(631,1067469673812541582),(640,1139547607003398258),(653,309519770017737200168606097422),(655,14942074387581001416719),(656,9298244509318241820880),(657,14351832620417824284678),(659,1139547609620979900),(664,139102919499930),(669,123709756670152),(670,1085493969134780530),(671,927827290380279867),(672,4612203982417885093917),(674,91282754871937933362118670),(679,117269973917192983598030929),(682,1085494517749325969),(683,134155586650226),(686,9335137985368885264541),(688,15052993577442286829597),(691,91284746525813397331984424),(694,136905641074802),(695,8634004010904221769771),(698,15052993577442018426905),(701,139103053766856),(702,2292177231887023076820097089806350),(704,1139547610090717298),(718,76171182126769912957845551),(719,990912328639283339),(734,1135044010866090099),(735,1085493969134690418),(737,954876934013198478),(738,1121528814071357554),(741,2398346971400487780369),(742,8633724803120554696730),(744,10588791429714879569951),(745,76171514195260713998024819),(746,136903493304434),(747,8264789916148805525530),(748,13893157015),(749,15089887040847405711394),(750,76171514195260714602004595),(751,3514655),(752,1695945),(753,13892476958),(754,623991301299109810337193926703),(755,66196436693305054948745230),(756,116562125750471),(757,9187519000631897063538),(762,9187564043223227007144),(763,1139547610426335346),(774,70424098393610355521101871),(775,1008926169741123611),(776,126458870521952),(777,11585609240453465915439),(778,9298244509318241714379),(780,136902889504882),(782,5111721883147820033823718980796447),(784,9187577554573878026354),(786,1080984316354281584),(789,1445764887162249230),(790,3394610782210705539086),(793,3350823),(796,86446239810638834926215199),(797,2398346971951317467174),(799,3481903),(802,34458075442046894512341010),(803,1116976276981882910),(805,4427745561524495081490),(807,3383611),(811,1121528813870030962),(817,14020088509750529499165),(823,215512333041766),(828,3187015),(829,1062974317032202355),(838,3481935),(841,119860592492571),(843,9298280541963484291187),(852,1121528814205984976),(855,5111761502066625447662411179319343),(861,3219811),(863,80273610948638),(864,1035908187906162790),(866,9187564032779745624237),(869,27808651527886044909617183),(870,34156139382775536758947882),(877,896338411952406284201147883550),(880,4169450606599229603919),(884,139104932921525),(886,1585333595798102089),(887,810742502202245148),(888,224308426063974),(890,1053922586415644778),(892,264946674421302480245042307086),(894,1135044010866016371),(895,15503999111),(900,4464621025927287545903),(901,97318323159183),(903,6309002671831384277006),(907,119860660609139),(918,1008919572671488015),(921,1139547610761887858),(925,123709756645490),(938,119860996128883),(941,132505983885488),(953,1080977167783157775),(966,130875075059018910893596686),(974,2951834874649078087697),(976,80273610948666),(978,80273610948672),(983,981864992377716826),(985,1008886590141939808),(986,1441187618846343197),(989,1139531664151781490),(990,4612172457769041354800),(993,1121528813870293106),(995,37783211921946417352228890),(997,1080977166776803392),(1007,37782510941179012280967216),(1024,37782916774041237999403034),(1046,1135044011469906035),(1090,120406120742976),(1094,10134569024),(1100,34155991763778153507987503),(1101,1139544860908748956),(1103,14698463346),(1104,1062978718636040331),(1108,1080984870673580113),(1111,113813011112078),(1113,3383583),(1114,2629919),(1117,126458133069938),(1119,1288079525166702614),(1120,114363102224523),(1123,1058459725644046478),(1124,3547457),(1128,126457931768014),(1129,3383599),(1130,1035947767907999771),(1132,1058459725644046351),(1134,16644882462),(1136,1204338),(1143,127008224387187),(1145,16644882547),(1146,120960977551474),(1149,16711590002),(1153,16712073369),(1155,309519165923712734181814820878),(1156,1441214007528063023),(1157,2482463),(1158,14697947250),(1163,1288079525166702606),(1164,11142315338119512449038),(1165,119857236893723),(1167,1139547610761625714),(1172,1771099123350428139534),(1177,1139543212648366288),(1182,14698070130),(1185,3514721),(1188,1139547609687883890),(1192,139104932528242),(1193,3579082729848245289008),(1195,3383643),(1197,2842939),(1198,3416379),(1201,1134987379708313724),(1203,126457662562382),(1207,124259511984242),(1211,3416445),(1215,8634067138824910782578),(1217,1794195),(1219,9335174026808475754610),(1224,14295416946),(1225,2398346971951317434382),(1226,3383631),(1228,3416411),(1234,1080987619922919581),(1237,1860030631870980113),(1239,1013431426018943090),(1245,4169450606597081890863),(1248,124531166457979011974307899),(1253,4169450593402942357552),(1254,3481969),(1258,1139547611030405333),(1260,3383659),(1261,94905289007684416478355482),(1262,1441187618644942865),(1264,128108541395150),(1272,11142315338119445266446),(1273,2398346971951317467150),(1275,2398346977998698528794),(1281,7342241038884137459786),(1291,109411771653779054783848495),(1292,3416427),(1297,1058466323049865370),(1301,14020088508102268911676),(1303,13893181590),(1318,1085491219280551951),(1321,16710967353),(1327,2951834876848101343246),(1329,94904624852840169098043423),(1330,309514329630174494103362068497),(1334,2213875024314985824270),(1344,13356005721448725102666),(1350,12765709902292852490266),(1353,3579082731499056414746),(1356,1139539913509298381),(1357,13577312604388663763017),(1359,16980582581),(1367,4611978784841981575194),(1377,4612172457769041354808),(1385,4612208486017445355549),(1392,1585329197751697487),(1401,4169432588352093814832),(1410,136905574195431),(1425,37783101295536166142435376),(1438,16712081577),(1442,15101173963),(1450,130306826453197),(1453,127000640020519),(1456,1878069771875614780),(1474,157784281153592),(1478,136904701657289),(1479,8265082710607321956496),(1482,98416425255046),(1507,4612231007314788229180),(1508,1892487),(1522,15503794326),(1530,1139539913106366621),(1533,1080943079298834479),(1536,16711999657),(1539,1139539913106604205),(1541,1441220604597854264),(1544,1441220604597854256),(1545,16712007833),(1553,4612208486566060326968),(1554,616566985867709923647262564411),(1557,11806479192865622056977),(1565,1121528813870399654),(1568,113259361722383),(1569,13577312602188029493265),(1572,131951865233435),(1575,113253993013263),(1578,98967590600734),(1588,1139543212648366256),(1592,2957607),(1594,127008760971369),(1597,1139547606466494494),(1598,1058466873409249419),(1601,8043708243427744768027),(1603,1085466478122246174),(1604,15435980830),(1610,13355929156955920621615),(1611,1135026959375114270),(1612,129208119345182),(1613,15771574302),(1616,36271648864107700828045351),(1622,8301940166106209722426),(1630,9298240006262598221958),(1648,10133684248),(1651,127001244287006),(1660,1035908187906162803),(1664,15435980858),(1668,128658296430698),(1677,27505239328232134907518990),(1683,10551947470166701629457),(1688,1441214007528095791),(1689,1621361843598065703),(1692,2398328957001978265617),(1693,131951059410991),(1694,27808651491857247890653210),(1698,5276061572045281288234),(1701,1139539912234213546),(1706,34458075608697675394416658),(1709,12987070839973862924305),(1712,176482018385934),(1715,29319808793399880902377501),(1737,11585037196439035723823),(1739,6368958896100940945220405467365416),(1744,1085494517279621265),(1747,10551947481162623344671),(1748,11142306355109513519118),(1769,2914878330610391531537),(1771,34156139337732942140547119),(1772,11142761224169368928294),(1775,8265136755452319170704),(1786,136905372786872),(1788,139104932765880),(1789,32342123274879160088256529),(1800,9298212975316300472413),(1808,131956831314032),(1809,1288061931101593614),(1815,1080992560945946667),(1816,113253590360079),(1819,981883686357368922),(1823,15435980864),(1839,10552465437450163183638),(1841,1135026961186545691),(1842,8117414155483744403483),(1844,10552519474048621862934),(1852,6775032975216187035233614089805838),(1854,1135035757279698987),(1856,138553901154419),(1857,45639163565476566330982414),(1864,1288149350664626190),(1877,1585335794821455960),(1878,1414224295265525786),(1879,16175128777),(1900,103916265373852),(1911,1080980472493310064),(1916,12765561280206010277919),(1917,3394610782212584628246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2386730 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x368425482e512fd 0x374c0fc8723060e 0x8ac39681b913e6 0x3bc4338023050a) (w 0x11e01f885f106a 0x28ac187841d11e9 0x27644bb81771502 0x19bc32f86610d76)) (q (w 0x17dc43382850266 0x217c24987f50b1e 0x1fd40238861007e 0x7e402b885e808f) (w 0x197c13c8c110372 0x185c45984a912ba 0x25c08181390bae 0xa1439688351176))) (q (q (w 0x11c011809510ce 0x1fd400080030016 0x3584698404f800e 0xa14011872d012e) (w 0x20d43fa80ff10ce 0x2c0278861008e 0xe0018001000e 0x144c2d481311db1)) (q (w 0x149c29883b707ce 0x15ec0b982c70aee 0x56a003c4d9171a 0xcc1f183570b3e) (w 0x2e1db826f07da 0x2c37e84c502e5 0x10a42a180d28017 0x1cec2f5403395a6)))) (q (q (q (w 0xedc03e40478782 0x1122027c3ed07de 0x136a028c017172a 0x1c640fa8c4316b6) (w 0x32202bc7ff17f6 0x18e0b982db0bb2 0x1c6243816109c5 0x1c644028d5b0ffd)) (q (w 0x20c6d4407d8fe6 0x1482041c38b040e 0xe5c29d84730996 0xce2a080328143) (w 0x18a047c4f3011d 0xea439340639322 0x18407f802e8163 0x1c5c4ea81728193))) (q (q (w 0x193c32f89c081a7 0x38e271823681c3 0x3a60da807b015d 0x3be3f680030efd) (w 0xada080c4f309b9 0x17a41f54107858a 0xc7c1b74107820e 0x532083c1070586)) (q (w 0xb2c399410b829e 0xbb433384f31286 0x13cc6eb410d9a62 0x9f44a4891f083a) (w 0x1e243c98785021a 0x313c134410d8f02 0x1e0440580f51012 0x2540b54111902a))))) (q (q (q (q (w 0x56c0aa8c3a812b 0x46e00088dc822b 0x92091c0f31821 0x5ca012c7170742) (w 0x55a093c82d043a 0x1ac08d412b877e 0x108c07082788263 0x4c454c80d2827b)) (q (w 0x48a0a6c47d067e 0x81442688890846 0x11f419f8e210b16 0x53464486110046) (w 0x1402091cd011c7e 0x54e0308459130e 0x144411988c10151 0x54c6a58321069e))) (q (q (w 0x2a7c076806108fe 0x260c3d040a98262 0x1882076c3d1000a 0x2bcc1f681538962) (w 0x5cc1b8856d0772 0x55609888af06d6 0x24402186bd00f9 0x1ffc10287f700f6)) (q (w 0x1c6203ec0230fda 0x5541b8838f0032 0x1e7c197807d06d6 0x1fb43ff82050fee) (w 0x20143f984230046 0x1f447087a080fb 0x1dfc3fa80a901da 0x2a203ec12307a2)))) (q (q (q (w 0xc0444240a98246 0xd3c276836b0362 0x474062846116aa 0xf1c0958a230206) (w 0x1743128cbd0442 0xf4401180050656 0x26441a0405d8262 0x349c38d88c701db)) (q (w 0xb405780dd00ca 0x203440e80f51016 0x3b2016c0230f02 0x15b41dc8b2302a6) (w 0xdac0b98371075e 0x8c1028131115e 0x13b4047872080cb 0x2734032805f0122))) (q (q (w 0xcbc42b8c110cca 0x1862047c023040a 0xc32057c131115e 0x244276873109e6) (w 0xcbc01180af00be 0x238465e808f0232 0x23c04d805d07a2 0xf444708cbd00ba)) (q (w 0x175a02fc023040a 0x219c14280650122 0x32f4197805f0c1e 0x174011802d11c2) (w 0x48c05483d100fa 0x1ec076844e80bf 0x214407481b501ba 0xb402f8861112e)))))) (q (q (q (q (q (w 0x1f4091805d0046 0x24c032405f8152 0x1e4c3c482b10f32 0x238465e832f00be) (w 0x48c02e802d07a2 0x13b202fc0a900fa 0x231c277873108de 0x7d2032c3210592)) (q (w 0x13b431f84f301a2 0x245c0d886e70c36 0x19403d8d1b0086 0x1e64444887d10ae) (w 0x1ba032c2050642 0x13bc39084ed0362 0x1be19082c9118e 0x126427684f31375))) (q (q (w 0x1ec4f989930362 0xc840cb884d00de 0x197c4698661050a 0x24a037c2051822) (w 0x1bc15888c711c2 0x175a037c02300ca 0x211c307891711b2 0x197c459806f0f12)) (q (w 0x81403282851822 0x2a402e8023005a 0x19602f812300fa 0x6d403d88c7089d) (w 0x1e4c430889710a2 0x174016805f00ca 0x8c091807d0152 0xe64393402d80d6)))) (q (q (q (w 0x177414284730b96 0x162c38b888911aa 0x53471f8d010262 0xb4011847d067e) (w 0x934517405d9912 0x174098895102ce 0x18641a988a080bf 0x17842648125197a)) (q (w 0x17402f82cd11c2 0x1ac098802d07a2 0x41c1e186c0805b 0xb400283d10b16) (w 0x134444405d8262 0x34242c585e480bf 0x8c71f805d00cb 0x141e88625005a))) (q (q (w 0x2a4c2a7846c80df 0x37c1b0854b086a 0x193c4a188bf14c6 0x1f632f86671166) (w 0x147c4ae821914c5 0x97c05681630c7a 0x9fc140807d1212 0xce44fb8089010a)) (q (w 0x213446a8d1b0e9a 0x34c3dc886910ba 0x162c10281b90196 0xb40988e211a12) (w 0x1bc71f8d010046 0x194710406f9912 0x1bc01680231c7e 0x25bc0c186c080cb))))) (q (q (q (q (w 0x332037c3d1000a 0x65203ec065005a 0x8e4042c581002e 0x4c40168065011f) (w 0x147c10081628123 0x24e26889f103e2 0x2cc77c895b0c25 0x26e40587ed016a)) (q (w 0x185c05d895d0c25 0x1fb404d81371df6 0xd5204dc80b01ea 0x2a342348a9b0626) (w 0x26644a186dd080e 0x24c31e864111a6 0x200414582890136 0x24440e84f50846))) (q (q (w 0x202c20087a50092 0x20540d5880d01ea 0x1e8c40788171026 0x1f401183d10fda) (w 0x4c2054c02d00ca 0x127436640ad811e 0x2be10282a50932 0x25dc05dc23708d1)) (q (w 0x1b7c1c1837f1286 0x32e2958af30dca 0x255c03380b5080d 0x224089851f1166) (w 0x1c0c1d680ba80cf 0x19c2a240b58d62 0x12d40b180b511a6 0xa440658499096e)))) (q (q (q (w 0x13d4211859d052a 0x1fcc10280ad100a 0x1ff43ff87fb0fea 0x4c42c7879f0fee) (w 0x255c18d40678046 0x197c1c9838306fe 0xa143ef80490232 0x1bd4708884f1822)) (q (w 0x170a056c85f1122 0x3944c880630646 0x107c1d98ef880c7 0xe0c30b83f71332) (w 0x15d406f812d026e 0x5ec2ed80630eae 0xa9404984f70932 0x21f43e68049015e))) (q (q (w 0x8140dc892900f6 0x61a031cdfb0e62 0x96412b86450312 0x242410a80dd0166) (w 0x177c32f827b117e 0x18f432088d312ba 0x27dc13f828100c6 0xf44731887d10ae)) (q (w 0x18e01181b9040a 0xa1424483931091 0xf443578063009a 0x18e2008023040a) (w 0x1874031886900bd 0x24420080ad0372 0xf440118359040a 0x19403e80a900ce))))))) (q (q (q (q (q (q (w 0x103c365405f805a 0x225c14284230f8e 0x38bc42881a1010a 0x2a4033805f10c2) (w 0x8e4098802300fa 0x1e6202fc065005a 0x1e243c8804d010a 0x1dfc3c587810f26)) (q (w 0x4c411c806500be 0x17e0358023005a 0x92031c6af0f65 0x1ac02f813100ba) (w 0x1760358e20804b 0xf44002898319f1 0x162c608888880cb 0x39a2033c8b30cbe))) (q (q (w 0xf7c1cc83ed01ba 0x17742e9828d08e6 0x19c09880230e2e 0x34040328e3f040a) (w 0x174012805f0046 0x1ac047402580d6 0x8e4012806e80bb 0x3144004065805a)) (q (w 0xb34264841d04a6 0x6ac40e80f509ea 0x8c3f68817102a 0xb402f802500ba) (w 0x39f2033c0650262 0x34c44fb866116c2 0x157c06284550b3a 0x1324146841d04a6)))) (q (q (q (w 0x81409882cd0bc2 0x17c012805d0046 0x19c0328131005a 0x1c0c2af866280df) (w 0x193c146841d0ee2 0x9e42f084c90286 0x37ec14282cd0e56 0x222c0d08851112e)) (q (w 0x19c03787ff1c5e 0x9402e802300ca 0x1ac098802d00be 0x34ca02fc5e3004b) (w 0x8424c817f18e2 0x27cc31d819105f6 0x73414289bb1396 0x6e402f805d0f32))) (q (q (w 0x1e043c98791040a 0x4c42c780250efe 0x3a02010c023005a 0x960988021002a) (w 0x3cc07081ef1821 0x217442684230a36 0x38fc142858b11aa 0x8c19f8d01004a)) (q (w 0x82012c47d0262 0x1052016c131002a 0xdac03d801f00b6 0x1b04093838d063e) (w 0x1fec444885d1026 0x4c41e880050b16 0x4f2002c02d0042 0x217442681b9050a))))) (q (q (q (q (w 0x34243fd888911aa 0xb40028e3f0b16 0x1ac0988023004a 0x56c02883ee800b) (w 0x186447082f905b6 0x714098802107a2 0x14012c021003f 0x16e23f824880a3)) (q (w 0x5e00b82510891 0x2ac12285a30aad 0x13cc0c38533002e 0x1c347558237167a) (w 0xd9400c83850d7a 0xce41c680690e32 0x108c20087a100b6 0x1fb43fa88050fe6))) (q (q (w 0xf442c7879f0fee 0x8c01680cd0472 0x840988051000a 0x37ec0348730802f) (w 0x207442b89631122 0x12e46aa862c8033 0x26c38d807f14ca 0x202c3d2842300d2)) (q (w 0xce4407880d01ea 0x100402d838d0032 0xb402880cd002e 0x4c41e88021000a) (w 0x1fc4f9405d8046 0x1a4362872103f2 0x213c3d78e370372 0x173202fc38d0592)))) (q (q (q (w 0xdaa032c6f500d2 0x2abc03d81f905aa 0xe3403281b914da 0x2cf402f4067850a) (w 0x17414280670232 0x100402d838d0032 0x14406685c5002e 0x8c09883d1005a)) (q (w 0x1603580050042 0x8400f80179912 0xdac1018d448033 0x1afc03483230e26) (w 0x1754200805b0796 0xa140708d93042a 0xb43cc80cd07ae 0x643c881b9002e))) (q (q (w 0x4c4010802307a2 0x1ac00287810efe 0x14ec007882c800b 0x1042007c39706b2) (w 0x185423b81a70e16 0x3640148307002a 0xc243b64017897e 0x2134444882d0066)) (q (w 0xe5c00a8d010b16 0x4c40108005001e 0x141cb8131002e 0x172c38c400f8042) (w 0x1e84062845500d2 0x100402d85e10612 0x2841cb83d10fda 0xb40028131004a)))))) (q (q (q (q (q (w 0x560108023001e 0x10440fc80fb00c9 0x2d143ad80c508aa 0x11cc02d85e10612) (w 0x9405080150802 0x4c401183d1005a 0x3c0108005072e 0x11cc2f0810e801f)) (q (w 0x140108397001e 0x70c60083e0800b 0x1ba43d2833109da 0xf0c003805505d6) (w 0x179c2c5881302e2 0x3e00080051012 0x8d400ac33317e9 0x204c6008a9f11de))) (q (q (w 0x4d452f858b061e 0x14404800f01ea 0x522007c001101a 0x2c33d82c307d2) (w 0xcc4481817109d2 0x204c1e18bc9197a 0x12e440585e70b16 0x313c000800f103a)) (q (w 0x1e04404880d0f96 0x2e002802301de 0x260c007cc7d0d7d 0x1541758149088e) (w 0xc2c5878f000e 0x2fd463d4017800a 0x6626284c70666 0x3004477801518a9)))) (q (q (q (w 0x1d6200ac0190dd2 0x5c3c380151ace 0x8142c5878f1206 0x1e141bc87090f2e) (w 0xc07787930f12 0x5600280230016 0x10cc4c1800f0eb1 0x250c1758ae1083a)) (q (w 0x1e3c33387870962 0x162c60887df1646 0xde410280150f32 0xc3c287930f12) (w 0x1401180ef0016 0x5c401f84708017 0x3e00280c900c2 0x202c00ac3c105f9))) (q (q (w 0x4007881d0972 0x202440687cb189e 0x8c3f688170f02 0x12a007c00b000a) (w 0x1f7c33387871286 0x46c08687991822 0x1e2464c8379040a 0xc3bf87850f26)) (q (w 0x14011800b001e 0xf0c01e87a48017 0x2034627881705fa 0x1e042bd80051012) (w 0x204c5c689030dfe 0x1e0400087d30b16 0x202a007c00b08ee 0x1440480f508ae))))) (q (q (q (q (w 0x158c14480f6802f 0x6604e85db0276 0x7e2ba80750131 0x7a010c0270dc1) (w 0x18c39f80490032 0x844c189031792 0x13d4483820103fa 0x204c00b800f103a)) (q (w 0x43e98c4f0b16 0x202440688150f96 0x1e8c40788170f02 0x3e002800b01de) (w 0x18cc06b825f0acd 0xfd41fc85751942 0x31d444c4019840a 0x15ec16783390032))) (q (q (w 0x5e41bc870908ee 0x12ac00c860c803f 0xd6c50b82d109ee 0x37640bc801f0f0e) (w 0x234c4ca89d90e6a 0x1e3c0a58903171a 0x1343cb87990b16 0x8c0dc8709040a)) (q (w 0x1e4c3c4879106f2 0xc3bc878b0f0a 0x2c23b80ef001e 0x5400b400f800a) (w 0x203440a87cb189e 0x2c00188171012 0x56011800f000a 0x1c243cc810d0f2d)))) (q (q (q (w 0x1e243c88379009a 0x1e2c3c087850f26 0x3c01180150efe 0x1fc2005c0050016) (w 0x27da007c0050ade 0x1fc4641800f0a7e 0xe040f34015800a 0x5e01982850eda)) (q (w 0x66166802f0331 0x1e046278e230ec1 0x16b200fc0050fda 0x26ac258865f0676) (w 0xe1c37387270a5e 0x8141b883b70086 0x1b423988d1011a 0x259c3c7881310d2))) (q (q (w 0x2c479858b1c42 0x2d82010c023000a 0x47c20e8617018a 0x22342af84730272) (w 0x4bc46880e7103a 0xf0407f893d012e 0x1fb43c08809189e 0x31a012c11b000a)) (q (w 0x1fc43fd871906fa 0x9e01180050ffe 0xf04014c8d108e5 0x14010843d005b) (w 0x32b404b403d8016 0xe8c1b884e1113e 0x1dfc3f887fb004e 0x8c01080250ffe)))))))) (q (q (q (q (q (q (q (w 0x397a021c00b000a 0x31406e8d31116a 0x12600280ff127a 0x3fc30b80b9112d) (w 0x33c3b88c491c46 0x8401180050ee6 0x124021803d0236 0x8c01080250236)) (q (w 0xb201ec03d0016 0x14010803d0012 0x18e43c040098016 0x1c6a010c0050fda) (w 0x186c31f80190106 0x202440980210b16 0x8c002800b102e 0x32016c11b0012))) (q (q (w 0x16b43aa89e1060a 0x114444825913aa 0x23541028017011a 0x38844b387fb109a) (w 0x2c01180050b16 0x1400c8026801b 0xb408d80090016 0x2c0028018802f)) (q (w 0x2408d802d001a 0x143498240804f 0x1c9c11e8888807b 0x18401e832d11aa) (w 0x3400b802f1152 0x34ec004811b005a 0x1401180271882 0x225c1428086807b)))) (q (q (q (w 0x184438883f1106 0x1401788a9007a 0x46c016800d002e 0x8c0138d3b0012) (w 0x22a4620832c801b 0x162c102802f0032 0x343c787850f26 0x2c004811b005a)) (q (w 0x1352004c023000a 0x50c0df87590506 0x1c4a006c779028a 0x1e1c0068c410afa) (w 0x326c040820519ce 0x1dfc3c087850b0e 0x2c00287970f26 0x8c00080090926))) (q (q (w 0x123c1cf8472801b 0x226a00bcbe5009e 0x13b200cc3870aee 0x76c19880c51d5a) (w 0x1d8408489830f4a 0x11ca013c7ed0f02 0x207454f81bd0032 0x9c40588ef0066)) (q (w 0x1d843f68bc902e2 0x13cc10d40198286 0x276c2a4827d192a 0x205413d827904d2) (w 0x257450c80190356 0x7c3b086170212 0x1fb43c08809189e 0x660a18463000a))))) (q (q (q (q (w 0x16b4262848f0351 0x50c4c18017049a 0x6f408085c6803f 0x4cc13e80c50526) (w 0x22cc022865f04b6 0xc474884550dce 0x1fdc3bf8e310ebe 0x81424980050f3e)) (q (w 0x3be40f2840a804f 0x23404488330eca 0x8d2016c0051d22 0x1e641878a9f180e) (w 0x1d6408780330816 0x8642a5802d0f0e 0x22cc327895704ee 0x27dc32f814f036e))) (q (q (w 0x246c26b82051a62 0x1bbc28985c6805b 0xa0c0628a9f037a 0x23bc013802d04fa) (w 0x28c600858f003e 0x9e00c81430722 0xe1c1cf83b70669 0x2c002848f08e6)) (q (w 0x1ff422a8268805b 0x143bf8e310fe6 0x1e446d3884e8067 0x27dc32f81b91166) (w 0x9a201ec2051a62 0x1d643b78767011a 0xcc48d803d0506 0x11dc5c6802d002a)))) (q (q (q (w 0x50c00c8205004e 0x2c00680230012 0x148c16c879c802b 0xe425e86c70cf2) (w 0x27c01b8c430076 0xdf44d585f30dba 0x1e8c3c088090e36 0x15a00cc0050fda)) (q (w 0x1a4437381291216 0x1fc438c803106fa 0x243cf87f70efe 0x9e0028c411a76) (w 0x3465e815b000d 0x3c463e40078012 0x2c5e48983000e 0x294c29740078012))) (q (q (w 0xb632f86dd1212 0x31043aa82d11cf1 0x26ac41e4031800a 0x246400387910e52) (w 0x22cc46989950062 0x3c44d288a9005a 0x310400c8027028e 0xe4405180151a76)) (q (w 0x163c0048493000a 0x560058023001a 0x1b6c082800f0975 0xb446989d90216) (w 0x11cc0bb820506e2 0x1dc01786bb0222 0x11c33786f10182 0x163c0048493000a)))))) (q (q (q (q (q (w 0x540058023001a 0x5601f8076801f 0x313c40581511029 0x6600287ed0f02) (w 0x7c0038d3b01a9 0x1e4c00680090016 0x1400780230ee6 0x31240678e82800f)) (q (w 0x240058143002e 0x143b987930ffe 0x8c00780071c5e 0x19042ef8128802f) (w 0x1cac3c683890d22 0x123c2398371002e 0x1c7178477171a 0x20fc005800d0012))) (q (q (w 0x3c01187730f26 0x50c6244007800a 0xa146e98a6d0e56 0x540608e2f112e) (w 0x34004800b000e 0x1e4c41f87ff102e 0x1400780230ee6 0x37e40de8198800f)) (q (w 0xa9c07e8259112e 0x205c0a180cf0ee2 0x185c4bb899912ba 0x1ffc6d388b30cbe) (w 0x9a4445807711de 0x8c3b9883f0342 0x343c98851000a 0x1c004800b001e)))) (q (q (q (w 0x3bbc1a88078801b 0x30444d28309112e 0x3469d80d500b2 0x222c32f807711de) (w 0x6846d382691166 0x8c3b9800710a2 0x205c3ff883f0f26 0x2c0048005001e)) (q (w 0xf5c1e082e8800f 0x1e641428bc7083a 0x1e243c0877f0f2e 0x280a004c0050002) (w 0x31542aa815d06e2 0xbc22e87bb03da 0x161c64d8009064e 0x1e5c00380050f0a))) (q (q (w 0x50c3c486470236 0x46c5e48001027e 0x1e64161855c8013 0x1e1c13e8285009e) (w 0x26440dc86f91ba6 0xdec072858719ce 0x1e5c00381410f12 0x31043c2811b0efe)) (q (w 0x1e040118203000a 0x2e00080090e26 0x326c32f88d30315 0x310400581bf13ba) (w 0x1e5c00487130046 0x2600280010f02 0x1582005c93d1235 0x166c12e84690bb6))))) (q (q (q (q (w 0x250c32f86ed054e 0x195432781fb03fe 0x1e24005827913ee 0x6e46e98713028a) (w 0x1e5c2c38ce701ca 0x143c2878b0ef2 0x1dfc3c087590506 0x1074123400b8002)) (q (w 0x40c48d81750102 0x250c67381b904f2 0x199c2c38c9b0c9e 0x2c0df87b50cbe) (w 0x1d6414180230236 0x1e043bf87970012 0xa000c0050002 0x9b401a4003800a))) (q (q (w 0x1c13680be8013 0x132c2de400b8002 0x13844d78451001b 0x3e003800508e6) (w 0x47c3d2888d0185 0x4440a40158782 0x543b0812113b6 0x185c30d895d0d1a)) (q (w 0x1fb404b81030272 0x238445d8c4f1012 0x204c2c58095103a 0x140118003000e) (w 0xfd407140158002 0x11a4245837306ee 0x12e44ae89770d62 0x185c45981170846)))) (q (q (q (w 0x5401080f51016 0x14942c58095103a 0x203c3f6858f000e 0x1cfc627880d1012) (w 0x8c00188130016 0x32005c001000a 0x75c1e484e10876 0x360038005076e)) (q (w 0x14006806d0051 0x30ac058400d9026 0x29c416888909c2 0x9a445988810cbe) (w 0x3442688d51b4e 0x162c04688130ff6 0x1c002847d12ce 0x9645c28e5e801b))) (q (q (w 0x24f42d680dd004a 0x3c017845f018a 0x3404a85bf0a7a 0x1401180070002) (w 0x3384004400b8016 0x243435f40098e6a 0x400380950022 0xa72006c00511c2)) (q (w 0x250c32f81fb03fe 0x40c32a864f155e 0x6e410a805304ea 0x3411c8791073a) (w 0x243c2878b0ef2 0x2543cc82850046 0x143c787890b16 0x1e043bf8001000e))))))) (q (q (q (q (q (w 0xdcc038400d8016 0x2b0c61183f907ea 0x4614283d9056a 0xfe41fa8503090d) (w 0x7ec4a987bd0726 0x13cc0ce4015850a 0x30442db871303f2 0x1acc46489771856)) (q (w 0x96c00a82130d7a 0x149426b801104be 0x46142878b0ef2 0xf6461183f50c95) (w 0x546cb4017850a 0x2dc00b825f04b6 0x11740dc8d931a7a 0x325c07080110f22))) (q (q (w 0x1e64142800d0f0e 0x1e242c580951176 0x1e043c5877f0b1e 0x243c780050f0a) (w 0x1c000800b0046 0x9642af81f2801b 0x51c2d685a5074e 0x3c22f8c55050a)) (q (w 0x14f447d879909c2 0x2cf464480950b7e 0x1400480eb001a 0x2c3c0877f000e) (w 0x85c38740098002 0x1045c78ddf074a 0x24cc63481f91d5e 0x1c00280a5097e)))) (q (q (q (w 0x146278007017a 0x2e00080090046 0x6c08a867b062d 0xdc425c880b1306) (w 0x12fc0b882eb0d52 0x3e2006c007103a 0x250c09c808b0132 0x5e40fb86410bbe)) (q (w 0x3423b81ab1876 0x2c40e8c130e7e 0x203c404880d189e 0x3bc00384bf0f46) (w 0x1400080090046 0xac00c400b8006 0x4c2498007000a 0x8c0018809101a))) (q (q (w 0x400380050016 0x14642fa40038012 0x12fc3748b3d035e 0x1cc732879c8017) (w 0x51c08a82a105a2 0x99c2fa83eb0e36 0xdc41d4821d07ca 0x37d45828b3d0d2e)) (q (w 0xa7c5e484730792 0xc00584bf1826 0x240028809000e 0x174438f400d8002) (w 0x3741688d390276 0x293412c83ed07d6 0x37d434b83710752 0x8c002829f08e6))))) (q (q (q (w 0x400480030016 0x632005c00d000e 0xc00587c303ae 0xe00380090002) (w 0x452005c01d000d 0x12fc175898318fa 0x309421983d70eb2 0x302a006c7990f12)) (q (w 0x293412c83eb0c56 0x11cc6fa869706e2 0x1e6406d829f001a 0x2400380230016) (w 0x1e143c0877f0002 0xc1a005c0050006 0x374c3898c87034a 0x6e40b78799050a))) (w 0x2c67386570046 0xc3bf87810f0a 0x400380050012 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h59 h80 h91 h95 h97 h107 h108 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2386730 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4062 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1189,Z2283,Z3427⟩,⟨⟨Z309,Z4153,Z309,Z309⟩,Z1502,Z2541,Z3663⟩,⟨(R Z615 u108 108),(R u34 Z1814 34),Z2768,Z3868⟩,⟨(R u91 Z951 91),Z2026,Z3015,(R (R Z3966 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4083,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z1277 91),Z2331,Z3488⟩,⟨(R u80 Z384 80),(R (R Z1548 u93 93) u96 96),Z2623,Z3729⟩,⟨(R (R Z665 u79 79) u93 93),Z1881,Z2804,Z3908⟩,⟨(R u82 Z998 82),Z2053,(R Z3097 u64 64),(R Z3986 u93 93)⟩⟩,⟨⟨⟨Z184,Z4111,Z184,Z184⟩,(R u82 Z1332 82),Z2362,Z3542⟩,⟨(R u65 Z443 65),(R u34 (R Z1729 u2 2) 34),Z2679,Z3767⟩,⟨(R u80 Z816 80),(R u34 Z1917 34),(R u59 Z2915 59),Z3926⟩,⟨Z1048,(R u107 Z2102 107),(R (R Z3224 u125 125) u128 128),Z4009⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4137,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1412,Z2381,Z3615⟩,⟨Z517,(R u107 Z1781 107),(R (R Z2724 u55 55) u61 61),Z3829⟩,⟨(R u18 Z894 18),(R (R Z1984 u47 47) u55 55),Z2966,(R Z3946 u96 96)⟩,⟨(R u82 Z1109 82),(R u98 Z2152 98),Z3339,(R Z4028 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4067 u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1197,(R (R Z2300 u47 47) u61 61),Z3445⟩,⟨⟨Z317,Z4157,Z317,Z317⟩,Z1507,(R u34 (R u18 Z2561 18) 34),Z3680⟩,⟨Z621,(R u98 Z1837 98),Z2779,Z3877⟩,⟨Z970,Z2034,(R u63 (R u59 Z3023 59) 63),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4093,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1293 18),Z2339,Z3495⟩,⟨Z406,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3739⟩,⟨(R Z694 u16 16),Z1888,(R (R Z2880 u55 55) u64 64),Z3913⟩,⟨(R u82 Z1010 82),Z2057,(R (R (R Z3120 u108 108) u123 123) u128 128),Z3993⟩⟩,⟨⟨⟨Z194,Z4125,Z194,Z194⟩,(R u91 Z1370 91),Z2367,Z3560⟩,⟨(R u65 Z450 65),(R u98 Z1739 98),Z2683,Z3794⟩,⟨(R (R u80 (R Z826 u79 79) 80) u96 96),(R u98 Z1932 98),(R u59 Z2927 59),Z3932⟩,⟨(R u18 Z1077 18),(R Z2115 u97 97),(R Z3228 u125 125),Z4013⟩⟩,⟨⟨⟨Z244,Z4141,Z244,Z244⟩,(R u91 Z1428 91),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3619⟩,⟨(R u107 (R u91 Z558 91) 107),Z1791,(R (R Z2747 u119 119) u125 125),Z3841⟩,⟨(R u82 Z903 82),(R Z2006 u111 111),Z2989,Z3952⟩,⟨(R u82 Z1120 82),(R u107 Z2211 107),Z3353,(R Z4032 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4072 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1227,Z2320,Z3456⟩,⟨⟨Z330,Z4161,Z330,Z330⟩,Z1513,(R u98 (R u82 Z2587 82) 98),Z3688⟩,⟨Z630,Z1854,Z2787,Z3895⟩,⟨(R u18 Z974 18),Z2042,(R u59 Z3073 59),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4101,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1302 18),Z2344,Z3505⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1666 1) 34),Z2647,Z3758⟩,⟨Z703,Z1898,Z2897,Z3917⟩,⟨Z1023,Z2064,(R (R Z3198 u61 61) u64 64),Z3999⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4129,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u95 (R u91 Z1379 91) 95),Z2371,Z3591⟩,⟨Z463,Z1746,Z2696,Z3806⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1943 98),Z2946,Z3936⟩,⟨(R u18 Z1087 18),(R u34 Z2126 34),Z3319,(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨Z277,Z4145,Z277,Z277⟩,Z1440,(R u80 Z2476 80),Z3635⟩,⟨Z581,(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),Z3852⟩,⟨(R u82 Z910 82),Z2011,Z2997,Z3957⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3382,(R Z4053 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4076 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1254,(R (R Z2326 u111 111) u125 125),Z3463⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4165,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,Z1525,(R u59 Z2603 59),Z3704⟩,⟨Z634,Z1874,Z2794,(R Z3902 u93 93)⟩,⟨(R u18 Z984 18),Z2046,(R u59 Z3080 59),(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z158,Z4107,Z158,Z158⟩,(R u82 Z1322 82),Z2357,Z3521⟩,⟨(R u1 Z424 1),(R u34 Z1715 34),Z2664,Z3762⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1905,(R (R Z2910 u119 119) u128 128),Z3921⟩,⟨Z1038,(R u107 Z2093 107),Z3220,Z4005⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4133,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1394,Z2377,Z3602⟩,⟨(R Z510 u66 66),(R Z1770 u43 43),Z2706,Z3816⟩,⟨(R u82 (R u65 Z864 65) 82),Z1958,(R (R Z2961 u123 123) u125 125),(R Z3940 u79 79)⟩,⟨(R u18 Z1094 18),(R u34 Z2135 34),Z3327,(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z293,Z4149,Z293,Z293⟩,(R (R Z1471 u31 31) u61 61),Z2525,Z3642⟩,⟨(R Z590 u16 16),(R u34 Z1810 34),Z2757,Z3857⟩,⟨Z917,Z2019,Z3004,(R Z3961 u79 79)⟩,⟨Z1182,Z2241,Z3399,(R Z4058 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4063 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1190,Z2285,Z3432⟩,⟨⟨Z310,Z4154,Z310,Z310⟩,Z1503,(R u34 (R u18 Z2551 18) 34),Z3665⟩,⟨Z618,(R u98 Z1826 98),Z2773,Z3873⟩,⟨(R u91 Z952 91),Z2028,Z3016,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4085,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1286 u93 93),Z2332,Z3489⟩,⟨(R u80 Z387 80),Z1617,Z2630,Z3733⟩,⟨(R (R Z667 u79 79) u93 93),Z1882,Z2805,Z3909⟩,⟨(R u82 Z1000 82),Z2054,Z3112,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4112,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1334 82),Z2363,Z3543⟩,⟨(R u65 Z446 65),(R u98 Z1735 98),Z2680,Z3773⟩,⟨(R u80 Z818 80),(R u34 Z1918 34),(R u59 Z2916 59),Z3928⟩,⟨Z1059,(R u107 Z2103 107),(R (R Z3225 u125 125) u128 128),Z4010⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4138,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1413,Z2435,Z3616⟩,⟨(R (R Z536 u27 27) u43 43),Z1782,(R (R Z2726 u55 55) u61 61),Z3830⟩,⟨(R u18 (R Z900 u2 2) 18),Z1985,Z2972,Z3947⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),Z3341,(R Z4029 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4069 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1200,(R (R Z2302 u47 47) u61 61),Z3446⟩,⟨⟨Z318,Z4158,Z318,Z318⟩,Z1509,(R u98 (R u82 Z2577 82) 98),Z3682⟩,⟨Z622,(R u98 Z1841 98),Z2781,Z3878⟩,⟨(R u18 Z971 18),Z2039,(R u63 (R u59 Z3029 59) 63),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4095,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1296 18),Z2341,Z3496⟩,⟨(R u1 Z408 1),(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2644 u123 123),Z3741⟩,⟨(R Z695 u16 16),Z1892,(R (R Z2881 u55 55) u64 64),Z3914⟩,⟨(R u82 Z1011 82),Z2059,(R (R Z3121 u108 108) u123 123),Z3994⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4126,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u95 (R u91 Z1372 91) 95),Z2368,Z3561⟩,⟨(R u65 Z452 65),(R u98 Z1740 98),Z2690,Z3800⟩,⟨(R (R u80 (R Z828 u79 79) 80) u96 96),(R u98 Z1936 98),(R u59 Z2928 59),Z3933⟩,⟨(R u18 Z1081 18),Z2117,(R Z3229 u128 128),Z4014⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4142,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u91 Z1429 91),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3620⟩,⟨Z565,(R u107 Z1792 107),(R (R Z2748 u119 119) u125 125),Z3848⟩,⟨(R u82 Z906 82),(R (R Z2008 u111 111) u119 119),Z2992,Z3954⟩,⟨(R u82 Z1121 82),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3357,(R Z4033 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4073 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1229 u87 87) u96 96),(R (R Z2323 u111 111) u125 125),Z3458⟩,⟨⟨Z333,Z4162,Z333,Z333⟩,Z1514,Z2594,Z3690⟩,⟨Z631,Z1860,Z2788,(R Z3897 u79 79)⟩,⟨(R u18 Z981 18),Z2043,(R u59 Z3074 59),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4104,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1303 18),Z2345,Z3506⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1668 1) 34),Z2652,Z3759⟩,⟨(R u80 Z712 80),(R Z1900 u97 97),(R (R Z2906 u119 119) u128 128),Z3918⟩,⟨Z1027,Z2071,(R (R Z3199 u61 61) u64 64),Z4000⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4130,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u91 Z1381 91),Z2374,Z3594⟩,⟨(R Z483 u2 2),Z1752,Z2697,Z3808⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),Z2948,Z3937⟩,⟨(R u18 Z1088 18),(R u34 Z2128 34),Z3321,(R (R Z4019 u87 87) u96 96)⟩⟩,⟨⟨⟨Z281,Z4146,Z281,Z281⟩,Z1455,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3637⟩,⟨Z585,(R u34 Z1801 34),Z2753,Z3854⟩,⟨(R u82 Z912 82),Z2013,Z2998,Z3958⟩,⟨(R (R Z1153 u31 31) u55 55),Z2235,Z3392,(R Z4055 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4077 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1259 u27 27),(R (R Z2328 u111 111) u125 125),Z3464⟩,⟨⟨Z353,Z4166,Z353,Z353⟩,Z1545,(R u59 Z2608 59),Z3706⟩,⟨Z643,Z1875,Z2795,(R Z3903 u96 96)⟩,⟨(R u18 Z985 18),Z2047,(R u59 Z3081 59),(R Z3981 u87 87)⟩⟩,⟨⟨⟨Z159,Z4108,Z159,Z159⟩,(R u82 Z1323 82),Z2358,Z3536⟩,⟨(R u1 Z426 1),(R u34 Z1719 34),Z2665,Z3763⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1906 34),(R Z2911 u128 128),(R Z3922 u87 87)⟩,⟨Z1039,(R u107 Z2094 107),Z3221,Z4006⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4134,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1406,Z2378,Z3604⟩,⟨(R Z511 u66 66),(R u107 Z1777 107),Z2710,Z3823⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1979 u47 47) u55 55),(R Z2962 u123 123),Z3942⟩,⟨(R u18 Z1095 18),(R u34 Z2137 34),Z3328,(R Z4025 u87 87)⟩⟩,⟨⟨⟨Z300,Z4150,Z300,Z300⟩,(R (R Z1473 u31 31) u61 61),(R Z2537 u97 97),Z3644⟩,⟨(R Z591 u16 16),(R u34 Z1811 34),Z2761,Z3860⟩,⟨Z924,Z2020,Z3007,(R Z3962 u79 79)⟩,⟨Z1184,Z2242,Z3417,(R Z4059 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4064 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1191,(R (R Z2297 u47 47) u61 61),Z3434⟩,⟨⟨Z314,Z4155,Z314,Z314⟩,Z1504,(R u34 (R u18 Z2557 18) 34),Z3668⟩,⟨Z619,(R u98 Z1828 98),Z2776,Z3874⟩,⟨(R u91 Z963 91),Z2029,Z3017,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4088,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1288,Z2333,Z3491⟩,⟨(R u80 Z399 80),(R (R Z1628 u31 31) u64 64),Z2636,Z3735⟩,⟨(R (R Z668 u79 79) u93 93),Z1886,Z2859,Z3911⟩,⟨(R u82 Z1007 82),Z2055,(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4113,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u95 (R u91 Z1368 91) 95),Z2364,Z3553⟩,⟨(R u65 Z447 65),(R u98 Z1736 98),Z2681,Z3774⟩,⟨(R u80 Z821 80),(R u34 Z1922 34),Z2922,Z3930⟩,⟨(R (R Z1070 u87 87) u93 93),(R u107 Z2106 107),(R (R Z3226 u125 125) u128 128),Z4011⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4139,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1418 u27 27),Z2446,Z3617⟩,⟨(R u107 (R u91 Z548 91) 107),(R u107 Z1789 107),Z2732,Z3831⟩,⟨(R u82 Z901 82),Z1991,Z2977,Z3949⟩,⟨(R u82 Z1114 82),(R u98 Z2163 98),Z3351,(R Z4030 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4070 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1202,Z2307,Z3451⟩,⟨⟨Z320,Z4159,Z320,Z320⟩,Z1510,(R u98 (R u82 Z2583 82) 98),Z3684⟩,⟨Z625,(R Z1850 u108 108),Z2782,Z3879⟩,⟨(R u18 Z972 18),Z2040,(R u59 (R (R Z3042 u27 27) u43 43) 59),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4097,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1297 18),Z2342,Z3498⟩,⟨(R u1 Z411 1),(R (R Z1632 u16 16) u64 64),(R (R Z2645 u119 119) u123 123),Z3745⟩,⟨(R u80 Z700 80),Z1893,(R (R Z2883 u55 55) u64 64),Z3915⟩,⟨(R u82 Z1012 82),Z2060,(R (R (R Z3122 u108 108) u123 123) u128 128),Z3997⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4127,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u95 (R u91 Z1373 91) 95),Z2369,Z3582⟩,⟨Z455,(R u98 Z1742 98),Z2691,Z3801⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),Z2932,Z3934⟩,⟨(R u18 Z1082 18),(R u34 Z2119 34),Z3317,Z4015⟩⟩,⟨⟨⟨Z275,Z4143,Z275,Z275⟩,(R u91 Z1430 91),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3632⟩,⟨Z574,(R Z1795 u97 97),(R (R Z2750 u119 119) u125 125),Z3849⟩,⟨(R u82 Z907 82),(R (R Z2009 u111 111) u119 119),Z2994,Z3955⟩,⟨Z1126,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3375,(R (R Z4050 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4074 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1235,(R Z2324 u111 111),Z3460⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4163,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,Z1515,(R u59 Z2596 59),Z3697⟩,⟨Z632,Z1866,Z2789,Z3899⟩,⟨(R u18 Z982 18),Z2044,(R u59 Z3075 59),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4105,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1305 18),Z2354,Z3517⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1669 1) 34),Z2653,Z3760⟩,⟨Z722,(R Z1901 u97 97),(R (R Z2907 u119 119) u128 128),(R Z3919 u79 79)⟩,⟨Z1032,(R Z2088 u43 43),(R (R Z3200 u61 61) u64 64),Z4003⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4131,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u95 (R u91 Z1384 91) 95),Z2375,Z3595⟩,⟨Z498,Z1753,Z2699,Z3809⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125),Z3938⟩,⟨(R u18 Z1089 18),(R u34 Z2131 34),Z3323,(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z287,Z4147,Z287,Z287⟩,(R (R Z1469 u31 31) u61 61),Z2488,Z3639⟩,⟨(R Z587 u16 16),(R u34 Z1802 34),Z2755,Z3855⟩,⟨(R u82 Z914 82),Z2014,Z3001,Z3959⟩,⟨(R (R Z1154 u31 31) u55 55),Z2236,Z3395,(R Z4056 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4078 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1264 91),Z2329,Z3465⟩,⟨⟨(R Z377 u16 16),Z4167,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1546,(R u59 Z2609 59),Z3725⟩,⟨Z651,Z1877,Z2799,Z3904⟩,⟨(R u18 Z986 18),Z2051,Z3085,(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4109,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1325 82),Z2359,Z3538⟩,⟨(R u65 Z440 65),(R u34 Z1720 34),Z2671,Z3764⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1910 34),Z2912,(R Z3924 u93 93)⟩,⟨Z1044,Z2096,Z3222,Z4007⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4135,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1407,Z2379,Z3613⟩,⟨Z512,Z1778,(R (R Z2721 u55 55) u61 61),Z3826⟩,⟨(R u18 Z887 18),(R (R Z1982 u47 47) u55 55),(R (R Z2964 u123 123) u125 125),(R Z3943 u87 87)⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),Z3335,(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z307,Z4151,Z307,Z307⟩,Z1500,(R Z2538 u97 97),Z3651⟩,⟨(R u80 Z597 80),(R u34 Z1812 34),Z2762,Z3861⟩,⟨Z936,Z2021,Z3010,(R (R Z3963 u79 79) u87 87)⟩,⟨Z1186,(R Z2247 u43 43),Z3422,(R Z4060 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4065 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1192,(R (R Z2299 u47 47) u61 61),Z3439⟩,⟨⟨Z315,Z4156,Z315,Z315⟩,Z1506,(R u34 (R u18 Z2560 18) 34),Z3670⟩,⟨Z620,(R u98 Z1829 98),Z2778,Z3875⟩,⟨(R Z966 u87 87),Z2031,(R u63 (R u59 Z3019 59) 63),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4091,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1290 18),Z2338,Z3493⟩,⟨Z402,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3738⟩,⟨Z680,Z1887,Z2875,Z3912⟩,⟨(R u82 Z1009 82),Z2056,(R (R Z3119 u123 123) u128 128),Z3991⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4124,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u91 Z1369 91),Z2365,Z3559⟩,⟨(R u65 Z449 65),(R u98 Z1737 98),Z2682,Z3793⟩,⟨(R (R u80 (R Z824 u79 79) 80) u96 96),(R u34 Z1924 34),(R u59 Z2926 59),Z3931⟩,⟨Z1076,Z2109,(R (R Z3227 u125 125) u128 128),Z4012⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4140,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u91 Z1424 91),(R (R Z2456 u47 47) u64 64),Z3618⟩,⟨(R u107 (R u91 Z554 91) 107),(R u107 Z1790 107),Z2733,Z3832⟩,⟨(R u82 Z902 82),(R (R Z2005 u111 111) u119 119),Z2978,Z3951⟩,⟨(R u82 Z1115 82),(R Z2166 u108 108),Z3352,(R Z4031 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4071 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1224,Z2309,Z3452⟩,⟨⟨Z323,Z4160,Z323,Z323⟩,Z1512,(R u98 (R u82 Z2586 82) 98),Z3686⟩,⟨Z628,Z1852,Z2783,Z3881⟩,⟨(R u18 Z973 18),Z2041,Z3071,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1299 18),Z2343,Z3500⟩,⟨(R u1 Z415 1),(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123),Z3756⟩,⟨(R u80 Z701 80),Z1894,(R (R Z2884 u55 55) u64 64),Z3916⟩,⟨Z1021,Z2063,Z3177,Z3998⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4128,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u91 Z1375 91),Z2370,Z3589⟩,⟨Z460,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2693,Z3803⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1942 98),(R Z2937 u61 61),Z3935⟩,⟨(R u18 Z1083 18),(R u34 Z2125 34),Z3318,Z4016⟩⟩,⟨⟨⟨Z276,Z4144,Z276,Z276⟩,Z1436,(R (R Z2461 u16 16) u64 64),Z3633⟩,⟨Z575,Z1799,(R Z2751 u125 125),Z3850⟩,⟨(R u82 Z909 82),(R (R Z2010 u111 111) u119 119),Z2995,Z3956⟩,⟨Z1132,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3380,(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4075 u96 96),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1242,(R (R Z2325 u111 111) u125 125),Z3462⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4164,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,Z1516,(R u59 Z2602 59),Z3703⟩,⟨Z633,Z1868,Z2793,(R Z3900 u87 87)⟩,⟨(R u18 Z983 18),Z2045,(R u59 Z3079 59),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z146,Z4106,Z146,Z146⟩,(R u18 Z1306 18),Z2356,Z3519⟩,⟨(R u1 Z423 1),(R u34 Z1714 34),Z2654,Z3761⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R Z1903 u97 97),(R (R Z2909 u119 119) u128 128),Z3920⟩,⟨Z1037,(R u107 Z2091 107),(R (R Z3201 u61 61) u64 64),Z4004⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4132,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R u91 Z1391 91) u123 123),Z2376,Z3596⟩,⟨(R Z509 u66 66),Z1765,Z2700,Z3813⟩,⟨(R u82 (R u65 Z862 65) 82),Z1955,(R (R Z2960 u123 123) u125 125),Z3939⟩,⟨(R u18 Z1093 18),(R u34 Z2132 34),Z3325,(R Z4022 u87 87)⟩⟩,⟨⟨⟨Z289,Z4148,Z289,Z289⟩,(R (R Z1470 u31 31) u61 61),Z2512,Z3641⟩,⟨(R Z588 u16 16),(R u34 Z1803 34),Z2756,Z3856⟩,⟨(R u82 (R Z916 u66 66) 82),Z2016,Z3003,Z3960⟩,⟨(R (R Z1155 u31 31) u55 55),Z2240,Z3397,(R Z4057 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4079,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1265 91),Z2330,Z3467⟩,⟨(R Z378 u16 16),(R (R Z1547 u93 93) u96 96),(R u59 Z2614 59),Z3726⟩,⟨Z653,Z1880,Z2802,Z3906⟩,⟨(R u82 Z997 82),Z2052,Z3091,(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4110,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1329 82),Z2361,Z3540⟩,⟨(R u65 Z441 65),(R u34 Z1723 34),Z2678,Z3765⟩,⟨(R u80 Z814 80),(R u34 Z1916 34),(R u59 Z2914 59),(R Z3925 u96 96)⟩,⟨Z1046,Z2100,Z3223,Z4008⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4136,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1411,Z2380,Z3614⟩,⟨Z513,(R u107 Z1780 107),(R (R Z2722 u55 55) u61 61),Z3827⟩,⟨(R u18 Z891 18),(R (R Z1983 u47 47) u55 55),Z2965,(R Z3945 u93 93)⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3337,(R Z4027 u87 87)⟩⟩,⟨⟨⟨Z308,Z4152,Z308,Z308⟩,Z1501,(R Z2539 u97 97),Z3661⟩,⟨(R u80 Z608 80),(R u34 Z1813 34),Z2767,Z3866⟩,⟨(R Z941 u27 27),Z2025,Z3013,(R (R Z3965 u79 79) u93 93)⟩,⟨Z1187,Z2276,Z3424,(R Z4061 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
