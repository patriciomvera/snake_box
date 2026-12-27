import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s2394416 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1515577) (lf 7584194665) (lf 141838208024582)) (node (lf 10403111059) (lf 127008023044231) (lf 3522871) (lf 10403111059)) (node (lf 12953313437) (lf 8855446076609906933904) (lf 113259898847256) (lf 12953313437)) (node (lf 15906349229) (lf 123709890863261) (lf 15906349229) (lf 15906349229))) (node (node (lf 13356032135) (lf 106115288719529) (lf 2007157) (lf 13356032135)) (node (lf 30238247673863) (lf 8560262142083443769480) (lf 3293509) (lf 30238247673863)) (node (lf 15101075601) (lf 14832836821) (lf 105563719991326) (lf 15101075601)) (node (lf 62126769446959) (lf 6912794663) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 112709673787531) (lf 1548349) (lf 208914994790460) (lf 112709673787531)) (node (lf 118209782145159) (lf 5302181903) (lf 3244397) (lf 118209782145159)) (node (lf 127005338443943) (lf 1777753) (lf 136351656640566) (lf 127005338443943)) (node (lf 132503030833297) (lf 136904835915977) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 113810124955783) (lf 12953559217) (lf 3359007) (lf 113810124955783)) (node (lf 87421711769739) (lf 123709085573325) (lf 3441021) (lf 87421711769739)) (node (lf 15637749897) (lf 136903762043033) (lf 136353804124246) (lf 15637749897)) (node (lf 16443154611) (lf 1663147) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 9799024774) (lf 35737953558553) (lf 7583965233) (lf 9799024774)) (node (lf 14161240211) (lf 5436416071) (lf 3522875) (lf 14161240211)) (node (lf 15100797081) (lf 5839151123) (lf 126454038577176) (lf 15100797081)) (node (lf 3288719403) (lf 1843297) (lf 3288719403) (lf 3288719403))) (node (node (lf 1006739467) (lf 136901614297257) (lf 16645005492) (lf 1006739467)) (node (lf 87421443301523) (lf 6241787981) (lf 3490135) (lf 87421443301523)) (node (lf 1008911880117485712) (lf 9003002018649834406036) (lf 123155906297886) (lf 1008911880117485712)) (node (lf 35737416572945) (lf 127008828350631) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 43433863553039) (lf 499757) (lf 3187075) (lf 43433863553039)) (node (lf 48929945346057) (lf 114363102478534) (lf 3391859) (lf 48929945346057)) (node (lf 127005875298439) (lf 53332287348761) (lf 131954281152576) (lf 127005875298439)) (node (lf 7084346957107568115856) (lf 1080992019110232232) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 7600770206283894702214) (lf 1679561) (lf 3522847) (lf 7600770206283894702214)) (node (lf 10478164998020038606860) (lf 132505178595529) (lf 85771570872336) (lf 10478164998020038606860)) (node (lf 11611234443) (lf 136904298930329) (lf 2031736) (lf 11611234443)) (node (lf 16443220149) (lf 1639371844329504812) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 2617434119) (lf 35737953542169) (lf 132506990739632) (lf 2617434119)) (node (lf 86321931657363) (lf 14027399367) (lf 3440961) (lf 86321931657363)) (node (lf 12953297049) (lf 14363025554) (lf 113260167282716) (lf 12953297049)) (node (lf 97318524510351) (lf 15101272273) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 9597722763) (lf 136902151184553) (lf 1693419988130267192) (lf 9597722763)) (node (lf 118207768879239) (lf 15906480331) (lf 3375457) (lf 118207768879239)) (node (lf 1482921) (lf 1540279456911376406) (lf 105564793733166) (lf 1482921)) (node (lf 132503030849709) (lf 127008761233574) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 113809185431691) (lf 103915929829532) (lf 3350935) (lf 113809185431691)) (node (lf 14563877015) (lf 113813011087502) (lf 3375481) (lf 14563877015)) (node (lf 3825541159) (lf 66526426767385) (lf 123159127523406) (lf 3825541159)) (node (lf 434227) (lf 15906660555) (lf 434227) (lf 434227))) (node (node (lf 10035389090457605750792) (lf 1630279) (lf 3326245) (lf 10035389090457605750792)) (node (lf 17044242358287) (lf 132505178595473) (lf 113259361976336) (lf 17044242358287)) (node (lf 7315267629) (lf 9150593986187843141784) (lf 131956831289446) (lf 7315267629)) (node (lf 1396146124410372118) (lf 925799) (lf 1396146124410372118) (lf 1396146124410372118)))) (node (node (node (lf 11208351879) (lf 66524279021593) (lf 203417436569682) (lf 11208351879)) (node (lf 954862087250813074) (lf 15638077641) (lf 3547567) (lf 954862087250813074)) (node (lf 15101075613) (lf 7852433429) (lf 126454307012636) (lf 15101075613)) (node (lf 96768768655502) (lf 1884387) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 11476885643) (lf 172627352502314) (lf 136905574121688) (lf 11476885643)) (node (lf 118209782145171) (lf 8707854109071898132620) (lf 3514795) (lf 118209782145171)) (node (lf 30239724216359) (lf 118761685926086) (lf 113261912113206) (lf 30239724216359)) (node (lf 106114751783057) (lf 13282160193960348811304) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 113811198713999) (lf 175926223011888) (lf 3244303) (lf 113811198713999)) (node (lf 1269787) (lf 53331750412305) (lf 3219847) (lf 1269787)) (node (lf 15637749927) (lf 123709622509769) (lf 1753174) (lf 15637749927)) (node (lf 1482805) (lf 15906463915) (lf 1482805) (lf 1482805))) (node (node (lf 1543675923) (lf 127008023060679) (lf 3359031) (lf 1543675923)) (node (lf 10671546511) (lf 132505178546321) (lf 136349106503696) (lf 10671546511)) (node (lf 15906218155) (lf 6510321741) (lf 15906218155) (lf 15906218155)) (node (lf 101167352135846) (lf 843823) (lf 101167352135846) (lf 101167352135846))))) (node (node (node (node (lf 1138823) (lf 35737953558581) (lf 7584194609) (lf 1138823)) (node (lf 12013723795) (lf 963883583378350214) (lf 3359035) (lf 12013723795)) (node (lf 15100797085) (lf 8855446076609772716176) (lf 117657945423896) (lf 15100797085)) (node (lf 8707709976289488486540) (lf 123160135106716) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 22541666230281) (lf 106115288719513) (lf 991349) (lf 22541666230281)) (node (lf 47832447000599) (lf 13893214411) (lf 3342661) (lf 47832447000599)) (node (lf 864778000343957648) (lf 16443449557) (lf 113260301500446) (lf 864778000343957648)) (node (lf 62125695688721) (lf 128108608643271) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 1171471) (lf 4362575925) (lf 208914994659388) (lf 1171471)) (node (lf 6715326495144419672198) (lf 114912858300615) (lf 3211631) (lf 6715326495144419672198)) (node (lf 127005875314855) (lf 53332287348821) (lf 113262583201856) (lf 127005875314855)) (node (lf 132504104607913) (lf 136904835915945) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 113811198697607) (lf 12953526449) (lf 3408159) (lf 113811198697607)) (node (lf 85772310036618) (lf 132505178595533) (lf 3506557) (lf 85772310036618)) (node (lf 1400875) (lf 136904298930389) (lf 1835104) (lf 1400875)) (node (lf 12685090997) (lf 129757540335786) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 1543626759) (lf 66524816023607) (lf 132507057660081) (lf 1543626759)) (node (lf 14161436819) (lf 5973352521) (lf 3350935) (lf 14161436819)) (node (lf 12953313425) (lf 118211795902611) (lf 131951596797976) (lf 12953313425)) (node (lf 3154468903) (lf 193520556802136) (lf 3154468903) (lf 3154468903))) (node (node (lf 1812062219) (lf 136901614297241) (lf 16443408564) (lf 1812062219)) (node (lf 100615582834835) (lf 5436448781) (lf 3539287) (lf 100615582834835)) (node (lf 368681) (lf 1761367) (lf 126454441230366) (lf 368681)) (node (lf 62126769446953) (lf 127558852821190) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 43433863667727) (lf 499741) (lf 3227907) (lf 43433863667727)) (node (lf 10330573028832560988180) (lf 936862535504150670) (lf 3506547) (lf 10330573028832560988180)) (node (lf 819750800968704134) (lf 66526426882073) (lf 136352327729216) (lf 819750800968704134)) (node (lf 8855234388183685070992) (lf 1117020816129196200) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 7600842271574581174410) (lf 1745097) (lf 3178789) (lf 7600842271574581174410)) (node (lf 14832345243) (lf 114912858284177) (lf 86871082516496) (lf 14832345243)) (node (lf 11745452171) (lf 136903761928345) (lf 126458870415456) (lf 11745452171)) (node (lf 1499191) (lf 16175177933) (lf 1499191) (lf 1499191)))) (node (node (node (lf 4765048839) (lf 66524816023605) (lf 132506990543024) (lf 4765048839)) (node (lf 117108257235091) (lf 14564270279) (lf 3473729) (lf 117108257235091)) (node (lf 15100780697) (lf 1744981) (lf 117658213859356) (lf 15100780697)) (node (lf 97318524477583) (lf 123709823844560) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 10403045515) (lf 136902151184537) (lf 1693419988130136120) (lf 10403045515)) (node (lf 118209782161559) (lf 14832771277) (lf 3408225) (lf 118209782161559)) (node (lf 1482925) (lf 119311441748119) (lf 1425454) (lf 1482925)) (node (lf 106114751783081) (lf 1908841) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 113809185431687) (lf 35738222010417) (lf 3449251) (lf 113809185431687)) (node (lf 12416393353) (lf 1712209) (lf 3424633) (lf 12416393353)) (node (lf 3825606697) (lf 123709622509781) (lf 126457662455886) (lf 3825606697)) (node (lf 450611) (lf 15906660523) (lf 450611) (lf 450611))) (node (node (lf 9731956873) (lf 56630687948871) (lf 3309863) (lf 9731956873)) (node (lf 157232243359766) (lf 132506252353741) (lf 1179664) (lf 157232243359766)) (node (lf 7315365933) (lf 9150593986187708924056) (lf 136354877866086) (lf 7315365933)) (node (lf 101717107859607) (lf 925775) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 13355835527) (lf 106115288719541) (lf 203417436569650) (lf 13355835527)) (node (lf 1237015) (lf 14027399305) (lf 3178821) (lf 1237015)) (node (lf 12953264273) (lf 14564368595) (lf 131951865233436) (lf 12953264273)) (node (lf 96218677297294) (lf 1892455) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 13624369291) (lf 172627352502298) (lf 136905574121656) (lf 13624369291)) (node (lf 100615985488007) (lf 1695823) (lf 3539297) (lf 100615985488007)) (node (lf 30239724199943) (lf 118761685926038) (lf 117659958689846) (lf 30239724199943)) (node (lf 132504104607919) (lf 136905372803303) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 96217938911371) (lf 175926222979120) (lf 3457297) (lf 96217938911371)) (node (lf 2080612379) (lf 53331750395921) (lf 3375485) (lf 2080612379)) (node (lf 12416589993) (lf 136904298930391) (lf 123159664394326) (lf 12416589993)) (node (lf 12416622771) (lf 1859787) (lf 12416622771) (lf 12416622771))) (node (node (lf 1812127763) (lf 127008023109831) (lf 3408183) (lf 1812127763)) (node (lf 87421510402190) (lf 132506252353681) (lf 85772107743256) (lf 87421510402190)) (node (lf 12685025453) (lf 6510321693) (lf 12685025453) (lf 12685025453)) (node (lf 101167352135830) (lf 647215) (lf 101167352135830) (lf 101167352135830))))) (node (node (node (node (lf 1204359) (lf 66524279136309) (lf 7584161873) (lf 1204359)) (node (lf 14161207443) (lf 1035941177416278150) (lf 3391803) (lf 14161207443)) (node (lf 10671562897) (lf 1728595) (lf 1245208) (lf 10671562897)) (node (lf 1433647) (lf 123160135041180) (lf 1433647) (lf 1433647))) (node (node (lf 756688309946753158) (lf 136902151184567) (lf 958517) (lf 756688309946753158)) (node (lf 30238650327047) (lf 13893197963) (lf 3359063) (lf 30238650327047)) (node (lf 1008893188419813520) (lf 16443482325) (lf 117658348077086) (lf 1008893188419813520)) (node (lf 35737416605713) (lf 128108608643239) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 25840603766799) (lf 4362575901) (lf 208914457788476) (lf 25840603766799)) (node (lf 7895918115861830975622) (lf 114912858300559) (lf 3482023) (lf 7895918115861830975622)) (node (lf 100617059360903) (lf 53332287348809) (lf 1572928) (lf 100617059360903)) (node (lf 132503030800529) (lf 136905372803273) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 113811198828687) (lf 106115490054320) (lf 3440927) (lf 113811198828687)) (node (lf 1286173) (lf 114912858316945) (lf 3539325) (lf 1286173)) (node (lf 1342097980676988938) (lf 136903762026649) (lf 1884262) (lf 1342097980676988938)) (node (lf 16443187381) (lf 1941613) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 2617368583) (lf 66524279136297) (lf 132506789224625) (lf 2617368583)) (node (lf 7748434236364146507923) (lf 7047094345) (lf 3375425) (lf 7748434236364146507923)) (node (lf 15101075615) (lf 14363033811) (lf 136349643374616) (lf 15101075615)) (node (lf 3154436111) (lf 193520556802128) (lf 3154436111) (lf 3154436111))) (node (node (lf 2885804043) (lf 136902151184565) (lf 2039929) (lf 2885804043)) (node (lf 118207768879251) (lf 7315628109) (lf 3244381) (lf 118207768879251)) (node (lf 160532187676712) (lf 48934106587159) (lf 131951999451166) (lf 160532187676712)) (node (lf 62126769446929) (lf 127558852821158) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 81605370723237347941498886) (lf 106115557138589) (lf 3293443) (lf 81605370723237347941498886)) (node (lf 10330573028832560988168) (lf 114363102478478) (lf 3539315) (lf 10330573028832560988168)) (node (lf 1035923583082487942) (lf 66526426865689) (lf 117661569302606) (lf 1035923583082487942)) (node (lf 8855301943827363070096) (lf 1117024664621220008) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 7600842271574581174406) (lf 1745101) (lf 3227941) (lf 7600842271574581174406)) (node (lf 8117414155484147122316) (lf 132506252353743) (lf 95667175669776) (lf 8117414155484147122316)) (node (lf 3288703019) (lf 8265118743802991411352) (lf 131956428636256) (lf 3288703019)) (node (lf 1396146674501828646) (lf 16175177901) (lf 1396146674501828646) (lf 1396146674501828646)))) (node (node (node (lf 9597689991) (lf 66524816023593) (lf 132506722107568) (lf 9597689991)) (node (lf 117108525703317) (lf 15638012103) (lf 3506497) (lf 117108525703317)) (node (lf 12953297041) (lf 6241820755) (lf 1277980) (lf 12953297041)) (node (lf 96768768688294) (lf 1859683) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 11476787339) (lf 136901614182553) (lf 1693419987324829752) (lf 11476787339)) (node (lf 100615985488019) (lf 15906513101) (lf 3440993) (lf 100615985488019)) (node (lf 12081004712) (lf 119311441649815) (lf 126455514972206) (lf 12081004712)) (node (lf 97318524493969) (lf 66527500755017) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 96217938927759) (lf 1441187618913452080) (lf 3514795) (lf 96217938927759)) (node (lf 14564139161) (lf 53331750412361) (lf 3449251) (lf 14564139161)) (node (lf 11879653543) (lf 136903762043093) (lf 131955220676686) (lf 11879653543)) (node (lf 100617462112403) (lf 1941707) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 11879456911) (lf 118211393167559) (lf 3244331) (lf 11879456911)) (node (lf 157232243359758) (lf 132505178579089) (lf 126453501706256) (lf 157232243359758)) (node (lf 11879686315) (lf 1810525) (lf 136355548954736) (lf 11879686315)) (node (lf 100617327796375) (lf 925743) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 11208417415) (lf 101717107974297) (lf 203417436438578) (lf 11208417415)) (node (lf 30238650343447) (lf 15638143177) (lf 3195205) (lf 30238650343447)) (node (lf 15100747921) (lf 14832804051) (lf 136349911810076) (lf 15100747921)) (node (lf 1450033) (lf 57731273482279) (lf 1450033) (lf 1450033))) (node (node (lf 13624500363) (lf 172627352436762) (lf 136905573990584) (lf 13624500363)) (node (lf 118208171532423) (lf 5436465223) (lf 3342691) (lf 118208171532423)) (node (lf 10847144907794660253702) (lf 118761685827734) (lf 1490998) (lf 10847144907794660253702)) (node (lf 132503030849681) (lf 132506789404873) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 113810124955787) (lf 1441187618913452080) (lf 3424537) (lf 113810124955787)) (node (lf 2080595987) (lf 53331750363153) (lf 3391869) (lf 2080595987)) (node (lf 15637815465) (lf 136903762043081) (lf 126458199326806) (lf 15637815465)) (node (lf 12685058227) (lf 1859755) (lf 12685058227) (lf 12685058227))) (node (node (lf 5570256915) (lf 118211393151111) (lf 3424567) (lf 5570256915)) (node (lf 10671595673) (lf 8265082710607389065360) (lf 86871619387416) (lf 10671595673)) (node (lf 11879686285) (lf 12839366271999003951132) (lf 11879686285) (lf 11879686285)) (node (lf 101167352037526) (lf 1648379043114500142) (lf 101167352037526) (lf 101167352037526))))) (node (node (node (node (lf 1204363) (lf 35737953558569) (lf 7584161841) (lf 1204363)) (node (lf 12013756563) (lf 1035945575462789254) (lf 3506491) (lf 12013756563)) (node (lf 12953313433) (lf 5839167571) (lf 123155503644696) (lf 12953313433)) (node (lf 26941189349415) (lf 121510263619740) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 900812294115631238) (lf 101717107875993) (lf 136905641074869) (lf 900812294115631238)) (node (lf 47832447049751) (lf 113263389532298) (lf 3424599) (lf 47832447049751)) (node (lf 1008911880251703440) (lf 14832803989) (lf 1294366) (lf 1008911880251703440)) (node (lf 62126769446957) (lf 128108608413863) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 43432789811215) (lf 532541) (lf 3162371) (lf 43432789811215)) (node (lf 1253401) (lf 114912858267791) (lf 3359091) (lf 1253401)) (node (lf 127005875364007) (lf 66526963769431) (lf 126456722931776) (lf 127005875364007)) (node (lf 132504104607889) (lf 136905372803241) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 6420178585566483398790) (lf 178126521466952) (lf 3490079) (lf 6420178585566483398790)) (node (lf 10478164998020038606868) (lf 123709085573321) (lf 3383707) (lf 10478164998020038606868)) (node (lf 11745468587) (lf 136904298930377) (lf 1966192) (lf 11745468587)) (node (lf 12685058197) (lf 7584194605) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 4764852231) (lf 66524279136281) (lf 132506990739664) (lf 4764852231)) (node (lf 1220629) (lf 7047159881) (lf 3408193) (lf 1220629)) (node (lf 10537345169) (lf 14228807826) (lf 105563585773596) (lf 10537345169)) (node (lf 97318524510375) (lf 193520556769360) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 2885902347) (lf 136901614280857) (lf 1693419988130267224) (lf 2885902347)) (node (lf 100615582834823) (lf 14027432139) (lf 3318163) (lf 100615582834823)) (node (lf 1417385) (lf 1540279456911474710) (lf 136350046027806) (lf 1417385)) (node (lf 106114751783085) (lf 127558852591782) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 96216999387275) (lf 106115557073053) (lf 3326211) (lf 96216999387275)) (node (lf 12416393367) (lf 114363102445710) (lf 3252619) (lf 12416393367)) (node (lf 1035927981128999046) (lf 66526963769369) (lf 1687630) (lf 1035927981128999046)) (node (lf 1466419) (lf 1941731) (lf 1466419) (lf 1466419))) (node (node (lf 1187857) (lf 14228750536) (lf 3309861) (lf 1187857)) (node (lf 1302559) (lf 123709085573265) (lf 105562780467216) (lf 1302559)) (node (lf 7315234859) (lf 9150593986187843240088) (lf 136354475212896) (lf 7315234859)) (node (lf 1396146674501828630) (lf 132507057627309) (lf 1396146674501828630) (lf 1396146674501828630)))) (node (node (node (lf 10134610055) (lf 66524816023577) (lf 1085497268139327664) (lf 10134610055)) (node (lf 117110136316053) (lf 14564335817) (lf 3522881) (lf 117110136316053)) (node (lf 15100780689) (lf 6241853525) (lf 123155772080156) (lf 15100780689)) (node (lf 96768768688270) (lf 23757373539) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 13624270987) (lf 7084382990303170461848) (lf 136904835801273) (lf 13624270987)) (node (lf 118208171532435) (lf 15906611405) (lf 3490145) (lf 118208171532435)) (node (lf 1368103) (lf 118211661586583) (lf 131953073193006) (lf 1368103)) (node (lf 132503030849705) (lf 66527500754985) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 113810124972175) (lf 175926223011896) (lf 3547567) (lf 113810124972175)) (node (lf 7969822186296669536392) (lf 62128917192783) (lf 3187075) (lf 7969822186296669536392)) (node (lf 12416524455) (lf 119311441764505) (lf 136353267253326) (lf 12416524455)) (node (lf 12081062034) (lf 1941675) (lf 12081062034) (lf 12081062034))) (node (node (lf 14027202705) (lf 127007486189767) (lf 3309867) (lf 14027202705)) (node (lf 157232243326990) (lf 132506252353737) (lf 131951059927056) (lf 157232243326990)) (node (lf 12684992683) (lf 6510321749) (lf 12684992683) (lf 12684992683)) (node (lf 828762948696850582) (lf 843855) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 13355901063) (lf 136901614297269) (lf 203416228479026) (lf 13355901063)) (node (lf 47830836387863) (lf 15638012041) (lf 3227973) (lf 47830836387863)) (node (lf 15101075609) (lf 16443416787) (lf 100066161770526) (lf 15101075609)) (node (lf 35737416622097) (lf 7047274535) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 95117487743115) (lf 172626681348122) (lf 136904768684216) (lf 95117487743115)) (node (lf 118209782210711) (lf 5436465167) (lf 3309929) (lf 118209782210711)) (node (lf 100617059377319) (lf 118211594469526) (lf 131953610063926) (lf 100617059377319)) (node (lf 132504104607917) (lf 132506789404841) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 113811198697611) (lf 12953559225) (lf 3490077) (lf 113811198697611)) (node (lf 2080595979) (lf 62128917192721) (lf 3416479) (lf 2080595979)) (node (lf 15637881001) (lf 119311441666201) (lf 131955757547606) (lf 15637881001)) (node (lf 12148170901) (lf 15235375275) (lf 12148170901) (lf 12148170901))) (node (node (lf 12013707411) (lf 127007486173319) (lf 3506487) (lf 12013707411)) (node (lf 10671595665) (lf 8855446076609906966672) (lf 100065759117336) (lf 10671595665)) (node (lf 15906250925) (lf 123709890928797) (lf 15906250925) (lf 15906250925)) (node (lf 100617260679318) (lf 1974385) (lf 100617260679318) (lf 100617260679318))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68e0d181ad0a61 0x68c27681a109dd 0xfc41f985528347 0x13be14b826e89db) (w 0x14c616882910599 0x14d62b883f50a69 0x14d41f883f90a6d 0x118627384608a6b)) (q (w 0xd3c2844577891a 0x15b41a7850a8af3 0xb94166457b8aea 0x115c24b457d80b2) (w 0x15cc2bc856a892f 0x96c22a84948af3 0x1354269457f88ce 0xdca2c1c4910b03))) (q (q (w 0xd7c1374585852e 0x134c26a84b486bf 0x161e23084b089a7 0x162e1c7858981ee) (w 0xe3a268c4e709a1 0x139c241458d8b0e 0x11ba2c7c4b10907 0x99c09684a1095e)) (q (w 0x16462c680f288df 0x7ea268c4d108f1 0x5641e645938402 0x165e00b82ce8b2b) (w 0xb3c2ccc2af09dd 0xb94175826e8b37 0xbae22b846885cb 0xb42234c2df071d)))) (q (q (q (w 0x2fc07d459b8b36 0x167e10581ec8b3b 0x168614a83a70795 0x10422d1c24704a9) (w 0xcf22d2c415056a 0x9ba2d3c291052e 0x16a6148828505c6 0x8e42d5c4830919)) (q (w 0x16be23280f68b5b 0x127a2d8c3bb0821 0xdf413384ad099e 0x9642bb80f686fb) (w 0x137426f84b2893f 0x12da2bbc38d095b 0x16ce24a84b78972 0x114c23e45b5871a))) (q (q (w 0x16de2c3838c88a7 0x16e626e84df091d 0x118c242c4df0909 0x16d62da82588b77) (w 0xd7a2dec27b0591 0x1742a7435f86ae 0xb8413745bf8012 0x11e627384788b83)) (q (w 0x12322e1c5830865 0x115423f45c588f2 0x129e26a84a68b8f 0x172e19885c988ca) (w 0x1192252c4e70949 0x51c0ff45cd88a6 0x174625284b08b9f 0x119a2e9c4df09b9))))) (q (q (q (q (w 0x1940cb445588aa 0x14b41f9852288cf 0x4b422884708bab 0x11c603280fa88a3) (w 0xeba2ebc1bb04c9 0x16ba2ecc141077e 0x19a23ec47d09aa 0x16be16782c9006e)) (q (w 0x66a2e5c5cb01ed 0xfdc29145db828e 0x15fc07b45dd8a56 0x15341fb855c8aff) (w 0x16a41f7840e8a9b 0xc2c19d43ef84de 0xf2a2f0c3570bbf 0x178e20984110532))) (q (q (w 0x14622f2c1e103ad 0x10522f3c52b01b6 0xc0a2f4c297053a 0xb3c1688297055e) (w 0x9ac13683028bd7 0x17be13f82ce8bdb 0x131a2f8c19f04b5 0x56c0e444c789ce)) (q (w 0x110c2dc825689cf 0x17d616982ce8be7 0x17de12b85ab0475 0x10ca26bc4d7088d) (w 0x137c26445f9869e 0x112422380008993 0x11261488286888f 0x10722fdc01f059d)))) (q (q (q (w 0x1124166441d8846 0x82c286444985a2 0x16ac11e45fd8412 0x70c12882648bff) (w 0x180e09781310c03 0x1222302c2e904dd 0x83c2fc445788ae 0x134e26984348913)) (q (w 0x14822fcc0fd0a29 0x17140f746078416 0x5ec0cb460984ae 0x5540cb460b82ee) (w 0x183e0e9823a8c1b 0x103a308c22104c9 0xbb41c94613877a 0x14dc0cf84f68c2b))) (q (q (w 0x9ba0d0c1850342 0xcfc19d827506a6 0xd6413a833c8a6f 0xe4c161833c8c2f) (w 0x14dc137831b063a 0x55c0fd42c38c2e 0x9ec1684537829a 0x186601982cc8c2f)) (q (w 0xcfa287c24b0a1d 0xb3230dc01d0042 0x9d4164461d80ca 0x104c0ae83ca8c3f) (w 0xd64137415d881e 0x9f419f435986a6 0x188e1b3826e8c43 0x10e421f81e50855)))))) (q (q (q (q (q (w 0x108c1a584328c4b 0x10f40af83c88867 0x5ac0cd46278872 0x170617385c08c53) (w 0xb22315c06505a1 0x14dc0ff462d85da 0x426b849a8a6f 0xbdc137449b84ce)) (q (w 0x135e149828285ef 0xe0e1c1826d0709 0x3ca1c2c5870715 0x7540fd4587813e) (w 0x8c10c80cc8c5f 0xa6414883ae8047 0x161c2dd823c819b 0x11f40f7421981b6))) (q (q (w 0x11f62e182568523 0x170e19b83350651 0x1052318c1c30821 0x17441c746338776) (w 0xecc20a45d18662 0xd8c3114635833a 0xbce17982f68c47 0xcfa17bc0db01e5)) (q (w 0x18340cd463784f6 0xb3c00c85ae8c1b 0xee01d86188c73 0x7ba2e3c5c70951) (w 0x172407b45cd8b9a 0xefc1d645c9865e 0x12cc1c546198286 0x35a26ec4dd09be)))) (q (q (q (w 0x128c1334097812e 0x137e2dc84448947 0x1202254c4b90951 0x6c16444818932) (w 0x7c1684499859a 0xb2424c82868b73 0x7ec00e814c8933 0x15dc222463b83f2)) (q (w 0x18f605380f28aef 0xeb231fc15b03f9 0x16541d846418286 0xeec21c45958756) (w 0x126615184988c87 0x99a322c1590791 0x29c0f744a18942 0x19262c182568c8f))) (q (q (w 0xce2325c24104c9 0xeec207464d84f6 0x194602380f48c9f 0x1782329c2250879) (w 0x16c31445e1815a 0x113622680008cab 0x2227c44f0001 0x11ac09640018896)) (q (w 0x4b6236812c8897 0xff2133c49d04cd 0x135422e43fd8986 0x116e262845a88bb) (w 0x99a22fc4b908bd 0x133c000426789b2 0x4b6267812c8003 0x1282226c4af0899))))) (q (q (q (q (w 0x122c227446b895e 0x11b60ac85a0889f 0x11ba245c24504ad 0x9621dac3b5076e) (w 0x160c21a43b789be 0x14071446f84b6 0xf940ce83b681c7 0xede1dd840f082a)) (q (w 0x7e224ec2010c95 0x174c22044a182aa 0x12e6112843e895f 0x4d2261c01b067d) (w 0x21418744c58382 0x135619e8339099f 0x106a1f4c4c107d1 0x12dc1c544c1872e))) (q (q (w 0x137626e844289b3 0xeb226fc4730279 0xcf22d0c3b1052a 0x21c0fd42818502) (w 0x9ac13c84d48c97 0x804210843a84f3 0x125c2e982570886 0xb4c1c684bb0966)) (q (w 0x11d40b243b7876e 0xeec1db4475825a 0x195e1128264876f 0x52a256c4ad0889) (w 0x19661d683ab0042 0x7fc0fe81db03ad 0x197605d81490cb7 0x9ba2ccc31b0b31)))) (q (q (q (w 0xeaa32fc35d06aa 0x30414046618782 0xdac1b2826e8503 0x190c192862486d7) (w 0xacc27746638776 0xf1431244ef8642 0xfac207466584d6 0x8ce119843e8ccf)) (q (w 0x962334c24704ad 0xa64312466b848e 0x5d40e4466d84d6 0xf24098842a8393) (w 0x10dc1d281fc8cdf 0x10de1798666874b 0x10f21dbc247076d 0xfac13746678456))) (q (q (w 0x19ce213843c8ce3 0x165e13e85970679 0x2233ac05105a1 0x135233bc05300a2) (w 0x96a33cc26b04ea 0x110a203c435080e 0x6ac22844358846 0x29c07b41a7834e)) (q (w 0x19ee15282cc8357 0xeec2de82b1081d 0xa8c164467d85c6 0x181617186048cff) (w 0x126230fc2e90c3d 0xd1c1c7449984d2 0x17d613885f48d03 0x1822341c27f05a1))))))) (q (q (q (q (q (q (w 0xeba304c24703a6 0xc3a342c14904fe 0xd5418746878636 0xcf4042864c8d13) (w 0xa742ca468b84f6 0x8d421f468d8756 0x9dc33042358786 0xad615a826e8cc3)) (q (w 0x9ba347c42308f9 0x2741484691864a 0x9bc15b840e8d27 0x1a561dd83aa856f) (w 0x10fa34bc2e10c45 0x12b41c546998462 0x1a6e191842a895b 0x7a421d469d8876))) (q (q (w 0x1a861bd84dc8d3f 0x1a8e00e80850011 0x1112352c27d0679 0xc6c2cd46a78496) (w 0x1aa6310827d067a 0x1aae06e80df089d 0x9ba2ffc5ff0cd5 0xdfe1c9838106fe)) (q (w 0x846121821104ad 0x1062121c2a30af9 0x65a1c0c3950846 0x102c0cb441987c2) (w 0x15f60d881968817 0x66a356c05f05a1 0x5ac357c60d029e 0x1ace010819a8d63)))) (q (q (q (w 0x188a2e5c09f0b95 0x66235ac363086e 0x19416746b7837a 0xdbc13583708d73) (w 0xdc60ac814e86df 0xb3a35dc1410329 0x189a35ec27d00a6 0xb22337c6250cde)) (q (w 0x1a8c19e46bf85d2 0x6c42f143398672 0x10340cb46c1825e 0x1b16343833c8d87) (w 0x22363c27d0c42 0x166419e46c98106 0x18843158599859e 0x9ec2f546cb84fa))) (q (q (w 0xcec14982848d9b 0x51c0fe4285867e 0x19405e86ca8d9f 0x4a60dd81288d97) (w 0xeac1d881590295 0x188418d833c8297 0x2dc004427d84fa 0x188613d83b08757)) (q (w 0x7ea368c27b0295 0x534098815703ae 0xe641f146d38cb6 0x1b5e0e981ec8dab) (w 0x9ec30b85990c6d 0x1b6613d83ae8b33 0x1b6e14e82950679 0x1b7636980190cb5))))) (q (q (q (q (w 0x1b7e00c801b0761 0x22370c19f0cd5 0x1b22371c0bb016a 0x1b960fe81f90176) (w 0xa1a373c5e90ce1 0xa4c14346e9852a 0x1bb61e2840e8dd7 0x126024804b09d5)) (q (w 0x124291804509e1 0xcbe053832e8093 0x1bbe29180db0a21 0xe1a378c0a70521) (w 0x4d2075c39301d6 0xa0a379c1b3035e 0x59c0cd46f58b42 0xb6416f85548def))) (q (q (w 0x1bee0a2819a8df3 0x13ea37ec3ed0bc5 0x141227dc51d069e 0xf2a37fc569069e) (w 0xe0c15c46db8db6 0x1c0e1bd85148e03 0xe1a382c2d909f1 0x158a383c26904d6)) (q (w 0x740cc47098e06 0x6c409a470b802e 0xa74322470d836e 0x10fa387c43b087a) (w 0x10ac191826b0c8a 0x9a418047118e1e 0x9b417e42ff85fe 0xbce17983928603)))) (q (q (q (w 0xf32389c2f904dd 0xf0c1d64715853a 0xbbc02c82cc8e2f 0x1c6e11281f88e33) (w 0x141a19cc0210671 0x15ba38ec3470696 0x1c7638e850d0692 0x1c7e2ad834f0a05)) (q (w 0x1b0e14c86c30791 0x158638e871f0ac1 0x65238fc1e103f1 0x20c0eb4721806a) (w 0x1c960fe81f90e47 0x1c9e127824d0269 0x1b9a390c7210331 0x1b9e21f843b0646))) (q (q (w 0x1ca637486c3059d 0x1bb22dac2450b69 0x59c2be42e985d2 0x1976002865c8afb) (w 0x1b2376c12f0df9 0x19e2035c06b0006 0x1834394406d86ba 0x422c804c8dfb)) (q (w 0x13600b84c28003 0x38a22cc1450cb5 0xe9c1b840e38006 0xb6428844c38042) (w 0x86c13244e989d2 0x1cae31186528e53 0x7ea179c70705e5 0x2d4317472d818a)))))) (q (q (q (q (q (w 0x75c002814c8e5f 0x7f2398c1dd0e4a 0x51c3874733802e 0xeb42d083cc8e6b) (w 0x14a409084ea875b 0x16863978134879b 0x1cde12584230d41 0x10ea39cc059059d)) (q (w 0x514004473b8776 0x17c00446e58dca 0x17ea39fc0630e7b 0x7540fc45fb80c6) (w 0x10ec0f081fa8e83 0x1bd637a83b08e87 0x1122325c0b50c95 0x11c23a2c003054a))) (q (q (w 0x192e37286e30c96 0x6523a3c5ed06d9 0xbb4092474982ce 0x70c308474b85e2) (w 0x1d3605981fa8c23 0x10aa3a7c1470759 0x18c3414751863e 0x1d4e01082ce8d07)) (q (w 0x1cca3aac3350189 0xa5c21f47338032 0x2cc27e42998532 0x1d6605c81fa8eaf) (w 0xb323adc14703f1 0x12e201ac035007a 0x6cc35d475d8d3a 0x10ec34d843e8d77)))) (q (q (q (w 0x1d7e11883c30d37 0x4d23b0c1d303dd 0x14523b1c21f0452 0x1d9e07a876581b6) (w 0x1da609b81630329 0x140e053809d0a05 0xce23b5c3f90ac9 0x27c29d43398006)) (q (w 0x105227fc50309fe 0xbc0b2450385e2 0x15fa0b2c2390476 0x152229dc19f008a) (w 0x3d20d0c1a10346 0xddc23541a3808a 0xde41bb84a28edb 0x1db61bc876c86ef))) (q (q (w 0x4f23b7c0af03f9 0x81422847718022 0x14c2f74205841a 0x836257848e80a7) (w 0x12be03181450331 0x10f2223c0df088d 0x50438b436986d2 0x4b609683e88bdf)) (q (w 0x1e4005828b0935 0x110c15580290632 0x3d4079838b071a 0x12dc26d80e901ce) (w 0x121c241845f08aa 0x92c06d837b0476 0x7740ed85d68017 0xa7c14d84148053))))) (q (q (q (q (w 0x39e1f8855c80f3 0x183a074c4bd072d 0x140a145c48d0906 0x374223429b838e) (w 0x9562d682548557 0xe4a18cc4ff0a49 0xbb420a43978682 0x111e1fa855e87d3)) (q (w 0x12fa22fc2f50e25 0x1c2c36444bf8eda 0x51c36781f90e42 0x1c3c0f0871089b7) (w 0x1c2e05580088a4b 0x10520afc15f0c81 0x7e217cc3bd05f2 0x1c921dec1dd03c6))) (q (q (w 0x1b9c2084641827e 0x1c3e0cc85328dcf 0x18f2389c16101ad 0x18322e6c0a70b9a) (w 0x11424f460d80be 0x6040bd85b08e2f 0x1db6031819a82f7 0x9a0cfc19f0e2d)) (q (w 0xb5c27b429f853e 0x154a278c6f909e2 0x14b237cc3fb07f2 0xb642a7471787ea) (w 0xa741b64773871e 0x1dd621e843b0642 0xcac27f80a309f9 0x1de61fd854e8eef)))) (q (q (q (w 0x4fc0cc477b8a66 0x8bc21e477d836a 0xfec1fa85548eff 0x8f40c482588f03) (w 0x118c2308485091a 0x50e0a187248313 0x14f23c1c3bb087d 0x1c923c2c559014e)) (q (w 0x109c3bf478782b2 0x18141f5864e8eff 0xeec21f836506d6 0x60420843658456) (w 0x5d60ba81348f13 0x1e2e09881330395 0x1e36280834f0aad 0x161a3c7c11509e5))) (q (q (w 0x1472280c5010dde 0xdec288458786f6 0x1e3416b857a8f23 0x15ee1c4838b071a) (w 0xdb23c9c3bd0e49 0x9dc31c4795884e 0x109c0fc860506da 0x4543ae84b903c2)) (q (w 0x1e5e112873b0776 0xe3c14684bf0771 0x1174258842f0046 0x3dc23284610b02) (w 0x15a4211878f008a 0xffc1fc85650f2e 0x27c063832b030a 0x159a011c3890e12)))))))) (q (q (q (q (q (q (q (w 0x153c011828d87ea 0x13c42c5402387f6 0xbc427943b98092 0x10c0228271059e) (w 0xbac25280f70662 0xe2a25fc4bb0962 0xd2404f84bf0046 0x144a011c28d0ef2)) (q (w 0x6fc0058265049e 0x8414244bf826a 0x1bba142c1fd067e 0x162e07b80f30096) (w 0x194c21d835d0791 0xbac2c5478f844a 0x5f407647978976 0x15ea3ccc24f04ca))) (q (q (w 0x1e5e1c487090f2e 0x1e5c08a86ff0771 0x12c43b984f28773 0x1bfc3b9479788c2) (w 0x1242c4877389e6 0x6fc3c482648b13 0x3dc02284f28f13 0x1e7613683728f37)) (q (w 0x4943cfc24d0e51 0x12e20e5c1330396 0x1e861dd867d0cbe 0x4d404c82b30f31) (w 0x72c18185ed024a 0x16f430b80510066 0x1b43d08009054a 0xe242ac87590ef2)))) (q (q (q (w 0x61431d8023018e 0xce38d801d044a 0x10403b81150e01 0x197c1ed83cf0396) (w 0x8941d8873b0012 0x1e5c07b40418ca6 0x71c20685af0092 0x30419a80410f1e)) (q (w 0x26c1c481850ab2 0x194c1a082250876 0x75c0ee81e10cae 0x31c019808303ea) (w 0x1bfc1c540338046 0x1c2407b84610962 0x16242a781150096 0x1632020c0c70712))) (q (q (w 0x10c16980f70dfe 0xa94025c6170b7a 0x61431d80410012 0xcc2ac80c10172) (w 0x26606380230136 0x12e31083db0095 0x170c1e583ef0269 0xb4c1ba85af04ea)) (q (w 0x32c1c7838b011e 0x1194230845d0962 0x31c37f408f8136 0x614047879a8197) (w 0xf5430f408f8136 0x71c14d85e30796 0x10402580cb011e 0x23e214809b018e))))) (q (q (q (q (w 0x32e06383fb0f19 0x23c1dc804b0a69 0x264100821b03e6 0x31c0c285590182) (w 0x23e019809b0046 0x9d42e1867102b9 0xe3c1ba82d30b5e 0xfe42bc40998716)) (q (w 0x1184258809903e7 0x71c020879b0096 0x26c0638389030a 0xe3c16b85668097) (w 0x12c42bd80cb0f22 0x266063858b08c2 0xb34065c2a50011 0x1dc03a81150132))) (q (q (w 0x1564060804b0396 0x8c0638389030a 0x77c0f080330136 0x75c0fa83bd0e52) (w 0x1d72019c08f0106 0x8940ee87310776 0x18e434482848097 0x1b4c20680210ab2)) (q (w 0x7543a186530e76 0x6fc0e3813503c2 0x7f40c2804b0cae 0x10aa025c22503f6) (w 0x1e6419f8775064a 0xe9c043807f0116 0x4943ae813503ae 0x7f40fd85250396)))) (q (q (q (w 0xc3c19f408f844a 0x194c1d3855906aa 0x7f40f081d50e86 0x144a04cc22503f6) (w 0x454045833f0016 0x2643ae81d7074e 0x6140258525011e 0x7ec0e781fd0712)) (q (w 0x1d0c3ae404b844a 0x9ec362408f844a 0x7542ac80998c6e 0x22c31b41cb83f6) (w 0x73c0e581d7097e 0x9f430241cb83f6 0x53401086390ab2 0x8c0c287790396))) (q (q (w 0xcfa0e5c03303fa 0x12fc3c4808b08da 0x9940ee813503ae 0x8c02581cb038e) (w 0x7ec0e781fd018e 0x3c411f41cb8066 0x58c17584570ece 0xe3c08a83e30976)) (q (w 0xbf41d18041054e 0x104c208863705a6 0x4d40df83ed0bc6 0xa4c1a0837304da) (w 0x22c0e7833f0676 0xe2432d81ff000e 0x12c0e5821b0ab2 0x10601180c70066)))))) (q (q (q (q (q (w 0x18e419e831b0c09 0xc3a078c63704f6 0x534002861b04fa 0x9d60c2877901e2) (w 0x5a41f6825f0305 0xfe0e38135007e 0x11b4137830b067d 0xfb4209841105ea)) (q (w 0xbe401f8009026a 0xfe0e3821b0292 0x5a62f183ed0269 0x10413a81c7007e) (w 0x8c019804b0ab2 0xfe0e5821b018e 0x14d42ac86370f01 0x61432d81ff0116))) (q (q (w 0x10601f80230066 0x16f20c1c03f0f01 0x1a3418d83db0b0a 0x60c31b827b067a) (w 0xcc0258389088e 0x12e01f80c70046 0x186a073c0e70abd 0x1401080e70d8a)) (q (w 0x614020804b029a 0x8601f80230066 0x1652011c2a50ce9 0xce13d868d04f2) (w 0x196c36e87530da5 0x1060988142807f 0x174c025c4230881 0xf941c785690966)))) (q (q (q (w 0x1d7420a863105a6 0x904098872502b2 0x8411081c304ca 0x8840c280410a6a) (w 0x12e40f940e78042 0x104098872502b2 0x8407383410442 0x102010c0c70712)) (q (w 0x9ec19e40c78442 0xcfc149837281cf 0xfe429541438676 0x860108526829b) (w 0x56600f833509ad 0x60e01083f50a15 0xbac27980450ecd 0x444384838b0976))) (q (q (w 0x46c01085050712 0x18ba0e1c0210a0a 0xeec25c41cb8156 0x73c005851083e7) (w 0x2cc3a681fd01e2 0xfec2b483470ab2 0x614282811b0222 0x70c1a081f30042)) (q (w 0x195a0c1c18301e3 0x1e0213ac78b03d2 0x10ac1d385ed0c72 0x12e40c282750e4a) (w 0x3c41c48341087a 0x9d60c1811b0386 0xc3c013809703ad 0xa0419d82790116))))) (q (q (q (q (w 0xd1c22380b30e9a 0x25e02083410ad2 0x60a13cc3f50ae9 0x9d40e180f1012e) (w 0x1c9204bc1830236 0x25c3b540f18e22 0x8428240978a4e 0x1452010c0970446)) (q (w 0xd1c350409785ee 0x60e28c855d0846 0x1a520e1c12f0c01 0xa641498613079e) (w 0x23c19180bf06da 0x23e0f983bb0e76 0xcc413885bf05a1 0x9d604d80b50196))) (q (q (w 0x2402e86050599 0x75c2f281df0652 0x104a0ebc3110196 0xca40df83ed0c0a) (w 0x1fc04584290b42 0x9d40fd81d70e5e 0xfec25884a50ab2 0x15841b7838b0ef2)) (q (w 0xe0c38480c70cba 0x1fe1c48021011e 0xcf418d808b061d 0x7ec3bc827b0c6e) (w 0x84080807f017e 0xdec274407f8ed6 0x75e1a48504811f 0x1fc14641df8ab2)))) (q (q (q (w 0xfd439b851a80ff 0x41c03f427584f2 0x134c2b4407f8042 0x1bfc1c48709071a) (w 0x104c20882d30766 0x86c100813507da 0x98c11082250446 0x9e6010810100fe)) (q (w 0x40413c86ff04e9 0x1fc11182250042 0x1fe10d81688043 0x1dda0b4c1850341) (w 0x87c3a141a183d6 0x9d6098875e8447 0xe2a13cc2970cd9 0xc02047c38f011e))) (q (q (w 0x6c362427d84d6 0x8843c3401b809a 0x1542026c6db0262 0x5bc11c428187ee) (w 0xa4e1fc856a850b 0xa66010810d0ac5 0x18e2153c0210ac5 0x9c42a783af05da)) (q (w 0x129c21783310766 0x6143cd84650b02 0xb5e04f85048567 0xfe41fd85650566) (w 0xace14685270846 0x18b431c83db0761 0xd2c28242f585da 0x47c2b485590566))))))) (q (q (q (q (q (q (w 0xace14c82a70242 0xbe61dd86b503e5 0xacc1fa876b0ace 0x9cc2b242b3854e) (w 0x190429942738662 0xc0611082b30262 0x1592140c2810ad5 0x1552185c56707e2)) (q (w 0xca6276857107ee 0x175425d82eb0ecd 0xdb638484f1071a 0xdb42b683f30aa1) (w 0x24062805f0222 0x1b3c399874101f2 0x1d40d78263026a 0xf742ed81950086))) (q (q (w 0x14cc1858147075a 0x31203ac3010566 0x1b3c0fc87330106 0xf742ed819504c6) (w 0xc2c29981470e9e 0xacc03a811f021a 0x51c3c940758602 0xdb62eb85328603)) (q (w 0x14cc2eb81bb00fd 0x1fe15980750c22 0x104c1d882c70de9 0x4d40bc83dd0dbe) (w 0x6ec10d81950332 0x1fc29985d7028e 0x1fe03a82b30c22 0x14443c885d30d4d)))) (q (q (q (w 0x60c04783f70966 0x65c032808f8502 0xf94159853307ae 0x15bc2c384ac82f3) (w 0x60c08581788307 0x3dc2ee417987ca 0x942163c4e505d6 0x14221b7c181077a)) (q (w 0xafc15e83f70b96 0xbac25b8501071e 0x153402584e509c6 0x86428b43838bba) (w 0xe0c2ad85070a52 0x65c0b183d90892 0xe0c140421987ca 0x4941f2821900b2))) (q (q (w 0x60c0bc836f028a 0x98412085e307ca 0x180c2b082b30a66 0x5e603a807f04be) (w 0x93c10cc6410269 0x14cc1808179049a 0x5e603f825f0566 0x1c840fb87330e15)) (q (w 0xf6422442818332 0x72c004436f832e 0x514047836f00be 0xf9412081830502) (w 0xc042f1818104a2 0x1e603c8026811f 0x24222805f058d 0xf5c0cb87090086))))) (q (q (q (q (w 0x1e406b809b0156 0x23c1a08281028a 0x604128802903ce 0x44430185e307ca) (w 0xc040bc811b020e 0x90412f82610a66 0x1e603a82b300fe 0x18b43a586e90829)) (q (w 0x1c841ec873300d2 0xbca047c1950332 0x46e1e5826b0bd2 0x1cb20bcc74b082a) (w 0xf5c0cb8069000e 0xa4047814502f2 0x180c2f1818104a2 0x6ec03f825f0602))) (q (q (w 0x47c08681210a66 0xacc03a80790232 0x1d602f874480d3 0x1e636a81910599) (w 0x99203fc1310c81 0x14ca047c24f035e 0xfcc2a7418387ea 0x1ccc364805f0323)) (q (w 0x65413186cf03f2 0x51c3a783dd0bb6 0x159c18580c70306 0x92c06d823a818f) (w 0x8840d984da8307 0x6460c885668367 0x14ca0f3c76b0a65 0xa9c299424f8532)))) (q (q (q (w 0x153c13d82f484a3 0x93c128812107f6 0x14cc06381e700d2 0x4c411081c2849f) (w 0x1941eb81968387 0x10542d285a705fa 0x2fc086810b009a 0x13c004404d8376)) (q (w 0x5143ac874d024a 0x6540cb80290436 0x1341f683d7026a 0x93c0dd81c30bc6) (w 0x15a2128c0c700d2 0x90404d82c70096 0x1ca40bc804303f6 0x4d40cb80290436))) (q (q (w 0x94408f86ed07ae 0x70c2f183e5009a 0x1a4063824f0376 0x136110807e8097) (w 0x12c1f6879f0269 0x93c0dd804d0bc6 0x59c09a404b818e 0x6540d984db0436)) (q (w 0x93c0dd804b028e 0x128431d404b818e 0x1a60b18238809b 0x196a063c7650a4d) (w 0x4d2045c1ff0116 0xcec2ac4179843a 0x220d9c341068e 0x1604203421b8102)))))) (q (q (q (q (q (w 0x88625d84b5092e 0xe3c204840508dd 0x19e413742218442 0xf8a127c5e106be) (w 0xa9402f82cd0816 0xfdc3c6425182d6 0x9442a7425f8af2 0xe642b2800907ee)) (q (w 0xc2c3b5853304a3 0x6dc09f819484c3 0xa661f686c08503 0x9a10cc1d50431) (w 0x9ac18d80d7021e 0x7dc046813f061a 0x137438480910432 0x80410b85050156))) (q (q (w 0xe2421182470d1e 0xa642ac83470a8a 0xc2c3b5853304c2 0x94418540278096) (w 0x80410c81fa811b 0x151412380b90d1e 0x16a41f5815c8123 0xcf433c85e1049e)) (q (w 0x153c04883410dfe 0x23405c83f70532 0xc2c025802703ce 0x181416440278aca) (w 0x2460038260811b 0x108c123859308f9 0x2404380810a8a 0x20604880270096)))) (q (q (q (w 0x86c0d980890011 0x9e01380910102 0x2062ab83f70ae5 0x1b1a044c0270ad1) (w 0x1400d4091800a 0x17602e867a8037 0x144209fc68b0011 0x1020aec5230306)) (q (w 0x364307404182be 0x7de151835882bf 0x4fa0d0c1a10631 0x8662cb85bd054a) (w 0x131210dc4d10ec1 0xfdc2a341c5838a 0xfdc2b2424f8a86 0x4d2130c54f04a3))) (q (q (w 0x3f42824299878e 0xace08880c2854f 0x17da163c3c7081d 0x1b3c0ff8201039e) (w 0x5c37d42f3828e 0xbf60cb853285eb 0x8c434e83c70d31 0x147a180c131078e)) (q (w 0x18ea0d0c4ff0342 0x640a7430d8e62 0x8c411681348033 0x6e00b801a845b) (w 0x190c3c181e50ea1 0xc660f282368463 0x10f219dc5b3071d 0xbda19ec21f0e3e))))) (q (q (q (q (w 0xb3a1b7c48d08c2 0x2e42ef438380a2 0xe8e06086a48733 0x1fa06dc0db01e9) (w 0x1c7c39d43ad82b6 0x1dc16643b9843e 0xc5403e849a878f 0x193c0bf863280fb)) (q (w 0xc5619d85f082ff 0x12a19dc3ed0b61 0x1db439e43d78972 0xfb62e3833087b3) (w 0xfbe1dd86b50c85 0x142a202c57d0269 0x193c24c44078212 0x102e174860504de))) (q (q (w 0x5ce0b9816f0479 0x2ee00280bb0cb5 0x1a7a208c2f10825 0xc6421f41e383c6) (w 0x640ca43198872 0xd142514019832e 0x34c01243438686 0xb3c0ab8073002a)) (q (w 0x9dc21f82a1075e 0x73200ac3670782 0x96390819b009e 0x13e19887850a4d) (w 0x1d82039c5bb0305 0x1b0a069c3310b8e 0xe6032803b0072 0x192c01c859d00e9)))) (q (q (q (w 0xe60988065043e 0xf2201dc2970605 0x3c421d8131053a 0x60e160833082af) (w 0x14ca14bc3eb0815 0x181403542a18336 0x89c0bc406b88be 0xd6c1b480c482f3)) (q (w 0x197c1b580c48583 0xb3c1c885ea868b 0xe4618f830e86cf 0x10f21d7c687087a) (w 0xa9430b42c18582 0x102e19a82868793 0x10c27885b701ed 0x11a2214c62900be))) (q (q (w 0x28c1984439896e 0x40407144458692 0xa1c13580ea81c7 0x5ac2ed40eb8dd6) (w 0x2fc3718075050f 0xc8c2cd407580ca 0xe41eb843b0dd6 0x894325800300ca)) (q (w 0x1d541b344478096 0x1b437e445d81a2 0x6e422e83d70cde 0x12c00e81470326) (w 0x7ec367852488bf 0x11a6025822503fa 0x1e4c39a81e901e1 0x12c11284db04ca))))))))) (q (q (q (q (q (q (q (q (w 0x111e05f844688db 0x1bf41eb86eb0b35 0xf5c3ac845e87af 0x64c0788427088e) (w 0x7d40a38735031e 0x3c60258225003a 0x117401a810d0e8d 0xd9c00f827b0012)) (q (w 0x1cf201ac0d10336 0x55c14e8035002e 0x20c19e81e10876 0x894078871b0e4a) (w 0x153c23681b90096 0xabc167403588d2 0xa3429940f185a2 0x1ce03982f682af))) (q (q (w 0xd8c399801f0b35 0x64e2f286530582 0x64a14ec78b0e49 0x64e041804b044a) (w 0x1ca01ac03502ad 0x1c6c0fe81cf0136 0x102c16742af844a 0xa4a17bc0bb01f2)) (q (w 0x195c20682f70326 0x10ec1e28723077a 0x20c2f2873b0ca6 0x84112871b03fa) (w 0xfa041c0350096 0x784111873b081a 0xfe11281f503aa 0x17406283350b5d)))) (q (q (q (w 0x31630280d10012 0x2d403383d50599 0x181432780c5000e 0x740f9873b084e) (w 0x71c01f81fb009a 0x1cec31d401d844a 0x7432b81dd03d2 0x5ec186401d844a)) (q (w 0xfe1128657026a 0x7401f81bf0269 0xd429980830096 0x74180804a803b) (w 0xbe431d401d806a 0x118c242815d039e 0x70c291804901b6 0x48408c810d0a22))) (q (q (w 0x14cc01a804b044a 0x842a8403f803a 0x76299801d007e 0x49201fc2250095) (w 0x344205874b0e72 0x7ec1e280390ca6 0x78c0f4824d028a 0x136c2eb83bd0052)) (q (w 0xa602581bb007e 0x60420982c50da9 0xa409a81770c16 0x6ec01f84db0bae) (w 0x46a014c03f00fe 0x104c1f483eb0e56 0x70c09a81e905da 0xbb408c84130302))))) (q (q (q (q (w 0xfc2eb84db0052 0xd400e81bb0a9e 0xa61d38644803b 0x16ba01ac3470715) (w 0x9b421b40398706 0x561738014807f 0xe2024c21d0395 0xcac02740398006)) (q (w 0x9e2168026809b 0x14ca027c3bb0dcd 0x181c28f408388ce 0x14c415a82cc818b) (w 0xa614a802881a3 0xca206dc3dd0761 0x14ca08dc01d0576 0x4960a3812187f6))) (q (q (w 0x7428d852d055e 0x46c08c810d0096 0xbd20aec01d07e6 0x48400e417781b6) (w 0x6061fd801c8243 0x1b3c364801f02ed 0x12c11281470eb6 0x7415d81210652)) (q (w 0xf3403985168243 0x42c0e7809b022a 0x12c112871b03fa 0x89414e406f80de) (w 0x14cc010806f0096 0x1e4c32b402182ba 0x8602582250042 0x14b2037c3f30ad9)))) (q (q (q (w 0xdd403783f30852 0x18a41a280310572 0xec41e783db0caa 0x1bcc17f833d02b2) (w 0x26c01084db0372 0x89400e82bb03fa 0x1c001815d0096 0x46c092811b0242)) (q (w 0x94400e4021803a 0x60429981bb09b6 0x76010804b044a 0x14f2010c1d7071d) (w 0x62018c505013a 0x55431f401982ce 0x1be062852e8097 0x14fc2a4820b0ae9))) (q (q (w 0x4561058668818b 0x1b240b583d90335 0x1b3c3ad81470156 0x5434883928237) (w 0xbb401f83ef0d6a 0xdac11940158776 0xc8427782b6807f 0x4961f582c68243)) (q (w 0xdda012c16b0049 0x5561c5838f05aa 0xbc0acc16d08e9 0x14ba0aec23b0472) (w 0x1d5a0b6c4fd042e 0xab41be4177817e 0x1e603c85328303 0x4861dd81210cc5)))))) (q (q (q (q (q (w 0xda20c9c3f10a59 0x64c29541c38456 0x1d8424e860e8327 0x11942298463090a) (w 0x75608b84f28397 0x77628282090a89 0x129c19882bd071d 0x78623084b108ca)) (q (w 0x1a4a0f1c26d052d 0x2c400441e98086 0xa7a056c0ad03e7 0x8ac3b7416182c2) (w 0x7ee15286ac83eb 0x151209fc13f04f6 0x1adc299421d803a 0x8ce2578532844b))) (q (q (w 0x18c0a286f70269 0x1df43728126849b 0x1400e824d02b6 0x18c0a281990006) (w 0x73403b85fa849b 0x4c40318199003a 0x4c60a2821f03fa 0x7409886b7024d)) (q (w 0x1b9403181450dee 0xc002824d043e 0x1a12098c14503ea 0xcf409a41f58776) (w 0xf0c0a4876d02ce 0x7d434b81570d0a 0x4c6098815683fb 0x4c20fec1f503fa)))) (q (q (q (w 0x70c091413183ea 0xe4c1bf81c3864a 0x19fc029826f0c46 0xf0405d81fd0262) (w 0x740a4827f0d0a 0x2ee002845880a7 0x1db405d83e10b71 0x1592098c063028a)) (q (w 0x4c429983f900a6 0x4c624b86e080a7 0x2ea0a4c3470441 0x10242bb41f5815e) (w 0x3c413741fd8806 0x7c32d40f184f6 0xf7406d86f5000a 0x12c0ed8174803f))) (q (q (w 0x12e0c786e503fe 0x36e05e80e301f5 0x36a071c0f9067d 0xd3c18a406180c2) (w 0xd3c110418f842e 0x66435b812883ff 0x6609780188253 0xb3a0edc1db0b9d)) (q (w 0x93620a81990986 0xe3a128c2770d7d 0x129c25883310bea 0x19fa13fc46508c2) (w 0xbb410c429385c2 0x1b5c3b48238852b 0x74c2408457052f 0xd0418c871c853b))))) (q (q (q (q (w 0x1b5c0c38238853f 0x274282418783a6 0xad617682cc855f 0x10420e5c1cb01e5) (w 0x60c0d541c7838e 0x12ec25882eb094a 0x80c0ae4183814e 0x1d220a9c15303a6)) (q (w 0x1942cc415d8362 0x13e0dd804e856f 0x1ac215cc4b7071d 0x119a02dc00300b6) (w 0x19430b8009007a 0xaf62118488807b 0xb1e24684790ec1 0xb362b183470ad1))) (q (q (w 0xaba16ac58f0719 0x9a43ce42e1823e 0x10d40c0844084d3 0x1540cc41818846) (w 0x95a0a0c141036a 0x192421841b58416 0x1dc40f642e78416 0x28c3b041ef83de)) (q (w 0xa5e0e9829685eb 0x1e0c32181e50269 0x158a0dbc1b70362 0x143a17bc4b70716) (w 0x11e436b42f9848e 0x35606a823685ff 0x14ca0a4c20b0291 0x536042873f029a)))) (q (q (q (w 0xc3a11bc0850621 0x14bc1c482310bda 0xb4c2758177031e 0x148400480370b7a) (w 0x5c11b83330a66 0x74042873f029a 0x14cc39f8286806f 0x1854296819307ea)) (q (w 0xe8c00484cf063a 0x53604282370666 0x1440c7c3c90c4d 0x14bc0b681fe8327) (w 0x64c01b818e83ff 0x5dc290852d03fe 0xc7c059801d0a52 0xe8c004814d04d6))) (q (q (w 0xde11b8333010a 0x2cc00e814d024d 0xbc41c1414d846e 0xe8c0048337029a) (w 0xdc04282370666 0xccc1d180ca806f 0xb2a0bbc237010a 0x5dc0a6805105ca)) (q (w 0xe8c19b8009006e 0xde04282370666 0x146042867705a1 0x7416485c1024d) (w 0x49a0a6c0510166 0xb042ba4177803a 0x15242bf8201042e 0xfd40bb85050c5a))))))) (q (q (q (q (q (q (w 0x14cc059801d0136 0x14419983a3010a 0x53418f8043006e 0x18b409340378d5a) (w 0x1ab4299803702d2 0x2402880b3003a 0xb4419983a3010a 0x21419983a30196)) (q (w 0x1043a74037846e 0x14619b82368083 0x6ec20c4037806e 0x2140618017024e) (w 0x1d8410083ae8167 0x12c41c7853d0dfe 0x158c232846108a6 0x165c169809b0f36))) (q (q (w 0xdc06185270666 0x2cc2998237010a 0x5c2cb82d10bda 0x135404280370186) (w 0x2ce11b8333066e 0x190c0a583810ad1 0x118c1fc84c90aca 0xb44299804301ee)) (q (w 0xc1400482a503f6 0x32c16441278722 0x149c26a81270bda 0xdc04d80b30162) (w 0x8dc1998337010a 0x8dc04281f28163 0x1af4178830a8167 0xdc05980c30162)))) (q (q (q (w 0x1882093c237010a 0x1a8c093814b87b6 0x2cc061801705a2 0x8dc19b8085006e) (w 0x8dc19b80b10046 0x21400b80088047 0xb441f0819a8163 0x49e29d85488167)) (q (w 0xbb4059814b0a69 0x1a8c05882cf05a2 0x2c60118237066e 0xfd427b80c5024d) (w 0x14cc17782ed0e2e 0x47c19b809b0072 0xdc05880030186 0x8e11b8023010a))) (q (q (w 0x30c01180cf075d 0x21401b80b10006 0x8dc19b80b103f6 0xde03a85328047) (w 0x21411b80bd0195 0x3e416840398046 0x8e011803900a2 0xe619a83570b35)) (q (w 0x14600e80030565 0x1d6053836f0915 0x16f420982b106bd 0x8c07340858432) (w 0x2dc01e40238c9a 0x197c011403d856e 0x8b2059c67d0163 0x13e0dd804f0676))))) (q (q (q (q (w 0x1aa205ec35b0045 0xa4c1ac40c380c6 0x8c1a9859a818b 0x7dc2de40cb84f6) (w 0x9dc151826e819f 0xf0c114869a81cf 0x154c32884f481f3 0x141410081e8824f)) (q (w 0x59c088808f032e 0x99413a8726811f 0xfc42b2808f045a 0x74c0e58567018e) (w 0x18cc13e8624811f 0x52e1a4838e818f 0x14ca0a6c7410e49 0x27430441698b9e))) (q (q (w 0xb1c245409d8412 0x3943b241778412 0x1460038050831f 0x7320c9c0bb0a65) (w 0xee20cbc01d075a 0x6dc06341cd828e 0x5c05d40c78776 0x179c1fb86ee802f)) (q (w 0x7ce12785ff03d3 0x15642b484330a09 0xd04139854e83ef 0xeb409a801f067a) (w 0x12942c081f700a6 0x1bdc12d848d0922 0x2bc0cc819d0ab2 0x66c05d809b0182)))) (q (q (q (w 0x19aa00fc145002e 0x7e40e782470b5a 0x66c00f820102c6 0x51400b8199033a) (w 0xbc11d4017843a 0xa2c12c401f8472 0x2ee04d81f0805f 0x106a060c6cf0a65)) (q (w 0x76c36741f7873a 0x183c2d581b483b7 0x80409b81ec83f3 0x9040b18265032a) (w 0x11fc243860f047e 0x5bc09641ed83a6 0x166401c802282df 0x66c0ad81748073))) (q (q (w 0xd04011415b8332 0x86602c853283ff 0x1f20dec1bd0a65 0xcbc1c78289001e) (w 0x1bc401580a701a6 0x11fc25b84a90b9a 0xe3a015c1d30c8e 0xddc1a183310512)) (q (w 0x340f840d386f2 0x29c23084790356 0xdc434c814e8463 0x7c211bc01d0672) (w 0x6c4299424f83a6 0x996123868e8363 0xbdc0a582a90055 0x14f43b0847f096e)))))) (q (q (q (q (q (w 0x52e00e853c8057 0x60c07b82bf071d 0x1e543c1418383c2 0x6bc00c41e18e76) (w 0x113423941af803a 0x94c0a9413d827a 0x1aaa129c76102a7 0x19ac017848d0462)) (q (w 0x69e12381d3034e 0x19aa135c1490acd 0x125c240845704a6 0x93e053824e84a7) (w 0x14bc03782210a59 0xbac07b406f8a42 0x15a4105807484e7 0x1b3a03ac53d0a2a))) (q (q (w 0x56e0a381db02b6 0x152c2a082470c1d 0x25c04d82f2850f 0x22c0d9428b8eca) (w 0x91c0fc41b38136 0x1bfc10b868e8527 0x66a158c5690a0a 0x26c0b5849f0086)) (q (w 0x1b3c0a68009033a 0x51c0bc81f509b6 0x604072828a82f3 0xd441a684610ba6) (w 0x19a423e848d091e 0x5e428282b1042e 0x51c0ae8423048e 0xddc0c041798ad2)))) (q (q (q (w 0xc5c2e9818f0d56 0x123c05281f9051e 0x91c173847d0be6 0x82c21181150c12) (w 0x15142b481790a7a 0xa52052c3fb0a66 0x1562067c2ed019e 0x45429c418f83fe)) (q (w 0x19fa0cdc5430aae 0xe41af835700d6 0x9ec06785630562 0x160c21740398046) (w 0x103c0ce83b30cd6 0x10ba035c4230826 0x125c2c0866b0c6a 0xf9422084e509c2))) (q (q (w 0x1ae211824700d6 0x15a401c8559059a 0x4c425d41f5848e 0xb4c178868109e6) (w 0x14cc2b4856303ea 0x4c612380390ab2 0x1d9427981890345 0xd2c2828113023a)) (q (w 0x156409882ed00d6 0x91c2b480ef0072 0x2942a781790a66 0x7fc3c240398a8a) (w 0x153c12386090d1e 0xe429e820b014a 0x64401cc5450ad2 0x1641ef85da814b))))) (q (q (q (q (w 0x156208ec7190082 0x4c61a083470046 0xc4c07341798442 0x15fc0d9822081cf) (w 0x17c004814d0402 0x65a031c04300c6 0x18c2ed819902ce 0x51c2b384f3035a)) (q (w 0x6641ef83c680c7 0x10403180590bb6 0x158c1fa8533028e 0x29401c85690ace) (w 0x1d6c100843080c7 0x106c22081cf0802 0x124426385d30b02 0x108c335848d091e))) (q (q (w 0xe5427981ad048e 0xfd42998041023a 0xe403185690ace 0x63c1104041814a) (w 0x158c29e81490416 0x29401c85690ace 0x9ec06240638082 0x1e143b040c58046)) (q (w 0x96c24680c508f2 0x47629e8567035a 0x32c2ac811700e9 0x14cc08e84f300b2) (w 0x159c29e820b07ea 0x29402080630ad2 0x14ca01cc5450072 0x534004404182b6)))) (q (q (q (w 0x137c1274063828e 0x37c23c8231089a 0x74c12c802f091a 0x25604a80ec80eb) (w 0x64a052c2ab0895 0x159415883f9015e 0xbfa013c247004e 0x454173848d073e)) (q (w 0x108c2b2853d0416 0x15a401c8027048e 0xabc3b040278ac6 0x3b610682568197) (w 0x60208bc2170a09 0xbec147812301ca 0x174c2c083930862 0x123c2488375062e))) (q (q (w 0x99433485f30682 0x108c1c480ef022e 0xe5c03540e5848e 0xbb40b781f2822f) (w 0x110c1568375022e 0x19ac24785d30882 0x84c123842307fe 0xb40ac411d842a)) (q (w 0x1be40f480f5047a 0x1c4c1e5402d81de 0xe1c383809b064e 0x110427282eb012e) (w 0x10541a083e507d6 0x108c0358413022e 0x48e0ce8201048e 0xb617584570059)))))))) (q (q (q (q (q (q (q (w 0x110c15681710259 0xbb401684e50882 0xffc077811d0246 0x9c07282470846) (w 0x15a410a82130072 0x7441da8126805b 0x8ec21882fb02e6 0x120c2c0811703d2)) (q (w 0xdd4156861508c2 0xd0418b848d0922 0x99433485f301da 0x91c0728113005a) (w 0xe407785690846 0x151401c830b004e 0xb60618532804f 0x34a061c3f70a21))) (q (q (w 0x139c3c140e588a2 0x193c1f5865f018e 0x128a08bc17f0c66 0x1994137411d8d56) (w 0x49e1ae86648247 0x1d9203fc22900fd 0x54409e412d8232 0x29612480a4827b)) (q (w 0x1d8406e813d03e1 0xd54078413d83a6 0x11ac26f40f18046 0xc1c14480130552) (w 0x1724198838f0716 0xaa408e823e8027 0xd40c5813b0512 0x12c41278331071e)))) (q (q (q (w 0xc1c2428453094e 0x1724231846508c2 0xd1c0e980a70356 0x93c0a88012806b) (w 0x118422984a70962 0x29c0d5829108ca 0x10e423f401383a6 0x37406f813d0002)) (q (w 0x3c1f681f08003 0xa14220400d801a 0x81424285d30492 0x3e07b829108c6) (w 0x118c25e84c90981 0x3e0e980f7001e 0x3413f80010c79 0x29c15d80130086))) (q (q (w 0x159c1fa82cd03a6 0x61c485590296 0x107c27984390995 0x166431b8059060a) (w 0xfd429980230682 0x16f402c803a801b 0x15a2009c0230c2e 0x11ec264841b0846)) (q (w 0x1c5436c813703e2 0x9a400983df0d76 0x7ec006809b015a 0x74c2b383f50a66) (w 0x9ec019853d072a 0xe6c00e80010046 0x1c241c240018712 0xaa006c389012e))))) (q (q (q (q (w 0xd1c0888505041e 0x6ec0e585690eca 0x4e0538389003a 0x12a416782710099) (w 0x7c4279847f05e2 0xd4021818d008a 0x74c05380ef0ad2 0x740098533059a)) (q (w 0x1564000814b0712 0x2341e881c68027 0xc6c00386d100ce 0x166431b80990122) (w 0x1e13d8023003a 0x108c107821b0911 0x2b4015c5690a0a 0x1c04d800d00a2))) (q (q (w 0x8c29e834101de 0x1e0098001003a 0xc6c302808506e5 0xce01185e90c6e) (w 0x26c00681110055 0xe2400381bb0066 0x8c29e83410002 0x1dec000c01d0026)) (q (w 0x360008190800f 0x4e00e80310055 0x1d9438484d903d9 0x6ec1c480130222) (w 0xe3415f854e8027 0x7b422a84b701ea 0x1bfc08887650e12 0x40a583890026)))) (q (q (q (w 0x6003800d0376 0x1452003c1110ec9 0x158c006c0730232 0x40a580a703a6) (w 0x156406285628027 0x158a009c0010026 0x11c0ea40018002 0x108c039800f0a2a)) (q (w 0xe6c2a7856905c2 0x4c000814b03a6 0x8c406f813c8003 0x12ec25885910902) (w 0x44428280210692 0x13cc00582df0a2a 0x158c05381d30ace 0x1564053808f0372))) (q (q (w 0x9ca007c18501de 0x4e1c784bb0062 0x19fc02182d30ac6 0x1b4078834106c2) (w 0x3c011827b0162 0x740ab839b0296 0x29c039400f8002 0x74c053800c8043)) (q (w 0x3c05e85590296 0x8e2006c1910002 0x4e4212823f014a 0x93c20d818b0276) (w 0x1324229853d03a6 0x1e6c2318465090a 0x15640f1803f0342 0x2cc14d80ef003a)))))) (q (q (q (q (q (w 0x13c2998659072a 0x3418083bb003a 0x13c299400f8002 0x4006800f0ef2) (w 0xb4435986ae8003 0x3e000830a801b 0x1e00e80070061 0xc0411687270bad)) (q (w 0x6bc3b281110056 0x1e0078001000e 0x7438481110061 0x98412682d3071a) (w 0x115425b80f50086 0x6ec00e81cb03da 0x52c0038001001e 0x62b1800103ce))) (q (q (w 0xabc0a54007825a 0xdb2015c001023e 0x7c412082010316 0x74c30780cb047e) (w 0x119424284530a7a 0x47c01580f308c6 0x3c003801d0002 0xb3439b85148003)) (q (w 0x26c2e840078ad2 0x6e00d80da801f 0xbd2000c0010a4d 0xae2b48505041e) (w 0xc61a080230af1 0xce18586cd0045 0x158417b847f0055 0x194019802b8ab2)))) (q (q (q (w 0x159c38183f50a66 0xd603680f08067 0x7c4212815108e9 0x7c22183e70ec2) (w 0x92c35380a30472 0x138c28a81d30a0a 0x75c17b847f090e 0x19418580350ab2)) (q (w 0x159c38183f50a66 0x40408581070066 0x14ca019c5630002 0xcc0c8403b8c3a) (w 0x8e416982d48067 0x119c0328163049a 0xdec12585330376 0x15e427d81d307f2))) (q (q (w 0x4040838033003a 0x36405b8470807f 0x6ec02d81ed0012 0x12dc2b283f90a66) (w 0xe2a022c061003a 0x1562022c0450e06 0xcc01f8045000e 0x1462003c0010202)) (q (w 0x20412f87370186 0x40808107000e 0x79c0328128800f 0x4040838237007f) (w 0x41c019834103be 0xfa022c0070002 0x74180801b029e 0x408081070066))))) (q (q (q (q (w 0xe840f84007800e 0x159428280a3088a 0xbdc258847f094a 0x15640e987030716) (w 0x4040838045000e 0xf2003c2610002 0xc14071403d8376 0xe541ed841f0c2e)) (q (w 0x12c4263803d0da2 0xc400d87030716 0x404083801d04f6 0x41c0e9802b0736) (w 0x408080070e06 0x78409a401b8066 0x9442d88263037e 0x2cc32c83db079e))) (q (q (w 0x6c1dd804f04ea 0xcc0038107003a 0xaf4282401b8002 0x1dcc25a85810ad2) (w 0x400d810b020e 0x144412584428057 0x12cc1fd84210ba6 0xb4c131838d0e76)) (q (w 0x1c0c1e7864f0b62 0x13c13a85330cb2 0x1c00d802b0776 0xcc00e80010202) (w 0x1b5c0fb8430800f 0x158a00dc1d30846 0x5ac2994007800e 0xc60b385328057)))) (q (q (q (w 0x14ca019c1450a65 0x51c299403d832a 0x11602a8532807f 0x14ca023c05f0a65) (w 0x18ac299404d80ca 0x14632a8532809f 0x14ca02ac5d90a65 0x61436940598486)) (q (w 0x17e0c2853680b7 0x14ca030c6cb0a65 0x11c429940658e7e 0x1b635c853280cf) (w 0x14ca039c5db0a65 0x183429940818dfa 0x2363b68532810b 0x14ca047c2810a65))) (q (q (w 0x6140e440918bde 0x2662028532812f 0x14ca052c11b0a65 0x1c342994025804a) (w 0x12e0258532816f 0x14ca061c13f0a65 0x57429940cb853a 0x37614b853281b7)) (q (w 0x14ca06fc1b70a65 0x50429940e3856e 0x3c60fd853281df 0x14ca00cc0190a65) (w 0x73429940c7818e 0x3d60ed853281e7 0x14ca00bc0170a65 0x18c299407f80fe))))))) (q (q (q (q (q (q (w 0x406341853280c7 0x14f2006c00d0a65 0x2003c01d000e 0x149a000c007021a) (w 0x17f2003c001004e 0x364033401d81fa 0x42e0008544820f 0x131c2c0801b0ac9)) (q (w 0x454246849108f2 0x6e2b4810b0416 0x26c241815f00cd 0x91c3348609091a) (w 0x11c015800c8137 0x1e4209400d854a 0x1e61f582e30546 0xb600480ad0059))) (q (q (w 0xb2056c09d0a09 0x2b4085402d8bc2 0x49c137802d0a4e 0x3400d830b00f2) (w 0x109c14c400d83d6 0x14141b5843d087e 0x660d88018805b 0xb61b5802d0245)) (q (w 0x27430482010a0a 0x64053c527014e 0x1e400685590a8a 0x6c18581eb0002) (w 0xb40ee400d8ed6 0x151404d82010412 0x403c8019005b 0x3400d830b03d6)))) (q (q (q (w 0x1822006c2610ed6 0x191a00cc2090146 0x14a200dc2570b8a 0xeac071406f80de) (w 0xd04078806f00c2 0x15a2030c02304f6 0x15142ac856304d6 0xe40f580610002)) (q (w 0x1860c88001001a 0x18400680c50321 0x3401c852680df 0x28c0bb40398002) (w 0x40c08485050a2a 0x401c80a38a8a 0x186037855900c2 0x1c3c0b1819d04a9))) (q (q (w 0x4ac0b2406f8542 0x1134239847703de 0x125425b8772815b 0x3f410581150136) (w 0x7c03e841c81c7 0x28424184c7055a 0x123407685f306a2 0x91c14982650c12)) (q (w 0x38c28381150846 0x82c0e980ff01fa 0x4403d80ac80fb 0x120c36b8761003e) (w 0x6d40fc848d08f2 0x82c03e82f90143 0x74c000800d0736 0x143203ec10b0072))))) (q (q (q (q (w 0x3f40aa80710192 0x13e4227804305b2 0x6740de807b00de 0x7c14381370022) (w 0x116c25b86d701ba 0x124c24a84790906 0x19a43048557091a 0x91c0e981eb0136)) (q (w 0x6f43824011803a 0x120c25b80dd071a 0x155c246849508f2 0x54a00ec09b0cd2) (w 0x7e2da838d0b1e 0xec03680e704cd 0xb6416e855707fa 0x13e400f82d305b6))) (q (q (w 0x161c00e85fd020a 0x15bc008851d048a 0x341cd810b00fa 0xe403083ff0002) (w 0x151410580a08023 0x74c006839b05f2 0x401c80110206 0x67412e40118ad2)) (q (w 0x168a00ec4970196 0x125c2408457030e 0x62c2cf401f848e 0x91c23c84830472) (w 0x7ac000819b091a 0xd04132403987f6 0x1072030c20b0046 0x182400f832d099a)))) (q (q (q (w 0xe4030855904ca 0x440e9800d0416 0x1d2008c10b0ad2 0x107c069830903fa) (w 0x12ac25d84cd034e 0x6c1298203040e 0x15642b385270f0a 0x7e12381d303d6)) (q (w 0x15142b183950736 0x941d483e28073 0xac04282a501e2 0x4d41b5877e804b) (w 0x1514030c0190a0a 0x198413780110002 0x2c42ac83db0122 0x9ba037c00d0022))) (q (q (w 0x1514048866100c2 0x18605885590072 0x8e414f82f7090d 0xbf438781630052) (w 0x3fc03b82f90e12 0x9dc181810501de 0x184027804d0076 0x7ac00880b10ab2)) (q (w 0x3403781d30002 0xb4c00940298322 0x158c1a083610086 0x7ac01180350b7a) (w 0x3a2009c011001a 0x159c2b1801f034e 0x4d40ec801f8ab2 0x4c01c85450122)))))) (q (q (q (q (w 0x341cd80010a4e 0x8e01482a30022 0x77401780a9020d 0x13cc04d8247035a) (w 0x9400485670a8a 0x4011804d01a2 0xa8c080805904da 0xa340c8800d0052)) (q (w 0x405385448047 0x44059855903c6 0x4016800d0046 0x8c00880b303c6) (w 0x43c0634025801a 0x15643c281828053 0x1414014834106c2 0x153c005809d0a2a))) (q (q (w 0x74c0f585270ac6 0x4400680230216 0x7425d400b804a 0xd041b0838f03ba) (w 0x3fc08b80c705a6 0x156400c82a6803b 0x91c1db8709003a 0x400585450ac6)) (q (w 0x940088023001a 0x8d411781348017 0x141200ec36b0f06 0x156400e85450032) (w 0x8c00080b303c6 0x2c3bc800d0022 0xb1400985268017 0xd4058867f009a)))) (w 0x4e008800d04f6 0x74c00d8203003d 0xe6c29382470ab2 0x4e00680130216))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193),(3,2031774),(5,15033794615),(6,1884215),(7,5571353607808490274886),(8,2031671),(9,8855446075507172892718),(10,1121528813870391503),(11,12282028078),(12,47833118335001),(16,391843407506694173),(19,16644571167),(21,11476754478),(23,292766964819296282),(24,11611234350),(25,100616522227758),(27,932345738851180590),(30,96768433111086),(31,127005875298350),(32,1040432129304018990),(34,87420906364974),(35,113809051181102),(36,100617461899411),(37,453139555655469755976649883694),(38,113810124955694),(40,91270136553518),(41,136903090692231),(42,1085494517078237230),(45,8486326515111373619247),(46,114363102126219),(47,8486326530504804843567),(49,8523224524999825080366),(50,113809252540462),(51,932332544376094766),(52,172634801668146),(53,1085481867526471745),(54,936862535235395630),(57,1040432130646196270),(60,1085493967926698030),(63,136901479964718),(64,576949579437753851419110195246),(65,932341891298746414),(68,1117019163707097185),(69,116010759012502),(70,932338592495231022),(71,1085468126920122414),(72,1121523315976249390),(74,66498779238543056822280332),(75,7084346955458032042031),(76,1085466477518241838),(81,1013415479945650231),(82,69823103863554297612517422),(89,1121528813870309583),(91,132503232192558),(93,1396198901304148006),(94,1121523315909517519),(96,1040432681274490926),(97,8523368657784717492270),(98,127008694264015),(102,127007620407462),(103,1085494518890553551),(106,8006751720835441393832),(109,132502762340398),(111,9187564043225642967086),(114,7140254960792141801231688753545238),(117,569520428044771573778397487238),(121,9187564043223428407342),(122,1040432131384459310),(124,1121523313090658473),(133,64),(144,1121528813870358728),(146,1121528812326723753),(147,136905372655817),(152,1040445321497026649),(161,74961665925842512922214550),(176,128102769434758),(180,1040432131183132718),(182,9150296712868308394014),(186,98967926169768),(188,69823103579789034422542392),(189,1121528813870096557),(191,1121528813870252205),(200,1966286),(207,2398346971400487747601),(216,132503030833198),(225,5050877131127955068161976721178768),(226,132503232192657),(240,5050916748231932676825507436077208),(264,175926222954521),(268,113809185431598),(270,1499200),(273,1121523862846480534),(274,1085458779393343534),(281,932345739991900206),(304,1884366),(316,16711819465),(318,1008923428546789520),(326,1966127),(336,93469629595694),(344,1116976276981686332),(346,1085491219147604110),(348,235851754438736),(353,8302003220902328230038),(363,83568722436119),(372,1121528814205788361),(380,12886179901),(389,1966310),(413,1121528813869990061),(434,9187564043225039036569),(437,136903761952921),(447,1013428677374443677),(460,972895731307700371),(466,75264229494205337832972438),(475,9187564043217656315969),(503,1121530463808970977),(515,1080987616298270744),(548,8486466158039661658246),(560,3383583),(572,3383607),(574,4464634531777360658488),(577,3383611),(591,2398346971950243561486),(595,3449175),(641,1085495067438088337),(703,2398328957551734079502),(718,968374535870169230),(728,1121528814205984944),(735,716152614698401870),(764,10671562780),(770,132505379938511),(778,1085491220020134095),(780,1085494518957400233),(784,1040455773166624934),(785,136904298930380),(786,136904768684244),(814,127005875232903),(815,136903762043084),(818,136905372664009),(819,1121530462130856089),(820,21475369016),(821,21475369008),(825,1121515068766748853),(845,136904768422068),(858,1121528813937500377),(874,129757808771242),(876,1044962121573064870),(880,175926222905361),(900,15033663581),(903,96768164479022),(923,66526963761181),(925,1121530463808970936),(945,136901614297260),(949,1884207),(956,1687599),(961,1121528813870317752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2394416,get4 s2394416 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2394416 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x36423c80bb00cd 0x4dc335802f091a 0x20c1508247033a 0x42c0e98013009a) (w 0x4e146800b0062 0xedc28280950e11 0x6401780d90ac6 0x1564090810b048e)) (q (w 0x9e4302819d02fa 0x5fc19d817b0166 0x2c00680110026 0x1cea00dc1910027) (w 0x9f4312842b01aa 0xeec0bf833b0382 0x7ac00080130036 0x4bc099800d0022))) (q (q (w 0x44c28a400b8016 0x6429380210a0a 0x2c05e85590216 0x28c0e9800d0022) (w 0x2c05e85590002 0x644009c00d0022 0x4d41e780908033 0x79406f833b0b62)) (q (w 0x2c35a83ef0f06 0x3400880190776 0x232005c0130ef2 0x1401982330096) (w 0x2bc05240038006 0x5e4100816d0182 0x14b429785210a52 0x4013800b0a3e)))) (q (q (q (w 0x2c29e40058616 0x4601b8040801b 0xc2c002804d001a 0x5d410f8062800b) (w 0x1fc039870f0056 0x2e41d24013807e 0x30c31080090db2 0x15fa00cc03f00a6)) (q (w 0xc401e819d05ae 0x10c10e803f026a 0x87c00c85590a4e 0x11c03182010456) (w 0x3403f80530026 0x4a00cc0050616 0x64026800d00a6 0x3da002c0050616))) (q (q (w 0x1184293801985ae 0x8041158669091a 0x4c021804700c6 0x156400b821d000e) (w 0xc2c0068005018a 0x460268010800b 0x16006830b000a 0x49c32f867304dd)) (q (w 0x197c1cc826e8027 0xc8c137401b824e 0x204174843b087e 0x4c22483e107aa) (w 0x1e40298099043e 0x1400d80648027 0x24c06b401d801a 0x2ac34d842b02c2))))) (q (q (q (q (w 0x8ac1b586670092 0x6a40d280e4803f 0x12c424f82110716 0x27c1a484a7091a) (w 0x64282846508c2 0x242798247003e 0x156429380530a8a 0x10c03c8001003a)) (q (w 0x1fc00980470432 0x158c002800d000e 0xdfc0e1826e8033 0xbb431186650c2a) (w 0x1fc00982190032 0x14000800700f2 0x2242b14019801a 0x6401b8003001a))) (q (q (w 0xb0c0754003801a 0x5c15a806d0546 0xdc033800305da 0x64026800d000a) (w 0xc03f80128007 0x340028019009a 0x3400880068007 0x6c419d40118006)) (q (w 0x4e079807f026a 0x3400180050022 0x17c043805a8007 0xa002c0bf0b3a) (w 0xa3400140118ed6 0x1cdc2fc82b0802f 0x440988007048e 0x662b485630216)))) (q (q (q (w 0x91c10b834b08f9 0x42c1fa8423080e 0x6400180c50ab2 0x1aa00ec0070022) (w 0x4242a285050696 0x7417680cf0ab2 0x4400c80070002 0x9dc16740198ad2)) (q (w 0x1d8c24f81e10086 0x140c0bf819d038a 0x27c0cf84f305e2 0xd942a282470a0a) (w 0x4405985590776 0x6400680170006 0x4200ec5270002 0x5c00e8019002a))) (q (q (w 0x104c04b86d4803b 0xa8c1f582e3024a 0x1402d80570036 0xc00080b3017e) (w 0x1600c801d00a6 0xb4c07d8271001d 0xa9402e80e105a2 0x3e15d85bf0012)) (q (w 0x5fc24a82d30571 0x13cc07c81350dc2 0x3c05a80ff0446 0xedc38485050692) (w 0x42c00883bb06ca 0x142ac80530006 0x6400b800d003a 0x6400880150ac6)))))) (q (q (q (w 0x160c88003802e 0x14f2007c00304c1 0x46002800b0026 0x3c00380030ef2) (w 0x89401f853c800f 0x1c002800b008a 0x3340a182828017 0x18641e9841704fa)) (q (w 0x23c02a83bf044e 0x3d40458135016e 0x1440318009016a 0x1974002800301b6) (w 0x2c006803f000e 0xc3bc400b801e 0x1a005c00b0027 0x23a005c00b0206))) (q (w 0x4d40e7848300d2 0x95c07a8169091a 0x18c0048201016a 0x406d805105f2) (w 0x42c007803f0cba 0x140058007001a 0x982000c0030ef2 0x4c00080030022))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h45 h55 h59 h62 h80 h117 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u29 := (R (R (R Z4055 u45 45) u93 93) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u57 := (R (R (R Z4130 u45 45) u109 109) u121 121)
  have good : Claims4 f s2394416 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1394,(R u55 Z2860 55),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z443 65),Z1792,Z3579,(R u65 Z443 65)⟩,⟨(R u80 Z806 80),Z2062,Z3928,(R u80 Z806 80)⟩,⟨(R u82 Z1120 82),Z2370,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1425,Z2965,(R u65 Z130 65)⟩,⟨Z520,Z1850,Z3639,Z520⟩,⟨(R u80 Z823 80),(R u98 Z2154 98),Z3966,(R u80 Z823 80)⟩,⟨Z1191,(R u55 Z2613 55),Z1191,Z1191⟩⟩,⟨⟨Z277,Z1500,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z277⟩,⟨Z558,(R u55 Z1977 55),Z3813,Z558⟩,⟨Z950,Z2223,Z4048,Z950⟩,⟨Z1224,Z2681,Z1224,Z1224⟩⟩,⟨⟨Z344,(R u80 Z1646 80),Z3460,Z344⟩,⟨Z646,Z2039,Z3876,Z646⟩,⟨(R u82 Z1012 82),Z2259,Z4122,(R u82 Z1012 82)⟩,⟨(R u82 Z1323 82),(R u125 (R u117 Z2746 117) 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1400,(R u55 Z2869 55),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z450 65),(R u34 Z1800 34),Z3596,(R u65 Z450 65)⟩,⟨(R u80 Z810 80),(R u57 Z2080 57),Z3934,(R u80 Z810 80)⟩,⟨(R u55 Z1133 55),Z2435,(R u55 Z1133 55),(R u55 Z1133 55)⟩⟩,⟨⟨(R u1 Z195 1),Z1429,(R (R (R Z3013 u114 114) u121 121) u126 126),(R u1 Z195 1)⟩,⟨Z539,(R u34 Z1916 34),Z3722,Z539⟩,⟨(R u80 Z829 80),Z2166,Z3972,(R u80 Z829 80)⟩,⟨Z1199,Z2636,Z1199,Z1199⟩⟩,⟨⟨Z310,(R u62 (R u29 Z1509 29) 62),Z3318,Z310⟩,⟨Z574,(R (R Z2005 u111 111) u119 119),Z3835,Z574⟩,⟨Z963,Z2230,Z4075,Z963⟩,⟨Z1229,(R Z2696 u114 114),Z1229,Z1229⟩⟩,⟨⟨Z348,(R u98 Z1735 98),Z3467,Z348⟩,⟨(R Z695 u16 16),Z2043,Z3896,(R Z695 u16 16)⟩,⟨(R u117 Z1059 117),Z2268,(R (R Z4131 u45 45) u109 109),(R u117 Z1059 117)⟩,⟨(R u82 Z1332 82),(R (R Z2776 u50 50) u53 53),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1406,(R (R Z2907 u119 119) u128 128),(R u1 Z102 1)⟩,⟨Z486,(R u98 Z1826 98),Z3616,Z486⟩,⟨(R u80 Z815 80),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3949,(R u80 Z815 80)⟩,⟨Z1158,(R u80 Z2479 80),Z1158,Z1158⟩⟩,⟨⟨(R u65 Z221 65),Z1438,(R (R Z3093 u59 59) u64 64),(R u65 Z221 65)⟩,⟨Z547,(R u98 Z1937 98),Z3758,Z547⟩,⟨(R u82 Z907 82),(R (R Z2195 u47 47) u59 59),Z4019,(R u82 Z907 82)⟩,⟨Z1212,(R (R Z2646 u119 119) u123 123),Z1212,Z1212⟩⟩,⟨⟨Z330,(R (R Z1551 u93 93) u126 126),Z3328,Z330⟩,⟨(R u80 Z598 80),(R (R Z2010 u111 111) u119 119),Z3858,(R u80 Z598 80)⟩,⟨(R u18 Z972 18),Z2243,Z4105,(R u18 Z972 18)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R u117 Z2732 117),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨(R Z378 u16 16),Z1746,Z3496,(R Z378 u16 16)⟩,⟨Z735,Z2047,Z3906,Z735⟩,⟨(R u18 Z1089 18),Z2274,Z4154,(R u18 Z1089 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u63 (R u55 Z2811 55) 63),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1414,(R (R (R u57 Z2933 57) u59 59) u61 61),(R u65 Z126 65)⟩,⟨(R Z509 u66 66),(R u98 Z1837 98),Z3620,(R Z509 u66 66)⟩,⟨(R u80 Z819 80),(R u34 Z2137 34),Z3955,(R u80 Z819 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z3118 u123 123) u128 128),(R u65 Z237 65)⟩,⟨Z554,Z1955,Z3763,Z554⟩,⟨Z922,(R (R Z2217 u111 111) u123 123),Z4038,Z922⟩,⟨Z1216,(R Z2670 u50 50),Z1216,Z1216⟩⟩,⟨⟨Z336,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3385,Z336⟩,⟨Z618,Z2020,Z3868,Z618⟩,⟨(R u82 Z1000 82),Z2254,(R (R Z4114 u45 45) u109 109),(R u82 Z1000 82)⟩,⟨Z1288,(R u117 Z2736 117),Z1288,Z1288⟩⟩,⟨⟨(R u1 Z408 1),Z1780,Z3572,(R u1 Z408 1)⟩,⟨(R u80 Z755 80),Z2056,Z3916,(R u80 Z755 80)⟩,⟨(R u82 Z1109 82),(R u62 Z2343 62),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 (R u55 Z2824 55) 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1395,(R u55 Z2863 55),(R u65 Z24 65)⟩,⟨(R u65 Z446 65),(R Z1794 u97 97),Z3589,(R u65 Z446 65)⟩,⟨(R u80 Z807 80),Z2063,Z3929,(R u80 Z807 80)⟩,⟨Z1126,(R (R Z2378 u109 109) u126 126),Z1126,Z1126⟩⟩,⟨⟨Z158,Z1426,(R u62 (R u57 Z2966 57) 62),Z158⟩,⟨Z522,(R u117 Z1881 117),Z3641,Z522⟩,⟨(R u80 Z824 80),(R u98 Z2157 98),Z3969,(R u80 Z824 80)⟩,⟨Z1192,Z2623,Z1192,Z1192⟩⟩,⟨⟨Z300,(R u29 Z1501 29),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z300⟩,⟨Z559,Z1985,Z3820,Z559⟩,⟨Z952,Z2224,Z4067,Z952⟩,⟨Z1226,Z2682,Z1226,Z1226⟩⟩,⟨⟨Z345,(R u80 Z1649 80),Z3462,Z345⟩,⟨(R (R Z669 u93 93) u109 109),Z2040,Z3878,(R (R Z669 u93 93) u109 109)⟩,⟨Z1023,Z2261,(R (R Z4124 u45 45) u109 109),Z1023⟩,⟨(R u82 Z1325 82),(R (R u117 Z2749 117) u119 119),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1401,Z2901,(R u1 Z99 1)⟩,⟨(R u65 Z452 65),(R u34 Z1810 34),Z3613,(R u65 Z452 65)⟩,⟨(R u80 Z811 80),Z2094,Z3936,(R u80 Z811 80)⟩,⟨(R u55 Z1142 55),(R (R (R Z2458 u16 16) u47 47) u64 64),(R u55 Z1142 55),(R u55 Z1142 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1430,(R (R (R Z3016 u114 114) u121 121) u126 126),(R u1 Z205 1)⟩,⟨Z541,(R u34 Z1918 34),Z3724,Z541⟩,⟨(R u18 Z890 18),Z2170,Z3975,(R u18 Z890 18)⟩,⟨Z1200,(R (R Z2641 u119 119) u123 123),Z1200,Z1200⟩⟩,⟨⟨Z320,(R u62 (R u29 Z1510 29) 62),Z3321,Z320⟩,⟨(R Z588 u16 16),(R Z2006 u111 111),Z3840,(R Z588 u16 16)⟩,⟨(R Z964 u81 81),Z2233,Z4077,(R Z964 u81 81)⟩,⟨Z1231,(R Z2697 u114 114),Z1231,Z1231⟩⟩,⟨⟨Z350,(R u98 Z1736 98),Z3488,Z350⟩,⟨(R u80 Z701 80),Z2044,Z3897,(R u80 Z701 80)⟩,⟨(R u117 Z1065 117),Z2269,Z4135,(R u117 Z1065 117)⟩,⟨Z1341,(R u117 Z2782 117),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1407,(R (R Z2909 u119 119) u128 128),(R u1 Z104 1)⟩,⟨Z489,(R u98 Z1827 98),Z3617,Z489⟩,⟨(R u80 Z816 80),Z2117,Z3950,(R u80 Z816 80)⟩,⟨Z1161,(R (R Z2482 u111 111) u128 128),Z1161,Z1161⟩⟩,⟨⟨(R u65 Z231 65),Z1439,(R (R Z3094 u59 59) u64 64),(R u65 Z231 65)⟩,⟨Z548,(R u98 Z1942 98),Z3759,Z548⟩,⟨(R u82 Z910 82),Z2200,(R (R Z4024 u45 45) u109 109),(R u82 Z910 82)⟩,⟨Z1213,Z2647,Z1213,Z1213⟩⟩,⟨⟨Z333,Z1617,Z3333,Z333⟩,⟨(R u80 Z608 80),Z2011,Z3860,(R u80 Z608 80)⟩,⟨(R u18 Z981 18),Z2250,Z4108,(R u18 Z981 18)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u117 Z2733 117),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u80 Z384 80),Z1763,Z3505,(R u80 Z384 80)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2051,(R (R Z3908 u45 45) u109 109),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1094 18),Z2275,Z4156,(R u18 Z1094 18)⟩,⟨Z1375,(R u63 (R u55 Z2814 55) 63),Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1421,(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z127 65)⟩,⟨Z512,(R u98 Z1838 98),Z3632,Z512⟩,⟨(R u80 Z820 80),(R u98 Z2145 98),Z3957,(R u80 Z820 80)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2594,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z3119 u123 123) u128 128),(R u65 Z238 65)⟩,⟨Z555,Z1958,Z3764,Z555⟩,⟨Z934,(R (R Z2219 u111 111) u123 123),Z4039,Z934⟩,⟨Z1217,Z2678,Z1217,Z1217⟩⟩,⟨⟨Z340,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3395,Z340⟩,⟨(R u29 Z621 29),Z2026,Z3873,(R u29 Z621 29)⟩,⟨(R u82 Z1007 82),Z2255,Z4115,(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),(R u125 (R u117 Z2743 117) 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1789,Z3574,(R u1 Z417 1)⟩,⟨(R (R Z776 u95 95) u111 111),Z2057,Z3918,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R u62 Z2345 62),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 (R u55 Z2826 55) 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1398,(R u55 Z2865 55),(R u65 Z25 65)⟩,⟨(R u65 Z447 65),(R Z1795 u97 97),Z3591,(R u65 Z447 65)⟩,⟨(R u80 Z808 80),Z2064,(R (R Z3930 u45 45) u109 109),(R u80 Z808 80)⟩,⟨Z1129,(R (R Z2379 u109 109) u126 126),Z1129,Z1129⟩⟩,⟨⟨(R Z188 u66 66),Z1427,(R u62 (R u57 Z2972 57) 62),(R Z188 u66 66)⟩,⟨Z529,(R u117 Z1894 117),Z3716,Z529⟩,⟨(R u80 Z825 80),(R u98 Z2160 98),Z3970,(R u80 Z825 80)⟩,⟨Z1196,Z2624,Z1196,Z1196⟩⟩,⟨⟨Z308,(R u29 Z1503 29),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z308⟩,⟨Z560,Z1988,Z3830,Z560⟩,⟨Z960,Z2228,(R (R Z4069 u45 45) u109 109),Z960⟩,⟨Z1227,Z2690,Z1227,Z1227⟩⟩,⟨⟨Z346,(R (R Z1654 u95 95) u128 128),Z3463,Z346⟩,⟨Z671,Z2041,Z3879,Z671⟩,⟨(R (R Z1046 u17 17) u53 53),Z2265,(R (R Z4127 u45 45) u109 109),(R (R Z1046 u17 17) u53 53)⟩,⟨(R u82 Z1329 82),Z2753,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1403,Z2904,(R u1 Z100 1)⟩,⟨Z455,(R u34 Z1811 34),Z3614,Z455⟩,⟨(R u80 Z813 80),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3938,(R u80 Z813 80)⟩,⟨(R u55 Z1148 55),(R (R (R Z2459 u16 16) u47 47) u64 64),(R u55 Z1148 55),(R u55 Z1148 55)⟩⟩,⟨⟨(R u1 Z206 1),Z1433,Z3071,(R u1 Z206 1)⟩,⟨Z542,(R u34 Z1922 34),Z3745,Z542⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2174,Z3977,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1202,(R (R Z2642 u119 119) u123 123),Z1202,Z1202⟩⟩,⟨⟨Z323,Z1538,Z3325,Z323⟩,⟨(R Z590 u16 16),(R (R Z2008 u111 111) u119 119),Z3841,(R Z590 u16 16)⟩,⟨(R Z966 u81 81),Z2239,Z4103,(R Z966 u81 81)⟩,⟨Z1234,(R Z2699 u114 114),Z1234,Z1234⟩⟩,⟨⟨Z351,(R u98 Z1739 98),Z3491,Z351⟩,⟨Z722,Z2045,Z3900,Z722⟩,⟨(R u18 Z1077 18),Z2271,Z4137,(R u18 Z1077 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u117 Z2783 117),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1412,(R (R Z2910 u119 119) u128 128),(R u65 Z115 65)⟩,⟨Z498,(R u98 Z1828 98),Z3618,Z498⟩,⟨(R u80 Z817 80),(R u34 Z2122 34),(R (R Z3951 u45 45) u109 109),(R u80 Z817 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2488,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1440,(R (R Z3096 u59 59) u64 64),(R u65 Z232 65)⟩,⟨Z550,(R u98 Z1943 98),Z3760,Z550⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2205,Z4028,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1214,Z2655,Z1214,Z1214⟩⟩,⟨⟨Z334,(R (R Z1628 u31 31) u64 64),Z3337,Z334⟩,⟨(R u80 Z610 80),Z2016,Z3861,(R u80 Z610 80)⟩,⟨(R u82 Z997 82),Z2252,Z4110,(R u82 Z997 82)⟩,⟨Z1264,(R u125 (R u117 Z2734 117) 125),Z1264,Z1264⟩⟩,⟨⟨(R u80 Z387 80),Z1777,Z3521,(R u80 Z387 80)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z2053,Z3912,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1103 82),Z2329,Z4163,(R u82 Z1103 82)⟩,⟨Z1381,(R u63 (R u55 Z2815 55) 63),Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1423,(R (R (R u57 Z2935 57) u59 59) u61 61),(R u65 Z128 65)⟩,⟨Z518,(R u98 Z1839 98),Z3633,Z518⟩,⟨(R u80 Z821 80),(R u98 Z2148 98),Z3959,(R u80 Z821 80)⟩,⟨Z1182,Z2598,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z3120 u123 123) u128 128),(R u65 Z239 65)⟩,⟨Z556,(R u55 Z1964 55),Z3774,Z556⟩,⟨(R Z940 u17 17),(R (R Z2221 u111 111) u123 123),(R (R Z4040 u45 45) u109 109),(R Z940 u17 17)⟩,⟨Z1218,Z2679,Z1218,Z1218⟩⟩,⟨⟨Z341,(R (R Z1632 u16 16) u64 64),Z3434,Z341⟩,⟨(R u29 Z630 29),Z2029,Z3874,(R u29 Z630 29)⟩,⟨(R u82 Z1009 82),Z2257,Z4118,(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),(R u125 (R u117 Z2744 117) 125),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1790,Z3575,(R u1 Z424 1)⟩,⟨(R u80 Z804 80),Z2059,Z3919,(R u80 Z804 80)⟩,⟨(R u82 Z1114 82),(R Z2351 u45 45),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u55 (R Z2829 u53 53) 55),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1399,(R u55 Z2866 55),(R u65 Z28 65)⟩,⟨(R u65 Z449 65),(R Z1796 u97 97),Z3595,(R u65 Z449 65)⟩,⟨(R u80 Z809 80),(R u57 Z2067 57),Z3931,(R u80 Z809 80)⟩,⟨Z1130,(R (R Z2380 u109 109) u126 126),Z1130,Z1130⟩⟩,⟨⟨(R Z190 u66 66),Z1428,Z3007,(R Z190 u66 66)⟩,⟨Z531,(R (R Z1900 u97 97) u109 109),Z3719,Z531⟩,⟨(R u80 Z828 80),(R u98 Z2161 98),(R (R Z3971 u45 45) u109 109),(R u80 Z828 80)⟩,⟨Z1197,Z2630,Z1197,Z1197⟩⟩,⟨⟨Z309,(R u62 (R u29 Z1504 29) 62),Z3317,Z309⟩,⟨Z565,Z1991,Z3833,Z565⟩,⟨Z961,Z2229,Z4073,Z961⟩,⟨Z1228,Z2691,Z1228,Z1228⟩⟩,⟨⟨Z347,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3465,Z347⟩,⟨(R Z694 u16 16),Z2042,Z3881,(R Z694 u16 16)⟩,⟨(R u117 Z1053 117),Z2266,(R (R Z4129 u45 45) u109 109),(R u117 Z1053 117)⟩,⟨(R u82 Z1331 82),(R u62 Z2768 62),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1404,(R (R Z2906 u119 119) u128 128),(R u1 Z101 1)⟩,⟨Z459,(R u34 Z1813 34),Z3615,Z459⟩,⟨(R u80 Z814 80),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3946,(R u80 Z814 80)⟩,⟨Z1156,(R (R (R Z2460 u16 16) u47 47) u64 64),Z1156,Z1156⟩⟩,⟨⟨(R u1 Z211 1),Z1436,(R (R Z3092 u59 59) u64 64),(R u1 Z211 1)⟩,⟨Z546,(R u98 Z1932 98),Z3756,Z546⟩,⟨(R u82 Z906 82),(R (R Z2193 u47 47) u59 59),Z3979,(R u82 Z906 82)⟩,⟨Z1210,(R (R Z2645 u119 119) u123 123),Z1210,Z1210⟩⟩,⟨⟨Z329,Z1540,Z3327,Z329⟩,⟨(R u80 Z597 80),(R (R Z2009 u111 111) u119 119),Z3854,(R u80 Z597 80)⟩,⟨(R Z967 u81 81),Z2242,(R (R Z4104 u45 45) u109 109),(R Z967 u81 81)⟩,⟨Z1235,(R u125 (R u117 Z2731 117) 125),Z1235,Z1235⟩⟩,⟨⟨Z353,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3495,Z353⟩,⟨Z724,Z2046,Z3903,Z724⟩,⟨(R u18 Z1083 18),Z2272,Z4139,(R u18 Z1083 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2795,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1413,(R Z2911 u128 128),(R u65 Z125 65)⟩,⟨Z501,(R u98 Z1836 98),Z3619,Z501⟩,⟨(R u80 Z818 80),(R u34 Z2128 34),Z3952,(R u80 Z818 80)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1441,Z3117,(R u65 Z233 65)⟩,⟨Z551,(R u98 Z1948 98),Z3762,Z551⟩,⟨Z917,Z2211,Z4030,Z917⟩,⟨Z1215,Z2656,Z1215,Z1215⟩⟩,⟨⟨Z335,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3339,Z335⟩,⟨Z615,Z2019,Z3866,Z615⟩,⟨(R u82 Z998 82),Z2253,Z4112,(R u82 Z998 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R u125 (R u117 Z2735 117) 125),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨(R u80 Z399 80),Z1778,Z3524,(R u80 Z399 80)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2054,Z3914,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1107 82),(R u62 Z2341 62),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1388 u95 95),(R u63 (R u55 Z2823 55) 63),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1424,(R (R (R u57 Z2938 57) u59 59) u61 61),(R u65 Z129 65)⟩,⟨Z519,(R u98 Z1841 98),Z3635,Z519⟩,⟨(R u80 Z822 80),(R u98 Z2151 98),Z3964,(R u80 Z822 80)⟩,⟨Z1190,(R u55 Z2601 55),Z1190,Z1190⟩⟩,⟨⟨Z276,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z3122 u123 123) u128 128),Z276⟩,⟨Z557,(R u55 Z1968 55),Z3799,Z557⟩,⟨Z948,(R (R Z2222 u111 111) u123 123),Z4046,Z948⟩,⟨Z1223,Z2680,Z1223,Z1223⟩⟩,⟨⟨Z342,(R u80 Z1644 80),Z3456,Z342⟩,⟨(R u29 Z632 29),Z2031,Z3875,(R u29 Z632 29)⟩,⟨(R u82 Z1011 82),Z2258,Z4120,(R u82 Z1011 82)⟩,⟨(R u82 Z1322 82),(R u117 Z2745 117),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1791,Z3578,(R u65 Z440 65)⟩,⟨(R u80 Z805 80),Z2061,Z3923,(R u80 Z805 80)⟩,⟨(R u82 Z1115 82),Z2368,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2859,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
