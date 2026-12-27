import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2525208 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 35737416572945) (lf 15101272217) (lf 3539321)) (node (lf 117108525703317) (lf 106115288719529) (lf 133056612303075) (lf 133051511095326)) (node (lf 1288047087694594062) (lf 869298094524989600) (lf 1666395090623021106) (lf 15369617486)) (node (lf 100067236446375) (lf 936862535504150670) (lf 3408159) (lf 100067236446375))) (node (node (lf 1400987) (lf 133602945179827) (lf 120960977551514) (lf 119856431841296)) (node (lf 101715094462613) (lf 1414162721943142426) (lf 127558852591782) (lf 123156980039726)) (node (lf 53328528793625) (lf 7047094345) (lf 139104664576213) (lf 128657893703776)) (node (lf 15637749897) (lf 123709085573265) (lf 3506487) (lf 15637749897))) (node (node (lf 43433863553039) (lf 16443187381) (lf 121510733455517) (lf 123155503644696)) (node (lf 1269787) (lf 106115557187765) (lf 129207784521898) (lf 12214730806)) (node (lf 106113677910173) (lf 129206509478091) (lf 1711436585663037532) (lf 136354877866086)) (node (lf 7315365933) (lf 6241820693) (lf 3293509) (lf 7315365933))) (node (node (lf 97316511015053) (lf 101167352037526) (lf 1585320401323098144) (lf 126454307012636)) (node (lf 981886983952629915) (lf 9298023808194401697948) (lf 876591) (lf 119859653066816)) (node (lf 319523) (lf 14832738507) (lf 138555109933248) (lf 319523)) (node (lf 3154436111) (lf 14161600663) (lf 3342691) (lf 3154436111)))) (node (node (node (lf 92919001391241) (lf 97318524526737) (lf 123709622493337) (lf 3391869)) (node (lf 30238650343447) (lf 136901614297257) (lf 958565) (lf 12885426211)) (node (lf 720663361889681550) (lf 1679561) (lf 133605898215603) (lf 133054732320846)) (node (lf 1384489) (lf 1712209) (lf 3178789) (lf 1384489))) (node (node (lf 10537279629) (lf 133053122248883) (lf 53332555817037) (lf 128652524994576)) (node (lf 119309428007063) (lf 103366643761306) (lf 136904835915945) (lf 11677859886)) (node (lf 18143888220177) (lf 15638012103) (lf 9298262528114529304756) (lf 15435874405)) (node (lf 11745468587) (lf 941365585509941392) (lf 3391803) (lf 11745468587))) (node (node (lf 10671497359) (lf 9002857885867424759956) (lf 139103322218709) (lf 10201464856)) (node (lf 32437673615379) (lf 103916399665309) (lf 139104127639757) (lf 113262180548666)) (node (lf 123705863954585) (lf 15772262603) (lf 16980549869) (lf 136355146301546)) (node (lf 15906218155) (lf 16443416787) (lf 3391835) (lf 15906218155))) (node (node (lf 114908697043081) (lf 66524279136309) (lf 15101305049) (lf 138548935098396)) (node (lf 121508719730843) (lf 1581121) (lf 13503521123394619293742) (lf 126456722931776)) (node (lf 1417385) (lf 14027432077) (lf 3293443) (lf 1417385)) (node (lf 96218744414351) (lf 14094483606) (lf 3359091) (lf 96218744414351)))) (node (node (node (lf 109962438312073) (lf 106114751766673) (lf 1558296054712647754) (lf 83572547584016)) (node (lf 10671562903) (lf 106115288604825) (lf 2007269) (lf 16643981347)) (node (lf 87421510402190) (lf 125358554317000) (lf 133605831098546) (lf 15369715802)) (node (lf 11879653543) (lf 53331750412305) (lf 3326245) (lf 11879653543))) (node (node (lf 13758603405) (lf 7852171315) (lf 68725987057749) (lf 85772107743256)) (node (lf 119309428007061) (lf 35738222026797) (lf 7315742795) (lf 102266795671606)) (node (lf 53328528777233) (lf 14027399305) (lf 1693419988130267192) (lf 16242221170)) (node (lf 15772000427) (lf 1728595) (lf 3350935) (lf 15772000427))) (node (node (lf 113810124972175) (lf 1396146674501730326) (lf 139103053717661) (lf 95667980976156)) (node (lf 102815008792731) (lf 139100906021021) (lf 1135037413930598572) (lf 15369453626)) (node (lf 106113677893785) (lf 15772377291) (lf 16980484285) (lf 16912449648)) (node (lf 15906218125) (lf 14564368533) (lf 3318163) (lf 15906218125))) (node (node (lf 6493974569610265067656) (lf 66524279136297) (lf 123709622460577) (lf 105563719991326)) (node (lf 6936696433977169445004) (lf 1441187618913386528) (lf 7584161873) (lf 138551351017536)) (node (lf 125356406571176) (lf 8707854109071898132620) (lf 3514795) (lf 125356406571176)) (node (lf 96768768655502) (lf 66526963769417) (lf 3539315) (lf 96768768655502)))) (node (node (node (lf 1663117) (lf 864788446778294416) (lf 121510733439131) (lf 100065222246416)) (node (lf 1253401) (lf 1531963) (lf 128108608413863) (lf 105564793733166)) (node (lf 35736342749213) (lf 15503843527) (lf 112434676543674628493180980) (lf 136354072559706)) (node (lf 12416589993) (lf 123709085573325) (lf 3506479) (lf 12416589993))) (node (node (lf 1171471) (lf 12148170901) (lf 123709890977997) (lf 102264782405656)) (node (lf 7969822190145161576596) (lf 68723570860061) (lf 129758144512202) (lf 123157516910646)) (node (lf 53330676293657) (lf 1663051) (lf 16712016057) (lf 16913309820)) (node (lf 15772115115) (lf 16309248211) (lf 3506497) (lf 15772115115))) (node (node (lf 13892968591) (lf 101717107859607) (lf 9298154428528259072156) (lf 113260167282716)) (node (lf 120409073885339) (lf 139101174472861) (lf 925775) (lf 136351925076026)) (node (lf 123705863905425) (lf 7315529805) (lf 2072769) (lf 123705863905425)) (node (lf 26941189316623) (lf 9003002018649834406036) (lf 3490145) (lf 26941189316623))) (node (node (lf 7674638256168252833928) (lf 94298575369917379513745432) (lf 106993846205060452603936802) (lf 15369224222)) (node (lf 8117414155484147122316) (lf 12953559201) (lf 64329148424243) (lf 917571)) (node (lf 100617059377319) (lf 5302214671) (lf 3522841) (lf 100617059377319)) (node (lf 62126769446959) (lf 16711885013) (lf 3375481) (lf 62126769446959))))) (node (node (node (node (lf 1543626759) (lf 62126769446953) (lf 16711885001) (lf 3187075)) (node (lf 116560313385109) (lf 106115288719513) (lf 827491) (lf 136350046027806)) (node (lf 1288047087694561294) (lf 614467) (lf 134706483716307) (lf 126457662455886)) (node (lf 126455515512999) (lf 114363102478478) (lf 3440927) (lf 126455515512999))) (node (node (lf 1663131) (lf 133603213615283) (lf 120410617757850) (lf 123154966773776)) (node (lf 119307280507029) (lf 103916399648923) (lf 127008761233574) (lf 15369355310)) (node (lf 35736342749201) (lf 5436416009) (lf 139104664576181) (lf 15033303136)) (node (lf 1400875) (lf 123709085556881) (lf 3522871) (lf 1400875))) (node (node (lf 43432789794823) (lf 12685058197) (lf 139103053766861) (lf 15369175064)) (node (lf 32437673631771) (lf 106115557187757) (lf 1941613) (lf 136351656640566)) (node (lf 123705863954589) (lf 13893214411) (lf 1711436585663037500) (lf 138553901154406)) (node (lf 11879686315) (lf 7852433429) (lf 3342661) (lf 11879686315))) (node (node (lf 97316511015049) (lf 100617260679318) (lf 1585320401323032608) (lf 128653330300956)) (node (lf 85837127663781805736280084) (lf 9298023808194401632412) (lf 843855) (lf 123158187999296)) (node (lf 352291) (lf 15906480331) (lf 3162371) (lf 352291)) (node (lf 11142049619144025096206) (lf 14497235142) (lf 3244397) (lf 11142049619144025096206)))) (node (node (node (lf 110511187435657) (lf 106114751783081) (lf 123709622395033) (lf 3416479)) (node (lf 30238650327059) (lf 136901614297241) (lf 1876195) (lf 13825064995)) (node (lf 87971601793174) (lf 1745097) (lf 134156727894226) (lf 136353267253326)) (node (lf 3288670247) (lf 53331750412365) (lf 3195173) (lf 3288670247))) (node (node (lf 11611021453) (lf 133053390684339) (lf 68725987057755) (lf 9664593936)) (node (lf 119307817394325) (lf 102816283967642) (lf 1049465172316979368) (lf 133052584837166)) (node (lf 35736342732825) (lf 13490512009) (lf 9298276040562678857908) (lf 15436914790)) (node (lf 129204361732267) (lf 1008921229322190992) (lf 3440955) (lf 129204361732267))) (node (node (lf 11745239183) (lf 1499191) (lf 123709890928797) (lf 136349643374616)) (node (lf 50029859659795) (lf 139100906021045) (lf 139104127639725) (lf 119859250413626)) (node (lf 106113677910161) (lf 129207314800843) (lf 16980549853) (lf 138554169589866)) (node (lf 12685025453) (lf 14295916693) (lf 3440987) (lf 12685025453))) (node (node (lf 114910844559501) (lf 35737953558569) (lf 15101305041) (lf 95668115193886)) (node (lf 121506840682637) (lf 35738222010417) (lf 7584194665) (lf 128655746220096)) (node (lf 1482921) (lf 15906611405) (lf 3326211) (lf 1482921)) (node (lf 792729753094504590) (lf 1777753) (lf 3391859) (lf 792729753094504590)))) (node (node (node (lf 1171597) (lf 106114751733905) (lf 1558296054712647706) (lf 85771570872336)) (node (lf 12282175639) (lf 136902151184537) (lf 1892455) (lf 16912449571)) (node (lf 1318945) (lf 13893181639) (lf 2007157) (lf 126458467762266)) (node (lf 12416524455) (lf 62127843434513) (lf 3162407) (lf 12416524455))) (node (node (lf 95118293082253) (lf 7852204085) (lf 68725987057741) (lf 86871619387416)) (node (lf 119309428007049) (lf 35738222026781) (lf 130307900334251) (lf 105565330604086)) (node (lf 53330676293661) (lf 15638143177) (lf 1693419988130136120) (lf 16643981413)) (node (lf 12550791339) (lf 63228026200147) (lf 3375425) (lf 12550791339))) (node (node (lf 113811198713999) (lf 1396146124410372118) (lf 139103053652125) (lf 100066027552796)) (node (lf 120407194837147) (lf 106115557138589) (lf 1135037413527748780) (lf 126456320278586)) (node (lf 106113677893777) (lf 1053962173398221003) (lf 1139544861982818492) (lf 138555109113976)) (node (lf 8707709976289488486540) (lf 16443482325) (lf 3375457) (lf 8707709976289488486540))) (node (node (lf 7674566190327676371080) (lf 66524279136281) (lf 15101206689) (lf 113260301500446)) (node (lf 8117288054694580748428) (lf 1441187618644951072) (lf 7584161841) (lf 13825065027)) (node (lf 1368103) (lf 1695823) (lf 3547567) (lf 1368103)) (node (lf 96218677297294) (lf 53332287234073) (lf 3309941) (lf 96218677297294)))) (node (node (node (lf 1269903) (lf 1466419) (lf 120960977617098) (lf 102264245534736)) (node (lf 84628054252200188107210772) (lf 1414163272303001642) (lf 127008828350631) (lf 11677491246)) (node (lf 53328528793629) (lf 126457663258823) (lf 112434676557187076642734132) (lf 138553095848026)) (node (lf 11879653513) (lf 114912858316945) (lf 3359031) (lf 11879653513))) (node (node (lf 17043571204103) (lf 16443154611) (lf 139103322218715) (lf 105563317338136)) (node (lf 7969822186296669536392) (lf 68723839311925) (lf 129758144512170) (lf 15369420854)) (node (lf 53330676293649) (lf 58829979639883) (lf 136904835801273) (lf 128658296356966)) (node (lf 3288703019) (lf 133055538430163) (lf 3522881) (lf 3288703019))) (node (node (lf 113811198828687) (lf 100617327796375) (lf 9298167940976408625308) (lf 119857237147676)) (node (lf 12550660251) (lf 139100905971869) (lf 925743) (lf 138550948364346)) (node (lf 8265006124671624773784) (lf 5436448781) (lf 2040033) (lf 8265006124671624773784)) (node (lf 3288719399) (lf 14564352199) (lf 3514795) (lf 3288719399))) (node (node (lf 1543675923) (lf 106115288719541) (lf 133606435250403) (lf 126454441230366)) (node (lf 8117414157133615890572) (lf 12953526449) (lf 1666395641519816786) (lf 119860592590926)) (node (lf 127005338443943) (lf 114912858300615) (lf 3391773) (lf 127005338443943)) (node (lf 62125695688721) (lf 14564368537) (lf 3408249) (lf 62125695688721))))) (node (node (node (node (lf 2617368583) (lf 62126769446929) (lf 14564270233) (lf 3219847)) (node (lf 116560313417877) (lf 136902151184567) (lf 860261) (lf 138549069316126)) (node (lf 88521357615255) (lf 811075) (lf 134706483716275) (lf 128656685744206)) (node (lf 126456052383911) (lf 114363102445710) (lf 3490079) (lf 126456052383911))) (node (node (lf 1663147) (lf 133603213631667) (lf 1810525) (lf 15369109520)) (node (lf 101715094462601) (lf 103366643826858) (lf 1908841) (lf 126455514972206)) (node (lf 53328528793617) (lf 14027399367) (lf 9298276040563618513108) (lf 136354475212896)) (node (lf 10994736874783114616866) (lf 123709085524113) (lf 3211577) (lf 10994736874783114616866))) (node (node (lf 43433863667727) (lf 16443220149) (lf 121510733389981) (lf 126454038577176)) (node (lf 50029859676187) (lf 106115557187741) (lf 68727060930667) (lf 138550679928886)) (node (lf 88521357598865) (lf 129207314784459) (lf 1711436585662906428) (lf 15704391786)) (node (lf 12684992683) (lf 14564368595) (lf 3162443) (lf 12684992683))) (node (node (lf 114908697059465) (lf 1515577) (lf 1585320401054597152) (lf 10469900316)) (node (lf 85837127663781805736280076) (lf 9298010295745849426076) (lf 843823) (lf 12885729344)) (node (lf 811043) (lf 14832771277) (lf 3187075) (lf 811043)) (node (lf 97318524510375) (lf 14497235094) (lf 3309933) (lf 97318524510375)))) (node (node (node (lf 110512261243017) (lf 97318524493969) (lf 9150593986187708924056) (lf 3539325)) (node (lf 30238650327047) (lf 106115288703129) (lf 1908965) (lf 15435874339)) (node (lf 87971601793166) (lf 1745101) (lf 134156727894194) (lf 138552290541646)) (node (lf 3825606697) (lf 53331750412361) (lf 3227941) (lf 3825606697))) (node (node (lf 13758505101) (lf 133053390700723) (lf 53332555816989) (lf 136349106503696)) (node (lf 101715094446217) (lf 1548349) (lf 1117020815994978472) (lf 136351119769646)) (node (lf 53328528777241) (lf 14564335817) (lf 2039929) (lf 917605)) (node (lf 12550774955) (lf 1008921229322158224) (lf 3506491) (lf 12550774955))) (node (node (lf 13892722831) (lf 1396146674501828646) (lf 139103322218701) (lf 138548666662936)) (node (lf 50031738740763) (lf 103916399599773) (lf 130307900154029) (lf 123157785346106)) (node (lf 123705863954577) (lf 14698537163) (lf 16980549821) (lf 16241279088)) (node (lf 15906250925) (lf 14832836821) (lf 3490139) (lf 15906250925))) (node (node (lf 114910844559497) (lf 35737953558553) (lf 15101304993) (lf 100066161770526)) (node (lf 121506572181645) (lf 1441187618913452080) (lf 7584194641) (lf 12885819456)) (node (lf 1876137) (lf 14832738445) (lf 3350935) (lf 1876137)) (node (lf 96768768688294) (lf 66526963769429) (lf 3424627) (lf 96768768688294)))) (node (node (node (lf 1269901) (lf 864788446912544936) (lf 1558296054712582170) (lf 86871082516496)) (node (lf 12282224791) (lf 7084382990303170461848) (lf 128108608643271) (lf 100067235512366)) (node (lf 18144022470681) (lf 127007486189767) (lf 68727597867123) (lf 128657491050586)) (node (lf 11342766217) (lf 53331750363153) (lf 3244331) (lf 11342766217))) (node (node (lf 112710479126669) (lf 12416622771) (lf 68725987057693) (lf 95667712540696)) (node (lf 6789122479188201341064) (lf 68723839311931) (lf 130307900137643) (lf 113261912113206)) (node (lf 35736342700049) (lf 14564270217) (lf 1693419987324829752) (lf 16644874360)) (node (lf 129205167055019) (lf 14698586323) (lf 3408193) (lf 129205167055019))) (node (node (lf 11745353871) (lf 101717107957927) (lf 9298167940976811344076) (lf 102265050841116)) (node (lf 12550643867) (lf 106115557073053) (lf 925803) (lf 128655343566906)) (node (lf 123705863938193) (lf 1679437) (lf 2072825) (lf 123705863938193)) (node (lf 1433647) (lf 14832803989) (lf 3408225) (lf 1433647))) (node (node (lf 7674638247921714299016) (lf 66524816023593) (lf 1013430876934635680) (lf 119857371365406)) (node (lf 8117414157133615939732) (lf 12953559225) (lf 7583965233) (lf 15435874371)) (node (lf 56628540153895) (lf 5436465227) (lf 3383707) (lf 56628540153895)) (node (lf 1450033) (lf 66526963769369) (lf 3342709) (lf 1450033)))) (node (node (node (lf 1400975) (lf 63225878470707) (lf 990912328639266970) (lf 105562780467216)) (node (lf 84628054252200188107210760) (lf 1414163272303001626) (lf 127558852821190) (lf 113261375242286)) (node (lf 18144022437905) (lf 1646665) (lf 136905641320661) (lf 15369764960)) (node (lf 15637815465) (lf 123709085573321) (lf 3408183) (lf 15637815465))) (node (node (lf 25840603766799) (lf 12685090997) (lf 123709890977949) (lf 113259898847256)) (node (lf 7969822190145161576584) (lf 68723839311917) (lf 129758144315562) (lf 126456051843126)) (node (lf 88521357631641) (lf 12175328513094859710530) (lf 1121530463204868280) (lf 15435956326)) (node (lf 7315234859) (lf 7852433491) (lf 3547567) (lf 7315234859))) (node (node (lf 1187857) (lf 101167352135846) (lf 1843297) (lf 123155772080156)) (node (lf 14698143899) (lf 139100905906333) (lf 876647) (lf 12885450816)) (node (lf 8265006124671624741008) (lf 7315496973) (lf 2040001) (lf 8265006124671624741008)) (node (lf 3288719375) (lf 14564352151) (lf 3539297) (lf 3288719375))) (node (node (lf 1812111379) (lf 101717107974297) (lf 128658297356515) (lf 128653464518686)) (node (lf 1302559) (lf 12953526433) (lf 1666395641519816754) (lf 123159127523406)) (node (lf 127005875314855) (lf 114912858300559) (lf 3490077) (lf 127005875314855)) (node (lf 35737416605713) (lf 15101272265) (lf 3424633) (lf 35737416605713))))) (node (node (node (node (lf 2617434119) (lf 106114751783085) (lf 16711884953) (lf 3375485)) (node (lf 1237015) (lf 101717107875993) (lf 893029) (lf 12482723875)) (node (lf 88521357615247) (lf 11953940565911115726914) (lf 134706483585203) (lf 13825343566)) (node (lf 126456052433063) (lf 113813011087502) (lf 3522847) (lf 126456052433063))) (node (node (lf 909820593553129612) (lf 102266796671155) (lf 53332555817045) (lf 126453501706256)) (node (lf 119307280507017) (lf 103366643826842) (lf 136904835915977) (lf 128654538260526)) (node (lf 53330676293663) (lf 14564270279) (lf 9150688575524852891828) (lf 138553498501216)) (node (lf 102816082665643) (lf 1008921229322191048) (lf 3359035) (lf 102816082665643))) (node (node (lf 9961593105863934074886) (lf 16443154581) (lf 139103053766813) (lf 128653061865496)) (node (lf 50031738724379) (lf 139101174472891) (lf 110016382146554406048989228) (lf 105565599039546)) (node (lf 106113677910169) (lf 14698520779) (lf 1711436585126035516) (lf 133056611369066)) (node (lf 11611234445) (lf 14832804051) (lf 3359067) (lf 11611234445))) (node (node (lf 97316510998665) (lf 35737953558581) (lf 12986944727638820388896) (lf 136349911810076)) (node (lf 103914386186389) (lf 9298023808193998979228) (lf 647215) (lf 15369502784)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 3227907) (lf 10773348927599370633250)) (node (lf 97318524477583) (lf 14497136790) (lf 3244399) (lf 97318524477583)))) (node (node (node (lf 109962438246537) (lf 106114751783057) (lf 1794139) (lf 3383707)) (node (lf 100615985504407) (lf 136901614280857) (lf 1941733) (lf 917539)) (node (lf 87971601760398) (lf 1876181) (lf 134156727763122) (lf 123159932829786)) (node (lf 7046897705) (lf 62128917192783) (lf 3309861) (lf 7046897705))) (node (node (lf 11611119757) (lf 1482805) (lf 68725718605853) (lf 138548129792016)) (node (lf 119307280490633) (lf 35738222026805) (lf 1925227) (lf 138550143057966)) (node (lf 35736342732817) (lf 15638077641) (lf 1693419988130267224) (lf 1876080)) (node (lf 129205167038635) (lf 1008921229187940496) (lf 3522875) (lf 129205167038635))) (node (node (lf 96217938927759) (lf 1396146674501828630) (lf 123709890863261) (lf 86871887822876)) (node (lf 10671595675) (lf 139100906021037) (lf 1135037413930598604) (lf 12483076154)) (node (lf 88521223381137) (lf 15772278987) (lf 16980484317) (lf 16643981424)) (node (lf 15906349229) (lf 16443449557) (lf 3539291) (lf 15906349229))) (node (node (lf 114910844690577) (lf 66524816023607) (lf 15101272273) (lf 102265185058846)) (node (lf 121508719730837) (lf 1441187618913452064) (lf 7584194609) (lf 136352327729216)) (node (lf 1482925) (lf 15906480269) (lf 3449251) (lf 1482925)) (node (lf 96768768688270) (lf 53332287332377) (lf 3506547) (lf 96768768688270)))) (node (node (node (lf 1400973) (lf 797232803100295312) (lf 1558295504352788506) (lf 95667175669776)) (node (lf 100066162573463) (lf 9150449853405433594024) (lf 128108608643239) (lf 102266258800686)) (node (lf 18144022470673) (lf 15503794375) (lf 66528306159669) (lf 14630649946)) (node (lf 15637749927) (lf 62128917192721) (lf 3408175) (lf 15637749927))) (node (node (lf 112711552966797) (lf 12685058227) (lf 123709890978005) (lf 100065759117336)) (node (lf 7969714099905612644488) (lf 68723570860077) (lf 129207851638955) (lf 119858981978166)) (node (lf 53328528744465) (lf 15638012041) (lf 16712114361) (lf 16912449637)) (node (lf 15772016811) (lf 16309199059) (lf 3440961) (lf 15772016811))) (node (node (lf 13892837519) (lf 101717107957911) (lf 8265136760400524181660) (lf 105563585773596)) (node (lf 14698127515) (lf 139101174472877) (lf 925799) (lf 12483166266)) (node (lf 106113677861009) (lf 6241787981) (lf 2072801) (lf 106113677861009)) (node (lf 3288719403) (lf 16443416725) (lf 3440993) (lf 3288719403))) (node (node (lf 7674638256168252850316) (lf 66524816023577) (lf 1859683) (lf 123155906297886)) (node (lf 8117414157133615939724) (lf 12953559217) (lf 1990771) (lf 15704342595)) (node (lf 88859811084653856798556166) (lf 5436465167) (lf 3244303) (lf 88859811084653856798556166)) (node (lf 35737416622097) (lf 15101272277) (lf 3252619) (lf 35737416622097)))) (node (node (node (lf 1663119) (lf 102816619602099) (lf 120960977617050) (lf 113259361976336)) (node (lf 84122774184073) (lf 1414163272302936090) (lf 127558852821158) (lf 119858445107246)) (node (lf 35736342749209) (lf 5973352521) (lf 136905641320629) (lf 126458870415456)) (node (lf 15637881001) (lf 114912858284177) (lf 3424567) (lf 15637881001))) (node (node (lf 43432789811215) (lf 12416622741) (lf 139103053766869) (lf 119856968712216)) (node (lf 7969822190145161560200) (lf 68723839311901) (lf 1062978719843958954) (lf 128655075131446)) (node (lf 88521357631633) (lf 120410416455883) (lf 2072701) (lf 133056342933606)) (node (lf 7315267629) (lf 7852466261) (lf 3178821) (lf 7315267629))) (node (node (lf 79724190736521) (lf 101167352135830) (lf 1585320401323098192) (lf 15369207836)) (node (lf 14698373275) (lf 9298023808194401697964) (lf 876623) (lf 113262583201856)) (node (lf 8265006124671490523280) (lf 14027432139) (lf 1843393) (lf 8265006124671490523280)) (node (lf 3154468879) (lf 14564253847) (lf 3162467) (lf 3154468879))) (node (node (lf 99516339658901) (lf 136901614297269) (lf 133056343867619) (lf 10604118046)) (node (lf 1288047087694594070) (lf 12953460897) (lf 1666395641519685682) (lf 13825253454)) (node (lf 127005875364007) (lf 114363102478534) (lf 3359007) (lf 127005875364007)) (node (lf 62126769446957) (lf 16711950553) (lf 3449251) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a623aac3b907c5 0x18723abc1fb040a 0x1d5e3ab861703f2 0x1d6626b84d90e05) (w 0xd043adc32d0621 0xe0a3aec387070a 0x1a923afc387064a 0x1aa23b0c73d09b6)) (q (w 0x1d863b084d709ca 0x16cc3b1c60f0afd 0x1d823b3c0ff0ecb 0xd0425e8319036e) (w 0x124429083130622 0xe6c0af47698a92 0x20c1c1810d01f2 0x740108017012e))) (q (q (w 0x1db61fa86448ed7 0x1dbe07f876505e1 0x1d3c39183f50c91 0x1dce06680fe8ee3) (w 0xe0a3b5c0950ed5 0x1dde02987758736 0xbcc2ddc5730b75 0x1d043b6871e8ef3)) (q (w 0xbcc2b885b88edb 0x17fc2fe477b8b0a 0x12e23bfc5b70efb 0x1e0e2818781869e) (w 0x15241f5876907c6 0x1e1606686cc8ed3 0xf8c3c3c32d0819 0x155425c837f0a06)))) (q (q (q (w 0x1e2629085490aae 0x1c7a3c5c47b0939 0xd3c3c4478d89ae 0x1e3e00e84bc8f13) (w 0x10143ae83110682 0x1014188475d87c6 0x12443c1875c8f23 0x175a3aec5210a92)) (q (w 0x11943c1c5fd0bfe 0x49c23247938a66 0x1e5e26b867a8f2b 0x1e6638980cd0da5) (w 0x40c3cdc7630ba5 0x4e43cfc7950f3b 0x19fa3d0c6450cf6 0x183c2fc47a389ae))) (q (q (w 0x1d763ae87888bf3 0x1e523c4c60f0ba5 0x183c2d347958f36 0x1cf41cb86268b4f) (w 0x19fc1cb86148f4b 0x17042e8858e8f4f 0xabc3d4c30702ce 0xbbc1ca842703fa)) (q (w 0x4ec232846105e6 0x1ddc0b8862b0312 0x16dc2eb87610356 0x9bc29985fd0ade) (w 0x1d3c38b86c10dae 0x135c34786f90e5a 0xd041aa85130922 0x1e9409d84648313))))) (q (q (q (q (w 0x175c3b087770c4e 0x9bc29985fd0ade 0x144c0c487410d7a 0x152425e83190aaa) (w 0xc441a0854b0836 0x1d820c4c4910626 0x12f418c8189036a 0x124418983110682)) (q (w 0x64c12f41898a92 0x5c40d5818286ab 0xe56131825f0326 0x4e4066879501fd) (w 0x1c5c32486d70cfe 0x1e8401e86268bfb 0x17f426b86a50cf6 0x6dc1c183890736))) (q (q (w 0x21c049876b003a 0x155c0c481b9072a 0x12f418c854d0ab2 0xd042a5841b0a92) (w 0x62624883130622 0x6241cac78d0e45 0xd0425c85030a0a 0x1d7418c83130622)) (q (w 0x15242ab84910ed2 0x166a0c4c5230a42 0xd2c20d454b8bf2 0x17f60cb84ac8bf3) (w 0x128c24e837f065e 0x1cea3aec5550632 0x12443ae876989ae 0x106a3aec1890e8a)))) (q (q (q (w 0xd7c3ad476b8772 0x7c3cac3850f1b 0xd0c18847a187c6 0x12743b447ab8626) (w 0xc4400f8385065e 0x12443ae87ab0686 0x1d760c487450a42 0x1e7a3b4c01f0709)) (q (w 0x244314867d0276 0xcb4188840d0736 0xe1c1bf80390712 0xfa41f580870f42) (w 0x11f4281831907c6 0x12440c487210eba 0x62629085570aaa 0x1d761cd839f0621))) (q (q (w 0x7ca2c3c5730b0d 0x894152479f836a 0x1c5c21686648f43 0x1eb615986648f57) (w 0x1ebe33581b50cdd 0x1ec61cb813708c9 0x1e023d9c4d70dd1 0x15640c486eb0a92)) (q (w 0x1e0423d87b28f03 0x15640c486eb0dda 0x135426e873c8313 0x1ed606681008f03) (w 0x1e541c347b7824e 0xe1c00d84208f2b 0x188a3ddc34d0f73 0x43a3dec1270246)))))) (q (q (q (q (q (w 0x254088414d829a 0x1f06137824c8f7f 0xedc1f283cf0a15 0x1f1615a82ec8f87) (w 0xf9a120c2410a55 0x12f23e3c325065a 0x40a3e4c1ef003e 0x89a3e5c1210112)) (q (w 0x169c2d947cd846a 0xad4177829b0f9f 0x5fc24f47d1824e 0xbc43b281028fa7) (w 0x182430585d48fab 0x1f66048810a8faf 0x19aa3edc091021d 0x16c08647dd8fb2))) (q (q (w 0x1f8602a86948fbf 0x17623f1c5750c0d 0x1f962dc85d98bb6 0x15bc2cf47e788c6) (w 0x15fa2cfc2510adf 0x1e6c231457f8fc6 0x182430585b48fd3 0x171a3f6c2f10fd7)) (q (w 0x1fc62e987ef8c1e 0x16a23f9c5710b59 0x1fcc2e645a98c16 0x1fd609e87d88fe7) (w 0xc423fbc7e705e1 0xc641bf47f9873a 0x1fe621c87f88ff7 0x112622684490621)))) (q (q (q (w 0x1136221833f0841 0x1f623c8c3fb0f21 0x16c35047fd828e 0xe6418847ff8dfa) (w 0x200e307859a9003 0x201e12888058b66 0x1682404c21b0539 0x202e2c282510ae2)) (q (w 0x98a2b7c56f0b05 0x110c188480d82fe 0x182630586088887 0x4422b8c5710b09) (w 0x15c086458580b6 0x7ba408c0db101f 0x16fc183481380b6 0x1ce639c8170902b))) (q (q (w 0x205e33f84d90ce5 0x1bb440cc4d90dbd 0x59c2b685909037 0x164602c81f28adb) (w 0x43240ec01b03e5 0x1244286481f80aa 0x208e1f083869043 0xa9c412c0210549)) (q (w 0x20a63f282f0904f 0x36c415c0550221 0x20be0da84bc905b 0x1672418c5590c99) (w 0x94c14e88338b52 0x20de23d84ba906b 0xdfa41cc60b0b91 0x20f61c2883b803e))))) (q (q (q (q (w 0x19f241fc34d0835 0x210e33f884189aa 0x7ca422c17f0941 0x138c339484782fe) (w 0x137c33e48498cf6 0xacc334484b8ce6 0xacc330484d856a 0x1dec081484f8da6)) (q (w 0x21611c808490a3 0x214e32e80c50e1d 0x215624584910a15 0x16442bc1b303dd) (w 0x137426b874490b3 0xb0410f82a490b7 0xcb41af83ae90bb 0x1aa242fc385070e))) (q (q (w 0x1a9a430c74509c2 0x218643084db09aa 0x218e01184bd0901 0x1974393842f0e1d) (w 0x123c1b384d290cb 0xc2c18683ae90cf 0x17b62ff85ec90d3 0x7403845ff8b56)) (q (w 0x183c2f4486b802e 0x5a40b782968c1f 0x21be3f582ee90db 0x119a3f1c7e30bd1) (w 0xe241c244678f06 0x8d411e82a690e3 0x17ee30485fa90e7 0x21d617787cf0539)))) (q (q (q (w 0x14ca43bc6030ac5 0x1454341487987ea 0x17ae30585ea90f7 0x1a1243ec335001d) (w 0x158c000487b90f6 0x145427f45638aca 0x9442a5853489ff 0x15961e3845a8a97)) (q (w 0x21fe136826f0c95 0x1a62440c7cf053d 0x16ba441c69504de 0x9cc43c45738ae6) (w 0x11fa233c3f508ce 0x169c303447f8916 0x21e61a783868b5f 0x221601080230981))) (q (q (w 0x1302443c34b070d 0x7ca444c01d003e 0x7ba445c1730346 0x9bc338488d836a) (w 0x110e21f8442911f 0x72c0f748918836 0x6440f74893838a 0x225e10e829c912b)) (q (w 0x1c322e2c6030b89 0x10dc3fc48998a2a 0x1aa40fb862a8ff3 0x226e0ea81f903ef) (w 0x151a0fbc75703ed 0x9cc37744c5898a 0x227e18983e6913b 0xee421148a187fa))))))) (q (q (q (q (q (q (w 0xd561aa81829147 0xe0a452c319070d 0x10e418848a78036 0x22ae15c86569153) (w 0xf94456c3cd0621 0x107a457c3650f8e 0x5bc10c48b186c2 0xfdc1fe83109167)) (q (w 0x15d42f484fa916b 0x22de1e383108bd3 0x208a21bc4371151 0x11b4086482380ae) (w 0x22e60db81f29153 0xe1a400c39d1001 0x64c0c148bb80b6 0xd561aa8262917b))) (q (q (w 0x15d62ba86070a8d 0xc1c00088770b7d 0xbc16a80f08b7f 0x22fe112826290ef) (w 0xaa2460c2250555 0x122c23e48c38586 0x20a6414846088fb 0xe1a462c39708c9)) (q (w 0xf4c28548c78046 0x232e1a5837e9193 0x23360fa81ef03ed 0x3fc467c79b08c1) (w 0x22c6458842291a3 0x11fa469c2250a21 0x182c2c048d58936 0xcbc19284a091af)))) (q (q (q (w 0x236e1ff83e491b3 0x237620f80230835 0x237e127856f0205 0x149a470c2bf05dd) (w 0x171a283c23b0a0e 0x42208c4110aea 0x235c2e445758656 0x33420a87730b8f)) (q (w 0x102c20483108b93 0xcec06284148813 0x8ec12282a48817 0x238e3cd846491af) (w 0xfc1c888e58202 0x23a618c83e891cf 0x7ca475c1890a1d 0x155c1734895912a))) (q (q (w 0x8c45348ed8abe 0x104c3f88460914f 0x23be26484b88fe3 0x14320a2c145021d) (w 0x147425648f1844a 0x23d647180fe91e7 0x23de33580cf0ca1 0x230247cc029004d)) (q (w 0xe3423248fb8372 0x23fe168865091fb 0x18d22e1c5c3060d 0x24c31a49018172) (w 0x166e3c4859a9207 0x151a3c4c0570221 0x16f42d147eb8fd6 0x24160ab83ae8b47))))) (q (q (q (q (w 0x1aa2483c2b90539 0x96c0c0490989b2 0x23ce23d88f3093e 0xf94479816909a5) (w 0x14441e786a3061a 0x1d8423d850b0a42 0x242e18d83e291e7 0x1e6e231879b0201)) (q (w 0x89a486c18304b9 0x12a424f817d0372 0x130411d81710a56 0x1d8423d850b0a22) (w 0xc441b184c9099a 0x19aa479c6a311e6 0x17442f9490f824e 0x17ce18385190b82))) (q (q (w 0x127a488c19904c1 0x2456254891382fa 0x245e28f82210a19 0x1fec48cc4d90d39) (w 0x1d84188836306ce 0x23cc35483b70d46 0x12742fe84a291e7 0x12ae0cb84aa8bfb)) (q (w 0x14aa183c5c1060d 0x170628585110476 0xe0a48dc5590d31 0x23dc3ee491d803a) (w 0x1f7608981270266 0x33406288ff0d2d 0x17362ed85cc91ef 0x1a5a47fc0df0845)))) (q (q (q (w 0x2041ec491f8372 0x12ec01284b887b3 0x220c13b89029243 0x1dfc17749038d32) (w 0x249618c83e29247 0x11ec25c8025106d 0x24a63b088f3124f 0x43a495c9090d39)) (q (w 0x1492496c10b0036 0x124429345258922 0x14a624885288a4f 0x14aa120c4910481) (w 0x1234256452b8922 0x134e24784d2895b 0x1342267c48f099d 0xba40fb44d1891e))) (q (q (w 0x141e248850683ef 0x14620d2c1630349 0xc0c19e45198912 0x146e244851a867b) (w 0x5da263c487098d 0x59423c416182c2 0x5de02a88b882cb 0x223cc2e91199)) (q (w 0x15ac00045698ad2 0x62b380008ad7 0x59a2b3c58902cd 0x16340b345898b16) (w 0x59e2c781668b17 0x15ea274c5e709d1 0x176c2be457b8c16 0x15e62de85788afb)))))) (q (q (q (q (q (w 0x164a2c6c6030bbd 0x18142c4458f8c06 0x62fb80008b13 0x15a22c5c5f70b15) (w 0x174418345698ba2 0x15ae2d8856a860f 0x596241830502c9 0x141a182c48b0901)) (q (w 0x8443144818792 0x141e09288e68907 0x241a2c9c5a90539 0x137435245b1818e) (w 0x174615982ee8b7b 0x3d22edc5c70201 0x164c2c045df81a2 0x179e1e388c88b27))) (q (q (w 0x17de28683c90a21 0x2182301c1010cd5 0x10bc20546059252 0x1a9618c883c8c17) (w 0x20a431c52b0a1d 0x3cc464c0f70486 0xbcc3bf8534919b 0x239e1d8850e8eff)) (q (w 0xf3435489251231 0x1d843518311078e 0x16c427c8412920f 0x1fb42a249198a8a) (w 0x4bc28a842f057e 0x24a60e484d28fdb 0x24c625c892f8982 0xf8c492837b08fe)))) (q (q (q (w 0x240c13b890086f7 0x19aa480c69904ca 0x48c15686970bbe 0x177e17982ed0f8a) (w 0x1d8423b83190bf9 0x177c2d9860f09f6 0xdec1d883cb1202 0x185c3ab87ed0ca2)) (q (w 0xc4423a892b0742 0x1a6435489070d46 0x155c35785150abe 0xdee35686050d56) (w 0x24ac27dc6a50ec1 0xfdc430837b08e6 0x17921bdc6a30622 0xc1e0e084c7060e))) (q (q (w 0xc442efc3b511b9 0x21822f2c9070d46 0x179434f46058bf2 0x5243ed437b86f6) (w 0x17961a589308293 0x1a5e21780c71231 0x104a1bdc55b06f5 0x172a3e2c0c5085e)) (q (w 0x2441f245cb8bda 0x114422983108fdb 0x240623b850088a7 0xf6629083b707b1) (w 0x18d2483c13905dd 0xf8a3eec1390fba 0x178c26349198776 0x178e18b849c898f))))) (q (q (q (q (w 0x1702495c7dd0d31 0x244084493188f6 0x24d623d84b89267 0x24aa49bc31707cd) (w 0xedc285492b8ab2 0x24e249dc3cf1273 0x24c1f349398a42 0x884291850c927b)) (q (w 0x43400f8420927f 0x250e099891a9283 0x5c24a2c0d70841 0xd444a2494785a6) (w 0x252e3eb84609293 0x1f94230494d8a8a 0xd4421047e585de 0x72418484d2929f))) (q (q (w 0x11ec49a84c111e6 0x128c194849e92a3 0x25560b4818092a7 0x14aa4abc2c70551) (w 0x21c1f44959848a 0xaa411b822892b7 0x3fa4afc2ab12bb 0x88c28649618fd2)) (q (w 0x35415449638a46 0xaa24b3c1b912cb 0x24624b4c2c3035e 0x209a4b5c30b062e) (w 0x89412e496d844a 0x1114220831092df 0x13041b589288883 0x16540d244458972)))) (q (q (q (w 0x4fc4a041a58b16 0x1f5c2a3459581a6 0x10d415c892988c6 0x25ce0c0849e92e3) (w 0x98c13082350455 0xc5c20183e692eb 0x25e61e2878c92ef 0x25ee20183f90621)) (q (w 0x12724bec0210981 0x129c2f1497f894e 0xf341b2875a8bc7 0x260615a82ee8eb7) (w 0x23ba4c1c2b505e1 0x8a415248ef868a 0x1a643ab8982930b 0x262600480bc930f))) (q (q (w 0xdee185830d06f5 0x15124c5c2b51051 0x6bc152486f90de 0x22407f498d844a) (w 0xdac1b1841a931f 0x264e1b283109323 0x265628f82230a1d 0x24324cbc03300e1)) (q (w 0x11ec2f14999844a 0x1a5e15c86969337 0x2676028813f0219 0x17e24cfc3190939) (w 0x15c30149a1878a 0x247c25e46038072 0xdfc1cd8367130e 0x177418c83410b76)))))))) (q (q (q (q (q (q (q (w 0x1f74230876110c2 0x242434e86a312f6 0x1abc34c86a907d6 0x247e35085550aba) (w 0x21e24c3c04d070d 0x246443489a3809a 0xcf2207c40f0632 0x118a19ec8150b8a)) (q (w 0xf242fc45c58f3a 0x1da43fd49a587a6 0x1a9420788608ed3 0x242434e87610d3e) (w 0x99429e440f923e 0x15c081866a934f 0x21841a588a50072 0x21c23185dd0b0e))) (q (q (w 0xc6435283e70712 0x242434e87dd0ec2 0x1a84207855d0d32 0x914153440f923e) (w 0x1f760608602848b 0x150248fc4410841 0x26a628a852f09d6 0x26ae18583131231)) (q (w 0x24761a7891d0981 0xec42e984770bd1 0x1d6c302845f0bfa 0xc643fd8389065a) (w 0x1a7435183eb0ec2 0x1ab435585151212 0x18161e689a08bd3 0x175c304877d1351)))) (q (q (q (w 0x1a724d0c45f0baa 0x21a24d4c9090d4a 0x26b618c8919009a 0x97c1f484810aa5) (w 0x9944818883055a 0x1d5c26482f31052 0x24ac34c804d075e 0x177435785bb0ab2)) (q (w 0x1d6c196845f1342 0x1ab435189ad07d6 0x1a7418c86a9081e 0x1aac4d483891212) (w 0x13cc179445f8d42 0xd3c45244818a6a 0x242434e845f1107 0x2554269445f8ec2))) (q (q (w 0xd941d784bd11b2 0x1eec026801d0126 0x26841f383f50c6a 0x1aac350853f0bd2) (w 0x229418c840f0d5a 0x117c1a587fb0712 0x17a635489090d3a 0x1aa61a587dd0841)) (q (w 0x161c354854f0f1d 0x229449584630bba 0x1a741a587fb0712 0x17a435746a99212) (w 0x1d8422f86a10d52 0x17a6453842088bf 0x1512354c34d0ff5 0xcbc2fe47bb8a2a))))) (q (q (q (q (w 0x1a8c18c899f0d4a 0x1e0e3c184608fbb 0x103c48487dd0d39 0x1a9c2de845f060a) (w 0x80c2b6440f88be 0x17ec297445f83fe 0x268427684f10a82 0xce41c145fb8a2a)) (q (w 0x240e48786988fbb 0x23cc18883411269 0x11ec351899b1272 0x17f4197891c91e7) (w 0xc64351847b0f16 0x24ae2968861121f 0x1a74430834f12a1 0xd3c1c149519212))) (q (q (w 0x142a4d0c04d12ab 0x1d8228ec3b70a3a 0x1ab42aa840f12a2 0x2424495869c8d5b) (w 0x103e356840f0ec2 0xdfa356c3410ee9 0x1de42ee47758682 0x20ee41d87948ef3)) (q (w 0xe1c495c0230219 0x26a6189883c92a3 0x22da4d7c237044d 0xd2c4a248b786c2) (w 0x1a7c21a8651084a 0x1a74350840f0856 0x1abe35788611212 0x10324a2c3c50775)))) (q (q (q (w 0x21a407c80f70156 0x134009832d11ee 0xd3c1c389ad0c06 0x155435283190d3e) (w 0x10b432885dd0b0e 0x1a8434f840f084a 0x23de484869d0d5e 0x23dc335805710f1)) (q (w 0x23de484869d0632 0x23dc23283890d49 0x23de35089090d3a 0x21824d8c5550bf9) (w 0x180c46348f791ee 0xe2423285dd0b0e 0xc6447b80c10d4a 0x1d84484869d0d42))) (q (q (w 0x1a944d688788c07 0x1a743b083eb0632 0x25ac4d848f79212 0x16f41f586a30632) (w 0x180c47b86a7060a 0x16f635789090d3a 0x180e24e83330bf9 0x1ee2353c01b070d)) (q (w 0xc6420784250696 0x11323dcc9090d3a 0x177c188833f0d4e 0xc144cf86a5065e) (w 0x109435183190f72 0x1a7435785bd081e 0xc544bf45bd9212 0x16f62de8760862b)))))) (q (q (q (q (q (w 0x243a2efc3670621 0x242434e886111e6 0x16f63b086af0b7a 0x185e30b813b1235) (w 0x49c33580cf1339 0x10b432885590d32 0x1a842de86af081e 0x16f430b89090d3a)) (q (w 0x1a7e350869f0d5e 0x19442ac85951205 0x16f4357869f1286 0x185c350840f084a) (w 0x103e35785bd0d42 0x13ea2cac7f3053d 0x242434e837b1002 0x1d521bdc40f0d46))) (q (q (w 0xc4c1f1440f8626 0x16f604488de89f7 0x25322edc5db0c15 0x104a305c4350262) (w 0x11ec2fe4617818e 0x14ac0b784d28d3b 0x136436045498a92 0x1a86067810c8d3f)) (q (w 0x1ad2351c69f0d69 0x1a9e3f0805709ce 0x1b02357c42b1315 0xd3c3dcc6bf09aa) (w 0x12f23f0c69f0d6a 0x135c36048f3836e 0xe1c18c88f78d7a 0x1a9c34f86b50fc2)))) (q (q (q (w 0x1f860d982a88d4f 0x19b4481c0490d41 0x4cc09386190ca6 0x20a2484c1130276) (w 0x1b0a414c2bf086a 0x6d4155490f84ee 0x10ac3f389829237 0x253623d84c09287)) (q (w 0x260a4bfc2b90a8d 0x6e415547eb8fd6 0xfd413b87e49317 0x267627386948fcb) (w 0x5c24d6c4e10d7d 0x15aa4d8c2cd0592 0x136c36040c98192 0xbbc11985449367))) (q (q (w 0x22044c142338576 0x32c2b442bb856a 0x113c22583108197 0x1dde1a087768ad3) (w 0xaa4440c2370555 0x26de35d8170936b 0xc9c18586bb1075 0x20ee34f86b5065a)) (q (w 0x1ad24dcc34f06fd 0x26e435f84df107a 0x33428349bb8d46 0x26fe0da82a8937b) (w 0x1aec4dd83f71001 0x24ea4e0c69f0d6a 0xe43ca493b88f6 0x20bc2c386b10f6a))))) (q (q (q (q (w 0x49446286950bba 0xe6c360861909b6 0x1aec188878d06ce 0x1ad44dd883b07d6) (w 0x1e36353866d0d3e 0x1a524e1c053075d 0xe1c4e189b39366 0x1ae43c6830d069e)) (q (w 0x1ad44dd883b1382 0x6c3ca478d8d3e 0x1d6c302834b0842 0x1a7c35a86bb1376) (w 0x20ec3c686b69077 0x1641c3478d8f72 0x26ee18c86bc9077 0x7ca4e0c3190f19))) (q (q (w 0x6dc4e1c895030a 0x1af426e86bf138b 0x26ea35ec0591382 0x1e3435e869509ca) (w 0x1e3627b88d48d7b 0x19b24ddc17b093d 0x1af435149c18d4e 0x19b409086b88d7b)) (q (w 0x1dc0cd8574938f 0xb4c4db49c980e6 0x11ec49749cb85aa 0x147c286492f926a) (w 0x5ec0f649cd8446 0xa3414889b6939f 0x274e062810093a3 0xe0a4eac1310c9d)))) (q (q (q (w 0x110c20f49d7809a 0x1d6c00d841c93b3 0x276e1a6837f070e 0x152a4eec2bf10dd) (w 0x127425184a502e6 0x72c11b82e6894b 0x201e40382f28a97 0x108c21083c71325)) (q (w 0x89a4efc3251327 0x2786288850b0476 0xf9a4f1c02103e5 0x217a4bcc38512f2) (w 0xee428849e58632 0x142c11d851093cf 0x89c28849e98772 0x257a4f4c3b913d2))) (q (q (w 0x5fc13049eb8366 0xc6401289c293db 0x201a4f7c3850706 0x15c4a8480784da) (w 0x128c0cb818092a3 0xbec03849f1893a 0xacc09782f093e7 0x27de0fc872293eb)) (q (w 0xaa415582c10451 0x116e1b5845a93f3 0x128a4fdc36b09a5 0x277c1c149fd8632) (w 0x37408649df870e 0x280618b831093ff 0x1302501c31913e1 0x8ac12f4a058696))))))) (q (q (q (q (q (q (w 0x25d40c1816b0326 0xce426184bc940f 0xc4c1b283ae9413 0x932505c3870706) (w 0x267c3954a0d843a 0x23a2507c48b091a 0x25e618c88a512f2 0xf6e1e283db0f29)) (q (w 0x9a508c3190941 0x74401340eb81d6 0x73c2694a138392 0x1f761c487dc942b) (w 0x25f6222897d0841 0xd8e25d83630981 0x10602080450c29 0x104339803d0c3d))) (q (q (w 0x285e01a80788083 0x1b8c33881250c39 0x19fc06186649433 0x10d42304a1b8dae) (w 0x12ec50a82a8943b 0xcbc29e4a1586c6 0x81c0b84a1f865a 0x1b440b84a218416)) (q (w 0x17be2ec85ee8da3 0xaa4511c01b03dd 0x19e40b881a7144b 0x10641e383ba944f) (w 0x28a633c81708833 0x902515c6e702e1 0x1eea516c50d0bee 0x14ca517c4fd0fc6)))) (q (q (q (w 0x11ec25147838f06 0x28ce23d849e9463 0x7b251ac23d0549 0x12ea51bc1990326) (w 0x224c1544a398996 0x8d451a4a3b834e 0xe441cb8706946b 0x10ac2168668947b)) (q (w 0x199c1fa8630947f 0x1c641fa863e9483 0x1b3421686549487 0x291e21587f0948b) (w 0x28fc32d84350e35 0x226644c8708947f 0x239a524c1b50981 0xc2c22c48e78a26))) (q (q (w 0x28fc4324a4b8612 0x293604b83e490cb 0x293e0d9804b03dd 0x29461d183a50621) (w 0xeae1d583090759 0x118a1d6c021054d 0x2c05b4a53871e 0xcee19d841494ab)) (q (w 0x12b252bc0d9083d 0x14ec0cf8a598666 0x296e21586748a77 0xcce19983270f15) (w 0x127a52ec17d044d 0x12b44b94a5f8952 0x298e516825e94c3 0x205a532c261044d))))) (q (q (q (q (w 0xc244974a678632 0x143428f8523095a 0x6c44f88a290442 0x128c0cb8025036e) (w 0x128e533878b08f6 0x205a533c4db0cfd 0x11ec25184c1069e 0x29a61a583828947)) (q (w 0x29ae1d080530705 0xb86170816f05c5 0x18ca171c32f0959 0xc341d44a6d87ea) (w 0x1f8c2a143a98616 0x29be00e81ec8fc7 0x982538c22b04b9 0xb4c5144a738126))) (q (q (w 0x1644f74a7585aa 0x1f260db87c893df 0x1a02537ca6f03e1 0x36c3df4a778946) (w 0x263e08a898e94f3 0x19da42bc05510ad 0x1ef63de86150276 0x29ee1088213136d)) (q (w 0x22d253ec3670979 0x1fc05f44398872 0xacc09987f694ff 0x12ae24684aa8fef) (w 0x28624e8c28313a1 0x122c24147bd8f7a 0xf661fd83d88907 0xcf22e0c8550b81)))) (q (q (q (w 0x4cc41443038606 0xf6622883d8867b 0x1f92228c4031355 0x15dc02347e58272) (w 0x46c33440018002 0x14ac28640478e4e 0x294423a452b8bee 0x184c1c886588aef)) (q (w 0xa0413d81708cd3 0xb8617082489053 0x195a4d5c48f1241 0x845114a19825a) (w 0x127c4a984ac9503 0x2a0e2af867692a7 0x9e62c485a504f1 0x11fa2c4c0550d41))) (q (q (w 0xe4c37e45a58a12 0xae43dd43938c46 0x12ec1b184d2950b 0x2a2639a8170950f) (w 0x42545c0550f7d 0xb044134a8d866e 0x2a46049825e951f 0x11f2549c2251459)) (q (w 0x8944b7852b02fa 0x2a5e22788b4952b 0x26664cc819112dd 0x5c2414c48b1051) (w 0x87c0b84a998916 0xf261e485289537 0x2a763a885150e99 0x289254fc0230551)))))) (q (q (q (q (q (w 0xbfc5124aa1836a 0x2a961a784c09547 0x12f2553c35111fd 0xb3454d4aa993f6) (w 0x22b2555c2ab0552 0x2ab61f283e9064e 0x14a6112821f0a51 0xa94155801b1125)) (q (w 0x2a1c0e684ba955f 0x2ace0bf825c9563 0x2ad600e80250705 0x97c130817d1535) (w 0x104c4738544956f 0x11843eb87ba91cf 0x19ec4e7866a9573 0x210c26b84db0f5e))) (q (q (w 0x273a335c2f70cfe 0xa643354abb8416 0x19ae16182c11452 0x93a55dc1b51575) (w 0x1f8c27e4abd843a 0x28d451b8a988fc7 0x2b0616582a6957f 0x228a122c24511e1)) (q (w 0x5c2561c021004a 0x2a6429546438c86 0x2b1e1428281158b 0x2b2627284e10e75) (w 0x1ed4565c0c30cb5 0x3345654acd8202 0x5cc0d181ec9597 0x4c40968610959f)))) (q (q (q (w 0x31c066864e95a3 0x474090862295a7 0x2b5e04a810e95ab 0x107a38ec71d02e1) (w 0x22c61dc88b1155a 0x2b66192832d0ea9 0x6c25e854f0841 0xaaa56dc351003a)) (q (w 0x37c0dc84c10b4a 0x6bc51c45a591fe 0x2a4c29b88f0835f 0x28e60fc82f08a6f) (w 0x2b76136811f05dd 0x1f121b7c36f09a5 0xf3c29247c58b8e 0x3c401a8454879f))) (q (q (w 0x1d5c3764adf81ea 0x66410a47579136 0xa9412a81ec842b 0xb0c0d687a084ab) (w 0x16562ca84149137 0x2b86066803d0201 0x170a483c277120d 0x1302218c4330862)) (q (w 0x6e446b4ae386a2 0x235e47882250a56 0x29c2478c3f111f9 0x1c0b048fd89ee) (w 0x9c4134856c800f 0x2abe0d98aae82c3 0x5fc4a9819d14dd 0xa40784ae58fa6))))) (q (q (q (q (w 0x2ba60db859095cf 0x7ba2f2c7770bc9 0x10ac2314aeb836e 0x2bbe02c81ee95db) (w 0x17bc27e4af1836e 0x16961a885a495e7 0x297a551c2f91545 0x162c2634a5f82f6)) (q (w 0x2bd61a084bc898f 0x239e304883911cd 0x158a576c39715d9 0xc7c2df4563811a) (w 0xd6c1e1807b0006 0x3fc23084630a8a 0x181c07280e30202 0x169c2be85710bb2))) (q (q (w 0x30c21a829d0b5a 0x10ac4b0407b8572 0x21f405a40e3819a 0xef428d435b8172) (w 0xf0e2c78566877b 0x146e2d985a7112d 0x182a2b1c08b0ac5 0xef4280460b8572)) (q (w 0xef62fa816509fa 0x15b62b3856d0b1a 0xc021dec5e10779 0x334473487d82ae) (w 0x844ef4af78856 0x2bda57cc4c11112 0x12f2404c0cd1012 0x1dca57bc1c3039a)))) (q (q (q (w 0x5fc5374afb810e 0x244e0cf891295fb 0x14c429a83bf0a31 0x14660bc8a70877f) (w 0x2b8621588cf15c1 0x1cee3c0885b0e75 0x259242dc79d08c9 0x7c41bd49658366)) (q (w 0xe40b981d915ff 0x80417941d983ea 0x1e5a581c26b1603 0x2c16421867f0946) (w 0x1512583c0591129 0x133425e4b098856 0x212c25188489617 0x2c360b9879e8947))) (q (q (w 0x1c1a587c4d50e2d 0x3a588c4df09aa 0xe3c3154b13866e 0x1c0a51eca3d0c3e) (w 0x2342381c4e709ca 0x12a425048d1818a 0x2c5e10481ee962b 0x243e43f890f0c6d)) (q (w 0x21fe43f889d0c75 0x40a44ec4df0c8d 0x132457a4b19808a 0xb3c165871c95eb) (w 0x234621688d09637 0x1c1a398c8550e61 0x2c7e2738b1d89b6 0x1a12590c3510979))))))))) (q (q (q (q (q (q (q (q (w 0xafc3a84a5b94b6 0x31438b4b238cca 0x161c4e94b258cca 0xa7c0eb82f0964f) (w 0x16043b185a90b66 0x29c60be8a7083af 0x1ed40ee81df0575 0x75e15a80cd03ae)) (q (w 0x77e24484850a5d 0x15042a28359060d 0x160c0ed859e8577 0xc1e1c4896083b7) (w 0x2b021acc03301ed 0x5c2242c1711536 0x11ec43045458476 0xd4079459f8ec2))) (q (q (w 0x2ca604080f29583 0x2a42143c2871311 0x1ca4c4c27d0442 0x4ec3094b2b8052) (w 0x88c1534b2d8266 0xb341648a28965f 0x1ad4137870a9663 0x2cd604080be9667)) (q (w 0x1ea259bc1330cb1 0x1ea6347872d0df2 0x2ce63a5842b0e29 0x102a59dc11b0cad) (w 0x70c0b8440b885a 0x2cfe08d8654967b 0x173a5a0c0c30201 0x102e205811b164e)))) (q (q (q (w 0x196c022811b1599 0x2c9e36586fb0cea 0x2d0e21687e913a5 0x2d1608d81250c25) (w 0x1a124e9c9d3164d 0x1ed43424047808e 0x275430a4b478db6 0x123c0b849d5968a)) (q (w 0x2d2608b865c968b 0x19a44e985b10cdd 0x17645938b4708c6 0x165c2cc85a90ae2) (w 0x1ec32c45978082 0x1bcc37f86730e1a 0x78c27381630d92 0x2b320f1c0410b2e))) (q (q (w 0x1c9c32e82b90b26 0x78c366867710a6 0x18820f1c04110ca 0x1c5a2c9c6131686) (w 0x2b822cbc6651686 0x4e43764599824a 0x48431d46698c92 0x4e43194853824e)) (q (w 0x46c31849d3824e 0x4b43274acd8242 0x5c2566cacd0c66 0xfd43854ae18e5e) (w 0x1c440b84b278c7a 0x2d0e1fa86d88e23 0x184a312c62502e1 0x2b465688631026e))))) (q (q (q (q (w 0x2d1e4a681c91269 0x2d2e32683f50ea5 0x19925a1cb430c71 0x2b825a6c751086a) (w 0x4dc3194b4f8422 0x4843084b51824a 0x19625a8cb510c2a 0x19925a9c63d025a)) (q (w 0x20a5aac649025a 0x2d5e07880f707aa 0x233e21588cf0ee5 0xc025acc55d1511) (w 0x1c425adc1530422 0x1bea5aec2d505a6 0x216a467c6c9119e 0x235a42dc041147a))) (q (q (w 0xb0c4c648d788f6 0x1f0c12d89e696bf 0x215423d89531262 0xc1c45347c38772) (w 0x3040c18261010e 0x9064d28240860f 0x143c12b88af114d 0x1f0c21283070482)) (q (w 0xd2c2fc88a30aba 0x2492120c3b910aa 0x20fa183c31913b6 0x1f0e23e85c10bce) (w 0x2154120855d060e 0x219c25e42418772 0x228c56188a7107f 0x157418387c30696)))) (q (q (q (w 0xee442a824102d2 0x90609081d5163e 0x1ce4368842b0b91 0x38c52143078e22) (w 0x9a3e1cb431696 0x2c9c467485586c2 0xb545ad48af8e1a 0xb8c2cf899e919f)) (q (w 0x7544868319107a 0x1284171883c934b 0x14241f149db8632 0xe1c43488890f0e) (w 0x18b24f3c34f107a 0xfd4521877115da 0x290e04c845d1696 0x269412d89db0ec1))) (q (q (w 0x26962ae8b1f03aa 0x8440e982f900e1 0xe7c18384cf0022 0xd3c1af80250032) (w 0x1341c383850672 0xe7e30183e6860f 0x23a418c8a0f0a12 0x15740c184cf8926)) (q (w 0x7544d2825f04c2 0x7544304183963e 0x290c4328460934b 0xf5c1e985d301f2) (w 0x40c188850f0ec6 0x229c01c831307c2 0x48422e8955107a 0x21942e243d7810e)))))) (q (q (q (q (q (w 0x11543af80fb0072 0xe2443483af0106 0x2c2c25e81d107ae 0x276c23e834f0362) (w 0x21c090809908ba 0x15d403841b18916 0x6c4183804d0056 0x95c12c8a2d158e)) (q (w 0x9ec0908099010e 0xa1417a82fb05fa 0x298c23d83548363 0xc1c2678760860f) (w 0x60c0d88285134a 0x60e0ea8241163e 0x218a0d8c0390f39 0x25541c3886907c2))) (q (q (w 0x167c2954241869e 0x1d82142c55d02d6 0x75414289e70632 0x60c58f809908ba) (w 0x22943b041838aba 0x7541a78183009a 0xc342064183963e 0x60e0c189a4850b)) (q (w 0x28f2183c27b158d 0x21944b080710482 0x30406f80150036 0x5ac0ca82f9058a) (w 0x24344cc882711f6 0x97c043855d11ae 0x11745af830712de 0x226c54c4241844a)))) (q (q (q (w 0x894547855d0a56 0xa042ae8a9486ab 0x8941208a8f06aa 0x60e09081d50306) (w 0xe2408187c311c5 0xd3c45287fb0072 0xa0616a89468483 0xe7a1aac0d70839)) (q (w 0x11921cfc319141e 0x9041c488870362 0x268c42d8319107a 0x136c58f87710632) (w 0x6c6090809908ba 0x17f417186a912d5 0xc64507899f0c06 0x6c443042418926))) (q (q (w 0x7543b0808703aa 0x33452341b18aba 0xf143c388cb0e2e 0x23a418c83b107ce) (w 0x2c7c3a886d70ee2 0x48404c845d09b6 0xe7a0d8c1b10aba 0x6c443042e38926)) (q (w 0x6c60ea876103aa 0xeb21cfc16b14e1 0xeb610f885d0582 0xf5e4b48a991429) (w 0xf5a206c48d0939 0xd3c0dc88a50036 0x2c7c1208305075a 0x1d840d881830aba))))) (q (q (q (q (w 0x20fc3fd441d83aa 0x27f4182834f0372 0x12760b4817d163e 0x1274267c1d50ec1) (w 0x60e0c181b1083a 0x1d3a0d8c31907cd 0x6e4260441d89b6 0x171618c8794893b)) (q (w 0x60a2feca450d95 0x2a4a0c1ca670ab2 0x29ca354c98d08fa 0x136c324478782fa) (w 0x138627086468f3b 0x85a3e1c1830f39 0xa04180485b839a 0x26240b8485d82a2))) (q (q (w 0x7ec2cb4863891e 0x28f402081e30b26 0x11740ea885b10ba 0x84443e4041891e) (w 0xd3c1a8821b0082 0x5bc0e78b470a56 0x254c0b9892110c6 0x1f0c4d2804188f6)) (q (w 0x73418041e38aba 0x11ec4908863039e 0x78c089886103f7 0x1f0c3c387c303aa) (w 0x2a645a2892083c7 0x1c5a2c9c2d305aa 0x18ac57b85990696 0x29a210bc1d5042e)))) (q (q (q (w 0x3ec38b806100d6 0x9e2030c4250856 0x14bc29982b7031e 0x175c304877d0f76) (w 0x1fc03084610baa 0x2a7410b8b4f045e 0x1a3c396874f0e9a 0x136c58f87510dae)) (q (w 0x5441cf85930602 0x60c0f1855d0f3a 0x20fa030c24b05d2 0x3c401188a70042) (w 0x2d3c467807f0052 0x49426d8b1f0c56 0x5442c9830100c2 0x60c0f1879d073e))) (q (q (w 0x10d415c8ab880c3 0x1d34332811b031f 0x136c3a886d70e9e 0x21842ae81e300c2) (w 0x1e1c0fd406183aa 0x2e403f822a83c7 0x5440f180931522 0x1e1c02041fb87d6)) (q (w 0x1f0c0f1855d0226 0x3c11c80ba8083 0x2a441f383170456 0x1843e183eb0126) (w 0x212020c041073e 0x2a441f280b90796 0x7ec02081570126 0x10603083eb0f86))))))) (q (q (q (q (q (q (w 0x2692030c093050d 0x10653384cf0082 0x60c02082830f39 0x35446140418ab2) (w 0x67424f4085835a 0x1d7c48240bb82fa 0x133400d88a70602 0xf5c57081cf039a)) (q (w 0xd3c0dc83ad097a 0x75426d8861163e 0x1f0c141804108ba 0x5b40498ab68307) (w 0xa0c020818302d2 0x197c0b840418f86 0xb140a883008307 0x156402084ce83c7))) (q (q (w 0x7ee26287168083 0x42a10bc0cf101d 0x8c5a3422f819e 0x222424787bf02e2) (w 0x984110817d1242 0x10423d809504be 0xa0e02b895484f3 0x21840ea82790ec1)) (q (w 0x254117427983aa 0x18aa143c0410282 0x1b5c3328a9d0c16 0x157420e84db0ea2) (w 0x28f42618970875b 0xf9c24d83191242 0x29045a1809504c2 0x15741d683eb1696)))) (q (q (q (w 0xa1c568804104f2 0x7543b081d510c2 0xa1e02489fe84f3 0x2b5a1d6c0491255) (w 0x1040a583d78092 0x23c496427984f2 0x23e0208279028e 0x23a13cc05712f1)) (q (w 0x254496408f85fa 0x42047c08f0082 0xbf603880770662 0xdba198c1a11519) (w 0x7543ab41d183a2 0x13161098b4e86df 0x240a266c72b1441 0x87c122452f827e))) (q (q (w 0x121e24384c6848b 0x1f6a03dc11b00f5 0x46c46844c7828e 0x165e06d810a8b27) (w 0x1efc00e82f90551 0x16640838a788b33 0x23c2cb808f0082 0x184a020c041012a)) (q (w 0x5c2047c621085a 0x156402041078392 0x6f60de829a8083 0x72633f81150cc9) (w 0x2a1a2cbc2d30e39 0x5fc4a94599839e 0x1cf427187068c17 0x6d454347578eb2))))) (q (q (q (q (w 0x13743a147598586 0x138c38647878e96 0x203e26b8ae08f87 0x27543118b490ced) (w 0x2176215846090b7 0x19720e4c1c90c91 0x5ac28c4863822a 0x21f621585fa8a33)) (q (w 0x267c4fe81970481 0x226e061829c8483 0x1bf2457c4d9115d 0x22be45788c389b2) (w 0x1c5c51e80cd11e9 0x22bc36b87230ee2 0x10bc54248af902e 0x1f0e3e1874291a3))) (q (q (w 0x1b4a3cbc7970cfd 0xa6a369c6d709ae 0x136c39148e38346 0xdec2af80411207) (w 0x24160d98aa28083 0x1d640da8ab10601 0xbd4550873a8eb3 0xb0c562490d85f6)) (q (w 0x25bc0bc88270582 0xc1a495c559044a 0x89449582f50d52 0x1d6439d43078ab2) (w 0xc1c23f8559120a 0xc1e020890d0082 0x97457e821f1441 0x69c12a46a982fe)))) (q (q (q (w 0x1aa417d82f51052 0x1041838ae50916 0x1cec0db8ab084ab 0xc1e020855908fe) (w 0x81c110880f0999 0x20fc4aa44cd8416 0x7943ab86a9869e 0x1cec266825d03ce)) (q (w 0x1042ac8207060e 0x1d3c26b874083cb 0x1cec578875683cf 0x79602081e5060f) (w 0x2baa266c3070081 0x135c39147598096 0x108404988ae901f 0x12f442d84d306d6))) (q (q (w 0x4c00d801f01e2 0x22e40bb81b715d2 0x21c12a855f0ab2 0xbdc107820705fe) (w 0x288411083050472 0x97457e89ed0916 0x794020817f15ca 0x79417d84cc83cb)) (q (w 0xbc06b8b5684ab 0x7bc0e382fc85ef 0x95417d8afc838f 0x19c2020c1e50082) (w 0x18720f2c85313a6 0x9142954255826e 0x133611288fb08fa 0x12f41c181cd10cd)))))) (q (q (q (q (q (w 0x6dc1a7805903de 0x51602781449053 0x20fe215894b1611 0x22be22e80410ac1) (w 0x241615482cf0909 0x1212486c14f15cd 0xc42242c905035a 0x193a226c313089a)) (q (w 0x281a482c0db01aa 0x95431d492b89ee 0x252e59d867084ab 0x255639d8aa50ead) (w 0x9c264806b075d 0x1640f783830ebe 0x1d5c0db834f097a 0x6dc57149698e76))) (q (q (w 0x22bc22e89689313 0x7d451149698ec2 0x26661db850e931b 0x2a6418885230442) (w 0x2c1c39584c908fe 0x1d7c25e84c115ee 0x1cec3ab84d71446 0x25a4010801b0046)) (q (w 0x3c2291c761115e 0x1df4240472b829e 0x12062ee85d70b76 0x119427a84f10efd) (w 0x49c32744818902 0x19ca2ebc94b0266 0x19ea3bfc6df024e 0x8624a5c6e9024e)))) (q (q (q (w 0x279e44a89db95ee 0x23aa4ffc00b00e5 0xc440b88221076e 0x1d7c26484cb08fe) (w 0x1d5c25e84c1160e 0x6c010873b0f02 0x1cbc3b088af0046 0x19f2291c9690a46)) (q (w 0x2b241bd48af89ba 0x1ba426e86ea91d7 0x1c0e381837a92d3 0x281e4448ab103dd) (w 0x1efa13ac2751601 0x6dc50347bf80ae 0x22be457867a940f 0x290609d81390c21))) (q (q (w 0x1872521c5e708a9 0x291659686570262 0x291e1a589931195 0xe12538c11f0c79) (w 0x3743c44a7388de 0x29e60d982aa8f13 0x17a2290c5211331 0x103430145e9869a)) (q (w 0x180e1da8800881b 0x14021cfc913073d 0x11122ffc8970bfe 0x244e2f385c1116e) (w 0x5124ccc12f0c21 0x4d43094a858122 0x26643184a878256 0x253e06e894e9333))))) (q (q (q (q (w 0x270a546ca010ea9 0xc941f14a8f8366 0x2a4e3978310864b 0x12f254ac8890219) (w 0x2a1c4cc4aa383a2 0x2a1e43f86b29333 0x1d2c386833b0e35 0x238e10d88e28677)) (q (w 0x2c44552c4d90e89 0x104c0fd8714956f 0x7ee30488390676 0xcee09181190c25) (w 0x19da309c0cd0825 0x2ae65a8864115aa 0x1baa3bfc77f0df9 0x2b0e33e8721024e))) (q (q (w 0x195c31d81150ce1 0x2b1608f8630822b 0x11ec1b585e708b1 0x2243b34ac7924e) (w 0x122c4d54ad595ba 0xc2418584549357 0x8be048822e95af 0x4d43114add827a)) (q (w 0x1baa520ca410c82 0x138c3744ae389be 0x2b9e57186de8dd3 0x249c23d836b1485) (w 0x1ba637486de9487 0x2c065888ab70e09 0x11141d883390821 0x11ec26185e70b82)))) (q (q (q (w 0x10462128757124e 0x1bb2222c6df056a 0x111420884d9056a 0x290c3ab44119602) (w 0x11142af8410888b 0x136437d44119602 0x104620884458e2e 0x2b1c521848f0ad1)) (q (w 0x104458089271336 0x16a440444118eae 0x1c32404c5810b83 0x10444cdc75109b2) (w 0x2cb626c87508823 0xdea562c1191589 0x2d1625e8b3b836e 0x1b7c33981230c3d))) (q (q (w 0x5b42468972968f 0x46433b416d8916 0x175e2eb86e30cba 0x249a405c80b01fd) (w 0x104458087570a9e 0x290412a86e28823 0x11ec18b89f084ab 0x2cde59b86de9693)) (q (w 0x1c8a3d6c7ad0dd9 0x21141bd48c39186 0x18cc095864e9697 0x1d5a08ac115158a) (w 0x1bb2562cb01158e 0x2c942ed47b38f66 0xdea2edc7450cfe 0x34440f4ac789ce)))))))) (q (q (q (q (q (q (q (w 0x34606887f4964b 0x29e258ac17b1629 0x2d3e112896d01d2 0x2d4636484d90dad) (w 0xf3448544118822 0xab45124b57878e 0x2fa5adc2ef03ea 0x2d3c2848a4d001a)) (q (w 0x28541558a99157e 0x3a416480ef059a 0xc442368b2512ca 0x112c22789ab116a) (w 0x3658081b5158a 0x3a61b58361105d 0x290c0748b5708a9 0x1044580800d15ae))) (q (q (w 0x5b45a48912801b 0x2c04006875708f6 0x235c06a84cc801b 0x10445808ac5001a) (w 0x3a4381400d8ab6 0x290c5ab84550822 0x360068ad71602 0x3a6327812f0c29)) (q (w 0x1bf2077cb5b05e5 0x4cc391416d966e 0x49c33644118cca 0x249c58044cd8d72) (w 0x363ab800d0a9e 0x1c2a074c33b01d1 0x137c3a4433b9132 0x16bc2d847038e16)))) (q (q (q (w 0x2a5c4b5482f91a2 0x16bc3dd48998ad2 0xdd43cd45af853a 0xddc231437586f2) (w 0x1fbc2c385d30202 0xdd61ba84150b9e 0x98c132821b10e9 0x195a2e7c17f13da)) (q (w 0xae441a479b8286 0x185e3f9861690eb 0x1fce0da8a9f0981 0x2292468c33f0ff5) (w 0xa407948d7809a 0x226621e88989227 0x7d4493cafd06f5 0x4024d5c2f11472))) (q (q (w 0x27d606189f50eca 0x97c1f2823b0791 0x146211dc53d0aaa 0x1f42df43c98332) (w 0x136c3a6407d8782 0x1d6c05f43c18d56 0x1f1c18845bf81e6 0x2dc3ad80788d57)) (q (w 0x1ae03580fa9487 0x11d24c5c0db1315 0x73c07d4ac58802 0x3ca0e8c4d303a2) (w 0x2252592c029019e 0x2ac0414b37836a 0x3e407b83d10472 0x35415482a7002e))))) (q (q (q (q (w 0xcb419388ca8157 0x1b8c217879a854f 0x22540b843278856 0xeba3cdc1b31476) (w 0x152c0f74b4980de 0x171e2e38416969f 0x2a1a5abc21d0dad 0x1f4c1bd4a87921e)) (q (w 0x1e7e3cf837a96b7 0x3ba56ac11f15a9 0x2ccc36f40ef836a 0x2c0423d87569667) (w 0x239e21788e696bf 0x196258bc1ab162d 0x3144c74b618232 0x2b062278ac0931f))) (q (q (w 0x4021d4c3a91199 0xb14154477b8ef6 0xb0c1038a2496c7 0x1d8c0804a25834e) (w 0x2d9e1cb846296cb 0xe125b4c42d0829 0x12c420a4b6b80a2 0x31c5b444b18a8e)) (q (w 0x155c291872296d3 0x97a5b6c17f0aaa 0x1cbc54d8ae1047a 0xe44494b6f82f2) (w 0x23842d987630202 0x19fc08c825f04ca 0x1d4406082a301b6 0x199416186ed16da)))) (q (q (q (w 0x1cea151cb6f059a 0xa8c460847f0976 0x5fc5b781cf038a 0x25525b6c7e10547) (w 0xa8c3d0817f08fe 0x2a6c41247a1834e 0xa8c0bc872f0f42 0x1e8613082a396da)) (q (w 0x7b451b81cb15c1 0x6cc1518825847a 0x6c3f047a18f42 0xa8c0d987a103e6) (w 0x1062ae80408547 0x29ba3d0c0db14f1 0x2b8415182590332 0x7cc025821894f3))) (q (q (w 0x2dbe0d98b6d94de 0x96453c827b02d6 0x1d9c177427b8546 0x69c41282a494f3) (w 0xa8c12c825704f6 0x4643b7427b84ba 0x5c40fa82c10dda 0xab439788931446)) (q (w 0x6c33280c10cfe 0xaac13d817901aa 0x9ee15180870f42 0x1bb433f81230fa9) (w 0x7d451080550c56 0x7cc0f680390096 0xab413d821f04b6 0x9ee15180870e5e)))))) (q (q (q (q (q (w 0xa94154825b1039 0x9ee0d982a304f6 0xb82151c2b50b29 0x96c4f742e18556) (w 0x27ba170c0b905c2 0x1baa13ec2e104fa 0x1b1a170c6630232 0x229a2cac6d904de)) (q (w 0xf5413e476f8742 0x2c2b4831107a6 0x2ad400c81f300e6 0x11d41b0876f0aae) (w 0x10040b88a6b0742 0x8340298209041e 0x9f41a7886084fb 0x9f41d089d684fb))) (q (q (w 0x1c5c06686d684fb 0x1dbe42986e287ab 0x1e864c581b912b9 0x26023e2c7c5131d) (w 0xeba40ecabd100a 0x6dc2604825865a 0xd2c57c4853869e 0x1d1e26a874692bb)) (q (w 0xdea4c5c14f14a9 0x22442849d783e6 0x47c2de4a5584da 0xcd445645bd84da) (w 0x1aa19ac0b50172 0x1594211406b80de 0x1643ab45658842 0x14a418684d2915b)))) (q (q (q (w 0xc141ef853d097a 0x22b452f8b150952 0x6cc12b822502d2 0x72c5b74257803e) (w 0x95c12d87e114de 0x1c5a12bc0410036 0x48432245298bb6 0x1dba2edc67b0e3e)) (q (w 0x190433b876f823e 0xd7c53e41e583ca 0xe14238885e915b 0x29f6049811488e3) (w 0x2be63768b2305e1 0xe9a1a4c3490979 0x296c33b43a7915a 0x1ef406a891296df))) (q (q (w 0x7ca5b8c1130bae 0x155412d81b304ae 0x28f41c9872284af 0x28f658f837a8727) (w 0x6e44304b7384ae 0x3544324b7584ae 0x73c1544b7781be 0x12a41c381710036)) (q (w 0x12f424e847f092a 0x12345ba8861069e 0x95c5b9821f044a 0x1274508847e843f) (w 0x2dcc12d8225069e 0x87e12b8861043e 0x27f4452834f0609 0xae01582fc84af))))) (q (q (q (q (w 0x199433f80450a51 0x1b7a17ec7070ea2 0x21cc0b8448d89be 0x2a043ef44958326) (w 0xe1224ec14b041e 0x2c22294c38706be 0x182414e861309f2 0x3342c085a91072)) (q (w 0x12aa27cc42b0f6a 0x87c13044998932 0x8c00d88a4843f 0x2ad445382aa84c3) (w 0x14dc2a688268957 0xdea309c2250a1a 0xdea439c17f163a 0x16cc51c82f1131a))) (q (q (w 0x19cc08c80ff0ec6 0x30406a80db0cb2 0x10436f82250556 0x29c4339498d810e) (w 0x21ce439875694e3 0xab44c681b91601 0x1c1c43988bf104e 0x229423e4873844a)) (q (w 0x6e400e80250c26 0x10b44b0461392de 0x239c37885570dc6 0x1b8432b80ff0b02) (w 0x136c1bd48bf8ce2 0xaac00d81f3131b 0x1d9c33f4b09844a 0x29f445f8b0905de)))) (q (q (q (w 0x30406a80db01be 0x25bc13286130556 0x12ac1c4896d055a 0x118a309c087044a) (w 0xdec4fb8a390f56 0x7d423c8a810742 0x6c010838905e2 0x45223cc5d30b66)) (q (w 0x10b423147679522 0x176434285570cee 0x1eae2da85b911ce 0x7d4473ca8106f5) (w 0x19d43d582f11472 0x1d8c07f867f120a 0xab4112876708f2 0x354060838912da))) (q (q (w 0x187223cc0df01b6 0x22fc08b85d70742 0x37c23c86710cae 0xab406080d501b6) (w 0x894255838912da 0x11e63098259010e 0xe1c23e83e111a5 0x91424881708957)) (q (w 0x12ac0be849b0a1a 0x71400e8025070e 0x184c23c88c111f6 0x20820bec96d044a) (w 0x23040e284951532 0x91611e8193044a 0x894286854d0a6d 0x2a6455788bc88f3))))))) (q (q (q (q (q (q (w 0x6c1c384790936 0x64c11e82450046 0x25b40be826304be 0x5f60208873044a) (w 0x27620c9c21f04b9 0x41a10fc30b076a 0xa441804107891e 0x45c30e42458426)) (q (w 0x97607486570ce2 0x1dba131c373156d 0x55c12244798132 0x916183876082af) (w 0x2b02183c13f1649 0x56413e415582aa 0x123e08f8a5484fb 0x87a015c1690055))) (q (q (w 0x58c0d2421f861e 0x69608c89f482c7 0x1e6a17bc16f05ed 0x5a40e3430f81b6) (w 0x12562968522838f 0x71a187c055061d 0xb2c54c41c78412 0x223c33642cb859e)) (q (w 0x14b640287c08957 0xe0a29bc2730f05 0x12622a6c75f0bbe 0xd7c1a943298652) (w 0xd7e00d802a86a7 0x126600d801f1325 0x177e56688630c81 0x1eda309c0c506e9)))) (q (q (q (w 0x1ada3b3c2b51012 0x3ea31fc63f0112 0x386070876f802a 0x273a168c2d112c9) (w 0x19c23cdc9bb033a 0x19d433786851286 0x1bec06686c88f57 0x10b43f246738ce6)) (q (w 0x1f960c889108f6f 0x201608980f70bad 0x1ac2255c4ab0d05 0x9bc3a745958b2a) (w 0x1d3a358c6c10dda 0x9bc4c0480989b2 0x218e15a8ad49043 0x19c433f82050c29))) (q (q (w 0x10ac38647ab8f56 0x19fc022870690e7 0x22f601c87ca911f 0x213432a82bf0db5) (w 0x38607080f4909b 0x118a37dc8730df5 0xad43f5459b8b36 0x21ce0bf8ae88fd7)) (q (w 0x41e25c81070981 0x1dc03a814f0ae9 0x270c24d84c080eb 0x2544011802102ee) (w 0x16c087810d012a 0x15d602d89e68973 0x15d40d587e50431 0x10402d810f00de))))) (q (q (q (q (w 0x22fe26b87428aeb 0x2542ba48d38ea2 0x84141834f1386 0x1d5c02d873b1502) (w 0x4bc31142838ec2 0x4be522865d0dc6 0xe3e376838f0dbd 0x10c22bac1b716d9)) (q (w 0xe362308465071a 0x10c614d81bb02c5 0x23ee104820d1451 0x19ac0ab4905949e) (w 0x7941628acc9223 0x273c424496d8cee 0x75444687af00a6 0x5ec45742998532))) (q (q (w 0x2cc416488fb0532 0x7c4029884a8f5f 0x2cc447d82990f5e 0x25b42af81150592) (w 0x1ebe0b589048533 0xa6614c89671085 0xa6408a8acd1505 0xc041468a268533)) (q (w 0xb041618a289093 0x212610789111092 0x14c446c01900ed 0x175c40b83a114d6) (w 0x22be08982991092 0x175c457827d102d 0x44c14c88490cf2 0x1ebc59889648533)))) (q (q (q (w 0x45447047af8532 0x18cc13b86710c9e 0x6c440b48498ce2 0x16ec42484010126) (w 0x19c415f87bb0c1a 0x1a0c342864f0082 0x1eee58286808c1b 0x11242b4855b0c1a)) (q (w 0x20ba306c4250cf2 0xa641bd482f843a 0x277433780e909b6 0x21ec33884ab105e) (w 0x19fc2ad855f0d06 0x1a1421b8675084a 0x19e42b4864f0892 0x2c14340860d0cda))) (q (q (w 0x135436a40e98f2e 0x8fc05b42998dae 0x6c1544449817a 0x31456986548c1b) (w 0x1b7a062cacb0d96 0x186232ac6590566 0x1992340c6b30246 0x1b7a424c67f0232)) (q (w 0x135437648af94e2 0x2416404870a91f7 0xf92488c8a30019 0x18ea4b2c3b707f6) (w 0x259e31886410266 0xc424b6c12b0cb9 0x1b1a302c605054e 0x9444b7c039161a)))))) (q (q (q (q (q (w 0x161c2d187cb0ee6 0x119427885349327 0x2a1c4c985dd0c02 0xdec31d86ef0d66) (w 0x1bbc1fa86ed09b6 0x1acc044845d08f2 0x2af44b749938c76 0x161c2d187cb04a2)) (q (w 0x13430e496f8112 0x1bb41c787b114d2 0x25bc2ee84650712 0x1bbc1fa89930dc2) (w 0x117423c8a870d66 0x13c4376438f8c76 0x13c61fa86010a6a 0x944002832300f9))) (q (q (w 0x1f2c07f809d0136 0x13c42c385790b46 0x1b94232846106ae 0x11e41fa86890dba) (w 0x942002c08908ba 0x161c2d187cb03c2 0xe3c1bd80050bba 0x1acc377863b0112)) (q (w 0x13dc4af4005950e 0x26e26d86ec80fb 0x2cba04ec01d00f9 0x68458943238582) (w 0x18ac091867e86af 0x1a04336438f8dda 0x13c61a7883a88f3 0xccc18845798632)))) (q (q (q (w 0xa446443339276 0x1a0629c81928c03 0xf6315803d0cfd 0x1a264c087650ee5) (w 0x1b7633d81d70e25 0xdc0e9836b01ed 0x1b961a788f2806f 0x1d961a58adb1149)) (q (w 0x197a3d8c059151d 0x197e37386790232 0xd0c0168ab5004d 0x198a33cc04d114e) (w 0x136433248c989aa 0x22ce0b588b291e7 0x214a49dc0591319 0x198c3308ae90936))) (q (q (w 0x136c26a84d70ca2 0x19641c384d90cb2 0x136432c893b09b2 0x19441a788c88ca3) (w 0x194633284d90cb2 0x127e24f819f12a5 0x68619b81a10959 0x196219bc3191601)) (q (w 0x166425d48f391e6 0x13bc27a89288b33 0x24a6024810889df 0x1444bc493b819e) (w 0x27c41f089e092bf 0xc3c0d9888092df 0x81437548818fc2 0x14a418849938c52))))) (q (q (q (q (w 0xc96192890a9377 0x276624580570b89 0x26ea09fc13f1275 0x1a8249dc319141e) (w 0xedc49d49bb8282 0x11ec44249dd924a 0xfd42ae874893cf 0x27de26a874893eb)) (q (w 0x2a82513c4d50e9d 0x28e60da85991562 0xf02069c0d30fe9 0x1cfc26c87090af2) (w 0x9221e0c74d09ae 0x1d1a147c07f051e 0x20321e0c74d0782 0x941c34709846a))) (q (q (w 0x22ec46a84c08e7f 0x6740c884a08e8f 0x1d361cc87748323 0x2acc15281cb157d) (w 0x2062406c17f03da 0x6d4376817f0b22 0x1044ed48bb8082 0x2acc51b817f03da)) (q (w 0x6dc423801f0096 0x28ac0e6883691ab 0x88457e819d167a 0x5fc02086e71466) (w 0x5fc2ba49db91aa 0x5bc1154a458082 0x276c1e488d5148a 0x10434c8afd1176)))) (q (q (q (w 0x10402c86989177 0x276e26c86ec91ab 0x235602088d51035 0x211426c83190dbd) (w 0x70c3768219033a 0x5fc46a81f1108e 0x12320cec0410d32 0x12c4238025114a)) (q (w 0x10434c88bb0dd6 0x136c3d9819d833a 0x18f426c86488387 0xf4c1e3850e891b) (w 0x211610d8ab28d33 0x19141bd85790c79 0x135c26d84d90c8e 0xf0246ac64909aa))) (q (q (w 0x10ac1514a319462 0x109c21488148547 0xc441898b6a902b 0x14bc4b34a458eba) (w 0x290432089d305d2 0x83c3ce863492cf 0x2272198c33100e2 0x128418b89c9074e)) (q (w 0xae441843a78c7a 0x22941d38173106a 0x10431b83c1043a 0x18d426084e0874f) (w 0x11fc271863d093a 0x3041d683a70c8a 0x18e408780870042 0x43400a833101b6)))))))))) (q (q (q (q (q (q (w 0x270c31a43318092 0x84020864509ca 0x227431e43a7821a 0xcc41d388a5129a) (w 0x1240868021075a 0x18ec0898631159a 0xf02198c64112ce 0x23c23043a78b82)) (q (w 0x22446a408f918a 0x12462488544875b 0x280a270c5110781 0x2b641e0451183aa) (w 0x14ae29583c08a8b 0x20ea286c50d0781 0x1d222e0c3190046 0x5f423f84dd1492))) (q (q (w 0x1d041b980230f62 0x72c57745c18b82 0x2c1c4da82a91512 0x1c0c0da89050b82) (w 0x23ec37545c180b2 0xe8413e888c8c63 0x197c12e805314d6 0x13641bd86df0226)) (q (w 0x1bb42eb811509b6 0x12b40cf80be84fb 0x2d8436f419f8342 0x194408c827c8343) (w 0x12c232fcb050c6b 0xdea258c8390c12 0x259c31d47039236 0x29440118b288e83)))) (q (q (q (w 0x1f14332479d8032 0x1d4432487170d82 0x47c30847c58cfe 0x48c31946118c2a) (w 0xa7209ac611026a 0x10c2308c0cd056a 0x10c60c6821d04ce 0xd5230ac04b11f1)) (q (w 0x106a1aac34d0882 0x17a61a685e90c06 0x17a421b87f91351 0x180e41b83c08bd3) (w 0x1a0a319c8330541 0xee41e047f994da 0x8ae27b822a8773 0xf02110c2210781))) (q (q (w 0x147c1e042238446 0x142e28583c08a3f 0xf02287c50f0781 0x13dc292447b88f6) (w 0x149e27b85268a4b 0xf02182c4f70609 0x14241e045058a0a 0x140e28183c08a13)) (q (w 0xeea114c4f70451 0x6241e043bb89ee 0xede1db83c08313 0xf02116c4f70459) (w 0x13dc2414225844a 0x20c645183c08907 0xf0223fc4f708fd 0x13dc48c48339262))))) (q (q (q (q (w 0x20de49c83c0906b 0xf023c5c78b0781 0x179c1e043d987b2 0x17de2fb83c08bcf) (w 0xf0228ec51d0781 0x13dc4b54839926a 0x1d563aa83c0911b 0xf0234ec69d0781)) (q (w 0x13dc228440f881e 0x22764f483c088a3 0xf02451c4f712e9 0x27341e048c5925e) (w 0x23ee27b89f891f3 0x106248cc4f713d5 0x28b41e0441989ee 0x24be27b8a9c9237))) (q (q (w 0xf02498c9950781 0x22c41e0493593c2 0x24e64b183c09163 0xf0249fc93f0781) (w 0x25341e04917922e 0x258e53183c0929b 0xf02251c4a30781 0x13dc120459f8b3e)) (q (w 0x146627b85188483 0xe7a290c5210781 0x341e0439f89ee 0x1dae3b583c0801b) (w 0xcea4b3ca8d0781 0x23041e0433b89ee 0xf2627b83c89183 0x261211dc4f70475)))) (q (q (q (w 0x28cc1e0496b89ee 0x1e8627b87a092eb 0xf3a0bec17d0781 0x13dc4a243cf89ee) (w 0x95e27b8256928b 0xf02488c9110781 0xc8c1e047678ece 0xcce19983c08647)) (q (w 0xf024c2c9e70781 0x27741e0496f92de 0x25964b283c0932b 0x22623a3c4f70e8d) (w 0x1a641e044f789ee 0x197e32f83c08d33 0x1c8a1e0cb5f0781 0x5042c4489989b2))) (q (q (w 0x26d4245830e9353 0x255c51c81b501b6 0x1f82187c1b501b6 0x1f7c58042f985f2) (w 0xbe606d830f05f2 0x24641dc87311101 0x862187c0db1516 0x14bc17c8857112a)) (q (w 0x15406d82a9059a 0x15417c8b4f0366 0x36c0d982a90556 0x1c443db86428917) (w 0x220439a8b1b1456 0x15544768651112a 0xab424582d1059e 0xbe415489b5061e)))))) (q (q (q (q (w 0x24406d80550366 0x185c2d842cf905a 0x1b9c13c881a85a3 0xf1c236845a85f3) (w 0xd442108423097a 0x1bc432b85b10dc2 0xc3e0db82cf0d8e 0x3ae1a880eb0841)) (q (w 0x118c1c885790dbd 0x1b8c07586e1064e 0xc3c29781430c3a 0x6dc02a86f1020a) (w 0x30443a865681d7 0x16a4075881f0b12 0x94c2d0859d0bb2 0x1bc410e82f9010e))) (q (q (w 0x5dc0b982cf0d8e 0x3ac23d8a0681d7 0x1544e240eb8c62 0x94e25c86e8820b) (w 0x3ac4b480eb0209 0x94e129896885f3 0x207c01188a51035 0xbe4089825300aa)) (q (w 0x4ae095865084a7 0x16c45280251025 0x16cc4018abc85f3 0xc9e5878714861f) (w 0x1ca142c3090509 0x15643594391815e 0x1ae409289c088b7 0x155c266845a88db)))) (q (q (w 0x46c336445b8d4e 0x194c2af86a70d72 0x1acc08c89c08917 0x2caa245c6530916) (w 0x122a30bc48b0226 0x11bc59a46438052 0xb4c53d446f94a2 0x1acc18384cc8ca7)) (q (w 0x2fc3ad806b0ca6 0x1ae24581130d76 0x133406781131265 0x1ac03f8a7b0d66) (w 0x185c321807108de 0x1ae24581130d76 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193138595101796551330933891078),(2,5030619471559233034823523358998559),(3,10847144907794660253719),(6,121510666289266),(21,6494033124652429222030),(27,507612242114560930430376452250),(30,711647913478316047),(32,1581239),(35,9298167906338033598497),(48,7969817691493806317713),(53,455616946227169193365871181857),(58,515043206896254627164032450700),(61,2535548817783202240660741470543901),(62,842273197286178931),(66,106115422855325),(71,871575679870109442291643645984),(77,12885426223),(78,842273196212346995),(85,990911227651121309),(93,1040455771018895529),(98,8043618172539943247899),(100,123615100291544634567647238),(101,122407096840658888262115334),(104,102815008792729),(105,120407194837145),(112,544759510679549847462653173908),(113,309514329630138465305336471574),(116,1013431425616298014),(117,623991602350252345038725373984),(119,96722736381154319414001696),(130,1058472368484507807),(131,1058470170803470504),(138,864778000343957537),(149,85766269313049),(151,1008911880117420065),(154,711652313672458273),(159,87421711728785),(162,788217356233130129),(164,123705729687694),(166,1013397337400287374),(170,8301958157414907936913),(171,869298093518168209),(176,123617129618052973334986786),(177,32040223802814887383883816),(178,194620672491619),(179,14905419600110310195234),(182,8265069192108703334433),(187,129204361674911),(190,102816619053134),(193,810742502202245148),(196,1139545409791606890),(199,309521584070576445756839034909),(200,127006882013353),(201,1121499123901980838),(206,127005874454574),(207,74961997971732838896312468),(208,7600923335263932129311),(210,19647221500728248306376718),(215,1139539913509134509),(216,127008090218646),(222,11585046203638290464813),(225,105565398114368),(227,6457139636505010118798),(228,711654513232969761),(232,76171071383316655280201876),(235,37782289463144991374442527),(236,3288653839),(237,10588683330128273858582),(239,206716307021912),(241,7121285486749087408281),(242,1008911880251703329),(243,16644882552),(251,95667175825457),(253,8458388797232750554108603306311706),(266,864792845160399020),(267,113810192195741),(271,139102919499930),(272,100617462112370),(273,102816485367922),(274,102816619585650),(276,100067639189619),(277,102266662445171),(278,102266796662899),(279,87971601817753),(281,114859759342597481028821024),(285,75264192533139554221342835),(288,1117019716349190259),(290,1884336),(297,76169411005197292594004023),(298,1008911879848984609),(299,1040445324517294195),(302,864778000343892001),(304,15503843483),(305,1917007),(314,11806461178465904492561),(316,1040456872140988566),(317,102816619552880),(318,864778000343236641),(320,1026926830597505181),(321,15436341403),(322,1117015867454496920),(323,120407261962385),(327,75264635128894884081279129),(332,15704997946),(337,309514329630111447007919161370),(339,1058466323519627465),(349,517249969260297448407461202620828797698114),(357,1139535512979595432),(359,12550791327),(360,37782326473739374294351901),(368,8633941003393546067999),(369,1117019716349190294),(379,8080520676133223768216),(380,1040445325188653215),(382,5111746641952664444013529019047968),(385,32040223946947669793529928),(386,15705333875),(391,11843327641718031310870),(394,1121523315976560841),(401,869297544567668850),(402,1035946675645587662),(403,15705260122),(404,15637995687),(408,8264843990136363687960),(409,8671010171516301705330),(410,564567458592767445992035500180),(411,15705366727),(413,9298276019114752237646),(414,4612122915974116933661),(420,129758144340138),(425,1053962173599563979),(426,8412701701392563765405),(427,15637545097),(428,66497856833787026402918545),(429,55616786528941771532173456),(431,6494033124652630605969),(433,129207784546474),(439,105562780344367),(442,29319845736435318991872026),(445,1425454),(454,8276094665860160089353458796740640),(455,864777999538323489),(456,537328847096122236276697055372),(457,123159127916625),(458,15436873824),(463,8523413677836462268531),(467,1032479775902164654429017956383),(468,4462647634005372157630106764968076),(469,123159329751184),(470,83566574952471),(475,14295916658),(476,14698569842),(477,119860996235379),(478,8276139231400080858977336694308914),(479,931043344219167655751412285492),(480,15235399794),(481,10884029392041627942946),(484,6863013051470286495859),(487,1135043461982658675),(490,981886980864598043),(491,100616052662417),(492,1139527814250438770),(493,1026940026213752974),(516,1026944424662892697),(517,32342344752912628957028366),(518,1117019716349272262),(519,986407079543119986),(520,1008892085954682913),(524,121510196109427),(526,16643981359),(536,427413762655321143917864083924467887513646),(539,1026944424931451080),(540,1026944424931451097),(544,1026942225773822109),(545,1139536064883155144),(546,14631419994),(548,7969808679346279465096),(550,76472970792327787375550618),(552,1121516167875862643),(553,1139536064882999453),(557,139100435169313),(559,123616834470152191827386402),(563,299616551934913576221182001177),(566,1008906375713267729),(568,8006819281975267950734),(572,7084369466307731963937),(573,129208120270962),(574,15705358563),(575,15436898419),(576,36574175444400737622622240),(577,129757607059571),(578,9335079424828693086362),(579,277331515939561726010775109666),(581,100066027552801),(582,13825671192),(583,2398324453952106733582),(584,134702188298408),(586,126456119107681),(588,1026941125591105679),(590,932351237483126929),(591,1117019716349010086),(593,113260301795358),(594,571996609764109550677930729494),(597,9150449851754554531870),(598,136355079848104),(600,126035128862779262621941786),(604,1058459723630903455),(610,869293696008462448),(611,106113543643278),(614,8264961087019841667105),(615,1884207),(616,138554371817644),(617,138554371571884),(624,124258908258418),(628,14610325767817192390702),(631,37783101264017565484982304),(632,129206509420719),(635,8523422706478743789683),(636,2535585955985303143781221217329166),(637,118761350357193),(639,13651153631026661179442),(641,134705409843314),(642,134705409581170),(643,3579064710499651502097),(644,124808731189362),(645,134155586912370),(646,134155586650226),(647,134154512908402),(648,1040455772629549103),(652,6863017558368448749683),(653,11843327642267988451354),(654,136904366006386),(655,136905640812658),(656,139102516559986),(657,136354878382177),(658,1135043461982617715),(659,1117027411990839411),(660,113813212414094),(661,9298276030114096889970),(662,11843354666614263267366),(663,10671595665),(667,299616551934913580619228512281),(669,15638143161),(674,120410550640754),(676,1117027413668823244),(677,9298023808193931911324),(678,8744783628215493673102),(689,14351864157160289329175),(690,76170591763467142023053466),(691,14315123789751604543522),(692,1026944424931295389),(693,1842008533760098310),(694,4125806661722910743014263376384913609589063714),(695,2547999),(696,3514655),(697,3547451),(698,8670834501990755926182),(699,68917073743777711762178193),(700,129208120107183),(701,3416349),(702,3514653),(703,3121439),(706,932341340804694166),(707,3547423),(708,96218006151325),(709,14647165183078376472610),(710,3187043),(711,3186983),(712,113811198918822),(713,3579078226246335963158),(714,9150449853955188408377),(715,67706967192906584519057504),(716,1135036313881780394),(717,1400672816600842272),(719,15235137650),(721,3547447),(722,129208053096635),(723,3383611),(724,3416379),(727,309521584070553912365539541018),(728,11585118278274758623261),(733,3547457),(734,2398324455051618361358),(735,37887237359087562859652910133361606792),(736,1116995523670302840),(737,15052993570294320398402),(738,8523422702080093708430),(739,1292583126337929242),(740,27808651491856696322809878),(741,3039579),(742,3514715),(743,4685689757393953241241532473016346),(744,11806208973589243494429),(747,1008911880251736097),(748,3514721),(749,8486511167094544711713),(751,8264852999535111446559),(753,136904701657289),(754,76170997623370207697690769),(755,124259646742642),(756,125359426855119),(757,3416435),(758,3449203),(759,3039585),(761,2515308503280075497729613917339700),(763,124259109585010),(764,1058466873409683663),(765,37783396492999085485949016),(766,8265123232005697019962),(767,284755830743754298146871984154),(768,544757696257672149703024877713),(769,1062978720179241074),(770,8670996655769617293516),(772,3416445),(773,9150625516330956480680),(774,103366643761295),(775,3383667),(776,94905288935630121780789279),(777,29319845736435318991872029),(778,7453272829182474403985),(786,810742502202146832),(792,15705047104),(793,1400651923061030938),(794,864778000342982687),(799,8043600154838469697559),(801,819734856237236257),(808,1277980),(810,7600923335263932358715),(815,864778000343646241),(820,864774698855833633),(821,869298644481982494),(825,8043708259925788049435),(828,114363102503057),(832,1121524412870746278),(836,309512515282083774287235506198),(843,940939013525403965817992208413),(844,121510330515570),(846,74962071826278523992588402),(847,12214460470),(848,87971601817742),(849,13825916982),(850,15503851727),(851,12215115830),(852,9298217472873043673230),(853,1026937277300441238),(854,1058459725644046478),(855,309514329630174497402702397472),(856,1116998272918880313),(862,14564114486),(872,837768498281513018),(873,15436562490),(878,4665493998454194643506903682244640),(882,129758144356527),(884,126457663193152),(893,9298140911124588765262),(897,1058448728715903022),(900,8523229028602338467990),(904,981883686357368922),(910,1008905284121591904),(917,56825306493165181198278796),(924,1135006073687965820),(925,1917158),(927,113812742430862),(928,1008911879848075288),(931,581894387828566615445524963443),(934,1058469621383405766),(938,120411020378226),(939,1884366),(940,129204428857489),(941,125359158403281),(942,1026937277300465809),(943,113813011112078),(944,1884334),(945,3383583),(946,1139539913844941007),(947,309519467786282299260091490318),(948,127007553347782),(949,120960977551474),(950,9150621011629736509529),(951,8117414157133615947924),(952,1117015863091658841),(953,10551947470165694996502),(954,1058460275534569670),(955,1058459725644292241),(956,1589806406348177440),(957,19647110820264355939172366),(958,3449209),(959,8265069192108837552161),(960,1884267),(961,36574286124867380446691360),(962,8264979067335235330075),(963,138554170458236),(964,120410416078998),(965,1058473471284658290),(966,124807925784691),(967,129758144315535),(968,125358889861273),(969,36574286124865180886564896),(970,8412692695292820635790),(971,15436333086),(972,8486484160886587252763),(973,1040455770481967273),(974,4624946529148891009929788924305553),(975,1058448727910498350),(976,8670811987840037240947),(977,10604044318),(978,1035907085978312785),(979,711647912471961630),(980,33853022344527157685223464),(981,41875103907943642026640147687741325342),(982,864776897878794299),(983,6899870500373311791134),(984,1035941726299537583),(985,15436611648),(986,10551947470165694996494),(988,15704965174),(989,10604134430),(990,1008911880251637793),(991,113811735699610),(992,11437526296992653131814),(993,138553901826172),(994,623987672972327153182689853522),(995,14027399318),(996,129758144102575),(997,10551974489564368805902),(998,102266998014131),(999,2629947),(1000,309514328670813196232205615135),(1001,1044962122311065775),(1002,19647258394216945615552526),(1003,3121505),(1004,87971601793177),(1005,87971601784974),(1006,113808983597131),(1007,932341340871843994),(1008,103366643802266),(1009,37783212025555599678210098),(1010,100617193595030),(1011,1445708812874547232),(1012,1292586425543950368),(1013,37782916774043986778521632),(1014,118761349963929),(1015,3383643),(1016,29319845736440270149648410),(1017,1058470169864003759),(1018,87421711761561),(1019,29319845686888028321480733),(1020,9150296712870456139806),(1021,127007553347786),(1022,106113543651481),(1023,8264857495984155508782),(1024,1026944424327389391),(1025,3383607),(1026,554663635604325655665584472097),(1027,19647073926779507122053142),(1028,16643981391),(1029,16926990787607296603275286),(1030,69823841746828046554751146),(1031,15033229408),(1032,113812004143263),(1033,932341891634380959),(1034,117269494288334069109948482),(1035,13825720350),(1036,113262583488576),(1037,13825998912),(1038,309519768837001462063827255318),(1039,96218006151322),(1040,96718677800160054364004384),(1041,950373334385942679),(1042,1008925627570028688),(1043,12617998514),(1044,138554237378735),(1045,96217939001494),(1047,37783396492986988307603485),(1048,120410080493682),(1049,623996741871657937073956601970),(1050,981903480251269235),(1051,139103389261938),(1052,1062978720179503218),(1053,113813011087535),(1054,13960339654),(1055,37783211944481459865616416),(1056,128653464576030),(1057,15704768542),(1058,1040432681274695731),(1059,1040432130981970062),(1060,711654510548230177),(1061,128656686170142),(1062,1135009371148263485),(1063,8486340029205837258813),(1064,19647110820264355939139598),(1065,129207784562863),(1066,8154384211972057055372),(1068,113812004274351),(1069,1008893188419747873),(1070,12987070831177367224352),(1071,8265118739953760731278),(1072,1917102),(1073,37781330205429360616488985),(1074,1135030266030686301),(1075,138554371612844),(1076,123159598211216),(1077,792727553399988360),(1078,1116998273120780461),(1079,37783211921949166198521888),(1080,113812742193233),(1081,1058472919918108847),(1082,309502843506551433487194472470),(1083,7121222423158889595028),(1084,129206509420686),(1085,9298275992726473170974),(1086,37783396492999085485940824),(1087,1116998270905163831),(1089,129208120107150),(1090,15772434587),(1091,1058466322848465038),(1092,15772434575),(1093,96216797241383),(1094,1040451375187173491),(1095,927828392173494287),(1096,9335079442422691348680),(1097,103915594293390),(1098,96218677321870),(1099,11585073225236054728730),(1100,15033172047),(1101,11584825526706189361181),(1102,1017933924792713330),(1103,118761148981398),(1104,123708951306390),(1105,837770147146154099),(1106,127007486197902),(1107,13960339611),(1108,1013431422864801934),(1109,7084252354570109820987),(1110,129206643695786),(1111,7600923336368410181665),(1112,1026941121899708530),(1113,105565264421008),(1114,125359426838732),(1115,1026942225236975816),(1116,129204361674894),(1117,1058472918306521134),(1118,10552181678238582693913),(1119,138553901154417),(1120,842273747041992818),(1121,15034073184),(1122,9298217486069330952306),(1123,113812742299790),(1124,128653330358300),(1125,1058466322915647686),(1126,66498742218954119836795020),(1127,869295894763380881),(1128,1040451924406165709),(1129,16913318012),(1130,1245208),(1131,127007486197905),(1132,127007620407462),(1133,136904298872982),(1134,14765744338),(1135,16926990841650492131688462),(1136,11806479192865420607517),(1137,1414228700761129019),(1138,29319698112917294823981070),(1139,11812429870),(1140,127007687565462),(1141,15705358510),(1143,1139539913509396685),(1144,12987052816778052313120),(1145,13825703964),(1146,29319698112917294823981078),(1147,15436529718),(1148,1121520564580032626),(1149,7121285485649173102707),(1150,6863017558368784269427),(1151,120410617757883),(1152,1666456664415027250),(1153,15033172015),(1154,16644685944),(1155,11806461196059701379097),(1156,819708462857895969),(1157,1035946675645563080),(1158,6936682921528952782993),(1159,1116992773347090489),(1160,995408780903792754),(1161,8117288054694580748433),(1162,1121523315976364201),(1163,1121520564311597170),(1164,842273197621723251),(1165,9298276030114432434290),(1166,129207784571087),(1167,8412701696994047139994),(1168,15839617250),(1169,1697892797673570336),(1170,127008090243279),(1171,127005875372078),(1172,720663361889681553),(1173,8486340044054076768371),(1174,10738720918),(1175,1134973634403524720),(1176,1121511768487010418),(1177,720663361889706126),(1178,1017928976990388338),(1179,127008090169494),(1180,1139534963089514610),(1181,8523350638987691802726),(1182,118760544854169),(1183,1139534962821079154),(1184,990912325283471514),(1185,309514329630138468605683433504),(1186,119861331779699),(1187,8412584596255030968477),(1188,129207382007965),(1189,8486367051903113371681),(1190,1058472919582457970),(1191,129207382007967),(1192,113812742340767),(1193,1117019716348870822),(1194,15436890282),(1196,1135043461982617789),(1197,14094483479),(1198,1058471271926030543),(1199,8523422696578978332817),(1200,29319845686869884500394006),(1201,76171477238696330990370930),(1202,117108257243250),(1203,69823878784449526273507442),(1205,6936818044912748806259),(1206,8264843959344669401113),(1207,69823804848835749483831410),(1208,37782916796570231252451357),(1209,8560329705972183711912),(1210,1058473471284396146),(1211,136904701452438),(1212,1040456872140914830),(1213,136904500256972),(1214,1135036313882026186),(1215,14020088505352482938909),(1216,11806479192865622130720),(1217,11806479192865622065184),(1218,129208119681138),(1219,113813011087505),(1220,129207784661167),(1221,65289410557456870878118033),(1222,1425521),(1223,10551947467966604615705),(1224,130306826453197),(1225,8633940996796946661425),(1226,69823436008539760924442726),(1227,53199119357155448965939336),(1228,702645114417717281),(1229,16913121404),(1230,100067235717174),(1231,127558852821199),(1232,129206576603281),(1233,129206509420689),(1234,1916975),(1235,1121530463204868153),(1236,106114617434269),(1237,96722588789153246367678496),(1238,128655074705455),(1239,103916332564659),(1240,1026924631440031901),(1241,12215238710),(1242,102816485294234),(1243,819754099772031030),(1244,129206576603334),(1245,106113543676046),(1246,29319808829436374502596625),(1247,1058449279075868826),(1248,12214255646),(1249,1035927981598785678),(1251,8264961087019103297561),(1252,62871485144761566481203340),(1253,7121294492848293650486),(1255,1040428282691272873),(1256,869296444452053046),(1258,711654512695975969),(1259,93469629595694),(1260,8523418198480466337951),(1261,12885549120),(1263,8412701699742960402574),(1265,96218408771726),(1266,8523404687681248166030),(1270,1040432681274695830),(1271,114363102314671),(1272,1040455772025569454),(1273,58337496812368794716569736),(1274,8633945479504779223065),(1275,136355146301553),(1277,138554371711148),(1278,127008761307302),(1279,62871558931738411075223692),(1280,1040456872476901575),(1281,1040455772629549230),(1282,1058470171944542378),(1283,138554237534383),(1284,129204025663563),(1285,8265136754352538648718),(1286,11437499272096421175334),(1287,15369625702),(1288,127558852665510),(1289,1067464173972308110),(1290,9298217483319410770074),(1291,62871706577752443885592712),(1292,7084252339176946802713),(1293,837756402579406875),(1294,12987070831177165439005),(1295,1121530461661241528),(1296,1026926829993599151),(1297,96768768688283),(1298,106115422871725),(1299,16643981419),(1300,810742502202261534),(1303,309521584107551004197323767858),(1304,1058472919313989746),(1306,102816753819818),(1307,101716571013289),(1308,1135036313881764015),(1309,842269349196808334),(1310,1687726),(1311,1135026963334570077),(1313,37887480728195765903539943364824760456),(1314,8412670174545703067793),(1315,71032804604059206840533146),(1317,1135028616763613340),(1318,972892980448051352),(1320,1026944424327389329),(1321,12987016787981905813536),(1323,990912328639144093),(1324,136355079987368),(1325,9298140884736309698590),(1326,8523233530552564129959),(1327,1121523315976298665),(1328,74961924229792541808378024),(1330,6863017556719449718934),(1331,10603585566),(1332,1058466322915647630),(1333,1013423729169260689),(1335,11812593830),(1337,1013429227063132302),(1338,7121294485151041167390),(1339,1058472916629209118),(1340,19647258430245742634549270),(1341,7121262966551994310710),(1343,65288783476248604570755208),(1344,11812593819),(1346,96217938993297),(1347,1116998272919207993),(1353,116561924391024),(1354,1058470167984726170),(1355,1026944424931434653),(1356,124806650757288),(1357,8412557571359201657000),(1359,111613048217770),(1360,1058449279075877039),(1361,1135036312271011981),(1362,15704342607),(1363,129207314825403),(1364,9298217480571638349994),(1365,68915671624569631903293594),(1366,1026942225169875094),(1369,1040432681274720431),(1370,13960339627),(1372,1008893188151312417),(1373,8671010152272834715817),(1377,8634085138376321482785),(1378,1013430876397371545),(1379,1425487),(1380,15705358383),(1382,711654513232846881),(1383,96768767647783),(1384,702645114417979425),(1387,1135030266232520905),(1390,10671595673),(1391,41875225666782005104206695762565955729),(1392,98967590600816),(1393,128655745998912),(1394,1117019716348993711),(1395,128656686448704),(1397,129204428857486),(1398,106390084321065885076029457),(1399,113811266068650),(1400,129206509240495),(1401,1589834447854518322),(1402,1139539912234213546),(1403,129206173704365),(1404,96723363592960381469196320),(1405,10552217703737335218207),(1406,127005875372207),(1407,96768164479022),(1408,1917134),(1409,11806208971389213605905),(1411,113811198918825),(1413,1058458625931321514),(1416,1687659),(1418,1121523314097250473),(1419,1058442131310518414),(1420,10551893420373096783894),(1423,1687599),(1424,129758144454826),(1425,1134992875521056829),(1427,9150512885652569923662),(1429,7674566196924947480712),(1430,16912449615),(1433,9150512907648506642489),(1435,1058448728514699406),(1436,9298212975316300472413),(1437,15771983918),(1438,1026919682966642856),(1439,6862891410292029530143),(1440,10551803340134145040398),(1441,9150422813660022513722),(1442,129758144315438),(1443,7600923336367873310753),(1444,8265082709507608813729),(1445,1044962120432017454),(1446,1134992875521319005),(1448,13825949754),(1449,7600761203479598972961),(1450,702645112270495777),(1451,837732760126152755),(1452,869293695673106552),(1453,1044962122311065646),(1454,8043649714780571410522),(1457,869297543829495962),(1458,1860004240370647054),(1459,12987016787981905428497),(1460,12765583798203610259485),(1463,9298167939323516395550),(1464,67707963330605609383002145),(1467,1135030263950303325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2525208,get4 s2525208 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2525208 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13435a804b1339 0x3ea035c06b060f 0xa4453d89cb1486 0x122c08986bb051a) (w 0x1c2237c0b10152 0x5140248215842a 0x11bc359886d099a 0x10042038791006a)) (q (w 0x2a424581130d76 0x35416f446f80d6 0x21b407980fb047a 0x116c089855b0896) (w 0x72c16f423d8916 0x8f429784cc8c2f 0x284321848b05d2 0x6c078423d80d6))) (q (q (w 0xa4453d89cb00e2 0x2842458113051a 0x1b9e4ce86b48ca7 0x162439581cb0429) (w 0x1cc52884cd019e 0x1acc11e830700e2 0x44c35d80a10ca6 0x856321806b0916)) (q (w 0x1cc528810f0999 0x2dc04086430d76 0x122c2378113042a 0xa5c0cc8078847b) (w 0x124266855b14a2 0x1ac35d82e9047a 0x2dc04084490c86 0x122c2378113042a)))) (q (q (q (w 0x6c01b86aa847b 0x272c03c8071003a 0x1acc14889d114f6 0x2dc2248081047a) (w 0x1ac2378643042a 0x1ae24581130d76 0x204188801d006d 0x122c08986bb01e2)) (q (w 0x272c48486b2806f 0xde35c848b006e 0x133402780510dcd 0x1fc39582d30d66) (w 0x6c2458037136e 0x17c03180090016 0x1af423a403780d6 0x1aec03280370ad2))) (q (q (w 0x1ac005848b0226 0x1a5425e89ac806f 0x74454080210046 0x116c08980770746) (w 0x1b4562405f8916 0x44c01b80e700be 0x122c035800b0ad2 0x2bc2bb405f8d76)) (q (w 0x18e00585690102 0xd4034840908e9 0x3ca032c00b0ad2 0x18c03280fb00be) (w 0x122c08986bb0ad2 0x24ca02fc06b0016 0x272c35984cd019e 0x1ac004848b0226))))) (q (q (q (q (w 0x2432031c05f006e 0x44c0678109013e 0x18c01b806b0916 0xc0410789b280cb) (w 0x19426686b3014a 0x1ac031811300be 0x1af420c83e480d3 0x18c24580f100d2)) (q (w 0xd841c140af8226 0x344b283110eba 0x122c2208037015e 0x1a4035800b0d76) (w 0xcc4e88334806f 0x44c35d8037006a 0x19426686b30916 0xc0201bc06900be))) (q (q (w 0x44c03f80ad14f6 0x274418040698916 0xdc07d803300ce 0x19426686b300d2) (w 0x44c035805f00c6 0x157c23640378916 0x11e202fc0370c32 0xde01b805f0d4e)) (q (w 0x1a9c359811f0cd9 0x271c01b86370abe 0xde01b86370d4e 0x1ee4351857911ed) (w 0x17e36084db0d2a 0x25ca031c26510a1 0x11ec51c40659472 0x1a60d48aee80cf)))) (q (q (q (w 0x1ae13789230a61 0x1e12780070499 0x2be146829102e1 0x2b1a084ca0113e1) (w 0x4e44b641a98b12 0x85450c86e2842b 0x2b3433b42158e82 0xa5e20087ec847b)) (q (w 0x5ac0c0805515d5 0x294c1f782ba860f 0x174c303846308c2 0xd8613782ee866b) (w 0xfbe32484d50c8d 0x1bc2204c20f0eb1 0x295a224c84d1156 0x1364380445b887a))) (q (q (w 0x11b639784d7141e 0x24c14584070475 0xa2e02687bc8477 0x164237ca6706f5) (w 0xe1c1a7884088f3 0x11e61f0867f08f2 0xe06026875d0701 0xad4245c5550ea1)) (q (w 0x1d844a68860899b 0x1ef22bbc059003a 0xbda2f4c46d0bd2 0x1594433815d055a) (w 0x12f445688010faa 0x21841bf86ed0eca 0x20d42f484db0ec2 0x741b785770036)))))) (q (q (q (q (q (w 0x104043805906f6 0x11e44c3809307ba 0x1d3a17bc46d0072 0x1bb442882770ab6) (w 0x136c1bf83af11aa 0xdec0498041010e 0x261c185830d1076 0xebe17b803908f2)) (q (w 0x11e608980f304b9 0xdec23c836f075d 0x10441d801b0026 0xbdc1e383cb130e) (w 0x3342e342f7870e 0x95c46c8994875f 0xd3c4d242578926 0xebc3b9447985ee))) (q (q (w 0x94423873a875f 0xbdc23c837b069e 0x3ca17bc2f7003e 0x1b3223cc0190046) (w 0xe022b2c70f075e 0x53c489438188da 0xe840ac84748aef 0x171e09386ec82b3)) (q (w 0x1b1a17bc3e105ed 0x1c4a224c449109a 0x167a2f4c71709ae 0x143230cc88900b2) (w 0x186443c45498a92 0x3144b0461987c2 0x54407940c58aca 0x18de278837a8acb)))) (q (q (q (w 0x186441a88691371 0x19c230cc3dd07c2 0x268c30c4005800a 0x40c533461987c2) (w 0x240c23185dd0b0e 0x5a4433844710b6 0x12f446c84250302 0x126423f837b0842)) (q (w 0x2574278801b003a 0xe2444380390696 0x232c3ae846d1196 0x21c30c83b9076a) (w 0x126623683e105ee 0xf8430cc83b10c1 0x7ca321c34d0932 0x126442146538e7e))) (q (q (w 0x17f41d783268d2b 0x280c0c340c5818a 0x2bba2fec919030f 0x17f406285d7041e) (w 0x940118577030e 0x21a402683870672 0x21c04b883d0712 0xc1434a82f70762)) (q (w 0x20d41e383cb0932 0x31632183dd07c2 0x231a0c3c0590ca5 0x61c47545fd8036) (w 0xc1406289fd07c2 0x142415540c58932 0x94197899f030f 0x1da42498387132a))))) (q (q (q (q (w 0x740c38a028ca7 0x1cec2fe865300b2 0xf84062849907ba 0x27fc45b418785ee) (w 0x1341c08029029e 0xa622fec46d0eba 0x20ec19c8327075e 0x21c0c388610762)) (q (w 0xf8434a84990c86 0x2bbc03f8a20830f 0x16441d873f08f2 0x1ef442d886108da) (w 0x3141db84990eba 0x61c089809707c2 0xc421d7c46d05ee 0xe041a1801913fe))) (q (q (w 0xebc41e4653809a 0xd0c22b43af87c2 0x11521c0c3810bfa 0x18643de83430ab2) (w 0x126432183af0702 0x25c1f080c5076e 0x194a062c18705ee 0xe120c3c46d0eba)) (q (w 0x11fc444438187c2 0xd3c3c78386875f 0x5a40c084a088ab 0x11541c38867075e) (w 0xf2c0cf8861069e 0xe744008473076e 0xf742ab855b107a 0xbdc04b80c507c2)))) (q (q (q (w 0x9044e1419f88da 0x20041db83050ab6 0x16441d8385004a 0xf84062819f09e2) (w 0x2542062c46d05ee 0x67e06283e108e6 0xe0217bc3e112a1 0x67e0cf80c500ae)) (q (w 0x1c8a1c0c0950189 0xd3c1d7c72109aa 0x2d2440f4455833e 0x267c501832f05f2) (w 0x10942cd8250865f 0x224c50f80f910fe 0x57c35382950106 0x225440f88b30432))) (q (q (w 0xedc1c4805705f2 0xedc4ca8a450b3e 0x5cc19783050a06 0x1cec24986a504ae) (w 0xf741c0819f010e 0x9423680c500ae 0xd3c01183430032 0x204c2cf408388aa)) (q (w 0x1cec352832f05fe 0x8c1a18025021a 0x20d41c0819f00ae 0x20c1a683dd07c2) (w 0x21a441e40f9818a 0x15c011810d0296 0x314041819f01f2 0x314048834f07c2))))))) (q (q (q (q (q (q (w 0xbda041c0c51046 0x20e06280830226 0x1cea062c0571375 0x270c0db8083124a) (w 0x1640418041124a 0xf7c1fd879481f3 0x16407c810d88da 0x57e04184fa81f3)) (q (w 0x1d820cfc08307c5 0x25c041892501f2 0x5c55142578082 0x16fc3fd8760852b) (w 0x11b4018834302a2 0xbdc00d810c85ef 0x28c05480a70f22 0x10404b80f904ae))) (q (q (w 0x2564287425788da 0x3407082d9135e 0x251c07042f78082 0x1cc03883650426) (w 0x35c00d8031119e 0x134217fc46d01aa 0x3841b882d905aa 0xd24182840c865f)) (q (w 0x22e21a1c02106d6 0x2a6458f837b02f6 0xb4c16c82d50b32 0x1d5c1a180e1065e) (w 0x8c00d803105ee 0xeac06a802101ae 0x1004203815105fe 0xbde236879107f6)))) (q (q (q (w 0x28f410587c91601 0xb540b8856506d6 0xc40a880f105a6 0x29c17b846d0f22) (w 0xf7c1ee80a30152 0x28e12b8041012e 0x2c7c053ca6f06f5 0x2a60ca819b04ae)) (q (w 0x922140c46d0501 0x1d5411684470a4a 0xbfe1dd800c85ef 0xbde02088fb05ed) (w 0xbdc2ac855f15ad 0xcac00c855d1222 0x3d4078800f0616 0x5c0b8802902a2))) (q (q (w 0x2a414080f1005e 0x10404b8151014a 0x6623680a304ae 0x6405f8877015d) (w 0x28c020809702a2 0x81c51e401988da 0x3da017c1510602 0x28f2054c03110aa)) (q (w 0xbc0b882f78416 0x28412b81510602 0x10404b801900fe 0x5ec3ab401988da) (w 0x95c51e820b14de 0x28f200cc0190502 0x7ac51e402f8096 0x2bc05f81950336))))) (q (q (q (q (w 0x54416a828101ce 0x28623680210036 0x54414882f70601 0x29fc446800e817f) (w 0xdec0f78a21051a 0x2c043ab8b1f129a 0x8c05f846d02a2 0x35c01082570142)) (q (w 0x25c05180190036 0xf4c29240e78082 0x384006822d0492 0x84417d809f02e2) (w 0x6c0a8807700e6 0x35405080bf002a 0x95c051801901ae 0x15642ae8041012e))) (q (q (w 0x29fc0b8409f88da 0x54418088cf00da 0x2944f9406d88da 0x6c0a8809f00da) (w 0x6405080bf002a 0x10404b82570146 0x11b4188401981ce 0x27e236879080db)) (q (w 0x2002050c46d0885 0x11b445a40a388da 0x2fe2368794814b 0x5c2073c46d1065) (w 0x11b44bd417188da 0x95e236875a83d7 0x1a7217bc46d0881 0x11b4229431188da)))) (q (q (q (w 0xd0e2368978865f 0x22421a4c46d13bd 0x11b41ed438188da 0xf6e2368a5087a7) (w 0x2aaa220c46d1535 0x11b4556444388da 0x115623688b088a7 0x171213cc46d04f1)) (q (w 0x11b448f445788da 0x121623684848933 0x1132278c46d148d 0x11b44b3444d88da) (w 0x10de236843689f7 0x15a2281c46d152d 0x11b42df450f88da 0x159623689b08a4b))) (q (q (w 0x1d722b4c46d1679 0x11b44ae459988da 0x1536236854c8b37 0x257a199c46d0665) (w 0x11b430245bf88da 0x13de23684f68b8b 0xd522fec46d0f39 0x11b4057435588da)) (q (w 0x4262368108815f 0x1c8221cc46d0871 0x15e440b446d89aa 0xdec26b867b1086) (w 0x29d2302c67f09b6 0xd6a30cc301139e 0x81c514807f01f2 0x54430c820b041e)))))) (q (q (q (q (q (w 0x249404181b081f3 0x1862321c3eb0c33 0xffc30c465383d6 0x1a5623d8a0287ff) (w 0xd2c1c082a7081d 0x136c34d42a78772 0x135c37a440f8df2 0x1e6c0b8469b8df2)) (q (w 0x19c0da8939035e 0xd341a4406788f6 0x6d623d8852835f 0x1bdc20785790d35) (w 0x292207c6f909aa 0x1364379469b8e9a 0x211a207c6f9081e 0xacc44d469d8e7e))) (q (q (w 0x21c01c83428d4b 0x1aee1a884988d57 0x1b9e30c82570ff5 0x1bce30c894511d1) (w 0x1bd618c8a730c31 0x11ec4f88557140d 0xc4418580e68def 0x138424884cb0ab6)) (q (w 0x1e2c0cb847b0a16 0xc461db86031462 0xf9c253825b0a91 0xd8c199831100da) (w 0x1e2c518847b0c06 0xc2446243118dee 0x41c48b893f095a 0x65c23d8311004a)))) (q (q (q (w 0x65e37b8a310f16 0xd8c188c31700d9 0xedc248c19708f6 0x96c03289348997) (w 0x5a41f28953095a 0xd8c199860309a6 0x11ec24885f70616 0x1962ab84cb0ab6)) (q (w 0x5a603280251071 0x12d42ab830d1189 0x25ca12dc06502d2 0x88623d816b0442) (w 0x25d41108a5d020d 0x5ac532422188f6 0x88419484ad093e 0x5ac530422188f6))) (q (q (w 0x6e4110852b12c6 0x156c07383e1140e 0x12d42ab819708f6 0x19612d806502d2) (w 0x1960328317032d 0x1ac2073c3b500d9 0x20dc03641698aaa 0x1c7a0cbc4c90966)) (q (w 0x136426b86fd11d2 0x47433842218e46 0x47609a863b0c3a 0x1eaa09ac60102a9) (w 0x1f5c2a041558f4e 0x2d9a12dc42b10ba 0x17ca09dc13b0ef2 0xc2e2078429084e))))) (q (q (q (q (w 0xca60368333126d 0xccc19483b707c9 0xd9c48e8a3c8653 0xd8c01281b71072) (w 0xd0a012c47b0652 0x200c1288329810e 0x7840ee82f30b66 0xdbc3bc41e18072)) (q (w 0x1c8c1c4859908ca 0x100404f83fb0eea 0x19240d8831907d6 0x1b0417480870112) (w 0x40c0ed88508363 0x75443081e10362 0x133c17486b10d82 0x19ec03d86608363))) (q (q (w 0x1c7c3a187290d1a 0x15bc07f41db881e 0x55c31541e1849e 0x19fc08b865f0392) (w 0x16644d041178cca 0x13405288248393 0x93e1c3837f07c6 0x11ec26488370211)) (q (w 0x1032084c0670c06 0x101c12042518632 0x8c50a43638c32 0xd9e0dc894d08f6) (w 0x2c8c080857f0a8d 0x10363a8867f1092 0x394119835d090d 0x15ec591868f081a)))) (q (q (q (w 0x23840c685810c12 0x16cc57c86650ea2 0xba433f81010ec6 0x16cc57c840d037e) (w 0x19fc17481010ec6 0x6fe2af8722831b 0x8ce13184e70e05 0xe2405184630e45)) (q (w 0x1036497874e84c7 0x2072243ca1b0319 0x12461368089023e 0x2c02187c30f0ba1) (w 0x1cea24fc757130a 0x12b61c183430682 0x12ce21587e71301 0x2c0225ac3b11201))) (q (q (w 0x218a032c75700ca 0x1d42265c6d707aa 0xf43bd44e18aae 0xf633f837b03ee) (w 0xf540fbc21d03c1 0x94439d450b8dae 0xc8418545419602 0x14d4230885d0462)) (q (w 0x1d8c3be85d30a66 0x3fc47a81e10b06 0xc2e207856a8463 0x32a190c40f0b85) (w 0x103c06440cb881e 0x1ee207807a8193 0xaea299c40f0ac5 0x103c00042bb881e)))))))) (q (q (q (q (q (q (q (w 0xe36207838c8003 0xcd229ac40f1029 0x5f434a4335881e 0x139c3b08861163e) (w 0x22f4324440f86f6 0x19fc1fc840708ae 0x17742c382cf0c32 0x9ec360848b10ba)) (q (w 0x103c13d87b1081e 0x19c26f874488af 0x103c22b87070eae 0x115e1678760881f) (w 0x422245c34711fd 0x42602083670372 0x122c38b4337866e 0x27c1ee87230b26))) (q (q (w 0xd9e04383eb0802 0x19941b386191601 0x1040848019012e 0x1ec43ab43678cfe) (w 0x3f41b3848b8ec2 0x42443043678082 0x19fa22bc457059e 0x11521b3c45706ce)) (q (w 0x104245445581be 0x2ac1db82fe88af 0x741f383e90686 0x115c1628b63066e) (w 0xbf2055c36708aa 0x280c57081170ab2 0xaa43f081ad06f6 0x42407e83230082)))) (q (q (q (w 0xcdc1f485090156 0x45e1b3845508ae 0xb1c3e284070a81 0xfa41d88509022e) (w 0x3f4020833707ce 0xd9c22a84570212 0x102c0df41178156 0xdec1a18707111e)) (q (w 0x45c15581b3003a 0x4243a280ab0cca 0x115438b80fd08ae 0x15c58f40ab86ce) (w 0x19fc167811106f6 0x2c02055c3670156 0x115c00d81090686 0x2c02055c3670156))) (q (q (w 0x37c2118aa7069a 0x20a403241098772 0x44601285570ec2 0x19413d80a313dd) (w 0x44608883f710c2 0x5f408bc7b10ec1 0x9ee3ab81bf86e6 0x44413d861900c9)) (q (w 0x49c068867e80cb 0x1c8c37684110cd2 0x18640be848a81a3 0x94580411186e6) (w 0xf9c088831b04f7 0xb1418b8756858b 0x1d5a088c3e70222 0x6c41bd427b84f6))))) (q (q (q (q (w 0xedc4ec80590cfe 0xb16171834311d2 0x45a163c7b106f5 0xdcc0be86ed058a) (w 0x4441f5840f04f6 0x34439181090e2e 0x280a032c0ab00ca 0x6fc1b9817d0b3e)) (q (w 0x25c02c810c8157 0x6fc30c80ab059e 0x196032837302fa 0x2ae3ab80671601) (w 0x1943838ac700ca 0x42602081c280cb 0x44611e80fd0bbd 0x108a08bc11b0c25))) (q (q (w 0xd3406e87890106 0x70e1a68830837f 0x70c00d834d0ebd 0x23741b288a6847b) (w 0xd7a13dc1c30772 0x56c3548a0b15ee 0x179c23e84530126 0x84020827b00da)) (q (w 0x10dc1a683810036 0xee406b88dd047a 0x6c45281bf0386 0x1cea0adc34d0386) (w 0x6c01088471052 0x1394452873c837f 0xdec00d834d09b6 0x69431541bf837e)))) (q (q (q (w 0x136c37686d70cca 0x1641bd836f14ce 0x10401c804d00ae 0x1041e48218834b) (w 0x6fc0d281ae8387 0x6be041892a834b 0x35c1a680590691 0xc4c12741bf834a)) (q (w 0x8661a683550612 0x86211ec7c706fd 0x8aa127c15b035e 0x57412f80f7046e) (w 0xc144cf83630a76 0xf144a480a30106 0x864026801300ae 0x229430c86e70ff6))) (q (q (w 0x69406b81bf049e 0x6960ad8041069a 0x108437385a50e75 0x6960d280df069a) (w 0x1f9437388590ec1 0x23fc24284210106 0x6fe0d2834d01be 0x20c050844d0479)) (q (w 0xd342118421043e 0xcb41f14083834a 0x10640508313070a 0x2840d7841a8143) (w 0x6940ad834d114a 0x20e041801b037e 0x84423847f12a9 0x56c04180590692)))))) (q (q (q (q (q (w 0x844e14083869a 0x20c02c834d114a 0x28602c834d0692 0x1b9c23f859b1591) (w 0xdec1a688310842 0x5bc433415b8142 0x1dac21f8699044e 0x12f4534847f0a9a)) (q (w 0x84041834d0b36 0x2b240ad80df0036 0x6c45280a106f6 0x107a041c34d02b6) (w 0x211c23f40a18772 0x56e0db885300b2 0x1d420d2c0d70931 0x1aa424f41af89b6))) (q (q (w 0x11fc54084bd039a 0x15442380230982 0x15442387870042 0x1d1c4cd41bf8042) (w 0x840828177130a 0x1d420dfc1bf0046 0x6fc0e6c74b09aa 0x86628d82f0837f)) (q (w 0x87e13680890a15 0x1b5a113c3290a15 0xba412586b1099a 0xc04580008457) (w 0x16b42b8810101fe 0x1b5c347822b112e 0x1740ea837307aa 0x1cec1b18b008003)))) (q (q (q (w 0x17610f8649060a 0xec415188db0441 0xde41858417077a 0x404001821d09c6) (w 0xe07f808b010e 0x18ac00180010e0d 0x1c5c34781bb03fa 0xd842d585ed0b9a)) (q (w 0x99c174824b0d62 0xdec2d385b305de 0x16b42b8810103ba 0xf5436b8219112e) (w 0x429985668003 0x3fc177826b04ce 0x16b42d385710b66 0x1b5c347872d112e))) (q (q (w 0x92c0b4400187aa 0x415a875105d2 0x2ae2001c6d7095e 0x5a657580550eb2) (w 0x3d20ddc47b1235 0x17ec2128605019e 0x18ba0eec3f50ca2 0xc1c34141fd8812)) (q (w 0x6140dd81fd03ba 0x8fc2ac804102d6 0x136c1bd82f5046a 0x13c02d861e830b) (w 0x77610b861e8377 0x2b440ee84d90c55 0x77609b80990226 0x44c0fec04f0d41))))) (q (q (q (q (w 0x1024331422183ba 0x4b426f82210cae 0x2d4a110c1dd0272 0x4b404c8657093a) (w 0x77411081fd0272 0x12e436f41398226 0x7c4029881683bb 0x61433f41fd841e)) (q (w 0x29d4180855d1086 0x2640bd81c702e2 0x616107881700a6 0x7f40c287a30bb5) (w 0x4e40f28ab90222 0x4b404c845d0226 0x1c1a088c121026e 0xdec26d84e7042e))) (q (q (w 0x2640898b55025b 0x444237837b09b6 0x44c10b41118242 0x26ec02a8a3c8243) (w 0x136430f41378242 0x4dc40b81250c56 0x18ac092867e8273 0x71e00c835a830b)) (q (w 0x2ae4089807f051a 0x4e4103806883fb 0x4dc0c284db06f6 0x7f60fe862480d3) (w 0x1a40fe820b15e1 0x4e422e81250c52 0x61426d837b09aa 0x6dc07c4069826e)))) (q (q (q (w 0x3e417d8af081f3 0xdec03488430cf6 0x4e40c284db09ae 0x1a622e81371572) (w 0x8445c87471299 0x187c0dd87df0046 0x13641bd86270c52 0x18ac26d84d709aa)) (q (w 0x3e603489d50226 0xdec32c805b098d 0x4c433284db09b2 0x1a44ea8ad101f2) (w 0xdec0ee86ea80d3 0x1bb426d84d509b2 0x4bc56e87bc81f3 0x4bc09087bc824b))) (q (q (w 0x44409287408243 0xdea092c45d00d2 0x24409f4131950a 0x4e623d8934826f) (w 0x3e409981370ca1 0x117408887410226 0x171c33f40f9824a 0x4de2bc837a8267)) (q (w 0x4fe07c813309b6 0x1dfc0c2c4d90265 0x3e607c845d027e 0x4fe21587e90f69) (w 0x17120ddc1b71641 0x27ea0eec619050a 0x37402a8a130a9e 0x7f64a781bb06a2))))))) (q (q (q (q (q (q (w 0x88619d84d90819 0x1b7a115cb570d81 0x8d615a80cd06ea 0x1bea11bc08903c1) (w 0x8f6222842b165a 0x8da11fc76301fd 0x1c244f6424f84e6 0x1f0444582a084bf)) (q (w 0x93e10e824e84f7 0xa1644b87cf06c1 0x23c4151c5330a69 0x10ac34987370bb2) (w 0x1f0456782a085c7 0x2832174c5a10b5a 0x1b1a17ec1a30c66 0x1ef2183c6e1019a))) (q (q (w 0x19ba103c209040e 0x83c4c6431b967e 0x13540b486468647 0x2ae426d837b041e) (w 0x444324811108ba 0x11741988ad082d3 0xcb42978068865b 0x1bf2088c11102d2)) (q (w 0x44408980c50352 0x83c3ac83ae818b 0x6a6481837a82d3 0x1974094862302d2) (w 0x31608888d5018a 0x2332196c55905c9 0x1942198c3f70a06 0x157c0624337905e)))) (q (q (q (w 0x157c0b48ab8818b 0x4440d480c50222 0xc044678596818b 0x1bf4508871e8223) (w 0x3120d4c4e709ca 0x8e441340c58abe 0x8e6169802901e2 0xba1a4c3e11461)) (q (w 0xd403880790736 0x2f41a6c009013e 0x84c00482910032 0x2ba05ec113018a) (w 0xc0407080ad132e 0xa3401987388427 0x1ce21aac30101ee 0x84a1afc2d305aa))) (q (q (w 0xd7c1aa83678036 0x44c06280bd0ab2 0xcc1b380f686ab 0xc04146871106cf) (w 0xb541b3437996ba 0x10ac088828d0e3a 0x3142af835506f2 0x35c21280bd0226)) (q (w 0x44401480f68223 0x2f414084250226 0xd5605e82808223 0x44c1aa80af0601) (w 0x1f1c03c40af818a 0x3dc07882f7015a 0x2bc019801901ae 0x44c1aa8301018a))))) (q (q (q (q (w 0x2b7c00d80748067 0x1b41978599006a 0xf9c4c583c705fe 0x285a03ac0e107ca) (w 0x1d404f80b304ae 0x166403c407581c2 0x2a6203cc0ed05fe 0x84c295801b06b2)) (q (w 0xf941dd80790ab2 0x1d404080b1015a 0xc0414687cd0526 0x3142af80190082) (w 0x1d601980bd0226 0x33410e85af16b1 0x1e42ae852a80f3 0x26bc1af86d11532))) (q (q (w 0xb4c16a8a7516ba 0xcc03a82ad05b2 0x2f402080370222 0xa3404281708067) (w 0x2f4062803303c6 0x1d610881708067 0x44c03a80d50471 0x3203ac033017a)) (q (w 0x92203cc257114e 0xcbc03c822d079e 0x3ec203840501ae 0x6401480b901e2) (w 0x1e6020828d00fe 0x1e4042c4db0989 0xdec08980c500ea 0x21203ac033041e)))) (q (q (q (w 0x83c1bd807505a6 0x46c38e40338066 0x2c5a03ac1831452 0x1bf4390807980a6) (w 0x136c26c84d506f6 0x1d408d80858e46 0x157c062803302ae 0x2b40198650815b)) (q (w 0x136c03c837a815b 0x2b433f88171086 0xcc062815700ea 0x21ec51740798abe) (w 0x12ec33e40ad8d06 0x19fc05684d508ee 0x10d43dd821d0aba 0x7140e780470636))) (q (q (w 0x10401b82d70586 0x157c33b8079055a 0xcb2057c0330c9e 0x2bc03c80330cd6) (w 0x1c7c55d898c815f 0x1c8c26a872109ae 0x156417286510236 0xcc03c80af00ea)) (q (w 0x46c32840758abe 0x1d404280af0066 0x46c33240758abe 0xdea03cc7230cfe) (w 0x205c33a84770bca 0x87419b80ad09b6 0x10d426a867d0d06 0x19dc33787bb0572)))))) (q (q (q (q (q (w 0x194403c8041006e 0x157c2ac80470aba 0x136c03c40478066 0x2140b4837a810b) (w 0x157c32880470236 0xc8c03c40478066 0xa3402382c10602 0x314089803300ea)) (q (w 0x43430c40338abe 0x5ac0e340478686 0x314089807f051a 0x1d62af803310b6) (w 0x2d4105819514dd 0x216a03cc11306b6 0x2162af80330032 0x21401980790189))) (q (q (w 0x2b63b780f480f3 0x216c089807905ea 0x2b2057c55f0066 0x157c019885b0226) (w 0x2ce09281a8815b 0xdec1ab8281032a 0xcc42d80ad015e 0xbd405a40af8abe)) (q (w 0x44c0568085015e 0xcac1f340ad818a 0x2cc1bd40af880a 0x3c148819500f2) (w 0xcc0628357015e 0x229a007c0850abe 0x27c1b680f104ae 0xbd442d80ad016e)))) (q (q (q (w 0xcc042800f016a 0x1e608980c50abe 0x5c40e981ab1601 0x60405940af80ea) (w 0xa4403c80af06f6 0x27c1b6804106d6 0x2d417a80ad016e 0xcc0898085001e)) (q (w 0xa4452c80c50abe 0x3c05b80b50526 0xbec06280850226 0x44c042800f016a) (w 0xd1c24c400f818a 0x216034890280f3 0x44c180820706f6 0x216c03a817105aa))) (q (q (w 0x21203ac55f0066 0x912042c55f0066 0xdec1058a6f02f6 0x1a203ac075010a) (w 0x186437e40338066 0x1c8c26b84d90e3e 0x31403a80b10066 0x1f6a007c00f0abe)) (q (w 0x3c3fe81130036 0x172c27f400f818a 0x4a432b40338826 0x189a034c9990c3a) (w 0x139c3bf407589ae 0x1c7a056c37b010b 0x6642b440af9296 0x1dfa058c1f103e6))))) (q (q (q (q (w 0x61400780b39132 0x20c05ac00f0efe 0x10f44a48b00816f 0x205a05bc0b70106) (w 0x9f404186510232 0x266205bc00f016e 0x2e608987d9050e 0x235409482870c39)) (q (w 0x3c05c86570fb2 0x10f44a040b98226 0x2e608980dd0172 0x34c089828704a9) (w 0x2f605b80b9001e 0x85409780911251 0x2e4089800f017a 0x2de05b80dd016e))) (q (q (w 0xdec02884e702d9 0x854048812f028a 0x244089810f001e 0x14bc028c00f042a) (w 0x1dc0cd80108173 0x44c117401180e6 0x14405c800f04aa 0x1a603488d480a3)) (q (w 0x3c22c83c7052e 0x44c2c4812c80ef 0x155c052847500ee 0xc419840778226) (w 0x113c23a8401019e 0x3c03440318226 0x52400d810a80d3 0x44c034c0690122)))) (q (q (q (w 0x2e401880768173 0x11ac3fa83a88063 0x33c10b86a10026 0x44c03480310226) (w 0x94a018c051016e 0x155c01b800f0256 0x44c1eb852f11aa 0xde0288031147a)) (q (w 0xdc034c0910299 0xde018804900a2 0x22a452580150021 0x4200ac04908ea) (w 0x541fe80a5005a 0x1242ab80690a5e 0xe8401b40158226 0x2dc0288031002a))) (q (q (w 0x120c4908b00802b 0xedc1e581d101e6 0x3c08a8113149a 0x47c421402d802a) (w 0x74424184bf0c62 0x45408983b70796 0x8400a8023001e 0xde4238a3c8063)) (q (w 0xc601080311216 0x90c16f86170055 0x44c01880f701e6 0x5400781150052) (w 0x112c014802d005e 0x3c08a88d50aae 0x2941ed83a5002a 0x12f4580402b8746))))))))) (q (q (q (q (q (q (q (q (w 0x17f42bb81d10042 0xf6c089844b0102 0xae01585570746 0xb640b84d90341) (w 0xac13e802f9092 0xe3a015c015001e 0xac018cb4709b2 0x672015c00f002a)) (q (w 0xb6c0b8404989ce 0x137c561405185ba 0x5401580b480d3 0x1de1db83e28057) (w 0x4ca05ac0f915cd 0x3c30c80af09ae 0x27c30c80af101e 0x3c0f287bd0736))) (q (q (w 0x1d205cc02b002a 0x100430c838f0246 0xe8400a800f023a 0x19f203ac0b90056) (w 0x136c26a837b0dca 0x143c0e8838f00ea 0x28c0408557073a 0x47412e83990226)) (q (w 0xac00a800f0742 0x100430c87b30172 0xac05c83a1023a 0x2282015c015001e) (w 0x11d4287807582be 0x1ef412e84010173 0x2f60078113023a 0x1d4074850f0c69)))) (q (q (q (w 0xac007811308ea 0x14c1bd40c5802a 0x13744d08ac2819f 0x314057802b017a) (w 0x1b2057c00f002a 0x2f420283fb0cf2 0x2be00a80af0056 0x45433c80a50171)) (q (w 0x44c05e80af03ca 0x2be0158015001e 0x1d5a05cc60101e5 0x3c2b040af815e) (w 0x34e08c80e8818b 0x223427b863501d1 0x3c0898475001a 0x18640158015016e))) (q (q (w 0x186405940b7815e 0x5400780b7015e 0x3e442540b3824e 0x2bc30c80b30cee) (w 0x2ce0078015016e 0x2dc05980b50dc5 0x2be0578619001e 0x201407d801b0721)) (q (w 0x2ce3de85d70226 0x175c202832f0189 0x2cc0078401080e 0x1ef42eb80290056) (w 0x3c00a80af0802 0xa2c02580ac8167 0x5405784010f7a 0x14406240ad801e))))) (q (q (q (q (w 0x2cc05680730012 0x101c2eb87bd0052 0x3c08980af0802 0x2e2028c02b002a) (w 0x140c01a80110036 0x2dc05283f707fa 0x1440f28115023a 0x3c08980150056)) (q (w 0x151400f8b2a8023 0x28441882f70016 0x175c0f2811301b2 0x56008800f0f7a) (w 0x724014800d01ed 0xae008811301aa 0x1ef42eb8615158d 0x7c59b8ac680a3))) (q (q (w 0xb243bf817100a2 0x5401581c9059a 0x175c06a81b90f7a 0x2aa2015c011001e) (w 0x3c400682cd069e 0xac04083d916e2 0x540f281130372 0x175c014801101aa)) (q (w 0x1a4015c00f0f7a 0x354013828b0efe 0x175c00887bd0052 0xb240784027801e) (w 0x1664042405180fe 0x1cc0cc85250102 0xdec0b8800910d6 0x1440d681b3003a)))) (q (q (q (w 0x175c06a87bd0052 0x44c008800f03ca 0x1664040852480d3 0x1cc03883530332) (w 0xc4c03640098012 0x34040818700e3 0xb3407b80f10152 0x9c00f800902e2)) (q (w 0xa4015805100d2 0x44089801501aa 0x3c3de85d703ca 0x3540d682a88013) (w 0x3c2eb8011059a 0x24c3f2834c802b 0x7942eb87bd0226 0x8cc3bf4027801e))) (q (q (w 0x34426a8ac30392 0x241fd80270452 0x79400a817101aa 0x3c2eb80110f7a) (w 0x35403e8008804f 0x184008800f0bae 0x7943de801502e2 0x1440138113001e)) (q (w 0x440f285d701aa 0x342004c00f0226 0x240dc8ac309aa 0x1ef4014800f0022) (w 0x2e2004c00f0bae 0x5601483f70a06 0x11d407983cb07b5 0x112c03a82fe804f)))))) (q (q (q (q (q (w 0x9e013850f087a 0x3423f84c115c5 0xc5c00f801d115e 0x11ac28789c900ea) (w 0x54013845b07c6 0x4408980d50052 0x3c04c8115023a 0x124457402b8012)) (q (w 0xac23a83a1064a 0xa400a8027149a 0x26408a811d01aa 0x3c00480110226) (w 0x11d404083da802b 0x274006402b8aee 0x143c005807500e6 0xf94049802b08d6))) (q (q (w 0x354014802708b6 0x2420080110226 0xb844d0802c8017 0x2c33886ed09aa) (w 0x11ac007801511aa 0xb4376400d8012 0x1004005800d02b2 0x24007801511aa)) (q (w 0x9e0078031001b 0x3cc26a82950dd5 0x28c235808108f2 0x155c1c78027017a) (w 0x2354006825d01aa 0x440078113002a 0x2c1c4c6400d8012 0xb34164801702e2)))) (q (q (q (w 0xe3c04080f501e6 0x11d41d080a3023a 0x56200ac1130a1e 0x45412e865101a6) (w 0x440078075002a 0x47200ac009001a 0x11a40528115026a 0x44c00a840107ee)) (q (w 0x97200ac009001e 0x5406a88a70742 0x260048011001e 0x56004800f0061) (w 0x2c46a811f102d 0xbc004800d002a 0x26007800d0012 0x4400482cf1479))) (q (q (w 0x44c00880091022 0xf9c1e983e88013 0x1cec02c80468017 0x1c12006c8611602) (w 0x3e3a2808309b2 0x4600689f50c8d 0x2ce200ac7cb0cf9 0x5200bc00f0ab2)) (q (w 0x10435f803900b6 0x1cea00ac00d0c8e 0x161c00a83850632 0xe2400b84610bba) (w 0x11e200bc7050012 0x217c1e683d102a6 0x186418c88a5017e 0x17742c380150e76))))) (q (q (q (q (w 0x2422e801708ca 0x229439d40178e0a 0xb3c36a8b690672 0x1fbc4c780150cfa) (w 0x11842ee85d30b0e 0x1c1400b8663085a 0x191c02086bf0012 0x2a940078715001a)) (q (w 0x1c3a006c8610022 0x196c370871b067a 0x46512837a801f 0xdea00ac1a706f5) (w 0x2cdc1bd40179476 0xa658a837a804f 0x77a002c0050dc5 0x3342c182310efa))) (q (q (w 0x19c1bd402b8ee6 0xbe077837a805b 0x10c2018c7850e1d 0xe7c305404985d6) (w 0x1862c3810280a3 0x19e2d98087047d 0x27b2034c8c90cc9 0xf0c00340738162)) (q (w 0x5fc12f807280eb 0x1f6043802480e7 0x1fe043803900e5 0x225a040c0931145) (w 0x1bbc3618753056a 0x24e04385ce810b 0x1a2430882651089 0x2663b985810b52)))) (q (q (q (w 0xbcc506818b00e9 0xabc17185b90b42 0x9bc14281e10562 0x1a4c39b86c5043a) (w 0x33427383750856 0x27615a828480eb 0x33403a87270d72 0xad4049809880eb)) (q (w 0xd2449a4093819a 0x11ec4058173004a 0x1aac3b9407d80fa 0x1ad4410870c8133) (w 0x28636f86c90e16 0x192a051c081164d 0x1c9447a809f0112 0x24c1bd40a587d6))) (q (q (w 0x2643da409383ae 0x33404285ad0ae2 0xc6402c869c810b 0x26f404087708133) (w 0x2b1c0bf84d90c56 0x23d403f88e48103 0x2c7c1bd817f0146 0x230c1c980cd0102)) (q (w 0x2060db884680ff 0x14418280a98096 0x2d44222807f147a 0xfc410087a880ff) (w 0xfe01f85070ef6 0xf941dd83cb01c1 0x91c29340ad829e 0x132401a855301f6))))))) (q (q (q (q (q (q (w 0x53c056809f07f6 0x109c214803f0c56 0xabc0438375084a 0x192415687ad0562) (w 0x87c142805d0a16 0x33407e86c10d62 0x202403a84d91012 0xa8c09d40358926)) (q (w 0xcbc056861f040a 0xfac1f88087111a 0x18f415686550e1a 0xa1404e848103c2) (w 0x1ad4599821d049e 0x1c1c37f868b0e16 0x2d4406680fd006a 0xd622288c300fe))) (q (q (w 0xfe04984d909c1 0x24c03ac5570e19 0xfe01a8b51007e 0x334360809d09c1) (w 0x136401a803f16a2 0x27403a407f9012 0x33403f870b0d6a 0x111401a803f16a2)) (q (w 0xa64439837a806b 0x23f201fc6d709b6 0x211a03acafd1166 0x1440298305096e) (w 0xfc01a407f94d6 0x27601c88e4807f 0x1ca056c0530101 0x16cc01c876315f6)))) (q (q (q (w 0x2be06682f30ef6 0x13541bd88730e91 0xc12059c74f09b6 0x2bd205ac05102b6) (w 0x2e604f80b7803a 0x9dc32480470c32 0x3f405a8861007a 0x204182403d819a)) (q (w 0x220a05ec05100a6 0xf405e8861009a 0x120201ec0930ea2 0x2fe31180bd8c86) (w 0x1d2057c0af040a 0x2b40bf80af04ca 0x136c1bd8051060a 0xfc01a80b3007a))) (q (q (w 0x7c40d581c2807b 0x2b40bf8059108e 0x1c5c26d832706f6 0x138201ec035007a) (w 0x2d41bd40758126 0xf401f807509b6 0x9942984075806a 0x150c10d84eb1566)) (q (w 0x183c304877d09fa 0x260c2d985b50b6e 0x1c6c10282b50a2a 0x1fc2ab84770c42) (w 0x1c5c26d837b00a2 0xfc01e80750e32 0x8042c5403d806a 0x12bc315877b09d2))))) (q (q (q (q (w 0xac415780530072 0xa141bd822700ba 0xf540d8874f0d62 0x1b0436b868f0e5a) (w 0xf401a83730926 0x165424086cc807f 0x1dca028c6430db2 0x15b42f885870a66)) (q (w 0x1dea02ec21d0ace 0x17413581e10d56 0x81410c82b1055e 0x17610e80cd0926) (w 0x186418c88710149 0x17431680530d5a 0x1b0c04287490a7e 0xdec26a87330d22))) (q (q (w 0xfc02880cd09b6 0x186202ec035007a 0x1fe13780758d7a 0xe43b183290ee5) (w 0x814179877b0b66 0x144066807f017e 0x296023890e80ff 0xd0c35e808703ed)) (q (w 0x1fc02980a50c32 0xdec02880cd00ba 0xf401a803f09b6 0x1adc13780bc807f) (w 0xfc38c87170e1e 0x78201fc03d006a 0x155c0424051875a 0xc6434d405d8db2)))) (q (q (q (w 0xfc14c807f8c32 0x1fc3dc4085806a 0x14202ec05d04de 0x186435e8401043a) (w 0xd404280cd00ba 0xc9a01ec03f007a 0xd401f803d00fe 0xfac04e40358012)) (q (w 0x1dd201ec619008e 0xfe01e809f0712 0x135437586190632 0x424359824f0c76) (w 0x206436383070dc6 0x135403f86ea80a3 0x1bb4004881900a2 0x2b9201ac0350dde))) (q (q (w 0x139c028c37b0782 0x1f603e8b0080bb 0x1c1c02e86c10d62 0xdea02ec03507aa) (w 0x136c028407380e6 0x21626c805c80a3 0x19cc35a8b3300f9 0x17402880fd010a)) (q (w 0x94430c4051806a 0xd403ec47b00bb 0x2224452408580a2 0x218204ec47b069e) (w 0x14401a809d0132 0xd0c0238096813b 0x21414c405380a6 0xac04382c4814b)))))) (q (q (q (q (q (w 0x1c8c3a7861907d6 0x14401a86b10d82 0x1ee2015c0a5013a 0x120423640ad84de) (w 0x27dc30c83eb015a 0x21404e80510056 0xdec02c86f48057 0xac04e80510362)) (q (w 0x13540298992815f 0xe426d877b06f6 0x33407e86f5015a 0x29401580af13ee) (w 0xae04e8051010a 0x144015807d064d 0x1354375402b806a 0x2401586ed010a))) (q (q (w 0xd60bf88a28057 0x1461c5843308c5 0x252203ec3170d75 0x3f450d8085888e) (w 0x1eb2052c02b013b 0x16cc17880ad810a 0x228c04380ff0ec6 0x294273837b02fe)) (q (w 0x249a052c02b16a2 0x136405281f509ce 0x2740568284814b 0x1364404802b0d82) (w 0x15d204ecb51014a 0x23f428c80a582de 0x5fc051848104ca 0x1962051c70b0e0e)))) (q (q (q (w 0x8742d386a5010a 0xec406b841e810b 0x1c2ce85eb0a02 0x111c2c6858f02ca) (w 0x80c15786550ace 0x16cc179836103fe 0x1ad4599821d010a 0x1c2c58f837b0146)) (q (w 0x27438386ff0d16 0x2d4401584af0926 0x13ea042c8c30ac2 0x11ec4778333106e) (w 0x21604285610056 0x21204ec4db0361 0x21640d802b0106 0x13c41c480c10079))) (q (q (w 0x186418c87fb080a 0x20c042403d8696 0x19c4d540858056 0x199c22483e70186) (w 0x10dc21e843b062e 0x2d02033c6d90056 0x26ac02285b30ec6 0x199c42382b306f6)) (q (w 0x10844a480210036 0x2141a886d900ce 0x1145b240678056 0x173c4d5837b0b66) (w 0x1d4c06083dd056a 0x10e42ab84210836 0x1b641a8874f00ce 0x19e01580850e16))))) (q (q (q (q (w 0x2354043827714f1 0x112449e83e70186 0x10ec21c83170ca2 0x28e0158437087a) (w 0x1084010801b006d 0x2140338b510146 0x8601583510056 0x112406182850d45)) (q (w 0xac21e843b0ca2 0x30c142869e806f 0xac4a486510892 0x1ac275854280cf) (w 0x1c342da82b50c12 0x1c1c35a80a10676 0x2d4401b855700ce 0xde0108905010a))) (q (q (w 0xdc23d80211139 0x86042807f0056 0x1fc01086df13b6 0x39a010c009010a) (w 0xde06b841f00f2 0x23c419083ed0719 0x289c3a4405180a2 0x20c0108b0080cf)) (q (w 0x7d4174402b8056 0x1ed43bd857100d7 0xa840ba8162810b 0x28640185a70f82) (w 0x212051c02b0da5 0x874042c0cd04de 0x76417e81ee815b 0x2842d982f303ea)))) (q (q (q (w 0x1cb439e80ad0072 0xabc3b081d5095e 0x33413782850562 0x9ea050c21d0bd2) (w 0xc82056c8030b4e 0x13d422f84630852 0x2b42d985d305e6 0xfb41f880850072)) (q (w 0x135c24087290d1a 0x9bc14282af0142 0x1d8424a88f7043a 0x79c1ca85e9019a) (w 0x4ea042c02b0146 0x20c3ab40a1840a 0x1cec0158085015b 0x155c46940858056))) (q (q (w 0x20a2042c0850056 0x1d84057c7570a7e 0x21601580850e76 0x118c230831f0575) (w 0x2d601587b28167 0x17d41df4085810a 0x155c24a8394817f 0x1eb426b884e8187)) (q (w 0x148457a8070818b 0xe410d81a30016 0x169c080829d053e 0x29e42d980870ec6) (w 0x13cc05f407185de 0x1ca4346873d08be 0xd041898a92817f 0x1ea2068c383070a)))))))) (q (q (q (q (q (q (w 0x10a431583f11606 0x98c2cc8465084e 0x135c02c80d10712 0x16cc2e982f3017e) (w 0x1d5c2c187630efa 0x2fe137873b0ec2 0x1484179821b00d5 0x1d8c2b880bf0b66)) (q (w 0x154a035c26f0ec2 0x270c1898197065e 0x40404380390016 0x3140c4806b01fe) (w 0x1c415682af0562 0x1cec3c087610eae 0xe5447b826f019a 0x28c015808503ce))) (q (q (w 0x79c06185e90aae 0x2e01588d30056 0xac3ab82a70e75 0x1f0a035c0850016) (w 0xac005806b0106 0x1ae27286dc8017 0x1c604f889f00d9 0x1ac1bd80af0e75)) (q (w 0x2c051802b01fa 0x1722005c02b015a 0xae21580e30fba 0x151a005c00b0169) (w 0x2a035c4151412 0x18c47e400b8012 0x2040fa88b30072 0x5fc01a808714de)))) (q (q (q (w 0xd418287d2806b 0x109417b8486806b 0x286c5a6818c80c7 0x3f40318037010b) (w 0xdea01bc4a7095e 0xdc01c80450102 0x14e405288fc806f 0x144c19a40638952)) (q (w 0x96458c853d0ec6 0xc5c4bb84a1010e 0x12bc21282f70806 0xd605480348103) (w 0x25240d2831d0101 0x8ec0228649010a 0x1d441a8803506f6 0x2c25780fd0e5a))) (q (q (w 0x245c1a88106806b 0x1e2022c47b122a 0xed4188407981ae 0x18e2040c3e507ce) (w 0x101c01c863f0f6a 0x21c04486190686 0x18641fc893a810b 0x26241bd40a38926)) (q (w 0x2c0458f83c1014b 0x194421289488153 0x1c1c386818f0bf6 0x241405485591602) (w 0x59457940af8106 0xc2c028c5e100a2 0x1364347872d0ea2 0x124c045808d015e))))) (q (q (q (q (w 0x8742ac82211622 0x241405480410d46 0x6f42a1408b8106 0x5842d48609056e) (w 0x2d608188df0b02 0x10c1bb80c911e9 0x1cb43a88051016a 0x22c05784d90d1e)) (q (w 0x8845888493120a 0x104351821d0ab2 0x1e2021c0830152 0x194400c80810612) (w 0x1a2c386805180f6 0x8742ac80fd0dfe 0x1e61f580410d46 0x1a3c39680510ea1))) (q (q (w 0x10c1f5807909b2 0x3f40548559043a 0x2d4402080830d46 0x157c46140438106) (w 0x10e041804300a3 0x1d3c127803f0c91 0xc1418c861907aa 0x136c31b403f8482)) (q (w 0x90435e8305007e 0x10c02086190632 0x156443e86da807f 0x1b6436586430dae) (w 0x217a01fc043007e 0x1742cf805300b2 0x3f402086190632 0x1a8a01fc03f08ba)))) (q (q (q (w 0x17ec38640538082 0x156411e83750e0e 0xfc22280cd120a 0x6419b40798086) (w 0x1c3401983b107ca 0x156411e83750e16 0x33410e807907d6 0xfc222805301fa)) (q (w 0x6601f8b510086 0xdec58083c1140d 0xfc00c8559163e 0x1c8c03f88608033) (w 0xce1bd84db0032 0xca01fc3050481 0xeba019c03f0af2 0x6402e847b0abe))) (q (q (w 0x6402840338066 0x18200cc55d0066 0x119406685dd0c7e 0x2400c403391ca) (w 0x3600687208033 0x20a2021c0190e75 0x10c00c87570ab2 0x1c200cc0190ec2)) (q (w 0x1b4189809f033e 0x1b6c57686d68087 0x1daa028c6cb0c36 0x14e468833f06ca) (w 0x135c1f586190cf5 0x19fc3428b6f0bf6 0x15742ac87bb0d06 0x18604180190cee)))))) (q (q (q (q (w 0x104038c1050ec1 0x1ee18c895080f3 0x22e2ea82b90961 0x1e6030807b00f1) (w 0x18403c807b0e75 0x10400c89c080c3 0x1ee4428a9480f3 0xdea04fc019102d)) (q (w 0x21d40df40a983fa 0x21c0b986510182 0x24b40bb89a9103e 0x2d4458f821d06f6) (w 0x640308559102e 0x2ce1f680b2815f 0x2bc05ac0611601 0x2bc03084a2815f))) (q (q (w 0xf0403d40bf8032 0x2d405780bf00c2 0x18600c80411382 0xcdc2fd81510ff1) (w 0x1a1452d855d0d06 0x19fc04186750ab2 0x18400c866f0cee 0x11fc2ae81dc80f7)) (q (w 0x1ec057c1470b36 0x10d42fd40b580c2 0x2d0c36b86db0db2 0xfac30c876c817f) (w 0x17a434b87428187 0x174c3f785dd0ae6 0x1862062c5d50c12 0x30c04780c513ca)))) (q (q (q (w 0xdec02d84d70ca2 0x23e32880bf09b6 0x1d3c3a8882f0e2d 0x23e32880bf011e) (w 0x1b4c05fc4510145 0x198406284628187 0x30c05f8a3f0f4a 0x136c26b837b00b6)) (q (w 0xd741f983028187 0x3945b48a1d12fe 0x15f42e685d90c0e 0x16c41d985ad0b4e) (w 0x1c5c15c82d1018e 0x8ac32486650ea2 0x23c06186d70e5a 0x10405a8559147e))) (q (q (w 0x52c0a384af06e6 0x23e030807b0282 0xe5426d87ff017d 0x1564393882f0e4a) (w 0x1c8c32e80af0e1e 0x1ec0a0808f0d9a 0x210a03dc37300c2 0x902047c07b0032)) (w 0x1e0402d8083017e 0x1ec006830510c2 0x23e04f807b811e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36225235698085299616916780016313040927),(1,39050494402023955194540573574253772831),(2,5030619481231008661753662960197696),(3,767611684168065468537604784168),(4,33),(5,136352328269855),(6,128657894416490),(7,623989487689375270816709279792),(8,106115422855214),(10,102815948431406),(11,842268248410013742),(12,12953534495),(16,9150643533478849101855),(18,129208119640178),(19,1058448728111824942),(20,1121523314097201198),(21,4198810400709563766922617561538582),(22,1058472918575366190),(23,96722736381093845670412320),(24,8265123232001669980187),(25,36225154660049913781514436500005314574),(26,1544931374264169398952113339275100599312025707905743585311),(27,188591534494868122674195997041642258489559291510652959),(30,581901642010817707564226314271),(31,1117021365952176243),(32,1581239),(33,116562125750425),(34,9187537021628080119922),(35,127007485796494),(36,52174531574135881825906638357912756270),(40,871585958027161600006392594464),(41,1040451924339040370),(46,136354945843407),(47,1490998),(48,123158255845536),(49,41376988312012245544138069745327194227),(50,12550291568),(51,16644915320),(52,15704752156),(53,7708172374925484602595248007774234),(54,14228750536),(56,129208052793503),(57,1040432129304018990),(58,127007486033974),(59,118761551609970),(60,12953534518),(61,67707483719762739919773728),(62,8671010166567291035802),(63,129208120254671),(64,1040451924943011990),(65,1794255),(66,389324404664698830578083149166215768039447),(69,874023450615359044211792125978),(71,67706967179388085497946144),(73,571983611118188938019704406047),(76,127007486042287),(77,12885426223),(78,74961038587844394049863711),(80,4169401060404111015953),(81,1121523314701435022),(82,129207784661038),(83,11812519982),(84,129207314407470),(85,113262248452210),(86,1884379),(88,833264898855452814),(89,4237620726065084971185638217811325865203277856),(91,1139539912234213519),(92,9335110966520369586319),(93,1040455771018895529),(94,571990864525631769989467275296),(95,9187519000081939415155),(101,14942272545964605792262),(103,113809185431598),(117,623991602350252345038725373984),(130,1058472368484507807),(131,1058470170803470504),(139,3579082731498452017181),(144,1008920128870547489),(152,87421443252270),(155,129208120107054),(156,8671010161618616500338),(159,309514329630138465305336471566),(170,5111707020012651614580096152895518),(179,14905419600110310195234),(184,12081004712),(187,129204361674911),(190,102816619053134),(199,309521584070576445756839034909),(200,127006882013353),(201,1121499123901980838),(206,127005874454574),(215,16912449583),(216,614080828111832955135581224991),(218,1058472919918043250),(221,129758144454831),(230,16913350780),(235,37782289463144991374442527),(237,623991301299312499258460430386),(238,74962071826276326244475032),(242,1008911880251703329),(245,16711885004),(253,8458388797232750554108603306311706),(267,113810192195741),(268,284745856294081232413839851546),(272,1135043459364593779),(273,102816485367922),(274,102816619585650),(282,34231515423619814515075923824446013471),(283,16926990841650492131721241),(286,1135026966690013277),(301,37783211994024354503131168),(304,15503843483),(314,11806461178465904492561),(316,127007485845654),(321,15436341403),(322,299616248522722925113529073690),(327,75264635128894884081279129),(332,15704997946),(355,1035941726299537454),(357,1139535512979595432),(359,12550791327),(380,1040445325188653215),(386,15705333875),(391,284745856257174233466464870422),(394,1121523315976560841),(403,15705260122),(432,11806461178467179749408),(433,1040455772629311603),(439,105562780344367),(445,1425454),(457,123159127916625),(458,15436873824),(467,1032479775902164654429017956383),(469,123159329751184),(471,15705309280),(477,119860996235379),(481,10884029392041627942946),(503,15704719384),(511,136904701649103),(526,16643981359),(544,842273747646120104),(545,6899906535768945041562),(546,14631419994),(548,1135012671697158205),(563,299616551934913576221182001177),(568,8006819281975267950734),(573,129208120270962),(575,15436898419),(576,36574175444400737622622240),(577,129757607059571),(582,13825671192),(583,2398324453952106733582),(584,37783174906860529969782809),(586,126456119107681),(588,986399382491603098),(594,571996609764109550677930729494),(597,9150449851754554531870),(598,936862535705084046),(601,309514329630138468605683499040),(602,1666456670857748530),(613,539798076791228337436114542617),(615,1884207),(616,138554371817644),(617,138554371571884),(631,37783101264017565484982304),(636,2535585955985303143781221217329166),(642,134705409581170),(644,124808731189362),(646,134155586650226),(648,1040455772629549103),(654,136904366006386),(655,136905640812658),(657,136354878382177),(660,113813212414094),(662,11843354666614263267366),(663,10671595665),(667,299616551934913580619228512281),(677,9298023808193931911324),(690,103916399558813),(697,3547451),(706,932341340804694166),(707,3547423),(708,96218006151325),(712,113811198918822),(717,129207784661199),(721,3547447),(723,3383611),(733,3547457),(734,2398324455051618361358),(735,1040445324047597713),(736,1116995523670302840),(753,136904701657289),(756,15436824666),(759,3039585),(764,1058466873409683663),(767,284755830743754298146871984154),(769,1062978720179241074),(770,1294366),(772,3416445),(773,9150625516330956480680),(774,103366643761295),(776,94905288935630121780789279),(780,15503917263),(792,15705047104),(801,15503843417),(808,1277980),(809,136904701501644),(815,864778000343646241),(832,1121524412870746278),(836,309512515282083774287235506198),(849,13825916982),(851,12215115830),(852,9298217472873043673230),(855,309514329630174497402702397472),(862,14564114486),(873,15436562490),(883,127008425763018),(884,126457663193152),(889,1040451374582775923),(890,127008694198414),(897,1058448728715903022),(925,1917158),(939,1884366),(945,3383583),(947,309519467786282299260091490318),(952,1117015863091658841),(954,1058460275534569670),(955,1058459725644292241),(961,36574286124867380446691360),(966,124807925784691),(969,36574286124865180886564896),(971,15436333086),(972,8486484160886587252763),(975,1058448727910498350),(976,8670811987840037240947),(983,6899870500373311791134),(985,15436611648),(989,10604134430),(991,113811735699610),(996,129758144102575),(999,2629947),(1000,309514328670813196232205615135),(1002,19647258394216945615552526),(1007,932341340871843994),(1009,37783212025555599678210098),(1010,100617193595030),(1013,37782916774043986778521632),(1015,3383643),(1016,29319845736440270149648410),(1017,1058470169864003759),(1019,29319845686888028321480733),(1021,127007553347786),(1025,3383607),(1027,19647073926779507122053142),(1030,69823841746828046554751146),(1035,13825720350),(1037,13825998912),(1038,309519768837001462063827255318),(1042,1008925627570028688),(1043,12617998514),(1044,138554237378735),(1045,96217939001494),(1047,37783396492986988307603485),(1050,981903480251269235),(1054,13960339654),(1055,37783211944481459865616416),(1057,15704768542),(1065,129207784562863),(1068,113812004274351),(1070,12987070831177367224352),(1071,8265118739953760731278),(1074,1135030266030686301),(1075,138554371612844),(1079,37783211921949166198521888),(1085,9298275992726473170974),(1089,129208120107150),(1090,15772434587),(1098,96218677321870),(1099,11585073225236054728730),(1110,129206643695786),(1113,105565264421008),(1117,1058472918306521134),(1119,138553901154417),(1120,842273747041992818),(1121,15034073184),(1128,1040451924406165709),(1129,16913318012),(1131,127007486197905),(1137,1414228700761129019),(1139,11812429870),(1145,13825703964),(1148,1121520564580032626),(1153,15033172015),(1154,16644685944),(1155,11806461196059701379097),(1160,995408780903792754),(1162,1121523315976364201),(1163,1121520564311597170),(1164,842273197621723251),(1168,15839617250),(1171,127005875372078),(1175,1134973634403524720),(1176,1121511768487010418),(1185,309514329630138468605683433504),(1192,113812742340767),(1197,14094483479),(1200,29319845686869884500394006),(1202,117108257243250),(1205,6936818044912748806259),(1207,69823804848835749483831410),(1208,37782916796570231252451357),(1214,1135036313882026186),(1216,11806479192865622130720),(1224,130306826453197),(1229,16913121404),(1234,1916975),(1235,1121530463204868153),(1242,102816485294234),(1247,1058449279075868826),(1248,12214255646),(1258,711654512695975969),(1259,93469629595694),(1265,96218408771726),(1271,114363102314671),(1277,138554371711148),(1282,1058470171944542378),(1283,138554237534383),(1294,12987070831177165439005),(1297,96768768688283),(1306,102816753819818),(1307,101716571013289),(1311,1135026963334570077),(1327,1121523315976298665),(1331,10603585566),(1339,1058472916629209118),(1347,1116998272919207993),(1356,124806650757288),(1359,111613048217770),(1360,1058449279075877039),(1370,13960339627),(1390,10671595673),(1402,1139539912234213546),(1403,129206173704365),(1407,96768164479022),(1408,1917134),(1413,1058458625931321514),(1423,1687599),(1427,9150512885652569923662),(1437,15771983918),(1442,129758144315438),(1445,1044962120432017454),(1446,1134992875521319005),(1448,13825949754),(1453,1044962122311065646),(1467,1135030263950303325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2525208 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x27e59384d90ee1 0x1e4c0c782730c99 0x884328809f120a 0x51c2ac8b510aba) (w 0x23c0a583930282 0x1ec461807b00c2 0x23e02e839280f7 0x136c057ca0706f5)) (q (w 0x238c28640b588f6 0x177428986030ae6 0x25c450e84670986 0x2d343b8874f0572) (w 0x2d436b86490ea2 0x11ec047865108f6 0x51c0a5814100e2 0x18400c80410f76))) (q (q (w 0x1c62ae855900f6 0x230c26d81b506f5 0x1ec0388723072a 0x31c045846080e3) (w 0xc9c3b88069039a 0x51c0a08559147e 0x2c043dd82990106 0x1ec030801909aa)) (q (w 0xebc2ae8071001a 0x83c1bd400d80e2 0x1860bc837a8033 0xdea034c1ab06f5) (w 0x6cc1bd407183da 0x22e0bf837a80f7 0xdea02ac05506f5 0x7a41bd404f809e)))) (q (q (q (w 0x16602c837a811f 0xdea02dc05b06f5 0x5ec1bd404b8096 0x30e106837a816b) (w 0xdea062c20906f5 0x5dc1bd40c990b2 0x34e44a837a81a3 0xdea06cc77706f5)) (q (w 0x24641bd40dd93de 0x38e511837a81c3 0xdea072ca3706f5 0x1f241bd40e78b0a) (w 0x3b6305837a81d3 0xdea077c82906f5 0x297c1bd40f19056 0x3d63f9837a81e7))) (q (q (w 0xdea07cc9bf06f5 0x214c1bd40fb8fbe 0x3fe550837a81fb 0xdea084c7af06f5) (w 0x7544b7410b8b22 0x43e2c4837a821b 0xdea088c80d06f5 0x3ac1bd41158b82)) (q (w 0x416082837a81d7 0xdea08cc2cf06f5 0xbe41bd411d93c6 0x2ae055837a823f) (w 0xdea058c0b106f5 0x18c1bd41238376 0x26604c837a80c7 0x4962cd84b50bf1))))) (q (q (q (q (w 0x157c03c80090019 0x340058796801b 0x49e00687b280f3 0x412094c13d042d) (w 0x133c03c812b8496 0x10e4b28042825b 0x1262097c5550259 0xc4c2f480c10696)) (q (w 0x169c1f38611112e 0x19142d98087080e 0xad42488981103a 0x4bc09681db0e86) (w 0x1d5c00687b3043a 0x68c50241338f2e 0x1d4415a87d10002 0x4bc257813309ae))) (q (q (w 0xe54369821d08fe 0x1e5c3ab800d0f66 0x4d627782188267 0x135c2f487990856) (w 0x22fc00687b3056a 0x1e5c09980830006 0x341ca87b30eae 0x250a001c6d3025e)) (q (w 0x10ac27787eb09da 0x4ce26b8743056a 0x133c12581050005 0xe096855b0012) (w 0x21c1c484ad0085 0x1754324802b08c6 0x1d9c1d384cb0072 0x2b42f481330856)))) (q (q (q (w 0x1d5c3dd88d3056a 0x4bc3698127072a 0x4ac096855b0006 0x8da001c009099e) (w 0x4dc001402b84da 0x2b601088168087 0x230a082c00d0006 0xac41e1409f813e)) (q (w 0x168c13a8907000e 0x1a3c31586490b76 0x120424485170bba 0x27c482879308ca) (w 0x14bc1c98add150e 0x230c10e84930496 0xacc0638284800f 0x111400389050ca2))) (q (q (w 0x2d4408280a91036 0x1e001800d0086 0xc03f800d0159 0x2b60a1810e8087) (w 0x1114482882f1335 0x155c5a880ad0ca2 0xc03f80430152 0x1f3c1764007800e)) (q (w 0x2bfc0d181f50536 0x24003404393ae 0x2b626d86d6800f 0x26c00340c7800e) (w 0x15c42f409b801a 0x41658f86190632 0xc3c58f80870b7d 0x299c082852f0cca)))))) (q (q (q (q (q (w 0x9bc00680030042 0x1c04d80c709b6 0x2c7a04dc007083a 0x26c001800700fe) (w 0x27c25240078012 0x2a1c043847b00ba 0x29dc09c83e10122 0x94125800d0042)) (q (w 0x1744828003000e 0x1c001847b0aae 0x11ec08680248043 0x9423d80ae804b) (w 0x1c12580030042 0x8601c80be800f 0xc20386191185 0xc40158641000e))) (q (q (w 0x1b3410e800d0dc6 0xc62aa80068057 0x17601884d31241 0xc402e834512f9) (w 0xc4269812280bb 0xc0038653163e 0x87415a85fe8137 0x3044cd8b511036)) (q (w 0xdac46883b10842 0x3409188671322 0x17423b80310006 0x2c7a02ec09b068a) (w 0x1a02ec05d0106 0x4d204dc0030ca6 0x8f411a8001019a 0x230c4cd881b102e)))) (q (q (q (w 0x2d44257800d088a 0x201c24640018062 0x5cc0fa80870122 0x120c06880e901e2) (w 0x34000881b1242 0x26c01884d300ba 0xec06540918012 0x19bc04289610206)) (q (w 0x112415e812902ce 0x16ec2c3863905e2 0x1774133826d04d6 0x1441cb80a1040a) (w 0x1b6c365861b0856 0x1b3c36386d70d9a 0xc125800d0d0e 0x55433b403b800e))) (q (q (w 0xe240194051801a 0xac1f584070072 0x92c30c80bf0ff6 0xae02880070006) (w 0x24406c803b0682 0x2fa019c03100ba 0x174003803300b6 0x3406c81210006)) (q (w 0x200c12640338122 0x10c17781730b66 0x4c4027848d04da 0x15cc39680488087) (w 0x12cc4a185dd09de 0xad4021839308c6 0x1114461899b047a 0x2d44000821d01d6))))) (q (q (q (q (w 0xc400184af001a 0x17401980090003 0x1c5c0eb867e8067 0x2b426d86ed0ea2) (w 0x2fa021c031001a 0x1c001804300ae 0x12658f80438012 0x194a019c05d0066)) (q (w 0x1c001834b1616 0x194a027c03300d2 0x1c001803b01b2 0xaa01dc04f0062) (w 0x1dd402d80cf06fa 0xc18c80bf0ca6 0xec0278031000e 0x4942f784648057))) (q (q (w 0x1fec37383eb0712 0x2b410e834b0c32 0xc01580431206 0x207424b89a68057) (w 0x1f8c04380a70a26 0x2bdc58584c30102 0x2941a8812308ee 0x205c248848d080e)) (q (w 0xad410e80690152 0x2d444cd8b1f1036 0x1c01880330056 0x2018c00d0006) (w 0x2401580310092 0x2ba000c0070ab6 0xc003847b0aaa 0xc00080250002)))) (q (q (q (w 0x156c00540018496 0x1e000873a8007 0x96000800d0c61 0x4580803f000d) (w 0x210c2de83ee8057 0xd8c051803900b6 0xac1828b01062a 0x1c0128299043a)) (q (w 0x34001402b8002 0x44d2802a8007 0xc600082988057 0xce18c85290ca5) (w 0x2f4390403b80b6 0x2c0403384d504de 0x10e0038001004a 0x3744a8806f08e1))) (q (q (w 0x16c18c8619023e 0x19fc000824b1602 0x10c4d2800d0016 0x10e00480070002) (w 0x10a024c4070c31 0x13e00081cd0aaa 0x9b40448689064d 0xec32380530cfa)) (q (w 0x14658080490ca6 0x13bc3f584ed0fed 0x142029c2b5086a 0x10c018802b09aa) (w 0x40278007004a 0x1c02480428057 0x132a018c0011602 0x9401886490106))))))) (q (q (q (q (q (q (w 0xac0008b01009e 0x9401d867e804b 0x10c0008b010056 0x2400089a5000e) (w 0x2c0402d86f4804b 0x3400580071086 0x942ad8001004a 0xe52000c001134a)) (q (w 0x125433b40078a46 0x2c000866d0d06 0x1c3534025801a 0x1a9a003c001004a) (w 0x403a40258002 0xc604a80728057 0x2c00380990cd9 0x9401dc001001a))) (q (q (w 0x1c01d805b0062 0x1c2aa80ee800f 0x26401580078e76 0x27040018007800e) (w 0x156c00340038002 0xa0c073403180f2 0xc60188003012a 0xee018807f000d)) (q (w 0xec006800b1085 0xee018800707fe 0x47455a847301f5 0x22c01d805b13ae) (w 0xe01880070006 0x299c0014007899e 0x1a018c00d0016 0x2b4001402b8056)))) (q (q (q (w 0x1c04a82788077 0x2fa018c02b0062 0xc40418653016e 0xe2409f4043800e) (w 0x2fc18c80390eea 0x1b8c37886e10ca6 0xc400686c70ce2 0x13e0418043000e)) (q (w 0x1f5415680f70891 0x57400d86f3010e 0x1dd446b86e706d2 0xc6401c86530682) (w 0x340fc8049017e 0x10c00380310006 0x13e2028c04f0106 0x1d4438b82b50042))) (q (q (w 0x1c01880510e46 0xec02780830086 0x7e432186ae8043 0x19fc33b86750d0a) (w 0x20c027803b0042 0x8600380030086 0x245c08383410ca5 0x1c010847b122a)) (q (w 0xc42ad80310056 0xe00189a50012 0x1c00180570065 0x2c40b40038062) (w 0x1554003c003001a 0x2c00685608017 0xc00086a28043 0x3445d86e88057))))) (q (q (q (q (w 0x2d2a018c02b0006 0x3403180d700fa 0x111402988f30116 0x1d5c5a888170126) (w 0xdc01a403b8006 0xec0018707001a 0x230c3ab8093088a 0xc44cd8b51102e)) (q (w 0x2c00180210056 0x24c02284448043 0x266c5a888170eae 0x8401585610062) (w 0x2c7c001800d0016 0x2e0018b010006 0x1d5a000c0010d4e 0x154039400d8006))) (q (q (w 0x2c0008095001a 0x2c02000c003163e 0x1c012808b01a2 0x42ad800d0006) (w 0x60048003163e 0x1940004003858e 0x275408d8108800f 0x384000400b8002)) (q (w 0x861118000801b 0x2012c2c10001 0x6e4000402b8592 0xd606f80008063) (w 0x201bc0db0001 0xa94000403b81aa 0x11615480008087 0x2027c2ab0001)))) (q (q (q (w 0x540004051844a 0x14e03d8000802b 0x202ac2cd0001 0x209c00040578192) (w 0x17647c800080b7 0x2031c79f0001 0x28d40004017802e 0x19e220800080cb)) (q (w 0x2034c4430001 0x24c4000406f953e 0x1d6460800080e7 0x203cc96b0001) (w 0x3e4000407b81ea 0x206381800080fb 0x2042c5650001 0x9c000408981fe))) (q (q (w 0xbe0178000804f 0x2008c0110001 0x5f400040918f42 0x25616580008127) (w 0x204cc1930001 0x1834000409b96ee 0x2863408000813f 0x2051c1110001)) (q (w 0x45400040a5936a 0x2a608c8000814f 0x2016c02d0001 0x34c0b840018156) (w 0x18404c4017802e 0xc3ab40618512 0x2ae23f80fc8007 0x23c0b8827f0131)))))) (q (q (q (q (q (w 0xba047c061002a 0x29400b402f84de 0xdcc0558092802f 0xe39d87570006) (w 0x19e06180c500cd 0x2049c053009d 0x14c02281cb00ae 0x42c0004057801a)) (q (w 0x8402b8171016a 0xc029800d0126 0x193c217886e80af 0x12ac33a868510f6) (w 0x2c1d740938ce2 0x2e32f86510abe 0xe1a055c1370005 0x27c037810b0f1a))) (q (q (w 0x6c354407b80f6 0x15a056c0e30396 0x6c01340af806a 0x206c296802e804f) (w 0x5cc017c6a3120a 0x10c04f821b00c6 0x9c4428559012a 0x25602b80530156)) (q (w 0x4600880251531 0x16cc02f83611035 0xe405381010ec6 0x100404b402593ae) (w 0xc341dd883507d2 0x38c0e5848309a6 0x3042b080250f1a 0x221401380110126)))) (q (q (q (w 0x15c029803b0156 0x4604a80af055a 0x205c4ad89611185 0x642af839310ca) (w 0x134c18683bb005e 0x18c5a281730f1a 0x27c037816f0436 0x4404480790086)) (q (w 0x14c060803b012a 0x15c05580af110a 0xc01f8b008023 0xa008c0090022) (w 0x44000805704c2 0x3b405d89268023 0x44c3ea88168033 0x158443389fb08ea))) (q (q (w 0xf7c00f8b450aa2 0x2a643f28191010e 0x67402282ad0396 0x19c45981f50072) (w 0x28c085804100e2 0x6418280631676 0x6c00180110116 0x64045830500c6)) (q (w 0x28a012c0030022 0x64012805100a6 0x25a008c0030022 0x1ea00cc6f306c6) (w 0x14c0088555015a 0xc1400c4025801a 0x340018035004a 0x1fbc304806a8033))))) (q (q (q (q (w 0x13bc17885b30b6a 0x230c08b82bf0e0e 0x206c40b84451336 0x156c32888650182) (w 0xec58085550aba 0x440068019006a 0xa2006c00900a6 0x400180110632)) (q (w 0x5600a8171001a 0x14f40f5891106e1 0x3cc25480e50a0a 0x155402a808509a2) (w 0xeac009801f008a 0x13c02c855b0096 0x178a00cc003002e 0x1dc1f1806d0a12))) (q (q (w 0x1b2012c1eb0006 0x9424d83170a3a 0x1c4001891106e2 0x64173854b039e) (w 0x12c00f80130756 0x15742ad855500b2 0x114027802d0022 0x340018015002e)) (q (w 0x4400d80328027 0x3400080130006 0x402980a48003 0x1fc417886e28027) (w 0x7ec1f585b5001e 0x126c24b83870a7a 0x1944eb81f5055a 0x6c473805b0136)))) (q (q (q (w 0xec02980350046 0xc2ae855b0aaa 0xec428f802100ba 0xb400980730182) (w 0x3400180110002 0x794015828e801f 0x8428f800f0016 0x156c2ae802d0002)) (q (w 0x60088003001a 0x20403e80690a95 0x2845ad400b8082 0x184038800b060a) (w 0x2c404780750aaa 0x44045809904fe 0x2c400d80010006 0x22c008809904fe))) (q (q (w 0x605480030002 0x2cc42e4003899e 0x174c2c086090856 0x1444000400b8ec6) (w 0x3e4d28000801b 0x11a008cb1f0001 0x15542ac80050172 0xc30c800f00fe)) (q (w 0x1814000809d0022 0x2002c5550022 0xc14006400f835e 0x123c1cd836e801b) (w 0x12432986490eea 0x6c437680010632 0x3400084db0dda 0x1bb401981b08027)))))))) (q (q (q (w 0x4c01c800109b6 0x772009c0030022 0x2340654015807a 0x404138826902ce) (w 0x2c3c181c10206 0x1c5c215825b107e 0x186439183eb002a 0x1a3c39684af00fe)) (q (w 0x136c3a7892f0e9e 0x3400780010aba 0xfac29b86488017 0x1c8c2158619008e) (w 0x20c38b855f125e 0x42ae84db0e9e 0x4c0058039001e 0x181400180050022))) (q (q (w 0x1af430c86a3000b 0x22b2001c003000a 0xcc329883d003a 0x44d280110632) (w 0x2092002c001099e 0xc4026883d15ea 0x1fc18c86190ac2 0x1400880411106)) (q (w 0x42678003134a 0x1604880038012 0xdc00287bf0005 0xc0008b1f134a) (w 0xc26d80068007 0x2 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h69 h95 h107 h120 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2525208 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1199,(R u107 Z2256 107),Z3864⟩,⟨Z498,Z1425,(R (R Z2539 u81 81) u97 97),Z3978⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1653 u95 95),(R (R Z2938 u59 59) u61 61),Z4107⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2006 u111 111),Z3462,(R (R Z964 u67 67) u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1265,(R (R Z2326 u111 111) u125 125),Z3908⟩,⟨Z594,(R (R Z1473 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z4025⟩,⟨Z784,(R u34 Z1811 34),Z2997,Z4136⟩,⟨(R u82 Z1012 82),Z2046,Z3578,(R u82 Z1012 82)⟩⟩,⟨⟨Z310,(R u82 Z1329 82),Z2362,Z3931⟩,⟨Z618,Z1527,(R (R Z2752 u119 119) u125 125),(R Z4046 u120 120)⟩,⟨Z806,Z1881,(R (R Z3198 u61 61) u64 64),Z4156⟩,⟨(R u18 Z1094 18),(R u34 Z2135 34),Z3639,(R u18 Z1094 18)⟩⟩,⟨⟨Z382,(R (R Z1392 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3955⟩,⟨(R Z667 u73 73),Z1549,(R u63 (R u55 Z2821 55) 63),Z4069⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),(R u128 (R Z3316 u120 120) 128),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u55 Z1148 55),(R u107 Z2211 107),Z3774,(R u55 Z1148 55)⟩⟩⟩,⟨⟨⟨Z184,Z1211,Z2262,Z3874⟩,⟨Z518,Z1429,(R u34 (R u18 Z2561 18) 34),Z3987⟩,⟨(R Z772 u111 111),(R u98 Z1735 98),Z2958,Z4111⟩,⟨Z970,Z2011,Z3488,Z970⟩⟩,⟨⟨(R u69 Z275 69),(R (R Z1285 u73 73) u81 81),Z2331,Z3913⟩,⟨Z601,(R (R Z1497 u95 95) u125 125),Z2682,(R Z4030 u120 120)⟩,⟨Z788,(R u98 Z1828 98),Z3016,Z4141⟩,⟨(R u69 Z1052 69),(R Z2060 u120 120),Z3591,(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 Z328 69),Z1337,Z2367,(R Z3936 u120 120)⟩,⟨Z630,Z1532,Z2787,Z4053⟩,⟨Z810,(R u69 Z1888 69),(R u128 Z3214 128),Z4160⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3735,(R u82 Z1109 82)⟩⟩,⟨⟨Z392,Z1398,(R u128 Z2473 128),Z3960⟩,⟨Z707,Z1606,(R u55 Z2829 55),Z4073⟩,⟨(R u82 Z906 82),(R u98 Z1944 98),Z3325,(R u82 Z906 82)⟩,⟨Z1167,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3833,Z1167⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1222,(R (R Z2297 u47 47) u61 61),Z3895⟩,⟨(R u107 Z545 107),Z1437,(R u98 (R u82 Z2587 82) 98),Z4013⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2964 u123 123) u125 125),Z4126⟩,⟨(R u82 Z997 82),Z2020,Z3496,(R u82 Z997 82)⟩⟩,⟨⟨(R u69 Z282 69),(R u18 Z1297 18),Z2341,Z3918⟩,⟨Z607,Z1502,(R u55 Z2703 55),Z4034⟩,⟨Z792,(R u98 Z1838 98),(R (R Z3093 u59 59) u64 64),Z4148⟩,⟨(R u69 Z1059 69),Z2064,Z3613,(R u69 Z1059 69)⟩⟩,⟨⟨Z335,(R (R Z1366 u31 31) u59 59),Z2374,Z3943⟩,⟨Z647,Z1536,(R Z2801 u120 120),Z4058⟩,⟨Z815,(R u69 Z1898 69),(R u128 Z3218 128),(R Z4164 u120 120)⟩,⟨(R u82 Z1121 82),(R u98 Z2158 98),Z3756,(R u82 Z1121 82)⟩⟩,⟨⟨Z400,Z1403,Z2479,Z3966⟩,⟨Z718,(R (R Z1630 u31 31) u64 64),(R u55 Z2865 55),Z4078⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1955,Z3337,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2240,Z3841,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z1234 u120 120),Z2309,Z3901⟩,⟨Z565,Z1447,Z2630,Z4019⟩,⟨Z780,(R u107 Z1789 107),Z2990,Z4131⟩,⟨(R u82 Z1007 82),Z2039,Z3542,(R u82 Z1007 82)⟩⟩,⟨⟨Z300,(R u82 Z1322 82),Z2357,Z3924⟩,⟨Z614,Z1510,(R (R Z2747 u119 119) u125 125),Z4041⟩,⟨Z796,Z1852,(R u128 Z3115 128),Z4152⟩,⟨(R u69 Z1069 69),(R u107 Z2102 107),Z3618,(R u69 Z1069 69)⟩⟩,⟨⟨(R u69 Z342 69),Z1375,Z2380,Z3949⟩,⟨Z654,Z1542,(R u63 (R u55 Z2814 55) 63),Z4063⟩,⟨Z821,(R u34 Z1917 34),(R u128 (R u127 Z3294 127) 128),Z821⟩,⟨Z1135,Z2166,Z3762,Z1135⟩⟩,⟨⟨Z405,Z1415,Z2511,Z3974⟩,⟨Z722,(R u128 Z1648 128),Z2922,(R Z4095 u120 120)⟩,⟨Z948,(R u55 Z1974 55),Z3439,Z948⟩,⟨Z1191,(R u107 Z2252 107),Z3858,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1200,(R u107 Z2257 107),Z3866⟩,⟨(R (R Z509 u66 66) u73 73),Z1426,(R u34 (R u18 Z2551 18) 34),Z3979⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2946,Z4108⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),Z3463,(R (R Z966 u67 67) u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1268,(R (R Z2328 u111 111) u125 125),Z3909⟩,⟨Z595,Z1479,(R (R Z2646 u119 119) u123 123),Z4027⟩,⟨Z785,(R u34 Z1812 34),Z2998,(R Z4137 u120 120)⟩,⟨Z1023,Z2052,Z3579,Z1023⟩⟩,⟨⟨Z318,(R u82 Z1331 82),Z2363,Z3933⟩,⟨Z621,Z1528,Z2753,Z4048⟩,⟨Z807,(R u69 Z1882 69),(R (R Z3199 u61 61) u64 64),Z4157⟩,⟨(R u82 Z1103 82),(R u34 Z2137 34),Z3641,(R u82 Z1103 82)⟩⟩,⟨⟨Z385,(R (R Z1393 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3956⟩,⟨Z694,Z1550,(R u63 (R u55 Z2823 55) 63),Z4070⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z3317,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1150 u31 31),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3813,(R Z1150 u31 31)⟩⟩⟩,⟨⟨⟨Z185,Z1213,Z2267,Z3875⟩,⟨Z524,Z1430,(R u98 (R u82 Z2577 82) 98),Z3993⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1736 98),(R (R Z2959 u123 123) u125 125),Z4112⟩,⟨(R u18 Z971 18),Z2013,Z3489,(R u18 Z971 18)⟩⟩,⟨⟨(R u69 Z276 69),(R (R Z1286 u73 73) u81 81),Z2332,(R Z3914 u120 120)⟩,⟨Z604,(R (R Z1499 u95 95) u125 125),(R Z2696 u120 120),Z4031⟩,⟨Z789,(R u98 Z1829 98),Z3017,Z4142⟩,⟨Z1053,(R Z2061 u120 120),Z3593,Z1053⟩⟩,⟨⟨(R u69 Z329 69),Z1341,Z2368,Z3938⟩,⟨Z631,Z1533,Z2788,Z4055⟩,⟨Z811,Z1892,(R u128 Z3215 128),Z4161⟩,⟨(R u82 Z1113 82),(R u98 Z2152 98),Z3737,(R u82 Z1113 82)⟩⟩,⟨⟨Z395,Z1399,(R u128 Z2475 128),Z3963⟩,⟨Z712,Z1617,(R u55 Z2860 55),Z4074⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z3327,(R u82 Z907 82)⟩,⟨(R Z1176 u95 95),Z2223,Z3835,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1225,(R (R Z2299 u47 47) u61 61),Z3896⟩,⟨(R u107 Z548 107),Z1439,Z2594,Z4015⟩,⟨Z777,(R u107 Z1777 107),Z2965,Z4127⟩,⟨(R u82 Z998 82),Z2021,Z3498,(R u82 Z998 82)⟩⟩,⟨⟨Z287,(R u18 Z1303 18),Z2343,Z3919⟩,⟨Z611,Z1503,Z2733,Z4035⟩,⟨Z793,(R u98 Z1839 98),(R (R Z3094 u59 59) u64 64),Z4149⟩,⟨(R u69 Z1063 69),Z2070,Z3614,(R u69 Z1063 69)⟩⟩,⟨⟨Z336,(R (R Z1367 u31 31) u59 59),Z2375,Z3944⟩,⟨Z648,Z1538,(R Z2805 u120 120),Z4059⟩,⟨Z817,(R Z1899 u97 97),(R Z3228 u125 125),Z4167⟩,⟨Z1126,(R u98 Z2160 98),Z3758,Z1126⟩⟩,⟨⟨Z401,Z1404,(R u128 Z2481 128),Z3969⟩,⟨Z719,(R (R Z1631 u31 31) u64 64),(R u55 Z2866 55),Z4079⟩,⟨Z917,Z1958,Z3339,Z917⟩,⟨(R (R Z1181 u95 95) u119 119),Z2241,Z3848,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1235,(R (R Z2323 u111 111) u125 125),Z3902⟩,⟨Z588,(R (R Z1469 u31 31) u61 61),Z2636,Z4020⟩,⟨Z781,(R (R Z1795 u67 67) u97 97),Z2991,Z4132⟩,⟨(R u82 Z1008 82),Z2041,Z3572,(R u82 Z1008 82)⟩⟩,⟨⟨Z305,(R u82 Z1323 82),Z2358,Z3925⟩,⟨Z615,Z1513,(R (R Z2748 u119 119) u125 125),Z4043⟩,⟨Z797,Z1866,Z3117,Z4153⟩,⟨(R u18 Z1077 18),(R (R Z2115 u73 73) u97 97),Z3619,(R u18 Z1077 18)⟩⟩,⟨⟨Z346,Z1381,Z2381,Z3951⟩,⟨(R u69 Z658 69),Z1545,(R u63 (R u55 Z2815 55) 63),Z4064⟩,⟨Z826,(R u34 Z1918 34),(R u128 (R u127 Z3296 127) 128),Z826⟩,⟨(R u55 Z1136 55),(R u107 Z2198 107),Z3763,(R u55 Z1136 55)⟩⟩,⟨⟨(R u1 Z408 1),Z1421,Z2525,Z3975⟩,⟨Z723,(R u128 Z1650 128),(R (R Z2933 u59 59) u61 61),Z4104⟩,⟨Z950,Z1985,Z3452,Z950⟩,⟨Z1192,(R u107 Z2253 107),Z3859,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1202,(R u107 Z2258 107),Z3868⟩,⟨(R (R Z510 u66 66) u73 73),Z1427,(R u34 (R u18 Z2557 18) 34),Z3980⟩,⟨Z751,(R u34 (R u1 Z1669 1) 34),Z2947,Z4109⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),Z3465,(R (R Z967 u67 67) u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1274,Z2329,Z3911⟩,⟨Z599,(R (R Z1495 u95 95) u125 125),Z2647,Z4028⟩,⟨Z786,(R u98 Z1826 98),Z3012,Z4139⟩,⟨(R Z1046 u5 5),Z2055,Z3582,(R Z1046 u5 5)⟩⟩,⟨⟨Z320,(R u82 Z1332 82),Z2364,Z3934⟩,⟨Z622,Z1529,Z2755,Z4049⟩,⟨Z808,Z1886,(R (R Z3200 u61 61) u64 64),(R Z4158 u120 120)⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3661,(R u82 Z1107 82)⟩⟩,⟨⟨Z386,Z1394,(R (R Z2460 u47 47) u64 64),(R Z3957 u120 120)⟩,⟨Z695,Z1551,(R u63 (R u55 Z2824 55) 63),Z4071⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1942 98),Z3318,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1156,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3816,Z1156⟩⟩⟩,⟨⟨⟨Z187,Z1214,Z2275,Z3879⟩,⟨Z529,Z1432,(R u98 (R u82 Z2583 82) 98),Z4005⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1739 98),(R (R Z2960 u123 123) u125 125),Z4113⟩,⟨(R u18 Z981 18),Z2016,Z3491,(R u18 Z981 18)⟩⟩,⟨⟨(R u69 Z277 69),(R (R Z1287 u73 73) u81 81),Z2333,Z3916⟩,⟨Z605,Z1500,(R Z2699 u120 120),Z4032⟩,⟨Z790,(R u98 Z1836 98),Z3071,(R Z4145 u120 120)⟩,⟨(R u69 Z1057 69),(R Z2062 u120 120),Z3595,(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1363 u31 31) u59 59),Z2369,Z3939⟩,⟨Z634,Z1534,Z2789,Z4056⟩,⟨Z812,(R u69 Z1893 69),(R u128 Z3216 128),(R Z4162 u120 120)⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),Z3739,(R u82 Z1115 82)⟩⟩,⟨⟨Z398,Z1400,(R u128 Z2477 128),Z3964⟩,⟨Z715,(R (R Z1628 u31 31) u64 64),(R u55 Z2862 55),(R Z4075 u120 120)⟩,⟨(R u82 Z909 82),(R u98 Z1949 98),Z3328,(R u82 Z909 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2235,Z3837,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z1230 u120 120),(R (R Z2300 u47 47) u61 61),Z3897⟩,⟨(R u107 Z557 107),Z1441,Z2623,Z4017⟩,⟨Z778,Z1778,Z2966,Z4128⟩,⟨(R u82 Z999 82),Z2029,Z3521,(R u82 Z999 82)⟩⟩,⟨⟨Z288,(R u82 Z1316 82),Z2345,Z3922⟩,⟨Z612,Z1504,Z2736,Z4038⟩,⟨Z794,(R u98 Z1840 98),(R (R Z3096 u59 59) u64 64),Z4150⟩,⟨Z1064,(R u107 Z2091 107),Z3615,Z1064⟩⟩,⟨⟨(R u69 Z340 69),Z1369,Z2376,Z3945⟩,⟨(R u69 Z652 69),Z1540,(R u63 (R u55 Z2808 55) 63),Z4060⟩,⟨Z818,Z1905,(R u128 (R u127 Z3291 127) 128),Z818⟩,⟨Z1129,(R u98 Z2161 98),Z3759,Z1129⟩⟩,⟨⟨Z402,Z1412,(R Z2483 u111 111),Z3971⟩,⟨Z720,(R u128 Z1645 128),(R u55 Z2869 55),Z4091⟩,⟨Z926,(R u55 Z1961 55),Z3341,Z926⟩,⟨Z1182,Z2242,Z3849,Z1182⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z1248,(R Z2324 u111 111),Z3903⟩,⟨Z590,(R (R Z1470 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z4022⟩,⟨Z782,Z1799,Z2994,Z4134⟩,⟨(R u82 Z1009 82),Z2042,Z3574,(R u82 Z1009 82)⟩⟩,⟨⟨Z308,(R u82 Z1325 82),Z2359,Z3928⟩,⟨Z616,Z1515,(R (R Z2750 u119 119) u125 125),Z4044⟩,⟨Z804,(R Z1875 u5 5),(R Z3121 u123 123),(R Z4154 u120 120)⟩,⟨(R u18 Z1083 18),(R u34 Z2125 34),Z3620,(R u18 Z1083 18)⟩⟩,⟨⟨Z353,(R (R Z1389 u95 95) u123 123),Z2435,Z3952⟩,⟨(R u69 Z659 69),Z1546,(R u63 (R u55 Z2817 55) 63),Z4065⟩,⟨Z828,(R u34 Z1924 34),(R u128 (R u127 Z3297 127) 128),Z828⟩,⟨(R u55 Z1139 55),(R u107 Z2200 107),Z3764,(R u55 Z1139 55)⟩⟩,⟨⟨(R u1 Z411 1),Z1423,(R (R Z2537 u81 81) u97 97),Z3976⟩,⟨Z724,(R u128 Z1651 128),(R (R Z2934 u59 59) u61 61),Z4105⟩,⟨Z952,Z1988,Z3456,Z952⟩,⟨Z1196,(R u107 Z2254 107),Z3860,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1210,(R u107 Z2259 107),Z3873⟩,⟨Z512,Z1428,(R u34 (R u18 Z2560 18) 34),Z3985⟩,⟨Z752,(R u34 (R Z1729 u2 2) 34),Z2948,(R Z4110 u120 120)⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2010 u111 111) u119 119),Z3467,(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1282 u73 73) u81 81),Z2330,Z3912⟩,⟨Z600,(R (R Z1496 u95 95) u125 125),Z2681,Z4029⟩,⟨Z787,(R u98 Z1827 98),Z3015,Z4140⟩,⟨Z1051,(R Z2058 u120 120),Z3589,Z1051⟩⟩,⟨⟨(R Z323 u5 5),(R u82 Z1334 82),Z2365,Z3935⟩,⟨Z628,Z1530,Z2776,Z4050⟩,⟨Z809,(R u69 Z1887 69),(R (R Z3201 u61 61) u64 64),Z4159⟩,⟨(R u82 Z1108 82),(R u98 Z2148 98),Z3733,(R u82 Z1108 82)⟩⟩,⟨⟨Z391,Z1395,(R Z2461 u64 64),Z3959⟩,⟨Z703,Z1552,(R u63 (R u55 Z2826 55) 63),Z4072⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),Z3321,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1161,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3821,Z1161⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1216,Z2276,Z3881⟩,⟨Z544,Z1436,(R u98 (R u82 Z2586 82) 98),(R Z4009 u120 120)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1742 98),(R (R Z2961 u123 123) u125 125),Z4124⟩,⟨(R u18 Z985 18),Z2019,Z3495,(R u18 Z985 18)⟩⟩,⟨⟨(R u69 Z281 69),Z1288,Z2339,Z3917⟩,⟨Z606,Z1501,Z2700,Z4033⟩,⟨Z791,(R u98 Z1837 98),(R (R Z3092 u59 59) u64 64),(R Z4146 u120 120)⟩,⟨Z1058,(R Z2063 u120 120),Z3596,Z1058⟩⟩,⟨⟨Z334,(R (R Z1364 u31 31) u59 59),Z2370,Z3940⟩,⟨(R u69 Z646 69),Z1535,(R Z2800 u120 120),Z4057⟩,⟨Z814,(R u69 Z1894 69),(R u128 Z3217 128),(R Z4163 u120 120)⟩,⟨(R u82 Z1120 82),(R u98 Z2157 98),Z3741,(R u82 Z1120 82)⟩⟩,⟨⟨Z399,Z1401,(R u128 Z2478 128),Z3965⟩,⟨Z716,(R (R Z1629 u31 31) u64 64),(R u55 Z2863 55),Z4077⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),Z3333,(R u82 Z910 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2236,Z3840,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z1231 u120 120),(R (R Z2302 u47 47) u61 61),Z3900⟩,⟨(R (R Z559 u67 67) u73 73),Z1442,Z2624,Z4018⟩,⟨Z779,(R u107 Z1780 107),Z2969,(R Z4129 u120 120)⟩,⟨(R u82 Z1000 82),Z2031,Z3538,(R u82 Z1000 82)⟩⟩,⟨⟨Z293,(R u82 Z1319 82),Z2356,Z3923⟩,⟨Z613,Z1509,Z2745,Z4040⟩,⟨Z795,(R u98 Z1841 98),(R u128 Z3110 128),Z4151⟩,⟨(R u69 Z1065 69),(R u107 Z2093 107),Z3616,(R u69 Z1065 69)⟩⟩,⟨⟨(R u69 Z341 69),Z1370,Z2377,Z3946⟩,⟨(R u69 Z653 69),Z1541,(R u63 (R u55 Z2811 55) 63),(R Z4061 u120 120)⟩,⟨Z820,(R u34 Z1916 34),(R u128 (R u127 Z3293 127) 128),Z820⟩,⟨(R u55 Z1133 55),(R u98 Z2163 98),Z3760,(R u55 Z1133 55)⟩⟩,⟨⟨Z403,Z1413,Z2488,Z3972⟩,⟨Z721,(R u128 Z1647 128),Z2912,Z4093⟩,⟨Z940,(R u55 Z1968 55),Z3385,Z940⟩,⟨Z1190,(R u107 Z2250 107),Z3854,Z1190⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z1262,(R (R Z2325 u111 111) u125 125),Z3906⟩,⟨Z593,(R (R Z1471 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z4024⟩,⟨Z783,(R u34 Z1810 34),Z2995,Z4135⟩,⟨(R u82 Z1011 82),Z2044,Z3575,(R u82 Z1011 82)⟩⟩,⟨⟨Z309,(R u82 Z1328 82),Z2361,Z3930⟩,⟨Z617,Z1516,(R Z2751 u125 125),Z4045⟩,⟨Z805,Z1880,Z3177,Z4155⟩,⟨(R u18 Z1089 18),(R u34 Z2131 34),Z3632,(R u18 Z1089 18)⟩⟩,⟨⟨Z380,(R (R Z1390 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3954⟩,⟨(R u69 Z664 69),Z1548,(R u63 (R u55 Z2820 55) 63),Z4067⟩,⟨Z829,(R u98 Z1932 98),(R u128 (R u127 Z3300 127) 128),Z829⟩,⟨(R u55 Z1145 55),(R u107 Z2205 107),Z3765,(R u55 Z1145 55)⟩⟩,⟨⟨Z497,Z1424,(R (R Z2538 u81 81) u97 97),(R Z3977 u120 120)⟩,⟨(R (R Z747 u31 31) u47 47),(R u128 Z1652 128),(R (R Z2935 u59 59) u61 61),Z4106⟩,⟨Z961,(R (R Z2005 u111 111) u119 119),Z3460,Z961⟩,⟨Z1197,(R u107 Z2255 107),Z3861,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
