import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 16643981424) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 1433647) (lf 14295916693) (lf 3350935)) (node (lf 3422773267) (lf 16443154581) (lf 68725987057693) (lf 3506557)) (node (lf 86322065875085) (lf 103916399599773) (lf 129758144512202) (lf 128653464518686)) (node (lf 811043) (lf 129207314800843) (lf 16712114409) (lf 128655746220096))) (node (node (lf 92919001391241) (lf 1450033) (lf 1777753) (lf 3342667)) (node (lf 47832447049751) (lf 66524279136309) (lf 9298154428528259072156) (lf 128652524994576)) (node (lf 1288047087694561294) (lf 12953559225) (lf 925775) (lf 100067235512366)) (node (lf 127005338443943) (lf 15906611405) (lf 1843393) (lf 13825343566))) (node (node (lf 112161729937549) (lf 106114751766673) (lf 136904298930391) (lf 3408225)) (node (lf 119307280490633) (lf 136901614297241) (lf 1876195) (lf 128653061865496)) (node (lf 53328528793617) (lf 125358554317000) (lf 1666395641519816786) (lf 102266795671606)) (node (lf 11879653513) (lf 6510207049) (lf 3522841) (lf 15369715802))) (node (node (lf 11745353871) (lf 133053122248883) (lf 121510733439179) (lf 3506547)) (node (lf 32437673615371) (lf 1548349) (lf 1908841) (lf 128653330300956)) (node (lf 88521357598865) (lf 7047028807) (lf 112434676543674628493180980) (lf 119859250413626)) (node (lf 3288703019) (lf 133605092925651) (lf 3408169) (lf 917605)))) (node (node (node (lf 1237135) (lf 3288719399) (lf 14832803989) (lf 3506497)) (node (lf 117108525703317) (lf 1396146674501828630) (lf 123709890977949) (lf 85771570872336)) (node (lf 103914654638221) (lf 106115557073053) (lf 1941613) (lf 138549069316126)) (node (lf 1876137) (lf 1679437) (lf 2072701) (lf 138551351017536))) (node (node (lf 2885787659) (lf 62126769446959) (lf 66526963769431) (lf 3424599)) (node (lf 118208171548823) (lf 66524279136297) (lf 15101272225) (lf 85772107743256)) (node (lf 87971601793166) (lf 869298094524989600) (lf 876591) (lf 113261375242286)) (node (lf 12282355879) (lf 647243) (lf 3195139) (lf 119861129461846))) (node (node (lf 25840603766799) (lf 864788446912544912) (lf 136903762043033) (lf 3539297)) (node (lf 6789122479188201341064) (lf 9150449853405433594024) (lf 1892455) (lf 86871887822876)) (node (lf 53328528777241) (lf 127007486189767) (lf 133605898215603) (lf 119858981978166)) (node (lf 8560118009301034123400) (lf 7583948817) (lf 3359007) (lf 136354072559706))) (node (node (lf 79724190736521) (lf 3825639475) (lf 120960977551514) (lf 3342709)) (node (lf 50031738707979) (lf 68723839311931) (lf 66528037642281) (lf 95668115193886)) (node (lf 123705863954577) (lf 598025) (lf 139104664576213) (lf 126456320278586)) (node (lf 7315267629) (lf 133055269994707) (lf 3195187) (lf 16644874360)))) (node (node (node (lf 1630359) (lf 3154436111) (lf 1540279456911474710) (lf 3227973)) (node (lf 1237015) (lf 100617327796375) (lf 139103322218709) (lf 102264245534736)) (node (lf 6936696433977169445004) (lf 9298010295745849426076) (lf 110016382146554406048989228) (lf 12885426211)) (node (lf 125356406571176) (lf 761933) (lf 1711436585126035516) (lf 917571))) (node (node (lf 5033385995) (lf 62126769446953) (lf 66526963769429) (lf 3359067)) (node (lf 12282224791) (lf 106115288719541) (lf 133606435250403) (lf 102264782405656)) (node (lf 18144022470681) (lf 811075) (lf 13503521123394619293742) (lf 11677769774)) (node (lf 3288670247) (lf 5302214671) (lf 3350935) (lf 126458199326806))) (node (node (lf 43433863667727) (lf 63225610018867) (lf 136903761928345) (lf 3211625)) (node (lf 7969822190145161576584) (lf 1414163272302936090) (lf 6913024039) (lf 102265050841116)) (node (lf 35736342700049) (lf 15503794375) (lf 133605831098546) (lf 128655075131446)) (node (lf 102816082665643) (lf 12396716463577138528272) (lf 3522847) (lf 128657893703776))) (node (node (lf 792713258540826760) (lf 7852171285) (lf 53332555817037) (lf 3424633)) (node (lf 120409073901723) (lf 68723839311925) (lf 128108608430249) (lf 10603749406)) (node (lf 123705863938193) (lf 15638143177) (lf 9150688575524852891828) (lf 138550948364346)) (node (lf 11611234445) (lf 7852433491) (lf 3424567) (lf 15435956326)))) (node (node (node (lf 11342585993) (lf 96768768688294) (lf 118761685926086) (lf 3211591)) (node (lf 47832447000599) (lf 101167352037526) (lf 139103053717661) (lf 119856431841296)) (node (lf 8117414157133615890572) (lf 1441187618913452080) (lf 1135037413930598572) (lf 15435874339)) (node (lf 56628540203047) (lf 7315496973) (lf 2072801) (lf 13825253454))) (node (node (lf 42333143965709) (lf 97318524526737) (lf 123709622509781) (lf 3539291)) (node (lf 48930482233367) (lf 106115288719513) (lf 827491) (lf 119856968712216)) (node (lf 18144022437905) (lf 1745097) (lf 925745) (lf 11677859886)) (node (lf 11879653543) (lf 13893157006) (lf 3383707) (lf 136353804124246))) (node (node (lf 13892722831) (lf 133602945179827) (lf 1558296054712647754) (lf 3285391)) (node (lf 50029859676187) (lf 103366643826858) (lf 127558852821190) (lf 119857237147676)) (node (lf 88521357631641) (lf 15503909063) (lf 68727329415221) (lf 138550679928886)) (node (lf 102266259734699) (lf 63228026216531) (lf 3309861) (lf 138553498501216))) (node (node (lf 1543675923) (lf 16443154611) (lf 68725718605901) (lf 3219847)) (node (lf 1286173) (lf 106115557187757) (lf 7181459531) (lf 123155906297886)) (node (lf 8265006124671624741008) (lf 99740291179273090748661770) (lf 1693419988130267224) (lf 123158187999296)) (node (lf 15906250925) (lf 7852433429) (lf 3391803) (lf 15704391786))))) (node (node (node (node (node (lf 1171593) (lf 16912449648) (lf 1171593) (lf 1171593)) (lf 26941189349415) (lf 14832836821) (lf 3375425)) (node (lf 15944596496403) (lf 9002857885867424759956) (lf 105180088500219139439820828) (lf 3539325)) (node (lf 103914386186389) (lf 139100906021037) (lf 129758144512170) (lf 10604118046)) (node (lf 10773348927599370633250) (lf 119860593524939) (lf 16712016089) (lf 12885819456))) (node (node (lf 110511187435657) (lf 35737416622125) (lf 53332287348821) (lf 3244369)) (node (lf 10256777031044749778962) (lf 35737953558569) (lf 1843297) (lf 9664593936)) (node (lf 720663361889681550) (lf 12953526449) (lf 925743) (lf 102266258800686)) (node (lf 12282306727) (lf 15906480269) (lf 138555109933248) (lf 133054732320846))) (node (node (lf 112161730035853) (lf 106114751733905) (lf 123709622509721) (lf 3440993)) (node (lf 119309428007061) (lf 106115288703129) (lf 1908965) (lf 10201464856)) (node (lf 53330676293663) (lf 1630279) (lf 1666395641519816754) (lf 105565330604086)) (node (lf 15637815465) (lf 7583948873) (lf 3391773) (lf 126458467762266))) (node (node (lf 13892837519) (lf 133053390684339) (lf 120410684874907) (lf 3539315)) (node (lf 50029859659787) (lf 35738222026805) (lf 66528037642343) (lf 10469900316)) (node (lf 106113677910169) (lf 4899528713) (lf 112434676557187076642734132) (lf 123157785346106)) (node (lf 4094009387) (lf 133605361361107) (lf 3244331) (lf 1876080)))) (node (node (node (lf 1368207) (lf 3288719375) (lf 9003002018649834406036) (lf 3522881)) (node (lf 117110136348821) (lf 1396146674501730326) (lf 121510733455517) (lf 86871082516496)) (node (lf 103914386137229) (lf 139101174472877) (lf 68727060930667) (lf 11677319203)) (node (lf 1482925) (lf 630859) (lf 1711436585663037532) (lf 13825065027))) (node (node (lf 1812062219) (lf 62125695688721) (lf 53332287348761) (lf 3490135)) (node (lf 12282175639) (lf 66524279136281) (lf 123709823844512) (lf 86871619387416)) (node (lf 87971601760398) (lf 581699) (lf 843855) (lf 117659421818926)) (node (lf 127005875364007) (lf 647239) (lf 3227907) (lf 123159664394326))) (node (node (lf 43432789811215) (lf 864788446912512144) (lf 123709622493337) (lf 3162467)) (node (lf 7969714099905612644488) (lf 1531963) (lf 7047274567) (lf 10469269532)) (node (lf 35736342732817) (lf 13893181639) (lf 134156727894226) (lf 123157516910646)) (node (lf 1400875) (lf 7584096333) (lf 3408159) (lf 138553095848026))) (node (node (lf 97317584773257) (lf 7852171315) (lf 120410617757850) (lf 3252619)) (node (lf 102815008792731) (lf 68723570860085) (lf 108807456308923179341512744) (lf 100066161770526)) (node (lf 88521223381137) (lf 7047159881) (lf 139104664576181) (lf 128655343566906)) (node (lf 7315365933) (lf 133055538430163) (lf 3309875) (lf 16912449637)))) (node (node (node (lf 1630375) (lf 97318524510375) (lf 1540279456911376406) (lf 3260741)) (node (lf 30238247673875) (lf 828762948696850582) (lf 123709890928797) (lf 105562780467216)) (node (lf 8117288054694580748428) (lf 9298023808193998979228) (lf 139104127639757) (lf 13825064995)) (node (lf 1368103) (lf 893005) (lf 16980484317) (lf 117661569302606))) (node (node (lf 5033517067) (lf 62126769446929) (lf 53332287234073) (lf 3391835)) (node (lf 14429708439) (lf 101717107974297) (lf 128658297356515) (lf 105563317338136)) (node (lf 18144022470673) (lf 630857) (lf 7584194665) (lf 15369355310)) (node (lf 3825541159) (lf 13893189830) (lf 3449251) (lf 128657222615126))) (node (node (lf 9961593105863934074890) (lf 63225878470707) (lf 9150593986187843240136) (lf 3244397)) (node (lf 7969822190145161560200) (lf 1414162721943142426) (lf 6912794663) (lf 105563585773596)) (node (lf 53328528744465) (lf 127008023109831) (lf 2007157) (lf 12214730806)) (node (lf 129204361732267) (lf 1728595) (lf 3178789) (lf 15033303136))) (node (node (lf 792721505079378060) (lf 12416622771) (lf 68725987057755) (lf 3449251)) (node (lf 119857371906203) (lf 68723839311917) (lf 1117020816129425608) (lf 113260301500446)) (node (lf 123708011454621) (lf 15638012041) (lf 9298276040562678857908) (lf 113262583201856)) (node (lf 15906218155) (lf 6241853525) (lf 3506487) (lf 133056342933606)))) (node (node (node (lf 13490069641) (lf 96768768688270) (lf 118761685926038) (lf 3293511)) (node (lf 30238650327059) (lf 100617260679318) (lf 139103053652125) (lf 123154966773776)) (node (lf 1302559) (lf 1441187618913452064) (lf 1135037413527748780) (lf 917539)) (node (lf 10847144907794660253730) (lf 14832738507) (lf 2072769) (lf 15369617486))) (node (node (lf 95118293082253) (lf 106114751783081) (lf 136903762043093) (lf 3244381)) (node (lf 84628054252200188107210772) (lf 136902151184567) (lf 860261) (lf 123155503644696)) (node (lf 35736342749209) (lf 1876169) (lf 62129722695729) (lf 133052584837166)) (node (lf 12416524455) (lf 113813011087502) (lf 3244303) (lf 138552827412566))) (node (node (lf 96217938927759) (lf 133603213615283) (lf 1558296054712647706) (lf 3359091)) (node (lf 50031738724379) (lf 103366643826842) (lf 127558852821158) (lf 123155772080156)) (node (lf 88521357631633) (lf 1646665) (lf 68727597867093) (lf 105565599039546)) (node (lf 128654538801323) (lf 50033618214931) (lf 3326245) (lf 15435874405))) (node (node (lf 1812111379) (lf 12685090997) (lf 68725718605853) (lf 3375485)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 130307900334283) (lf 10604027934)) (node (lf 319523) (lf 120410416455883) (lf 1693419988130267192) (lf 12885729344)) (node (lf 15906349229) (lf 14564368595) (lf 3440955) (lf 136355146301546))))) (node (node (node (node (node (lf 1368201) (lf 138555109113976) (lf 1368201) (lf 1368201)) (lf 3288719403) (lf 16443449557) (lf 3408193)) (node (lf 29139004497941) (lf 1499191) (lf 123709890978005) (lf 3383707)) (node (lf 121506572230797) (lf 139100906021021) (lf 129758144315562) (lf 133051511095326)) (node (lf 1417385) (lf 128657491853515) (lf 16712016057) (lf 133053792796736))) (node (node (lf 900812294652559497) (lf 35737416622121) (lf 66526426882133) (lf 3359063)) (node (lf 10671562903) (lf 35737953558553) (lf 1585320401323098144) (lf 136349106503696)) (node (lf 720663361889681550) (lf 12953526433) (lf 876647) (lf 105564793733166)) (node (lf 127005875314855) (lf 1062970472097464460) (lf 3162371) (lf 136353267253326))) (node (node (lf 1171471) (lf 864788446912544936) (lf 136903762043081) (lf 3490145)) (node (lf 119307817394313) (lf 106115288604825) (lf 1941733) (lf 136349643374616)) (node (lf 18143888220177) (lf 12027736546106405347394) (lf 1666395641519685682) (lf 113261912113206)) (node (lf 15637881001) (lf 7584096335) (lf 3490077) (lf 128657491050586))) (node (node (lf 13892968591) (lf 133053390700723) (lf 120960977617098) (lf 3277173)) (node (lf 50031738740763) (lf 35738222026797) (lf 66527500754985) (lf 136349911810076)) (node (lf 123705863954585) (lf 729161) (lf 136905641320661) (lf 12483076154)) (node (lf 3020251149) (lf 133605361377491) (lf 3326251) (lf 16241279077)))) (node (node (node (lf 1630351) (lf 3154468903) (lf 1761367) (lf 3547567)) (node (lf 116560313385109) (lf 1396146124410372118) (lf 121510733389981) (lf 95667175669776)) (node (lf 121506572181645) (lf 139101174472861) (lf 68727060930637) (lf 12214255651)) (node (lf 1876141) (lf 6241755211) (lf 1711436585663037500) (lf 14362001475))) (node (node (lf 2885804043) (lf 62126769446957) (lf 66526426882121) (lf 3539287)) (node (lf 14429659287) (lf 66524816023593) (lf 1859683) (lf 95667712540696)) (node (lf 87421510402190) (lf 614467) (lf 843823) (lf 119858445107246)) (node (lf 15503581351) (lf 647183) (lf 3293443) (lf 14362124374))) (node (node (lf 25840603750411) (lf 864788446778294416) (lf 136903762026649) (lf 3309923)) (node (lf 7969822190145161576596) (lf 1414163272303001642) (lf 7047274535) (lf 95667980976156)) (node (lf 53328528777233) (lf 127008023060679) (lf 134156727894194) (lf 15369420854)) (node (lf 32438747504683) (lf 7584096329) (lf 3440927) (lf 15369764960))) (node (node (lf 6493974569610265067656) (lf 7852204085) (lf 1810525) (lf 3375481)) (node (lf 120407194837147) (lf 68723570860077) (lf 136904835915977) (lf 102265185058846)) (node (lf 106113677893785) (lf 14564270279) (lf 134706483601589) (lf 12483166266)) (node (lf 11879686315) (lf 1744981) (lf 3359031) (lf 16913309820)))) (node (node (node (lf 891803995751956616) (lf 97318524510351) (lf 1540278906820018198) (lf 3293509)) (node (lf 30238650343447) (lf 101167352135846) (lf 123709890863261) (lf 113259361976336)) (node (lf 8117414157133615939732) (lf 1581121) (lf 139104127639725) (lf 14362001443)) (node (lf 30239724216359) (lf 630797) (lf 1139544861982818492) (lf 119860592590926))) (node (node (lf 15944059559947) (lf 91882494582086001678942224) (lf 66526963769369) (lf 3440987)) (node (lf 14429905047) (lf 136901614297269) (lf 133056343867619) (lf 113259898847256)) (node (lf 35736342749213) (lf 11953940565911115726914) (lf 925805) (lf 126455514972206)) (node (lf 3825606697) (lf 113813011087502) (lf 3514795) (lf 14362214486))) (node (node (lf 10671497359) (lf 92487031319405306755432466) (lf 1794139) (lf 3309933)) (node (lf 1269787) (lf 103916399648923) (lf 128108608643239) (lf 113260167282716)) (node (lf 53330676293657) (lf 14430101703) (lf 68727597867123) (lf 133053121708086)) (node (lf 129205167038635) (lf 63227757764691) (lf 3195173) (lf 133055940280416))) (node (node (lf 792721505079378056) (lf 12685058227) (lf 53332555816989) (lf 3539321)) (node (lf 119859250954395) (lf 68723839311901) (lf 1117020815994978472) (lf 117658348077086)) (node (lf 106113677861009) (lf 1044953874296258696) (lf 2039929) (lf 117660629778496)) (node (lf 12685025453) (lf 7852466261) (lf 3522871) (lf 136354877866086)))) (node (node (node (lf 11342651529) (lf 96768768655502) (lf 118761685827734) (lf 3342663)) (node (lf 47830836371475) (lf 1515577) (lf 9298167940976811344076) (lf 15369109520)) (node (lf 1288047087694594070) (lf 1441187618913386528) (lf 925803) (lf 16643981347)) (node (lf 100617059377319) (lf 15906480331) (lf 2040033) (lf 126457662455886))) (node (node (lf 112710479126669) (lf 97318524493969) (lf 119311441764505) (lf 3318163)) (node (lf 84628054252200188107210760) (lf 101717107875993) (lf 893029) (lf 15369175064)) (node (lf 53328528793625) (lf 1745101) (lf 1990771) (lf 136351119769646)) (node (lf 15637749927) (lf 6510207053) (lf 3326231) (lf 123159932829786))) (node (node (lf 113810124972175) (lf 133603213631667) (lf 1558296054712582170) (lf 3391859)) (node (lf 32437673615379) (lf 103366643761306) (lf 127558852591782) (lf 15369207836)) (node (lf 106113677910173) (lf 598087) (lf 68727597867061) (lf 113262180548666)) (node (lf 128655344107691) (lf 63227757748243) (lf 3162407) (lf 15436914790))) (node (node (lf 1812127763) (lf 12416622741) (lf 68725987057749) (lf 3391869)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 130307900137643) (lf 15369224222)) (node (lf 352291) (lf 129206509478091) (lf 1693419988130136120) (lf 15369502784)) (node (lf 15906218125) (lf 14832804051) (lf 3506491) (lf 138554169589866))))) (node (node (node (node (lf 1630345) (lf 26941189316623) (lf 16443482325) (lf 3440961)) (node (lf 99516339658901) (lf 1396146674501828646) (lf 123709890977997) (lf 83572547584016)) (node (lf 121508719730843) (lf 106115557138589) (lf 129207784521898) (lf 136350046027806)) (node (lf 1482921) (lf 128657491869899) (lf 136904835801273) (lf 136352327729216))) (node (node (lf 1006739467) (lf 35737416622097) (lf 53332287348809) (lf 3408215)) (node (lf 100615985504407) (lf 66524816023607) (lf 15101304993) (lf 138548129792016)) (node (lf 87971601793174) (lf 12953460897) (lf 876623) (lf 11677491246)) (node (lf 15503532199) (lf 1695823) (lf 3187075) (lf 138552290541646))) (node (node (lf 17043571204107) (lf 797232803100295312) (lf 119311441666201) (lf 3514795)) (node (lf 119309428007049) (lf 136902151184537) (lf 2007269) (lf 138548666662936)) (node (lf 35736342732825) (lf 118211393167559) (lf 1666395090623021106) (lf 117659958689846)) (node (lf 15637749897) (lf 6510206993) (lf 3522845) (lf 14630649946))) (node (node (lf 113811198828687) (lf 1482805) (lf 120960977617050) (lf 3309941)) (node (lf 50031738707987) (lf 35738222026781) (lf 66528037642313) (lf 138548935098396)) (node (lf 106113677910161) (lf 860233) (lf 136905641320629) (lf 15369453626)) (node (lf 7315234859) (lf 119861130461395) (lf 3211569) (lf 16643981413)))) (node (node (node (lf 1368215) (lf 3154468879) (lf 1540279456911474758) (lf 3178821)) (node (lf 116560313417877) (lf 101717107957911) (lf 139103053766813) (lf 100065222246416)) (node (lf 121508719730837) (lf 9298023808194401697964) (lf 68727060930605) (lf 12482723875)) (node (lf 1876149) (lf 7315497035) (lf 1711436585662906428) (lf 15435874371))) (node (node (lf 2885902347) (lf 35737416572945) (lf 66526426882073) (lf 3342681)) (node (lf 118209782161559) (lf 66524816023577) (lf 106993846205060452603936802) (lf 100065759117336)) (node (lf 1318945) (lf 680003) (lf 647215) (lf 123156980039726)) (node (lf 15503646887) (lf 5302214727) (lf 3326211) (lf 15369683030))) (node (node (lf 43432789794827) (lf 1466419) (lf 123709622395033) (lf 3342691)) (node (lf 7969822186296669536392) (lf 1414163272303001626) (lf 6913024071) (lf 100066027552796)) (node (lf 53330676293661) (lf 14430052551) (lf 134156727763122) (lf 126456051843126)) (node (lf 90068884478223274941366282) (lf 7584096273) (lf 3490079) (lf 126458870415456))) (node (node (lf 720655664502898824) (lf 7852236853) (lf 53332555817045) (lf 3408249)) (node (lf 120409073885339) (lf 68723570860061) (lf 136904835915945) (lf 105563719991326)) (node (lf 123705863938201) (lf 15638012103) (lf 136905641074869) (lf 136351925076026)) (node (lf 12684992683) (lf 6241820755) (lf 3408183) (lf 128658296356966)))) (node (node (node (lf 10268844169) (lf 792729753094504590) (lf 118211661586583) (lf 3342661)) (node (lf 47830836387863) (lf 101167352135830) (lf 139103322218653) (lf 117657408552976)) (node (lf 8117414157133615939724) (lf 35738222010417) (lf 130307900154029) (lf 14630469667)) (node (lf 56628540153895) (lf 7315628109) (lf 2072825) (lf 123159127523406))) (node (node (lf 24740957921293) (lf 106114751783085) (lf 103971162662587912732344344) (lf 3490139)) (node (lf 1253401) (lf 106115288719529) (lf 133056612303075) (lf 117657945423896)) (node (lf 53328528793629) (lf 1679561) (lf 925801) (lf 128654538260526)) (node (lf 89464347826477860678582280) (lf 13893189774) (lf 3547567) (lf 133055269191766))) (node (node (lf 11745239183) (lf 102816619602099) (lf 51133398278171) (lf 3244399)) (node (lf 32437673631771) (lf 102816351084699) (lf 127008828350631) (lf 117658213859356)) (node (lf 53330676293649) (lf 15503843527) (lf 66528306159701) (lf 136351656640566)) (node (lf 129205167055019) (lf 63228026200147) (lf 3227941) (lf 136354475212896))) (node (node (lf 792721505079361672) (lf 12148170901) (lf 68725718605909) (lf 3187075)) (node (lf 119859250970779) (lf 106115557187765) (lf 1925227) (lf 119857371365406)) (node (lf 123705863905425) (lf 1663051) (lf 66528305946681) (lf 119859653066816)) (node (lf 11879686285) (lf 6241820693) (lf 3359035) (lf 138553901154406)))) (node (node (node (lf 13490135177) (lf 96218677297294) (lf 118211594469526) (lf 3162443)) (node (lf 47832446984211) (lf 35737953558581) (lf 8265136760400524181660) (lf 126453501706256)) (node (lf 1288047087694594062) (lf 1441187618644951072) (lf 925799) (lf 16912449571)) (node (lf 11745435815) (lf 13758980237) (lf 2040001) (lf 128656685744206))) (node (node (lf 112711552966797) (lf 106114751783057) (lf 123709622509769) (lf 3375457)) (node (lf 101715094446217) (lf 136901614297257) (lf 958565) (lf 126454038577176)) (node (lf 35736342749201) (lf 1876173) (lf 64329148424243) (lf 138550143057966)) (node (lf 12416589993) (lf 7583948877) (lf 3490073) (lf 14630559834))) (node (node (lf 113811198713999) (lf 102266796671155) (lf 1558295504352788506) (lf 3424627)) (node (lf 50029859659795) (lf 102816283967642) (lf 127008761233574) (lf 126454307012636)) (node (lf 123705863954589) (lf 5973286983) (lf 112434528969722038816768052) (lf 117660227125306)) (node (lf 1417261) (lf 120410953392339) (lf 3309863) (lf 15705350250))) (node (node (lf 5570224147) (lf 12685058197) (lf 68725987057741) (lf 3416479)) (node (lf 121506840682651) (lf 139100906021045) (lf 129207851638955) (lf 126454441230366)) (node (lf 417827) (lf 129207314784459) (lf 1693419987324829752) (lf 126456722931776)) (node (lf 8707709976289488486540) (lf 16443416787) (lf 3522875) (lf 16241279088))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c92403c3e50831 0x1a4a115c22b0466 0x8ae115868d0452 0x20043eb83c50f49) (w 0x147c290879c9013 0x1cd402f869e9017 0x1072406c51f0a46 0x148c39a480f815a)) (q (w 0x14b439c48118fe2 0x1722408c8110a3e 0x205630188138d0a 0x10d435f4817823a) (w 0x206e34286029033 0x20043e984350d85 0x207e072811c903b 0x182a410c05f076d))) (q (q (w 0x20643e7460b8b6e 0x16d430448198fea 0x19c2411c5cf063e 0x209e30388258ce6) (w 0x1074414c0090771 0x20b6210882b86aa 0x1362417c0e50ec5 0x2420e48318962)) (q (w 0x20d628f87ce9067 0xd0241bc829083d 0x1944084839888e 0x19cc321483b8772) (w 0x1da2338c671107b 0x18fa41fc7c301ca 0x147c38148419026 0x2116342866c9087)))) (q (q (q (w 0x1a7a2fbc6850bed 0x1a2a423c7f1079e 0x212e3818849879e 0x60c30a863d0bb1) (w 0x209c18f484d866a 0x20d43e9484f8afa 0x214600583b8906b 0x148c395485389be)) (q (w 0x211642285ec90ab 0xeca42bc38108c9 0xd4c1d948598686 0x21760de84f490b7) (w 0xc7a41bc353106d 0xdf41db485f8a72 0x17462db85d090c3 0x87a431c0590771))) (q (q (w 0x1940d4886583ae 0x21a6114831e90cf 0x207a435c3430775 0xb9c371486d8142) (w 0x21c61a183b890df 0x21ce37481d70dd9 0x1db243ac05d0771 0x1fd243bc7690a3e)) (q (w 0x147c3bf48798a3e 0x14943f8487b8f06 0x39408f487d8a3a 0xa52440c14310ff) (w 0x220e0d284dd038a 0x22160a1813f0d35 0x4aa443c1ad09b9 0xa9c143488982d2))))) (q (q (q (q (w 0x223617483189117 0x223e09e80950241 0x180a448c27304bd 0x225616688938bee) (w 0x225e0a182e90636 0x136a44cc3250255 0x19fc320489b8356 0x2a409546418cfa)) (q (w 0x227e0338128913b 0x228639080670e89 0x322451c5b90cf5 0x191c32248a5857a) (w 0x17c2453c6090c8b 0x17c614585b38b66 0x18122e4c8a30b91 0xc74454c67d0cfe))) (q (q (w 0x22b634286309157 0x16d42fe48af8c7e 0x22ce33f85f89163 0x22c431b48b58b96) (w 0x20e621e88389163 0x22de3cb80670e5d 0x15f22f6c6850bd9 0x17b430148b9904e)) (q (w 0xb3a45ec28b1177 0x16d42f948bf849e 0x230e2e7828b1183 0x1734462c6730c51) (w 0x1892464c413118f 0x233633688cb8d0a 0x1ee2467c5b30b99 0x23463ba8747054e)))) (q (q (q (w 0x1d5a469c1ab0535 0x23563a587470852 0x173a33ec67f0cf9 0x206c31245b58b6a) (w 0x1de415387d68b9f 0x16643ac46258e96 0x235e033821a9037 0xcd23d7c7af0321)) (q (w 0x1fb40c848d98c1e 0x1c0c29086f28fdb 0x2376290877291b7 0x16c42ed48df8f06) (w 0x229c18e45b18306 0x2386078812c8bb7 0x4b2471c1d70a09 0x22cc2f748e580ce))) (q (q (w 0x23a614682cf11cf 0x18ca475c4b10a05 0x23be31388ed8cfe 0xd4c1dc48f188b6) (w 0x1024087808e91e7 0x2324090410f84fe 0x1c0c28e870091eb 0x23e60d584dc91ef)) (q (w 0x1b9a47dc1ab043d 0x1b7a47ec2e905ce 0x1cfa3b4c76905ce 0x1dca47fc6cd05ea) (w 0x482480c7250a5e 0x123408949039046 0x1304263854a920b 0x149428f87f8920f)))))) (q (q (q (q (q (w 0x1fe429487389213 0x148c28e87369217 0x14a43e8490b9216 0x11ec3de490d8e5e) (w 0xee2487c6db0fb2 0x89c18f491186ae 0x197e339865e9227 0x1a1432d46738bf6)) (q (w 0xee248bc603122b 0x1941dc491986aa 0x1a6248ec3551237 0x22a418d491f879e) (w 0x19fc2f749218b1e 0x228c32d49238cba 0x228e0e283748cb7 0xb6a492c0110771))) (q (q (w 0x19ba493c27304f6 0x224c167466f8cfa 0x19dc2d249298636 0x60c00085d31257) (w 0x24be21a857c925b 0x1972498c5550e0d 0x24c4384465d8cfe 0x24ce12782929263)) (q (w 0x16962d385a50001 0x15122d3c0130771 0x21142bf49358aaa 0x7b40ee48458516) (w 0x169e2d3821e926f 0x24e615282a70d89 0x1c9249dc89305a1 0x17fa49ec721054e)))) (q (q (q (w 0xaac49745b78b6e 0x24be048812c8bff 0x19ea25ac4c10969 0x18c095493f8bee) (w 0x250e1c083ba9283 0x1a524a2c381076d 0x19c42bf4947879e 0x252e1e787a09293)) (q (w 0x64c4a6c1cb043d 0x25461e78702929f 0x1a5a4a9c2a70ddd 0x251c3d04955879e) (w 0x94c16749578f2e 0x187e33b861e92b3 0x11aa4adc5550f4d 0x13842bf495d8702))) (q (q (w 0x1ce411386a292bf 0xd1c20e42278456 0x11aa4b1c43f12c3 0xd4c1dd496587ca) (w 0x25a6243834092cf 0x1b4a4b5c48708c9 0x19c1db496d85de 0x25c61e4869292df)) (q (w 0xd024b9c18b0499 0x107a4bac439087e 0xff41a0497786aa 0x25a6242896892f3) (w 0x17e62fc867f0c4d 0x9224bdc42f0af9 0x1642124c24b030a 0x183a125c5b90cf6))))) (q (q (q (q (w 0x16e619a80011256 0xb7a307c25d0535 0x1304259492b84ba 0x176e2ed84a48967) (w 0x152a4bec839101d 0xf8c233897f880e 0x260e1c083b29303 0x12924c2c48908cd)) (q (w 0x25c08e49879082 0x262e26b84b49313 0x106a4c6c67f0b95 0x233c090498f8882) (w 0xbd418d49918512 0x22e645c831a9327 0x92e22c824b0c61 0x207c4c6c98d0c65))) (q (q (w 0xd024cac0e508ba 0x4724cbc44f0896 0xf7c1c1499981ae 0xc039499b8682) (w 0xd4c20f499d80ee 0x2686239845c933f 0x22be22d88af0949 0xde42d786010c41)) (q (w 0x144c28049a38002 0x269e0768128934b 0x18aa4d4c56509e9 0xb8416e48c19182) (w 0x26b646782889357 0x18a6314883d0949 0x20f620888c70241 0x232605088c90239)))) (q (q (q (w 0x32230bc6170669 0x4c26d49af802e 0x26a44d9c4d91363 0x152c2b4851b030a) (w 0x16424d4c33d0962 0x19042c548a99152 0x26de2ce872e936b 0x1ca2315c6470c55)) (q (w 0x18342fa49b9878a 0x1064008841a8beb 0xedc00683b29377 0x26fe0bb84aa937b) (w 0x7624e0c2ef059d 0x26a440849c385ae 0x3c14b49a98e66 0x26ca4e3c295138b))) (q (q (w 0x6442b989c989de 0x12c42a5855104f2 0xd0428985171022 0x1cd24d4c7331352) (w 0x47239ac7390a3e 0x5dc35649cb8142 0x273e1bb824a939b 0x18544e8c63d0ccd)) (q (w 0xa624e9c3350ac2 0x216c4dc49d5837e 0x4414d49d7873a 0xd0428b819093b3) (w 0x136a4edc3ff0ace 0x27244ed49dd834a 0x12c44d487331393 0x275c1f349db8e6a))))))) (q (q (q (q (q (q (w 0x1cd439989d78682 0x274430d49df9352 0xf3413783450abe 0x189c2c5840f078a) (w 0x18cc342867f0cf6 0xddc22c824b0c62 0x146c39581f30a0e 0x277c19e83ed07c2)) (q (w 0x1cc4393845508e6 0xf4c284853d0e66 0x1cd425884c91352 0x186e2c485750e72) (w 0x145c28389c308d1 0xf8c1a0839d0742 0x153439686338962 0x1cd425889db0c36))) (q (q (w 0x1ccc4d485970e7e 0x184419a461b936e 0x11544eb87348c23 0xcd24e1c9a90e66) (w 0x199432c86130796 0x19ec2c5826f0abe 0x116412586310d0a 0x7cc213850706ee)) (q (w 0xfb41f0851b0e56 0x1c9c23989c3067a 0xf4c284853d0e62 0x15d439c87350962) (w 0x26a42cb873f0c36 0x1532125c9b70e66 0x92c39686331392 0x1cd425889a90e66)))) (q (q (q (w 0x61427a89b28497 0x13d41ab84d884df 0x184e1ab84de8abf 0x1ce44dc855f034e) (w 0x1cd4258824b0abf 0x217426f461b8e66 0x1484394463189b2 0x26a2332c3530cb3)) (q (w 0x18c4332845507ce 0x1cd439c87330962 0x166428d44558496 0x1cbc22a833d04de) (w 0x1cd439984b10c36 0x13d44d844558496 0x144c2a68573030e 0x1cb41f183410c66))) (q (q (w 0x1ccc125863108aa 0x92e39a84b11352 0x1ce222ac35710a5 0xdfc4b5461b9372) (w 0xcd630a83348c67 0x152c2a882790ae5 0xabc0a3831a8c2b 0x1a1602a812a8ccb)) (q (w 0x191c31b47358166 0x217605082888c6f 0x25ae09380090251 0x5644d4c0a51281) (w 0x26e61c18500936f 0xc6a4e1c0630259 0x27462bf89c9904e 0x26ea4ebc3811379))))) (q (q (q (q (w 0x9bc0ec49db8806 0xd5c1c1846705ae 0xcf420385650c62 0x9be39985510a96) (w 0x9bc2cc859d0c29 0x23ac25885010e66 0x157a137c24b1022 0x152c39785650e66)) (q (w 0x157e1a98418880f 0x9bc40884b1080d 0xd041be861a880f 0x1ccc137872f080e) (w 0x92c40884b10a02 0x101e263857084df 0x202a263c4c70ae5 0x130c2794571901a))) (q (q (w 0x13d626184f489e7 0x146228dc4c50a35 0xc541134519898a 0x73e0be81ce844f) (w 0x1582275c4bb09d5 0xcb41bc4561897e 0x158e25f856286f3 0x144212ac17f04a9)) (q (w 0x5ec0cd4511897a 0x66e195834482f7 0x268a0c0c181095d 0x16b40004345865a) (w 0x15ce2d78000895f 0x22d4c5a90001 0x174c0c140018b56 0x16b62ea81828b57)))) (q (q (q (w 0x60a2d7c5d70305 0x17840db41838bb2 0x14c632b8530836f 0x16fa2e1c67f0b85) (w 0x191c2e245bf8c8e 0x170630685c08b8b 0x192a2e3c60d0b8d 0x19dc2ee45d38cee)) (q (w 0x175e33c85e88bab 0x16b22d4c6790b51 0x19ac00045ad8cf2 0x16be33585ae8003) (w 0x12ba2ecc66b0c21 0x18f419a44af8c7a 0x16f630085bc866b 0x15ca2eec6010bc9))) (q (q (w 0xcc40c045738c02 0x130425b41818972 0x10b42128334896f 0xd5c2ce8630884b) (w 0x17861a083e30706 0x18c42f2c35907cd 0x178419e837f0b3a 0x12c4280826f0e66)) (q (w 0x27022f0c8110496 0x3944c445e981b6 0x5bc0af86ad0dd2 0xb9c18d4601825e) (w 0x184615789928c1b 0x17aa30dc2af063d 0x233420845eb895e 0xff44bf463d8afa)))))) (q (q (q (q (q (w 0x15341ff85508c8f 0x192e1c283b287ff 0x16c232bc98d08bd 0xddc1db466b85e6) (w 0x8ac47f831c8cef 0x17862f0890a8cf3 0xd4c270885109b9 0x20362b9864e8cff)) (q (w 0x209e18f88270afd 0x107a466c3d30a9d 0x23bc208497f86b2 0xf64217809708b6) (w 0x2706299857a9347 0x49c1a180910829 0x36425686e90c62 0xf6422d854101aa))) (q (q (w 0x157c32c49df8e66 0x22b448a89df0e56 0x23fc2c7867b1196 0x11b42d084a70e4a) (w 0x1cec39e85550d9a 0x100c39c873f0bc2 0x1214396849307fa 0x204439983410922)) (q (w 0x121604c863c8807 0xc7a201c59d0805 0xabc04b84110b9e 0x1c9435686e9085e) (w 0x5cc0b7815f0456 0x268a248c12f02e2 0x5dc37486ad01b2 0x142428044a782d2)))) (q (q (q (w 0x15042c58377095a 0x22b448a867d08b2 0x4a22afc6030c0a 0x12aa2e7c0eb00c6) (w 0x8ac18e463d8806 0x23fc23d84a70abe 0x18f409784910d9a 0x1664392873f0aaa)) (q (w 0x1cec39e83d90b42 0x163a253c7390bc2 0x155423d82f51156 0x146a455c14b0abf) (w 0x277e28389a383e6 0x196439c49e18a02 0x182c30886ac8cb3 0x163c115868302ee))) (q (q (w 0x1c9423d82f50abe 0x15ea2afc12f0aaa 0x181c41288110cfe 0x8ac35682af063e) (w 0x157c366817102de 0x155431e812f0cb2 0x16842cc87250e7e 0x1cec39e84a70e56)) (q (w 0x129e48587390bc2 0x4aa308c0990821 0x1ba4390829b0016 0x24404b8099049e) (w 0x232c48a84110a8a 0xabc2aa857d0cda 0x16842cc87250e7e 0x112c35684210e7a))))) (q (q (q (q (w 0x129c21c872b07b2 0x178439d87330682 0x121615584848897 0x112e25384a90895) (w 0x129e28883350ca9 0x20340c0463d83d6 0x133e26785408cab 0x242a32cc5210e71)) (q (w 0x118c4de467f90ae 0x11a41c0890a88c7 0x1ca433fc67f08c6 0x112c39684030cb2) (w 0x112e09c89888807 0x4aa406c0b10255 0xe3c1a249e3924a 0x143c286884c871f))) (q (q (w 0x213633e858c8a1b 0x100a4f0c38113c1 0x186c35644038b3a 0x5cc0b787250456) (w 0x18d20b9c171025e 0x23408c422b8cbe 0x2796006841e8c37 0x11de32684770669)) (q (w 0x126624c849b0681 0x106224dc3d308b1 0x194c288441987d6 0x194e1a684d88a23) (w 0x279e1ac81af09bd 0x1852407c359101d 0x12c428049e98962 0x15fc136856093d7)))) (q (q (q (w 0x15a41f0854a8ac3 0x15862b0857893db 0x15324f7c34d09b9 0xe7c03749f18ad6) (w 0x25fe05a897e93e7 0x9ba320c6410949 0x9be39989e90672 0x5ea4fac279080d)) (q (w 0xcdc28d49f78bbe 0x27ac283824b03e6 0xd4426f424b8962 0x257e4af84dc93f3) (w 0x12c44f5839b1371 0x27f61ac841c93f7 0xb7c16e827504c1 0x1c84155828893ff))) (q (q (w 0x18ca500c24f04ba 0x126a501c33d07d2 0x9be125826f06ee 0x199224dc6790e49) (w 0x163a332c6cd11fe 0x52c24d467985c2 0x126e34686cd0e4a 0x1c9424d86651399)) (q (w 0xab411883188937 0x163c2ae855b0a1a 0x5cc24d455b8b22 0x92c23089e88937) (w 0x12b42a0424b8e66 0xce41a6841888c3 0x273612e82948ccb 0x122e246848b0681)))))))) (q (q (q (q (q (q (q (w 0x140428383a11345 0x16bc2f181ce9347 0x281605989fc8bc7 0x98a503c0b30839) (w 0x282614d829904e6 0xd02505c0b1035e 0x76221dc4450876 0x111628085070a2e)) (q (w 0x194a28bc4ed09b1 0x2d44fe465389da 0x11442268340941b 0x283e1f4846488a3) (w 0xc72508c2e90635 0xdfc4d24a1385d2 0x98613082d8934b 0x100a50ac02101a1))) (q (q (w 0x176a50bc339067a 0x75416c4a1985d2 0xe742324a1b84ba 0x97416d44658742) (w 0x1b601d806c943b 0x194a50fc3e70a95 0xdf41d946538962 0x2162511c3531443)) (q (w 0x56c094485986ee 0x216422c4a2580ba 0x216646588ad081e 0x27844d1833d141d) (w 0x28a61a984d8944f 0x242a515c37b10b5 0xccc0cd4a239446 0x1f42b983450c3a)))) (q (q (q (w 0x103c22c845b0062 0x275c48540318822 0xcce0f981d880fb 0x8d611a85ad0bcd) (w 0x16b646c861f06f1 0xeda2f3c42b0c21 0x6bc14a461180b2 0x187e1ab83ba8c3b)) (q (w 0x11a2513c381144d 0x14cc2c54a2d8916 0xc2517c5550af2 0xd1c20c403187b2) (w 0xd241d944198672 0x28ce1c0885a9463 0xe0442b846308d1 0x28d62aa858e88c7))) (q (q (w 0x129251bc35310a5 0x8c42d846718ce2 0x19bc2bc4a39845a 0x155429a85370b16) (w 0x28ee05081208cdf 0x218a42cc3d910b1 0x28fe4088a3d86ae 0x1cbc39c83cf0d1a)) (q (w 0xc7a397c6590e52 0x15942a54a41927a 0x19e62a986788acb 0x290e19b833d08a5) (w 0x25e213ac27504bd 0x22b401849798736 0xc6252863f1196 0x19e616d86790a9d))))) (q (q (q (q (w 0x9be456826f1021 0x199a522c5350b21 0x207c3914667866a 0x184a500c0971402) (w 0xd5c26e4a47835e 0xfec1f54a49835e 0x13641b886309497 0x293e3158660949b)) (q (w 0x104228bc3490a2d 0xf642074a5187b2 0x29561be890a94a7 0xee41db836d0806) (w 0x295e39786590e52 0x295a45cc5551171 0x1ca40b884ab00b2 0x294a52bc72f0cb2))) (q (q (w 0x204252cc3b30686 0x1ca41dc8a5b8692 0x196439480590cb2 0x1cbc52b84950806) (w 0x25c1ec883c94af 0x1ca4511897494bb 0x288e39787330cb2 0x18c41d9837d096d)) (q (w 0x187449e4a5f866e 0x1876392831f053a 0x28bc0c084e708ed 0x19b42a0851d0af2) (w 0x189c465865d0cfa 0xe2452f834314a6 0xf6426485550a7a 0x544157884e8713)))) (q (q (q (w 0x1cac1c489970d5a 0x1cc421088111446 0x1ccc32c87290e4e 0x155439c85a10e4a) (w 0xe26397859d0e7a 0x1514408824f0c39 0x18e431a860b0cbe 0x1ca41d9837708b2)) (q (w 0x1cb439282270cb2 0xba42ad44778aaa 0x173c305867b0e46 0x11643748639115a) (w 0xecc23b8377027e 0x1cac1ec88110692 0x1254201835b0832 0x14f41c484ab08da))) (q (q (w 0x1ca438587270e62 0x89c39c868d0cb2 0x167439e85a10e4a 0x20421c4c72d0e5e) (w 0xdc41b6864b1062 0x178419b86590e52 0x183c52044198e5e 0x1ba44288009027e)) (q (w 0x156c174872300c6 0xee413786030cf6 0x1c2c39387310c96 0xd6c19b873d0e72) (w 0x1cb420c84ab08da 0x1a342d08725044e 0x1cfc1c4873b0bc2 0x167432c872914ae)))))) (q (q (q (q (q (w 0x1cec2f08a5b0e5e 0x295c32c87290712 0x1caa113c73f0e5e 0x15542be842f1056) (w 0x1cf415786590e52 0x1cbc2d087250b3a 0x35422b86788713 0x112c50083d30e46)) (q (w 0x20ac39584910c02 0x19f441283890e76 0x181430388130bda 0x5cc37486ad0c06) (w 0x4bc254815f02de 0x1964394872d044e 0x1ce452b868d0e7e 0x5be397859d0e7a))) (q (q (w 0x1cbc0b784890cfd 0xb420b7c6590e52 0x216439541739162 0x196439484211446) (w 0x11844d142279022 0x1284395839b07b2 0x245411384ab1056 0x157c2c7890b0cf6)) (q (w 0x1ca450b872d08f6 0x23fc39c86cd0cb2 0x15540b785a10e4a 0x1cfc397859d0e7a) (w 0x100c1a484b4844f 0xe0424383b31346 0x14f4113890b08c6 0x89e32c87290e5e)))) (q (q (q (w 0x242a125c24b1021 0xdc41b688111062 0x1cbc113873b0bc2 0x142c13787368713) (w 0x180c302867d0b22 0x128423d84ab0936 0x1b3439f8a170e5a 0x89c39d85e1066e)) (q (w 0x23fc2ce873d0e72 0x5bc39785a10e4a 0x92c231416f8712 0x1cbc0b7859d142e) (w 0x196439482270e76 0x93c14a416f9216 0x1cbc2cc816e844f 0x92e09c8a5c82df))) (q (q (w 0x4aa137c0a70255 0x70c27a438980ba 0xe7c020440386e2 0x106606d845a8083) (w 0x187a22bc4b10c61 0x147c3a2874f0702 0x118628e87510a42 0x1a3c231c3cf0e95)) (q (w 0x147c3a744778ea6 0xee4248c357090f 0xf143a9449b8ea6 0x156e1e7868e8953) (w 0x1d122afc4731431 0x29409545cf878a 0x142c28287508bc3 0xf243a9450b8a12))))) (q (q (q (q (w 0x1876221841c8c03 0x1543a286010d1d 0xf3c3a9460180c6 0x1d4c1e2874a8c4f) (w 0xbd424085da8c63 0x148429188a08c97 0x19e61bb885a8cb3 0xb7a33fc3c90e89)) (q (w 0x3c10e468d83ae 0x1c8e25885068e17 0x1d12394c5230ea5 0x13fc26f472d8a42) (w 0x1d3c3a883bb0e5f 0x148428f851d0e8a 0x1ca4390821f0ea6 0x1cc6008800f0c02))) (q (q (w 0x1d2a399c23f0439 0x1cde23a847b1036 0x1d1239cc2ef0b21 0x1d2c24d84a98952) (w 0x1804398868f1112 0x1432313c6270937 0x1182286c4e709d2 0x153a230c7530c02)) (q (w 0xf4c2a9850b05ae 0x116c2c7859106ee 0x1d54456867d08ba 0xc7445586030c0a) (w 0xbd439b823301aa 0x16743ab80f901ea 0x126c3a985990eb2 0x189c3a585a10e86)))) (q (q (q (w 0x1c8207cc4610e92 0x17dc29182d1129a 0x3c50982e90c06 0x57c075812b0e82) (w 0x35430080f90d9e 0x1d4c11985990eb2 0x1d2c2d087430936 0x22a450940f98c4e)) (q (w 0x142e2d0874a88c3 0x153e0a881530e86 0x4ac2a780a50d5d 0x180424d80f9025e) (w 0x1a3c1dc867e81f3 0x189c3a581690ea6 0x3e4094812d0022 0x14743a940f98c02))) (q (q (w 0x37407085728937 0xc6c136858e8c03 0x24ec509426d85e2 0x13fc10f462785d2) (w 0x12ba33fc1ad09be 0xd02398c0df01c6 0x60a39bc4950926 0x2082111c223044a)) (q (w 0x221c390422586fa 0xdb4295874f0a5e 0x14843a9473d86e2 0x14a403287208e7f) (w 0xee402f855a9037 0xdb43a985230e42 0x1a3a2adc73d0e8a 0x20c402f87550496))))))) (q (q (q (q (q (q (w 0x19643a787210dd6 0x1d243a9851f0a46 0x1143a283b30702 0xece24d87508497) (w 0x1abc3a383b90496 0x156c3a5844f087e 0xdc41b6873d0e8a 0x206c1dc424b8842)) (q (w 0x10fe3a885270e8a 0x152a227c475115d 0xd02202c40507f6 0x126e25884051442) (w 0x265c3a38a5d0d5d 0x118c210874d12ea 0x147c3a7849b0eaa 0x3e4375824b0e9a))) (q (q (w 0x11421f89830e92 0x1d2a24dc7530772 0x153c0a086af132e 0x3e4375874d0936) (w 0x17c39487208937 0x126e1dc849b0d1e 0x126c2a7c73f0e89 0x15c10e449b867a)) (q (w 0xd04510854e8ab7 0x92c3a6843f0936 0x101625884048497 0x1d4a21fc3fb07cd) (w 0x19ba125c24b0922 0x24dc10f449188e6 0x25c47a449b843a 0x1cf60d084da8cb3)))) (q (q (q (w 0x153a39fc2e91171 0x23bc207424b8496 0xe741c1475188be 0x206e28387558a06) (w 0x6422b0c6670ac1 0x1c03746678e9a 0x8a42718826909f 0x27ac25889de90b3)) (q (w 0x26cc1b883409113 0x1532450c4b1080a 0x8622b3c25b0ace 0xb1433348a98342) (w 0xd241a048ab8586 0x23d60a686c891df 0x23fe1aa80590769 0x1be249bc35510c5))) (q (q (w 0x107249ec68b12a2 0x64c422494d801e 0x254626c84df09c2 0xc7a49dc93b0639) (w 0x292c20e48bd917a 0x152c13c825e93bf 0xf2434d4a018aa2 0x28661f28550942f)) (q (w 0xf942a582790aa1 0x9e412f855084f3 0x6ac14c427987ca 0x28be03389189447) (w 0x4aa45ec2a51179 0xfec20e4a418166 0x332525c35512ee 0x18c4064a578802))))) (q (q (q (q (w 0x2976031891094b7 0x14024f1c06313c5 0x1372199c5070666 0xd4c26f4a5f86e2) (w 0x298e1c0850694c3 0xa1a532c2530a89 0x28a43ee4a6784a6 0x1372534c4c10986)) (q (w 0xdbc20e4a6b86a6 0x268c2344a6d86e2 0x29c60fd851a94df 0x29ce005800d09bd) (w 0x137a279ca6d09e5 0x2c414c4a758022 0xfa61fe83e894ef 0xde01a80371259))) (q (q (w 0x24b6281839d0a0d 0x1de453cc3c50ee5 0x29f61e2877894f7 0x104253fc3c50f05) (w 0xf403b4a818142 0x29ee53d87829507 0x1de437781410d25 0x2a1e1e286f8950b)) (q (w 0x18c43a24a898de6 0x1bcc06b86d48c63 0x35c3714a8b8eba 0x1292546c76d0e06) (w 0x2a243814a8f8902 0x2a4605089909513 0x2a4e38183c50de5 0x24b42818a7105b9)))) (q (q (q (w 0x8ec11b819094e3 0x1d9e3b38190952b 0x2a5e05280610255 0x86254cc6450cc1) (w 0x64254dc21b0016 0xf243454a9d8dfa 0x2a7e3be81908793 0x196e2a1865b1469)) (q (w 0x52338c6710af9 0x12c426f4aa186ae 0x2a9625884da9547 0x86213dc27b05b1) (w 0x1a120ddc1bf0376 0xc0c130416182c2 0x7e00f80ca954f 0x2aa610f81d30935))) (q (q (w 0x4b228ac5150a05 0x9cc13d4aab80c2 0x252e1e3894a84f7 0x2ab623984750dcd) (w 0x1db434883cf0ec5 0x2ac60d4821e955f 0x1f1a559c3cf0d21 0xa6a55ac795078a)) (q (w 0x16843b14ab784e6 0x2aee53c87829573 0x1fe255ec3c50d45 0x6a414d4abf879e) (w 0x344ef89e49583 0x1b6424087ca93bf 0x256c3d149e5955a 0x18a63148a5092b7)))))) (q (q (q (q (q (w 0x1be2556c3c70d69 0x75c40d4ac39092 0x2b16007812a9037 0x1f4a466c5531199) (w 0x2b1e3cb8a17942e 0x252e4a58abd0d29 0x27944874abd958e 0x2b1e2cd8758921f)) (q (w 0x29cc564c1ad0439 0x2b360cf855a9597 0x32a385c0090e15 0xdc427a4acf8046) (w 0x2b4e23986f695a3 0x2b561b8836d1061 0x136a56bc5230dd1 0x148c3814ad989de))) (q (q (w 0x2b760e2829895b7 0x287c2b5825f09ea 0xe0c19e85e50c2a 0x26cc00880130dfa) (w 0x12c41ab835106b2 0x74c29786e88ad7 0x15b412f8add153a 0xdfc1a083e30a96)) (q (w 0x4c00889b30ad6 0x1bcc25886fd06a2 0x26041a0456b86ae 0x15b625886fd06fe) (w 0x185403885991585 0xe0c19e839f0bca 0x26cc0e187030ada 0xd445398007153a)))) (q (q (q (w 0x15ac12d82d703aa 0x15ae1ab84b10dfa 0xd441a0837f07cd 0x15ac2a883ff06b2) (w 0x13d22b5c4b10dfa 0x15a428d89b3030a 0xd0428183e30a96 0x1bf42b5892d06a2)) (q (w 0x15ac49683830962 0x18522b5c3570962 0x12c41a083e70a26 0x260619e88888adb) (w 0x19b41e183bf0ac1 0x1aac217840f1196 0x7141e98401019e 0x15a438184f50a96))) (q (q (w 0xfb420289810b12 0x138400380110ada 0x1bf41ac86f51366 0x12c429e86fb0de2) (w 0x1c1c1ab86f30686 0x146a067c56b13d6 0xcf41f1854b0ad2 0x70c03883c8877f)) (q (w 0xd041d1870309ea 0x26cc5398007077e 0x7cc1ab86f30dfa 0x12c42b5850713d6) (w 0x10bc24240cf819e 0x33e1a880ce83e7 0x1c0c379859d150d 0xa62067c0cf06ae))))) (q (q (q (q (w 0x6b456b43518b0a 0x12c406784df0e06 0x10a421786ba819f 0x1b1421587d68747) (w 0x10d435b43a38746 0xe8e1d187b90f56 0xefe35a842b0f25 0xf0e381823f1091)) (q (w 0xa521e4c3c50e05 0xc1c54e426384c6 0x33c38243ed8612 0x29445278546880b) (w 0x6f410e440f87b2 0x177431044858386 0x1a2c0ab86f88a0f 0x90c3334569910a))) (q (q (w 0x21c069456b8482 0x177615c88aa8adb 0x5822b4c5691509 0x2d45604161814a) (w 0x185648386148c43 0x192a196c32d0b59 0x12ec28645ad829e 0x42dd80528a1b)) (q (w 0x1f6409b86e68003 0xffc263854c80a7 0x15360d48a08898f 0x26c22ddc46d08cd) (w 0x1a9a325c8310962 0x1b52333c7a7078e 0x26e2362c689078e 0x2414c46f1898a)))) (q (q (q (w 0x21260a486d28df7 0x221626d89f909e9 0x140a455c3c70f49 0x6a453b490783b2) (w 0x26c603289249303 0x146a4f5c2ef1469 0x64250fc503125a 0x29443d547e98fd2)) (q (w 0x1f563ea8a4f8f7a 0x2a163db85550f75 0x1502543c5a10fa5 0x12544ba4ac187b2) (w 0x2b5e26081909587 0x1ffa56ec2570321 0xb7256fc8030aaa 0x8541db4ae181e6))) (q (q (w 0x187e032861e95c7 0xda2d3c0650b4d 0x3f407d8083010a 0x20e0778468806f) (w 0xb7c16e830115b9 0x2b9602b821e810b 0x2732573c0110531 0xa5a4e2c25d138a)) (q (w 0xa5e00781a315ba 0x13724e6c42f14a1 0x2c37d4ae986b2 0x287c0fc85028df7) (w 0x2bb60d5829495d7 0x163a2ddc3d30b75 0x22a2466c45b119a 0x21cc3748aef8476))))))))) (q (q (q (q (q (q (q (q (w 0x1ba638188f70a46 0x1ba4439c51f0dfd 0xbdc54e82cb0e06 0x33c38046e985f2) (w 0x75c57747058e0a 0x10bc04c884495e3 0x94c14448458556 0x9ec0dd8ad695e7)) (q (w 0x2bde35e819095eb 0x131a57cc7df0321 0x2bee15d82b715ae 0x1fba57ec79b0321) (w 0x86257fc52d0a52 0x1ada580c1930396 0x1b22581c0a1012a 0x1d1a582c0db01ca))) (q (q (w 0x2c1e58186af012e 0x2c2609c813d0d35 0x642585c7cd0321 0xdc44034b0d8fba) (w 0x284145436f86de 0x2c3e12d89f0900f 0x2bea28ac1d50a29 0xc8619082b11436)) (q (w 0xc72308c3810c21 0x4ec18d42298452 0xa5c14c4a1b854a 0x2bee0288796852f) (w 0x454088803d0939 0x29961ec8a649623 0x2c4e29785290f3d 0x1cc03781c10489)))) (q (q (q (w 0x1afc09d86fe8383 0x5ce0b9845c962b 0x7f60fe81f900e5 0x2c5e0728049023d) (w 0xcd258cc159152d 0xbc43354b1b88fa 0x75c5758a9a8cd7 0x50c54b86f4963b)) (q (w 0x2c7e0aa86b7025e 0x185a590c51f0f69 0x287a591c47f08fa 0x11fc58d4b258396) (w 0x2c9e05582989637 0x6c40bd4b29835e 0x184e0d686129657 0x10da596c70b1445))) (q (q (w 0x71459640b98172 0x226c0d588850386 0x226e3098792886f 0x1ed43d884ad0a42) (w 0x2c863da88551642 0x121626d84851109 0x16c2597c05f12a9 0x1ec2598c2a90542)) (q (w 0x226e28f85211136 0x2152599c0451289 0x24408e489b9136 0x3540768a090dea) (w 0x1ea436b838108d2 0x164423684730902 0x284c302867d0a6a 0x1e4c409875f05d2))))) (q (q (q (q (w 0x1944324b358a42 0x6ac58f8b34966f 0x163259ac51f0f62 0x181c33e88251382) (w 0xa744e0c3190c0a 0x2a142a1824f052a 0x2cd43d5859d0f72 0x245459087bb05d2)) (q (w 0x1edc28f87b10356 0x13fc1db4b358ebe 0x1a5c59cc05f11f6 0x2cd42cc87ab079e) (w 0x1e4c25881ab166e 0x1ecc28f85210f62 0x15ec1f7850c966b 0x2cd4395450d8b1a))) (q (q (w 0x11cc42b87a8966b 0x181433e859108da 0x1eac58f85351426 0xf4c54287b90b3a) (w 0xba412985470a86 0x1edc29087931642 0x2cbc4324b3b8f76 0x1a5a597c5210f26)) (q (w 0x2cf61e783b900be 0x14843c98b2f1316 0x226c28f87b10962 0xb6417089c09317) (w 0x23445428543049e 0x262c3d5859d0f72 0x1eec59d875f03ae 0x1d1c48a87751642)))) (q (q (q (w 0x147c3d884b10f6e 0x72c169498b9136 0x10d405180e1043e 0x15fc2de857300be) (w 0xf3c29b86170d2e 0x1fc2ab83cb079a 0x299c2a385430326 0x1eb43c6825315e6)) (q (w 0x17dc2f68b210e2a 0x14843c9872b122a 0x165c3dc85990f56 0xc0c17f87ae80ff) (w 0x684445824f05b2 0x1d7c0eb8b2f0326 0xc7c303882500fe 0x1eac3dc88d1163e))) (q (q (w 0x1edc4c585990b2e 0x17b428f87b10962 0x2cd43a3872b0f66 0x163a03fc7751136) (w 0x181c33e88250a1a 0xb6417083190c0a 0x15042a1824f04a2 0x1c543c687b7150a)) (q (w 0x1fa051c7bb1642 0x1ec203fc51d0a46 0xabc35b851f1652 0x16743dc825191a2) (w 0x180c3ba888d053a 0x21521e6c7bb00fe 0x284c1e687ab163e 0x1eec03f86030eea)))))) (q (q (q (q (q (w 0x1ec41ab8b3c879b 0x1cac29087930a3e 0x6ac59b450d8a46 0xfcc05c82888aaf) (w 0x16c42c5824f0c5e 0x14cc27385f505b2 0xb8417882f309d2 0xc7c2bd857d0cc6)) (q (w 0x1d1c46880a30632 0x16743dc8a850aae 0x12c40eb850d0f56 0x14843d8872b0f26) (w 0x1c543d6851f0a46 0x19b4301889b0eea 0x1d7c3dd807f0cf6 0x942051c7b3079a))) (q (q (w 0x1cac58f831f053a 0x1fc30187750a46 0x165c3dc85990f56 0x1fe29c851d0146) (w 0x2782051c05b0251 0x17540bd40b9844a 0x6b42ad41298b56 0x16843d5895504a3)) (q (w 0xbc603f851f0f62 0x1eac178823f12a9 0x150a03fc07f0b42 0x19fc1dd42f19532) (w 0x1fe03f88548777 0x1ed21e6c84d0c09 0x19424d407f80fe 0x135e26b83b889cf)))) (q (q (q (w 0x89e0d5829d044d 0x194274c1a90439 0x13a637d84e88a1b 0x3ae075815d12d5) (w 0x14422abc1a115b1 0x19c4a245118b5e 0x15441ff83e68ab7 0x19f447688cc8b7b)) (q (w 0x1a5e022821c8c5f 0xfe403c83650b71 0x12942c78395004e 0x3f407d811f023a) (w 0x17142da86450cf6 0x120416785fd0bee 0x1062013c2ef01ae 0xfc42b1407988ea))) (q (q (w 0xe562ea85aa81f7 0x25621f8c64f0301 0xcca1fcc6030bee 0x26c2d245638702) (w 0x1c562e981808d6f 0x6042a180fb0a8d 0x16c42e980fb8cd2 0x193c07d45b18b56)) (q (w 0x19a658386f481f7 0x22fc23980e50c5d 0x7e4282462f81ca 0x7144ee46f583da) (w 0x1d1e0ce82628e57 0x1e362398987162d 0x1ebe43e89090fdd 0x22aa3d9c2a70d9d))))) (q (q (q (q (w 0x17ac12a47b78852 0x1ee61ec85448bd7 0x16423dbc7b70949 0xa7c11183350726) (w 0xcac19784148447 0xcbe10e816e8657 0x8840228193040e 0x5fc04085ea840f)) (q (w 0x5fe0328ac88103 0x23dc38180cf10e5 0x2844d689ca819f 0x2136239858e8bd7) (w 0x2b9242ac3c50ff1 0x19410f489b83ae 0x22fe28e87c69157 0x1edc25284290d49))) (q (q (w 0x149c28e87a08f6f 0x1b142408666919b 0x14b43ce46678f6e 0x13bc26e46c58a5e) (w 0x234623986288f6f 0x744484c2390435 0x200c1e287a692ab 0x2c1c04c86aa9317)) (q (w 0x67410e49ad881a 0x18640cd419d847a 0x27764638a3a9383 0x14bc542c5230f41) (w 0x1a94153868e9533 0x2b961e2880095b3 0x200a569cad30e11 0x1f1a58bc6e305ea)))) (q (q (q (w 0xc7206cc6e301b2 0x22cc30182d1040a 0x1bfa102c5cb1026 0x6941314b1f8e0a) (w 0x82c107862684c7 0xba4072820510fe 0x12fc25d8578840b 0x1ea405087488977)) (q (w 0x163c1c9863c8c4f 0x22ec40343938b16 0x17c231ec143063e 0x1ba104c5cd0412) (w 0x6bc55045f18076 0x1ea600b80ab00b2 0x1da550c03b022d 0x12c44854b21817e))) (q (q (w 0x11cc4014b2f9022 0x2cde0728740966b 0x32259dc03d0225 0x188c1e84b3d810e) (w 0xfbc1ae84710bb2 0xcac2088413094a 0x2094462863f0976 0x10a440f85cd1026)) (q (w 0xf4615e8a148657 0x1a221f7c3c11645 0x15fa311c14f02ae 0x48a50ac2a70852) (w 0x1b92091c0a500aa 0xa9c3d247b38f66 0x2240664b3f8e8a 0xf642a340cd889a))))))) (q (q (q (q (q (q (w 0x3a4257444d84a6 0x2d0e16480d09683 0x1b4a073c0e71681 0x29f43c14b41826e) (w 0x2d160f6819094fb 0x1a225a3c1370da1 0x1c225a4c1370282 0x62c123405380a6)) (q (w 0x23d43454247830e 0x4cc36d48f59692 0x1e360a0878c9693 0x2d2e0a1813d0d65) (w 0x2d360a181550d55 0x2d3e09e81370d51 0x2d3c35581490d91 0x2d463f18190969f))) (q (q (w 0x10d635a84350f49 0x1b8a3e0c7c10321 0x1eea5a9c8030902 0x1aaa3ddc6c70856) (w 0x1a1a5aac14102a6 0x2d565aa868b027a 0x2d5e36181490dc5 0x44408b84090119)) (q (w 0x11cc4c3881e8813 0x1fa62cf87e8930f 0x2a6403ec20100f9 0x2d6e438841296b3) (w 0x1f025aec5231005 0x1e525afc309060e 0x24424c3c75d130e 0x14bc4c34b618012)))) (q (q (q (w 0x10ac09e8b591316 0x1e341954987812e 0x200c40087c70eda 0x2d644c383a70a46) (w 0x167c04b842b027a 0x231c40f432b8b36 0x24307478d94a2 0x97419089c6930f)) (q (w 0xc8619582011216 0x200c3e388d10ffd 0x4f41908b590a46 0xc862cd80970856) (w 0xcae3b880e50f95 0x1072468c0b500fd 0x29a42a489c7949a 0x2d8e264899f06a6))) (q (q (w 0x1fc1aa86fb0771 0x242a5b2ca990642 0x2c48c4b678402 0x2d8c4084b698536) (w 0x1fc05a82bb16d2 0x80454c8b650642 0xd4c53489c68577 0x29a60078884938f)) (q (w 0x98a4e3c4c9138d 0x130c26c4263830e 0xfec4c183ea96c7 0x271c4cf841d096e) (w 0x2a64468807f06a6 0x204415d83210b3e 0x80440842bb8402 0x23461a9841c8643))))) (q (q (q (q (w 0x1b0215dc2bb15b5 0x148c3614b658a52 0x1a725b5c2bb16d3 0x2daa34ec191079e) (w 0x2da25b5c3211652 0xae615d8b6b0572 0x6960d281c309b5 0x283a15dc6dd0321)) (q (w 0x2da619e837f1346 0x5b617d816d0651 0x2dae361842b0f69 0x1b5a5b6c3b91295) (w 0x4aa36bc6a90856 0x10625b7c0b10df6 0x29da20cc5e91162 0x7f428c4a77835e))) (q (q (w 0x1466058868483fb 0x1a1605889411295 0x129a4d6c2851359 0x12f428844a7897a) (w 0x9e09b80268a23 0xda2b0c4bb0ac1 0x12c42a54037828a 0x152e0ae89a6828b)) (q (w 0x80415c8a771021 0xae43428325864a 0xae615c83250a32 0xc9634c84750d11) (w 0x1f4a227c0db089d 0x79c16646858a46 0x168415c868494ef 0x2dc604b89988573)))) (q (q (q (w 0x1f0a5b9c0db0dcd 0x2db25bac6df01b6 0x6ac4424b778022 0x1d7c214876296f3) (w 0x1fc429587a08ebf 0x10bc35f480b9016 0x2d2437c47b18f62 0x129247ac8f50d36)) (q (w 0x4c436d4b4988e6 0x18cc4ba89ba96f7 0x61c3a3463387ca 0x271c0de8a688e8f) (w 0xb3a0deca2914c2 0x1e5a4e3c2ef01ae 0x11ec4f54a298a42 0x2986439870293d7))) (q (q (w 0x1aea0eec1dd0431 0x10a43e94a69878a 0x1dba5bec8010f6a 0xae40b7475f8ebe) (w 0x2dfe0e881908573 0x1ebc575821516ed 0x12d42cd82b9047e 0x84c50f87ae842b)) (q (w 0x166c15c82370532 0x2d4210ac215096a 0x8fc11b82590d3a 0x6a414a469d8476) (w 0x85615c82150d3a 0x13a234ec8791001 0x1fea10ac2b9042a 0x85441a44e98a3a)))))) (q (q (q (q (q (w 0x1bec5bb42158b42 0xae45968a23047e 0x441dd4aeb842a 0x1f4c29087970df6) (w 0x2a5412c84b715d6 0xa5421b8b2d0982 0x168410a81ab1446 0x1944a542158572)) (q (w 0xc8c0d4821d00ae 0x20021ddc2150572 0xeec41a4aeb89d2 0x14743e84b778b42) (w 0x6ac10c81d31703 0xeec3e98b0b16ee 0x8541588323056e 0x216210ac5a10572))) (q (q (w 0x2d3437742b1855e 0x54c34942b79696 0x1d408480708573 0x1d6c0aa86b080e3) (w 0x11cc320884c8213 0xae615c86b28777 0x1084214841b00fd 0x21665a086ee8c83)) (q (w 0x4425a0c3d30c81 0x21c43a8411182d6 0x209a438c3b706ee 0x1b22413c5390a6e) (w 0x53e42c814f0286 0x21663b981430de5 0x2652247c48f08cd 0x149438046778cee)))) (q (q (q (w 0x1dfc2928780932b 0x1b16362816e96ef 0x21fa5c1c52b0d69 0x14b43bf4b858cae) (w 0x265437f4b8782de 0x55c0aa8686932b 0x2e2e323849c9713 0x188c369814d0d25)) (q (w 0x1bf40a1877c8c47 0x2e3e0af812a971b 0x250c19983570969 0x6a42734b918702) (w 0x2e4e09d86b489cf 0x87410f81bf16fd 0x2e5e1bf8444972b 0x25de52583eb12ed))) (q (q (w 0x32a525c9171269 0xe745074b998802 0x2d8c526439d867a 0x98e3958262949b) (w 0x2562395c67312b1 0x19cc2a34b6381aa 0xdf44ba467392b2 0x19a64d686689737)) (q (w 0x191c30a89791345 0x26b60a5868692f3 0x1a225cec42f0d69 0x1aa25cfc14702a2) (w 0x54436149ad935a 0xd545034ba18d46 0x2e8e0c98a66940f 0x32c068827d011d))))) (q (q (q (q (w 0xcc61988654811f 0x1f2a32acb9f1359 0x14843fc49ad96e6 0x344194b73919a) (w 0x4fc09a86889067 0x2e96072845a973f 0x1be24c6c81f131a 0x2c265aa86bb1612)) (q (w 0x1e0242cc8590f2d 0x1dda5aac7d10286 0x55c34a4ba78286 0x1a825d4c7970ee6) (w 0x50c1e4415782ae 0x2e9c37b43c994fe 0x2d565aa870094ff 0x1b621e4c3c910b1))) (q (q (w 0x1bba5d3c6f7026a 0x4c636986b30262 0x1b02354c13b0d51 0x1da5d5c78102aa) (w 0x1d8a5d6c0210486 0xaac4a84baf878a 0xe8432384a092a3 0x205a250c9fb0962)) (q (w 0x1bc250dca1b012a 0x55c3e846f18982 0x1aec0a8869a82af 0x14ac3bf4b899712) (w 0x29fe53f87bc9763 0x27ec25883a11715 0x2ec65d887729717 0x2ece4668b730f3d)))) (q (q (q (w 0x273a55acab50f79 0x191c30a89a307a6 0x202c4fd84b10a12 0x1dcc174850988da) (w 0x148417487828c2b 0x14265d986150a12 0x142230acb8b1015 0x14265d986150b42)) (q (w 0x18563e385210f29 0x131439b45098a12 0x27ec32984a11716 0x131640585091766) (w 0x172c284c8b30c5d 0x200c29087a68c5f 0x200a262c4c50c8f 0x4d435446538a42))) (q (q (w 0x268e58c816e8d53 0x25f24e7ca9702dd 0x130c4d94a97869e 0x2eac3e844c18982) (w 0x1b6c09a86f89757 0x4720a7c14f0ef2 0x164c4fd48c39186 0xe844f6849e976b)) (q (w 0x202a4f6c9fb0962 0x13162628bb3176a 0xae65c482b90ef1 0xd345dac94d13f1) (w 0x22442b64bb78962 0x2c14167456d84be 0x1e6c29387de960b 0x21be43787828f37)))))))) (q (q (q (q (q (q (q (w 0x1b22514ca290fa5 0x4c435486ab028e 0x2ecc250880a8263 0x2dfe12d8b7e8943) (w 0xb6a5dcc70b13f9 0x215216dc2dd16fe 0x2ebc3b648558a4e 0xd644434b7f8eba)) (q (w 0x1ede0d087b6975f 0x2eee1ac81ad09bd 0x2ef63ae85210ed9 0x14bc0b744c5898a) (w 0x276e1fe89da977f 0xb644dd85491035 0x15244dd4bc183ae 0x2f040838a7105be))) (q (q (w 0x128424a86f112ea 0x238a083cbb303ae 0x127216fc3a10736 0x2ecc08382df13b6) (w 0x2b0c5db4107898a 0x202c25884c112f2 0x1b1224ec4a11766 0x1274083cb8b020e)) (q (w 0x1b1224ec59d1766 0x41c5d942df85be 0x12762cc8107893a 0x1286083859913d9) (w 0x1526364814b0d15 0x12744ed82df093d 0xb7e2628bb30942 0x12763eb81430e0d)))) (q (q (q (w 0x127e3a581430dd5 0x3fc082806f0499 0x2ee416d821f03da 0xdc427883731066) (w 0x2a1207fc1ad175e 0x3fc0b7868510aa 0x125c182879b0932 0x1314083859313f6)) (q (w 0x285a07fc80b05be 0x255c0b3894b02ce 0x166c07f42db82ce 0x2e7c2a440ff820e) (w 0xb7e4ad87a4820f 0x125e3d285270ff5 0x12864f5893f0bd1 0x1316167893f1469))) (q (q (w 0x18e42e883ad023d 0x24a21d4c3a908ba 0x288c14d829d049e 0x2410f44f18356) (w 0x2455845278522 0x164e10d816e8a93 0x19a658386690dd5 0xee4362c01315cd)) (q (w 0x10523cdc6fb0de3 0x23b422d47fb918e 0x244ef48558b96 0x21fc40a8a10918f) (w 0x24a6596816e91c7 0x8a418d829d0442 0x8e41284229863a 0x2160778084927f))))) (q (q (q (q (w 0x16e23a3c1bf0e8d 0x1ffa03dc3f700f6 0x30403b43f78a46 0x165c4fa41138226) (w 0x8e44b845b98b2a 0x255e0d482989297 0x117a4adc55512f5 0x1cac532497187b2)) (q (w 0xe1457181da8e57 0x94c3b641db83da 0x1acc04c874283db 0x7ac0f382d0870b) (w 0x276e0728b8492f3 0xb424efc3d908b5 0x4ec45e49eb916a 0x4ec50d48bd812a))) (q (q (w 0x27d659f877293db 0x27ee21780970821 0x73e1bc8507039d 0x117c0f18033071a) (w 0x18dc16982cf174a 0x151c33186610b6e 0x12c4405437981ca 0x74c48445079766)) (q (w 0x286e09d89889213 0x229224ac4951675 0x32a452c01d0156 0x1d40808a358012) (w 0x1da538c01700ee 0x208c08f4a85821a 0x2ac60df80769047 0x2b8e0c3818b0489)))) (q (q (q (w 0x2b9e0e882371535 0xedc1dc837b11dd 0x11d623a845c86f7 0x2a3a477c1ad1155) (w 0x15dc53249499292 0x17d40508a8115e6 0x18d432f88c50c72 0x504375463587b2)) (q (w 0x108c2138616960f 0x11d606d8474965b 0x2d4210ac59f0429 0xc6a59dc2b3057a) (w 0xba40b94817902e 0x2cfe1a5873682e7 0xee25c2c51f0f85 0x1dda5c5c05f000e))) (q (q (w 0xe7c4274b9f974e 0x265c2554ba7932e 0x1dbc153875a975f 0x213e01e884e976f) (w 0x17c1dc8ba71041 0x10c5c5806e974f 0x1d4a5c5c39b00be 0x2cfc5c54487890e)) (q (w 0xee44108ba70956 0x265a59fc23900be 0x10a52acb3f14aa 0x1bc1a581f70e6e) (w 0xe6c02c80170772 0x29564de8a550956 0x2cfe3c381350dc9 0x2e2e3e380e50ed9)))))) (q (q (q (q (q (w 0x5ba5a5cb4b0ef1 0x22d44e3468d8d1a 0x23064608af2938f 0x2e9e57988bb1421) (w 0x2b3a5dcc05f11e5 0x10bc1584acf82d6 0x2f06097812a8563 0x28ea5e1c17500ed)) (q (w 0x1afa5e2c0a10ff6 0x2f1e37f87cf027a 0x1aec37c813b1695 0xee45d942b7856e) (w 0x244454c4b4b90ca 0xa445a5816f1022 0xa3e008828f0df6 0x1f4a021c39f0085))) (q (q (w 0x148c0b7429196d6 0x1e0c58b831c873f 0x2b4e56986f89697 0x5ba3e6cb8d0f99) (w 0xd4c03f4b8d9532 0xa441e283be9793 0x2dc445a8b049797 0x1eac36d86f90f7a)) (q (w 0x104a3d5c7630d76 0x2dc62158b058132 0x26625e6c9b10255 0x59c1c449c7938e) (w 0x214600988508713 0x14fe5d2853f1099 0x5ba147c28f0531 0x14b43e7484d8a52)))) (q (q (q (w 0x4c008860e979f 0xa6a414c82917a3 0x20a612e882910a2 0x1e92428c00b130d) (w 0x220c15f879d0562 0x287449381ef15fa 0x204c50d80d51256 0x21940b788690c06)) (q (w 0x1e4c379813b1766 0x2ac05a80b10d6a 0xa745e8825d0c1e 0x1dcc3d08851138a) (w 0x6bc405425d842a 0x1bca12ec82904ba 0x10ac2d642b19726 0x1a4c34386a70d12))) (q (q (w 0x62c55342bf8d36 0x183e0d689f88b5b 0xa52344c4290949 0x2c4096428f851e) (w 0xa4a078c0f100c2 0xaf605581a3057a 0x1e4e12182c50651 0x1b4c37781330d25)) (q (w 0xe9c5b94133820e 0x1e4e0ba87928f3b 0xe7224ac1710929 0xcdc54b439d8742) (w 0x5de0bb8a549053 0x178a434c9a516d1 0x5ac53845e382fa 0x149e16b85269107))))) (q (q (q (q (w 0x20a2111c3170445 0x16843e8433b8676 0xb1416181909053 0x261e1a184149257) (w 0x25aa4e2c0a51555 0xbfc56b496b81da 0xd5c48d42ff8606 0x254e4a986ea8607)) (q (w 0x1a5a50ec207100d 0x10844af46978442 0x29561ec893492bf 0x1aea084c1090ec5) (w 0x2202538cb4f16f6 0x1dba317c2e90c5e 0x22a2440c6b1055e 0x1d7239ec73d0386))) (q (q (w 0x1bce379879501ca 0x2752454c1d31535 0x9a404049d58372 0x9a624e87868103) (w 0x1d0224ec9530e0d 0xa9c4004953976e 0x284254bc7530f06 0xba44f64aa7854e)) (q (w 0x2aae57d86f893db 0x1dc257dc4730f4d 0xbd647e86d105ea 0x1e5208ac0f70229) (w 0x14ac3fa46d195f6 0xfa423547958f4a 0xba423043e988d2 0xe2e1c5832c88c3)))) (q (q (q (w 0x94c22f88b105a5 0x19c5e6446b87b2 0x2bf612788d295f7 0x200c5b4c51f0fed) (w 0x1de40a5869a96e7 0x25120a5c6230db6 0xfbc252462380ca 0xbc0f085e287df)) (q (w 0x1c1a5bdc2cf059a 0x21ca5c9c6ab055e 0x23dc381889b035a 0x2ede02f88da90e7) (w 0x1b25e6c1ad043d 0x22c44ac4bd1802e 0x128612984a097a7 0xca20f9c3d903e5))) (q (q (w 0x14743b54bd58586 0x9f40654bd78eda 0x215408e427d81a2 0x1b54173877290ab) (w 0x1d0c09f868e85cf 0x1ddc09f869897b3 0x2cde59b874897b7 0x2f7638181350dc5)) (q (w 0x2ca2158c2b10ee5 0xeac2094bdf8582 0x106a5f0c5cd118a 0x2ed21f0c3e1087a) (w 0xd36258834d15aa 0x1be256ac1470db5 0x1ea5dac74b0bd6 0x1940b7407b86d2))))))) (q (q (q (q (q (q (w 0x2a8c3bf852d1762 0xa6a5f1c00b001a 0x4fc3814be595ba 0x2fa63c18be78d46) (w 0x1baa593c2c1164d 0x18d45d24bd997b2 0x15545324beb87b2 0x13642c18a4c97db)) (q (w 0x9fe13f811689b3 0x2d840d783511491 0x218c1ab887a96c3 0x296c15b4863842a) (w 0x5ba5f7c215025e 0x14a43c04bf189ce 0x2fc65f8821517e7 0x39437780b11385))) (q (q (w 0x1e0a5fac21501aa 0x3d40af8779079e 0x1a4c0588a5b11ca 0x2d125fbc2150702) (w 0x2ac15e82930566 0x112c16986b3049e 0x8543be85d10b6e 0x69443d42938396)) (q (w 0x1e142a882590322 0x18e422f83d307b2 0x2fd45fb86ef0526 0xddc1c084ff0eee) (w 0x8743ad86930efa 0x6a445581d300ca 0xa4e4de8bf1042a 0x2e1a15ec5230f05)))) (q (q (q (w 0x2822225c911042a 0x112c004800b17c6 0x2e10a8bf10526 0x219c10a82bd02dd) (w 0x8543ba88630016 0x112e43584148527 0x85425b8a4716ed 0x2c14983a704ba)) (q (w 0x2e10a877510c6 0x286c36085250d7d 0xc7c4ca86031026 0xacc06a80ef020e) (w 0x88414e8b95124e 0x26c414b4551843a 0x15440d488ab03a2 0x291c03281a901e2))) (q (q (w 0xe9c12e8867096e 0x1f7429287de81e3 0x97443384b7148e 0x3c403f4297874e) (w 0x291c57f40f1852e 0x3c40b7825d096e 0x3c64eb83a70016 0x1eba14bc3fb0195)) (q (w 0xe9c12e84b7148e 0x16e2078c0f10c22 0x2b8416e81ff020a 0x2b7427a82ff0672) (w 0x1bec27f829b038a 0x244452e89bd0012 0x165c52484c3035e 0xe9c12e8a47096e))))) (q (q (q (q (w 0x85412489bd09f6 0x97452384b710ce 0x16141474105874e 0x244c1ec8a4a83ff) (w 0x1ffc3e3880117ce 0x93c29186a31006 0x2437d829b053a 0x4140ff891114ba)) (q (w 0x12dc433816f00fe 0x2c0d78a49148e 0x41607883a704ba 0x1efc3f28ac10f59) (w 0x1a9a124c4bf0972 0xbfe34c86a514aa 0x2e541dc825713b1 0x15a212bc0650352))) (q (q (w 0xfee10a812f14b6 0x93225fcbdb0ded 0x95c10e81d10312 0x85403281a91156) (w 0x416082879b1022 0x74635180490e05 0x2b7212bc0091249 0x130c14c829b038a)) (q (w 0x13ee51f81048987 0x76c4d8833f17c9 0x8740ce889b1156 0x3c402c89550352) (w 0x1f02078c4fb020a 0x165c4f087ed0abe 0x1d9c56b833f0856 0x2c0c88b0b15ee)))) (q (q (q (w 0x3c424d8aa900fe 0x1940d4821d0442 0x176c3d5410597de 0xa420edc90f05ea) (w 0xbd40ed87ab079e 0xed20edc07f057e 0x3dc0ed84090082 0x5e41278943061e)) (q (w 0x260414a86c50b2e 0x85408281bf033a 0x3c424d8aa90016 0x1940d4821d0442) (w 0xad4378404197de 0x6a459380650082 0x4161cd89bc8083 0x207a0bcc37d0665))) (q (q (w 0x26220ceca11102a 0x76e36387090656 0xafe37f82050f85 0x167403289190081) (w 0x23fa020cb611022 0x1641aa897d13e6 0x85428c87cd002e 0xacc59e432b825e)) (q (w 0x2241a584528567 0x68c45283d1002a 0x1f3415985f10322 0x5c1958a5b029e) (w 0x85409783fb00b2 0xa5a0d1c0ab0082 0x68c5f742978802 0x1bf409a86dc8347)))))) (q (q (q (q (q (w 0x5dc03a42b38efa 0x1b54195c059002e 0x1aa4083812f0dba 0x41e3648315029e) (w 0x1fa19fc18712e5 0xc0c36f434b9376 0x148428f86cd0daa 0x29d21cdc6e30a46)) (q (w 0x6b424243b5801e 0x71444243d194e6 0x71c27a43fb89b6 0x287451d41c786e6) (w 0x182c2e885f5063e 0x1084214834a86e7 0xdcc3168a808697 0xc6429d858c8813))) (q (q (w 0x114e055854c8633 0x2842242cbc90771 0x8cc3c044fb914e 0x18c47945258d42) (w 0x7f60fe83a48a77 0xa6c4ea82731689 0x18dc22c43a59302 0x84e10983a48aa3)) (q (w 0x4ac096815d01e9 0xfdc39d43a58166 0x3c20184dc87ef 0x5c06480d30022) (w 0xe9603183a48abf 0x34a2dcc0111285 0x5ac08945f1821a 0x148418187a28227)))) (q (q (q (w 0xfdc3ff851f0fe6 0x3c004886487ef 0x1aa6155828a8c23 0x7940148039039d) (w 0x23b407e82d108ba 0x2c12014c5c31166 0x15bc2054039885e 0x2f841d68120839f)) (q (w 0x9ce13988d283cb 0x2d6a168c3730c59 0x13721b9c5cd118a 0x226a0dcc1c30372) (w 0x7d457a440b835a 0x6ac10c8aed05b2 0x6fc4a58adc885f 0x22ac3b982190efa))) (q (q (w 0x8540eb87830356 0x11760d588650df6 0x75c22e854911a5 0xa4e14988de88bb) (w 0xa4a2a4c2150c42 0xf641bc4293842a 0x2a7c0fc88ea8adf 0x96456581c3168a)) (q (w 0x8543be8aa50962 0x28220e1c5490356 0x70c22e81ab016a 0x70e10a87250526) (w 0x1e020fcc51d0f05 0x7e43c042938a3a 0x21ec0e1c2150386 0x148436141f98a46))))) (q (q (q (q (w 0x1b0a2a4c6b508bb 0x1b0a310c6c10a3a 0xdf442d86bf0a3e 0x1af44ba86b50c42) (w 0x20cc488445d88ba 0x147c29086bf0d6a 0x26ea22ec6c308ba 0x28f435a462187d6)) (q (w 0x1ab4296852f0d7e 0x148443a86b48d5b 0x16c09580110d86 0x2a8c1fb46ad8d5a) (w 0x5ca362c3430d7b 0x11c446c417388e6 0x1ab45a646cd88de 0x1ab60978b890d76))) (q (q (w 0xb3236ec84f0771 0x80e1298a670406 0x1afa378ca1907ed 0x14241fb46fd9706) (w 0x1a3c02587448a13 0x1a940a087d68097 0x2643a947258e0e 0xc94252473b8d86)) (q (w 0x2643ea4325879e 0x25422e47758d76 0x3fc1b7896888bb 0x117622e8b0286df) (w 0x2cfc09b85a10fad 0x148440046e58dca 0x169c3c2c7a50efb 0x201224bc49703ae)))) (q (q (q (w 0x19424b479b8b32 0x190632084a4892f 0x1cc10d81f10085 0x4cc02f882102ee) (w 0x5bc3b9812f0566 0x53c09885230a42 0x71406940438f06 0x10a0e2c1c709ea)) (q (w 0x10e067839b026a 0x1aca0f8c0911445 0x4fc3bf42b38d5a 0x7d430d47a38d3e) (w 0x4ec34341f783ee 0x4fc355468b8d16 0x2ec20a8c68b02a2 0xba4167468b8386))) (q (q (w 0xa7c5bd47ab81ca 0x7923d6c1b504a6 0x5ba04bc0970856 0x23ac1fb47c18352) (w 0x1f5647382d28f9b 0xfda1f2c3e507ed 0x96c1fb425984b2 0x12c625883f684b7)) (q (w 0x12da203c53d080d 0x14f41f544b78a7a 0xf8e1f183f687d7 0xfda132c53d04c9) (w 0x14f425a47dd92ca 0x1f7e4f483f6896b 0xfda3f2c83107ed 0x14f433243ff87fe)))))))))) (q (q (q (q (q (q (w 0x1fce29e8a0a8ccb 0x280a3ffc53d141d 0x115c1fb48318a7a 0x213e29e8a2688af) (w 0x282213cc27907ed 0x22241fb48638a7a 0x159e2b383f690cf 0xfda435c8a107ed)) (q (w 0x192c1fb44c7898e 0x21d629e8ade8c97 0xfda444c9f107ed 0x2c3c1fb489b9402) (w 0x16f62de83f69143 0xfda391c72307ed 0x2cbc1fb40cf819e 0x5160a283f6914b))) (q (q (w 0x21a2319c63307ed 0x14f41ce48698a7a 0x229e29e88c6873b 0x2e42463c53d12ed) (w 0x14f413148d38a7a 0x3fe07f83f684c7 0x1d1a16fc53d05bd 0x14f413047478a7a)) (q (w 0x239e55283f684c3 0x27fa12ec25d07ed 0x21441fb48eb8a7a 0x16b629e85ac90a3) (w 0xfa22b2c56507ed 0x18bc1fb43e98a7a 0xd361a683f68c5f 0x1532124c53d0491)))) (q (q (q (w 0x14f4229454d8a7a 0xf861f083f688a7 0x1dd2310c53d0c41 0xdbc1fb453d8a7a) (w 0x10e02183f686df 0x1a4a1fbc50707ed 0x21bc3b6450795b2 0x23fe29087d28eeb)) (q (w 0x6e4062806b0049 0x87400a84dd06e2 0x6b41ac8a050256 0x2bca00ac0b300c2) (w 0x1b0a012c6030bda 0x10a43e4406b94d2 0x22fc3e240c58f7a 0x1ab60aa86ac86e3))) (q (q (w 0x1f1637081370e01 0x1d0a45fc0f90dd5 0x4f445f49118b42 0x49605281249227) (w 0x3e43a581370dd5 0x15ac03b49278b42 0x249e49386ce9287 0x249c3a18135117d)) (q (w 0x17c425546cf8d9e 0x95c2e745f1932e 0x1d2c09780c90ea6 0x49424f87428b9f) (w 0x173c04381010ad6 0x1bc03a803d0be2 0x24367812f0e9a 0x49412580d0824b))))) (q (q (q (q (w 0x4040914125825e 0x92c09780a50196 0xcac39640a58d9e 0x127c3a9874d025e) (w 0xec2ee8743014a 0x1ba052c1250d9e 0x48e052812f0012 0x15ae09780a500dd)) (q (w 0x127c2ce8ab10591 0x49418a856b00aa 0x4bc091827d014a 0x250c3a140558496) (w 0x294091827d00aa 0x15600b812f0496 0x8c39b803d175d 0x3e4583874a8047))) (q (q (w 0x29602a868f0b42 0x15405280f917b1 0x1bac09d891080ab 0x29602a86af01f2) (w 0x1abc05289130e95 0xc0c243405580aa 0x1d4c29187210a9e 0x48e1bb8866814b)) (q (w 0x1d3a041c37f0105 0x147c3908b1d0962 0x4963a985230766 0x15ea164c4b11639) (w 0xa1a24fc2a71392 0xdb452f417b82f6 0xdb60aa8ad4850f 0xacc1b688490ef1)))) (q (q (q (w 0x15ae5a786f886db 0x173e1ec88f114a1 0x177636c81370f79 0x1b8a2f8c1d7096d) (w 0x322227c76d089e 0x1845e6401d803a 0x1e65e980788d5f 0x18ac32284a50a79)) (q (w 0x1b3e1ec85e68a7b 0xc6a390c1d70d5d 0x17c4309472d854e 0x5bc3908bb311de) (w 0xbd44b687888be3 0x1d3628f8b0c8e43 0x1d3e1538429104d 0x231a424c0b50a99))) (q (q (w 0x1d343f148c7816a 0x13040c6818f0312 0xba42cb88028313 0x207c0728656831b) (w 0x13060a18782831f 0x1d6a32bc41500fd 0x1f1a390c72105ea 0x4f435c474d970a)) (q (w 0x105c32b47e38dee 0x195e1e980910686 0x20e21a0c1890681 0x6244ba48398312) (w 0x23c60c4899a91df 0x1f7a488c189132d 0x6240c847df8312 0x10ee0c4843a8323)))))) (q (q (q (q (q (w 0x1142245c1890915 0x62422b44518312 0x12660c4849888af 0x21aa489c1891529) (w 0x62456e486b8312 0x18ce0c48632924f 0x2e6a4a1c1891459 0x6244b4494b8312)) (q (w 0x25960c48ac292ab 0x21239bc1890e6d 0x6240bb40858312 0x25a60c48b4482ef) (w 0xdea495c1891255 0x624109437b8312 0xcae0c4832a8427 0x8a1b7c18906dd))) (q (q (w 0x26435440238312 0x1f4428e87d28313 0x2ec03d80bc8d53 0x14b458f407b8722) (w 0x15ea4b6c16f109a 0xc0c46d43198632 0x148c0b7851f0dfe 0xe0430f49738e06)) (q (w 0xf0e1e186f892eb 0x21324bbc43b1055 0x82c18f497d8606 0x12c42b14989854a) (w 0x265e2588a36932b 0x1c9e3c885230e4d 0x228428a873d0321 0xb2625882c903ae)))) (q (q (q (w 0x10da28ac4b10c25 0x56c051473d8962 0xdfc47884668147 0xc7c34b81209143) (w 0x216a34bc60b0ba2 0x24457e48f19296 0x1e2c181878e9297 0x1c9c3c885210a3e)) (q (w 0xce41f387de8e4f 0x167426c8457129a 0x13662cc86bd0962 0x146c0c280131109) (w 0x24b43e6878b8962 0x16642ce84b109b2 0x16742f287de8f1f 0x26e22f2c59909b2))) (q (q (w 0x12c42f2833d06ae 0xcf4433435789b2 0x1e3c1ab84fd0b32 0x38c08f43578bca) (w 0x21045a4404f809e 0x26740fa824489b3 0x1641fb84c689fb 0x70407782d5114e)) (q (w 0x13f40c38185061e 0x5c4220803d0402 0x2b8c4ce41c18b32 0x8040b881c10c36) (w 0x26aa0b8c03d067a 0xa5414c831d0a4e 0x208c409829d0c06 0x8640228221023e))))) (q (w 0x8040e181d710ca 0xdfc1a041c18356 0x6bc14383df1286 0x2a5a143ca0d12fe) (w 0xe043ee42958b2e 0xc3e05989c285ab 0x147c3cb899f0f9d 0x1efc7d30a42)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193138595101796551330933891082),(5,117661637206080),(10,127008022847647),(14,6789163015433339715732),(15,7969898751338826875028),(17,68007981018575742002372745),(18,11843327641718031310870),(19,2535548817783202240660741470543901),(20,4649849668905177246855952763819621033412083729),(24,1282437145588709876344517400990511179273355296),(27,386577386038278515699307387713842374189073),(28,12618117929805699014681),(32,16711803063),(33,864778000343646241),(37,7600878292668978028559),(39,10551947481160811274251),(41,9298167906338033598497),(42,12214255649),(53,123155503505432),(54,53199119357155448965939336),(56,6973661979718022447240),(60,2332717292293651395036583345496090),(61,3122240456195116081670165679185335892534542346),(62,14698537007),(63,1753174),(64,34456821090474779031592970),(65,8670960626971792859293),(66,8080516178031825715357),(71,65289816399338940839149704),(75,3579060206900091281433),(81,788217356501598353),(82,1490998),(92,76170997623370207697690769),(98,9150593986729276547159),(102,75263491412736369298186390),(103,10604134430),(108,981870488190181403),(115,14942272563558670942235),(117,106115422740637),(120,117661637238967),(124,12215115830),(125,8276139231400080858977336694308914),(127,995415378846400626),(130,14832754893),(131,5829873731719403937820),(132,8265006138415116664865),(135,14832607381),(136,56825306493165181198278796),(137,544759208005242478348265988236),(138,544759510679549847462653173908),(145,9298217486069330231371),(146,1135009922649309238),(148,252569993078376515249381892130),(152,864778000343957537),(153,864778000343892001),(162,1099007517198532722),(165,1008911880117420065),(167,1008911880251736097),(168,711652313672458273),(171,8634085111984552419361),(176,10671562897),(182,7121285486749087408281),(183,1425454),(184,306290688400543962477379709021922773835823),(185,309514329630111447007919161370),(187,1013423727491358865),(188,8670987641972487307438),(189,767611684168065468537604784168),(191,127007485984943),(192,194620672491619),(193,14905419600110310195234),(196,11437526309087280939033),(198,1121457884228984891),(199,27506087995559712257204246),(200,12081004712),(205,1468229558850879559),(206,309512515282083774287235506198),(209,123159195344929),(210,1040455771018895529),(219,125732122414916735919767560),(220,127006882013353),(221,101716571013289),(222,1117019716349255887),(224,581901640830118012546023940122),(225,127005874454574),(226,74961997971732838896312468),(227,16644907145),(231,75263749811297729922900116),(232,711647913478316047),(237,5801393134317497642352485331558432),(238,8633913992795529773222),(242,3247018813573319352342),(246,837732760126152755),(248,1040432681274695703),(249,36574286205931623916429337),(251,544757696995631995089851752600),(252,105565398114368),(254,5111746642557090658493281030226060),(255,1121524412870746278),(257,6369444173129812637842476311650351),(258,37782289463144991374442527),(259,3288653839),(260,10588683330128273858582),(265,6752305564330484818070),(266,1581239),(273,34712057819312087065511462699363766470859855093794),(274,1058459725644292241),(275,1040432130981044275),(276,96722588789153246367678496),(277,3039579),(282,2271877479334687806636249575604240),(291,99517682008208),(292,1666451723256750181),(293,14564114486),(296,127005405601937),(298,11289920815357093109778),(299,1695895),(300,100617462112370),(301,102816485367922),(302,102816619053134),(304,6936818044912748806259),(305,8523413677836462268531),(306,102266796662899),(308,9150593972440189042721),(310,114859759342597481028821024),(311,824246703410585742),(313,8523229028602338467990),(314,103916332564659),(316,8338914727845095194738),(317,102816753819818),(318,7969808679346279465096),(319,66497598520821549844570252),(323,71032915284528046003167386),(327,102816686727334),(328,1008923974476628057),(329,128655746277440),(330,1139516271055732793),(331,7859263322892843270280),(344,7600923336368410181665),(345,1008911879848075288),(347,1008911880251703329),(348,1008911879848984609),(349,810742502202245148),(350,12885426223),(351,4665493998454194643506903682244640),(356,1058472918575865970),(360,103668599058188042988945439),(362,8670956121173276180594),(365,1008919579181981855),(367,9298276019114752237646),(371,7600923335263932358715),(376,1589834447854518322),(378,1135009371148263485),(383,7505115550092362133623752429551632),(385,15503843503),(391,118211392823450),(396,63145956778113885530151118148204986424),(400,1884207),(402,871575679870109442291643645984),(405,1013423726350508177),(406,262473514573395310948597170186),(407,96768164479022),(408,3911169165216524156938),(409,1058470170803519662),(410,14942313105852063088706),(413,14430052505),(415,105565264421008),(416,14228750536),(418,32039412254177977467813898),(421,115456841883737),(422,1058472920455127154),(424,1121524412602171542),(427,1058472921126355058),(438,1008911880117485601),(439,8597196169775274377330),(440,15705260122),(441,10589363421503380185110),(444,19109802617489906538005272892369387551),(445,1040451924674601102),(450,7084369463005371957271),(452,932351236409311377),(453,32040223946947669726396426),(455,32947139645564276338475018),(457,63140865388219903370051416335550316610),(458,10884029392041627942946),(461,1277980),(462,1067473522573025395),(463,1425521),(465,1117015867252736089),(466,8043748803869656170655),(468,3394610780561505247258),(473,15704965174),(474,15503999127),(477,37783211944481459865616416),(479,7896134288640320413774),(481,8265010637068486033438),(484,8265069192108837707809),(486,1445724207648178236),(488,136354945843375),(495,1008924528125067360),(496,968391028141899890),(497,120410819158130),(498,120410953375858),(500,986405979695562867),(501,119860996235379),(502,7121294485151041167390),(503,8276094665860160089353458796740640),(504,224307486441571),(507,15235399794),(508,11843327642267988451354),(509,1117019716349010086),(511,124259109585010),(513,136355079987377),(514,1058472916629209118),(515,1117027411990839411),(516,217903744076362339420958097439),(517,1058472918575866001),(519,34760233285634986286137366),(524,37782326473739374294351901),(530,122408203798455938494070850),(535,69823841746828046554751146),(538,9150512885652569923662),(539,1117019716348993711),(541,136903762043084),(543,119861331804371),(546,8670987640872774353070),(549,103370795438902506085302294),(550,111829881506892948957519927),(551,460560846853634004508767567904),(552,136903761952921),(553,837770147750158451),(554,15503999183),(555,9150643533479386071154),(558,1013393482733314071),(560,37782916774043986778521632),(561,1008906379672862737),(562,130306826453197),(565,284753715308100463677694885914),(570,12765583798203610259485),(571,123157517303862),(578,127007485706326),(579,15436529718),(581,121510733349021),(583,1139531116342124698),(584,37783396492999085485940824),(586,8301958157414907936913),(587,1116995523670302840),(588,139103053611165),(589,1053944579131490446),(590,9150449851754554531870),(591,36574286156377732552253472),(592,37783396492986988307603485),(595,277331515939597768003812868140),(596,113261912268854),(599,1823994135250616330),(600,129208120270962),(601,15705358563),(602,15436898419),(603,15705333875),(605,206716307021912),(607,8043645194136902647841),(608,864752707616120863),(609,8597025012095827361942),(610,309521584070553912365539541018),(611,9298276030114096889970),(615,13651113095330674655303),(619,1040456322385240206),(620,10588994101595125514272),(627,1053956124741918895),(628,136355146301553),(629,13282160193960348811304),(632,4685689757393953241241532473016346),(633,1117020816129319062),(634,136355079848104),(637,13023964301730452537376),(643,9150449851753615007760),(644,1032479775902164654429017956383),(645,106115086680118),(646,113811735838895),(648,277331515939561726010775109666),(650,1058472919918043250),(651,1121523315976560841),(652,100616052662417),(653,138554371571884),(658,8633940996796946661425),(664,14610325767817192390702),(669,127008023109791),(670,583961764442307558823894739001171610361888),(671,517286689366230118061172669833153459150879),(676,13825671192),(677,986394431937814670),(678,837770147750133875),(679,13825916982),(680,1932094823784398922),(683,1121523315976298665),(685,1058466322848276639),(687,614088081740830405415163560081),(688,62476231120297846563851675032787419202),(689,8670987648569691291822),(690,1121520566325100658),(691,1121520564580032626),(692,1008911880251637793),(693,8264852999535111446558),(694,534846318737317434148089176200),(695,19109802617489906722472713629464903711),(696,126453434687504),(697,1842008533760098314),(713,96768432914478),(722,1751936541212688394),(723,13892968618),(724,1769950939722170378),(725,14315123789751604543522),(726,9334894774494520754291),(727,14647165183078376472610),(728,4125806661722910743014263376384913609589063714),(729,3449143),(730,3514655),(731,3547451),(732,1058466322848080014),(733,120406858768467),(734,1017933376915914866),(735,3514649),(736,3547417),(737,3416349),(738,3514653),(739,3547421),(740,3121439),(743,34760011924706101771321366),(744,3547423),(745,3187043),(746,3186983),(747,3219763),(748,14647165200672710262850),(749,29319845722916825407553568),(750,8265123215508592926751),(752,87971601784974),(753,262473513392659557448776220682),(755,12618009843415447429145),(756,11585118278274758623261),(757,26296202859679909463449626),(758,3383607),(760,1040434328931033134),(762,3547447),(763,3383611),(764,2810171),(767,13872496542762679066649),(768,15089733922307694649371),(773,3547457),(774,11806208973589243494429),(775,127008761258159),(776,129205167054999),(777,127008761307311),(778,14631419994),(779,15052993570294320398402),(782,1013428126947156118),(783,127007486197935),(784,981903480452710515),(785,129207314800815),(786,9150593972441799458873),(787,8043744286519219970071),(788,284755528881373903497283764246),(789,3514711),(791,309519467786282299260091490318),(792,123159128227894),(793,1058469622188793970),(794,859166961513258265664530341919),(795,3514715),(798,240186664156269352916145717279),(800,106393220434204796455190560),(802,3514721),(803,16913121404),(805,129208187412594),(809,16912449615),(810,702645114417717281),(811,188030649950359),(812,26599578080260235488075790),(813,309521584107551004197323767858),(814,3416435),(815,3449203),(818,8523377665534265466995),(819,7140032177226189398194071995605024),(820,963870386419859479),(821,123617277192009961460531234),(823,4612231017211802386520),(824,36574286124867380446691360),(825,284755830743754298146871984154),(827,512550096525354522710328467478),(828,127008023109707),(830,3416445),(831,8671010157771131052174),(834,15033172015),(836,12987052816778924843040),(837,927847088636035118),(838,1058448728715903022),(843,1072108970650359255324858507286),(846,16644882552),(852,15705309280),(854,1008889885924794401),(855,127005338452127),(859,117570471175457090184601610),(862,1058472919313989746),(866,1058472917166080071),(870,117269494288334069109948482),(871,103367400765086945107173401),(872,9298140911124588765262),(875,7895909108658951888924),(878,7637875372410832822414),(882,1116978477548183583),(884,869298644481982494),(888,1017933926738837618),(889,8043708259925788049435),(890,129206173704365),(893,12349530255),(894,126457662865432),(898,1040418382992457758),(901,11812593815),(906,213862125977699),(912,1135012671697158205),(913,1058472919582457970),(914,9150593953747551846433),(915,67),(916,12214255663),(917,287236849089221411937397956634),(918,11806461178467179749408),(919,8671010157771131019430),(920,14942272563556993196059),(921,869290946491195534),(922,118208238706833),(923,123709890822301),(924,14020088505352482938909),(925,819738702582046743),(926,9150643533478245032050),(927,309521584070535900715809177632),(931,6863013051470286495859),(934,15436824666),(935,36574175444400187866800160),(936,27506309415048039130251290),(938,8670987648019868508330),(943,9150593984536695742522),(947,837768498281513018),(948,8486340029205837258813),(954,864793393506418749),(958,16643981391),(962,16644685944),(965,623996741945462929416034771058),(966,284753715345052498618726211606),(969,869298093518168209),(970,136354878570616),(973,136354542354552),(974,1917007),(977,8486367044206531452959),(980,1040445325658235025),(981,94905288935630121780789279),(982,427413762655321143917864083924467887513646),(983,1917158),(984,8486466127797655748697),(985,9150404801458388541468),(987,1121523314097250473),(988,13651113095329869389874),(989,9298122867041077305433),(992,12282290222),(994,8633787881006215995425),(1002,1400651923061030938),(1007,76171477279255118197964914),(1009,8043492068447883051041),(1010,1058473471284658290),(1012,869293695673106552),(1014,1135006073687965820),(1017,1040433780786192499),(1021,1292580927314640918),(1023,8117553798412569755763),(1027,11437373169657520111647),(1028,136354475917432),(1029,1884366),(1030,100616052662414),(1031,127008090284185),(1032,1884334),(1033,3383583),(1034,2629919),(1035,19647258430245742634549270),(1036,9150621011629736509529),(1037,8670987648019868377263),(1038,1117015863091658841),(1039,10551947470165694996502),(1040,113813010899089),(1041,19647110820264355939172366),(1042,3449209),(1043,4464621020978478514208),(1044,128655813328992),(1045,14497276111),(1046,14430101593),(1047,8264979067335235330075),(1048,8670983144970533838963),(1049,14497276047),(1050,15436873824),(1051,127008023134415),(1052,119311441690777),(1053,15436734662),(1054,26599578134303431016497166),(1055,8486484160886587252763),(1056,2892063),(1057,10604044318),(1058,4464580488031405129753),(1059,126453501706337),(1060,968376186748395635),(1061,86871083065374),(1062,1425515),(1063,76170997623370208167714931),(1064,102816619290738),(1065,127008761307334),(1066,27808651527870649867649046),(1067,1058466873409683663),(1068,8265069192108837552161),(1069,127008023109834),(1070,11437373169657520209951),(1071,1441214007528063008),(1072,129206509478030),(1073,837770147146154099),(1074,1058448728514674830),(1076,8670987648570161209459),(1077,1058472920589369458),(1078,86441553801713007995387935),(1079,864776897878794299),(1080,62567150450249943745183770),(1081,842269348190101534),(1082,1134973634403524720),(1083,15436562490),(1084,136354877866097),(1085,15436611648),(1086,1884267),(1087,10551947470165694996494),(1088,9150422813657874776121),(1089,7969786159699009413265),(1090,1117019716348870822),(1091,127558852591791),(1092,1139534962686836850),(1093,11437526296992653131814),(1094,11806479192865622130736),(1095,10551974489564368805902),(1096,102266998014131),(1097,2629947),(1098,1445688469694595114),(1099,309514328670813196232205615135),(1100,869296443579613326),(1101,1017928976990388338),(1102,968361891486441614),(1103,932341340871843994),(1104,581898317464849825275187888282),(1105,7969898772231695442056),(1106,15235137650),(1107,119861197004915),(1108,129204428857517),(1109,113811198918822),(1110,3383643),(1111,29319845736440270149648410),(1112,2842939),(1113,3416379),(1114,2580767),(1115,8264857495984155508782),(1116,309521584070535900715876286496),(1117,2629943),(1118,2398324453952576544793),(1119,12214255646),(1120,12654984380961251581974),(1121,16926990787607296603275286),(1122,3449175),(1123,981902930159788147),(1124,26599578080272879938953242),(1125,3383639),(1126,1687659),(1127,2547999),(1128,1040450275608486038),(1129,71032472508611137922777203),(1130,9150593984536427307062),(1131,932341891634380959),(1132,14315123807345938333762),(1133,13825720350),(1134,113262583488576),(1135,13825998912),(1136,986391133402873998),(1137,309512515282083774287235506190),(1138,932341340804694166),(1139,1058473471284396146),(1140,18136064257745605194104854),(1141,842273197286178931),(1142,3416411),(1143,123709622509772),(1144,8671010169867034353871),(1145,127008023109774),(1146,1008893188419747873),(1147,15704768542),(1148,1044962120432017583),(1149,1040432130981970062),(1150,1134992872366907451),(1151,15033172047),(1152,113262583988288),(1153,19647110820264355939139598),(1154,66196252509633430609363084),(1155,8707921672960638042284),(1156,1058442131310518414),(1157,1917102),(1158,128657894260832),(1159,1135030266030686301),(1160,123709622419609),(1161,106114953126063),(1162,3383667),(1163,3039553),(1164,14430101646),(1165,13893157039),(1166,14430101679),(1167,981863891188064346),(1168,37783211921949166198521888),(1169,3039543),(1170,13892771982),(1171,842273747646120104),(1172,1040432681274703918),(1173,106115288629401),(1174,129207784546474),(1175,87421510336535),(1176,9298275992726473170974),(1177,828762947891413043),(1178,13651153631026661179442),(1179,14430101649),(1180,1116976274834137143),(1181,19647258443765338347929626),(1182,123155906691102),(1183,127005338476689),(1184,113810192195734),(1185,986399382491603098),(1186,129207314800782),(1187,927820695659618382),(1188,309521583664748076135027572765),(1189,1040432130980995095),(1191,96216797241383),(1192,571996609764109550677863374870),(1193,9150449853955188408377),(1194,123709890977992),(1195,101167352111254),(1196,11585073225236054728730),(1197,113643639274792352479641625),(1198,1058466323049865370),(1199,113647550416927178166837304),(1200,972895730905194646),(1201,1013428127551529110),(1202,1013431426757615773),(1203,1040449725315760270),(1204,98967926169768),(1205,120407261962397),(1206,95668115750942),(1207,113813010899103),(1208,12765664862997775466522),(1209,1294366),(1210,1058472920723611823),(1211,136903627759820),(1212,1414190210337841178),(1213,13872496542762007986201),(1214,15503843435),(1216,101167352111263),(1217,129207314800838),(1218,1013430326775750810),(1219,1540340479806816278),(1220,96716463893623736394522639),(1221,138552290541665),(1222,27808651527885493341773846),(1223,1121520016703504534),(1224,16926990841650492131688462),(1225,11806479192865420607517),(1226,71032915284523648158122098),(1227,1058472920455176306),(1228,10551803340134145040406),(1230,96767761850508),(1231,1040449725517127830),(1232,12765709902292852490266),(1233,87421711753262),(1234,1139539913509396685),(1235,986376289995956366),(1236,113810192195737),(1238,9298140883638609731611),(1239,6789122479188201341073),(1241,15571149026),(1242,1589839395724034140),(1243,113810125070489),(1245,14497276114),(1247,1013430876934185105),(1248,1765467134257332295),(1250,96217939001497),(1251,37781108803955435071840278),(1253,10551929453568162258970),(1254,103367622207080622914215958),(1255,87971601784878),(1256,36573843362462369485094944),(1257,2515308503280075497729613917339700),(1258,100617193595030),(1259,15772377295),(1261,27506087995559712257204238),(1262,12654858277971051143182),(1263,12765664863547799822362),(1265,13892845727),(1266,1135026963334570077),(1267,127008761372855),(1269,1292566082363932698),(1270,37781330205429360616488985),(1271,1044962121573015718),(1274,9150512907648506642489),(1275,1819510327638032423),(1276,127008761258150),(1277,12618117929806504124441),(1278,127008090284182),(1282,127008090284191),(1283,118761685901471),(1286,127008090284215),(1288,11806479192865622130720),(1289,11806479192865622065184),(1290,113643491624268673533354039),(1291,123154966773839),(1295,1135036313881641130),(1296,129206509478086),(1297,1040432681274695830),(1298,932332544577454225),(1300,15034073184),(1301,1040451924875927757),(1303,118211392954527),(1304,127007486197961),(1305,1058472920723677391),(1306,7969714099905478385800),(1308,123616834470152191827386402),(1309,10551929453568162258958),(1310,15503843473),(1312,118208238706830),(1313,1117015867454570701),(1314,1711436585461579836),(1315,127008761307319),(1318,1117019716349272262),(1319,846818694760842776950768074774),(1320,12618090910408166268950),(1321,12618090910408166268998),(1323,65289853522526062886723734),(1324,103370795438887662946811991),(1326,15503843487),(1328,15436333086),(1329,1058470171944542378),(1330,111829918476942290041921591),(1331,11437499272096421175334),(1333,1044962121573064870),(1334,128107534688406),(1335,9298217483321558515866),(1336,8264852999535111446559),(1337,15503999119),(1339,11585046203638290464813),(1340,927847083938684992),(1341,123159128309824),(1342,123158187860032),(1343,8265123235304366096417),(1344,12617969311018801094687),(1345,7563957791726800871560),(1346,66799645508284469707153544),(1347,12952928352),(1348,123159128031262),(1349,7600896314770914394139),(1350,837756402579406875),(1351,12987070831177165439005),(1352,26296202859679909463449614),(1353,113260301656094),(1355,1116998272918880313),(1356,1687599),(1357,11812593834),(1358,810742502202261534),(1360,66497856833787026402918545),(1363,96718677800160054364004384),(1364,837765749569536142),(1365,8265069173412978876431),(1366,927825092631789585),(1367,123157785739322),(1369,837748703112208442),(1370,123159933730906),(1371,833266548525547670),(1372,106115355115578),(1373,113262583357504),(1374,15034073232),(1375,128649974784017),(1378,91819959640206),(1379,106115086909494),(1380,127005405601934),(1381,127008761053359),(1382,96768768680081),(1383,65289410557456870878118033),(1384,136355079987368),(1385,9298167939323516395550),(1387,124806650757288),(1389,10603585566),(1393,105565264421038),(1394,136347495702607),(1395,106115422871725),(1396,127558852731046),(1397,16644915320),(1398,1040432681274720431),(1399,1040437628540108969),(1400,8671010152272834715817),(1401,11437499272096421175318),(1402,8375664084311025746090),(1404,1053941280395296874),(1405,113811198836895),(1408,96768767647783),(1412,1008893188151312417),(1413,1008905284121591904),(1416,41875225666782005104206695762565955729),(1417,15705161775),(1418,8486213926217247629345),(1419,1134992875521056829),(1420,96217939026073),(1421,122408351372412926619615298),(1422,1135036313881764015),(1424,55919313131750608111542412),(1425,123315045737123898500644930),(1426,1135036313881641003),(1428,127005942538393),(1429,1324114368828653607),(1430,123314123386405015691821122),(1432,123617129618052973334986786),(1433,129207314800655),(1434,1134968685258842203),(1435,8043618185727237677083),(1436,71032915320552444975767697),(1437,833266547921461360),(1440,675606471069343827),(1441,41210449345230768672792641907717226632),(1443,6862891410292029530143),(1444,12987070831177367224352),(1445,96723363592960381469196320),(1448,98967590600816),(1449,1134992875521319005),(1450,8634085138376321482785),(1451,702645112270495777),(1452,1794095),(1454,16912449583),(1455,8043649714780571410522),(1457,11585253399457786454071),(1458,128653061382168),(1459,1916975),(1460,138553901154417),(1461,963853890657984601),(1462,108861315989601),(1463,101167351988383),(1464,12618009843414642122777),(1465,16913318012),(1466,8486484144393913065499),(1468,9150625516330956480680),(1470,1117015867252408409),(1471,123159128260666),(1472,128657893761120),(1477,981886980864598043),(1478,1687726),(1479,1013397337870090382),(1481,9150296712868308394014),(1483,8670987648569557074094),(1484,65289853522512868277403784),(1486,7600743172038122463310),(1487,8043645194137707954209),(1488,684626315714240545),(1489,11437733490063571353655),(1490,12765561280206010277919),(1491,309519768837001462063827255318),(1492,8265069192107898028065),(1493,8634085138375918829601),(1494,7121204408760111603852),(1496,126457663193152),(1497,1917134),(1498,4543710409148386094868209466605594),(1499,788216805940387870),(1500,1040449725315539089),(1501,127008761372847),(1502,13825949754),(1503,1425487),(1504,87421241901089),(1505,7121235930108675588232),(1506,26297162157928485549760526),(1507,8486511167094544711713),(1509,8265105228602035413081),(1511,126458870366255),(1512,53199119357155449502834830),(1514,7121289988699447361689),(1515,15704997946),(1518,711654510548230177),(1519,136904701304985),(1524,864777999538323489),(1525,299616249518986732075724759071),(1526,916113412467674390415538610231),(1529,128655745876015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202220c9eb0239 0x28ec14688070056 0x1c9c2e885f51396 0x1a4c09c86ee8103) (w 0x110209cc1510d66 0x26d45a4415181ca 0x11bc4e944fd88e6 0x115a293c72708e2)) (q (w 0xd641a687e50b06 0x2a9c3b6434d93fa 0x200c3c187531002 0x17b4403848488af) (w 0x844105831f0c06 0x288441c45e5808a 0x2344349c3530c37 0x25405086c300fe))) (q (q (w 0x240a3c7c7530122 0x1e3c104c1210412 0x1d4c100890b0bca 0x17961908315152e) (w 0x1c6437f80270dbd 0x1c9c3e787f70fb6 0x23141d58b70804f 0x233c08e478f8b9a)) (q (w 0x50c20447918512 0x1f3653689ee8813 0xd3400783590d79 0x21323f2c79d0fbb) (w 0x1f943d088f300ca 0xee23f2c7dd0ff2 0x219e4cb8353114e 0x6f2467c3531499)))) (q (q (q (w 0x982468c82b0892 0x1e0a481c30103aa 0x2474405494d847e 0x16424cdc81112ff) (w 0x2f7458b811f0b92 0x14422c8c8030e06 0x164407e826d0732 0x19f42e18b170e36)) (q (w 0x200c4c981b50b96 0x204c3018b4b0dc6 0x7a418a8703023e 0x204c3018b4b0b22) (w 0x6d63818315023e 0x1b0a0f4c8410d11 0x1f4c0a187b5012e 0x9b609d86c2812f))) (q (q (w 0x6d2288c8751001 0x16743e94591951a 0x25409d8ba68b87 0x166440145c9854a) (w 0x1e3c1d6888e8d13 0x25c3c182150ea6 0x1ed438187a10d86 0x2774209478f8fa6)) (q (w 0xeae05083ab075a 0x1ed616282c316a1 0x2042012c0250c19 0x1062306c90b06ae) (w 0x28c55e484187b2 0xdf43d7488f82de 0x28ea1dbc3b711e6 0x1ca40ac72d102a))))) (q (q (q (q (w 0x8e0bb80750046 0x1ce40583571765 0x5de3b68b8b13d9 0x1e424c9c65d14c9) (w 0x26ae3b68b8b04a6 0x233e5d988cf0f5d 0x1d4c54b80a1102d 0x9ac29348178f06)) (q (w 0x18fc2be84a51692 0x1734409835d104a 0x50c4e588c90bd6 0x1d4c3f08783152e) (w 0xd9c29349b19002 0x15fc2528b4904d6 0x204c412863f0afa 0x9ae08e87910b9a))) (q (q (w 0x12ba1b3c7270849 0x1c9c2b944258e4e 0x15ce39385d8895f 0x236219ac7270669) (w 0x1c9c30b45d98e4e 0x169639385a48c2f 0x1cc22d4c7270b51 0x1c9c01847318e4e)) (q (w 0x180639386008063 0xda2b0c7270ac1 0x1c9c25340378e4e 0x23663938b1a894f) (w 0x1ada4dac7271645 0x1c9c11146b78e4e 0xe4e39383928447 0x2cb2073c72701cd)))) (q (q (q (w 0x1c9c00049b98e4e 0xfbe39383ee8003 0x1ea366c7270d99 0xb245d9407b8e4e) (w 0xd5441d42c99016 0x2efc16487278fca 0x7e2393c7270f42 0x46c53841f9842a)) (q (w 0x128c356456b8ad6 0x7de0c581f68d5b 0x14f23f2c18b1205 0x6bc431440d881a) (w 0x20ee0fc87828a7b 0x1d1e10a87470499 0x1fee05087fb1395 0xe0a481c7370955))) (q (q (w 0x167437a84f5066e 0x12d426e89d50986 0x206c0eb88510432 0x194004800d0352) (w 0x202c29e8356866f 0xcde0328009066e 0x202a1c1c9110955 0x19400681a90d7a)) (q (w 0x130e00481a910c6 0x12d406a81c111b5 0x7d40998b1d05ba 0x6ec0c880850b32) (w 0xcfc428806500c2 0x86402b8215066e 0x1bec0d484c303ae 0xa640df8190810b)))))) (q (q (q (q (q (w 0x6a45548ab7043a 0x6a404288650532 0x1a5c33a895a8377 0x1dc42ce88810ede) (w 0x1fc0d486ed0d62 0xfa439787948383 0x47406a87c904ae 0xf4c4c242998122)) (q (w 0x256c4fd81db0dce 0x14ac26f87b083b7 0xba435a84ff1172 0x1ae4363825707d2) (w 0x266406a829903b6 0x1fc048881f023a 0x1c1c4ad870883b7 0x167403f81db0d56))) (q (q (w 0x181c40988cb104a 0x704008831f0c06 0x2d4055821d0442 0x87c0dd80910162) (w 0x76e0d4808510ca 0x93c57682570df9 0x17dc14c82cd055e 0x284c0a886031026)) (q (w 0xa7404881cb05d2 0x1b1c157880482a3 0x76c2ce8b9302a2 0x2ac008821f0382) (w 0x6ec04880b1016a 0x214432821d0442 0x2c34541518352 0x80410a81510017)))) (q (q (q (w 0x2a0a8c1bb016a 0x1484136400b842a 0xac400588db0383 0x8040a883b9042a) (w 0x2d405580110162 0x2e2cc80850376 0x1af404283b91015 0x6ec0d480110016)) (q (w 0x24c58c86c28017 0x16ac35b85a50e06 0x1f843b6877505c6 0xb3a042c3150e36) (w 0xc72017c2cd005e 0x2544d5409387f2 0x17ac2424151854a 0x6ee5c5876d04a6))) (q (q (w 0x1db20edc02d0bc5 0xc541428a97031a 0x272c48e807e831b 0x6344ac85fd0b6a) (w 0x2eca0c6cb8b0eda 0x1b0c25b87af11a2 0x2e2c2f5807f02a2 0xf7a136c76d04a6)) (q (w 0x3ec1e98173131e 0x13c1d884af08be 0x24408f82530a56 0x1e8207dc11d0136) (w 0x1c6c0f080fb031a 0x17ec32f86370f8e 0x2a5c4e5807f0e5a 0xc6c14f8315050a))))) (q (q (q (q (w 0x82c0b785f70c06 0x25642fe85b5023e 0x3ee5c5876d0126 0x8d4023c0470d6d) (w 0xa8c14f80fb0b56 0x47c08e831b0416 0x17f42fb85b50c06 0x1c6c3f089590126)) (q (w 0xa5207dcb8b0eda 0xba44018315050a 0x5ce3b684f701f6 0x191420885bb0949) (w 0x63630186091196 0x47425280e300f5 0x4f42df85b50c8a 0x54c35f407b812a))) (q (q (w 0xaac35a41e18d3e 0x15c58442958f4a 0x147c5e3429980c2 0x87438581ad0256) (w 0xa6609786c30532 0x2b1402d80670d29 0xcde29086a2862b 0xc560a9812f062a)) (q (w 0xc1c194800f1131 0x9445d843b180b6 0x1fc21d8c3a70762 0x74c3ce43df8342) (w 0x86c1d883df0322 0xc5402d8155025e 0x25341cd85210a56 0xc540aa81490a42)))) (q (q (q (w 0xf7e00783888763 0xf7e1ef81ad1015 0xf7c1f4cafb0ee5 0x55409783150762) (w 0x253429083e8862b 0x4bc02d821d047e 0x147c18181e08763 0xec40a986950d46)) (q (w 0xcdc05b8155062a 0x5540a983150762 0x8fc5db821c83c3 0x6b44218bc6862b) (w 0x78415b8b09062a 0x78609e80b70946 0x2cd218acadb02dd 0x1af42e783378b36))) (q (q (w 0x3c3e3807f16d6 0x244059801101aa 0x1741c48a250a96 0x14bc05b87a11216) (w 0x2d5c408816f0a46 0xc540b78523016e 0x1dfa02ec13d03c2 0x55402e890114ba)) (q (w 0x78418a816f0a5a 0x5bc29186a3027a 0x278a02ec15303c2 0x17842a440b7825e) (w 0x54c0308b8c82a7 0x2de02e812f016e 0x50435185210d29 0x1c0a0a9c0b711b6))))))) (q (q (q (q (q (q (w 0x1a7a0aac6a30282 0x147c0a981410606 0x2dc0aa852302de 0x78418186fe83c3) (w 0x554291851f02de 0x5ba05bc0b702a6 0x1e0c291852107d2 0x1740b082b282a7)) (q (w 0x226a0aac0b70946 0x28f405b41e18962 0xc5626087028567 0x55425182b30791) (w 0x1d6c0a186ec8567 0x1c240a187888763 0xfa6048828c87bf 0x14421fcc23f04a1))) (q (q (w 0x1d4a208c2df0a42 0x288c0b741ed83da 0x3941d48772895f 0x2543c844c185d2) (w 0x11cc32986d0812b 0xaac04a44c38c2a 0x9ce1398a22812b 0x137e445894f05a5)) (q (w 0x8d204ac2530129 0x224c3964235878e 0x1adc366451192b2 0x1fac2da804f0782) (w 0xb4a027c4730e3e 0x17cc2fe888b1602 0x72c3ea8a668a57 0x152e47c816e8a7b)))) (q (q (q (w 0x16ee3bb80e50eb5 0x16fe11c82370ad1 0x9f6056801704f9 0x1bb22e7c0890681) (w 0x4bc52045e1968e 0x1a2e11f839e8cbf 0x148c0b7823f0531 0x1b0c02e84a31612)) (q (w 0xc0c0b7429980ba 0x197c0318aac8d2b 0x17414c87350d0e 0x2cc4a04299825e) (w 0x1a1e45387dc8cbf 0x197c3cb8735142d 0xe6a32fc299025e 0x168432f44a18942))) (q (q (w 0x6f427f821a8cbf 0x17c36e897712ce 0x148428f87970f9e 0x3dc58846978fa6) (w 0x1aa411f86968d57 0x4bc2d08b090ad6 0x5ba2b5c65f0532 0x168414c856b0d0a)) (q (w 0xd3420b86bc8533 0x43c08581128ad7 0x2b4064810301a2 0x90c3c98021058a) (w 0x1fb2087c12f0532 0x20ca089c3070612 0x197e01d81190186 0x28d234bcb210231))))) (q (q (q (q (w 0xf403481011072 0xa62034c3290d2e 0x11b40348bd11256 0x1a614c812f0652) (w 0x1a408b803b1255 0x11b409782990652 0xc1c184819080d3 0x1a608780690203)) (q (w 0x642080c10f0201 0x40419482c3021e 0x197a08bc299025e 0x5c19d806d0916) (w 0xca414c81170d2f 0x1aaa080c12f0202 0x106c56783fd0932 0x31c5414117822a))) (q (q (w 0x2b5a08bc1171072 0x166c26380f71542 0x2fc20d83eb150a 0xb1c08b80890186) (w 0x85419482c31122 0x4bc14c85a1015a 0x1fa205fc101021e 0x45e0728253098a)) (q (w 0x2b5c08b859f098d 0x2d7c13a81130ece 0xc34183830907da 0x1a408080bf05c2) (w 0x1a6087821500aa 0x2fe00b88a700d9 0x24dc03680ff0cbd 0xbec0b680bf002e)))) (q (q (q (w 0xbec16181910d2e 0x4bc14c806902da 0x9040c84069821e 0x21c05689ae80db) (w 0x43c097806d0586 0x2c2a034c29900d2 0x1b615d8a9d026e 0x23e0478b990835)) (q (w 0x1f4405fc05f1211 0x148428e816f0f2e 0x4dc07fc7d30a46 0xa64034879300da) (w 0x1a41cd41018b42 0x2fc0b741018202 0x236c47b8523017f 0x1e4c03681010e06))) (q (q (w 0x4062d080690532 0x43e38389310cb5 0x147425685030e01 0x94c2cf8703021e) (w 0x14c2f08481019e 0xc2c17c81ef03f6 0x404170821500aa 0x1a436485a10df2)) (q (w 0x1ba42cd83108227 0x44e089810100d2 0x147c3e78af1073d 0x4dc3e9851d0fa2) (w 0x1b42cd83110736 0x168403481010226 0x1a409b839a80db 0x168403680ff0226)))))) (q (q (q (q (q (w 0x1c0c09b86e280db 0x2e40b740ff8fa6 0x148c46d86f7095a 0x1c1c12984a1021e) (w 0xbbc240851d0e02 0x15437c86ed019e 0x167c1cd80ff042a 0x1a42d0859b00a6)) (q (w 0x40629180fe8173 0x147c0b783f90f9d 0xe6c05c81370a46 0x2e62d0806901fe) (w 0xbdc194868b01fd 0x1a403682c30172 0x1a62d08299025e 0xca2036c6931055))) (q (q (w 0xb0c18380b9848e 0xa642d0806911ea 0x247455e40ff825e 0x3fe2d0806901fe) (w 0x2b4495801d0321 0x43e003841c803b 0x7401f88390196 0xa640978119015a)) (q (w 0x3fc2d0806911ea 0xfc184801c807f 0x1a447a8299025e 0x7a00ec0ff0b42) (w 0x107200fc447015a 0x2b41aa81051072 0x1a414c801d157a 0x504384401d8b42)))) (q (q (q (w 0xa6201fc7d90d4e 0x43c0684105815a 0x43e0828299025e 0x5bc089c0b70d09) (w 0xc2409783290b7e 0x1a447a80ff0322 0x1a408940ff8b42 0x13fc4a141138b42)) (q (w 0x8742798a730d0e 0x77447a81c90432 0xca40b68103033e 0x614089816f0476) (w 0x43c22380c101fe 0x23d414c801d025e 0x4142cf85a100d2 0x10741aa8abc8183))) (q (q (w 0x30406185a100d2 0x760828299003a 0x2a403089411719 0xa6400e812f113a) (w 0x116c1158934803b 0x1840318b8c80d3 0x122a059c0b31782 0x7415b814f0676)) (q (w 0x2b430e40c18166 0x12244aa8131069e 0x306059801d0182 0x5bc04681711209) (w 0x1bc03b805715c6 0x4e4477803d0872 0x30425584430262 0x30e059801d025e))))) (q (q (q (q (w 0x3fe01e827f0929 0x71c00384dd1015 0x4e449b80c3000a 0x4bc2ce84ab0886) (w 0x1e06080b3003a 0x1640b7852f10b1 0x20e401e806f00ae 0x15a400b814f025e)) (q (w 0x2cc00382b70183 0xd3c45140c3803a 0xf401d83410322 0x43e419806e820b) (w 0x32c0688089020a 0x2b400b80c304fa 0x1c15b814f0ad2 0x1e059801d025e))) (q (q (w 0x30e0978017021d 0x15a4255833b0e6d 0x2cc00e812f0186 0x1cdc00d810e8187) (w 0x30c15b81390956 0x30e059801d025e 0xdd4415862106dd 0x124c39b834f0036)) (q (w 0x4bc15b81390956 0x6e00380b3003a 0x12ac39b810d003d 0x32c0448104803f) (w 0x15a400b827d01a2 0x30c00d80ad003e 0x6e059801d025e 0x4cc0568017011d)))) (q (q (q (w 0x74097801b0262 0x110c060401b8166 0x7e00e80b30036 0x1252044c3b10ec5) (w 0x5bc5718171011a 0x10e4037807700ae 0x23bc09c803d12ca 0x4c409782b70036)) (q (w 0x1be059801d003e 0x3dc432838703f9 0x7dc122819101fe 0x640028003133a) (w 0x259401e893700de 0x4e42cc843911de 0x6c00f82b70262 0x2cc00e812f000e))) (q (q (w 0x87c0df8968800f 0xf7c3ec4019843a 0x1c1409f86a08037 0x7e18a87d2803b) (w 0x258a037c21702dd 0x17c0b7407784ae 0x141c09f849c811b 0x2eac0b08156811f)) (q (w 0x2ce251878116aa 0xc241838bad15f1 0x1c2060c12f0166 0xc1c57c82430012) (w 0x42c06480b30612 0x2be416280210182 0x2cc09783070612 0xca411f890a8013)))))))) (q (q (q (q (q (q (q (w 0xec57c82c30043 0x2cc0048793025e 0x2409780208077 0x31c5e140218166) (w 0x90401d81111106 0x1e4c01082c315f2 0x90459080b30012 0x4bc01082c315f2)) (q (w 0xec05980090f26 0x2402e86c08013 0x2455f86a08013 0x5240b086c08013) (w 0x1b843e2814d0d42 0xd7420940098012 0x8623f89b51372 0x147c3cf83030fdd))) (q (q (w 0xa2201dc7f9078a 0xec48540718bea 0x2ce129828c8077 0x1fea060cae702dd) (w 0xf64072818f075e 0x5ba061c7c90f4a 0xcd432640c78f6e 0x3de27d8b488197)) (q (w 0x12ea07fc3d102dd 0x3942e6826b104a 0xda42934105903e 0x2d2425d897b04e2) (w 0x19b405d80bd094a 0x18b446585c10c7e 0x33a05dc09916e2 0x64c36240bd9362)))) (q (q (q (w 0xc42678a528217 0x232c23983d90aaa 0x4365a4863f122a 0x43e1ec84731319) (w 0x1ef2088c2371151 0xc5c3d64113905e 0x24a098caf3022f 0x4de1748a390c02)) (q (w 0x5065be842909d1 0x21520a4c26316f1 0xf6407287e70d9a 0x31421484270142) (w 0x1f1a0a6c07f11aa 0x4c450941578e9e 0x4c630585f50b6e 0x2df2059c0a10165))) (q (q (w 0x1c0a0b6c42910f2 0x1bbc383849d104e 0x61e7800082e3 0x27020cfc0a10f19) (w 0x30c3b741bf8b52 0xba439540c38142 0x77600c8a228393 0x21b20f7c51f108d)) (q (w 0x14242e541e983d2 0x14743fe41f785d2 0xf3c28341fb9006 0x85e050854e83fb) (w 0x1f9a115c39502f5 0x9cc0ee42378976 0xba44ac41dd8356 0x9063c38757100a))))) (q (q (q (q (w 0x218a121c09109e1 0x89c3d540af815e 0x207c2e588b3033a 0x299c0d8822a844f) (w 0x13c30485f3063e 0x14443c882e505c6 0x1fac3ac8253054e 0x14bc1d484730e3e)) (q (w 0xba4288404f81ca 0x13c3ec874b0363 0x90c113404f81ca 0x1fa113c0e505d2) (w 0x8ae04880a1069a 0x20aa069c01701a5 0x20b403f424391e2 0x1d1455387a6848b))) (q (q (w 0x91e3b9875d0f4a 0xc72057c0af0869 0x2962131c6630c16 0x276c2e68377118a) (w 0x2ed2135c3d910fe 0x23542148253054e 0x9ce214819e84e3 0x89e102822702dd)) (q (w 0x21b413ec0450909 0x9042fe85b510fe 0x291a120c0e50eae 0xd4c48d427f8962) (w 0xaee41285788533 0x218a161c0b503b9 0x7c2162c1ab016a 0x2df43c781e51676)))) (q (q (q (w 0xf14162807f127e 0x288a0f2cbbf0236 0x2bc413829d016a 0x1e320f8c1ab0f4a) (w 0xf6421483791296 0x12b446681f100fe 0x1e943d082010292 0x2af451481e5171a)) (q (w 0x4520f2cb7f156a 0x5ac20d83eb0802 0x4641408406822b 0x10f4289803d0b2a) (w 0x1a8c0b581151072 0x1fc1d4846d078e 0x1b0c170886f0122 0x144413689ab0bd6))) (q (q (w 0x1d4c54b81ed02a2 0xf143be80e50236 0xf6264877d009e 0x199424c8115128d) (w 0x1fc3d384210122 0x1e4435a82e105ce 0x14443a781b1104e 0x1d144fa8253012a)) (q (w 0x46c01e87a10f4a 0x28a40f28b7f01ca 0x1484344403d956a 0x16643d3404f844e) (w 0x2ef40278227022b 0x6c4344404f807a 0x13c5de80e50ea6 0x4663be8521007a)))))) (q (q (q (q (q (w 0x1e943a281b10229 0x13c5de80e50232 0x16643e5403d807a 0xf601e8614809f) (w 0x456210882b0ebd 0x209c14e8b291101 0x4663b7876d022a 0x17c25b84ff11f5)) (q (w 0x5ba0a8c8210292 0x148c5eb81b18016 0x46601e876d0232 0x20040f2c5230d29) (w 0x1fc5be826a83e3 0x242c024886704d7 0x126351830302de 0x2df4140c373103d))) (q (q (w 0x774161809100fe 0x19e422f42c580be 0xd4c20f88ed07a6 0x21fc13580b50b96) (w 0x6da163c0e5008a 0xd8c1b088ed055a 0xb8c4b887510306 0x10942d285d905ca)) (q (w 0x11c404e893b068a 0x83c108804d08de 0xf64018878d0416 0x23cc03f8b7d04d6) (w 0xb140b7884d058e 0x1f4c38d87e10092 0x12607283a70992 0x1084214882b00fd)))) (q (q (q (w 0x1220dbc827013b 0x46401e81f103ca 0x8740e987468093 0x2ce40d5806511f6) (w 0x148c1b8816f0292 0x12601e80490f8e 0x12da0f2c2270d11 0x148c0b781490016)) (q (w 0x12408c81e503e3 0x2bb414e857a83cb 0x150c2c6824f0a66 0x181c48a867d104a) (w 0x155450986030c0a 0x1a643e5823305d2 0x5240a88599095a 0x1f243e3852302de))) (q (q (w 0xf408c804903ca 0x14c411785ae8093 0x11427b86a31046 0x9b417282e300be) (w 0x2a5c288816f0376 0x1f845c585e51002 0x13243a9876d0e36 0x466024803d074e)) (q (w 0x4543b78953104d 0x21fc023881e82a3 0x16ac2d886630ba2 0x9f4411404784a6) (w 0xb8c02382a30bd6 0x1324119809305ca 0x532023c25301ca 0xf640cf83790e2a))))) (q (q (q (q (w 0x1d5c12987d700fe 0x1a9402f88f3029b 0x1d5c1208589008e 0xe9c26487e70e3a) (w 0x544291816f0a3a 0x6ee01e80490232 0x209a0f2c1fd0c49 0x1a6c3a781fd848a)) (q (w 0x284231420f8d1e 0x204c40f88f300fe 0xc7c4118603008a 0x3940f2820f0466) (w 0xf6443841e582a2 0xa9c479807f11aa 0x9c4413420f81ca 0x17c10788f300fe))) (q (q (w 0x54407281bb03ca 0x46c08c852302de 0x7f20ddc049007a 0x1ef43a4874f054e) (w 0xf40dd87c90f8e 0x11743c841bb8092 0x1dbc2cc824083cb 0x105421681be83fb)) (q (w 0x28454080e301be 0x90c03f83d91396 0x2f5c30188131196 0xe9c2648233063e) (w 0xb4420a41bf8e1e 0xd0c03f83d90142 0x1a4402f83b911e6 0x254c291816f037e)))) (q (q (q (w 0x6ec08c81fd0e82 0x29208cc03d0092 0x7920dfc1fd054e 0x20ac125844304a6) (w 0x29412985ea83cb 0x3940df81e500fe 0x6ec024803d0232 0x17b43138af28233)) (q (w 0xc7c1b886030486 0x6fe3a487c70466 0x23cc3138ba7009d 0x5bc0df869900be) (w 0x1f1c3a482a70a46 0x6ec08c87610f92 0x5ba01ec03d0092 0x13e54c804988a6))) (q (q (w 0x21d4174872b00aa 0x200436185991006 0x1f4c3b68b8b0f8e 0x1c09d814300fe) (w 0x148442c4119807a 0x46401e811b0377 0x796290875c837f 0x19b433d829d0631)) (q (w 0x198c48a8aed0c16 0xde42a082e9049e 0x166425682df0f4e 0x23340b787a50292) (w 0xf640f285230a42 0x46401e800700fe 0x1e9a0a4c615037e 0x14842cc82df0392))))))) (q (q (q (q (q (q (w 0x1c03f81e501ca 0x6fc0a480550c2a 0xada08cc03d0232 0x52608d85690f52) (w 0xddc315805f0895 0x148c22f85f302de 0x1894050863515e6 0x1f4c1ec814900aa)) (q (w 0x9a453f85690226 0x50c03f811b0112 0x52608c803d000e 0x7c45f487a90d85) (w 0x52408c813b0236 0xcac36141bf807a 0x79609781c997d2 0x7c6011805f073d))) (q (q (w 0xbfa0fec6910d62 0x23c2cc8af31246 0x154129800700fe 0x10841a48902811f) (w 0x23c02f88710772 0x7f4072852302de 0x15405081e5020e 0x4bc08d83d9037e)) (q (w 0x4ec09a813f00fe 0x4641d3803d000e 0x7c435c408f8292 0x23c3e38b9f097e) (w 0x4bc09d81190292 0x1fa01ec11b007a 0x14743c0827300da 0x7e43a180950d66)))) (q (q (q (w 0x1d6c2dd87770ef2 0x15dc4c9406d91ba 0x67c43685eb0b96 0x1e04121808f80fe) (w 0x7e43a182530a3a 0x16ec3bb88dd00da 0xf441d406d8eb6 0x4664108568820f)) (q (w 0x60442e8b310c9d 0x198c17683790bea 0x15545f6872b0a3a 0xddc08c85990f12) (w 0x18d4291897102de 0xe9c083805504a6 0x1c03f83d911ba 0x1d6c3c3878300da))) (q (q (w 0x1c443bd87770b76 0xf6264811b007a 0x1b60b783f7086d 0x64c2b541078a5e) (w 0x78408288c316fa 0x1d4c54b8bb30456 0x1db43d087d3020e 0xf45c588010f8e)) (q (w 0x5ba083c03d00e6 0x148c036411983ba 0x526290810680db 0x230c20b81930d79) (w 0xfdc115834d1136 0x27d43a7807f1766 0x1bcc3d287970e8a 0x41c036811b0292))))) (q (q (q (q (w 0x41e01e8073007a 0xf413f84e71215 0x5443b64149820e 0xf41ab8149020e) (w 0x4141a68b7c82a3 0x1d4c54b822b04ae 0x52408388010fa6 0x5460a8803d06ae)) (q (w 0x148c0dfc61302dd 0x12c4083815103bb 0x17c2834151807a 0x7c640f8373079e) (w 0x2f5a0fcc8d5104d 0xa640b741fd82a2 0x2df44d8420f8bca 0xf43e9820f00fe))) (q (q (w 0x7f40728149020e 0x8be15383b2841f 0x8ce4158421104e 0x8bc0fc874f1701) (w 0x83c274823300fe 0x7e60a88149020e 0x1fc40b82e90d11 0x17940b7806511e6)) (q (w 0x7f40728149020e 0x2ee4292420f83f2 0x148c411816f0a3a 0x394479822f008a) (w 0x6742cc87fc8467 0x8bc1d980a10a3a 0x83c274823300fe 0x41c0a881fd03f2)))) (q (q (q (w 0x1d3c03f41518292 0x12c43de81bd03f3 0xdc43e487c706ae 0x41c0a481510e92) (w 0x52646f8107807a 0x4120a8c1071075 0x148c214816f03e2 0x8ac3bc81bd00fe)) (q (w 0x1ddc01e83570962 0x5243c187870eb6 0xa4c08381510e86 0x2162082c1070f06) (w 0x50c08d835711fe 0x41e082803d1766 0x239c4fc85cf0389 0x2d520a4c86b0962))) (q (q (w 0x1f4a0a8c7d30a3a 0xf41ab84b103ba 0x71608281070286 0x5460a1811b02a1) (w 0x1b0c011805f0c19 0x46c021812f17d2 0x17c01141f18276 0x1474306801d0d82)) (q (w 0x41c0e2815103e2 0x414021812f0276 0x1de200ec03d0236 0x7401e83570566) (w 0x743c18293020a 0xf60d58862803b 0x60432683c111b1 0x11b423383d30a8e)))))) (q (q (q (q (q (w 0xf04253410589ee 0x163c23083f503ce 0xb341de81050bb6 0x3542fb89150cfa) (w 0x284c04986030c0a 0x416174825309ee 0x25a083c8a11285 0x3545468287009e)) (q (w 0x1b0a027c01d0236 0xc7c14e82af1652 0x24408e88130c06 0x14bc0b781ab10c6) (w 0x1c2c431404f809e 0x884297816f0356 0x13e57283c5009e 0x1fc4fe835912bd))) (q (q (w 0x6b4579885d0122 0x181c0b785ed104a 0x25e18f8a990c06 0x17d44458a991655) (w 0x177c0c085470cc6 0xf4c30084250c9e 0x38406e8a8d091e 0x1c6c27b811b01aa)) (q (w 0xf1c56686a282a3 0xd644fe84dd15a2 0x5bc03f8091035a 0x54429785eb0f22) (w 0x1d4c54b80970442 0x13243be801d03da 0x13e5bf804f078a 0x25e15784530d69)))) (q (q (q (w 0x1e9421480af00fd 0x2bc04b8826815f 0x25e3d287a10356 0x17b4579809113f9) (w 0x151c1e9834a815f 0x6040bd85ef0cba 0xb8c2d585d30baa 0xc7c396822d0462)) (q (w 0x1fc21080af0c06 0x27d4129874f104e 0x2a640b780970e8a 0x1e843cc87130f4a) (w 0x2dfc27b84c9009e 0x2efa027ca290b46 0x102204bc04f0e7a 0x1d4c54b81e107a6))) (q (q (w 0x12c413c807f0852 0x25c57283c5003a 0x24ea04bc8ff009e 0x1b43d040af81aa) (w 0x7e2036c04f012e 0x1e84036874504f2 0x12c404b87a50f2e 0x72027c01d009e)) (q (w 0x1db2027c04f13ae 0x2845d3406d8a46 0x12c43098562812f 0x275c0278a7a82a3) (w 0x2c5c6404f803a 0x2e9c329417b809e 0x11741ac861c838b 0x29415381c50122))))) (q (q (q (q (w 0x14cc2c641e7809e 0x1814174867d093e 0x1d1412382df0f4e 0x2ef42cc81e70f42) (w 0x79e0bd8785009e 0x7120f8c599009d 0x71605280a1054e 0x1d144fa80970f4d)) (q (w 0x1fc5de81f1038a 0x25e0bd878503ce 0x22143c58185120d 0xccc1bf81af0d7a) (w 0x16640bdc73d0962 0x61604b801d009e 0x261a0e2c3e303c1 0x6b430186bd1196))) (q (q (w 0x2a64290816f08ae 0x7142cc87df07a6 0x12c413c807f042e 0x13c00e8097030a) (w 0x201c085841483cf 0x91c30185ed1196 0xf4c0f3874513ea 0x85c0e285990fbe)) (q (w 0x12c40c2827900fe 0x275c00e804f012e 0x744eb88df003a 0x21640a188fe809f) (w 0xa5a04bc04f0236 0x215c3ff8257002e 0x25c1c08a310916 0xadc003812f003a)))) (q (q (q (w 0x46c0278569029e 0x6bc4d28148812f 0x2d0a085c4b102f6 0x15b400781a71112) (w 0x12c44d2886b0292 0x7400b85a30216 0x15a40a782b7025e 0x3e04b804f0236)) (q (w 0xe0a00bc1c1009d 0x5c15840978912 0x4d41cd812f012e 0x13c00388310236) (w 0x744eb800f003a 0x21ac1e88b96802f 0xe6c244812f0956 0x740278135001e))) (q (q (w 0x275c46f80170962 0x5e5d9800f803a 0xf0430b843107dd 0x27dc059401d877a) (w 0x180c07085ed084a 0x2132027c31d0126 0x35422040e18c26 0xf9441b410b8396)) (q (w 0x53e181890a8293 0x5a0bdc05f06f5 0x5ba00bc00f029e 0x884295414f8a9a) (w 0x61643f88230b6a 0x222c169819703b5 0x21da0d3c5ed0bee 0x2442a641c1802e))))))))) (q (q (q (q (q (q (q (q (w 0x212403f84290f1a 0x394153818483b7 0x86a0f3c253030b 0xc7c11082070a7a) (w 0x79c02281a70c06 0x80427b87e10fe2 0x144417282e31022 0x94c3a680e5054e)) (q (w 0x17b42fb84de834f 0x79c301885e83cf 0xa9c0d38185008a 0x20440ed848704a6) (w 0x1a7441a874d01ca 0x20420c2c0170382 0x6140d3c80b0c46 0x61600b87af002e))) (q (q (w 0x22b433e853f0f55 0xba430186050bee 0x5c2cc8b7283b7 0xf3418d41f1830a) (w 0xa9c005848683f3 0x7f63d788110d3a 0x18ec07280d70905 0xdac253857312f2)) (q (w 0x17dc412857b0a66 0x180c30384bd072e 0x284449081f907e6 0xba443e81fd0e7e) (w 0x7c434e855510ee 0x35e00b81850946 0x26842c5802d071d 0x18dc33d811f05a6)))) (q (q (q (w 0x198448a85d10b6e 0x178a016c4730cc6 0xe4a019c0330552 0x26820c2c4a506ca) (w 0x22b453382d30066 0x192431f85f50b6e 0x94c26282ed05d6 0x5c43d403388e6)) (q (w 0x6206bc0d703e3 0xa6a0fcc9570352 0x6a60d481f904b2 0x5ba02bc05702dd) (w 0x18cc25941f98a1a 0x22cc167824f0de2 0x244214828083fb 0x19448c81a900fe))) (q (q (w 0x202c408874d106a 0x147c3b440658b32 0x1d3c05e41a990de 0x20d44cd807f02da) (w 0x121c06b869d0236 0x16640e080e5002e 0x70434e80650e9a 0x5c5b9801701ae)) (q (w 0x202c4eb87ae80cb 0xafa032c065002e 0x25841a040bd8a5a 0x16242d1420f9072) (w 0x2c3d7421780ca 0xf841db8340845b 0x28422e807f00ee 0x238c0ce80450122))))) (q (q (q (q (w 0x85c1168487054e 0x5bc405874d0d3a 0x35c00b811b017a 0x7f203bc0650382) (w 0x205205ec2d501aa 0x181405e807f1666 0x85c0058487154e 0x202c40887af0d3a)) (q (w 0x70403282e900ee 0x19da005c0d7002e 0x2c0f8406588e6 0x50c00b88348017) (w 0x15c43f840778016 0x1e8c36f8b150046 0x4d409f812f0236 0x147c0e440239016))) (q (q (w 0x46c03b880b0046 0x2c09d812f002e 0x8e00280748017 0x2e00b800b10f5) (w 0xc7a00bc933059d 0x2ba203bc2a30462 0x122c2c840bd835e 0x2d4c0da40d788da)) (q (w 0x161c00b413f951a 0x283408f85cb1166 0x4fc08380b501aa 0x13b427b811b01ae) (w 0x5ba00bc80305d2 0x5c02280510586 0x2a2a00bc9e709aa 0xd42028c0d5020e)))) (q (q (q (w 0x6bc47386bd0022 0xac06e8000816b 0xae10a84a88003 0x35e35484b107a1) (w 0x1ef2083c5a10d51 0x8541d9413f8b42 0xcd44fb419d93ae 0x12941ea835d0722)) (q (w 0x6d641e82370826 0x1fc01d85290282 0xf4c4ae41c18946 0x12b4169854701aa) (w 0x187c0b78563041a 0x6cc0e083810393 0x16cc462863f0166 0x204c459865d104a))) (q (q (w 0x28ec54885cb0b9a 0x94c03f80a10992 0x38401d419d833a 0x6740228945096e) (w 0x67610a850a81c3 0x2ca083c0e1020d 0x22cc32e85b30392 0x94c51d85cb0b9a)) (q (w 0x6740838b330702 0x20a2070c07f01c2 0x3840a8897d0076 0x25f44eb876a81c3) (w 0x12dc46740e181c2 0xd4c4c180e11056 0x386070814901c2 0x18fc05981b30369)))))) (q (q (q (q (q (w 0x204c41285b3118a 0x28451d89910b9a 0xb7c2bc410784a6 0x173429b88250b36) (w 0x1c4c3d080011396 0x202426481070756 0x5260708a990946 0xac0a484290f09)) (q (w 0xeaa015c07f01c2 0xac3ae87410ebe 0x1fc07082150946 0x5262d08a288057) (w 0x5220a8cb9d0f49 0x3fa015c0e10056 0x185a0daca9907ee 0x46c028860106b6))) (q (q (w 0x17320e0c7130f32 0x72608f85370576 0x19d439985f51745 0x7c6251857d157a) (w 0xd644fe8403110d 0x7040e480451592 0x19bc236847f08fa 0x10445d987a10f4e)) (q (w 0xac54c816f0b36 0x2442518809036a 0x60417841c181c2 0x1a8a00ec64f003a) (w 0x70429083c707f2 0x7060708a9902de 0x72414a833b00a1 0x1e84404811b1322)))) (q (q (q (w 0x8ec27a40519766 0x2b241ac833b110e 0x14402281f1052a 0x1e843d3866f08da) (w 0x2a640b7859b0822 0x8542a782530056 0x3842518809036a 0x29dc2c640518382)) (q (w 0x2cc4459867d05da 0xeb409089910b96 0x1c6c3f08803003a 0x20240e080510a42) (w 0x104446684a30992 0x8542a782530b36 0x10d200ec0e1036a 0x2072028c421101e))) (q (q (w 0x10840288521101e 0x6d401584a3003a 0x5240708bbd01c2 0x434563401d81c2) (w 0xecc46a874909ee 0x128c10a870d0eae 0x1f1c13988008057 0xdcc00089ca80a3)) (q (w 0x41c0cf80450e2e 0x532000c0a1074e 0x148c00080c50852 0x1fc01580510a3a) (w 0x61d384a3042a 0x200404a861b0d85 0x12dc1a9882b1716 0xde448f402b837a))))) (q (q (q (q (w 0x23cc4cf805f07a6 0x146291816f074e 0x150c3e585550f91 0x17bc2da865d103e) (w 0x29ac0c9828d0be6 0x216c27f8aef15a2 0x5bc2cd80510122 0x94c27b802b0a46)) (q (w 0x6f412584ad096e 0x132410a80011056 0x12443b84001803a 0x4543b6802b8b36) (w 0x74000876f0ec2 0xcf409140018946 0xf4c45687df1342 0x11cc5a488af0c7e))) (q (q (w 0x1d2459b859b0eb2 0x7410a83b311aa 0x29cc1b940518946 0x148c5c58b7d1396) (w 0x284251816f114a 0x136443640c580fe 0x128c1b881fb0282 0x41e521886a81c3)) (q (w 0x3142cd851501c1 0x400e807f00a2 0x6f448d88a480a3 0x146000805106a6) (w 0x1db4062c4b103b9 0x6000805117ae 0x1e9a028c2150a9d 0x130c1d487a10cde)))) (q (q (q (w 0x39425188090b36 0x38600e80010c2a 0x26ea061c4290185 0x1e943d3806907a6) (w 0x1fc2cd84c30752 0x94c07084210186 0x430a805101ca 0x6d40008bbd003a)) (q (w 0x148c54380018002 0x18343e9405182de 0x23a061c16f0a46 0x2bac07281bd04a6) (w 0x23e1b884b717ae 0x6041c683f30195 0x63c4c6835f0972 0xf640cf87fb06f2))) (q (q (w 0xe9c050813f01ca 0x2b44cf40cb84a6 0xde404a83d30d76 0x90c3de81130fae) (w 0x32c03f81bd095a 0x8041d384c904a6 0x67404784f700a2 0x455c801d0002)) (q (w 0x7406b8050803b 0x52200ec5a10002 0x28a2000c01d0002 0x167c000401d80e6) (w 0x2dc02c88d28003 0x42d085230fa6 0x1f4a028c90b02de 0x1f1c5f585a1066e))))))) (q (q (q (q (q (q (w 0x144291876d1002 0x1c03f821500aa 0x1462cf816f0002 0x106202cc5f50165) (w 0x25d425b407388f6 0x2560288613011f 0x18d422f84f9081d 0x3941ec80090282)) (q (w 0x2841b886a915d6 0x154129800700fe 0x2d7c5ea40ad842a 0x242410e81a10322) (w 0x2dc3f1823f00be 0x11aa065c12f0f7a 0x146c0e5850106ee 0x17c11289090436))) (q (q (w 0x154003807f047e 0x293a070c59b042a 0x11e433083670c56 0x2dc01f8beb17da) (w 0x46c2cd80e10e4a 0xde425c80e50142 0x80405684f707b2 0x94c003807f074e)) (q (w 0x604326821500aa 0x46c06583d906f2 0xe9c003807f0992 0x85402a82530402) (w 0x14a01fc0ad09ee 0x1774372859b0942 0x85402a811b007e 0x1db40158762807f)))) (q (q (q (w 0xae3b78761022a 0x15bc08d80cb0bb9 0x2b401f84f7095a 0x1c03f802b04a6) (w 0xe9c10a800100aa 0x167c04a80510402 0xfe54c802b8b42 0x28a4028c3f9016d)) (q (w 0xfc0b7802b0002 0x24486402b8b42 0x2654485403f909a 0x240e2817a80a7) (w 0x25f402980d7016e 0xac00082150b3e 0x224413b80d28013 0x5e443585bd04be))) (q (q (w 0x148c09e80b70d86 0x5bc452890b0186 0x4003812f042a 0x14435440538056) (w 0x400480530a2a 0x8fc56540098056 0x28a454c80b702de 0xac000800907ee)) (q (w 0xec3e840018b42 0xae00087ae8013 0x39440586230e99 0x69a01dc02b0002) (w 0x2d0403440518002 0x94c3fb84730cde 0x20d4048859b0a3e 0x854243859f0d3a))))) (q (q (q (q (w 0xa340f1812880a7 0x22cc2d9895905a6 0x172c2e682a90542 0x1c64029811d0f22) (w 0x94c100851f0fb6 0x167c34e8215090e 0x1344019864080a7 0xb42a2854307a6)) (q (w 0x13dc401887508e6 0x2443f0871b04a6 0xe9c100859b0136 0x1a743f8874d1016) (w 0xb610a84870b3e 0x22cc169859b1649 0x14c016811d0b96 0x12d43a688350222))) (q (q (w 0x14410a848704a6 0xb6000802b0076 0x20942b084cb108d 0x11bc239835d00be) (w 0x23241b985cd08e2 0x5b405089cb03d2 0x167c34e897f00fe 0x121c028874d005a)) (q (w 0x85401d880b106a 0x4408802b0002 0x17c011821c8057 0x2dc4058811047e) (w 0x20d40158001025e 0x600088770002 0xe2011c257041d 0x147c361818909a6)))) (q (q (q (w 0x62d080008057 0x126a016c3310899 0x16e2019c067158a 0x2201cc94100c6) (w 0x1bfa019c033109a 0x1c0c28f85230d2a 0xe4019403b8002 0x27433740398076)) (q (w 0x1c1c381870915a6 0x1be42cf859b019e 0x204201dc0390002 0x2df4018405195f6) (w 0x1c6c1d383a500fe 0x1f1c3e9880308e6 0x9d41c480b880a7 0x16f412b889104be))) (q (q (w 0x148c02983a50962 0x144264830302de 0xec01c821509ee 0xec019859b0b3e) (w 0xe60008a888067 0x1cca01dc0331015 0x2a4a029cabd00b6 0x540b7405f8002)) (q (w 0x5bc0d68052802b 0xec019805f1532 0x612019c0331452 0x29cc095403b8862) (w 0x5fc37f4053876a 0x148c28f832702de 0x17e00087030066 0x234a034c96f0ac5)))))) (q (q (q (q (q (w 0xe04034409580c6 0x17c2ad809480d3 0x1eec42086b8812b 0x26e4f286d70856) (w 0x27636c86cb0061 0xa342ac81b30bc5 0xbc2c7850f15e6 0xbbc39c8099059a)) (q (w 0x2b612987cb0d72 0x27405680db13bd 0x198434088ad0492 0x103431f85f30bfa) (w 0x23cc03f809b064a 0x19c5598253108e 0xe9c291851f02de 0x10cc196409b93ca))) (q (q (w 0x2a3c39c8399006a 0x191433d80fd08ea 0x17f42fb85c50c6e 0x106406d85e907ae) (w 0x1b8c40187c705de 0x1f840f686c30d46 0x166c4f2809b0eda 0x13dc1d38215012a)) (q (w 0x17c0ae816702c6 0x156c1cf40358066 0x22dc47940958fa6 0xf6441a852300fe) (w 0x166c3ec890f0832 0x1b6c12980950f7a 0x57401a87630fa6 0xd61d3803300be)))) (q (q (q (w 0x21f202fc96f02dd 0x2425b890b0c26 0xb6c01c8035806a 0x24ba01ac0350066) (w 0xa2c01b803981aa 0x133427285c70bea 0xbbc54789490c92 0x2d4c40e87f10556)) (q (w 0x1b0c35186e31006 0x19c34e871b0fc2 0x21dc0f7880b1022 0xdc52e8abc806f) (w 0x33c0b1816702ba 0x166c01a80330002 0x14540b740338b3e 0x20d40628a28806f))) (q (q (w 0xce01a80330fa6 0x25f45d940358f5e 0xce0198009006a 0xd636386cf0f95) (w 0x211204ac0f5113d 0x8fc0b7409b89c6 0x2b60e9816e813b 0x5ba05cc1d702dd)) (q (w 0x221c0b740c5835a 0x186030816e8197 0x762069c21902dd 0x87c0b740d78402) (w 0x3f60d5816e81c3 0x5ba02dc05b02dd 0x6840b7406780ce 0x45611e816e8223))))) (q (q (q (q (w 0x111208dc23902dd 0x19fc0b741218402 0x4a6112816e8247 0x5ba09eca2f02dd) (w 0x2a6c0b7413f9226 0x53640d816e8283 0x5ba0aec86502dd 0x26040b7416391ca)) (q (w 0x5b6385816e82cf 0x241a0bccaf502dd 0x22ac0b7417b8402 0x6165bc816e82ff) (w 0x234a0c7c2010ac5 0x155c0b7419d8402 0x6ae5dd816e8343 0x5ba0d6c25102dd))) (q (q (w 0x27140b741b391ae 0x6f6307816e836b 0x5ba0e0c87302dd 0x2b2c0b741c995f6) (w 0x75e109816e83a7 0x5ba0eccb1d02dd 0x102c0b741dd8c22 0x7a6217816e83c7)) (q (w 0x5ba0f6c49702dd 0x1abc0b741ef8b4e 0x7ee100896c83e3 0x5ba0fec3c302dd) (w 0x80430640a38146 0x83e164816e841b 0x5ba00cc01902dd 0x2140b7421395de)))) (q (q (q (w 0x85e2df816e810b 0x5ba10cc84902dd 0x23c0b7421b8ab6 0xfe100803e811f) (w 0x5ba061c2010185 0x187c0b7403d807a 0x79e0f3816e8403 0x1fa04ac09502dd)) (q (w 0x4530416f800e 0x87e4988a64843b 0x874019812f00a1 0x148c04740519016) (w 0x1c0048705109e 0x166c381851d0e06 0x14743378704811f 0x10a4549808f15a6))) (q (q (w 0x1be438187070e12 0x144019816f0002 0x6b2047c59b0b3e 0x52454c80b7013a) (w 0xe220a4c0510066 0x23c01980b704ae 0xce02886950d0a 0x146256844d0961)) (q (w 0x22fa019c0330291 0x601982150002 0x2019c19311d1 0x2c53040018b42) (w 0x39c0c1408f8002 0x52625a806881cf 0x1fa0d6c00110f5 0x6d42f688cb0056)))))))) (q (q (q (q (q (q (w 0xc6c06a8603061e 0x2db210ec2a70a22 0xcbc095801302b6 0x180c18f822102da) (w 0x3a40cb80848027 0x17b40f3888b15e6 0x8740d482e50026 0x94c15380010a3e)) (q (w 0x2161908067106a 0x56406a81a90a21 0x2064054889d02c6 0x1fc43a7882700fe) (w 0x20d43a68067010a 0x23c00088770642 0x26a43564085854e 0x214054c12f106a))) (q (q (w 0x1a740478149035a 0x3a60008a7a810b 0x58a042c0851015 0x1fa0a4c09101aa) (w 0x209c3a78421140e 0x26dc015415b854e 0x19b40d485f51196 0x450a89d10cea)) (q (w 0x3d40da416d854e 0x65e36180f5936e 0x1f1c0b684cb0176 0x4f403f8b7d128a) (w 0x21441a815b0fe2 0x19c0d682a710ee 0x6b404780a9011e 0x2ee0318944810b)))) (q (q (q (w 0x202c34e83210109 0x8e1f08022810b 0x23f401281490a21 0x2120a4c2a70dce) (w 0x5944e7415b8b32 0x19c4928b8e82db 0xa20d4c3211016 0x1a7c36f8b7508f6)) (q (w 0x246403f40298fee 0x5940b480290056 0x232c4a2874d012a 0x1cb430186050bda) (w 0xe9c03381a905ea 0xc8443b887b1016 0x2140ad84f70002 0x4bc0e44029811e))) (q (q (w 0xc84405808f0052 0xae2cb80298d3a 0x17ac5488b33107d 0x3541c08942810b) (w 0x1eac4ac83470e9a 0x24422485f7083a 0x2e9c03f86bf0c06 0x21417485c91422)) (q (w 0xac01480270fee 0x202c000887b04a6 0x72c531402794c2 0x200c174889701f6) (w 0xac27b80270a3e 0x20d443b8253096a 0x2984405800110f6 0x21629c8092804f))))) (q (q (q (q (w 0x21ec174851f107e 0x275c0b98b690002 0x21ec4058a61004e 0x9e43b802b0002) (w 0x11cc29c853508c1 0x58a04ac51f0fee 0x180c04885f716c6 0x56e1748a11174e)) (q (w 0x200c0ad82a5032d 0x202c034874d012a 0x21dc013883510f6 0xc8425a802b0002) (w 0x21ec0a18a60804f 0x1a60138001106a 0x4bc00089cf0211 0x1e0c0e48a788213))) (q (q (w 0x202a0b4c0010ef2 0x4bc03481690152 0xa42ce8321004e 0x1fc1db8022804f) (w 0x1b0c03289cb0122 0x14240bb80450b96 0x1d3404a80e50c5e 0x33c5b982e9034e)) (q (w 0x21dc0d688351016 0x1f1a011c0270056 0x8a013c523040a 0x3da011c0290b3a) (w 0x19614886c3054a 0x1d3404a813d01ea 0x21ec4058b730436 0xac000883510ee)))) (q (q (q (w 0xa42ce83210046 0xdb402d89a68047 0xae09789cf0572 0x202c0a180a914c1) (w 0x8c000883510f6 0xe2a011c0290b3a 0x43c3bb402981c6 0x22d43d540698ef2)) (q (w 0x284034409590da 0x26403840698dde 0xd4363862d054a 0x1b9c4d68078806b) (w 0xf6401a89b70e42 0x43c487d90f96 0x10ac314403584a6 0x1b4c4db86b3070a))) (q (q (w 0xd601a877080e3 0x28ec05982071425 0x17dc2da85b30c06 0x2e9a03cc5fd0bf6) (w 0x2172054c2a50132 0x5c2059c31b1176 0x3d638386f90852 0x3de3de81570f91)) (q (w 0x2a22087c6950045 0x4f60008023001e 0x4f206dc0db0a21 0x4f6011810f002a) (w 0xa1407a80ed111d 0x4011800f021e 0x94030803881db 0x1d3c43786e30a22)))))) (q (q (q (q (w 0x3b45148785054e 0x2dfc03f8a7b01ea 0x8c007810f050a 0x79c00940398002) (w 0x28a402d80a301aa 0x94c55e8785054e 0x2dfc03f8a7b01ea 0x8c000800f021e)) (q (w 0x1d3c2274013850a 0x4c51487850852 0x29ec01c80f707b2 0x4f4000810f00fe) (w 0x400788da8027 0x8c00a80230486 0xe0410040398026 0x87c48b8aa680b7))) (q (q (w 0x16c37b85990e12 0x1bbc46d870700fe 0x4011800f0dda 0x2ef2051c0390026) (w 0x1dca076c0230d2a 0x3d63c185210d2a 0x1ad207bc15f12d5 0x24404c812702ca)) (q (w 0x1b54288802501aa 0x2252012c2a705ce 0x21bc0f8872d0396 0x3dc3c280250a42) (w 0x49e129807f0d2a 0x54439f85990c8d 0x23044e6413d8f0a 0x4f429086c30e76)))) (q (q (q (w 0x1a543c28615139e 0x52209ec28502be 0x56c3cd815b0b32 0x21bc06d86e28293) (w 0x1e1430a80250a42 0x2012012c13d0292 0x26dc2cc87b300e6 0xa9c3e4878507b2)) (q (w 0x3d409380251272 0x8c05180ed04a6 0xe403f80130002 0x3c4b94013850a) (w 0x28a2012c0010046 0x1a54000803982aa 0x28e0118013004a 0x166420881f30a91))) (q (w 0x1e144e780f70c2a 0x5b40a3854881b7 0x54c06d86950736 0x401286950146) (w 0x4c0b7812f0046 0x27 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581242),(3,1761313),(4,15705309290),(5,136352328269855),(7,9150643533478849101855),(9,9150643508734669021230),(10,127008022716462),(11,103679292538613051739979286886237274472051872540436482546269945887),(12,833264898251276334),(13,9298167925029865488417),(14,119860592787552),(15,1008911880251375649),(16,1010262439826583786834803482646),(17,129208052826167),(19,65891069147782131935871007),(20,2150183033501095941552592843431963),(21,8265127738904060215329),(22,503637012845616319352831089184252593586186),(23,1414163272303001611),(24,156547503123621811077211596800599508926496),(25,50474866843942231130456086),(26,41875225666780493873140679437072392247),(27,1058472919917543470),(28,1008919579114856481),(29,4237620726065084971185638217811325865203277856),(30,8523233532199884972078),(31,128657893220385),(32,16711803063),(33,864778000343646241),(35,11601353006101201503134279967886823547722038141069315061047313),(36,837770146273452078),(37,7600878292668978028559),(39,86062534449152447851824828839845156601116689093091346),(40,916146661986501892092209881143),(41,127008760922271),(42,12214255649),(43,9731956782),(44,130870463116266168224366623),(45,1058472920723611694),(46,6509830169),(47,113813010767918),(48,10671480878),(50,304928560693283888381161102029654516490272),(51,113810124955694),(52,304929226118659872957430184508468146659360),(53,123155503505432),(54,12482723887),(55,792727004046802990),(56,2308388495148876867878232318450534194172133404),(57,4612095891077415190557),(59,11806425149669825126432),(60,6389268544919924868767938234286111),(61,71281879755114352782148243267682295833),(62,14698537007),(63,1753174),(64,8782565635006407006921444039057430),(65,8670960626971792859293),(66,284760363588388554500152229914),(68,8265006138415519318049),(70,113809185431598),(71,136354878406814),(73,284745856294081232413839851546),(74,2535526531840143661293822783258655),(75,8302021233648617103513),(77,36574175471421784959795225),(78,106114751537198),(82,1490998),(84,309519769648685224554079191065),(86,129204227498030),(87,46848273857044879218393120),(89,215421214094086426220741001247),(90,1121525515335164018),(91,9664471073),(92,129205167022126),(93,129207314800799),(94,127558852731063),(95,1058459723496562734),(96,106115422855214),(97,119854418624559),(98,15503515694),(99,1121523314097201198),(101,127558852591662),(102,75263491412736369298186390),(103,10604134430),(105,96768433111086),(107,102266125508655),(108,981870488190181403),(112,93469629595694),(115,247615513096422299863840210971),(116,123159128260672),(117,106115422740637),(120,117661637238967),(124,12215115830),(125,36225235698085299616916780016313040927),(126,127005875298350),(127,136354945843246),(128,1008893188418953249),(130,175867882701268329260168844433468435525355813688705056),(131,74962071826276326110314610),(132,8264979101967637135393),(133,51687297549436662562676758),(134,170161290366645055612344402610657182367776),(135,1058459724368240686),(136,127004935774254),(137,8265123232001669980187),(138,97318121644078),(139,52174531574135881825906638357912756270),(140,1040432129304018990),(141,97318390079534),(144,8670987640872774352943),(145,8671010157771130781742),(146,1135009922649309238),(148,1058459725644046382),(152,589389831027239135962893374267281216110614),(153,864778000343892001),(155,4560672553392917500976819464418758313734570015),(156,864778000075456545),(159,106114953125934),(160,11812552750),(162,1099007517198532722),(165,1008911880117420065),(166,8670987648019868377134),(167,837770146072125486),(170,105563787370529),(174,1058448727910498350),(176,10671562897),(177,932332544376094766),(179,101167351980078),(183,704545),(188,8375664084310824402990),(189,8707921672960638025775),(191,113810863341614),(192,194620672491619),(193,14905419600110310195234),(194,9150625516330956423214),(196,11437526309087280939033),(198,794823699591872109683300106262),(199,8670987648569691291695),(200,12081004712),(205,1468229558850879559),(206,71032472508611135775072303),(207,284753715345052498620269723679),(208,1121523315976249390),(209,123159195344929),(210,1040455771018895529),(213,127008761372718),(216,129207717257262),(217,932341891298746414),(219,62566375786082986071883808),(220,127006882013353),(221,8265069192108837838881),(222,127008761258030),(223,127008761307182),(224,842260001468039198),(225,127005874454574),(226,71032915284526946693070962),(227,16644907145),(228,113810192195630),(231,75263749811297729922900116),(232,711647913478316047),(233,127008761053230),(235,6752305562130656182318),(236,1135036313881763886),(237,6510963002542203947807878729392159),(238,129205166858286),(240,8671010161618616500338),(241,1058472918575620142),(242,68009715170147404221784088),(244,69823841746828046554710062),(246,1116995521522630702),(247,13892927534),(248,127005002817582),(251,710615365687965782955581202463),(252,113811735838766),(253,86869069389854),(254,8265010637067344265246),(255,1121524412870746278),(256,127007486197806),(257,6369444173129812637842476311650351),(258,37782289463144991374442527),(260,160949132097927575430135726094),(262,123709688791087),(263,113262247952430),(265,1040437628204556334),(266,1581239),(267,8264938577274283081761),(268,968376186747904046),(273,4237311745521495003114192187113910479922520098),(275,571983611118188938019704406047),(276,96722588789153246367678496),(277,8671010108833265868823),(282,18611220422133433212678941164939051042),(289,1058472921126330575),(298,11289920815357093109778),(299,1695895),(300,100617462112370),(301,102816485367922),(302,102816619053134),(304,6936818044912748806259),(305,1670871199909281824),(306,102266796662899),(311,824246703410585742),(317,102816753819818),(327,102816686727334),(328,1008923974476628057),(347,1008911880251703329),(348,1008911879848984609),(350,12885426223),(394,864777997390716961),(400,1884207),(406,262473514573395310948597170186),(415,105565264421008),(416,14228750536),(427,1058472921126355058),(444,19109802617489906538005272892369387551),(457,7707625169460437423101979533148232),(461,1277980),(462,1067473522573025395),(465,1117015867252736089),(473,15704965174),(474,15503999127),(477,37783211944481459865616416),(479,7896134288640320413774),(484,8265069192108837707809),(500,1396198901304148006),(504,224307486441571),(509,1117019716349010086),(511,124259109585010),(514,1058472916629209118),(520,1135043459364593779),(541,136903762043084),(543,119861331804371),(552,136903761952921),(554,15503999183),(562,130306826453197),(565,284753715308100463677694885914),(571,123157517303862),(579,15436529718),(581,121510733349021),(596,113261912268854),(599,1040432681274490926),(600,129208120270962),(603,15705333875),(608,4178651785109656167086524450734111),(609,1135026966690013277),(619,1040456322385240206),(629,13282160193960348811304),(634,136355079848104),(638,37783211994024354503131168),(651,1121523315976560841),(652,100616052662417),(653,138554371571884),(669,127008023109791),(676,13825671192),(677,1044962120432017454),(679,13825916982),(680,1932094823784398922),(687,614088081740830405415163560081),(690,1121520566325100658),(691,1121520564580032626),(692,1008911880251637793),(695,19109802617489906722472713629464903711),(713,96768432914478),(722,213857293451274),(724,216056316706826),(725,14315123789751604543522),(726,9334894774494520754291),(731,3547451),(734,1017933376915914866),(737,16711024736),(740,37783174906860529969782809),(745,3187043),(747,3219763),(754,614080828111832955135581224991),(755,12618009843415447429145),(758,3383607),(760,1040434328931033134),(762,3547447),(763,3383611),(764,2810171),(767,13872496542762679066649),(773,3547457),(778,14631419994),(779,1837523629186318408),(787,8043744286519219970071),(792,123159128227894),(798,240186664156269352916145717279),(802,3514721),(803,16913121404),(805,129208187412594),(810,702645114417717281),(811,188030649950359),(812,26599578080260235488075790),(814,3416435),(819,7140032177226189398194071995605024),(820,963870386419859479),(821,123617277192009961460531234),(824,36574286124867380446691360),(825,284755830743754298146871984154),(830,3416445),(834,15033172015),(835,1058472920656568463),(838,1058448728715903022),(842,15503843374),(862,1058472919313989746),(870,14315123814493904920648),(898,1040418382992457758),(912,1135012671697158205),(913,1058472919582457970),(915,118210050277488),(916,12214255663),(920,1824007879146070043),(938,8670987648019868508330),(967,8265105228602438516848),(969,869298093518168209),(974,1917007),(983,1917158),(986,869296444452053104),(988,13651113095329869389874),(992,12282290222),(998,1040449724912812182),(1006,129208120172658),(1010,8670811987840976789619),(1017,1040433780786192499),(1028,136354475917432),(1029,1884366),(1030,100616052662414),(1031,127008090284185),(1033,3383583),(1034,299607786041985620508739362830),(1039,10551947470165694996502),(1042,3449209),(1045,14497276111),(1061,86871083065374),(1065,127008761307334),(1066,27808651527870649867649046),(1068,8265069192108837552161),(1069,127008023109834),(1072,129206509478030),(1076,8670987648570161209459),(1077,1058472920589369458),(1082,1134973634403524720),(1094,11806479192865622130736),(1096,102266998014131),(1112,2842939),(1118,2398324453952576544793),(1119,12214255646),(1122,3449175),(1123,981902930159788147),(1125,3383639),(1133,13825720350),(1135,13825998912),(1136,986391133402873998),(1139,1058473471284396146),(1141,842273197286178931),(1142,3416411),(1145,127008023109774),(1159,1135030266030686301),(1171,842273747646120104),(1172,1040432681274703918),(1174,129207784546474),(1182,123155906691102),(1186,129207314800782),(1188,309521583664748076135027572765),(1192,571996609764109550677863374870),(1196,11585073225236054728730),(1209,1294366),(1211,136903627759820),(1220,96716463893623736394522639),(1221,138552290541665),(1227,1058472920455176306),(1233,87421711753262),(1241,15571149026),(1243,113810125070489),(1247,1013430876934185105),(1251,37781108803955435071840278),(1253,10551929453568162258970),(1255,87971601784878),(1259,15772377295),(1282,127008090284191),(1288,11806479192865622130720),(1289,11806479192865622065184),(1295,1135036313881641130),(1296,129206509478086),(1300,15034073184),(1301,1040451924875927757),(1305,1058472920723677391),(1309,10551929453568162258958),(1314,1711436585461579836),(1320,12618090910408166268950),(1323,65289853522526062886723734),(1326,15503843487),(1335,9298217483321558515866),(1337,15503999119),(1341,123159128309824),(1342,123158187860032),(1343,8265123235304366096417),(1347,12952928352),(1348,123159128031262),(1351,12987070831177165439005),(1356,1687599),(1365,8265069173412978876431),(1367,123157785739322),(1373,113262583357504),(1374,15034073232),(1385,9298167939323516395550),(1387,124806650757288),(1389,10603585566),(1412,1008893188151312417),(1417,15705161775),(1418,8486213926217247629345),(1444,12987070831177367224352),(1448,98967590600816),(1452,1794095),(1454,16912449583),(1458,128653061382168),(1459,1916975),(1463,101167351988383),(1464,12618009843414642122777),(1470,1117015867252408409),(1471,123159128260666),(1481,9150296712868308394014),(1488,684626315714240545),(1490,12765561280206010277919),(1491,309519768837001462063827255318),(1492,8265069192107898028065),(1497,1917134),(1502,13825949754),(1506,26297162157928485549760526),(1509,8265105228602035413081),(1511,126458870366255),(1519,136904701304985),(1529,128655745876015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2b6c012ca5d1531 0x4c0008023001e 0x4e0aa8684801f 0x17d42db82031119) (w 0x672051c2e90c16 0xbc016406380c6 0x180c04f86630bee 0x94c5088ba70146)) (q (w 0x12c407f402d85d2 0x192a017c00f0046 0x97c19c818709ea 0x63c0f085bd07ce) (w 0xbc3ee84b11532 0x3e1428023001e 0xc72017c7550e45 0x27e301867b0446))) (q (q (w 0xb3416781cd01cd 0x138447340a38bee 0x71c4d940db8326 0x224452b40e78962) (w 0x3b625883ff03c2 0x105207ac597001d 0xb841a182cd0bf2 0xa0c539812307a6)) (q (w 0xd040458265039e 0x22e27685810b0a 0x22a07bc0c509b5 0x8c14280f70b06) (w 0x22e12981cb001e 0x122a07bc2e90599 0x271c1cd808b037a 0x2ef412986470142)))) (q (q (q (w 0x22e07a802313ae 0x2f2c07fc1611579 0xb342fe8645151e 0x49e00087210736) (w 0x268c2a480a91575 0x404588db024e 0x28a40d5807f0396 0x275c5de82530c8e)) (q (w 0xf22045c0f50046 0x644514808b0056 0x146c0bd85010342 0x3c00089d7143e) (w 0x6aa045c02301ea 0x22c1bf88690242 0x203c2a4408b8046 0x5446d88df0b92))) (q (q (w 0x3d40008647177a 0x8c007843b12ee 0x48600789771532 0x35e1c080d70a09) (w 0x1e62093c05b0045 0x13c08b87e1078a 0x2564151817d01ba 0x50c03c80b3059a)) (q (w 0x1e6174825309ee 0xac05480ff0a91 0x2ef446f807911b6 0x40938a290c8e) (w 0x1fc01180f50992 0x35e06b8a9880f3 0x146c090807980f2 0x216c03c40dd81ea))))) (q (q (q (q (w 0x45e01180dd06fe 0x17242a48449101d 0x2ef446f812191b6 0x3c00080150c8e) (w 0x45c03c80f50046 0x94c174867280f3 0x3543238bbd11be 0xe8451583d308d2)) (q (w 0x403c839d08ca 0x22c25680f50046 0x35c03cc0dd06fe 0xe745158a988117) (w 0x37401180790116 0x185c335831c80f3 0x109c21183cb0a72 0x1de23980770062))) (q (q (w 0x182c03b81550111 0x11cc1ec84590c72 0x1db43b187710ec2 0x438787650eb6) (w 0x3d401184c909ee 0x1a6034878880ef 0x1f2a045c1bf0045 0x13a06bc7090ade)) (q (w 0x198c2a383dd0a72 0x189c05981310546 0x1f1c3df86f70e2e 0xba4129828500fe) (w 0x1c0c29c8262809f 0x13dc027809500a2 0x12b4129807f0992 0x13dc03480d705d2)))) (q (q (q (w 0x376256825300fe 0x37403384d701c1 0x3d4000808b09fe 0x1fc1bb80770046) (w 0xb32045c079074e 0x2b4c17484591162 0x94c23580e50dde 0x2b4c2a8411787b2)) (q (w 0x12b402883790cc2 0xf6408b81cb0a06 0x94c27b8a7f0036 0x4ac00881228037) (w 0x22c097801b00ce 0x3d4000837700ee 0x1fc01183a700f2 0x38c1e5832c8023))) (q (q (w 0x6e1d380a110aa 0x108c00d805f0dd9 0x132427b8031084e 0x1db43b2870f074e) (w 0x3d43b8876308e6 0x25dc03f876107b2 0x222045c00f0046 0x1dc04580898212)) (q (w 0x25dc03f83a70002 0x16dc07b408b801e 0x1441bc86630dde 0x35c06e8a7f07b2) (w 0x72c045825300be 0x442808505095a 0x13dc000897700fe 0x146c03c8023001e)))))) (q (q (q (q (q (w 0x212008c3a701ea 0x130c26080fb01ca 0x28a432388df11b6 0x2dfc27b80010c2a) (w 0x10ec502405181ea 0x15244d1839a810b 0xf64045c0a900e6 0x1854129808500fe)) (q (w 0x2dfc028864711be 0x1e4011800f0002 0x236a042c01101ea 0x28a446f814302aa) (w 0x460008011010a 0xfc2042c85b0045 0x1f2c38b804f026e 0x1a9a027c7c70f7e))) (q (q (w 0x1c7c3f58803008e 0x644133804f012a 0x1fc06e80690342 0x13dc000893d010a) (w 0x3c2ba80230992 0x2abc129837d074e 0x3d403c80110252 0x11c1be805e808f)) (q (w 0x26dc0a540478022 0x4a402385690572 0x191a008c0110002 0x29ec30a83d90116) (w 0x144129801500fe 0x3d4011800116fe 0x14600088de808f 0x144514814311b5)))) (q (q (q (w 0x4402380398072 0x1c0a008c0790002 0x1e0c40187c7040a 0x3d4000806d0a46) (w 0xa8c051809e80a3 0x108c0168427053e 0x11cc17482530062 0xb429d807e805b)) (q (w 0x1f843c188030f8e 0x14403685230e36 0x132427b80010d0a 0xb61d380f50046) (w 0x400fc523003d 0x4e000802d0026 0x1e4008802d9532 0x25dc1be80848023))) (q (q (w 0x1cc0384051801e 0x14403f806907b2 0x1e243bb825308e6 0xa14000875b0ef2) (w 0x6a02fc12701ea 0xc403b84270846 0x25dc376807f07b2 0x11cc08d81290366)) (q (w 0x1d8c3b88761155e 0x13dc38787650eda 0x3d400780230992 0x49c00880ad074e) (w 0xd4c51089768037 0x215421386cc80d3 0x3940cf80a10ba6 0x35c38483d90302))))) (q (q (q (q (w 0x1c612987eb0f96 0x254059829f009d 0x13e174807f04a6 0x1c402780bf1095) (w 0x17c03f80110992 0x1441d3801b09ee 0x1c601180f5024e 0x1c43ec804f0df1)) (q (w 0x3d401184c909ee 0x14400d805f024e 0x17b41f48162809f 0x284c049860301aa) (w 0x38417482210326 0x13c03380350366 0x6c129805100fe 0x3d4056812700be))) (q (q (w 0x415e401b8022 0x6c03e8012806b 0x29ec00a81208037 0x6c5bf898b1532) (w 0x4011800f01ea 0x1a0c0108a44802b 0x1c4c09881370c5a 0xa7c05085210f32)) (q (w 0x8612982e90166 0x1f843d082350209 0xa7c15180210e36 0xba412984f70166) (w 0x8407f88da8043 0x1fc05481df0a92 0x29ec514898b002a 0x4400d84c916fe)))) (q (q (q (w 0x2a64000802301ea 0xb402340158036 0x80200ac01b002a 0x6e0118381006a) (w 0x6c0a1806315b5 0x1a14011801500b6 0x3a400dc02300b6 0x50c01588da8043)) (q (w 0x40108a291532 0x16200dc01b002a 0x2e9403786390326 0x15a410b86ef011a) (w 0x1ddc0e4847307b2 0x43ad87790f12 0x540b7812f01ea 0x8600880ad0036))) (q (q (w 0x164a015c0010111 0x2b42b48217011a 0xcc037402d82aa 0x1be404680a10226) (w 0x5bc0008569042e 0xba40f8802b015a 0xac129802d0fb2 0x8c00080ad0042)) (q (w 0x6c00a801101ea 0xe2008c01b0026 0x167400880150002 0x148c0874011801e) (w 0xd401b40138eda 0x2d7200ac0230022 0x4c01b8015004e 0x1c14007859713ae))))))) (q (q (q (q (q (q (w 0x4e011801109ee 0xdfc496810b14dd 0x540de8340802b 0x12c40e2864705d2) (w 0x8ac0098bbd14f6 0x3c2cb84f70e0a 0x414280230022 0x191c0fb881e802b)) (q (w 0x29ec00a801d0c2a 0x8ac00785970002 0x13dc3828013177a 0x4c54c80230022) (w 0x3b40ac86e28027 0xf9c21f824f00e6 0x7842de83d304ae 0x148c40187c700ca))) (q (q (w 0x1f74342806d057a 0x165c00089d7006e 0xa14011800f0962 0x2dfc00ac0130022) (w 0x884057812c8037 0x7c40e983b50396 0x29ec32382e900c2 0x12c42cb80010036)) (q (w 0x4c0088023001e 0x167400a8a99002a 0x146c0bd4013801e 0x97c1f3818b067a) (w 0x275c01b81e10b7a 0x216200ac4b10b2e 0x44003801514fa 0x4c00082850046)))) (q (q (q (w 0x50c514401b801e 0x5427b87050036 0x8c0078011000e 0x12c40298013050a) (w 0x4c09780110046 0x2a003c00f0b3a 0x1c3d7400f8b3a 0x3e000800e8023)) (q (w 0x2d9c00386951765 0x2e82003c011000e 0x53a008c12f139e 0x1c04780f90162) (w 0x5600384868027 0x4c000800b019d 0x7e40eb817e8027 0x4c07c80b10f82))) (q (q (w 0x1c07c4013800e 0x2e4c05584ae8037 0x1bbc37c81b7053a 0x1c37587030e0e) (w 0x7600980010016 0x19c00d80b10231 0x104009c013003a 0x11da00ac015003b)) (q (w 0x165c0094021811a 0xecc01089448047 0x14e40ed8a128043 0x1d24011875908e6) (w 0x1d4c3a586eb0042 0x1c00087430e82 0x10400d80130082 0xdc1d940138026))))) (q (q (q (q (w 0x7400380150026 0x56030880c8027 0x1c00981a300a9 0x1c45f800f0027) (w 0x1a543d780130362 0x3a009c321001f 0x2c381800f8a46 0x3c3a9401d8002)) (q (w 0x2974009400f800e 0x1040074013803a 0x2c544400f8026 0x165c009c00f0002) (w 0x3c003854e803b 0x8e00780e88043 0x3540c68049077d 0x1fc01e8091023a))) (q (q (w 0x8a430188130432 0x89c30a82e90a42 0x3c4058bbd11b6 0x1e8400b80bc804f) (w 0x2f7c3c74017801e 0x89c30a8027002e 0x2ef446d8a291016 0x4c01080230c8e)) (q (w 0x18c2009c01d001e 0x202a00bc00f000e 0x4c00b85a3016a 0x2a640078001003a) (w 0x4e0078bb3001e 0x3c00b87f31015 0x1c25440178026 0x3c405401d801e)))) (q (q (q (w 0x8e03081188043 0x59c14d82590031 0x4c3e080b100c2 0x8a009c017003a) (w 0x2a6400940178162 0x4e0078a29001e 0x236a00ac15f0029 0x76000800b001e)) (q (w 0x8400e80170035 0x3c54c80130b3a 0x5e09785188027 0x1c0098055003a) (w 0x42908ba88037 0x9e00d8013001e 0x5432a80a70045 0x6c0138a990386))) (q (q (w 0x154007801d0042 0x2d9a00ac0070026 0x1fcc0d7800d0d7a 0x5c0088ba104de) (w 0x543c187030042 0x15409780010016 0x170a005c0070026 0x3c00581bb062a)) (q (w 0x2c2ce80010026 0xae41608b6e801f 0x1540978001002e 0x2c007859d000e) (w 0x1e16580018026 0x2005c8eb0001 0xbdc000400f84b6 0x4e17e80008023)))))) (q (q (q (q (q (w 0x200ac1d50001 0x3bc00040178172 0x7616b80008037 0x2010c2fb0001) (w 0xb74000402385b2 0xae1828000804f 0x2016c00704a9 0x159c00040338602)) (q (w 0xde0a68000806b 0x201cc15d0001 0x249c000403d84f6 0x11e0bc80008083) (w 0x2024c0eb0001 0x1a34000404f84c2 0x14e060800080a3 0x202ac25d0001))) (q (q (w 0x16b40004059851e 0x17e0e0800080b7 0x2030c1d90001 0x3c4000406383fe) (w 0x19e0ee800080cb 0x2036c1e30001 0x7b4000406f83d2 0x1ce092800080e3)) (q (w 0x203bc5f10001 0x238400040798106 0x1e003808080fb 0x2040c7e50001) (w 0x83c00040838e4e 0x7bc00b87ae8003 0xf406440859016 0x50201ec01700ce)))) (q (q (q (w 0xcfc189408983ea 0x47c4e5804a8117 0xc00280388097 0x32408a81388007) (w 0x40c019804715ae 0x102002c12f0026 0x212009c1150236 0xe65d980338d2a)) (q (w 0x5c01c404180a2 0x9a005c00b00a3 0x2013c0510112 0x9c0c8811102fe) (w 0x1440058041001e 0xcc000400b810a 0x16c0dc824c801f 0x3403681410b36))) (q (q (w 0x21402880c501c2 0x32c0dc84f4804f 0x10603380c50f9a 0x7d40458011027d) (w 0x18fc3338a2880b7 0x16840fe804b1026 0x1fc02d804f067e 0x38400680270082)) (q (w 0x6c0a0806d018a 0x14400580d5010a 0x4456b40278066 0xcfc027401180a6) (w 0x237a015c59b0056 0x842a788db102a 0x19743dc404185c2 0x47c2e586150822))))) (q (q (q (q (w 0x104011824f11b6 0x1c4343807f0056 0x3cc0a080e1008a 0xcc013806d018a) (w 0x14400580d5010a 0xc01e40278072 0x27413b85a11612 0x11c00883290046)) (q (w 0x84c029806115ae 0x4609780850b36 0xc19f8005009d 0xdc0a0806d00ce) (w 0xe00880850036 0x17c1cd813511bd 0x2c00880030266 0x2ecc019802700a2))) (q (q (w 0x24a2001c00f0066 0x3f40c283fb034a 0x5fc0d88abc800b 0x5c069806f0026) (w 0xc00280fd096e 0x1e7402a400b810a 0xc002800b0962 0x6fc5d94003810a)) (q (w 0x1600b84b7010a 0x93419f81f5009d 0x15c00680c70b3e 0x1406280e101a6) (w 0x2002c0850006 0x1400740018d2a 0x34031854a800b 0xc02c82b50032)))) (q (q (q (w 0x1dc042800501fa 0x60428001010a 0xec5a440038642 0x18fc2e5867d08e6) (w 0x2d9c00040059026 0x3654c80008017 0x2007c5230bc9 0x4e2cd8011857a)) (q (w 0x165c006800f0001 0x2007c01312e6 0x2d7400040138a46 0x21540148458802f) (w 0x170c00cc4730846 0xf645288bc506be 0x23b446289d70f8e 0x28451d85cb0b9a))) (q (q (w 0x1e0c2f2806900fe 0x427b85230fc2 0x45b38017074e 0x1054465809e8037) (w 0x108c2d5819b05e6 0xc4151829f084e 0x1f4c30c84730c7a 0x37c2ce85a50b52)) (q (w 0x1c6c3f08001009a 0x8e3e383d90142 0x11b423989bf0fa5 0x1f1c1ec802310aa) (w 0x114403f80a113ae 0x179443086c311e6 0x82c3c181d1117a 0x427b85230422)))))))) (q (q (q (q (q (q (w 0x11400b83a70992 0xc007800d0036 0x60a00dc00116ce 0x47c15482a10e62) (w 0xeec002867103d6 0x28cc3e3847309fa 0x90c41587d30842 0x200438d87e109ee)) (q (w 0x1f1c0028a868047 0x8c03f8a3b13ae 0x148c3f0880110ea 0x5c00084f70b3e) (w 0x432002c00116ce 0x1f4c479807f16fa 0x20044eb87c70b42 0x13dc2cf85230e36))) (q (q (w 0x11400b83a70002 0x3c006801b000a 0x25cc0008b670006 0x28cc4634005814a) (w 0xc840028b67001a 0x1400680650002 0x3e00f8000800b 0x21c2af4017800a)) (q (w 0x1e4c3da8b510652 0x20402e80b70d86 0x84291803f0fa6 0x5c10a859f0202) (w 0x5e002812f0002 0x148c3c1813b03c9 0x5c002800d0002 0x419080170b42)))) (q (q (q (w 0x2974190400592e6 0x1600280011532 0x152004c5290011 0x5e00080050a5e) (w 0x122403c886b0955 0x141ab812f0086 0x7e2968b148037 0x1f72010c5230105)) (q (w 0x36c2bf4023800a 0x232c2fa866d0516 0x25441a18b710c5a 0x192a013c42b0962) (w 0xd400a819109de 0x56258802f0962 0x4b42de801d005d 0x12c453983b500fa))) (q (q (w 0x66404d401d800a 0x1d0c3c1877f0f0e 0x265c5b340298d66 0xae002800d0002) (w 0x2622017cb590001 0xa9403d82090c12 0x1f8438d82910f8e 0x1ca429180c30d86)) (q (w 0x420283570022 0x154015802f0cd2 0x2d9c002800d074e 0x2fca015c0030002) (w 0xac15b80010036 0x1540b780010052 0x1674002800d074e 0x2d92014c02b056e))))) (q (q (q (q (w 0x4ec15b80010036 0x400f802b0052 0x40fd80290056 0xc0068a5d000a) (w 0x7e03586b48037 0xd0c0138aab0cb1 0x101400089510556 0x7c31880050962)) (q (w 0x1fc33483a31012 0x142cf87dd0b42 0x6a00fc01b042a 0x7c40540278b3e) (w 0xa62d0801a803f 0x7e000801f1625 0xae00284b108a9 0x7c017c00116ce))) (q (q (w 0x84000401f8006 0x940004021800a 0x2ec4054025803e 0x175c3284031803e) (w 0x15741b084eb005a 0x25241ed8289032a 0x2dc415581890bfe 0x232c41280990bce)) (q (w 0x1b7c3fb87c30bea 0x18fc32186bf0fea 0x129429685230c92 0x945e78031121e) (w 0x842cd807f0746 0x7c0248001004e 0x4004801b000a 0x85400f80f90052)))) (q (q (q (w 0xac19040098036 0x401f800d0002 0x2600d85a10012 0x3200dc48d00f1) (w 0x154c0a2401f93ae 0x108c00c839307a6 0x19f431f8b49084e 0x13dc2e5881311da)) (q (w 0x195c2b2401988e6 0xa741a08853019a 0x18f4430816b0c5a 0x8440e880d9000e) (w 0x28ec4e580450416 0x1f1c40187e10032 0x2400080a10a46 0x145c1d3807f080a))) (q (q (w 0x12c42cb8023002a 0x165c0028073000a 0x1400082bd0186 0x1e0008321003e) (w 0x4400985e50019 0x1420280070002 0x1e00b80010642 0x6c04b400d801e)) (q (w 0x10c004800d025e 0x41068005000e 0x1e0058005001a 0x1c52e80230039) (w 0x6001800116ce 0x5d4068832300e9 0x400280e70012 0x8c08383b514e6)))))) (w 0x400284b10b3e 0xbc5d98abd1016 0x85a10006 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h67 h95 h120 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R Z4163 u120 120),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1129,(R u98 Z2152 98),Z3613⟩,⟨(R u1 Z423 1),(R u82 Z1334 82),Z2345,Z3878⟩,⟨Z702,Z1534,(R (R Z2747 u119 119) u125 125),Z3976⟩,⟨(R u18 (R u1 Z840 1) 18),Z1892,(R u128 Z3108 128),Z4074⟩⟩,⟨⟨Z184,Z1182,Z2223,Z3670⟩,⟨Z531,Z1398,Z2380,Z3913⟩,⟨(R (R Z749 u31 31) u47 47),(R u128 Z1645 128),(R u63 (R u55 Z2814 55) 63),Z4017⟩,⟨Z950,(R u98 Z1948 98),(R u128 (R u127 Z3300 127) 128),(R Z4110 u120 120)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1222,Z2255,Z3759⟩,⟨Z606,Z1430,(R u98 (R u82 Z2577 82) 98),Z3935⟩,⟨Z786,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2933 u59 59) u61 61),Z4034⟩,⟨(R u82 Z1008 82),(R u40 Z2016 40),Z3439,Z4126⟩⟩,⟨⟨(R u67 Z343 67),(R (R Z1285 u73 73) u81 81),Z2307,Z3840⟩,⟨Z632,Z1500,Z2647,Z3956⟩,⟨Z808,(R u34 Z1802 34),Z2990,Z4055⟩,⟨(R u18 Z1077 18),Z2093,Z3509,(R Z4145 u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u55 Z1136 55),(R u98 Z2161 98),Z3618⟩,⟨Z498,(R (R Z1364 u31 31) u59 59),Z2359,Z3896⟩,⟨Z711,Z1540,Z2753,Z3980⟩,⟨(R u82 Z909 82),Z1905,Z3177,Z4078⟩⟩,⟨⟨(R u1 Z200 1),Z1191,Z2229,Z3719⟩,⟨Z545,Z1403,(R u128 Z2480 128),Z3918⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1653 u95 95),(R u63 (R u55 Z2821 55) 63),Z4022⟩,⟨(R u67 Z960 67),(R u55 (R u40 Z1961 40) 55),Z3319,Z4114⟩⟩,⟨⟨Z308,(R Z1232 u120 120),Z2259,Z3764⟩,⟨Z612,Z1442,Z2594,Z3940⟩,⟨Z790,Z1778,Z2958,Z4040⟩,⟨Z1021,(R u40 Z2021 40),Z3460,Z4131⟩⟩,⟨⟨Z380,(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3849⟩,⟨Z638,Z1504,Z2665,Z3963⟩,⟨Z812,(R u40 (R u34 Z1812 34) 40),Z2997,Z4059⟩,⟨(R u18 Z1089 18),(R (R Z2114 u73 73) u97 97),Z3555,Z4150⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u55 Z1148 55),(R (R Z2193 u47 47) u59 59),Z3635⟩,⟨Z512,Z1381,Z2367,Z3902⟩,⟨Z718,Z1551,Z2776,Z3987⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u40 (R u34 Z1916 34) 40),(R (R Z3201 u61 61) u64 64),(R Z4095 u120 120)⟩⟩,⟨⟨(R u1 Z212 1),Z1200,Z2235,Z3733⟩,⟨(R u67 Z555 67),Z1421,Z2525,Z3924⟩,⟨Z778,(R u34 (R u1 Z1669 1) 34),(R u55 Z2829 55),Z4026⟩,⟨(R u18 Z971 18),(R u55 Z1974 55),Z3328,Z4118⟩⟩,⟨⟨Z320,Z1239,Z2269,Z3794⟩,⟨Z616,(R (R Z1471 u31 31) u61 61),(R u55 Z2607 55),Z3945⟩,⟨Z794,(R u67 Z1782 67),(R (R Z2964 u123 123) u125 125),Z4045⟩,⟨Z1051,(R u40 Z2034 40),Z3467,Z4136⟩⟩,⟨⟨(R Z402 u104 104),(R u18 Z1308 18),Z2331,Z3860⟩,⟨Z660,Z1513,Z2683,Z3967⟩,⟨Z818,(R u98 Z1839 98),Z3015,Z4064⟩,⟨(R u82 Z1108 82),(R u34 Z2125 34),Z3575,(R Z4154 u120 120)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3644⟩,⟨Z522,(R (R Z1392 u95 95) u123 123),Z2374,Z3908⟩,⟨Z723,(R (R Z1628 u31 31) u64 64),(R Z2801 u120 120),Z4005⟩,⟨Z935,(R u34 Z1924 34),(R u128 (R u127 Z3293 127) 128),Z4106⟩⟩,⟨⟨Z262,Z1211,Z2250,Z3741⟩,⟨Z572,Z1426,(R u34 (R u18 Z2551 18) 34),Z3930⟩,⟨Z782,(R u98 Z1736 98),(R u55 (R u40 Z2869 40) 55),(R Z4030 u120 120)⟩,⟨(R u82 Z997 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3341,Z4122⟩⟩,⟨⟨(R u67 Z333 67),Z1265,(R (R Z2297 u47 47) u61 61),Z3823⟩,⟨Z622,(R (R Z1495 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3951⟩,⟨Z804,(R u67 Z1792 67),Z2972,Z4049⟩,⟨(R (R Z1070 u69 69) u81 81),Z2076,Z3495,Z4140⟩⟩,⟨⟨(R u1 Z408 1),(R u82 Z1323 82),Z2337,Z3868⟩,⟨Z671,Z1528,(R u55 Z2712 55),Z3972⟩,⟨Z828,Z1875,(R (R Z3092 u59 59) u64 64),Z4070⟩,⟨(R u82 Z1115 82),(R u34 Z2137 34),Z3591,(R Z4158 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z4164 u120 120),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1130,(R u98 Z2154 98),Z3614⟩,⟨Z460,Z1337,Z2351,Z3879⟩,⟨Z703,Z1535,(R (R Z2748 u119 119) u125 125),(R Z3977 u120 120)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1900 u69 69) u97 97),(R u128 Z3114 128),(R Z4075 u120 120)⟩⟩,⟨⟨Z185,Z1184,Z2224,Z3691⟩,⟨(R Z534 u3 3),Z1399,Z2435,(R Z3914 u120 120)⟩,⟨(R Z771 u95 95),(R u128 Z1650 128),(R u63 (R u55 Z2815 55) 63),Z4018⟩,⟨(R u67 Z951 67),(R u98 Z1950 98),(R u128 (R Z3316 u120 120) 128),Z4111⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1225,Z2256,Z3760⟩,⟨Z607,Z1432,(R u98 (R u82 Z2583 82) 98),(R Z3936 u120 120)⟩,⟨Z787,Z1746,(R (R Z2934 u59 59) u61 61),Z4035⟩,⟨(R u82 Z1009 82),(R u40 Z2017 40),Z3452,Z4127⟩⟩,⟨⟨(R u67 Z344 67),(R (R Z1286 u73 73) u81 81),Z2320,Z3841⟩,⟨Z633,Z1501,Z2652,(R Z3957 u120 120)⟩,⟨Z809,(R u34 Z1803 34),Z2991,Z4056⟩,⟨(R u18 Z1081 18),Z2096,Z3521,(R Z4146 u120 120)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u55 Z1139 55),Z2166,Z3619⟩,⟨Z504,(R (R Z1366 u31 31) u59 59),Z2362,Z3897⟩,⟨Z714,Z1541,Z2755,Z3981⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1906 34) 40),(R (R Z3198 u61 61) u64 64),Z4079⟩⟩,⟨⟨(R u1 Z205 1),Z1192,Z2230,Z3722⟩,⟨(R u67 Z546 67),Z1404,(R (R Z2483 u104 104) u111 111),Z3919⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2823 55) 63),Z4023⟩,⟨Z961,(R u55 (R u40 Z1964 40) 55),Z3321,Z4115⟩⟩,⟨⟨Z309,(R Z1233 u120 120),Z2262,Z3765⟩,⟨Z613,Z1447,(R u55 Z2600 55),Z3941⟩,⟨Z791,(R u67 Z1779 67),(R (R Z2959 u123 123) u125 125),Z4041⟩,⟨Z1023,(R u40 Z2025 40),Z3462,Z4132⟩⟩,⟨⟨Z396,(R u18 Z1297 18),(R (R Z2328 u111 111) u125 125),Z3854⟩,⟨Z647,Z1507,Z2670,Z3964⟩,⟨Z814,(R u34 Z1813 34),Z2998,Z4060⟩,⟨(R u18 Z1094 18),(R (R Z2115 u73 73) u97 97),Z3560,Z4151⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1156,(R (R Z2195 u47 47) u59 59),Z3637⟩,⟨Z515,(R Z1388 u95 95),Z2368,Z3903⟩,⟨Z719,Z1552,Z2787,Z3993⟩,⟨Z917,(R u40 (R u34 Z1917 34) 40),(R u128 Z3217 128),Z4103⟩⟩,⟨⟨(R u1 Z213 1),Z1202,Z2241,Z3735⟩,⟨(R u67 Z556 67),Z1423,(R (R Z2537 u81 81) u97 97),Z3925⟩,⟨Z779,(R u34 Z1719 34),(R u55 Z2860 55),Z4027⟩,⟨(R u18 Z972 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3333,Z4119⟩⟩,⟨⟨(R Z323 u3 3),Z1248,Z2270,Z3813⟩,⟨Z617,(R (R Z1473 u31 31) u61 61),(R u55 Z2613 55),Z3946⟩,⟨Z795,Z1789,Z2965,(R Z4046 u120 120)⟩,⟨Z1053,Z2064,Z3488,(R Z4137 u120 120)⟩⟩,⟨⟨(R Z403 u104 104),(R u82 Z1316 82),Z2332,Z3861⟩,⟨(R (R Z666 u69 69) u73 73),Z1515,(R Z2694 u120 120),Z3969⟩,⟨Z819,(R u98 Z1841 98),Z3017,Z4067⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),Z3578,Z4155⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R (R Z1179 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3649⟩,⟨Z524,(R (R Z1393 u95 95) u123 123),Z2375,Z3909⟩,⟨Z724,(R (R Z1629 u31 31) u64 64),(R Z2805 u120 120),(R Z4009 u120 120)⟩,⟨(R Z940 u3 3),(R u98 Z1936 98),(R u128 (R u127 Z3294 127) 128),Z4107⟩⟩,⟨⟨Z287,Z1213,Z2252,Z3745⟩,⟨Z588,Z1427,(R u34 (R u18 Z2557 18) 34),Z3931⟩,⟨Z783,(R u98 Z1737 98),Z2872,Z4031⟩,⟨(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),Z3385,Z4123⟩⟩,⟨⟨Z334,Z1268,(R (R Z2299 u47 47) u61 61),Z3833⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3952⟩,⟨Z805,Z1799,Z2977,Z4050⟩,⟨(R (R Z1072 u69 69) u81 81),Z2077,Z3496,Z4141⟩⟩,⟨⟨(R u1 Z411 1),(R u82 Z1325 82),Z2339,Z3873⟩,⟨Z694,Z1529,Z2732,Z3973⟩,⟨(R u18 (R u1 Z833 1) 18),Z1880,(R (R Z3093 u59 59) u64 64),Z4071⟩,⟨(R u82 Z1120 82),(R u98 Z2145 98),Z3593,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4167,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,(R u55 Z1133 55),(R u98 Z2157 98),Z3615⟩,⟨Z471,Z1341,Z2356,Z3881⟩,⟨Z706,Z1536,(R (R Z2750 u119 119) u125 125),Z3978⟩,⟨(R u82 Z906 82),(R (R Z1903 u69 69) u97 97),(R u128 Z3115 128),Z4076⟩⟩,⟨⟨(R Z193 u66 66),Z1187,Z2226,Z3716⟩,⟨(R u67 Z543 67),Z1400,(R (R Z2458 u47 47) u64 64),Z3916⟩,⟨(R Z772 u111 111),(R u128 Z1651 128),(R u63 (R u55 Z2817 55) 63),Z4019⟩,⟨Z952,(R Z1955 u104 104),Z3317,Z4112⟩⟩,⟨⟨Z300,(R Z1230 u120 120),Z2257,Z3762⟩,⟨Z609,Z1437,(R u98 (R u82 Z2586 82) 98),Z3938⟩,⟨Z788,(R Z1769 u3 3),(R (R Z2935 u59 59) u61 61),Z4038⟩,⟨(R u82 Z1011 82),(R u40 Z2019 40),Z3456,Z4128⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1287 u73 73) u81 81),(R (R Z2323 u111 111) u125 125),Z3847⟩,⟨Z634,Z1502,Z2656,Z3959⟩,⟨Z810,(R u40 (R u34 Z1810 34) 40),Z2994,Z4057⟩,⟨(R u18 Z1082 18),Z2102,Z3525,Z4147⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R u55 Z1142 55),Z2170,Z3620⟩,⟨(R (R Z509 u66 66) u73 73),(R (R Z1367 u31 31) u59 59),Z2364,Z3900⟩,⟨Z715,Z1542,Z2767,Z3983⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),(R (R Z3199 u61 61) u64 64),Z4081⟩⟩,⟨⟨(R u1 Z206 1),Z1197,Z2231,Z3724⟩,⟨(R u67 Z547 67),Z1412,Z2488,Z3922⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2824 55) 63),Z4024⟩,⟨(R u67 Z962 67),(R u55 (R u40 Z1968 40) 55),Z3325,Z4116⟩⟩,⟨⟨Z314,(R Z1234 u120 120),Z2265,Z3773⟩,⟨Z614,(R (R Z1469 u31 31) u61 61),(R u55 Z2601 55),Z3943⟩,⟨Z792,Z1780,(R (R Z2960 u123 123) u125 125),Z4043⟩,⟨Z1025,(R u40 Z2028 40),Z3463,Z4134⟩⟩,⟨⟨Z400,(R u18 Z1303 18),Z2329,Z3858⟩,⟨Z648,Z1509,Z2681,Z3965⟩,⟨Z815,(R u98 Z1827 98),Z3001,(R Z4061 u120 120)⟩,⟨(R u82 Z1103 82),Z2117,Z3572,Z4152⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1158,(R (R Z2196 u47 47) u59 59),Z3639⟩,⟨Z518,(R (R Z1389 u95 95) u123 123),Z2370,Z3906⟩,⟨Z720,Z1606,Z2788,Z3995⟩,⟨Z922,(R u40 (R u34 Z1918 34) 40),(R Z3228 u125 125),Z4104⟩⟩,⟨⟨Z249,Z1205,Z2242,Z3737⟩,⟨(R u67 Z558 67),Z1424,(R (R Z2538 u81 81) u97 97),Z3928⟩,⟨Z780,(R u34 (R Z1729 u2 2) 34),(R u55 (R u40 Z2862 40) 55),Z4028⟩,⟨(R u18 Z981 18),(R (R Z2006 u104 104) u111 111),Z3337,(R Z4120 u120 120)⟩⟩,⟨⟨(R u67 Z331 67),Z1260,Z2276,Z3816⟩,⟨Z618,Z1479,Z2624,Z3949⟩,⟨Z796,(R u67 Z1790 67),Z2966,Z4047⟩,⟨Z1058,Z2067,Z3489,Z4138⟩⟩,⟨⟨(R Z404 u104 104),(R u82 Z1319 82),Z2333,Z3864⟩,⟨(R (R Z669 u69 69) u73 73),Z1516,(R Z2699 u120 120),Z3970⟩,⟨Z820,(R Z1850 u104 104),Z3071,Z4068⟩,⟨(R u82 Z1113 82),(R u34 Z2131 34),Z3579,Z4156⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R (R Z1180 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3651⟩,⟨Z525,Z1394,Z2376,Z3911⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R u63 (R u55 Z2808 55) 63),Z4013⟩,⟨Z948,(R u98 Z1937 98),(R u128 (R u127 Z3296 127) 128),Z4108⟩⟩,⟨⟨Z288,Z1214,Z2253,Z3756⟩,⟨Z590,Z1428,(R u34 (R u18 Z2560 18) 34),Z3933⟩,⟨Z784,(R u98 Z1739 98),Z2912,Z4032⟩,⟨(R u82 Z1000 82),(R u40 Z2013 40),Z3430,Z4124⟩⟩,⟨⟨Z335,Z1274,(R (R Z2300 u47 47) u61 61),Z3835⟩,⟨Z630,(R (R Z1497 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3954⟩,⟨Z806,(R u40 (R u34 Z1800 34) 40),Z2978,Z4053⟩,⟨(R (R Z1074 u69 69) u81 81),Z2080,Z3498,Z4142⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1328 82),Z2341,Z3874⟩,⟨Z695,Z1532,Z2736,Z3974⟩,⟨(R u18 (R u1 Z836 1) 18),Z1881,(R (R Z3094 u59 59) u64 64),Z4072⟩,⟨(R u82 Z1121 82),(R u98 Z2148 98),Z3595,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1135,(R u98 Z2160 98),Z3616⟩,⟨Z497,(R (R Z1363 u31 31) u59 59),Z2357,Z3895⟩,⟨Z707,Z1538,(R (R Z2752 u119 119) u125 125),Z3979⟩,⟨(R u82 Z907 82),(R (R Z1904 u69 69) u97 97),Z3117,Z4077⟩⟩,⟨⟨(R u1 Z195 1),Z1190,Z2228,Z3718⟩,⟨Z544,Z1401,(R u128 Z2477 128),Z3917⟩,⟨(R (R Z773 u95 95) u111 111),(R u128 Z1652 128),(R u63 (R u55 Z2820 55) 63),Z4020⟩,⟨(R u67 Z953 67),Z1958,Z3318,Z4113⟩⟩,⟨⟨Z302,(R Z1231 u120 120),Z2258,Z3763⟩,⟨Z611,Z1439,(R u98 (R u82 Z2587 82) 98),Z3939⟩,⟨Z789,Z1777,(R (R Z2938 u59 59) u61 61),Z4039⟩,⟨(R u82 Z1012 82),(R u40 Z2020 40),Z3458,(R Z4129 u120 120)⟩⟩,⟨⟨Z346,Z1288,(R (R Z2325 u111 111) u125 125),Z3848⟩,⟨Z637,Z1503,Z2664,Z3960⟩,⟨Z811,(R u40 (R u34 Z1811 34) 40),Z2995,Z4058⟩,⟨(R u18 Z1083 18),(R (R Z2112 u73 73) u97 97),Z3546,Z4149⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R u55 Z1145 55),(R (R Z2191 u47 47) u59 59),Z3632⟩,⟨(R (R Z510 u66 66) u73 73),Z1370,Z2365,Z3901⟩,⟨Z716,Z1548,Z2768,Z3985⟩,⟨(R u82 Z914 82),(R u34 Z1911 34),(R (R Z3200 u61 61) u64 64),Z4091⟩⟩,⟨⟨(R u1 Z211 1),Z1199,Z2233,Z3732⟩,⟨Z548,Z1413,Z2511,Z3923⟩,⟨Z777,(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2826 55) 63),Z4025⟩,⟨(R u67 Z963 67),(R u55 Z1970 55),Z3327,Z4117⟩⟩,⟨⟨Z315,Z1235,Z2267,Z3774⟩,⟨Z615,(R (R Z1470 u31 31) u61 61),(R u55 Z2606 55),Z3944⟩,⟨Z793,(R u67 Z1781 67),(R (R Z2961 u123 123) u125 125),Z4044⟩,⟨Z1046,(R u40 Z2031 40),Z3465,Z4135⟩⟩,⟨⟨(R Z401 u104 104),(R u18 Z1306 18),Z2330,Z3859⟩,⟨Z654,Z1510,Z2682,Z3966⟩,⟨Z816,(R u98 Z1828 98),Z3007,Z4063⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),Z3574,Z4153⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R Z1176 u95 95),Z2211,Z3641⟩,⟨Z519,(R (R Z1390 u95 95) u123 123),Z2371,Z3907⟩,⟨Z721,Z1617,Z2789,Z3997⟩,⟨Z926,(R u34 Z1922 34),(R u128 (R u127 Z3291 127) 128),Z4105⟩⟩,⟨⟨Z261,Z1210,Z2245,Z3739⟩,⟨Z565,Z1425,(R (R Z2539 u81 81) u97 97),Z3929⟩,⟨Z781,(R u98 Z1735 98),(R u55 (R u40 Z2865 40) 55),Z4029⟩,⟨Z995,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3339,Z4121⟩⟩,⟨⟨(R u67 Z332 67),Z1262,Z2283,Z3821⟩,⟨Z621,Z1490,Z2636,Z3950⟩,⟨Z797,(R u67 Z1791 67),Z2968,Z4048⟩,⟨Z1064,Z2070,Z3491,Z4139⟩⟩,⟨⟨(R Z405 u104 104),(R u82 Z1322 82),Z2335,Z3866⟩,⟨(R (R Z670 u69 69) u73 73),Z1527,Z2700,Z3971⟩,⟨Z821,Z1852,Z3087,Z4069⟩,⟨(R u82 Z1114 82),(R u34 Z2135 34),Z3589,Z4157⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R (R Z1181 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3661⟩,⟨Z528,Z1395,Z2377,Z3912⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),(R u63 (R u55 Z2811 55) 63),Z4015⟩,⟨(R u67 Z949 67),(R u98 Z1938 98),(R u128 (R u127 Z3297 127) 128),Z4109⟩⟩,⟨⟨Z293,Z1216,Z2254,Z3758⟩,⟨Z605,Z1429,(R u34 (R u18 Z2561 18) 34),Z3934⟩,⟨Z785,(R u98 Z1740 98),Z2922,Z4033⟩,⟨(R u82 Z1007 82),(R u40 Z2014 40),Z3437,Z4125⟩⟩,⟨⟨Z336,(R (R Z1282 u73 73) u81 81),(R (R Z2302 u47 47) u61 61),Z3837⟩,⟨Z631,(R (R Z1499 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3955⟩,⟨Z807,(R u34 Z1801 34),Z2989,Z4054⟩,⟨Z1076,Z2091,Z3505,Z4144⟩⟩,⟨⟨(R u1 Z421 1),(R u82 Z1331 82),Z2343,Z3875⟩,⟨Z701,Z1533,Z2745,Z3975⟩,⟨(R u18 (R u1 Z838 1) 18),Z1886,(R (R Z3096 u59 59) u64 64),Z4073⟩,⟨Z1126,(R u98 Z2151 98),Z3596,(R Z4162 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
