import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (lf 123708011454617) (lf 139100905971869) (lf 127008761233574)) (node (node (lf 43432789811215) (lf 136349911810076) (lf 43432789811215) (lf 43432789811215)) (lf 129205167038635) (lf 58829979639883) (lf 16175169768)) (node (node (lf 47830836387863) (lf 102266795671606) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833297) (lf 5973385299) (lf 139104127525053)) (node (node (lf 8043618172539944263826) (lf 123159664394326) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 35737953558581) (lf 53332555702301) (lf 3350935))) (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (lf 10773348927599370633250) (lf 35738222010417) (lf 9150666052578913616040)) (node (node (lf 1187857) (lf 128653464518686) (lf 1187857) (lf 1187857)) (lf 11879686315) (lf 630797) (lf 134156727894194)) (node (node (lf 118208171532435) (lf 12482797626) (lf 118208171532435) (lf 118208171532435)) (lf 133602945179827) (lf 1540279456911474758) (lf 3514795)) (node (node (lf 8117414157133615939724) (lf 136354072559706) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614297257) (lf 123709890863261) (lf 3211601))) (node (node (node (lf 900812294115631238) (lf 95667712540696) (lf 900812294115631238) (lf 900812294115631238)) (lf 88859811084653856798556166) (lf 696393) (lf 68726792233005)) (node (node (lf 1812111379) (lf 14362632278) (lf 1812111379) (lf 1812111379)) (lf 3154468879) (lf 7583948877) (lf 139104664576181)) (node (node (lf 6789122479188201341064) (lf 119859653066816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7852204085) (lf 66526426882073) (lf 3440927)) (node (node (lf 35736342749213) (lf 16242221170) (lf 35736342749213) (lf 35736342749213)) (lf 1414162721943142426) (lf 1843420) (lf 3318163))) (node (node (node (lf 11476885643) (lf 86871887822876) (lf 11476885643) (lf 11476885643)) (lf 89464347826477860678582280) (lf 117661167575174) (lf 925743)) (node (node (lf 14161240211) (lf 100067235512366) (lf 14161240211) (lf 14161240211)) (lf 62125695688721) (lf 102158438002440724053245970) (lf 1693419987324829752)) (node (node (lf 50029859659787) (lf 15704342595) (lf 50029859659787) (lf 50029859659787)) (lf 30239992635415) (lf 120960977617098) (lf 3211569)) (node (node (lf 53330676293657) (lf 138554572243056) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 1876195) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 1581243) (lf 108807456308923179341512744)) (node (node (lf 25840603750407) (lf 95668115193886) (lf 25840603750407) (lf 25840603750407)) (lf 129205167022219) (lf 120410282221707) (lf 16175136944)) (node (node (lf 30238650327047) (lf 117659958689846) (lf 30238650327047) (lf 30238650327047)) (lf 132504104607889) (lf 7852466261) (lf 139104060407996)) (node (node (lf 85837127663781805736280084) (lf 128657222615126) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023607) (lf 123709890978005) (lf 3506497))) (node (node (node (lf 11208302727) (lf 9664315408) (lf 11208302727) (lf 11208302727)) (lf 1417385) (lf 1441187618913386528) (lf 59930564976683)) (node (node (lf 97316511015053) (lf 138549069316126) (lf 97316511015053) (lf 97316511015053)) (lf 11879686285) (lf 13758980237) (lf 68727597867123)) (node (node (lf 6715326495144419672198) (lf 123157785346106) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 133602945163411) (lf 118211661586583) (lf 3244303)) (node (node (lf 18144022454295) (lf 126458870415456) (lf 18144022454295) (lf 18144022454295)) (lf 136901614280857) (lf 9298167940976811344076) (lf 3359063))) (node (node (node (lf 1812062219) (lf 10201096216) (lf 1812062219) (lf 1812062219)) (lf 127005875364007) (lf 1876169) (lf 132507057873069)) (node (node (lf 5570224147) (lf 15033720928) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 6510206993) (lf 136905641074869)) (node (node (lf 828750302635278472) (lf 126456722931776) (lf 828750302635278472) (lf 828750302635278472)) (lf 12685058227) (lf 53332287234073) (lf 3195173)) (node (node (lf 53328528793625) (lf 16913309820) (lf 53328528793625) (lf 53328528793625)) (lf 12550824107) (lf 1843360) (lf 3490145))) (node (node (node (lf 1155085) (lf 102265050841116) (lf 1155085) (lf 1155085)) (lf 15637749927) (lf 7047028807) (lf 843855)) (node (node (lf 46731190542357) (lf 11677581358) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446953) (lf 118211795902611) (lf 16712106168)) (node (node (lf 87421711769739) (lf 14362001486) (lf 87421711769739) (lf 87421711769739)) (lf 1396146674501730326) (lf 990912328639266970) (lf 3309875)) (node (lf 88521357598865) (lf 68723839311901) (lf 1892455) (lf 3391859)))) (node (node (node (node (lf 89070240874630) (lf 3506557) (lf 89070240874630) (lf 89070240874630)) (lf 811043) (lf 1532087) (lf 136904835915977)) (node (node (lf 87420906365067) (lf 10603749406) (lf 87420906365067) (lf 87420906365067)) (lf 4094009387) (lf 119860459298954) (lf 1666395641519816786)) (node (node (lf 84023517546404981246148614) (lf 15369420854) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 63225610018867) (lf 14832804051) (lf 3195139)) (node (node (lf 121506572230805) (lf 138552827412566) (lf 121506572230805) (lf 121506572230805)) (lf 66524816023605) (lf 139103053766869) (lf 3195205))) (node (node (node (lf 13355835527) (lf 126453501706256) (lf 13355835527) (lf 13355835527)) (lf 1876141) (lf 12953460897) (lf 130307900137643)) (node (node (lf 6493974569610265067656) (lf 12215148598) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218125) (lf 1062970472097464460) (lf 68727597867061)) (node (node (lf 84628054252200188107210772) (lf 128655343566906) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8929061900174174208146) (lf 14430027926) (lf 3375385)) (node (node (lf 1288047087694561294) (lf 136354475212896) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 136901614182553) (lf 9298154428528259072156) (lf 3539287))) (node (node (node (lf 5033517067) (lf 123155503644696) (lf 5033517067) (lf 5033517067)) (lf 8486322021408760414342) (lf 125358554317000) (lf 139104396091597)) (node (node (lf 10134659219) (lf 16107044899) (lf 10134659219) (lf 10134659219)) (lf 11745452199) (lf 12396716463577138528272) (lf 9150688575524852891828)) (node (node (lf 50029859676187) (lf 136352327729216) (lf 50029859676187) (lf 50029859676187)) (lf 12416622741) (lf 1794139) (lf 3326245)) (node (node (lf 18143888220177) (lf 136354877866086) (lf 18143888220177) (lf 18143888220177)) (lf 1548349) (lf 133606435250403) (lf 3309923))) (node (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (lf 12416524425) (lf 7047159881) (lf 1974385)) (node (node (lf 117108257235091) (lf 11677769774) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849709) (lf 133605361377491) (lf 68727329235005)) (node (node (lf 102814874558603) (lf 1876046) (lf 102814874558603) (lf 102814874558603)) (lf 101717107957911) (lf 53332555817037) (lf 3506487)) (node (lf 88521223381137) (lf 103916399599773) (lf 6912794663) (lf 3277173)))) (node (node (node (node (lf 1543626759) (lf 85771570872336) (lf 1543626759) (lf 1543626759)) (lf 1859747) (lf 1499295) (lf 132506789159081)) (node (node (lf 96217938927759) (lf 123155906297886) (lf 96217938927759) (lf 96217938927759)) (lf 3288702989) (lf 6241755211) (lf 134706483716307)) (node (node (lf 100615985504407) (lf 133053121708086) (lf 100615985504407) (lf 100615985504407)) (lf 63225610002451) (lf 14832803989) (lf 3293443)) (node (node (lf 121508719730837) (lf 126458467762266) (lf 121508719730837) (lf 121508719730837)) (lf 136901614297269) (lf 139103053766813) (lf 3342661))) (node (node (node (lf 84122371432583) (lf 136349106503696) (lf 84122371432583) (lf 84122371432583)) (lf 30239724216359) (lf 581699) (lf 1062978719843958954)) (node (node (lf 792721505079378056) (lf 12886237248) (lf 792721505079378056) (lf 792721505079378056)) (lf 3288719403) (lf 5302214727) (lf 139104933028083)) (node (node (lf 88520954929289) (lf 138550948364346) (lf 88520954929289) (lf 88520954929289)) (lf 4094074931) (lf 53332287348809) (lf 3391773)) (node (node (lf 720663361889681550) (lf 15704342629) (lf 720663361889681550) (lf 720663361889681550)) (lf 32439015923739) (lf 53332555800609) (lf 3440987))) (node (node (node (lf 13624254603) (lf 131951596797976) (lf 13624254603) (lf 13624254603)) (lf 3825606697) (lf 127008023060679) (lf 9298240007367613317292)) (node (node (lf 10403111059) (lf 16643981347) (lf 10403111059) (lf 10403111059)) (lf 35737416622125) (lf 63228026216531) (lf 66528305946681)) (node (node (lf 50031738724379) (lf 14630469699) (lf 50031738724379) (lf 50031738724379)) (lf 16443154581) (lf 1558295504352788506) (lf 3244331)) (node (node (lf 53328528777233) (lf 136355146301546) (lf 53328528777233) (lf 53328528777233)) (lf 68723839311931) (lf 827491) (lf 3228009))) (node (node (node (lf 1171471) (lf 126454307012636) (lf 1171471) (lf 1171471)) (lf 1400875) (lf 15638012041) (lf 925801)) (node (node (lf 954862087519248530) (lf 131953073193006) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607919) (lf 981902380739747986) (lf 1711436585126035516)) (node (node (lf 120407194820747) (lf 16241279054) (lf 120407194820747) (lf 120407194820747)) (lf 100617327796375) (lf 68725718605853) (lf 3440955)) (node (lf 123705863938193) (lf 139101174472885) (lf 127008828350631) (lf 3375481))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3539321) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123708011454609) (lf 139100905906333) (lf 1908841)) (node (node (lf 43433863553039) (lf 138548935098396) (lf 43433863553039) (lf 43433863553039)) (lf 129204227498123) (lf 50033081278475) (lf 132506990739632)) (node (node (lf 47832447000599) (lf 105565330604086) (lf 47832447000599) (lf 47832447000599)) (lf 106114751733905) (lf 6241820755) (lf 139104597410012)) (node (node (lf 8043618172539944263818) (lf 14362124374) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 66524279136309) (lf 68725987057693) (lf 3375425))) (node (node (node (lf 4765048839) (lf 102264245534736) (lf 4765048839) (lf 4765048839)) (lf 1384611) (lf 11806208974138999439392) (lf 1925227)) (node (node (lf 9346855575561) (lf 131951999451166) (lf 9346855575561) (lf 9346855575561)) (lf 12684992683) (lf 7315628109) (lf 134156727763122)) (node (node (lf 118209782145171) (lf 12482887738) (lf 118209782145171) (lf 118209782145171)) (lf 133603213615283) (lf 1540279456911474710) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 138553095848026) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136901614297241) (lf 139103322218653) (lf 3162451))) (node (node (node (lf 900812294652502150) (lf 100065759117336) (lf 900812294652502150) (lf 900812294652502150)) (lf 127005338443943) (lf 11953940565911115726914) (lf 110016382146554406048989228)) (node (node (lf 3422724115) (lf 14630469667) (lf 3422724115) (lf 3422724115)) (lf 3154436111) (lf 6510207049) (lf 134706483601589)) (node (node (lf 720660063086346376) (lf 123158187999296) (lf 720660063086346376) (lf 720660063086346376)) (lf 4094074901) (lf 66526963769429) (lf 3490079)) (node (node (lf 53328528793629) (lf 16643981413) (lf 53328528793629) (lf 53328528793629)) (lf 12685107371) (lf 15101296800) (lf 3375457))) (node (node (node (lf 13624369291) (lf 10940022812) (lf 13624369291) (lf 13624369291)) (lf 11879653543) (lf 126457260597382) (lf 876647)) (node (node (lf 14161436819) (lf 102266258800686) (lf 14161436819) (lf 14161436819)) (lf 35737416605713) (lf 102158438020455122562727954) (lf 136905641238713)) (node (node (lf 50031738740763) (lf 16107044931) (lf 50031738740763) (lf 50031738740763)) (lf 11437233557518980268054) (lf 990912328639266970) (lf 3244337)) (node (node (lf 53330676293649) (lf 136355683172466) (lf 53330676293649) (lf 53330676293649)) (lf 68723839311925) (lf 1908965) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (lf 319523) (lf 1581239) (lf 136905372803303)) (node (node (lf 43432789794823) (lf 100066161770526) (lf 43432789794823) (lf 43432789794823)) (lf 6862972516324592599178) (lf 129206375243915) (lf 132506990739632)) (node (node (lf 47830836371463) (lf 119858981978166) (lf 47830836371463) (lf 47830836371463)) (lf 7084346957107568115856) (lf 5973385237) (lf 1139544861982818492)) (node (node (lf 85837127663781805736280076) (lf 131955757547606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66524279136297) (lf 123709890977997) (lf 3522881))) (node (node (node (lf 13355786375) (lf 117657408552976) (lf 13355786375) (lf 13355786375)) (lf 1482921) (lf 1441187618644951072) (lf 7181459499)) (node (node (lf 97316511015049) (lf 11677319203) (lf 97316511015049) (lf 97316511015049)) (lf 15906250925) (lf 15906611405) (lf 66528306159701)) (node (node (lf 7896026205551422750854) (lf 12483076154) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 133603213598867) (lf 14430126278) (lf 3178773)) (node (node (lf 17044242358287) (lf 128657893703776) (lf 17044242358287) (lf 17044242358287)) (lf 106115288604825) (lf 8265136760400524181660) (lf 3408215))) (node (node (node (lf 2885804043) (lf 10201186328) (lf 2885804043) (lf 2885804043)) (lf 127005338427527) (lf 1745101) (lf 139104127639757)) (node (node (lf 3422773267) (lf 15436374118) (lf 3422773267) (lf 3422773267)) (lf 11879702695) (lf 7583948817) (lf 139104664330421)) (node (node (lf 828750302635262088) (lf 128655746220096) (lf 828750302635262088) (lf 828750302635262088)) (lf 12148170901) (lf 66526963769369) (lf 3227941)) (node (node (lf 35736342749201) (lf 128658296356966) (lf 35736342749201) (lf 35736342749201)) (lf 12550824091) (lf 15101296800) (lf 3514795))) (node (node (node (lf 86321394720907) (lf 105563585773596) (lf 86321394720907) (lf 86321394720907)) (lf 12416589993) (lf 729161) (lf 843823)) (node (node (lf 10182981059645284720658) (lf 117659421818926) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 62126769446929) (lf 133605361361107) (lf 16712007864)) (node (node (lf 120407194837147) (lf 14630469710) (lf 120407194837147) (lf 120407194837147)) (lf 1396146124410372118) (lf 120410617757850) (lf 3359031)) (node (lf 123705863954585) (lf 95509714816837451367415836) (lf 7047274595) (lf 3424627)))) (node (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (lf 1368227) (lf 1532079) (lf 136904835915945)) (node (node (lf 96216999387275) (lf 10603839518) (lf 96216999387275) (lf 96216999387275)) (lf 3020251149) (lf 128656552321162) (lf 1666395641519816754)) (node (node (lf 87421443301523) (lf 126456051843126) (lf 87421443301523) (lf 87421443301523)) (lf 63225878454323) (lf 16443416787) (lf 3227907)) (node (node (lf 103914386186381) (lf 123159932829786) (lf 103914386186381) (lf 103914386186381)) (lf 66524816023593) (lf 121510733455517) (lf 3227973))) (node (node (node (lf 11208417415) (lf 128652524994576) (lf 11208417415) (lf 11208417415)) (lf 1876149) (lf 106115557171377) (lf 129207851638955)) (node (node (lf 720655664502898824) (lf 12482723875) (lf 720655664502898824) (lf 720655664502898824)) (lf 8707709976289488486540) (lf 647243) (lf 112434528969722038816768052)) (node (node (lf 84628054252200188107210760) (lf 131953878499386) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8929061901273685835922) (lf 118211594469526) (lf 3490073)) (node (node (lf 1288046537603203086) (lf 138553498501216) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 7084382990303170461848) (lf 9298167940976408625308) (lf 3293529))) (node (node (node (lf 9597722763) (lf 15369175064) (lf 9597722763) (lf 9597722763)) (lf 1384489) (lf 1630279) (lf 139104396091565)) (node (node (lf 10403094675) (lf 16107462768) (lf 10403094675) (lf 10403094675)) (lf 11745452175) (lf 1728595) (lf 9298262528114529304756)) (node (node (lf 32437539397651) (lf 138551351017536) (lf 32437539397651) (lf 32437539397651)) (lf 16443187381) (lf 1558296054712647754) (lf 3162407)) (node (node (lf 35736342732825) (lf 138553901154406) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 1053968771944571042) (lf 3342691))) (node (node (node (lf 112711552966797) (lf 119857237147676) (lf 112711552966797) (lf 112711552966797)) (lf 15637881001) (lf 7047028745) (lf 7584194665)) (node (node (lf 99516339658901) (lf 15369355310) (lf 99516339658901) (lf 99516339658901)) (lf 97318524493969) (lf 120410953375891) (lf 1711436585663037532)) (node (node (lf 120407060603019) (lf 15435874382) (lf 120407060603019) (lf 120407060603019)) (lf 12416639143) (lf 68725987057755) (lf 3522871)) (node (lf 106113677893785) (lf 139100906021037) (lf 128108608643271) (lf 3309941)))) (node (node (node (node (lf 2617368583) (lf 86871082516496) (lf 2617368583) (lf 2617368583)) (lf 368675) (lf 1433759) (lf 136904835670185)) (node (node (lf 783713206245908618) (lf 10604027934) (lf 783713206245908618) (lf 783713206245908618)) (lf 7315267629) (lf 7315497035) (lf 134706483716275)) (node (node (lf 118208171548823) (lf 136351656640566) (lf 118208171548823) (lf 118208171548823)) (lf 92484965266054652776169490) (lf 16443416725) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 128657491050586) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288719513) (lf 139103322218709) (lf 3162439))) (node (node (node (lf 110511187370119) (lf 138548129792016) (lf 110511187370119) (lf 110511187370119)) (lf 56628540153895) (lf 614467) (lf 129758144315562)) (node (node (lf 792721505079361672) (lf 639011) (lf 792721505079361672) (lf 792721505079361672)) (lf 3288719399) (lf 5302214671) (lf 136905641320661)) (node (node (lf 101715631349911) (lf 12885450816) (lf 101715631349911) (lf 101715631349911)) (lf 7852171315) (lf 66526963769431) (lf 3490077)) (node (node (lf 1318945) (lf 15705350250) (lf 1318945) (lf 1318945)) (lf 1414163272303001642) (lf 6510321697) (lf 3490139))) (node (node (node (lf 10403045515) (lf 133051108442136) (lf 10403045515) (lf 10403045515)) (lf 3288670217) (lf 118210990497927) (lf 925803)) (node (node (lf 12013723795) (lf 16644333688) (lf 12013723795) (lf 12013723795)) (lf 35737416622121) (lf 63227757748243) (lf 1693419988130267224)) (node (node (lf 32437673615379) (lf 15033172035) (lf 32437673615379) (lf 32437673615379)) (lf 9002857885867424759956) (lf 121510733439179) (lf 3309867)) (node (node (lf 53330676293661) (lf 138554169589866) (lf 53330676293661) (lf 53330676293661)) (lf 33539064438813) (lf 860261) (lf 3309929))) (node (node (node (lf 17043571204107) (lf 128653330300956) (lf 17043571204107) (lf 17043571204107)) (lf 58827831894059) (lf 127556839325832) (lf 7584161841)) (node (node (lf 1237015) (lf 133052584837166) (lf 1237015) (lf 1237015)) (lf 132503030849681) (lf 1089988771796639890) (lf 139104664527069)) (node (node (lf 120409073868947) (lf 16643981390) (lf 120409073868947) (lf 120409073868947)) (lf 12282290327) (lf 68725987057749) (lf 3506491)) (node (lf 123708011454621) (lf 106115557073053) (lf 127558852821190) (lf 3408249))))) (node (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (lf 7084274890716363292816) (lf 7084401006900703232156) (lf 66528037642343)) (node (node (lf 25840603750411) (lf 10603487262) (lf 25840603750411) (lf 25840603750411)) (lf 129205167055019) (lf 99740291179273090748661770) (lf 132506990739632)) (node (node (lf 30238650327059) (lf 12214362166) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607913) (lf 7852433491) (lf 139104597409980)) (node (node (lf 8043618172539877081226) (lf 15369683030) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 35737953558569) (lf 105180088500219139439820828) (lf 3408193))) (node (node (node (lf 9597689991) (lf 105562780467216) (lf 9597689991) (lf 9597689991)) (lf 1417379) (lf 1441187618913452080) (lf 7315742795)) (node (node (lf 3288473615) (lf 133051511095326) (lf 3288473615) (lf 3288473615)) (lf 15906218155) (lf 14832738507) (lf 133605831098546)) (node (node (lf 118208171532423) (lf 117660227125306) (lf 118208171532423) (lf 118208171532423)) (lf 133602810945683) (lf 1540279456911376406) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 15033213024) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288703129) (lf 139103053717661) (lf 3277139))) (node (node (node (lf 1138699) (lf 102264782405656) (lf 1138699) (lf 1138699)) (lf 127005875314855) (lf 1679561) (lf 139104396091627)) (node (node (lf 1812127763) (lf 14631067738) (lf 1812127763) (lf 1812127763)) (lf 11142049619144025096206) (lf 7583948873) (lf 139104933028053)) (node (node (lf 828750302635278484) (lf 12885729344) (lf 828750302635278484) (lf 828750302635278484)) (lf 7852236853) (lf 53332287332377) (lf 3522847)) (node (node (lf 18144022437905) (lf 16644874360) (lf 18144022437905) (lf 18144022437905)) (lf 103916399648939) (lf 15101296800) (lf 3408225))) (node (node (node (lf 13624500363) (lf 95667980976156) (lf 13624500363) (lf 13624500363)) (lf 12416524455) (lf 1646665) (lf 876623)) (node (node (lf 7748434236364146507923) (lf 105564793733166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446957) (lf 120410953392339) (lf 16712106216)) (node (node (lf 85232590957988797898440714) (lf 16643981379) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1396146674501828646) (lf 120960977617050) (lf 3162419)) (node (node (lf 88521357631633) (lf 138554706460786) (lf 88521357631633) (lf 88521357631633)) (lf 35738221912093) (lf 1941733) (lf 3309935)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (lf 352291) (lf 1581231) (lf 132506789404873)) (node (node (lf 43433863667727) (lf 102265185058846) (lf 43433863667727) (lf 43433863667727)) (lf 1417261) (lf 129207314768011) (lf 1990771)) (node (node (lf 47832447049751) (lf 123157516910646) (lf 47832447049751) (lf 47832447049751)) (lf 1466419) (lf 6241820693) (lf 3162371)) (node (node (lf 86322065875085) (lf 133055269191766) (lf 86322065875085) (lf 86322065875085)) (lf 66524279136281) (lf 139103322218715) (lf 3547567))) (node (node (node (lf 10134610055) (lf 123154966773776) (lf 10134610055) (lf 10134610055)) (lf 1876137) (lf 12953559225) (lf 7181262891)) (node (node (lf 97316510998665) (lf 11678277678) (lf 97316510998665) (lf 97316510998665)) (lf 12684992653) (lf 14832738445) (lf 66528306159669)) (node (node (lf 1253401) (lf 15369453626) (lf 1253401) (lf 1253401)) (lf 6863008549520194945170) (lf 118211594469526) (lf 3277077)) (node (node (lf 1288047087694594070) (lf 131956428636256) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 136902151184553) (lf 9298167940976811344028) (lf 3424599))) (node (node (node (lf 5033287691) (lf 117657945423896) (lf 5033287691) (lf 5033287691)) (lf 127005875298439) (lf 1876173) (lf 139104127639725)) (node (node (lf 5570256915) (lf 15704342563) (lf 5570256915) (lf 5570256915)) (lf 97318524477583) (lf 6510157841) (lf 9298276040563618513108)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 16443154611) (lf 66526426767385) (lf 3260709)) (node (node (lf 53328528793617) (lf 131956831289446) (lf 53328528793617) (lf 53328528793617)) (lf 102816351084699) (lf 1859683) (lf 3539297))) (node (node (node (lf 95118293049483) (lf 10469531676) (lf 95118293049483) (lf 95118293049483)) (lf 11879653513) (lf 860233) (lf 647215)) (node (node (lf 10182981059645553156114) (lf 119858445107246) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 91882494582086001678942224) (lf 120410819158163) (lf 136905574121656)) (node (node (lf 102814874558611) (lf 15033172046) (lf 102814874558611) (lf 102814874558611)) (lf 12416639155) (lf 1810525) (lf 3408183)) (node (lf 123705863954577) (lf 103916399665309) (lf 7047274535) (lf 3506547)))) (node (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (lf 1400995) (lf 1532063) (lf 136905372803273)) (node (node (lf 87420906365063) (lf 117658348077086) (lf 87420906365063) (lf 87420906365063)) (lf 7315234859) (lf 1679437) (lf 1666395641519685682)) (node (node (lf 118207768879251) (lf 128655075131446) (lf 118207768879251) (lf 118207768879251)) (lf 32439284424723) (lf 14295916693) (lf 3260675)) (node (node (lf 103914386137229) (lf 14630559834) (lf 103914386137229) (lf 103914386137229)) (lf 66524816023577) (lf 139103053766861) (lf 3260741))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (lf 1026919682631073954) (lf 106115557171361) (lf 129758144512202)) (node (node (lf 792713258540826760) (lf 12483584058) (lf 792713258540826760) (lf 792713258540826760)) (lf 1433647) (lf 647239) (lf 112434676543674628493180980)) (node (node (lf 84122774184073) (lf 133053390143546) (lf 84122774184073) (lf 84122774184073)) (lf 1482805) (lf 53332287348821) (lf 3522841)) (node (node (lf 10805829783) (lf 15435874405) (lf 10805829783) (lf 10805829783)) (lf 9150449853405433594024) (lf 1843297) (lf 3359067))) (node (node (node (lf 10403029131) (lf 126454038577176) (lf 10403029131) (lf 10403029131)) (lf 3288670247) (lf 56630687948871) (lf 132507057627309)) (node (node (lf 12013707411) (lf 16241279011) (lf 12013707411) (lf 12013707411)) (lf 792729753094504590) (lf 63227757764691) (lf 9298276040562678857908)) (node (node (lf 50029725442067) (lf 639043) (lf 50029725442067) (lf 50029725442067)) (lf 12685058197) (lf 1558296054712647706) (lf 3309863)) (node (node (lf 53328528777241) (lf 131957099724906) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026797) (lf 1089997568963535010) (lf 3178857))) (node (node (node (lf 918828891648401546) (lf 123155772080156) (lf 918828891648401546) (lf 918828891648401546)) (lf 15637749897) (lf 15638012103) (lf 925805)) (node (node (lf 117108525703317) (lf 126455514972206) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 133605092909203) (lf 1711436585663037500)) (node (node (lf 120409073885339) (lf 15704342606) (lf 120409073885339) (lf 120409073885339)) (lf 12282388647) (lf 53332555816989) (lf 3359035)) (node (lf 123705863938201) (lf 139100906021021) (lf 128108608643239) (lf 3342709)))) (node (node (node (node (lf 4764852231) (lf 10939924496) (lf 4764852231) (lf 4764852231)) (lf 368681) (lf 864793395251757214) (lf 8855486620552901755048)) (node (node (lf 783713206245908614) (lf 15369224222) (lf 783713206245908614) (lf 783713206245908614)) (lf 7315365933) (lf 761933) (lf 134706483585203)) (node (node (lf 118207768879239) (lf 138550679928886) (lf 118207768879239) (lf 118207768879239)) (lf 92487031301390908245950482) (lf 1098999269653364884) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 131956025983066) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136902151184567) (lf 123709890928797) (lf 3211591))) (node (node (node (lf 92919001391241) (lf 85772107743256) (lf 92919001391241) (lf 92919001391241)) (lf 30239724199943) (lf 680003) (lf 129207784521898)) (node (node (lf 1204243) (lf 1335374) (lf 1204243) (lf 1204243)) (lf 3288719375) (lf 5302181903) (lf 136905641320629)) (node (node (lf 101715094462601) (lf 12885540928) (lf 101715094462601) (lf 101715094462601)) (lf 4094107701) (lf 53332287348761) (lf 3359007)) (node (node (lf 18144022470681) (lf 16107044965) (lf 18144022470681) (lf 18144022470681)) (lf 1414163272303001626) (lf 6510288929) (lf 3539291))) (node (node (node (lf 11476787339) (lf 136349643374616) (lf 11476787339) (lf 11476787339)) (lf 7046832169) (lf 127007083520135) (lf 925799)) (node (node (lf 14161207443) (lf 16912449571) (lf 14161207443) (lf 14161207443)) (lf 35737416622097) (lf 63228026183699) (lf 1693419988130267192)) (node (node (lf 50029859659795) (lf 827459) (lf 50029859659795) (lf 50029859659795)) (lf 1499191) (lf 121510733439131) (lf 3326251)) (node (node (lf 35736342700049) (lf 133057014022256) (lf 35736342700049) (lf 35736342700049)) (lf 68723570860077) (lf 893029) (lf 3342697))) (node (node (node (lf 17043571204103) (lf 131951865233436) (lf 17043571204103) (lf 17043571204103)) (lf 90068884478223274941366282) (lf 1663051) (lf 925745)) (node (node (lf 17044108140563) (lf 136351119769646) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766673) (lf 1089990970819895442) (lf 139104664527037)) (node (node (lf 120409073868939) (lf 16912449614) (lf 120409073868939) (lf 120409073868939)) (lf 828762948696850582) (lf 53332555767837) (lf 3522875)) (node (lf 106113677861009) (lf 139101174472877) (lf 127558852821158) (lf 3424633))))) (node (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (lf 8265006124671624773784) (lf 9298023808194401697964) (lf 108807751488355205487820872)) (node (node (lf 43432789794827) (lf 10940039198) (lf 43432789794827) (lf 43432789794827)) (lf 129204361715851) (lf 129207314784459) (lf 16175169712)) (node (node (lf 47830836371475) (lf 12214452278) (lf 47830836371475) (lf 47830836371475)) (lf 132503030800529) (lf 6241853525) (lf 139104597278908)) (node (node (lf 1286173) (lf 126458199326806) (lf 1286173) (lf 1286173)) (lf 35737953558553) (lf 105181121517887267174711324) (lf 3440961))) (node (node (node (lf 10134560903) (lf 9664225296) (lf 10134560903) (lf 10134560903)) (lf 1482915) (lf 1441187618913452064) (lf 7315742763)) (node (node (lf 79724190736521) (lf 136350046027806) (lf 79724190736521) (lf 79724190736521)) (lf 12685025453) (lf 15906480331) (lf 2007157)) (node (node (lf 118209782145159) (lf 119859250413626) (lf 118209782145159) (lf 118209782145159)) (lf 133603213631667) (lf 1540278906820018198) (lf 3211535)) (node (node (lf 1302559) (lf 15369764960) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 139103053652125) (lf 3342675))) (node (node (node (lf 1006739467) (lf 105563317338136) (lf 1006739467) (lf 1006739467)) (lf 127004935774343) (lf 1745097) (lf 132507057873101)) (node (node (lf 3422740499) (lf 15033172003) (lf 3422740499) (lf 3422740499)) (lf 97318524510375) (lf 7584096335) (lf 139104933028021)) (node (node (lf 828746454143238280) (lf 15369502784) (lf 828746454143238280) (lf 828746454143238280)) (lf 12416622771) (lf 66526963769417) (lf 3178789)) (node (node (lf 35736342749209) (lf 16912449637) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 15101296800) (lf 3440993))) (node (node (node (lf 7453250302387237781643) (lf 100066027552796) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11342766217) (lf 598087) (lf 876591)) (node (node (lf 15944596496403) (lf 11677491246) (lf 15944596496403) (lf 15944596496403)) (lf 35737416572945) (lf 133605092925651) (lf 136905574121656)) (node (node (lf 87421711769747) (lf 16912449603) (lf 87421711769747) (lf 87421711769747)) (lf 1396146674501828630) (lf 120960977551514) (lf 3277107)) (node (node (lf 123705863954589) (lf 138555109113976) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311917) (lf 2007269) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 417827) (lf 1581215) (lf 132506789404841)) (node (node (lf 81605370723237347941498886) (lf 105563719991326) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3288703019) (lf 128657491853515) (lf 64329148424243)) (node (node (lf 47832446984199) (lf 12214640694) (lf 47832446984199) (lf 47832446984199)) (lf 32439284441139) (lf 7852433429) (lf 3187075)) (node (node (lf 103914386186389) (lf 136353804124246) (lf 103914386186389) (lf 103914386186389)) (lf 35737953542169) (lf 123709890977949) (lf 3178821))) (node (node (node (lf 11208351879) (lf 15369109520) (lf 11208351879) (lf 11208351879)) (lf 1482925) (lf 12953526433) (lf 130307900334283)) (node (node (lf 97317584773261) (lf 12214255651) (lf 97317584773261) (lf 97317584773261)) (lf 15906349229) (lf 15906480269) (lf 68727597867093)) (node (node (lf 31338296188951) (lf 126456320278586) (lf 31338296188951) (lf 31338296188951)) (lf 8929061901273753084066) (lf 14430126230) (lf 3211543)) (node (node (lf 1288047087694594062) (lf 133055940280416) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 136902151184537) (lf 9298167940976811278492) (lf 3490135))) (node (node (node (lf 2885902347) (lf 119856968712216) (lf 2885902347) (lf 2885902347)) (lf 6715398561535624495238) (lf 1876181) (lf 130307900154029)) (node (node (lf 5570453523) (lf 15704809578) (lf 5570453523) (lf 5570453523)) (lf 11879702671) (lf 7584096273) (lf 9298276040563618513076)) (node (node (lf 32437673631771) (lf 133053792796736) (lf 32437673631771) (lf 32437673631771)) (lf 12685090997) (lf 103972048106303450790821912) (lf 3309861)) (node (node (lf 53330676293663) (lf 133056342933606) (lf 53330676293663) (lf 53330676293663)) (lf 846779546229620890) (lf 106993846205060452603936802) (lf 3162467))) (node (node (node (lf 95118293082253) (lf 10469621788) (lf 95118293082253) (lf 95118293082253)) (lf 15637815465) (lf 598025) (lf 13503521123394619293742)) (node (node (lf 86321931657363) (lf 123156980039726) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526737) (lf 133604958691475) (lf 2072701)) (node (node (lf 120407060603027) (lf 827470) (lf 120407060603027) (lf 120407060603027)) (lf 101717107957927) (lf 53332555817045) (lf 3424567)) (node (lf 123708011454623) (lf 139100906021045) (lf 6913024039) (lf 3539315)))) (node (node (node (node (lf 2617319431) (lf 83572547584016) (lf 2617319431) (lf 2617319431)) (lf 1466531) (lf 1499311) (lf 136905372803241)) (node (node (lf 96216999387271) (lf 119857371365406) (lf 96216999387271) (lf 96216999387271)) (lf 4094042157) (lf 630859) (lf 1666395090623021106)) (node (node (lf 87421443301511) (lf 131953610063926) (lf 87421443301511) (lf 87421443301511)) (lf 63225878470707) (lf 16443482325) (lf 3285391)) (node (node (lf 121506572181645) (lf 15369715802) (lf 121506572181645) (lf 121506572181645)) (lf 101717107974297) (lf 121510733389981) (lf 3293509))) (node (node (node (lf 13356032135) (lf 133050571571216) (lf 13356032135) (lf 13356032135)) (lf 1368103) (lf 869298094524989600) (lf 129758144512170)) (node (node (lf 792721505079378060) (lf 12885426211) (lf 792721505079378060) (lf 792721505079378060)) (lf 26941189349391) (lf 647183) (lf 112434676557187076642734132)) (node (node (lf 101715094462613) (lf 136351925076026) (lf 101715094462613) (lf 101715094462613)) (lf 3825639475) (lf 66526426882133) (lf 3244315)) (node (node (lf 87421577519247) (lf 15436914790) (lf 87421577519247) (lf 87421577519247)) (lf 1531963) (lf 6510321753) (lf 3391835))) (node (node (node (lf 11476770955) (lf 128653061865496) (lf 11476770955) (lf 11476770955)) (lf 7046766631) (lf 98531217785703672605851654) (lf 9298226494919463764140)) (node (node (lf 14161191059) (lf 16241680498) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 63228026200147) (lf 2039929)) (node (node (lf 32437539397643) (lf 14362001475) (lf 32437539397643) (lf 32437539397643)) (lf 16443220149) (lf 1558296054712582170) (lf 3424553)) (node (node (lf 35736342732817) (lf 133056611369066) (lf 35736342732817) (lf 35736342732817)) (lf 35738222026781) (lf 1089999767986790562) (lf 3211625))) (node (node (node (lf 918828892453707914) (lf 15369207836) (lf 918828892453707914) (lf 918828892453707914)) (lf 8560118009301034123400) (lf 13490512009) (lf 7584194609)) (node (node (lf 954862087250813074) (lf 128654538260526) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751783057) (lf 133605361344659) (lf 1711436585662906428)) (node (node (lf 120407194820755) (lf 16107044942) (lf 120407194820755) (lf 120407194820755)) (lf 12282388631) (lf 68725718605901) (lf 3391803)) (node (lf 106113677893777) (lf 106115557138589) (lf 128108608413863) (lf 3252619)))) (node (node (node (node (lf 2617434119) (lf 95667175669776) (lf 2617434119) (lf 2617434119)) (lf 434221) (lf 1581121) (lf 9150634525732254580904)) (node (node (lf 783713206178758790) (lf 126454441230366) (lf 783713206178758790) (lf 783713206178758790)) (lf 7315234829) (lf 893005) (lf 134156727894226)) (node (node (lf 118209782161559) (lf 105565599039546) (lf 118209782161559) (lf 118209782161559)) (lf 92487031319405306755432466) (lf 1761367) (lf 3449251)) (node (node (lf 8117414157133615939732) (lf 133055537627226) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107875993) (lf 139103322218701) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 86871619387416) (lf 110511187435657) (lf 110511187435657)) (lf 56628540137479) (lf 811075) (lf 1941613)) (node (node (lf 1543675923) (lf 14362001443) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 6510207053) (lf 139104664576213)) (node (node (lf 101715094446217) (lf 117660629778496) (lf 101715094446217) (lf 101715094446217)) (lf 3825639445) (lf 66526426882121) (lf 3408159)) (node (node (lf 18144022470673) (lf 16108003440) (lf 18144022470673) (lf 18144022470673)) (lf 1414163272302936090) (lf 1585320401323098144) (lf 3244381))) (node (node (node (lf 13624270987) (lf 138548666662936) (lf 13624270987) (lf 13624270987)) (lf 7046897705) (lf 127008023044231) (lf 925775)) (node (node (lf 12013756563) (lf 16912769148) (lf 12013756563) (lf 12013756563)) (lf 62126769446959) (lf 102157552558725185994768402) (lf 1693419988130136120)) (node (node (lf 32437673615371) (lf 15435874371) (lf 32437673615371) (lf 32437673615371)) (lf 31339772796951) (lf 120410684874907) (lf 3359023)) (node (node (lf 53328528744465) (lf 136355548954736) (lf 53328528744465) (lf 53328528744465)) (lf 68723570860061) (lf 958565) (lf 3244397))) (node (node (node (lf 25840603766799) (lf 133051376877596) (lf 25840603766799) (lf 25840603766799)) (lf 129204361732267) (lf 50033081294923) (lf 132507057856689)) (node (node (lf 30238650343447) (lf 138550143057966) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607917) (lf 1744981) (lf 139104664395965)) (node (node (lf 6862900449933387776138) (lf 119861129461846) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1515577) (lf 68725987057741) (lf 3277117)) (node (lf 123705863905425) (lf 139101174472861) (lf 127558852591782) (lf 3449251))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23924f4c4f10a55 0x2092170c2e105d6 0xb7e170881f05be 0xb8632e865f12e5) (w 0x27ae4e6866111e9 0x27ac32e866b11f1 0x1cf640a873c93d7 0x27be0d689ed8f06)) (q (w 0x21624f8c8150f05 0x27ce4ef89ad0a96 0x1e2a4fac1630359 0x1c843c4478b8e46) (w 0x1ff24fbc7430856 0x27ee3c389f98ffe 0x24a24fec42b0dba 0x17442fd49ff82c6))) (q (q (w 0x1d7e40a875e9403 0x280e3fe87ff0f8d 0x1fe2502c73d0f85 0x20543ba4a07902a) (w 0x1e5c3e0874e9413 0x28362218a0b8442 0x1882503ca070ed5 0x1c8c3a24a0f84d2)) (q (w 0x284634c86348e8b 0x73c509c10d13e9 0x285e1eb887c942b 0x286644482851119) (w 0x273250dc11d0a61 0x6ba50ec65b0cc6 0x72c4164a1f82c6 0xcac0084a21839e)))) (q (q (q (w 0x20143b24a23842e 0x88418e87470ecb 0x289e1c48364944b 0x1b52212c3d90849) (w 0x3fc0d84a2986a6 0xd1c1964a2b8392 0xa8c1528704945b 0x28c65048782945f)) (q (w 0x73c1ec84270776 0x250c2c689529467 0x19143404a359282 0x1efc3fb8792946f) (w 0x17f251cc5850886 0x1ae43514a3b8492 0x10a44f681b0947b 0x202c40687c4947f))) (q (q (w 0x290e30a86e49483 0x2916207840d1111 0x2022523c1f51131 0x1f2c3e44a498e4a) (w 0x1dba525c7890f93 0x20343c2471f8e3e 0x2936214876f9016 0x1f0c527c8150f69)) (q (w 0x294e390877a94a3 0x1cfc3bbc80d0eed 0x294e52987ba94ab 0x2022462c8c50021) (w 0x237c0084a57949e 0x22e645c801094b3 0x42464c8c90021 0x166c22848b5916a))))) (q (q (q (q (w 0x10143824a5b8b3e 0x8c411985e50bce 0x60c005818094bb 0x60e40a876a8303) (w 0x1b7a3b5ca0706d1 0x60c3c14a5f93f6 0xef2531c36914c3 0x1c843b84a65861a)) (q (w 0x29a63a1836914cf 0x1d043d6c7ff0f59 0x1ea2536c52514d7 0x29be3fc87a9902a) (w 0x42538c71f0e81 0xe244c748b19162 0x1142539c93f1212 0x14ec48d4a758b2a))) (q (q (w 0x202a53bc90d1212 0xebc0a54a79901a 0x1c86390874294f7 0x24344a183891361) (w 0xc7c38b87668e87 0x230411a47178e9a 0x1e3c22148c1930a 0x17942f3870494fb)) (q (w 0x272446f823494ff 0x228c32f889291bf 0x198433586089503 0x253432f893c9507) (w 0x88438e8750950b 0x110c19f8a0a8e3b 0x1d4606e8564867f 0x2402505c6b90dd1)))) (q (q (q (w 0x292c2144a87882a 0xa16142863a9513 0x1db2545c0df0021 0x2a361b583bd0eee) (w 0x18da547c6b90d41 0x20343db4a918ba2 0x170254ac7ab1527 0x1ae43724a9794b6)) (q (w 0x262c30589869533 0x2a7632886869537 0x2a7e121860f0bfd 0x2a8647a860b11f1) (w 0xd5428c819901f1 0x227c334889281f3 0x224c33288a09547 0xf641eb8882954b))) (q (q (w 0x21941f488fe954f 0x21ec1f489da9553 0x2ab6336893c9557 0x27dc0d84aaf91ca) (w 0x2ace45680109563 0x2ad64b48669130d 0x1a7a45ec8bd0021 0x14ba55bc5e10bce)) (q (w 0x9a43444ab989d2 0x53c43c4abb84c6 0x1b9a55ec92f113e 0x23e255fc5e30bce) (w 0x23da560c9d50cce 0x2b0656086610cb6 0x2b0e475853b11f9 0x2b1647786671355)))))) (q (q (q (q (q (w 0x18ea563c60d08f5 0x1a22564c2a3055e 0x9ec1df4acb8c06 0x1ffc3f54acd87be) (w 0x1f9a567c7790fd7 0x2b4e3c18ad1902a 0x18fc3434ad58d26 0x1fe456586dc95af)) (q (w 0x2b6e139868895b3 0x2b76114822f0769 0x109a56fc26b0615 0x2b8e37b8ae18ede) (w 0x1db2572c4e508a1 0x2ba63f48ae7901a 0x11ea524ca490fcd 0x133c4c54aeb84e6))) (q (q (w 0x2bbe2f2865695db 0x109a578c1831011 0x28c41de4af38f06 0x2bde402870c95eb) (w 0x2be611080030e8e 0x1b7a57dc6030db9 0x152c36f46ab8d56 0x2bfe35488a695fb)) (q (w 0x1a1a3f4c80d0fd1 0x1f9c3494b0185ae 0xe244a547e78e4a 0x2bfc4544b0393b2) (w 0x1c3c386800295ff 0x1c3e35486948e1b 0x1b82582c1771191 0x2172503c369140e)))) (q (q (q (w 0xefa583c3870712 0x2c2e2138b099462 0x2c3649b827b11f9 0x2c3e470838911c9) (w 0x2bf2391c7230ef9 0x17842ea477d871a 0x282440445d58432 0x184031863c95fb)) (q (w 0x17402f863c9623 0x2c5626788289627 0x25da58bc3890855 0x191431b44cf899e) (w 0x2c6e32287029633 0x20aa58ec389111d 0xc5c34b4b1f95da 0x29d62c88a749643))) (q (q (w 0x14b2591ca6106cd 0x1a9c3834b25822a 0x1c241ab8702964f 0x2cae18b83bc9653) (w 0x1a02596c3030161 0x145c3844b2f8c1a 0x1e8e40287a29663 0x1aa44be4b338f1e)) (q (w 0x2cde2c685c0966b 0xb7c47c82dd1069 0x2ce61c6895085bf 0x114459dc5110b81) (w 0x2cfe278856a967b 0x15825a0c58b08a1 0xf7c4354b438b16 0x1dae3b586dc968b))))) (q (q (q (q (w 0x1a04343826f0c3d 0x2d261538404968f 0x1eda2afc55f0a5d 0x18fc5804ae795ce) (w 0x2d3625285649697 0x1b4a5a7c51108a1 0x2d4637286eb06a6 0xeca5a0c5891681)) (q (w 0x9cc30e4b53868e 0x1be230ec6e50dd2 0x1e3a392c7251012 0x1e3e221800315ee) (w 0x2bde37f83570da9 0x2d42111c2230021 0x174a5aac6e50bce 0x2a242df45d38bc2))) (q (q (w 0x16b422585ae9513 0x16be278852e8b5b 0x15945abc5170d3d 0x16343834b5989d6) (w 0x186e30d86e496b7 0x2d7637282730dd1 0x1c1238bc7170441 0x28142df43c38786)) (q (w 0x15aa5b0c1ad16bf 0x4040d64b4d969a 0x2d96406873e96c7 0x72c1de8a55035d) (w 0x2b9c1b34b6787b2 0x2b9e26c83170aaa 0x11fe23f84830f1d 0xefa241c5d10d3d)))) (q (q (q (w 0x18c2494b6994aa 0x6c2249c5650ac2 0x109a5b5c36714e2 0x297c2134b6d87d2) (w 0x195e255865694bf 0x1c962a987250f69 0x1b6a5b7c5290a39 0x1a0a5b8c6030d4e)) (q (w 0x11dc0214b73860a 0x182c3444b758056 0x1ede5b287b696ef 0x2d960b1855713ea) (w 0x2b2e37082d71595 0x195a5bcc3950856 0x195e34486810556 0x12425bdc14f0359))) (q (q (w 0x20f25bec45109ca 0x10a5bfc817037e 0x9605d80b7004a 0x16fa5c0c5730aad) (w 0x1fb2528c55514a2 0x2e0e3dd86910f96 0x1e7a5c2c2710081 0xc242871b0f02)) (q (w 0x2e263258634970f 0x1aec11a86490c41 0x6ec2134b8b8d86 0x299e53387ae971b) (w 0x6b45c7ca7106cd 0x148c53581b09723 0x2e5626388f89727 0x434536ca6d0359))))))) (q (q (q (q (q (q (w 0x2e6630785fc972f 0x1ac0594b9b848a 0x68c4324b9d8122 0x1bcc37a857907a2) (w 0x2e861fa8864973f 0x2e8e2b9857511fe 0x21023ccc7990885 0x4bc0dd8ba5828a)) (q (w 0x1b7c2df852506fe 0x20343fd87c50f56 0x23fc2b986f31016 0x4be35386bf0a36) (w 0x2e625d3c0390281 0x91e11a8659048e 0x2e2c2fd80370bf9 0x1b0c35f82470452))) (q (q (w 0x2e6622585d10d3e 0x1be25d4c11f1081 0x7842138bab8ede 0x29144724bad87b2) (w 0x23941ec88e2975f 0x2ece33488f49763 0x288a3d7c7cb0f5d 0x7fc2e44bb58512)) (q (w 0x23d433488e8976f 0x2eee28b85c09773 0x2ef6196800b0515 0x22225dfc4630a55) (w 0x131c4744bc1882a 0x1dce3c687729787 0x2f1629580350a5d 0x222452284151761)))) (q (q (q (w 0x2f1e1ec88e49763 0xcb25e4c3df0779 0x2ed432c82351736 0x23825e5c5d1054a) (w 0xde41274bcd86d6 0xde62e88b8b0bfa 0x17f41bb82371799 0xde411486590c1e)) (q (w 0x2e7c405880d0eda 0x2f2c31e805900c6 0x14bc07d80db0022 0x23cc5cc844b0c7e) (w 0x146c36186a7115a 0x23fc352830d0a2e 0x2ee42e8869f0d7e 0x2e2c23085fa86f3))) (q (q (w 0xdaa405c5d10452 0x1bcc07d88130ee6 0x23bc5618573025e 0x8dc12285c111c2) (w 0x183c2fd85fd08a6 0x23ac4058659046a 0x112c31f88ed06f2 0x1a9c45688f31732)) (q (w 0x1a9418685170d86 0x1afc47f86bb11fa 0x4be5dc85d10d3e 0x2d642b080631515) (w 0x1a7c3528517025e 0x22b45dc85d11732 0x2f145df412f91e6 0x114432389ea86f3))))) (q (q (q (q (w 0x2ef2405c8f3025e 0x17f401b8245176a 0x8d436a86130bf6 0x1a7c352863d069a) (w 0x192c327880b0ba2 0x22b40978451094e 0x4340d6412f91e6 0x2a2e5e188f89017)) (q (w 0x11445c5c4ab0b81 0x2e7e265881e9733 0x1fca392c47d0e49 0x110c35a87970f82) (w 0x1f1c3d68522977b 0x17f413286ea977f 0xa2c31e4bc38c26 0x2f361b686a09797))) (q (q (w 0x2f3e30982450bf9 0x11823c9c7930885 0x17ec5e8c5fd006e 0x17ec507860097a7) (w 0x2a2c5cc88ee941f 0x23bc0978b3b11e6 0x182c3724b3b9516 0x2f2e2488bca9733)) (q (w 0x14230824f0c01 0x8d419083231796 0x1a842e88bd30c1e 0x114427584e70a26) (w 0x22b459d86490c8e 0x2ee42e8812f11e6 0xe341008840825f 0x2ec259dc8e1161e)))) (q (q (q (w 0x1ae43814bcb82c6 0x2f5e5b688e497ab 0x2f6647181630781 0x1bda5a1c4871685) (w 0x58c2ab4bdb8d4e 0x1e5e3cb844297bb 0x1a7c352834d0da9 0xe540e9842697bf)) (q (w 0x7240f08bae97c3 0x14bc08a8840975f 0x2e844714be38a96 0x110a5d0c16302a2) (w 0xc2440f4b339666 0x2f960e781cd11ca 0x1eea5f3c6030d01 0x5f42b54be98f96))) (q (q (w 0x2f065e088e297d7 0xd9a3dac9f10f69 0xf245ec49f1821a 0xeea5ecc30d04f2) (w 0xf245ec88e31762 0x2f025ecc30d04f2 0x1c0a5e0c15102b2 0x1942484bed8b22)) (q (w 0x2ea25f7c6370c6a 0x2ea64728b0f072a 0x23fa5f8c9fb084d 0x15b42b98bf38e06) (w 0x2fde08688e097eb 0x1a0a5fccbe50d0d 0xa8c1454bfb8c06 0x2eec34f4bfd878a)))))) (q (q (q (q (q (w 0x2ffe25285c09777 0x18d44798bbb08a2 0x2eee0978bb90ba2 0x5341e683c111c5) (w 0x3006186827916b2 0x2f4c56186030db5 0x1de46004c0391fa 0x2f1460187fd0ffe)) (q (w 0x22b45ac80df0022 0x1a7c35d86a50d4e 0x23bc22580650922 0x1bdc5e58b808ffb) (w 0x20543e588090f76 0x2f6447187750ef6 0x2a423bac5730792 0x4bc2e886350ffa))) (q (q (w 0x23fa3ddcbbb1772 0x129447687090eea 0x23bc3dd8451090e 0x1a7c35388f31776) (w 0x18d40328bfd08fa 0x2ee454885d10d4a 0x1a023bac8ad025e 0x2040d747bb8c16)) (q (w 0x20562c585c08ffb 0x174a456c39d0dd1 0x85c19845d38432 0x93e109824e8663) (w 0x1b42366c5e70d99 0x179c36946d18bce 0x175e10c85d68da7 0x942145c2150515)))) (q (q (q (w 0x85c19942518426 0x1b3e2f386ce8667 0xcb2197c217065d 0x179c514432d842e) (w 0x1b562f386d49453 0x1962310c5e30c41 0x178c30f46598bca 0x28b610b8a2c8c3f)) (q (w 0x2bda16fc41f05bd 0x83413e4af78a2e 0x181e2ed860684fb 0x1ad2304c5db0c11) (w 0x10ec24246b58bbe 0x1ade2ef86b6890b 0xc7a359c5df0d65 0x83c18e431f841e))) (q (q (w 0xc6e107831a863b 0x138a321c5dd0c85 0x10f426f44e3887a 0x138621e84e089bf) (w 0x115a105c20b0481 0x8442e742418872 0x173e2ed8a8288af 0x2892541c1151571)) (q (w 0x10ec5c34a25841e 0x11fe21d847e970f 0xa123c009048d 0x1c6c00147198e32) (w 0x1c4638880028e37 0xa389c7130005 0x1d1c11040038e2a 0x1d1e3a482208e2b))))) (q (q (q (q (w 0x8823a4c74b0441 0x1d3c110474b8e9a 0x9863ab82608443 0x110a3a6c7910885) (w 0x1f9433744438f2a 0x1ce640687388cdf 0x1cca130c7ff04c1 0x1f2c39d47338f96)) (q (w 0x1cd63c687348e77 0x1e6a3a7c8050f9d 0x20143a94757900a 0x1c4640387108ea7) (w 0x1d323a3c8070e8d 0x1fdc3ec474d900e 0x1c4e3fb87128f1b 0x1e4a3a4c7f70e91))) (q (q (w 0x1f8c00147918fee 0x1d2e3f1874a8007 0x1eca221c7e30885 0x1f0438c47938f82) (w 0x1e563e087968e33 0x1c6a3aec7810eb9 0x84c008471b8f02 0x89e11380108427)) (q (w 0x4210cc2190021 0x85400842098412 0x85e10b8010842b 0x42112c2250021) (w 0x232c0084781910e 0x1e6e46b80108f2f 0x423d9c8d30021 0x236c00847c190c6)))) (q (q (q (w 0x1f3e46780108f97 0x8d2008c81d0021 0x3411a40098012 0x3e0078234801b) (w 0x8d62ec843f08ad 0x2bda22bc5e10bad 0x179412345d78bce 0x14fc29b8794848f)) (q (w 0x14fe17f828a8a6f 0x8bc3ecc24d0659 0x13e422f828b0c02 0x1f8e07182170792) (w 0x23cc3ba8bff1679 0x2ee409785d10c6a 0x85c22f84f88fcb 0x1ddc1de47f781c6))) (q (q (w 0x8a430f86888fff 0x2f22402caef0556 0xdc4516480782b2 0x340048216901b) (w 0x218e2b685c6903b 0x1a82443c3d7084d 0x1a1a465c4f901c6 0x19445a348cf8956)) (q (w 0x235e20c888891a7 0x1da246dc7b7035d 0xf641de4af78e32 0x1b7c5378522967b) (w 0x2eee0a783bc9773 0x1ffc39f4bc987ae 0x2f2e0a8880a8fff 0x1a925abc51116ad)))))))) (q (q (q (q (q (q (q (w 0x23a25ecc6a10a26 0x23da5fec8f70cca 0x1f963f28c018cca 0x1a0434482ab15dd) (w 0x1f963f288e89807 0x6c408581070e35 0x301e1f3871c980b 0x56437c8a570aad)) (q (w 0x2e62604c3df0af2 0xe542134c0b8d76 0x80c5cf4c0d87b2 0x2e7e0fc8b9e981f) (w 0x1b82608cbab0851 0x180c4fdc42b13f6 0x304e343868105ae 0x3400780091565))) (q (q (w 0x305e26986a2982b 0x5445b14c19861a 0x8040fd884110ca 0x2dc43404c1b8376) (w 0x3076305865696e3 0x1a2431f82d71821 0x2fda608c60b0d02 0x238a5fbca450816)) (q (w 0x109c43283d902ea 0x117c2994c1f96da 0x308e3c584269843 0x148a612ca570aa9) (w 0x15040808555152a 0xde44754c2789b2 0x21040a88c271853 0x14440f782011112)))) (q (q (q (w 0x21942e487e511f6 0x15b42c488ed0b3a 0x309e479845111fa 0x109a615cbc10aa9) (w 0x13646144c2d9752 0x1bdc4048a4f1856 0x144461388e51552 0x21943f288fb0d52)) (q (w 0x23b42cd88ff0b3a 0x114447e856d0b12 0x132c4744c2791e6 0x14ba617c203103e) (w 0x30ac26c88eb185a 0x204c404878b149e 0x30bc4728aa90dee 0x1aa443285c90376))) (q (q (w 0x23ec47e856d11fe 0x167428888f90fca 0x11442cd858911da 0x40c5dc4c2b91e6) (w 0x2ec460d88e49773 0x1d1440486f707d2 0x13642aa87bd149e 0x17cc5f74c1b9782)) (q (w 0x29e4379863f0d02 0x6b4332873f11ee 0x23a407d81b51112 0x306c475852b0a5e) (w 0x23b42e481bb1782 0x23f43548c271856 0x166c47f85110ada 0x11442c4859d10ca))))) (q (q (q (q (w 0x306e3f288fb11e6 0x2f045b687b50aa9 0x23a2217c42f11ca 0x10ba5e0c8f90cbe) (w 0x13641bf85c90376 0x1f9447d86e91852 0x162447685110ada 0x1674432859b11fe)) (q (w 0x114428b8bc11732 0x1552217cc1b11e6 0x309437b4bc18f6e 0x155260dc3df02b2) (w 0x309637b88070d1e 0x1702613c9ed084d 0xc5c5c84c29885e 0xfa452686f69857))) (q (q (w 0x1c1a526c6a90af2 0xa9432c4c2d87ea 0x2e92618c63d185f 0x23941bf8ba9072a) (w 0x2ee61c68bb8974b 0x150408081c51725 0x30d63228c009867 0x1f8261bc64517dd)) (q (w 0xa7461cc6430f2a 0x30f63eb86089877 0x18c5594c3f8e8e 0x2f142b0856501b2) (w 0x310e2728c418a5e 0x31161b3868f0dbd 0x2de2623c0811865 0x1d0439e89f90f06)))) (q (q (q (w 0x2c9408e8ab296f3 0x306e2bc8c1a964b 0x1592624ca790de9 0x1b143814c4b829a) (w 0x313e269852e989b 0x30962bc81591849 0x31460a885790aa9 0x2fce35386a917e5)) (q (w 0xb5c2188a4d11c9 0x197c47c81bb0d0e 0x168452d886511fe 0x23a461488f30956) (w 0x314e3f288fb11da 0x210262ac3570e11 0x7e40fa881f188e 0x315e1ab86d0988f))) (q (q (w 0x172447e8c530b81 0x2e0e5c1855298a7 0x6940d080d301ed 0x316e32f88f898b3) (w 0x27e45f3cbe70db5 0x317e2a98c5d8f72 0x315e3818c570e11 0x18da630c4a50c69)) (q (w 0x1a645d184030516 0x15d45fa870910ca 0x11f462f4ba38ada 0x23cc2e88b4698bf) (w 0x2e8c62f4c63825e 0x318c5f786350916 0x2ff4097877509a6 0x2e8e47d88ed11fa)))))) (q (q (q (q (q (w 0x318c58d8c6117dd 0x1a9c33288f7025e 0x23ec47f88e91746 0x2ff64798c149747) (w 0x2ff460ac60f0d01 0x1c243608c5f8806 0x21942b6865117ea 0x76c5444c638aea)) (q (w 0x138659984e098cb 0x2ff25d1cba31515 0x1a0458d860f0d82 0x18dc2528281168e) (w 0x4bc4798bef0c6a 0x19a460a88f498cf 0x2194365840317fa 0x15d45fa8c570e12))) (q (q (w 0x23a461a868d0ada 0x12d42904bf591de 0x154a60ac7b90f5a 0x305660a8c358966) (w 0x23ac26c8a8b17ea 0x317a545c8e911de 0x2c6c62b87090d96 0x199447a88f70c8a)) (q (w 0x131c47c8bf58cd2 0x23bc2b6857510ca 0x182262fc68d11d2 0xd545d24c6984be) (w 0x180c3828bfd0dc2 0x1a9c18383090602 0x31743438681103e 0x23e43dc89f90992)))) (q (q (q (w 0x2f9c47e4c6b898e 0x2ea41b34be78c8a 0x106452280fb11c2 0x1c145d088890a5e) (w 0x27e45f386a70d1e 0x23f43e687c70ee6 0x21025d4c4d30c8a 0x23940f0852f0236)) (q (w 0x207c5f283091112 0x31b62df84c90d0e 0x9e41e083c311c5 0x11f4353868f0c76) (w 0x1c8c4fc855717ce 0x31b43e687c71752 0x19146358c3509a6 0x131c47c866511ee))) (q (q (w 0x23a44778a8b18be 0x30521e1c8fd11fe 0xf0c5d14a8b89b2 0x14ba1e1c8ed11de) (w 0x169c2284ba38236 0x2f9e3848ba98b4a 0x73c43288e507fe 0x1c1262fc8f30386)) (q (w 0x10ac1e88ba506b2 0xc045fe88e50852 0x207c16b83070612 0x1a025d2c4c90d0e) (w 0x154c23e86350be6 0x2fcc2d38bee98d7 0x1fac34b86950b9a 0xc5c4328c6b0f72))))) (q (q (q (q (w 0x238447288e303b6 0x134c20c8a45082a 0x222408d8ba30a62 0x2fce32288ed18be) (w 0x5445d08be710c9 0x12ec0d74ba191e6 0x23dc3228ba10aae 0x1d1432f88f90cca)) (q (w 0x31ae3e18a4f0f9a 0x18d4636c5cd0d2d 0x2384471847d062e 0x134c20c84150aa6) (w 0x2b4463588891746 0x23dc32287c3149e 0x31be32f88f90cca 0x134c5d08ba31111))) (q (q (w 0x12cc52785530aae 0x19145f98ba50f06 0x199447a88f911ee 0x23a42db86690cbe) (w 0x152c4208ac311da 0x11f42a94ba191fa 0x1dd42e884d30c6a 0x1a1c1538708974b)) (q (w 0x122c252828b17e7 0x2fbc63386370c6a 0x23e447b85d1025e 0x19a432f866511ea) (w 0x2e8447d8c6791d2 0xf0e47f88ef0786 0x109a5d0c30117f9 0x37427e4c7183c2)))) (q (q (q (w 0x1164639c5310a56 0x1bdc14e864298eb 0x1f7c3214c778de6 0x31ee30685fa98f3) (w 0x236c2ab4c7d88b2 0x7a4432888902a2 0x207c30683c303e2 0x12cc25b84c90d02)) (q (w 0x16d447f86450b7a 0x23d426388f90aa2 0x210433288f70cd2 0x155263fc8fd0a96) (w 0x3ec2974c8189a6 0x204c3a281b11907 0x134c5d1888918ee 0x1f7c3e882351706))) (q (q (w 0x12dc25f87910f2a 0x239c47885bd0966 0x31fc35486690cca 0x2b0c2a18547098e) (w 0x16f647e854b1082 0x23da5c1c11f049d 0x31ba63fc665146e 0x222463f860d18be)) (q (w 0x199447b86451746 0x30d4269866911ea 0x131c47c87c3149e 0x2cbc47a4c5f91fe) (w 0x6d42974c6f8cd2 0x31bc1e18c6b1112 0x23dc47f86450aa2 0x317c4208baf0cca))))))) (q (q (q (q (q (q (w 0x1f0c5278c3509a6 0x2ebe26388f90b6a 0x6ec340860d0785 0x2ebc32285b50b7e) (w 0x131c47c855111fe 0x199447b866911ea 0xf0e2de8a8b11d6 0x135c12f874d1879)) (q (w 0x27e42a986db0dbe 0x2ebe404880f149e 0x31743c884d70aa5 0x1bcc63b863f0fbe) (w 0x12cc26184bf175e 0xf0c35486650cd2 0x23e447e88e711e2 0x1a4a1e1c5bd098e))) (q (q (w 0x2fd443245bd846a 0x15b42b9857511fe 0x1a3426388f90786 0x2ebe22c85fa8787) (w 0x2ecc5fac5d118f9 0x23dc47d812f186b 0x11d43404c3d8cca 0x319c5fa88f498bb)) (q (w 0x2e542a888ff0cd2 0x23ec561866511ee 0x46c2984c5f8786 0x28a41ac814698cf) (w 0x2ff401483230d42 0xa8430786010516 0x1a1c340845f023a 0x122c22584f51566)))) (q (q (q (w 0x2fd431a8bef0eea 0x19a447a8a910ba2 0x23dc61e8c5f0dde 0x23ec56185510cca) (w 0x23f42a588410786 0x11642984c5f972a 0x31be16b842a98d7 0x2ca63fc3090d11)) (q (w 0x180440f802f0052 0x16fc22f84c90376 0x122c25487c51566 0x17445d286351526) (w 0x13d4228866911ea 0x30f4479877509ce 0x23e41e188fb18be 0x23e447d8c35098e))) (q (q (w 0x2e9660083c3098e 0x2ecc61ac5d117bd 0x23cc322812f088e 0x131c47c83c311f6) (w 0x2e944758c1509a6 0x23d261ecc0118be 0x11145f786690ba2 0x134c47d85510eea)) (q (w 0x23ac61e8c01182a 0x2e9662f83c3174a 0x1ad260ac5d10c69 0x1a7a61ec6e10682) (w 0x2fd447b4c5f89ce 0x317e35f8c5e990b 0x30da61ecc3d0db5 0x318c33288f70ba2))))) (q (q (q (q (w 0x23e447d855111ea 0x15cc47f83c3098e 0x14c21e1c669174a 0x11642ff4ba5823e) (w 0x321e36086a098c7 0x1c0a644cbf711c9 0x8825b8c8fd16e2 0x10ac19a83e50726)) (q (w 0xc1c4728bfd0852 0x22ac47882d70612 0x149406484e29917 0x18345004c8d8a42) (w 0x31745004c8f825e 0x121c5fe84510c1e 0x305415183570d7e 0x191438487031522))) (q (q (w 0x12342b34c9191e6 0x13dc5598c9382e6 0x323c223845d17be 0x32442e888f3025e) (w 0x323264ac66511ee 0x2cce25a84c31666 0x23cc22884eb0ee9 0x13dc22e8ab2992f)) (q (w 0x111c3068bdf1402 0x30540328487192e 0x160c4328c951522 0x23cc2e88c9111fe) (w 0x326633288f70ada 0x1a1c40f83011915 0x1efc2c384c90b76 0x239c47887910f2a)))) (q (q (q (w 0x200c3c584c3093a 0x23f447f864516e2 0x1b7a2c3cac30ada 0xc6a5b8c6db18d2) (w 0x23941ec842b06be 0x31a619c82d70612 0xd7c5fb8bc70635 0x307c2b2431b8672)) (q (w 0x134c26d831b1912 0x12d42dd85210a4a 0x29e434986f50ada 0x1fec3c587a915a2) (w 0x8d45b888030ff2 0x1e543eb87d10ed2 0x19c447388f10e9a 0x199431f86a90afe))) (q (q (w 0x23ec56188eb0986 0x23b464c858711fa 0x19a447a866511ee 0x31a4349431b8786) (w 0x1fe43c58ad10852 0x1b6c11a88e51006 0x136c3e887690612 0x1e5440f860305ae)) (q (w 0x1a0434385210a4a 0x12d426184c90b76 0x15fc33288e711e2 0x23ec56188eb0d52) (w 0x23b464c858711fa 0x19a447a866511ee 0x2dc218dc31b0786 0x130c2ddc74d0fae)))))) (q (q (q (q (q (w 0x1aa418d87a90ff2 0x326447d85870afe 0x2b0c47e88e711e2 0x23dc33488f50ce2) (w 0xc6e1e188ed0cca 0x23fc3228c9118ad 0x23dc18d84ff0af6 0x23b433488f50cca)) (q (w 0xc6e5ca856d0786 0x1a4c34880cf09bd 0x16ec3fc8ad1019f 0x161e53e87a30d52) (w 0x1da62788bf50ee9 0x1e542c387d10469 0x191c24386348b0f 0x15fc2618586978f))) (q (q (w 0x23ec28f88e711e2 0x23e433288f70ed2 0x23b433488f50cbe 0x19146218c568b0f) (w 0x23fc2bd858697ef 0x23e447b876917ee 0x19a432f866511ea 0x15b41e188ed11fa)) (q (w 0xfdc006431b8636 0x23e45fb88f68b0f 0xc6a60fc65f0cca 0x13c4620431b8b6e) (w 0x1fec53c8c768b6f 0x1aa43c885bb0fbe 0x2dc43c687de9883 0x29e43fc878d98ee)))) (q (q (q (w 0x135429087ab0f52 0x12d426184bf1882 0x1f7e35486650cd2 0x1a1c40f860f1741) (w 0x315c36584c9146e 0x1f7c47f86451636 0x19a433288f511ee 0x23e447e88e711e2)) (q (w 0xc6c26388eb0d1a 0x31063068a369743 0x23dc47f8c4394ea 0x19a433287df11ea) (w 0x23f447388f111e6 0x23e447583c311da 0x1f7e5d0831b098e 0x19a42dd8a6f1665))) (q (q (w 0x1f722ddc4bf0986 0xa7419e825f0e3a 0x1bdc36d86df16e2 0x1ea453c87f90de6) (w 0x30d426985210f56 0x12d433485bb09fe 0xc04145425f8986 0x305434380650792)) (q (w 0x70c5d8433d9522 0x18fc64a86f910ca 0x324447f831b067a 0x19a447a866511ee) (w 0x1f1c2df83c311da 0x2ccc3d587ad14f2 0x97c35386af0d42 0x23cc25f84c9103e))))) (q (q (q (q (w 0x23f445588e711e2 0x324447f85d111d6 0x131c47c866511ee 0x23d43ef88fb0636) (w 0x97e1e188ed0cd2 0x183460a8487192d 0x207a19eca01191e 0x6ec02b805d0166)) (q (w 0x11742df8ab30992 0x1eb409787c708ee 0x156c2908c150c7a 0x114c2e884d309ee) (w 0x1dd43228c5c825f 0x97c5ab812f186a 0x23d447b85d1067a 0x23ac47986690cca))) (q (q (w 0x23ec18d84c711f2 0x4be1e188ed0fbe 0x31fc5f288d7161d 0x1e3212fc6030d12) (w 0x1f143e38a7913f2 0x97c36f45bb8d52 0x18fc5fc425f8db6 0x29e437b86f31762)) (q (w 0x16ec2df825f0ff6 0x130c25f84c9103e 0x1da447d86a911f2 0x19a447a866511ee) (w 0x93a12fc8ed11f2 0x310c60f45bb8066 0x23dc3b4825f11fe 0x23cc334866511ea)))) (q (q (q (w 0x97e47c88ed11fa 0x1da659f81730b65 0x97a3c6c4590a55 0xf0c097831b098e) (w 0x1bdc52085be825f 0x30d4223877484bf 0x292406747df91e6 0x1f843d1823518ee)) (q (w 0x12fc3ca8a7d0fa2 0x151c47388f10c46 0x1aa433885430a76 0x2ecc47d8c010bd2) (w 0x111422387688ff7 0x30042788775091a 0x16dc5f18bc51566 0x16d437787fb09e2))) (q (q (w 0xf0c4768ac30636 0x2e0a18dc8fd025e 0x286c29885ff04c6 0x29d422c860d0d0e) (w 0x1da632288f317ee 0xf1c3bac2a30515 0x14b21e3c5650e12 0xf1c53a8c5d164a)) (q (w 0x156c62b43c791e6 0x18dc24683c709ca 0x19143b485d50c6a 0x152c4208ac31802) (w 0xf0c47688fd025e 0x2eca1e3c31b11fe 0x16dc2958a7508b2 0xc6c47f83c709e2))))))))) (q (q (q (q (q (q (q (q (w 0xf0c4768ac311e6 0x5cc59f412f825e 0x4be0978b948637 0x17f213bc03d04ed) (w 0x16fa1e1c60108ea 0xf5c63243c7977e 0x30542528bee8a5b 0x117c29845b78ba2)) (q (w 0x191462e852a8ed3 0x2fbc34c87048ff7 0x159c07084fa903f 0x162c2438b4309f7) (w 0x170447748d78896 0x70421448f1825e 0x102c20c88e51112 0xd9c59d85c89483))) (q (q (w 0x13c3e88719021e 0xeec1de84db046a 0x238418b86950d26 0x183434482d71482) (w 0x19a432f88f511f2 0x1e2c3b9872315a2 0xf7c37b88131012 0x239c2b6858f10ca)) (q (w 0x23f435488eb1156 0x30a4478812f11de 0x23ec09788ef11ae 0x23ba087c62311fe) (w 0x222226dc12f18a6 0x22ae2e481e7188e 0x23b426c8c1b10ca 0x23ac09788ef021e)))) (q (q (q (w 0x23f447f88fb0d52 0x29be0fd85c6821f 0x43e471810f1801 0xb5c37c876f1481) (w 0x1a2455d824f0c7e 0x18341e18c5d08ba 0x2ecc1ef85d1067a 0x21942b68c010fca)) (q (w 0x23bc08788f10b1e 0x316c47188ff025e 0x1f7c26988aa8edf 0x16c45d988eb11fa) (w 0x1dbc3efc4450b82 0x4bc47787e5088e 0x13e2087cc01021e 0x136a3b7c4910016))) (q (q (w 0x4bc4778c2911ae 0x2cec5eb44db9802 0x17240dd84110812 0x18fc37988130f16) (w 0x21945d9860d0d02 0x23bc478856d0b1e 0x23f447d86a9025e 0x235e08788ff09b6)) (q (w 0x136447888ab0b61 0x23ec47588d711da 0x4bc477844511fa 0x93a26dc4db088e) (w 0xf0c22e88ab9576 0x10445d985d1067a 0x300409788ef0fca 0x1f7a087c4db021e))))) (q (q (q (q (w 0x23bc26d87e5088e 0x316c600810f025e 0x21945548be0821f 0x11ec09c85c8867b) (w 0x23e430684590a62 0x19a432f884111ea 0x1bdc409878b067a 0x162c217858f1552)) (q (w 0x23bc08788f10ada 0x23ec35488e5025e 0x31d209cc8fd11fe 0x314c5d9833d888e) (w 0x4e409788ef021e 0x4bc2e488ee8273 0x199464288f4885f 0x183460144db8cd2))) (q (q (w 0x3ec627458b888a 0x4e426d87e48fbf 0x136e09788ef021e 0x13c4295845913d5) (w 0x21945cf85b090cb 0x23c421784db11f2 0x4e43f28445088e 0x4e609788ef021e)) (q (w 0x10be614881518a5 0x23ba26dc4d30d29 0x16ea217c12f085e 0x17fc298840b1576) (w 0x19a447a860d08b2 0x43e09c810f085e 0x23bc09c8c0f0b91 0x43e08788f9025e)))) (q (q (q (w 0x175209cc65118ad 0x191451b8bef0c1a 0x199447b8c5b085f 0x23c452d859f0b1a) (w 0x4bc477810f11e6 0x23d462088f68b77 0x43c432c6690cca 0x4bc47785bb0fca)) (q (w 0x219447c410f98b6 0x164c228412f8cbe 0x12ac61745bb8b2e 0x9f2432c6350c7a) (w 0x1da246bc7490eb2 0x19143dd48e3824a 0x17ec01b824e91db 0x1bac1b988ef8bfa))) (q (q (w 0x1a021b9c5fd1786 0x185422848f18c8e 0x23fe030828a91fb 0x290631a863d0c9e) (w 0x1da2554c611175d 0x312c4054ab3824e 0x145c5a84ac389a6 0x2c963058b99161f)) (q (w 0x2cce223861516a1 0x158259dcb4f06f1 0x2b2438444fb89f6 0x192c2284b438c9a) (w 0x2e561d786ea9707 0x15925cfc3d9084d 0xf642144ba182de 0x1b1c1cc86e6975f)))))) (q (q (q (q (q (w 0x2e262438b889763 0x1a225dfc3ef0e0d 0x19245fe8bd784d6 0x2d4437586c90d02) (w 0x23d447c860b1732 0x43c47986690cbe 0x23e61ab86d291e7 0x19345a8c4030e11)) (q (w 0xe861d086ea97c3 0x185c341826b0dd5 0xf40a44be38c8a 0x2fde3018a3697cb) (w 0x2a825fcc56d0b81 0x316a550c6690cbe 0x2ecc479810f11da 0x2a5e19e8a9691e7))) (q (q (w 0x23ba479c8f31801 0x13dc3524bb39786 0xdce2e883729803 0x3042607ca7517a9) (w 0xabc3834c1f87b2 0x30be07f81ac9853 0x310e25584a70ac1 0x23da623c56d0df1)) (q (w 0x199455088f506e6 0x43e08788f30cd2 0x1c12479c06f0161 0x232c34f48f58ca6) (w 0x23de2e88aa89197 0x1142554c3df1849 0xa941454c258c8e 0x283612a8a0c98a7)))) (q (q (q (w 0x1d8617687470ec1 0x1ada62dc51308a1 0x319634886970676 0x1a1a634c64d0e09) (w 0x31342284c758602 0x16ec2b34c4d94ea 0x1484010824098ef 0x1aa437b40218a46)) (q (w 0x280e50185be990b 0x1c72644c4470b55 0x6c2645c2e505d2 0xcdc5124c8f821a) (w 0x1e543f986b2944b 0xd161a285091923 0x325627386bb0d3d 0xd1637c83450de5))) (q (q (w 0x14ba64bc4a70d01 0x182c1b94c9989ea 0x1a1c15387049937 0x189c1dd4c9d8ca6) (w 0x201264fc3d90df2 0xd241964805894e 0x300e64b8c029943 0x2dca402c805168d)) (q (w 0x19143434b738c1e 0x2d3e2528b4e992f 0x17fa651c7950fe5 0x13dc5d04ca5849a) (w 0x329e3d787ec9743 0x1baa09cc44b0271 0x17f2654c6130762 0x98c1274cab9576))))) (q (q (q (q (w 0x32be53286a2995b 0x6e2658c4d90a45 0x1aa452f4cb382ce 0x40426c8b92996b) (w 0x32e61fb819a996f 0x23a265dca53077d 0x1b1c374410f821e 0x32fe07f8b64997b)) (q (w 0x1c1a660c0ff16d5 0x1b043824cc38d82 0x331e2548074998b 0x283a664c1590aa9) (w 0x3741094a0f8ba2 0x13244834ccb8066 0x24543328906999b 0x1284285833e999f))) (q (q (w 0x62c0c482590532 0x33460b388b0867f 0x2462669c4cb1041 0x160c5444cd58d46) (w 0xe5448d4cd787d2 0x336e265890699b3 0x208266ec11b1085 0x152c66e4ccd999a)) (q (w 0x33762da891b14ee 0x1be266fc5d10c79 0x5a46684ce187be 0x2eae5d58bae99a3) (w 0x335635386a919a9 0x338e0ad815f0e35 0x33961c883e3084d 0xf8c21383410ded)))) (q (q (q (w 0xb6416d87148683 0xf645848bae99cf 0x5740b0871899d3 0x16842ce845082bb) (w 0x14b2676c5c119d7 0xe3c213452d8aea 0xb6c110438f87a6 0x344584cef85b2)) (q (w 0x1a42678c911001e 0xb2c2ff4cf38d52 0xbc1668cac99eb 0x32b60048cf0859b) (w 0x2a2e2b98a8b120d 0x241a678c081120d 0x238267bc9130cd2 0x197c4834cf98cda))) (q (q (w 0x171c4864cfb922e 0x210c606890299fb 0xb243434c0d9236 0x2d2c2144cff8c76) (w 0x189c37a4b4b8df2 0x340e1a781409a03 0x34162b380e10ac1 0x17f2683c4010e0d)) (q (w 0xf6465a4d098486 0x343632386869a17 0x32b261ecca31879 0xfec1fb8ca39222) (w 0x68406981a4995b 0x9d423c802481a7 0xaac3844d0f8176 0x9a41284d11854e))))))) (q (q (q (q (q (q (w 0x30542e88c3084a3 0x22c45118c009863 0xc8c35e86a09a27 0x345e15386869a2b) (w 0x34661d283ab1945 0x218268dc151035d 0x29d42b24d1d83b2 0x2c3e58786e49a3f)) (q (w 0xda2690c3170d25 0x1a9c1bf869115d2 0x14c2691c6e50dd6 0x281a692c52b1996) (w 0x17ec3008603046e 0x349e1788686940f 0x10aa694cb090851 0x36c10b4a6394c6))) (q (q (w 0x34b61a6832c9a57 0x20b2697c6a50d3e 0x13c43524d318996 0x1a7c1a686a49a67) (w 0xcb43524d3589e2 0x298a69bc4f11a6a 0x9a41274a63870e 0x10a269cc5fb0c02)) (q (w 0x2c1269dc3d703ae 0x116469c4b0582f2 0x18f462986349a7b 0x34fe22c845098a7) (w 0x1c1c38284ab0b55 0x350e56786949a83 0x27126a2c3170d29 0xc5c1b24abf957e)))) (q (q (q (w 0x10fc2ec8af89a8f 0x352e23a85309a93 0x2d741a784350765 0x1bfc47c44358dd2) (w 0xbc01886008dff 0x353616e8bae805f 0x353e0b585990acd 0x6226a8c60b0bf9)) (q (w 0x1a02073c15501ce 0xfcc38241558c2a 0xd1c2f1881d0c9a 0x1ba45ae86e5145a) (w 0x1ae4350869f01c6 0x18dc253863c9aa7 0x248c26588229aab 0x3566263893c9aaf))) (q (q (w 0x23440d4d5b9286 0x1fc41440838106 0x250a041c0831126 0x131c4a64d5d898e) (w 0x358608685229abf 0x25326b1c0710175 0x7344124d5b9ab6 0x22626b2c943111e)) (q (w 0x53c4374d67898e 0x21f26b4c9231126 0x35ae49988a3029e 0x2ac26b6c5830b7d) (w 0x192431b4d6f81fe 0x142308d389ae3 0x325427584130922 0x35546b8861d08a2))))) (q (q (q (q (w 0x207451682810c7a 0x178c5ae86e9068e 0x1a8434f80e30dca 0x2ec5108d64992b) (w 0x4345b54d738376 0x28b420989ea9aeb 0x1844350869f01c6 0x28b41408d71192a)) (q (w 0x2d743748347103a 0x1a7c07186e50bc6 0x2344474c958d42 0x243cd4d77927a) (w 0x22d26bcc9c1001a 0x35ee496800d0012 0x208a6bec4cb1265 0x3c6bd4d7f8992))) (q (q (w 0x2400687809af7 0x360644e800f113a 0x22e26c1c4cb1035 0x251c004800d001e) (w 0x1a845ec8a289b0b 0x280e50186de9b0f 0x9941a3836f0769 0x362e1e184609b13)) (q (w 0x17f26c6c5d10c01 0x144427c4d8f8ba2 0x2cc659886d09b23 0x1c0a01dc03b0285) (w 0x13244914c299852 0x349a6c9c8231252 0x193431b4d958ca6 0x1b3a6ccc27f1b2f)))) (q (q (q (w 0x132426746cf9662 0x25ac263899c899f 0x355e6ab89329663 0x366e494857510d1) (w 0x25326cec6450d05 0x131c41a4d9f9ab2 0x1b8e371868a9b43 0x212a6d1c689122d)) (q (w 0x132441c4da5898e 0x25e26d4c97b1b4f 0x1ae43824b35966a 0x36b62e686009b57) (w 0x305a6d7c03d0171 0x34c44d64c178d4e 0x36844144d3192da 0x34c669884cf899e))) (q (q (w 0x368622284470b61 0x36c62978bc50251 0x36ce04b80930f01 0x35c26dac2a51b01) (w 0x5cc2b34db784fe 0x36ee0dd85c89b73 0x17026dec26b0d05 0x18646554dbf96ae)) (q (w 0xc041838d809957 0x370e01f81429b83 0x80c2e44dc583fa 0x191462a8b1a9b8f) (w 0x3726305868298ab 0x1c126e5c06302fd 0x22826e6c6c707de 0x2e646e7c89f0cc6)))))) (q (q (q (q (q (w 0x37366e686450d8e 0x1a226e8c6c70dc9 0x2f5c3754dd385ea 0x37346c08bd78c2e) (w 0x17f4331889e9b9b 0x1bac450845704ca 0x2d7435c861717c6 0x375e52d87069bab)) (q (w 0x3a4235853d09c1 0x6242df83170942 0xef466480e70316 0x282452787390f92) (w 0x109c3c187850f12 0x225c43083d702b2 0x1c1c2b68a751752 0x222c6eb889903c2))) (q (q (w 0xea41cc888f107e 0x22741bf834f074e 0x1854363889b1122 0x3a6322870481cf) (w 0x1b1c6e880e70dd1 0x37344468dd51b02 0x3736316855681cf 0x1eaa6e8c4810aad)) (q (w 0x5d42b24dd594f2 0x31cc00384629baf 0xdb4374446389fa 0x18bc64a86a106db) (w 0x17445e68c949bb3 0x224c2e08d66979b 0x15cc44b4ddb9146 0xcb40058c529bbb)))) (q (q (q (w 0x36046efc2450486 0x1a7c35286bd176a 0x2f0c6c04de18ba2 0x379630985fc9bc7) (w 0x17f26f3c6611145 0x2ed46c0860f1bbe 0x305431e8c31054a 0x68c4304ddf8ba2)) (q (w 0x196460482b1055e 0x23ba6f4c8a90c7e 0x37ae114827f0c42 0x90c2fe860f1501) (w 0x1942e88d810516 0x37be29784609bdb 0x8a413f88ef08ea 0xc9419480db1bda))) (q (q (w 0x37b62e8800701c6 0x1c2434382a71b01 0x105c1454df18c1e 0x37c43108df38452) (w 0x2f7c46586c1065a 0x16dc248844b0fee 0x117c5e98631113a 0x1946f6878108ba)) (q (w 0x19b44444df18ba2 0x37cc6c0827f1beb 0x13ac34f86c3065a 0x11746f8848708a2) (w 0x174444e8ded0f02 0x11426f6c0651126 0x174444e848716b2 0x1fdc3848bde9be3))))) (q (q (q (q (w 0x37c42db84910896 0xf1451183cd08ba 0x18c42e8889d1bda 0x1c27c43c580ca) (w 0x13d43c043cd88c2 0x121c1e647f788be 0x13dc3c04ded88a2 0x37b4222845d17de)) (q (w 0xf143528bd90fee 0x174444e863100ca 0x13dc2468780878b 0x2a023b7c76f1be3) (w 0x1dbc5ef8df38c8a 0x2274223845908ba 0x17441e28d550c6e 0x1c06d8dee9bef))) (q (q (w 0x8a46b886209bdf 0x1e0422f824717a6 0x1a7c36186bf1bde 0x2f6431b848d09d6) (w 0xf146aa8df708a2 0x23ba6f7c5d1113a 0x37a44468413064e 0x18dc6c08d710c42)) (q (w 0x35542288bd916ae 0x37d26fcc5d1113a 0x196430785fd0486 0x1b0c28d8df90452) (w 0x11842738c5f0d3e 0x225c248800500c6 0x35546fb84511bde 0x227423e83c50c6e)))) (q (q (q (w 0x377a1e2c8930ba2 0x139c62f869f0d86 0x377e2e8844b17b2 0x191c4518b8b1acd) (w 0x142308ddf08a2 0xf1460a8893113a 0x377c5c18bde9acf 0x174444e845f0fee)) (q (w 0x2f7a5c1c3c5182a 0x174422883cd0c96 0x223c2b98bac879b 0x36fc206838d1132) (w 0xa2c4458147107e 0xc841a3834b111a 0x18fc45482470646 0x112c31e8c15054a))) (q (q (w 0x30f25d6c5d117b2 0x1ea43fc84c50982 0x51c41f85410a42 0x1a7c13984d30a2a) (w 0x191435f88a30c42 0xf3427f8bad0dde 0x1184301802b006a 0x359c5c1889517a6)) (q (w 0x226c448889d112e 0x224c22985d10d1a 0xf361e28c15114e 0x1a7c36186bf048d) (w 0x360a123c44b09d6 0x228c310826f016a 0x91c2288bc7095e 0x2f4c230802f0056)))))))) (q (q (q (q (q (q (q (w 0x30541528893113a 0xf342e883c50c7a 0x2cfc0308b82848f 0xf1431e83cd048e) (w 0x1a2445142478ba2 0xf3605a881b0996 0x18f444982871be9 0x15a2260c5d1078a)) (q (w 0x1a945ef80df0df6 0x2ee2262c4f70d3e 0x51c41f84cb8a82 0x1a942698ccb01ae) (w 0x90c4458c530656 0x1b046c08265048a 0x174431e8c15054a 0x104462945698d4e))) (q (q (w 0x15045dc888b0492 0x332c06b8147107e 0x15a45ef8a2909a6 0x1e0426288cb0d4e) (w 0x11dc1e188950982 0x91c223845908ba 0x227445383c5182a 0xa946f142478ba2)) (q (w 0x11743b78c150c7a 0x1af435d85d1088a 0x184c6da43c5848e 0x37b45e98d55182a) (w 0x22743fb83c508a2 0x91c35e86bb0ba2 0x17f401b8de0878b 0x30541528d810c26)))) (q (q (q (w 0x1e02260c2470ba2 0x17f447780370652 0x129c3dd8dda898b 0x11446aa84c1094a) (w 0x91c35e86bb113a 0x36dc54044c18ba2 0x378c2e88229098a 0xf1435284c10c22)) (q (w 0xf1612385d10d7a 0x130635083211929 0xdb419644c58ba2 0x174434f86a101c6) (w 0xdb41938c9486db 0x17441e286a1098a 0x376431e436d848e 0x91c1b682830c6e))) (q (q (w 0xdbc37543c58ba2 0x1aec22886110786 0x36041418d55078a 0xdb444e8321179e) (w 0x2eca1e2c5d1048e 0x114430884c58826 0x1af41968bb51aaa 0x142e8889d0d76)) (q (w 0xf14123836d0016 0x91c2e883c5192a 0x98c13383cc878b 0x224c15280571b02) (w 0x114422c876e879b 0x1444e863d1aaa 0xf145ec86a506da 0x2c4c1e645698ba2))))) (q (q (q (q (w 0x184c2fe8065182a 0xdb42b482831b02 0x91c1e286a10d7a 0x183422842478ba2) (w 0x1114618436d8c8e 0xf16360836d0c42 0xc843508bd90d7a 0xa0c60a8d391b02)) (q (w 0x22740028065050e 0x28042e8860104d2 0x92c3c043cd848e 0x1a7c350828b01c6) (w 0xa2a2b4c6bd1a2a 0x38c19187810496 0xf123b7c69f0d42 0x36042b4876f0d86))) (q (q (w 0x9a444e82a50c62 0x91c50085d10c02 0x104414543c5879a 0x19b444947f78492) (w 0x67a5c1c8891137 0x15b42b98861148e 0x291e2ac855302b2 0x51444c8201111d)) (q (w 0x1b6c36e853b0712 0x20fc52387b913f2 0x38444b88950996 0x28643c08df109ea) (w 0x222c5c182b50496 0x22a42698ccb0fee 0xd4c1ac86c117be 0x229c35386c306ae)))) (q (q (q (w 0x227411785690ede 0x280430185d10c02 0x305423e83cd048e 0x1f643c043cd878a) (w 0x1c1948d388ad3 0x379a2b4c6010ad2 0xa8413f88890d0e 0x9a41e283cd1b02)) (q (w 0x91c50085d10c02 0xf146f98636878b 0x104c19643cd8ba2 0x22223b7c22f0492) (w 0x1b54350876f0cc2 0x18041348621088e 0x8bc45182471402 0x18dc1e68d550cb2))) (q (q (w 0x32523ecc5d1078a 0x280430884510d76 0x17441e28d55048e 0x18c6f44889913a) (w 0x2224193888d0ad2 0x1dbc2758515112e 0x1aec5ab8bd90d3e 0x8bc3ec861108a2)) (q (w 0x1804500889d0cb2 0x11f46aa8637048e 0xf342e883c50c7a 0xe340818a06864f) (w 0x51c44c883f0a76 0x34e401980290b82 0x15a644a888b0c02 0x1e0402c80630345)))))) (q (q (q (q (q (w 0x302443085690496 0x223427384eb112e 0xd241a3834b0d3e 0x2f6436183210646) (w 0xdb44538d8116ae 0x22a4193860b1ae2 0x1804134889d079a 0x18f423e82471402)) (q (w 0x17441e286370c7e 0x36041928bd8864f 0x9a444e8d7106da 0x18dc1238a010c02) (w 0xf3619385d1078a 0x15a622386bb141d 0x15a45ef861108a1 0xc9434f8d810c9a))) (q (q (w 0x1804134889d01c6 0x355431b82471402 0xf3419385d1078a 0x360432686d4864f) (w 0x8bc36086588ad3 0x2f6422886110ad2 0x35541e683270d42 0x180413483c50c6e)) (q (w 0x22742e882471402 0xc9e1bd8530848f 0xf1648d85411085 0xf3629d854110a1) (w 0xf3442e853d1361 0x26042a5884c879b 0x1dbe2a5883e8ad3 0xd3434e80e30661)))) (q (q (q (w 0xf342b4898e8663 0x15a66d489b0879b 0x1f66425853d12d1 0x2226295847506f1) (w 0x224a503c4c71145 0xfdc6c04a198992 0x12bc03a4a4787f6 0x6943848055175b)) (q (w 0xddc6964bb3833e 0x139c297869f01b6 0x91c452437797b2 0x2ee630b8688976b) (w 0x368a5e7c1bd185d 0x1d743cf4c09898e 0x1e7e23b80408ebb 0x288440d81e31131))) (q (q (w 0x30be32587089443 0x30f617e83031945 0x172268ac58f0b8d 0x3cc0a54d2d8862) (w 0x360e04689069acf 0x132448b83091041 0x34b44868907098e 0x368e33689069a5b)) (q (w 0x11426d4c6671229 0x45c45846cb8d96 0x7b42e34db58226 0x1bfe28b86fe9bb3) (w 0x34b2663c059198d 0x19b45504d2d8816 0xe6e1cd8d189543 0x36d2510ca211ac9))))) (q (q (q (q (w 0x1afc5f641198232 0x4be336812e97db 0x2cca40ec00f1039 0x8446a44b338892) (w 0xdb62f2836c8423 0x13825efcab717bd 0x177c64844e1887a 0x34660d38d729923)) (q (w 0xdf266bc1db19ad 0x1404e437d8fee 0x1114217409b8136 0x1c4c394808e813b) (w 0x26cc0e18882885f 0x1fde4968d7a8e53 0x35265ec86d50d41 0x2f426b2c56d0ac9))) (q (q (w 0x9425e8ca010ba2 0x20ea128c0370bee 0x35ee4be8d738992 0x36d640c84c910dd) (w 0x2fba6edc44515dd 0x17842268ddf8bca 0x178c2f286829bc3 0x187e6ed861e9bc7)) (q (w 0x18826edc1d510d5 0x32126f4c5fd0786 0x1941454ded94ae 0x32126f7c6370c6a) (w 0x355432c4df187be 0x3c3e54df38c6e 0x37d64e28009001a 0x26426c5cd8b0c01)))) (q (q (q (w 0x1a1a6fbc98d0d52 0x144c2974df98ca6 0x314452b86f69bf7 0x12be257807694af) (w 0x37f640d8a191131 0x1b3e32986cf11e9 0x27144e086a91391 0x29643548d7891eb)) (q (w 0x24006800f0f96 0x3c10c47cb91ea 0x23d62f08009001a 0x1b4a4e2c00f0425) (w 0x15e44d046d38a26 0x1d2c3bf4dff9102 0x3806354891a8eff 0x1a7a701c3c51211))) (q (q (w 0x13c45e24e0589e2 0x38260ba85669c0f 0x1ba25f5c48d17d5 0x16c3c04e0b97b6) (w 0x383e36286e89c1b 0x3832708c6550d0d 0x187c3444e0d805a 0x35962698d648c3f)) (q (w 0x1bda524ca491909 0x1a2260bc555182e 0x183c3444e13860a 0x229412388a09c2b) (w 0x386618b83669c2f 0x2cfa70dc3a711e9 0x172270ec06100ca 0x350c1e041e783ce))))))) (q (q (q (q (q (q (w 0x159c2b0814d09a6 0x3400487ce9a87 0x8524ddc9bb001e 0x22f270fc00f0012) (w 0x25c4007800d0012 0x2ee61828bb89c43 0x388e3628a9d08a1 0x1c143288e0f08a1)) (q (w 0x2afc34486151c46 0x19fc3734e0f8dae 0x199c4e54e238e0a 0x53c4394e258cd6) (w 0x38a60d78a1f1c4f 0x23ba711ce231c1d 0x199c5fe4e2b8c16 0x85458c89bb05fe))) (q (q (w 0x23d4007800d0012 0x103471185e70d8e 0x383e70782ff1772 0x199c5fec40d17f9) (w 0x23d410a8b191376 0x2afc007800d0012 0x383c1fc83fd0dae 0x178c2f28680957f)) (q (w 0x38b63f587409c47 0xef413d814f10f5 0x38a439f87770776 0x1b9c37e868a9c53) (w 0x2afc1828e0f0c2e 0x383e35c86e6957f 0x38be4b684811325 0x1702713c1631c4d)))) (q (q (q (w 0x12045b24e318df6 0xe9c3298bfc9c67 0x26ec3338abf075a 0xeb41d386450ca6) (w 0x19ac3cb4e35957e 0x38e633589b69c6f 0xeb41d38e370012 0x38e40064e37957e)) (q (w 0x2afc1d383ad1c6e 0x178c21986829c6f 0xeb471a8e37001e 0x179c3828abf074e) (w 0xe9c71a8e37001e 0xad47158abf075a 0xe9c1d688f5073a 0xeb41d38bfd157e))) (q (q (w 0xbfc343439d957e 0x43407f884c875b 0x2afc37187048867 0x38d41ce83fd05fe) (w 0x3c00488c8873b 0x15403a46e3801a 0x218255fc1a5033e 0x21a25fec15902c6)) (q (w 0x4044844e3582a2 0x20b271bc4331086 0x4271cc1c50392 0x269c3714e3b801a) (w 0x3c00487968dc7 0x35e23cbc9b7001a 0x11d44f44d79801e 0x27a42f988889c7b))))) (q (q (q (q (w 0x2d3471e845116ae 0xda271fc4f10aca 0x53c5e74e41821a 0x3916695852e9c87) (w 0x109a6cbc2811b2d 0x9f2723c387038e 0x39261dd83bd009e 0x141d483990251)) (q (w 0x1edc6284e4b8016 0x66c03885a89c9b 0x11c43044e4f833e 0xb7403f8ab09ca3) (w 0x351626c8d449ca7 0x39562f385e30dc9 0x395e336866712e9 0x295a72cc00b0659))) (q (q (w 0x388252bc3e90af2 0x172272dc3a90762 0x32ec2ab41eb83d6 0x242471b8c2a9cbb) (w 0x262432d898a9cbf 0x398e5f086531cc3 0x39960b1807f035d 0x1e52733c7e10c85)) (q (w 0xe546384e698af6 0x301e1f18c0698e3 0x39ae2bf857b0f31 0x39a2736c48d0c79) (w 0x9541054e698afe 0x392410e820a9cdf 0x386418b8d47003e 0x82a738ca090306)))) (q (q (q (w 0xe0c38e4e73803e 0x1ac0cd4e758716 0x39e626986909cef 0x39ee4c68df71a41) (w 0x82a73ec5d1130d 0x7c73fc7150ea6 0x3a0e13f8a909d03 0x1c32742c22f1a91)) (q (w 0x182c3734e8782be 0x3a2e3748a729d13 0x3212746c93f1466 0x3a3e4c6898f10c6) (w 0x262435085d11569 0xda400d81b09d23 0x28241df8ce30212 0x1e0c735873d0306))) (q (q (w 0x297c2138ae30a8e 0x260c4ab898f14e6 0x73c1ec8909117e 0x90c6f24e93927e) (w 0x2ad474ac5d11bcb 0x1a9c74986bd1182 0x262413f82791d22 0x31e63a48c789d27)) (q (w 0x1bdc14d86770afe 0x3a3421486a70dea 0xe141c087831012 0xeec5198a0906fe) (w 0x73c749898d062e 0xf6448488bf1306 0x1a1a746c279127e 0xb242fe8de906da)))))) (q (q (q (q (q (w 0x262455a85d105a2 0x3a4e11586bd0d86 0x2ad42e88e951a91 0x9fc3778e931182) (w 0x3a3a748c9891d22 0x2e3649f8a73171a 0x2e34747c3a90dd1 0x20245ae8b8c9d27)) (q (w 0xc5c1dd8a090f06 0x242449f83d9131a 0x3a5c74988c09d2f 0x1e0c723884d1012) (w 0x263418b83bb1412 0x3a4e484893f07b2 0x171433b81bb0851 0xb445c685fd1536))) (q (q (w 0x1bd437b85cd0ada 0x17a474986a70d26 0x1fac3c18809156a 0xc5c1dd87791412) (w 0x3a344c08e91131a 0x225449f83d91212 0x2e364c4827f04f2 0x17242b681bb1695)) (q (w 0xf6432e898b0b82 0x19944b44b4b930e 0x3a460fa85c69d1b 0x2e364928e8d1719) (w 0x1092749c1631701 0x204c3c5868905ae 0x2f64353836d0dea 0x2a442e8863f0d42)))) (q (q (q (w 0x37ca74bcab507b2 0x19744c34e859d0a 0x262c74285d11d33 0x24fc3778a731d2e) (w 0x3a5e2b68ae29d0b 0x262a74dc6491a4d 0x19244b48e9d8cbe 0x3a5464a86bd1182)) (q (w 0x3a1455a8a910ba2 0x338c3e94e859312 0xef473d801f046a 0x28245688a271c32) (w 0x1bbc45f89570306 0x39ee4c6831707b2 0x11c425186771871 0x321437a829b0a0e))) (q (q (w 0x202421286df0dba 0x37dc73d87830ff2 0x260c4ab898f14e6 0x263449f83d90dde) (w 0x137c34b4df79212 0x17f467185cd0f4e 0xef411b801f020a 0x282456883651c32)) (q (w 0x15ec2b987830306 0xf640e78c11084e 0x170226fc60b062e 0x255c26f8981164a) (w 0x263437788bf130a 0x1d543ad8e7089bf 0x7c082804f0e32 0xd9470c8c11877a))))) (q (q (w 0x109c3c181831412 0xc5c1ec81cf1466 0x386460883ba9ce3 0xc5c0c18a0906ca) (w 0x19dc62385c69823 0x202421384250376 0x39c44c08c110f06 0x22fc4ab84df1316)) (w 0x2ad42f4898d07b2 0x9bf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,846849518089030855946956030024),(18,60452784991338113027678348),(23,127008760782983),(29,7416311777694326096007),(65,86871082655759),(77,95668115996815),(78,9335142504913780293833),(103,916177787583101432530488442964),(105,8117414157133615882380),(115,9335174030106943537182),(116,1139544862318485692),(124,121508719665298),(135,1425454),(140,716156463526002742),(151,139101711220815),(156,9335169527061703000269),(170,136905372827849),(174,122407096840658888262115334),(192,981886983952629915),(193,3383607),(243,15100797085),(245,15100797081),(260,80273610948643),(261,10847144907794660253702),(264,29922832695026112912244742),(265,91819019944070),(266,94018043199622),(267,98416089710726),(268,124804368777350),(272,14905419600110310195234),(273,92918531571846),(274,95117554827398),(275,99515601338502),(282,194620672491619),(288,12027736546106405347334),(291,1094503917570736158),(295,819750800968704134),(296,128106460790951),(303,37783211944482009621430304),(304,127243279689435022388150280),(315,70124486732194071539032209),(318,10994736874783114616842),(322,1062978718233223343),(325,837765199746654346),(358,100067437764751),(367,1080959577744744497),(368,1884273),(397,8966104026352293486731),(398,11289920813158069854226),(399,11289920815357093109778),(403,118210789040295),(406,837769598330101906),(407,1089973376620331187),(408,134704335896755),(409,1089973376620322962),(414,1089998118048161993),(415,25942769225122153478127861994331950864809295323162),(416,114859759342597481028821024),(418,517249969341432039186687935647780430217282),(438,8892398125847945208020),(441,9187573052624995147950),(443,1094498968695120058),(444,126458267320520),(446,571983915489858026226276548746),(455,11806208973589042167833),(461,869296444452053046),(462,139104932995265),(464,136904768413865),(470,132506990420141),(481,127008761258150),(482,9150404799260976144438),(483,29319845722928921511723030),(486,1117015867252736089),(530,11806479192865622130736),(535,1582191371073917348503010435743750),(537,963853886832238615),(538,9187577530932499062936),(545,14794739153262386675778),(555,16242262243),(561,73148498570861901959028936),(575,2028466290842674116885172300431366),(577,1099011915513651410),(578,12175328513094859710474),(585,1053963273782313164),(599,1067447680156934282),(608,9187577560622870315189),(610,9187523510829667803318),(613,4464634531228745654297),(615,16107307105),(621,1666447868389384242),(623,2776772206107626500470068162509352784177250335),(624,282280555275775397087943393298),(625,12470512453668838203410),(637,8929215044004330766538),(662,29319808829428677921341469),(667,122408203798455938494070850),(671,72844901912760708811284618),(687,986406529518493846),(692,136354475409528),(707,68915893012521213693763723),(709,1135039612953878729),(726,1135030266232520860),(727,133605361377430),(731,8966180598543021744346),(733,1026942225773822109),(734,111838699131638170830815282),(743,1621353595046060072),(745,15705358563),(746,16242229475),(747,136355885326525),(771,13282196226605860044872),(772,13282160193960348811304),(781,136905573867689),(782,9187577558973267345608),(783,5111781311226231937892171847663784),(784,1117024664621220008),(801,13429734148749316948012),(811,9298244509318241878237),(812,1135039063399170220),(823,14905473672996545216558),(853,13872496542212319518776),(857,13724918087124272185396),(858,13724936101522781667380),(859,13724936103172250435636),(869,9335156008563756302517),(870,1135043461982863572),(871,76473708765689468830515373),(872,1117027414004367540),(873,1135041812513841332),(874,1135043461982617780),(881,1008905284121591904),(895,134706416558269),(902,14351864145614343323654),(903,13651153631026661179442),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,2312442300355490579888528234397714),(908,14942159955973048975366),(909,15089733908562725388294),(910,15089887040847405711394),(911,3449143),(912,3514655),(913,3547451),(914,61357597517900201402712124),(916,9298167905236373741599),(921,3514649),(922,3547417),(924,3416349),(925,3514653),(926,3383583),(929,9150593972441799458873),(930,3547423),(931,14499591230488700059682),(932,14647165183078376472610),(933,14794739135668052885538),(934,14499591248083033849922),(935,3187043),(936,990912324880752787),(937,3186983),(939,3187015),(942,2711851),(943,3383599),(944,2271877479334687806636249575604240),(946,3186995),(948,127008022642823),(949,36574286156372784414244886),(951,5829855740962542395422),(953,3547447),(954,851282595832750218),(955,3416379),(958,13872496542762679066649),(959,11695686131284848214050),(960,711649014735487006),(965,3547457),(966,127008023134409),(967,2028448957264014187361744988487686),(968,14647165200672710262850),(969,3318105),(970,14942313105852063088706),(971,1035926881885814886),(972,15052993570294320398402),(973,1089951383434608754),(975,896308694488260742),(977,3187027),(980,3383639),(982,3449175),(983,3514711),(985,1080944184179867760),(986,2842945),(987,2842911),(989,136905372827879),(992,702641815480746012),(996,3514721),(997,76171477310752275358351477),(999,1053922586415644778),(1004,963853889651286094),(1007,14429085719),(1009,4685796233235572398658551666794634),(1010,1094498417932353582),(1011,1860050425496748082),(1012,3416435),(1013,3449203),(1019,837768498281513018),(1021,9335137998014275797193),(1022,10551893412126692425745),(1023,1292566082363998234),(1026,623996742093032377857938645192),(1027,11585118278274758623261),(1029,10551929453568162258970),(1030,837771247530205330),(1034,15101288653),(1038,1026919683100868776),(1039,626471110829865676385589756092),(1073,15100805213),(1074,9298240006267967611082),(1091,11806208973589243494429),(1092,128108541436114),(1101,10603585566),(1109,1085467577432727686),(1110,136905573802167),(1112,819735405792378934),(1114,837749804301860922),(1116,864771402066083904),(1118,80273610948686),(1120,963869287847886934),(1122,981864992377716826),(1124,1008886590141939808),(1125,9003105606939157643476),(1127,132505983885488),(1129,76473708761179824573751496),(1131,2150183021712667094620374800023562),(1133,1562766664964194318),(1135,1135006073687965820),(1137,127008022716551),(1142,1139547611097555175),(1143,8560329705972183711912),(1144,132506923630797),(1145,53199119357155448965939336),(1146,124806650757288),(1147,9187573052624927908041),(1148,1135041812513849533),(1150,9187564044325960188108),(1151,837765199746654363),(1245,1053941280395296874),(1250,68915413320611904489603206),(1268,133605361377478),(1269,16108011694),(1270,2629919),(1271,1445673074652561430),(1272,11437373169657520209951),(1273,9150666047626010296409),(1274,10551947470165694996502),(1275,1292568830941724704),(1276,3449209),(1277,36573843362462369216593952),(1278,36574286156377732283760672),(1279,8264979067335235330075),(1280,1094503917638443206),(1281,36574286124867380446691360),(1282,2892063),(1283,1080950778497720350),(1284,3383611),(1285,139104933011640),(1286,16617053857906804222948496783695994914),(1287,614091710584585833374241325254),(1288,9039999100585275711690),(1289,86441553801713007995387935),(1290,708131022280062442320593084447),(1291,8855139778499468304443),(1292,86867928399889),(1293,118210788794503),(1294,16108011627),(1295,10551947470165694996494),(1296,1008911880251637793),(1297,1094477525801844870),(1298,282280554205729115229634494482),(1299,11437526296992653131814),(1300,1135043461982617785),(1301,10551974489564368805902),(1302,837771247731761298),(1303,139104596893867),(1304,2629947),(1305,309514328670813196232205615135),(1306,8154325639884241059904),(1307,139104396075240),(1308,2028478672963555933725056765018140),(1309,1044962122311065775),(1310,1139547611231568050),(1311,19647258394216945615552526),(1312,71032730754029767500349595),(1313,136905574195401),(1314,12952387614),(1315,7121294485151041167390),(1316,13688047119174080364604),(1317,2892097),(1318,309521584070549411513952895005),(1319,3383643),(1320,29319845736440270149648410),(1321,2842939),(1322,2580767),(1323,37783211917454912755327005),(1324,1134987379708313724),(1325,1139536065151606984),(1326,1139536612692541596),(1327,36574286084320138514333728),(1328,2629943),(1329,19647073926779507122053142),(1330,1414228693312036890),(1331,2810167),(1332,1292563883072208918),(1333,2810143),(1334,26599578080260235488083990),(1335,123709823656093),(1336,2547999),(1337,9150548936445525671993),(1338,1139536064883155144),(1339,9150593984536427307062),(1340,3416445),(1341,9187347831406638301320),(1342,14315123807345938333762),(1343,16980418748),(1344,16107421726),(1345,118211795427475),(1346,16107700288),(1347,100066228912182),(1348,29319845722916825407553568),(1349,450647957474929413375727951926),(1350,18136064257745605194104854),(1351,1139547611231699122),(1352,1094504467595583658),(1353,3416411),(1354,2842967),(1355,76473487355213844072579287),(1356,139104933011688),(1357,9187528005075795230806),(1358,139104395829424),(1359,1085494517078286505),(1360,136904835448911),(1361,15436333086),(1362,15704768542),(1363,1134992872366907451),(1364,940939013525403965817992208413),(1365,9298212941231439749181),(1366,12885426223),(1367,12886327360),(1368,19647110820264355939139598),(1369,127008022913159),(1370,15436791894),(1371,16309330130),(1372,118211795402899),(1373,16174620839),(1374,8486340030308973068315),(1375,544755279439118145865691332752),(1376,16108044462),(1377,708168201471382084932696539167),(1378,128657894260832),(1379,1085494517279801480),(1380,129206173802669),(1381,13873036977466138624049),(1382,94905289007684416478355482),(1383,3039547),(1384,3383667),(1385,3039553),(1386,1445719259778662450),(1387,16174678125),(1388,15201202581012011188280),(1389,132503567728809),(1390,1116998273120780461),(1391,7084382987553988771984),(1392,1715907196183052320),(1393,37783211921949166198521888),(1394,8412701704141611303112),(1395,2332704912893443004169322554933270),(1396,3039543),(1397,905332389169143944),(1398,1080981564823355409),(1399,1135037413930401964),(1400,3121463),(1401,1855518784631537696),(1402,1445688469694595098),(1403,11326598117525976858630),(1404,2028404384168011861222355525255174),(1405,1693481561117065272),(1406,3121467),(1407,9298275992726473170974),(1408,16175169585),(1409,9150639008432972570679),(1410,8265127720761850642528),(1411,1116976274834137143),(1412,1445688469694529562),(1413,19647258443769736394440730),(1414,9150422825756194070571),(1415,9298280542513307353309),(1416,129207784136843),(1417,129207784038539),(1418,79172421296206),(1419,11806461178466844147744),(1420,1139543212648317098),(1421,1139544862318485724),(1422,7084261359569871495198),(1423,1080981567977562198),(1424,13651108582383788974135),(1425,1445686270402904086),(1426,76171514204273961842016477),(1427,139102986403957),(1428,139104060407989),(1429,11585073225236054728730),(1430,58336906516558436010918024),(1431,132506990731465),(1432,131956025860186),(1433,1135044011537342665),(1434,1135040155125456974),(1435,16980386011),(1436,9150449786876590481433),(1437,8486529216131899162824),(1438,11585118263981107462170),(1439,1094495120404332698),(1440,1026944424931451080),(1441,1139539913106604205),(1442,7084252354570109820987),(1443,9150670557827942875336),(1444,7084401006900703273116),(1445,7708108000534314030989283277938747),(1446,120410617782426),(1447,1026942225236975816),(1448,1139540462862180509),(1449,7084382990303103352984),(1450,1135044011537268948),(1451,133605831188693),(1452,1094498968963555482),(1453,1139544861244612796),(1454,16712106153),(1455,1292586425544015904),(1456,29319845722898681519357974),(1457,10551929440923711389721),(1458,27808651491856696322809878),(1459,309504657042854804172140847118),(1460,1292566082363932698),(1461,16926990841650492131688462),(1462,11806479192865420607517),(1463,73752592532275843088703636),(1464,931039717331005828323848421448),(1465,1085497268072095913),(1466,109412682498185),(1467,136905372786864),(1468,86749319432977109074837529),(1469,10551803340134145040406),(1470,68916704768357243251392650),(1471,5756068777307792465944),(1472,12765709902292852490266),(1473,11678236702),(1474,900821639964467334),(1475,262466865186225991416331452422),(1476,1139539913509396685),(1477,15906644173),(1478,35560743570459108027681278818908086358),(1479,1292563883072307222),(1480,16926990841650492131721238),(1481,26599578134303431016497166),(1482,136904768495769),(1483,26599578080272879938953242),(1484,136905574195431),(1485,1085494518957400233),(1486,5903674262249203130504),(1487,11806479192865622130720),(1488,1094495670428213395),(1489,118211594150041),(1490,118210789040281),(1491,55616491349509745386070151),(1492,1139536064882999453),(1493,309517654212968340240143351840),(1494,1067447679351627914),(1495,11806479192865622065184),(1496,1139547610493149365),(1497,626464157735231702525732356240),(1498,1058472916629209118),(1499,15100747921),(1500,136905372475561),(1501,11584825526706189361181),(1502,2515308503280075497729613917339700),(1503,1139544860908806325),(1504,1292583676697788442),(1505,136904701657257),(1506,14430126215),(1507,1085496717980950733),(1508,11584848044704326213661),(1509,86441553801710807428620317),(1510,9187577560622870356153),(1511,10551785325185745502233),(1512,8966176093294126874824),(1513,1044962122311319752),(1514,1139547611231781084),(1515,16712081577),(1516,133605831123122),(1517,1711502556964552764),(1518,12765561280205473407007),(1519,9298276039463033012434),(1520,1139539913106366621),(1521,1139547611097555113),(1522,6789163015433339715729),(1523,9335115476166841434269),(1524,3514715),(1525,1058466323049701515),(1526,1139544312226996437),(1527,1062978719844090060),(1528,1697892797673570336),(1529,1139543212715376813),(1530,8966203116541158547657),(1531,139104396075113),(1532,1843293),(1533,132506990280809),(1534,711654509138894875),(1535,15101173963),(1536,1094498968963268755),(1537,1135039612953886923),(1538,8296213655892576140887563882840074),(1539,123617277192009961460531234),(1540,8560109002096946831414),(1541,1121529914053157077),(1542,6490985149463174725240367836741664),(1543,76473745663678469782593736),(1545,72846488039968136470396960),(1546,1094504467595583690),(1547,7708172377343631389729685710012442),(1548,134156726722611),(1549,4612208486017445355549),(1550,76171514199766513923948765),(1551,616566985867709920896671506464),(1552,1040449725516660871),(1553,1950094376806318112),(1554,8892398125847609508040),(1555,1292568831210225696),(1556,139104597278893),(1557,284744042757759830836367278102),(1558,1139544860908806301),(1559,1139539913106628796),(1560,76171292834334579537576138),(1561,36573216146123571549315086),(1562,623996742166823858302160109778),(1563,9335137998015014060236),(1564,2271899778577775247328590166507564),(1565,2271899778577775247328590166507581),(1566,7121262966551994310710),(1567,2271889873848535090615370251567138),(1568,1139543212648358089),(1569,130306826453197),(1570,7626953570371634206016490371997718),(1572,1878069771875745852),(1573,120960977616923),(1574,76473745632148873740386504),(1575,14429634643),(1576,12765709898993713274909),(1577,8670987639222433071242),(1578,1139543212648267957),(1579,9335169527061367455956),(1580,544757697290793403921059741836),(1581,1103507267192979656),(1582,132506990485703),(1583,1139544311555875029),(1584,1062978719844114637),(1585,1044962121573015718),(1586,921139219441970303187357958226),(1587,118210788843673),(1588,1139544861915447469),(1589,127008023060630),(1590,1666456664415027250),(1591,1441249191900151840),(1592,11806461196059701379097),(1593,1089990971021230278),(1594,132506990256273),(1595,8412701696994047139994),(1596,2271899778577775211286597128749090),(1597,1085494518957547718),(1598,1085494518957662409),(1599,132506721984657),(1600,1558361475721682970),(1601,14430126103),(1602,14020088512500852293692),(1603,1139544311555596466),(1604,8265136760399987286172),(1605,123616834470152191827386402),(1606,846853145309220565352855535686),(1607,10551929453568162258958),(1608,297140974714950986839901093940),(1609,1058466873409249419),(1610,9187577560622870315190),(1611,139104396075184),(1612,133605092409491),(1613,9187573055923731357870),(1614,139104597450925),(1615,940929335145896711482962829362),(1616,851282596369686674),(1617,819754099772031030),(1618,1044962120432017543),(1619,3039575),(1620,136904701190297),(1621,1085494518957547689),(1622,7121294492848293650486),(1623,94909679945346522674585626),(1624,12618090910408166268950),(1625,5903674262249538740366),(1626,309521584070535900715876286496),(1627,284753715345052483775252078606),(1628,58337349238422802915295372),(1629,1562782060006162458),(1630,139104932528309),(1631,227808473021290068920909422617),(1632,16926990841650492131713038),(1633,1139544311153000629),(1634,1139544312226742453),(1635,111611974123661),(1636,12765561280206010277917),(1637,116009685147786),(1638,100065222598710),(1639,15704965174),(1640,6715331001493094449206),(1641,819734304602578998),(1642,63475320946320323218677814),(1643,4612122915974116933661),(1644,9150404751430072582169),(1645,100063141871633),(1646,74960116147105199498666038),(1647,1094503917571096746),(1648,14020088505352482938909),(1649,123615100291544634567647238),(1650,11806479223652350337056),(1651,117269494144196338226946082),(1652,37781330205425513064038426),(1653,1026944424931295389),(1654,125359426699421),(1655,122105197422654854925770786),(1656,819684821075894287),(1657,13651153631026661310546),(1658,1044962120431968431),(1659,15436529718),(1660,100067235717174),(1661,16107618358),(1662,990891984317841462),(1663,1085497268340605103),(1664,14020088509751536091179),(1665,57128423418805974448898184),(1666,120960977551507),(1667,1139544860908757149),(1668,1044962122311000233),(1669,309521584070535900715809177632),(1670,132506923409584),(1671,8596975459854200217740),(1672,139102986313901),(1673,601707171482019217629267410998),(1674,123709756276893),(1675,132506990387373),(1676,67706930240854047609593887),(1677,10551947455322220896270),(1678,5829873742162616893457),(1679,9335079442422691332250),(1680,13651113095330338922551),(1681,616564261504849560192244039702),(1682,118210788909194),(1683,132506990272685),(1684,19647258443765338347929626),(1685,98416425255046),(1686,12953460790),(1687,8966135548799832473746),(1688,16107962512),(1689,1094498968963571890),(1690,1094498968963571893),(1691,73450582456316567458594962),(1692,8523413684433464967302),(1693,11806208973588706598929),(1694,69823804979450584575099014),(1695,8523422700980582056135),(1696,76473561110659443088392348),(1697,544759813427198308464242081834),(1698,111829918476942290041921591),(1699,11437499272096421175334),(1700,9298276039463032750258),(1701,128107534688406),(1702,96718677547955175890878481),(1703,1139531115805270173),(1704,1121528813870399654),(1705,9335174031210683580598),(1706,129207784546474),(1707,131953878761530),(1708,105560700362816),(1709,131956429291584),(1710,1008911877231206464),(1711,1080969470195392576),(1712,12617969311018801094687),(1713,7563957791726800871560),(1714,120406858768467),(1715,6789217058629136621704),(1716,837756402579128347),(1717,8855274911783164182555),(1718,12987070831177165439005),(1719,160949132097932079029763121166),(1720,1085496717980573866),(1721,1134986279256858703),(1722,26296202859679909463449614),(1723,864777994169081871),(1724,8929251051358054056050),(1725,138548129792097),(1726,1080966170452377617),(1727,837748702038319162),(1728,810742502202261534),(1729,819684822149750799),(1730,864790096045736000),(1731,9298276039463032791218),(1732,1116998273120755879),(1733,1040455773099180166),(1734,1094503917571063974),(1735,1094503917638443174),(1736,995415378779332754),(1737,123157785739322),(1738,139104395583661),(1739,1139539913509134509),(1740,1139539913509036205),(1741,8264979100320718872634),(1742,1139543212648366256),(1743,131954281029696),(1744,1135028616763613340),(1745,12214255663),(1746,83570467807256),(1747,1116971880478941263),(1748,128655074705455),(1749,1139547611231781052),(1750,127006881923171),(1751,6494015110253986848910),(1752,7933045807683017572498),(1753,6457072074813548388382),(1754,85771571437596),(1755,1085496717980590253),(1756,990912328102027403),(1757,1843233),(1758,1085497268139139241),(1759,133605831221461),(1760,8892141388778314014750),(1761,7416311777694326096017),(1762,7416460396482029322385),(1763,15101075601),(1764,1121528814205984944),(1765,7490215850328657715346),(1766,12765628834750780497946),(1767,128658296782878),(1768,12765628834750780792858),(1769,132506721837225),(1770,3121495),(1771,990912328639144093),(1772,123709823377553),(1773,7084252339176946802713),(1774,8043492053604476100638),(1775,1058471821681836236),(1776,15772459226),(1777,16175112368),(1778,1121523315976298665),(1779,131951998918686),(1780,9150666051479267508390),(1781,5030631863957386563715866889134251),(1782,12802603403636021887036),(1783,8707921672960638042284),(1784,114852565094406981989916701),(1785,9298240006267967209642),(1786,1116991675178483832),(1787,337600321473354528628102963407856788267039),(1788,139104395591853),(1789,134704604553366),(1790,123155906691102),(1791,9150566931049000927325),(1792,9150404784419448447030),(1793,9150548930945954291766),(1794,1099011914909573335),(1795,133605361377415),(1796,990912328102273181),(1797,14020646993489933598780),(1798,5829869268257387700254),(1799,1139547611231748280),(1800,132504909906093),(1801,132506721984681),(1802,132506654736553),(1803,1040418382992457758),(1804,11437499272096421175318),(1805,9187500971938058436776),(1806,1094495120404078731),(1807,8412526040113959207050),(1808,98967590600782),(1809,1974501),(1810,15705358383),(1811,981870484633411611),(1812,38884340828257813667862648739894386702),(1813,75264524642109965081100456),(1814,3039519),(1815,1008926170479853643),(1816,139104664527073),(1817,264946977058585753522872246294),(1818,6862891406993494630427),(1819,963870386016215063),(1820,1008885483583037465),(1821,564555065922452710034360025104),(1822,1094502817254269129),(1823,8966167083895043580058),(1824,11437373169657520111647),(1825,10551803352778528759833),(1826,968389380619190406),(1827,11806208974138932191257),(1828,777516413555760094553181634604),(1829,9187311814154826997899),(1830,10588994098295986184221),(1831,41875225666782005104206695762565955729),(1832,13282160193960348950568),(1833,19647110815760756311769105),(1834,2040037),(1835,1916975),(1836,837769598330101899),(1837,1121498023584800846),(1838,27808651491857247890653210),(1839,35560540662162895937369245264870891546),(1840,131957100560470),(1841,76473302838225811004432470),(1842,86441553675605619815735313),(1843,14905473674646081077292),(1844,122408351372412926619615298),(1845,123315045737123898500644930),(1846,1058470171944239243),(1847,10847144909444330348550),(1849,10847144907794660253719),(1850,123617129618052973334986786),(1851,56825417187140972093513867),(1852,1666447868389384290),(1854,8966176090544206037078),(1855,2069053383298060412922936460328966),(1856,2069053383298060412922936460328983),(1857,8966180598543021367469),(1858,330790021390712740865076994037936590340155),(1859,963137300016918435382201303046),(1860,1121530463808970936),(1861,73752371067748223084576825),(1862,14362173526),(1863,136905573703833),(1864,123709823361177),(1865,104576695519583047600529439),(1866,9187573052624927580329),(1867,66797763742179984220291104),(1868,126458199416918),(1869,132506923163821),(1870,131955757334607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x304632384870c75 0x25a2623c60b0dd5 0xdfc3758a9b0cbe 0x2ad42f48df709be) (w 0x225426fc909127e 0x37de74682b51d0a 0x2b8a738c2cb0d11 0x2e346fb4e7b97f2)) (q (w 0x17244c04b8d924a 0x3a160dd81cf1bef 0x3a7e3528bd909f1 0x18a637c86290aad) (w 0x305a5c6c41b1719 0x29ba60bca791526 0x143c6484ea18b1e 0x62437b849f08d6))) (q (q (w 0x3a8e2c185bf0df2 0x13424b8625170d 0x1be408281090976 0x20244fa8a1f1702) (w 0x1dec504872117d2 0x2e1e2b98163077a 0x3a961df8a550365 0x3a9e35e83a70dd1)) (q (w 0x2ad25c6c40d1719 0x327c31f89891522 0x331a64fc3d90df2 0xd2c0cf81a3015e) (w 0x159c196822f0692 0xb2464f856d1742 0x25fc0a6878514f2 0xef40a7887102c6)))) (q (q (q (w 0x3a1421487831412 0xc3449f83d905ae 0x137a057c925171a 0xad405784df9d1a) (w 0x1a22057c895124a 0x3aa62288c9f8c1a 0x17440a68bc716b2 0x2044c4898b16ce)) (q (w 0x25a455a86650cbe 0x26044158b8712fe 0x22fc4c281f503e2 0x24fc1ec830d1212) (w 0x17a454d4b87924a 0x20ac5a586eb05d6 0xe04751898103fe 0x10a41bf8a730712))) (q (q (w 0x1f243c18809084e 0xef43bd8a090e76 0x255c5c38871029e 0x24fc1ec830d1212) (w 0x391a5a5c68d124a 0x213471b83871646 0x3a1449f4b879212 0x359c013812a9d57)) (q (w 0xc941a58347028a 0x1c1218d8a8697 0x36dc1a5832d1182 0x197c4c4898b0ba2) (w 0x2d2c4b48ab50cca 0x3aac49f83d9170e 0x2e341868895015e 0xe24751434b924a))))) (q (q (q (q (w 0x1e0c40484270682 0x1dec504873b0f92 0x21c40a78583077a 0xf6448489570696) (w 0x2254755868d127e 0x37dc4928b8d061a 0x2e1c0578eab1696 0xc3449f83d9112a)) (q (w 0xad426f8925171a 0x1c32057c895124a 0x9e416a43418212 0xeec03c82370697) (w 0x60c50481b106c6 0x2ba26fc7830e7a 0x11ac3c740af8836 0x11c28780bf0032))) (q (q (w 0x6b42df86f70942 0x20240c58189035e 0x282439d87210f92 0x53c2c183bd0ef6) (w 0x2044b440bf87be 0x2be20680ae8943 0x19744c48d8f130d 0x9bc131898b0cb6)) (q (w 0x100c4604b4b85ea 0x185c4c54b8d8802 0x3a8e3078d9c9bef 0x26244c3864d1d05) (w 0x37e44c5865b0cba 0x2e3417a8aec9d07 0x1a9c57d4aed9322 0x1c0c341898f14e6)))) (q (q (q (w 0x18643444afb97aa 0x293c64086a29d57 0x25fc21581630f06 0xd6c2b6859906fe) (w 0x230436080f30e0e 0x2d2c5c682d705e2 0x3ab6154819a9903 0x3abe280849709c1)) (q (w 0x261c12185d10785 0xbec74e808e9d63 0x1a1a047c2b50142 0x325c2e94e9d8e02) (w 0x29cc7078a8f0c16 0x2bb44154eb386fe 0x26044c88b8d05e6 0x1ae43be898e95db))) (q (q (w 0x166457687070d4e 0x1cf44fc89f512fe 0x260421587830f0e 0x2bb616b83871322) (w 0x261c2e88a8f1bd1 0x262c32d865d1312 0x24941658b4b1902 0x225449f80af1322)) (q (w 0x18bc74689889903 0x261a6f4c7030d42 0x262c30186051a12 0x1a644c78afb0dba) (w 0x37a435386b90dfa 0x58c4bf85670aca 0x198c4c44afb829a 0x261c32e898b1b3a)))))) (q (q (q (q (q (w 0xd2a6f4c24304d2 0x6bc1df834b80f2 0x25fa746ca090e7a 0x3a340b18afb0b32) (w 0x109c3c1878713f2 0x2bee5c68de9127e 0x383c4c586131d31 0x2bec1bf8a731d66)) (q (w 0x17f455a4afb971a 0x58c4bf85650d32 0x37a43018e8d029a 0x1b044c788c10dba) (w 0x383e38386a70d72 0x15545ee81051d5d 0x25fc232816313ea 0x15b42cc8ba90b7e))) (q (q (w 0x293c4fc87c91c1e 0x1e0c3c387890e7a 0x1a344c28983084e 0x282c5394e0f9d06) (w 0x2bec7078e9986fe 0x114257dc93f1212 0x383e4c286511d56 0x26247588c2f08a1)) (q (w 0x383c4c5865b0cba 0x1c2435f86c11182 0x2e2617c9850e0e 0x3abe41581f1007e) (w 0x10ac0d780a500f2 0x3ad63de878b0e8a 0x196c32e8eb11311 0x1bec46086871316)))) (q (q (q (w 0xdfc7454eb18d82 0x1a8c26985551d6a 0x2ea44bf81631d62 0x3a0c617856d0b32) (w 0x24fc4c28afb07a2 0x3a2e2d18e9095f7 0x24946408afb1302 0x2bee0578991112a)) (q (w 0x2d2c5c68cc31181 0x264457685a31a22 0x2ad2576c909112a 0x1d541058b4b8bd2) (w 0xda40af801b0e32 0x1cf40c18e8d1456 0x94c6f48783062a 0xf445c68e47170e))) (q (q (w 0xad449288bf12ae 0xe1c71b80af1322 0x30ba105c909109a 0x12844154b879d06) (w 0x6c42e381f90943 0x391c4c087830e7a 0x24245c383d10416 0x38dc42680af1322)) (q (w 0x213444a8e3715da 0xf32105c925015e 0x15542df84d3147a 0x1cfc39e8a930f86) (w 0x25fc4c0816313ea 0x82c2b685990b46 0x24fc4928afb1c6e 0x82e0578991112a))))) (q (q (q (q (w 0x1c44393808f0941 0xefc08281090096 0x1cf45048b7b035e 0x22fc4ab84290f06) (w 0x21c40a7893f07ae 0x82c48482d7112a 0x15d466444a1924a 0x194475485d295f7)) (q (w 0x2622617c9851636 0x320632d865d1cfa 0x1e0c4bf8a4f15f5 0x3acc617842709d6) (w 0x1c0c2698c811316 0x24fc1eb86a30d42 0x3ac2c081888e07 0x12c386872b14fa))) (q (q (w 0xefc0828109061e 0x1ce45bd81af077a 0x1e0c3c2873d1412 0x297c21385470a86) (w 0x1a9c35c898f14e6 0x22fc4c189570e06 0x53c49f83d71212 0x17044c04703825a)) (q (w 0x2bc4c888710e06 0x225410584a1124a 0x28c30382608943 0x196c331882b14be) (w 0x23c220850b0a1e 0x1d6c39380eb04fa 0x1c4439587d50e2a 0xd7c149870d0e32)))) (q (q (q (w 0x4241b0804b061e 0xefc0c58189020a 0x1ce45bd81af077a 0x1e143c3873d1412) (w 0x260c4ab84290f06 0x53c1eb82b5117e 0x225449f890905ae 0x142c2df408f8ada)) (q (w 0x1634395898101d6 0x11c187897f0e1a 0x62c0c481050212 0x2dec0d783bd1992) (w 0x282452787390f92 0x1e0c3c287890e7a 0x32044c58eb3084e 0x255c35186a109a6))) (q (q (w 0x24fc1eb8909117e 0x28e2b6812d029e 0x62c46080690565 0x3a3439c82d11bd2) (w 0x29cc21387830f0a 0x1ae436085d70df6 0x53c49f83d70146 0x4b4250808f0ada)) (q (w 0x21c444a80af1322 0x2f3a034c9250416 0x391a047c14f0e7a 0x21341eb808f0f06) (w 0x1a449f889510e2 0x1a648489250416 0x2642047c5050d6d 0x1c52051c3d10e0e))))))) (q (q (q (q (q (q (w 0x95c74040eb8ea6 0x1b745138e190bda 0x22fc4c1898f14e6 0xf54484898d062e) (w 0x26220c4c93f07a6 0x2a6c460865b17c2 0x17bc4c385fd04de 0x6ba105c5cd046e)) (q (w 0x8440af83c10096 0xdac1c281050212 0x624363820b1a8e 0x27e405186a70d26) (w 0x1cf40c18a0915a2 0xc5c4c887830f0e 0xf4c1ea8909131a 0xbcc58f40a3927e))) (q (q (w 0x3982105c98105ea 0x2302130c2f117c2 0x1c1c36382610416 0xad4051842b14e6) (w 0x24fc1e882d71322 0xbd462a88c08147 0x197c332898b1312 0x82e4c8896904c2)) (q (w 0x2e3437e86170d05 0x1f445a5823484c3 0x1a5c084862b0e32 0x159403c84d30362) (w 0x57c13c897f05aa 0xeec0a6815b02c6 0x1cf45048ad11d1a 0x263418b88bf12ae)))) (q (q (q (w 0x1b9c33e8df68527 0x109c214837f14e6 0x2e346f482930f06 0xa4e49f89090e0e) (w 0x58c269856512fd 0x2b441de8695029a 0x383c460430f9412 0x262c13087091bf2)) (q (w 0x29cc36386c50cfa 0xc3c3c184270852 0x2bc4c882930d4e 0x24244c68317127e) (w 0x8d43f34261924a 0x322c36e87d30ff2 0x263c539842b0cf6 0x196c49f88bf1306))) (q (q (w 0x197411a42938cba 0x383c3a7898b0cb6 0x1b1446082530e2a 0x27e434981890d8e) (w 0x1e0c3c3818315a2 0xc5c15a88bf1306 0xf4c1ea8909131a 0x39fa0c4c6a7127e)) (q (w 0x289c70c801f04aa 0xc3e1e983d5062e 0x198c187818315b1 0x10ac4c586451312) (w 0x260c4c78a730526 0x24244c68317117e 0x1a9c384893f07a6 0x261a149c3d10e0e))))) (q (q (q (q (w 0x383c4c5865d1952 0xa4c36386c51182 0x1c1c3848e630312 0xad4492826107a2) (w 0x1baa0c4c0af1322 0x622149c3b10c2e 0x1a444a80af0416 0x262432d82ec8313)) (q (w 0x84431b876300f6 0x101414682a30e92 0x173445f89830e12 0xa4c32988c08423) (w 0x322c3e982348527 0xa4c4c5865b0cba 0x1a9c36386930422 0xe0408281090dd2))) (q (q (w 0x6bc1bf8a73070a 0x260c213842916f6 0x2bc4c882b5117e 0x28243c187790fd6) (w 0xc5c1de877b0e42 0xf5c0a78909131a 0x846492893f10e2 0x62603488950312)) (q (w 0xef40a7820b10e1 0xb5c21487831412 0xcb2105c895127e 0x25fc5c38ba10802) (w 0x1e0c50483bd02c6 0x26444928a73084e 0xbb6186893f015e 0x38c4c58c810d3d)))) (q (q (q (w 0x1c1c200832d0526 0x98417686b917aa 0x109a071c0af1322 0xef450487831d32) (w 0x38c4388211029e 0x2bc4c889250416 0x6241868895127e 0x1c2c0f88bac81c7)) (q (w 0x8bc1a6819f0346 0xcbc00580df01aa 0xac45d6420b8666 0x3540cf81a303e2) (w 0xcc4697800b01be 0x82c38387090d36 0x38c1e883d710e2 0x2bc4c889250312))) (q (q (w 0x1a44c640d5927e 0x2424492830d062e 0xb5c591842280d3 0x21341c388951c6e) (w 0x137c72340e39212 0x21344848e37070e 0x390a071c89501c6 0x136a0c4c14f0ffe)) (q (w 0x25fc5ad85650d4e 0x1db40a681630fd2 0x26340518e191cbe 0x225471b899115da) (w 0xf44484884d070e 0x24fc07183d710e2 0xf445c389908147 0x354051893f01c6)))))) (q (q (q (q (q (w 0x28e49280af00d2 0x1a542698c4b1cbd 0x27d44bf87070d4e 0x1dc43b687210fd2) (w 0xf44051898d1c32 0x213471b838701c6 0x2644484892501aa 0x1a444a893f015e)) (q (w 0x140424b878e8147 0x414084804d01ab 0x287c5ee85550b7e 0x1c845f487c913ea) (w 0x26040b183bd0ef6 0x2ea42d1897f08ca 0x26144c189570b32 0x38e2b68895117e))) (q (q (w 0x1c320d1c14f15e9 0x6bc0828109008e 0xa6438a814f16f6 0x1dec39d87210316) (w 0x109c1c28381077a 0x22fc4c189570852 0x53c2b6893f1212 0x82e30a8688808f)) (q (w 0x38c43881a3008d 0x352023c8951212 0x16fc08281090096 0x6bc1e08bdd0aaa) (w 0x282452787c9035a 0x58c3c187890e7a 0xf045298bdc81ab 0x424386804b009a)))) (q (q (q (w 0x58c0d681af020a 0x16fc26b854e81c7 0x1cf454987c30aaa 0x282c4c680e30e7e) (w 0xe1438a82210f26 0x255c1bf8a730712 0x4b448488bf1306 0x68e49f816308ca)) (q (w 0x1e438a82e71d5d 0x260c4ab81af01c6 0x38e16b8163117e 0x9f4173848109a1) (w 0x1d6c1108c8b0f42 0x125c3ca87990e9a 0x15542df80510a02 0x2a4c3e183c117ba))) (q (q (w 0x38c39f873d0eee 0x58c06a81a30856 0x168c4bf84651302 0xf4c43885991752) (w 0x255c02383d507ae 0x242445f89851306 0x15b444a893f056a 0xf542808a0c808f)) (q (w 0x125c2aa83630b7e 0x1f0c723838f0856 0x1cf406a8a930e3e 0x27d45b2873f0e82) (w 0x25fc232898102c6 0x255c2cc8ba90b46 0x15b445f89851306 0xf5c0c440d5870e))))) (q (q (q (q (w 0x213471b80d510e2 0x249403480a3008e 0x24fc05789911212 0x24fc44a8e85112a) (w 0x1a662a8404808f 0x11a051c6b90e0d 0x282459540478836 0x103402340af8f06)) (q (w 0x3563538b98808f 0x38e475866d12d1 0x191c3dd4047808e 0x68e3538d208313) (w 0x8461c5823906c9 0xd0211cc15b1d0d 0x1d3c11a4261820a 0x23c34b42938e2a))) (q (q (w 0x1d3c3fa82350d26 0x354a047c7150e3a 0x1ab434942998ba2 0xbb63e88221046a) (w 0x1c1a187c32d0d41 0x21438c432f94ea 0x1afc38343318112 0xd8671b88948683)) (q (w 0xd8e2b98163182d 0xe3e0718417008d 0xd8a211c5d11b15 0x18ea1b1c16314ca) (w 0x23f2220c2a10556 0x119634386890caa 0x1c12250c06f016d 0x3132268c353069e)))) (q (q (q (w 0x9bc51b44db978e 0x17441908c8689bf 0x1b8428486b48a0b 0xa9c64b450b8dba) (w 0x175e16b8c968a9f 0x2f9a303c6530f75 0x1844375462b965e 0x19ee61286868cab)) (q (w 0x114234dc08d143d 0xca460046ad8c32 0x1ade04e8a5a8d6b 0x171a373c1ff10c5) (w 0xe5c6b346fd83fe 0x1c2e03781a48e07 0x1c9e4eb866512f1 0x268239dcaf7063d))) (q (q (w 0x323a3a4c9e70ae6 0x1bc436f47638102 0x328a3c9c7f9084e 0x5921f6c3ed07e2) (w 0x1cfa0b2c7130e6e 0x27b40d743f1982e 0x10e421e85268e6f 0x83c065873a8f43)) (q (w 0xe14173842a8197 0x4345c7880a8e77 0xfae3bf83ea8fab 0x28fa3bfc5730ded) (w 0x193c31d47ff80fe 0x20ae1f4886e8c9f 0x213655282471545 0x218e15782a71b91)))))))) (q (q (q (q (q (q (q (w 0x25b23ffc2dd0ffd 0x196c4bb48bf8cda 0x11e4020465b8cca 0x23ae17c8b769183) (w 0x25ca47ec4d918a1 0x26da484c66d0cd6 0x5445b049818cd2 0x261630985fe9307)) (q (w 0x26264f084c712f9 0x210a4c7cd831115 0x211a4dbcb0719b2 0x20fa4ebcb071672) (w 0x283628f8e370206 0x387a529c2811ae1 0x1b1c7474a73801a 0x2f2c2ba8b5e9537))) (q (q (w 0x2bb61808df895b3 0x2bd618083071039 0x199c4a686451295 0x19144504af78cc2) (w 0x2c1e33086671146 0x26b24c1c5751305 0x29ac6474b1f8c8a 0x2ce64e08d789647)) (q (w 0x2d2e336866112ed 0x2d6e41c83891041 0x304a5b0c4c713bd 0x123431d4b658a76) (w 0x2e361838ea2970f 0x19ac5a58e2112e6 0x22a25c7c66d1cae 0x5444ce4bad9bba)))) (q (q (q (w 0x15f43cc4bcb90fa 0xafc1e04be78b02 0xae42144c0186d6 0x1cf43bb8783077e) (w 0x30be0d78c258e7e 0x21ba625ce17113d 0x33a2640c96b02b2 0x309450f82bd0582)) (q (w 0x1b6a643c3d902c6 0x25322efc5df0bb6 0xadc1df4bf797ee 0xade3c4877b0852) (w 0x25fe4bf810d1215 0x1bcc37b849f1875 0x30ee5308e40893f 0x10aa250c3010941))) (q (q (w 0x1bc0d04c3b9876 0x336601e80b09987 0x2ea674c2a7016d 0x3c71d4d11827e) (w 0xd3440e4d218012 0x27ac2e88ac09ae3 0x360e1e882b29af3 0x330a6eec0710339)) (q (w 0x3d40ce4de98806 0x3cc0a04df78b26 0x3cc200819e9c1f 0x5cc0b788bc9c3f) (w 0x2c3658689d89c77 0x4425f2c39f17c9 0x130c73541118e5e 0x31be3c18c6e8e5f))))) (q (q (q (q (w 0x3aaa72fc3071c29 0x5b44644e61860e 0xf40a0417182e2 0x39f609a80b29cc7) (w 0x39fe0ed81e31031 0x1b82740c4c71265 0x50a741c3890a76 0xe244bd4e878a32)) (q (w 0x3c3e04e8d920e 0x1eca747c00d0012 0x3a460068009001e 0x1a5a74cc1db10dd) (w 0xaca754c31709b2 0x15cc4cd4eaf80de 0xab40ce4eb193b6 0xa9c6fc4eb3880e))) (q (q (w 0x3ade26389789d6b 0x21aa75cc3b111e9 0x35744a64ebb8386 0x32c40d485549abb) (w 0xa845394ebd89b2 0x21ba760c26f1d7f 0x20a2761c8930386 0x23d2732c8931cca)) (q (w 0x2062762c3fd07f2 0x3a7a763c1c3039a 0x1ca44544ec9903a 0x3b1c68e881a8e53) (w 0x248c046888c9a3b 0x3b2e0e18b7a9d8f 0x3002766c1bf10e9 0x1cfc3a087770e3e)))) (q (q (q (w 0x2b660e18ad89803 0x3b3e0e781c9108d 0x3b460e781e1107d 0x3b2600788f51d91) (w 0x3c00680091189 0x7240e1883c918b 0x20fc0ea88609da7 0x19145b941d59da6)) (q (w 0x3a464df8e909da7 0x3b56425854b12f5 0x205a462c9971189 0x3b5426488390a96) (w 0x20bc6904ed78b7e 0x21bc2c1897c905f 0xbf41848e909a43 0x7340ef883e9db3))) (q (q (w 0x206c0e488169db7 0x14f442a4edb9db6 0x15cc5af89f49dbb 0x7dc17e843696bf) (w 0x3b861fb8b389dbf 0x3b8e1fd83f71189 0x2d7e4918b5f12d5 0x37ba772c81d151d)) (q (w 0x29ac4fa4ee78c8a 0x3b545af4ee99962 0xfec76f4b5f92fa 0x3bae03580b69dbf) (w 0x159a2c3c3fb0b0d 0x244e244a7894e 0x58c4b549c5801a 0x6c40d6808d1d8e)))))) (q (q (q (q (q (w 0xff61fe8c689d8f 0x1b42634cd9b124d 0x7dc0cf46d19bf6 0x7cc2c384369b37) (w 0x3bb60a889269bf7 0x3bbe5bd89f510e5 0x3a3a778c2fd016d 0x219427d4e8f90ee)) (q (w 0x262a779c44b090e 0x249277ac8590a7a 0x12ba77bc8450a7a 0x6dc70642b18562) (w 0x12be2f18e3e836f 0x3b62506c35d1419 0x8bc3674e0d8606 0x30e62ee8c388d9f))) (q (q (w 0x172263cc5dd18f1 0x72c3ff4e3f83e2 0x394e0e58e528fff 0x119205fc1c3017d) (w 0x3640db44658462 0x3b661808464836f 0x3bca4c1c1c31305 0xa945394ef3978e)) (q (w 0x1c1c09c86ca9df3 0xeea77dc23314ea 0x5644414efd852a 0x249c2bc88689dff) (w 0x3c0e0e288189e03 0x220c03f81bf1a35 0x3c16454883b1346 0x220a5bfcb7f107d)))) (q (q (q (w 0x21f2783c8a9037a 0x1b8a784c8a3037a 0xfdc21b4f0b87ee 0x2dfc0de8f029e1b) (w 0x21e40ac89989e07 0x249429d89289e1f 0x27343348976924b 0x150442a42e185c2)) (q (w 0x198c4e949cd930e 0x187c3434f1193b6 0x26a4334896c8c3f 0x3c56334897c9e27) (w 0x3c5e04086691061 0x34744168ecd1131 0x26cc29d89909a3b 0x24c4331892e9323))) (q (q (w 0x3c2678488589d9b 0x172278cc1bd10e9 0x15cc4cc4f1b83f6 0xef460c8cc89e3b) (w 0x158260cca09149e 0xf7c5dd4f1f89e2 0x3c8663584509777 0xde2791c78d08a1)) (q (w 0x15e46f84f2589a6 0x3c9e33289729be3 0x206a78acf1513a5 0x3c0c5bf886103a2) (w 0x24cc32e892e96ff 0x262c29d89ac9e07 0x249449b4f2993be 0x2ff471388969e57))))) (q (q (q (q (w 0x3cbe18184369e5b 0x3cc64ef865d13a1 0x2ea799c2151be5 0x3b444474f3580de) (w 0x77c4124f379d9e 0x39de0f88e7683bf 0x159c269856d078d 0x77c42343c78ad6)) (q (w 0x3bc0f8814083bf 0x67c200800e8ad7 0xf401f8ba91bd2 0x3aec4474f3981de) (w 0x3cee01e800c9d77 0x1a8a736c2871cd9 0x7c40cd4f3d89ce 0x19f433c89fa9e7f))) (q (q (w 0x76c0e7886093f7 0x73c4494ebb9d76 0x16642b24f41927a 0x25240e7889e9e87) (w 0x22e40e787809e8b 0x3d2601f80b29e8f 0x2da7a5c5991101 0x38940874f4d83e2)) (q (w 0x234e46984509e9f 0x43a7a8c4171e9d 0x3d5620b8f539212 0x3b9c58c82a30d9d) (w 0x85c58c8d489eaf 0x3d6610c8215044e 0x19ac7adc417021d 0x97e354825e9ebb)))) (q (q (q (w 0x248a7afc66b1291 0x2eba7b0c92f0cd2 0x3c9c4e54f6385ae 0x97e1ef825e9397) (w 0x272c331866912e9 0x3c9e20d810e9397 0x1a927b2c34f0809 0x205a7b3c0df01c2)) (q (w 0x36127b4c1e303c2 0x352c51b4f6b839e 0x76c3e04f6d91a6 0x3dc65ab85a89edf) (w 0x39fc43581d91049 0x22740e7894683b3 0x1ddc1ec8362928f 0x3dce33589d09cff))) (q (q (w 0x3cf27bac1c71095 0x13d43524f3d8d7e 0x12242b043298652 0x20142f18c029eef) (w 0x20167bb84928bc7 0x300e249848d0ac1 0x1a42570cae10de9 0x2b3c34b4ad395a6)) (q (w 0x3ec6104acf9656 0xd8650683609843 0x2aec1658029049d 0x183434485ff08f6) (w 0x283617f8a728053 0x7d409d8a0b1b41 0x3dde0eb88169577 0x3de60e981dd1031))))))) (q (q (q (q (q (q (w 0x20f264cc1211931 0x8947994f779eee 0x3dee0da8d4a9e67 0xfa47bec6a915c5) (w 0x3cce10c8f329eff 0x1a8269fcd3f13d1 0x2d4e3748b5d16a6 0x3e061bc85d11a5d)) (q (w 0x240a7bbcf791eed 0x3bfc4d149d793ae 0x123e252848e9dff 0x3de64a586651279) (w 0x3e0e32d865f13a9 0xc6018802d0a61 0x21bc4398dd110f5 0x1ddc54983bf07be))) (q (q (w 0x3e167138eef0e7e 0x20660e581c11031 0x20ea7c3c1630aa9 0x1edc7c34f898102) (w 0x18344e54f8b93ea 0x3e36711865719d6 0x3e3e07d84d31f15 0x3e2c60e84d31111)) (q (w 0x2d7e4b5856d16be 0x21447178cbf1131 0x1ff265fc90d1356 0x1994450883302c6) (w 0x32fc76b87cd0e8a 0x3e46332899a9daf 0x38e444c4ed79dae 0x25b271ccedb10a2)))) (q (q (q (w 0x73c4a54edb9e82 0x73c4a04f419356 0x24f40f188289f27 0x73c5034f9592da) (w 0x3e4c44b4a079abe 0x3e4e7a088a09abf 0x39727cbc4c713c1 0x21ca7ccc48117fa)) (q (w 0x223a7cdc8970382 0x3e764358847037a 0x2ea7cfc1c71079 0x24a27d0c03d0606) (w 0x395c0874fa3898e 0x272a7d3c41b1f4b 0x2d5c2d84fa9983a 0x3eae2db85d10956))) (q (q (w 0x3e9c20d810f1212 0x1a9c60c4fad83ce 0xf7c5cf8ae30f06 0x3ec66438f5a9f5f) (w 0x295a7d9c1c11d1a 0x1bac353860b1e4a 0x3ebc1bf8fb30dd2 0x36ec7c24a578382)) (q (w 0x3324269852f01f6 0x2b3413d877b17d2 0x295c49e840d021e 0x224c4378c8112ea) (w 0x3eba52bc97d12d6 0x276448a81c10712 0x105c33288a110f6 0x9ec7cc4acd97fa))))) (q (q (q (q (w 0x1a6c18683f09e4b 0x21ec04681c11c52 0xf645fe8f251142 0x2b3472a8fa887e3) (w 0x368452b83f1021e 0x3e447bc8fad0ada 0x15b47d68da114ae 0x1a6e2068fa487e3)) (q (w 0x94416a43f187e2 0x105c29882fb0cae 0x43c03c80fb1076 0x287c71987fd04f2) (w 0x2a9c0e08f991e4a 0x1d1444188a91392 0x15b44ed8dd10f7a 0x43c6e38f0484a3))) (q (q (w 0x1d141288953081a 0x268c77f8dd10f7a 0x15b452b83f113b6 0x1072128cda11f5a) (w 0xb2437488f50732 0x185c34c82a10862 0x2d1c31a863b0d0e 0x11345c584a511e2)) (q (w 0xde428885c90b62 0xedc6d082511f56 0x3fc4f742519f5a 0x27b46a643f19c8e) (w 0x241c20b810f1cca 0x7e4425882907e2 0xf642e481bb03ea 0x25ac449893d02c6)))) (q (q (q (w 0x3c5c39b469992fa 0x23c60b189b7173e 0x1bac17a86bd0765 0x23c430a820b0dca) (w 0x7e47118ceb17ea 0x377a105c41703ea 0x82c42648f18bc2 0x19a44a4420b8376)) (q (w 0x17245fa820b1393 0x19a44cc420b99d6 0x33ac5fa820b1333 0x305a105c5a111e2) (w 0x19b408749ef94ca 0x274a105c20b14af 0x1a6410589d38cd2 0x3e344788ceb17ea))) (q (q (w 0x7ec12885a11f5a 0x16a2105c2510b92 0x2e62128c445088e 0x77441646998d7a) (w 0x3e020eecf6910a2 0x16dc4844a659932 0x299428885a90956 0xedc20d810f0832)) (q (w 0x29967d3820b04a2 0x295a566c41b155d 0x4546974ddf8836 0x38ce295852f0be6) (w 0x3ec65f8ed716bd 0xedc2b6852f1c66 0x2d7e1058c1d14ca 0x12ac3c58f630d0d)))))) (q (q (q (q (q (w 0x14447c385a90f7a 0x195c2b68b5f09a6 0x25aa32bc20b1c46 0x195c5afc99b0cca) (w 0x105c42689cb1ef2 0x299472b810f1442 0x1e145cf46578416 0x25b47468e7f183b)) (q (w 0x1d1415b8a1e997f 0x58c7c387bd17d2 0x1be417d8ad6856f 0x293c13d8809021e) (w 0x58c2408dd11cba 0x264a56bc56d1e82 0xe2460e4d5f9abe 0x26ac48a89d91cfe))) (q (q (w 0x43c20b8cbf0cca 0x2b5c76d4c1d9cae 0x3de41ec884d183a 0x43c17d8b7716be) (w 0x82c32b8e571396 0x12ac7b8465794ca 0x32ba56bc5b70ba2 0x204c28885170e46)) (q (w 0x18fc25586f90b52 0x28244f74c1d8ada 0xb5c5d787830f0a 0x37f40b18c1d0d0e) (w 0x382a4f7c3d90ada 0x30743434caf86fe 0x24f260ec16307b2 0xbec60e4cbf9392)))) (q (q (q (w 0x25aa4f7c1cf13de 0x32fc4f78c1d9332 0x2a8c4848f13021e 0x82c532865715ae) (w 0x58c65d8f868caf 0x29963328f4093df 0x2d1a65dc40d021d 0x11044674dd18956)) (q (w 0x242465d4441894a 0x195c34d8ad71bfb 0x19944ed46578416 0x185c1d04e0b92fa) (w 0x382c56b89d28743 0x82e32b897d0416 0x3c8a32bc419120d 0x3e0c4ba49d3956e))) (q (q (w 0x2cc44c9465b8cb6 0x38ce105865a956f 0x2f7c43284d30e49 0x16dc2e8863f16ae) (w 0xf64392c56d05c2 0xf644a64e65927a 0x82c73287250cbe 0x2b5c17047259c66)) (q (w 0x82c7d582e09ccb 0x13d41964e7f9c66 0x1c9478d8e7e9daf 0x1c961058e331cca) (w 0x39964ce865f12d5 0x25ac105865f1339 0x179467547258e4a 0x16dc47b8fab15ae))))) (q (q (q (q (w 0x82c17087251c66 0x38ce06d880c8e4b 0x1872033c09b00cd 0x1ddc1b1409b9caa) (w 0x18762568d0e86c7 0x343e37285f30d3d 0x1a7c35083a71dad 0x14aa456c8ad0dd2)) (q (w 0x197c4be4e7f9a1e 0x82c3928ed793c2 0x1c9632f89e08417 0x3e7a77fc1f90b91) (w 0x2d1c1704f058382 0x43a791c4ab089a 0x19944d54f638592 0x9ec5854f6992da))) (q (q (w 0x25d41eb81d3072a 0x25ec640886f1096 0x105c4834b0b927a 0x2c2c1eb810f07e2) (w 0x3204437884b1126 0xc9c0144b0b927a 0x183422c8c818bfe 0x297452d89cb1ee3)) (q (w 0x3e0610583b70b46 0x24f444981cb1051 0x3e067c0865a9f07 0x3e166a58f8f1111) (w 0x397250dc45b1435 0x38bc13d815907ae 0xada13dc9ab10ea 0x47c087852f09a6)))) (q (q (q (w 0x37341df42b7882e 0x109c3c18a09149e 0xf5c58582b71d1a 0x21bc4ba88931db6) (w 0x306215bcbfd127a 0x2a743c185ab0a2e 0x20cc1c482fb084e 0x105c1eb84c9122a)) (q (w 0x26ac43d89d91e82 0x395c4268665021e 0x15b45fe82b71ef2 0x3e9c7c0820b16be) (w 0x21d40e08898856f 0x196a585cebb1286 0x388c5d442b7856e 0x36c3524dcd9ee2))) (q (q (w 0x272a717c52f1a5e 0x196c10582b71b9a 0x29a653481ac856f 0x50a6e6c2fb193d) (w 0x34f27c0c0ef022a 0x317c20d84510832 0x174447185e50956 0x3dec51b4d3d8b6e)) (q (w 0x106c7a94f7b8b92 0x82c15b8d3d1f1b 0x14c407d8f8a9f1f 0x91c4e9845909a6) (w 0x28dc7c2884c848f 0x114412382e108a2 0x15b42cf859b14ba 0x16da4e9c20b076e))))))))) (q (q (q (q (q (q (q (q (w 0x25b4789865f163e 0x3e3c15b820b13a6 0x317c123845093a7 0x16dc2e885e50956) (w 0x142a123c20b0ada 0x34f4789450b8fea 0x1fd610585a3056e 0x168c3fa82471e25)) (q (w 0x1fd615b820b13a6 0x17442558c5f0b55 0x197c4d649d38b6e 0x3e164b68bf5163f) (w 0x296c69e8f7b05c1 0x29a27bdc20b132e 0xc9c07d890b0712 0x11641e18531046e))) (q (q (w 0x389c4cc89a10ba2 0x296c2d18f7b112e 0x265c4b589411326 0x1fd615b820b0fea) (w 0x16aa4cbc4451911 0x265c1bc85111e46 0x16d415b820b13a6 0x179c18749998fea)) (q (w 0x10645d482330bc2 0x91c3228b30861f 0x25c2123c20b0b6e 0x100447a45e19302) (w 0x3a6c17a881f17de 0x43c32287fb192e 0x26065d4890905c2 0x91c10585a70bc2)))) (q (q (q (w 0xadc3fa89991f1e 0x374428885aa848f 0x265a2f0ca5b06f2 0x29742db85e10b92) (w 0x17244e947f58c8a 0x82c1db87f505c2 0x1fd612381bb056e 0x269c5d48f851e25)) (q (w 0xadc10587f50b46 0x52c0ee81de9333 0x23d4135826d060e 0x207c20081990806) (w 0x23c422887fb192e 0x16d40dd864517de 0xc3a0ccc5a50b4e 0x7765d489471932))) (q (q (w 0x362440e803f1acd 0x288479b8a0104d2 0x180432686fb0d42 0x16dc2e88d3d08b2) (w 0xb8422485b50376 0x1fd40cc83b703ba 0x82c15b82471332 0x7760498f468333)) (q (w 0x1e0c20d8b0b084d 0x5641eb810f1832 0x264c4a1887504f6 0xdc45a941df8d72) (w 0x174c2e48abb0d42 0x282c52d86111a96 0x91e35c86e51caa 0x14c41a7811b0765))))) (q (q (q (q (w 0x2a3c79e85f31a82 0x1b945058419145a 0x9ee64c86b916ba 0x174c20c8a2d0d41) (w 0x282c35c8c9904f6 0x1874033822484f7 0x81c1d98ab3082e 0x2ec2674067895a)) (q (w 0x17cc298813d0276 0x19c1d18a2d151e 0xd3c20282a7145e 0x14442d58d41095a) (w 0x2d743058e7f09ea 0x282c1bf81df091e 0x6042b686b90dca 0x82c0cc824704f6))) (q (q (w 0x3c944504067876e 0x20c71488971126 0x81c08782a7004a 0xf441d18417080a) (w 0xc345168347095a 0x1a8427a85ab1a82 0x19c2e9837918be 0x1ae45ae8a0b0ada)) (q (w 0x664123899704f6 0x9ec58583b70416 0x82c0cc8247076e 0x1a8427a880c804b) (w 0x18446a585d31112 0x282c1db80251752 0x66435c86e51caa 0x1ae45e640258416)))) (q (q (q (w 0x1ef41eb8c2280cf 0x3e2c2aa8861111e 0x309c5bd41df97fa 0x21cc44b820787ae) (w 0x6ec0da81df1282 0x296c6a585c901f6 0x1ae43728e550ada 0x10120efca0b06fe)) (q (w 0x35045a7834f1592 0x1ae41db81df132e 0x14442698a0b1caa 0x2ea430a82e083bf) (w 0x94033888903be 0x1ae43728e551416 0x1a6c012c20b0332 0x17242188c9680cf))) (q (q (w 0x265c6f085e08333 0x66632285b70332 0xf0c29880331a71 0x2d2a0efc5d108b2) (w 0x19c206810f0332 0x1142123c20b004a 0x1914478881f0ff6 0xade5a5810e84f7)) (q (w 0x169c2d283ff04f6 0x82c012840d048e 0x1444295406780ce 0x12ac30885f308a2) (w 0x3b141fe8dab0ba6 0x2d7445683a711ea 0x1ae45058e550dca 0x82c1db802500ce)))))) (q (q (q (q (q (w 0x19e74c893c804b 0x82e4cb89d31ba1 0x25b2123ca171299 0x24c2187c9ad0cbe) (w 0xe9e49183718cca 0xe9c2098e570fc9 0x11260128da10b5a 0x3c1441f81d310c1)) (q (w 0x20ac4be448f9f3a 0x37846e88b3a899f 0x187628883788bc3 0x11247d585e105c1) (w 0x7044a945e19b42 0x24243f247f59106 0x2d3c31d88cf0592 0x16c42558e5506f2))) (q (q (w 0x36842248fab0c3a 0x26a2d6c5ad0bc2 0x16c425585ad1422 0x3eac1bc861d169e) (w 0x36842f08e550892 0x9420983a68893 0x16c608e87688b5b 0xe9a2d6c5ad1f49)) (q (w 0xc1c3fb45e1804a 0xbec6bf47e58602 0x248c7d18932901b 0x20ae1218984903f) (w 0x22b622f824b0c01 0x24b46758f711ec1 0x261456b8f60930b 0x261601285ad0892)))) (q (q (q (w 0x26144ccc65f1265 0x248a4c2c0251246 0xa12508c02514ae 0x2612142c4ab094a) (w 0x77c7a94a178826 0x23c42088ceb145f 0x168450b89850b5a 0xa147a944498892)) (q (w 0x2b5c30e85a9130a 0xa162d6844904a2 0x14c411b80fb14d1 0x11262e884590786) (w 0x3ec51f80811045 0x3db41e882d705f6 0x248c496827b192e 0x142a13dc41b111a))) (q (q (w 0xf844fc823b0e3a 0xfc43a08a6907ca 0x7041c48bcf01fe 0x21145db8d568477) (w 0x9ec49986050476 0x5440e08449125e 0x1bbc346841b111a 0xe2449589271166)) (q (w 0x24044918a57126e 0x31ba11dc91f10d2 0x2f3c15880b50e7a 0x36ac725803102a2) (w 0xecc0948205111a 0x2aec42281b5086a 0x22242e484f50376 0x1b941bf8d4b08f2))))) (q (q (q (q (w 0x1ae447b8a0b0c36 0x2404493891f0476 0x24b452d859b0b3e 0x248c1b885a310d2) (w 0x35f20dac025050a 0x9449188230332 0xff470d4199850a 0x1ae46a98a0b0c36)) (q (w 0xdc40da8dc70332 0x24b414285a314b6 0x3a020ccc0251246 0x82c74041b5873a) (w 0xa144948923125a 0x18742d54205804a 0xa144cb89d3040a 0x3a02102c5e10332))) (q (q (w 0x24b45d4892317ea 0x2602105c285004a 0x82c14285a7125a 0x66449485e1040a) (w 0x4dc0cd4205804a 0x13442a784048417 0x282c04d86451b56 0x3a0204dc6b9132e)) (q (w 0x26c5d486e50c2a 0xa6435c8929125a 0x26c0da89288137 0x248c0cc85e1040a) (w 0x3e92012c285004a 0x172204dc0250826 0x104c470419983da 0x104c0ef8450836b)))) (q (q (q (w 0x16dc62f859f0bca 0x9414285d113a6 0x21840eb881a83bf 0x942098f5283db) (w 0x25b20efc09b03be 0xb5c64f406780ce 0x26c2098a2e840b 0x941fa8a7f1752)) (q (w 0x229a012c28503be 0x222a04dc9b1039e 0x28320efc90d039e 0x23d4772423b860a) (w 0x24f4558889284f7 0xac63368922850b 0x104401284171421 0x20640f64025804a))) (q (q (w 0xde430e846283db 0x2cd44bd4371804a 0x25ec33289d887c3 0x37c457e880687cb) (w 0x101619e8cea87fb 0x10d61de8afd1909 0x1d14224c4b7035d 0x118e25985570f7a)) (q (w 0xb5c03c823705a9 0x1dcc21581b106d2 0xdc2259c78b0e8a 0x103c45243719682) (w 0x12c402b863a8a17 0xd8444544b18916 0xbe408743619c6e 0x119617f84648a9f))))))) (q (q (q (q (q (q (w 0x296a2d0ca6b0a4d 0x1ae472a86e50c2a 0x241c6ba88928b5b 0x27d471a45e192d2) (w 0x102c0234605835a 0x201e04081b08c37 0x2e6462383530da5 0x23c6035819c9033)) (q (w 0x10123efc7df0ab1 0xd4c1d944058b1e 0x287c4f68b9e91ef 0x53c39b8d3a925b) (w 0x1ba430a8c5a92d3 0x1b2459c49818dd6 0x53c0d7498588a2 0x274e17d8836932f))) (q (q (w 0x33628180cd0f1d 0x140e28680c10f1d 0x9da286c2af0341 0x9de122860f073e) (w 0x2dda1cfc6c51731 0x3722155c7bb0556 0x2836180878f8c92 0x3f409880c10359)) (q (w 0x23ec33689788183 0x2294508c41b01fb 0x19844ee4a17839e 0x29767a48ba8945f) (w 0xfdc0c98b2d1671 0x103c4a7419387f6 0x10344a74a8f942e 0x3b7c1818b389567)))) (q (q (q (w 0x4d409b80f30162 0x253c1848a2e9577 0xf409e8dfa945f 0x2acc47d8a2f0162) (w 0x253c4e0806b00b6 0x2ce247dc83710b6 0xe940a54a2f874a 0x63403783031672)) (q (w 0xeac5174ab390fe 0x1bc5598437145f 0xb401381930166 0x253c06c88fb0f36) (w 0x9e43f883710b6 0x10dc1fb8daf1671 0x27720c9c06f145e 0x64c3cdc3091d6e))) (q (q (w 0xc0c66c419390fe 0x66c1fd83f71672 0x64e43f81931576 0x2ec47dc1950295) (w 0x10dc1fb8b39007a 0x3cc65c4ab3945e 0x2acc05483031672 0xfec1058ede9567)) (q (w 0x9c0c98ab300de 0x70c42d883710fe 0x2a3c45281c9039a 0x9e50b894f0376) (w 0x3b7c0c9cd110335 0x82e17e806f07f6 0x82c0798fa11671 0x66c01e8ee0951f))))) (q (q (q (q (w 0x82c5178a8f0282 0x6547978b38951f 0x2ce2559ca2f01e6 0x50401e80ad1e1a) (w 0x82c5178a8f1566 0x7340e1883710fe 0x253c0dd840f114a 0x27a056c027142e)) (q (w 0xe40d380b700b6 0x103417e806f0176 0x63c7318b388417 0x10da547ca2f07ee) (w 0x82c5178a8f0f36 0x7340e1883710fe 0x9c50b894f0376 0x285c4a7850b015a))) (q (q (w 0x216c0e4850a804f 0x9e50b894f004e 0x26ba056c14d0365 0x672013c0271b76) (w 0x3582105c06b02d2 0x2de45b1450b9586 0x714423479b8a82 0x49409088b8942f)) (q (w 0x28be2d081b2824b 0x2a3e18b814f0fa9 0x1c1a356c6ad146d 0x1b1c3748ab3869e) (w 0x2b0e65385269577 0x43a073c0e7114d 0x1edc2ac4ad785ea 0x2bf625284908f6f)))) (q (q (q (w 0x24ca538ca711c31 0xa541df4b2d862e 0x26dc4eb429d853a 0x154e2b68552936f) (w 0x240a4ebc59f0271 0xc5c1b54b319eb6 0x2ce6209810e966b 0x55235bc58d0d6d)) (q (w 0x182c5e94b3b8ca6 0x136e32284da96a7 0x115a5a8c65316a1 0x185c54c8bc317c6) (w 0x58c3db8a1e9533 0x2a641558e208f6f 0x15525bccb990d8e 0x18144934bcd89b2))) (q (q (w 0x36f437646059dde 0x198c4d54bd38c2e 0x24246db88e89833 0xa8c3844c239396) (w 0x316e3298b190882 0x36ac2688eb511e9 0x19142ea8be31416 0x1bb25f1cb791396)) (q (w 0x388426d84d10c2a 0x25c458d8bd315fa 0x367226dc6450c6a 0x1b1c710861705ea) (w 0x308c58c828709b6 0x272c48488e917c6 0x71c53144db96f2 0x71c1f846ed81fe)))))) (q (q (q (q (q (w 0x23a6746893c87e3 0x298e2a081010a45 0x1264242875d04f9 0x3e1c2ac829100a2) (w 0x1c8c5f483c1077a 0x58c34b87ef0fda 0x196c2e882e080a3 0x12162bc8c168523)) (q (w 0x2f3a24cc1c110dd 0xe405c475d82a2 0x105444a4b79812e 0x186a44ace85071e) (w 0x186e44a893f0812 0x2ce244ac5730b7d 0xb40a1493f8576 0x2ec05c818d179f))) (q (q (w 0xb405c4bd38072 0x308e0cb80ba97c7 0x11ea637c0ef0339 0x104c0234035806a) (w 0x32261618368808f 0x1baa64cc5f30dc9 0x30fa47bc6e511ee 0x7d42e44c3f84ba)) (q (w 0xb5c30189fc994f 0x38a4fec6870d02 0xf2c2b24047808e 0x38427c40e38d3a) (w 0x155a2aec5110aba 0x351234ec6f90c4a 0x4346b08e190db2 0x1fac3d687bd0ee6)))) (q (q (q (w 0x1e6236cc4d90f72 0x306a65cc5350a72 0xd0c57c4c1b8d52 0x4c412d8015052e) (w 0x6c4099842b0182 0xd0e20788a284b7 0x159257cc3d11d49 0x170266cc5611b96)) (q (w 0x704443437186e2 0x96e12d84269a7b 0x48e09181270f65 0x247a093cf9b1281) (w 0x323a6a0c9370712 0x354e48c88a5004e 0x355e4ce81631265 0x31e26bacecf1285))) (q (q (w 0x34041dd4d7d8946 0x1d72680c77714f2 0x29545dd475d9c9a 0x362618b8e431aff) (w 0x36862928a671c31 0x36be70c8a61173d 0x1f7e4fa81630fbd 0x1494293850109c5)) (q (w 0x140625e852489c7 0x2c6477382a1192d 0x1c2415186369b7b 0x372e32f89788c6f) (w 0x43a70dc661021d 0x311c4f14e298cce 0x261271ac37f0712 0x175430b8db71aaa))))) (q (q (q (q (w 0x2ccc62386eb0dd2 0x27041bf838913c6 0x3c824c2c4171232 0x26344e7852f09ca) (w 0x6c46a9866901f6 0x1e0c4cf873d1822 0x27944c28b9f125a 0x284445280271382)) (q (w 0x325c1698079082e 0x274a167c979059e 0x180c0a68d9d0ffa 0x1a9c28986dd1a3e) (w 0x9c4e08a751636 0x1e0c39e8a11114a 0x26324e9c78713f2 0x274c4cf8a130fbe))) (q (q (w 0x9c71a839f13c6 0x105c48c8a11114a 0x18ec23e8b190baa 0x1e0c527873d0c8a) (w 0x12943dd8c56873f 0x18ec4e0839f08a2 0xe7e58c85d50c8a 0x317464b860d19e9)) (q (w 0xb5c58b47df8c8a 0x17d430582d513c6 0x17543ef839f146e 0x105c48c80271632) (w 0xe7c1648c96873f 0x149a1cfc2cf12f2 0x263422987df821a 0x121c2698b7d0c02)))) (q (q (q (w 0x16ec63b85650c66 0x53c4e7899f10fe 0xefc334814d02c6 0x22944e08a090f52) (w 0x18ce13c89791422 0x1bd437b829b1af9 0xe244f186e90d4e 0x2e7c1bf82590702)) (q (w 0x23543c18809175e 0x18ca43fc3d9004e 0x105c48c828705a2 0x14bc6088ae48c67) (w 0x354c07d899f131a 0x27040408807143e 0x9e50888a5004e 0x267c23e8e93135d))) (q (q (w 0x1444272863d0dfa 0x216c298852f0bf2 0xda44c680fb01fe 0x19ec16a82371c82) (w 0x2614013883705f6 0x284445289c10c66 0xf6416784171232 0x60c39e839f13ca)) (q (w 0x25e433489cf149e 0xa622c8028804f 0x20dc0408d53131a 0x19a44e780271b9a) (w 0xe7c4f2887f0e7a 0x284445284171232 0x295c311897913ba 0x24d46e5872712f2)))))))) (q (q (q (q (q (q (q (w 0xb3e2068a56804f 0x9e013894f12f2 0x1da1cfc7370851 0x3643a845f980a6) (w 0x19ee0f88dc28c67 0x35ba26fc4df192d 0x71c66046fd870e 0x5b40cd4727870e)) (q (w 0x1cde07a814682db 0x323a41bc1fd0175 0x35d22d0c10d0b42 0x214444c885b838e) (w 0x2bd405a487f9e6e 0x235677a89ac914b 0x269a48ccbad1131 0x1af47444935928e))) (q (q (w 0x40c29243998732 0x145c2d9494f8a7a 0x26165f4855492f3 0x224a4c6cd7f16f5) (w 0x185c6e9499f9eea 0x4e62ca8138935f 0xcbe22386c5065d 0x347a4e0c53b0b7d)) (q (w 0x3be24e7c44709ca 0x3d0c58545e58bca 0x27763298bf293a7 0xc0e18183ab086d) (w 0x21ac44781bf1049 0x4b442d49e383da 0x7f60fe830290b7 0x82a13bc30704ed)))) (q (q (q (w 0x113c197420b83ca 0xcbe0e386fc8607 0x2d1a227c44f139d 0x395458746fd9c46) (w 0x28460d38ec6939f 0x1872572cb891de5 0x11146e8461d888e 0x8b611686ac961f)) (q (w 0x25a2356c20d11ad 0x176c61f48d78382 0x2e260f88bd292d3 0x3325d6c6510e11) (w 0x7c473e40cd887a 0x29760f88a5c97a7 0xe7a226c44d161d 0x221cfc07f05ba))) (q (q (w 0x149a587c3ab074a 0x14ec5014c3f88a6 0x2c7658e888a99eb 0x3bb2525ca4b1381) (w 0x3e244544d1f9c4e 0x35be336896a9aa7 0x343a6bace330d45 0x3c644284d0f8d76)) (q (w 0x5442314d7f83aa 0x372e2068f409b87 0x118c0b184131261 0x19b4087866516be) (w 0x37446fc8eb09ba3 0x19b408782f11b96 0x372e7b486650cb6 0x2fba2aac8db0aa9))))) (q (q (q (q (w 0x51c42548db8cb2 0x1a1c76086809ba3 0x692719cd550c8e 0x1560c2818100aa) (w 0x248a0c0ceb3033d 0x38d6449896b02c6 0x1a9271bce590515 0x612721c4f50656)) (q (w 0xcdc0654e4b80b6 0x26e04d8950866f 0x277a6a0cd411201 0x393648b894d0712) (w 0x34c272cce33186d 0xabc5ea4e63816a 0xe245cf4e7d8146 0x3a1608a856a9cff))) (q (q (w 0x392749c57312f9 0xfa449c40e5822a 0x341a553caa710d2 0x1540cf4e998d82) (w 0x3a4e749896a80ab 0x3a964bd866913a1 0x18f25d5c3d91755 0x2dd231ec6350bca)) (q (w 0x2d605b80b503e2 0x299e1b58a670a4d 0xf041ec831713c9 0x43444f49e5877e) (w 0x1dd431d489f9226 0x250c0eb882c8eeb 0xc6a0ecc1d910ea 0x1af4260431b891a)))) (q (q (q (w 0x36410c86a48983 0x123429785651a56 0x1af678f84f1178a 0x7a601c81e90285) (w 0x16fa5bac4c10c79 0xa3c356472f8e5e 0x3ace1de83bb009e 0x114219fc46b067d)) (q (w 0x36025d6cba9175a 0x21fa75bc2ef05e6 0x128c51c4ec1881a 0x5b6077816c9473) (w 0x3d6a763c03911e5 0xc5c1fe4ecf8cc2 0x132e26c84ca87fb 0x3742770c4131d99))) (q (q (w 0x6bc3028f1701f6 0x1e6c21487830e7a 0x3d8455181ed1c4e 0x1816334884a83db) (w 0x26dc6098541139a 0x7ac2e484170376 0xf441f7835503da 0x32fc26886c10e0a)) (q (w 0xb5c17d82f911ea 0x11e47528e9b156a 0x8b42d68025192e 0x37842ea8a5b146e) (w 0x272c0878645186e 0x167c2cd85a31212 0x1ed42ab41ed8b1a 0x7b60f682e0845b)))))) (q (q (q (q (q (w 0x27622a0c3a5086d 0x166e4a58915162e 0x50a3cdc38913f9 0x21ea3dac14906a2) (w 0x2ff443449cd8cca 0x2ad6713892702a2 0x6b22fcc5f90171 0x194c5974b179782)) (q (w 0x374635c8b5c9783 0x24f24e6c9cd10dd 0x20826f0c86f07ae 0x26ea713c9030396) (w 0xbd47514e9b8cca 0x346c64788669dcb 0x228c0e0887c9dcf 0x267e4cf893c9ddb))) (q (q (w 0x1492559c3531565 0x1d043d68eef896a 0x109c19f85be9de7 0x1ce43c187c30852) (w 0xcfe1eb873f0e7a 0x13646588a951991 0x2cce3468b32952b 0x24a231bc64d0c6d)) (q (w 0x21d444c894311ae 0x39541a7827a9993 0x9ee0518a0b1ba2 0x34f272ac5d11ecd) (w 0xf0a584c3d71612 0x34962e884591a4a 0x39162738e4517b1 0x21d21a0c5a50681)))) (q (q (q (w 0x104c48f4ef983a6 0x3c363a289f51e0b 0x3c3440186790dc1 0x19840878951136e) (w 0x3c645fb89529e33 0x1f3440188950dc2 0x26dc4a8854b1e1a 0x240c07f85b510b6)) (q (w 0x1240b24bf7908e 0x3041b48e190036 0x1cd43b98a2b035a 0x35b436f88030e8a) (w 0x24ec51b89530d52 0x16d442d854b116e 0x386478240c181fe 0x367a6b6c0ff0ee6))) (q (q (w 0x200c37086030182 0x152c5fb8d6d0f9a 0x211c4db890312a2 0x28dc33c894c8183) (w 0x1b84354860312a6 0x19e62a588030efa 0x2145fbc46f0a05 0x4cc09883690036)) (q (w 0x1cd43b98a2b035a 0x16fc24e86790e8a 0x152c45b893b128a 0x19e607f85b510b6) (w 0x1d143b98c891455 0x30408786790f9a 0x240c4a8884701fe 0x47445c40c1936e))))) (q (q (q (q (w 0x137c1854679822a 0x197c4a6485b992e 0x9ee73e827a9913 0x30de3228c61186d) (w 0x228a460c2751181 0x31864a688350396 0x285a6b6ce271115 0x205a50bc825194e)) (q (w 0x285c0e381cb194e 0x3e1a40bc9e31442 0x351250bc4d90db2 0x120472e4d458d52) (w 0x25408b81b88903 0x3dc1aa81a09c4f 0x27d207bc00b00d6 0x360a1aacb9f13da))) (q (q (w 0x360e215842705ae 0x6821cbc3971c1d 0xace03982b30956 0x2c2a707c5150285) (w 0x192431d4e5d9b76 0x1ea43c587929e0b 0x197c43747938f62 0x5a404881b89e1b)) (q (w 0x276458684809e33 0x14a46974481926e 0x17046984b0d9a72 0x326c1658d8e9e3f) (w 0x23d46a842cb8c16 0x35d43744f21938a 0x114427386bb0a5e 0xc040378f4c9aeb)))) (q (q (q (w 0x3c960f28f189e47 0x14aa797c6670f9d 0xfec0074c999932 0x343c2954f3d87ee) (w 0x17cc7174d0f88a2 0x17cc7214f418a56 0x26a27a0c52b1e82 0x1f411c4edd9dba)) (q (w 0x1d2203ec1b1035a 0x9a7a6c56d18aa 0x194c38440278826 0x65c0a54f6787e6) (w 0x216c75a86ce9edb 0x9e01380fc90b7 0x265a07ec38d06d1 0x6c27b8cbbb14aa))) (q (q (w 0x3dee7798f75896e 0x17227c2c4b5172d 0x105c4724f898402 0x218c20348e58816) (w 0x3e3e0ac886a880f 0x3e46425865f10b1 0x153e336854f108d 0x2152302c60510a9)) (q (w 0x27a40124f5d9eba 0x2d043068c809f33 0x14ac2888f9918e6 0x29342a74c818b82) (w 0x2936344854f85ae 0x26da2a7c1bb0a9d 0x27e436e8417081a 0x1bcc336880f021e))))))) (q (q (q (q (q (q (w 0x180c2a786870c7e 0x2c9442e86a9149a 0x20f44278025004e 0x320422c8ceb1682) (w 0x17042e4856d0376 0x1814425885f10a6 0x17042c680248a9f 0x1702526c54f107b)) (q (w 0x3e662a78c8183da 0x2a5a7cdcb370a9d 0x3e6c7cc854f10a6 0x198442c454f949a) (w 0x153e2a78f9090a7 0x29361ec8caf173d 0x212a54bc6ad077d 0x21064208caf8cda))) (q (q (w 0x36340134f998836 0x29f27cdc4531b1b 0x82a7cec56f0ae2 0x3e6476840f781ee) (w 0x10344204ed190a2 0x34ce69980269083 0x20821b1c363004d 0x2044bd4cf199e2)) (q (w 0x103c4504f999072 0x3e8e07f854e9f3f 0x15922f3c5e71ae1 0x1a940134d718b1a) (w 0x3ea6207888a8d4b 0x37ba2dbc5b7004d 0x37ba7d5c4090ba2 0x4340234fad8812)))) (q (q (q (w 0x3aa471681b29f5f 0x3eb2716c10d02c6 0x3ece1178ea70baa 0x2f5251eca3d004d) (w 0x3e8c2194fb5804a 0xaac34c8f208867 0x126624c893c9f47 0x323a7dbc5c91615)) (q (w 0x1f0c3a287a90a02 0x1a72280c10d0f9a 0x248a34eca9314f2 0x19b44be896b190e) (w 0x26be4d7810e990f 0x3ada7dcced1108d 0xbbe17782f31ed6 0x241c4918d8910dd))) (q (q (w 0xbce449897d1096 0x120a59ec1631679 0x3aca6c4cc350d86 0x3ace12c83170702) (w 0x3ade080853d1ef5 0x9a7b5c66d1eb5 0x17442604a919522 0x1dbe3b788a69f77)) (q (w 0x9a278c4f1004d 0xc8c01343218642 0xc9619280268647 0x9a361c6c3004d) (w 0x1a8401346c18d82 0x1a7e34f80268d43 0x9a351c6a3004d 0x1a3436645d18ba2))))) (q (q (q (q (w 0x288e51180268d9b 0x13f222bc68d08ad 0x1ae401344fd8d1a 0x1afe35f80268d73) (w 0x9a273c4e7004d 0x13bc01344eb89d6 0x13de27b802689df 0xcca27ac4f5004d)) (q (w 0x1aec01343338d1a 0xcae19580268d77 0x175259fcb3f004d 0x1a345aa45d58d1a) (w 0x2d665ac802696ab 0x9a5efcbdf004d 0x30d40134bd597aa 0x315e3468c56986b))) (q (q (w 0x9a639c68d18e5 0x317c0134c0b9816 0x2fd65fa802698bf 0x9a500ca01004d) (w 0x2f640134b5796ae 0x2fb65f6802697b3 0x9a592c68d1649 0x30540134c9b9936)) (q (w 0xcf6346833c982b 0x13ea4f4c9e9004d 0xdcc01344fb8d1a 0x232e465802686e7) (w 0x9a04ec68d0139 0x2e840134a0f941e 0x34de69b80269743 0x9a69acd35004d)))) (q (q (q (w 0x30c40134c95992a 0x23e634688f89863 0x273a689cd13004d 0x1a3437f49cf8d1a) (w 0x36fe6df80268dff 0x9a6c3cd87004d 0x2f440134d499a92 0x381e703802697a3)) (q (w 0x1b3a702ce05004d 0x1a343e546cf8d1a 0x36ae6d580268f97 0x9a1bbc377004d) (w 0x38740134d2f9a5e 0x303e60780269c3b 0x9a257c4af004d 0x38f401345af8b5e))) (q (q (w 0x28e05180269c7b 0x9a505ca0b004d 0x3a7c01345058a0a 0x305e60b80269d3f) (w 0x9a14cc299004d 0x3a540134cdf99be 0x213642680269d2b 0x1b426bccd79004d)) (q (w 0x120c01346d18d1a 0x3bee3468efa8907 0x9a572c68d15c9 0x1ad401343298652) (w 0x3d5e3468f568d6b 0x9a09cc68d0271 0x940134f599eb2 0x38be7178026804b)))))) (q (q (q (q (w 0x9a34cc699004d 0x1a341f04d3f9a7e 0x2066346881887c3 0x9a4ebc68d13ad) (w 0x16b40134ec99d92 0x3a9e75380268b5b 0x1b4a35bc68d0d6d 0x363c01346d38d1a)) (q (w 0x38e07180269b1f 0x9a1ccc399004d 0x39f40134485890a 0x3a6674c80269cfb) (w 0x2792260c4c1004d 0x374401349e58d1a 0xc6e18d80269ba3 0x9a721ce43004d))) (q (q (w 0xd040134b7596ea 0x349669280268683 0x9a72ace55004d 0x343c01342cb8596) (w 0x216e346885a9a1f 0x9a586cb0d004d 0x3914013427b84f6 0x3d067a080269c8b)) (q (w 0x9a202c68d0809 0x20f401344238846 0x20f66ba80268d1b 0x9a35ec6bd004d) (w 0x3eac0134cc5998a 0x3eae7da80269aeb 0x9a7d1cfa3004d 0x362401342918522)))) (q (q (q (w 0x9e7dd80269b13 0x24ca5adcb5b1049 0xe247bf4fb5848e 0xf7c31483be9eff) (w 0x3862314c1590af2 0x1b2a7ddc7830306 0x8cc38487070ca2 0x34c0c281a08467)) (q (w 0x1b2e10084328ca3 0x2282768c1e11da1 0xe6a7dec87b0386 0x240a385c3ff0e16) (w 0x240a7dfc88b081e 0x70c7d44fc19a5a 0x121c2ca84fa9f87 0x2edc4104fc58896))) (q (q (w 0x2a1e1ef8a869f8f 0x1aa46428a390de9 0x34b669684369473 0x1c7637a829b0e39) (w 0xf40a58195106d 0x222c0e18867195a 0x6ec1d78437081e 0x7240f08fbe9f93)) (w 0x74c0de8fbe9f97 0x3f2c48685a310ce 0x1bd9086 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,846849518089030855946956030024),(18,121510666362994),(19,1121525515335147634),(20,1085494518219350198),(23,127008760782983),(24,14429577351),(26,1044945624603099271),(29,7416311777694326096007),(35,14362787926),(40,19109802617489906538005272892369387551),(42,4462669911486872350414054800654482),(51,1008911880116879393),(52,5132046387855317505098096957554844),(62,7890565457472423925014783756255249),(65,86871082655759),(71,4125806661722910743014263376384913609589063714),(77,9150593972440189042721),(78,9335137998014477049971),(81,1139547609687883890),(86,1288114707659669518),(87,11843327642267988451354),(90,60150553536432805996773516),(95,2535548817783202240660741470543901),(96,5030619471559233034823523358998559),(101,282270278373146871828672757766),(102,2028471242300489109506482273075206),(103,916177787583101432530488442964),(105,8117414157133615882380),(106,136905372786805),(113,9039895508444775866482),(114,64987511238522682488291475),(115,9335137963375833579550),(116,1139544862318485692),(117,10884029392041627942946),(123,4462655047742924050855373231497355),(124,121508719665298),(126,11437526291493953937430),(135,1425454),(136,118477903405421912725274630),(140,716156463526002742),(145,8855405529915917942896),(146,7932964730244871307328),(147,8043645194137707954209),(151,139101711220815),(156,9335169526510470668403),(170,136905372827849),(174,122407096840658888262115334),(178,1825580289944514897476308764278790),(182,56826413324833400894414988),(184,8264983604474263158880),(192,5111711971772808855189187672096916),(193,3383607),(196,1121528814138876109),(201,3813551096499689358700880822673548),(204,15100797073),(209,13651694059682269716535),(218,102816551452718),(219,85222285762590),(222,9335047896880441114657),(234,711654513232846881),(236,1008911880117420065),(238,3894655970672827581642032573849633),(239,8264961087019841667105),(243,15100797085),(244,5866753748655930482823),(245,15100797081),(246,139103657795805),(254,869298093518168209),(258,132506654941233),(259,19647221536757595215470614),(260,80273610948643),(261,8117283551094550700171),(264,11437526291494759424041),(265,91819019944070),(266,94018043199622),(267,98416089710726),(268,124804368777350),(272,14905419600110310195234),(273,92918531571846),(274,95117554827398),(275,99515601338502),(278,1445706064028319770),(281,9335137989766931775669),(282,194620672491619),(284,117570471193471488694116358),(285,8892357570357997478059),(288,12027736546106405347334),(291,8855301932278463569979),(295,819750800968704134),(296,1135030266232520905),(301,239478555724302879372056982676053456799775627191435274),(303,2535600816706162261670368614023197),(304,117570471175457090184601610),(315,8892371075658583056529),(317,139104932823154),(318,10994736874783114616842),(322,475416730533405106881914126350),(325,837765199746654346),(328,16107987058),(329,262474119626695491017844785186),(332,9335174026812368273522),(334,1414190210337841178),(341,136905372786861),(344,12482723887),(345,507612242114560930430376452250),(347,1966254),(357,9187564045425672855666),(358,100067437764751),(359,1581135),(367,1080959577744744497),(368,1966310),(374,549957784193497929607120731413282958934050),(375,475423383278404302773246763041),(377,623978001565770236149292228686),(385,1139547609620979900),(391,16107962464),(397,8670956121169920614514),(398,11289920813158069854226),(399,11289920815357093109778),(400,100617462112370),(401,102816485367922),(402,99517816004722),(403,118210789040295),(404,1017931725567844466),(405,102816350888050),(406,837769598330101906),(407,2398324453952106733582),(408,122406174417886809864421391),(409,837769598262722675),(411,282270278373169389826809610246),(414,1040451375120064627),(415,390660774542806199975480254115423709274138),(416,1139527816330846322),(417,131954348261406),(418,517249969341432039186687935647780430217282),(421,792729752825061391),(426,309512515282083774287235506198),(432,963870386419859479),(433,1032479775902164654429017956383),(438,8892398125847945208020),(440,1035953273722036424),(441,9187537022178641166450),(443,1017931727581429874),(444,126458267320520),(446,571983915489858026226276548746),(455,14362820694),(459,55315034689386229911437448),(460,9187564043223428407410),(461,869296444452053046),(462,139104932995265),(463,19647258389713345988214801),(464,136905372393641),(467,15704997946),(470,132506990420141),(481,127008761258150),(482,9150404799260976144438),(483,542278793642921171429886263318),(486,1117015867252736089),(496,1135043453391888462),(498,16644915320),(501,2515266397298923014271456770277404),(502,6973711533059362496566),(504,2398346975798534291481),(510,37783396492986988307603485),(514,69823878811473873017741427),(515,623997044324473749823011897524),(529,8671010163816297185394),(530,11806479192865622130736),(535,1582191371073917348503010435743750),(537,1013393482733314071),(538,309521584070553912365539541018),(544,1085496717645291693),(545,14794739153262386675778),(548,1288072926284996634),(550,1117025214175879373),(551,1139531116678127770),(555,15705333875),(561,3394610780561505247258),(562,1121528812595060909),(575,2028466290842674116885172300431366),(576,41210814413745933865844880046157168666),(577,1099007517198532722),(578,1032495794575179479080858001434),(583,864778000343957537),(585,1053963273782313164),(588,864776895596863519),(591,63140865388219903370051416335550316610),(592,8892109854235006476430),(595,1067474072664383642),(599,1049459124130234482),(600,1062978719441330315),(601,8782716688776668839248514517295126),(608,1121525514999603314),(610,9187523510829667803318),(613,36574286205931623916429337),(615,1134992873239355453),(616,139104060121269),(621,139104932995150),(623,139104396075177),(624,282280555275775397087943393298),(625,846853145309220564801958363154),(627,118211795902578),(629,120410819158130),(631,117112149532786),(632,120410953375858),(634,118211661160562),(635,120410684416114),(637,8117553798412569755763),(638,981901281160478835),(640,106690950599804599530684447),(641,16617236399593237087901235419493253126),(642,9335110974215340597362),(645,6937292252650342671580691286982687),(646,71636972158769917806723212),(662,29319808829428677921341469),(667,122408203798455938494070850),(671,72844901912760708811284618),(672,7121289988699447361689),(679,123709487775768),(681,1558366973212639306),(682,27808651527870649867649038),(686,121510397894811),(687,986406529518493846),(692,136354475409528),(693,55616380669045303061651592),(707,8412584596254762442891),(709,1135039612953878729),(717,792356587177400500631468638240),(720,26297162157928485549760526),(726,9335174030110500823154),(727,120410952876146),(728,127008022667399),(731,8707921675711766282354),(733,1026942225773822109),(734,111838699131638170830815282),(743,1621353595046060072),(744,129208120270962),(745,15705358563),(746,15436898419),(747,139104396075057),(751,206716307021912),(752,529893348768457662137108791310),(753,76171477306278366437531848),(754,130304208887976),(755,134702188298408),(764,505132735110898818910633697416),(770,15436283928),(771,1139547611097522349),(772,13282160193960348811304),(781,14362001441),(782,126458670014677),(783,623996742093032377854448730280),(784,1117024664621220008),(788,940939013525403961419945697309),(789,76473450484245344258850973),(793,120960977133715),(795,1139539913509404845),(798,1058470170803470504),(801,13429734148749316948012),(807,1058458625931321514),(808,4462669911486872350414054800588938),(810,136904701452472),(811,10670948406),(812,1135039063399170220),(813,1966314),(823,14905473672996545216558),(828,7932964726946336424000),(829,7416298266895443984529),(838,139103322169458),(844,1121528813870030962),(845,1917121),(846,126035128862779262621941786),(847,134155586912370),(848,134155586650226),(849,134154512908402),(850,124258908258418),(853,13872496542212319518776),(854,262473513392659557448776220682),(857,13724918087124272185396),(858,1017933924591100018),(859,76473450479740095162982515),(860,139104933027954),(861,136905641074802),(862,1058466873409724530),(863,139104664330354),(864,139104664068210),(865,134704470073458),(869,8301904116411758010391),(870,1135043461982617715),(871,9335169526508390031475),(872,9150688560678224183411),(873,1135041810433212531),(874,1135043461982617780),(876,859166961513258265664530341919),(881,1008905284121591904),(883,123705326968925),(886,2398324453952576544793),(894,1117025214578606280),(895,134705007009907),(897,6752323570481717518472),(901,42041297974711541735055382238167441462),(902,14351864145614343323654),(903,13651153631026661179442),(904,14499438098204019736582),(905,14647012050793696149510),(906,14315123789751604543522),(907,2312442300355490579888528234397714),(908,14942159955973048975366),(909,15089733908562725388294),(910,67964488909673283996701188193312374818),(911,3449143),(912,3514655),(913,3547451),(914,138554572243023),(915,2398324455051618361358),(916,9298167906338033598497),(919,8276094665860160089353458796740640),(921,3514649),(922,3547417),(923,7859141724053636825224),(924,3416349),(925,11806208971389213605905),(926,3383583),(929,9150593972441799458873),(930,3547423),(931,14499591230488700059682),(932,9298276025712023183453),(933,14794739135668052885538),(934,14499591248083033849922),(935,3187043),(936,990912324880752787),(937,3186983),(939,3187015),(942,37782289539703984942719001),(943,3383599),(944,2271877479334687806636249575604240),(945,86441406191729420733243409),(946,3186995),(948,127008022642823),(949,36574286156372784414244886),(951,9150296712870456139806),(953,3547447),(954,71335294236808805858263178),(955,3416379),(958,13872496542762679066649),(959,14020088509750865256508),(960,711649014735487006),(965,3547457),(966,127008023134409),(967,9187564045425672847533),(968,14647165200672710262850),(969,849264650346164774728439889952),(970,14942313105852063088706),(971,1035926881885814886),(972,15052993570294320398402),(973,72846488039983529633177632),(975,896308694488260742),(976,188022327369750),(977,3187027),(980,3383639),(982,3449175),(983,3514711),(985,1080944184179867760),(986,815239503753166984),(987,27506087995559712257204238),(989,136905372827879),(992,702641815480746012),(996,3514721),(997,76171477031524700146016371),(999,1053922586415644778),(1002,26296202859679909463449626),(1004,963853889651286094),(1007,12617964804669589348383),(1009,4685796233235572398658551666794634),(1010,8892168412026620747834),(1011,1860050425496748082),(1012,3416435),(1013,3449203),(1018,9298023790048297885727),(1019,837768498281513018),(1021,9335137998014275797193),(1022,10551893412126692425745),(1023,2398346971400487747601),(1026,1053963273782313099),(1027,10551893412126692392977),(1029,10551929453568162258970),(1030,72844643617810175551463482),(1034,15101288653),(1035,864777999537676319),(1036,9298280541963484291187),(1038,1026919683100868776),(1039,131956429242426),(1045,1121523314097250473),(1047,810742502202146832),(1051,7121235930108675588232),(1054,75264044954694361174982770),(1056,12953255960),(1062,10604134430),(1065,131951596265496),(1069,626472622171607621113018974323),(1073,1121528813870096557),(1074,9298240006267967611082),(1087,1008911880251703329),(1091,11806208973589243494429),(1092,128108541436114),(1098,12987070831177367224352),(1101,10603585566),(1103,8486322015906839584791),(1106,596756014348905416957197648008),(1109,1085467577432727686),(1110,1040455773166362759),(1112,819735405792378934),(1114,837749804301860922),(1116,864771402066083904),(1118,80273610948686),(1119,15033172015),(1120,128102769434758),(1122,981883686357368922),(1124,1008886590141939808),(1125,9003029041347177382002),(1127,132505983885488),(1129,76473708761179824573808840),(1130,8855446079355061403737),(1131,19647221500728248306376718),(1133,76171182131347190468673708),(1135,1135006073687965820),(1137,127008022716551),(1138,12281446446),(1140,1116998272918601785),(1141,1121528813870129327),(1142,1139547611097555175),(1143,8560329705972183711912),(1144,66496823744058005491163275),(1145,53199119357155448965939336),(1146,124806650757288),(1147,9187523489386238115992),(1148,1135041810500395123),(1149,57128534099272615930732680),(1150,104576695600647841765384221),(1151,837765199746654363),(1156,1884207),(1164,9298167939323516395550),(1170,8265105217604838694970),(1174,309512515282083774287235506190),(1178,1031447472856350753),(1183,12549759015),(1187,1031429878388105249),(1191,12618009843414642122777),(1204,277330306866150144393750085666),(1212,9298262518218454827164),(1215,8043744286519219970071),(1216,9187564041576040202424),(1217,3579078226246335963158),(1218,1932094823784398874),(1220,138554572243041),(1222,37781108803955435071840278),(1223,819741997224288271),(1224,9298167937122211668057),(1227,10551803340134145040398),(1228,131953878229050),(1231,864778000074915873),(1239,136905372278830),(1243,1116998272919207993),(1245,1053941280395296874),(1248,12987052816778924843040),(1250,1026919682631073959),(1252,126456722743360),(1253,1917158),(1254,15704752156),(1255,1135044010866090099),(1257,626465367804920604102992543777),(1259,9335169526510873321587),(1262,139104395952301),(1265,864778000343892001),(1266,777502511240898437642916806682),(1268,120410953269362),(1269,16108011694),(1270,2629919),(1271,27808651527886044909617183),(1272,11437373169657520209951),(1273,9150666047626010296409),(1274,10551947470165694996502),(1275,1292568830941724704),(1276,3449209),(1277,4464621020978478514208),(1278,72846488039983529633185824),(1279,8264979067335235330075),(1280,1058473471284658290),(1281,36574286124867380446691360),(1282,2892063),(1283,8855301933376968712225),(1284,3383611),(1285,139104932528242),(1286,9187564045425672822929),(1287,614090803705735665615608791154),(1288,86446239720557494717898774),(1289,86441553801713007995387935),(1290,708131022280062442320593084447),(1291,299616249518986732075724759071),(1292,86867928399889),(1293,118210990121095),(1294,16108011627),(1295,10551947470165694996494),(1296,1008911880251637793),(1297,842271545871089778),(1298,282280554205729115229634494482),(1299,11437526296992653131814),(1300,1135043461982617785),(1301,10551974489564368805902),(1302,837771247731761298),(1303,26297162157915291007500302),(1304,2629947),(1305,309514328670813196232205615135),(1306,8154325639884241059904),(1307,139104396075240),(1308,4237311749011185027091816076414821594164592668),(1309,1044962122311065775),(1310,1139547609016713330),(1311,19647258394216945615552526),(1312,71032730754029767500349595),(1313,136905574195401),(1314,12952387614),(1315,7121294485151041167390),(1316,13688047119174080364604),(1317,11843354684208932642848),(1318,940931153109499728499986358304),(1319,3383643),(1320,29319845736440270149648410),(1321,1085496717980688557),(1322,2580767),(1323,1425487),(1324,1134987379708313724),(1325,1139536065151606984),(1326,626466576804288482805405565068),(1327,36574286084320138514333728),(1328,2629943),(1329,12618117929806504124441),(1330,8634085138371019284511),(1331,26297162157928486757777430),(1332,16926990787607296603275286),(1333,2810143),(1334,26599578080260235488083990),(1335,123709823656093),(1336,10588949044705781800982),(1337,1026919682631098536),(1338,1139536064883155144),(1339,9150593984536427307062),(1340,3416445),(1341,9187347831406638301320),(1342,14315123807345938333762),(1343,16980418748),(1344,16107421726),(1345,118211795427475),(1346,16107700288),(1347,6715330983894599516189),(1348,29319845722916825407553568),(1349,450647957474929413375727951926),(1350,18136064257745605194104854),(1351,284752505349182113926925770781),(1352,1062978720179241074),(1353,3416411),(1354,284754017687192385712879280150),(1355,427412267152032391248770278294783531368458),(1356,1139547611097522345),(1357,139104932503705),(1358,139104395829424),(1359,1085494517078286505),(1360,136904835448911),(1361,15436333086),(1362,15704768542),(1363,1135009371148263485),(1364,940939013525403965817992208413),(1365,9298212941231439749181),(1366,12885426223),(1367,12886327360),(1368,19647110820264355939139598),(1369,139102986379445),(1370,8043618172539943247899),(1371,131956429504602),(1372,118211795402899),(1373,139104932823221),(1374,8486340030308973068315),(1375,544755279439118145865691332752),(1376,16108044462),(1377,1670883296013762582),(1378,128657894260832),(1379,1085494517279801480),(1380,129206173802669),(1381,13873036977466138624049),(1382,12886204480),(1383,284755830743754298146871984154),(1384,3383667),(1385,1445719259778662482),(1386,1445719259778662450),(1387,132503030800430),(1388,29319808829440772280672285),(1389,132503567728809),(1390,1116998273120780461),(1391,7084382987553988771984),(1392,37783211994006760236449824),(1393,37783211921949166198521888),(1394,8670987648570161209459),(1395,2332704912893443004169322554933270),(1396,3039543),(1397,905332389169143944),(1398,139104395567249),(1399,1135037413930401964),(1400,3121463),(1401,1855518784631537696),(1402,8892357563211104788625),(1403,1139541010738053167),(1404,57123921881760154756759566),(1405,12765583798204147130397),(1406,121510666264714),(1407,9298275992726473170974),(1408,16175169585),(1409,9150639008432972570679),(1410,8265127720761850642528),(1411,1139541008456212510),(1412,19647221536763092773609498),(1413,1008911880251736097),(1414,38386042735230309766337391595998986354),(1415,8412584594056007590023),(1416,129207784136843),(1417,129207784038539),(1418,79172421296206),(1419,27808651527870649867649046),(1420,1139543212648317098),(1421,1139544862318485724),(1422,7084369466306188484638),(1423,131956428505167),(1424,13651108582383788974135),(1425,12654858277971051143182),(1426,76171514199764864455123059),(1427,139102986403957),(1428,139104060407989),(1429,11585073225236054728730),(1430,8855274888140710928435),(1431,132506990731465),(1432,105557411676206),(1433,1135044011469906035),(1434,11437499272096353927190),(1435,16980386011),(1436,1531950),(1437,1139547611097276589),(1438,94905288935630121780789279),(1439,986406529451376754),(1440,1026944424931451080),(1441,1139539913106604205),(1442,7084252354570109820987),(1443,9150670557827942875336),(1444,7084401006900703273116),(1445,1966127),(1446,120410617782426),(1447,1026942225236975816),(1448,1139543211641249949),(1449,9187564043226314358984),(1450,1135044010866016371),(1451,124259646742642),(1452,1017933926604423282),(1453,9150449851753615007760),(1454,16712106153),(1455,15705260122),(1456,1117024657037074511),(1457,10551929440923711389721),(1458,596758430023459518457370312736),(1459,309504657042854804172140847118),(1460,1292566082363932698),(1461,16926990841650492131688462),(1462,11806479192865420607517),(1463,73752592532275843088703636),(1464,931039717331005828323848421448),(1465,1085497268072095913),(1466,9187537018878160076914),(1467,136905372786864),(1468,6494042131851751071879),(1469,10551803340134145040406),(1470,68916704768357243251392650),(1471,711654513233231905),(1472,12765709902292852490266),(1473,11678236702),(1474,900821639964467334),(1475,1062978719373934731),(1476,6493961064309679333511),(1477,15906644173),(1478,9335137998015349203089),(1479,1139509673315147823),(1480,16926990841650492131721238),(1481,26599578134303431016497166),(1482,136904768495769),(1483,26599578080272879938953242),(1484,136905574195431),(1485,1085494518957400233),(1486,5903674262249203130504),(1487,11806479192865622130720),(1488,990912325082046578),(1489,118211594150041),(1490,118210789040281),(1491,55616491349509745386070151),(1492,1139536064882999453),(1493,37782916774043986778521632),(1494,76473450448206100000374941),(1495,11806479192865622065184),(1496,1139547610493149365),(1497,626464157735231702525732356240),(1498,1058472916629209118),(1499,15100747921),(1500,136905372475561),(1501,11585118260681968443421),(1502,2515308503280075497729613917339700),(1503,1139544860908806325),(1504,1139543212379676845),(1505,136904701657257),(1506,14430126215),(1507,1085496717980950733),(1508,11584848044704326213661),(1509,8855419025868774957083),(1510,12765664863547799822362),(1511,5903647235703502340231),(1512,8671014676764995158130),(1513,47455983803686217311174796),(1514,1139547610761887858),(1515,16712081577),(1516,124259109585010),(1517,1711502556964552764),(1518,12765561280205473407007),(1519,9298276030116244635762),(1520,1139539913106366621),(1521,6493974572909001244807),(1522,6752269527285920612497),(1523,123314123386407213708361757),(1524,3514715),(1525,1058466323049701515),(1526,1139540462795399282),(1527,1062978719844090060),(1528,1697892797673570336),(1529,1139543212715376813),(1530,8892389116448459006066),(1531,16617236399591422518548664261655207942),(1532,1843293),(1533,132506990280809),(1534,711654509138894875),(1535,15101173963),(1536,86742604520875811462660118),(1537,990912328639283339),(1538,8296213655892576140887563882840074),(1539,123617277192009961460531234),(1540,8560109002096946831414),(1541,1121528813870293106),(1542,6490985149463174725240367836741664),(1543,76473745632148873740353650),(1544,1085496717511073962),(1545,72846488039968136470396960),(1546,1062978720179503218),(1547,1032495794575179479632694444058),(1548,128657893679200),(1549,37783396492986989851140125),(1550,15436824666),(1551,616566985867709920896671506464),(1552,1040449725516537879),(1553,66799645508284469707153544),(1554,86742825904327641916506138),(1555,1292568831210225696),(1556,139104597278893),(1557,284744042757759830836367278102),(1558,1139544860908806301),(1559,160950341171321142648986877966),(1560,76171182131349938308202610),(1561,36573216146123571549315086),(1562,623996741871657937073956601970),(1563,9335137998015014084826),(1564,277331515939597768003812868140),(1565,215421213946507966182341214239),(1566,7121262966551994310710),(1567,1540340479806816278),(1568,1139543212648358089),(1569,130306826453197),(1570,7626953570371634206016490371997718),(1571,136905372786872),(1572,1878069771875745852),(1573,711631420401696798),(1574,76473745632148873740386504),(1575,14429634643),(1576,12765709898993713274909),(1577,8670987639222433071242),(1578,1139543212648267957),(1579,9335169523761758765171),(1580,544757697290793403921059741836),(1581,9335137998015013953709),(1582,132506990485703),(1583,1139534964968824946),(1584,8855301933380123099169),(1585,1044962121573015718),(1586,921139219441970303187357958226),(1587,118210788843673),(1588,8265123232005697019962),(1589,127008023060630),(1590,1666456664415027250),(1591,66496823744058005826723980),(1592,11806461196059701379097),(1593,981902930495455347),(1594,132506990256273),(1595,8412701696994047139994),(1596,277331515939561726010775109666),(1597,1085494518957547718),(1598,1085494518957662409),(1599,132506721984657),(1600,16980426977),(1601,14430126103),(1602,14020088512500852293692),(1603,76170370253843043344187423),(1604,131954280882240),(1605,123616834470152191827386402),(1606,846853145309220565352855535686),(1607,10551929453568162258958),(1608,297140974714950986839901093940),(1609,1058466873409249419),(1610,9187577556224219463794),(1611,139104396075184),(1612,9187577554025263587538),(1613,9187564045425672831090),(1614,139104597450925),(1615,132506654941360),(1616,851282596369686674),(1617,819754099772031030),(1618,1044962120432017543),(1619,15100780697),(1620,136904701190297),(1621,1085494518957547689),(1622,7121294492848293650486),(1623,10200932376),(1624,12618090910408166268950),(1625,5903674262249538740366),(1626,309521584070535900715876286496),(1627,284753715345052483775252078606),(1628,123314123386405015691821122),(1629,1581102),(1630,139104932528309),(1631,15436611648),(1632,16926990841650492131713038),(1633,66497856833787026402918545),(1634,1139540460714762354),(1635,111611974123661),(1636,4543735176413940246811616043212814),(1637,116009685147786),(1638,100065222598710),(1639,15704965174),(1640,6715331001493094449206),(1641,819734304602578998),(1642,63475320946320323218677814),(1643,4612122915974116933661),(1644,66499000698567076326113426),(1645,100063141871633),(1646,74960116147105199498666038),(1647,1058472919582457970),(1648,14020088505352482938909),(1649,123615100291544634567647238),(1650,11806479223652350337056),(1651,117269494144196338226946082),(1652,6973648470568407777420),(1653,1026944424931295389),(1654,125359426699421),(1655,122105197422654854925770786),(1656,819734300642762767),(1657,13651153631026661310546),(1658,36574286124867380379582496),(1659,15436529718),(1660,100067235717174),(1661,16107618358),(1662,990891984317841462),(1663,1085497268340605103),(1664,126035128903319903525101618),(1665,57128423418805974448898184),(1666,120960977551507),(1667,1139544860908757149),(1668,1044962122311000233),(1669,309521584070535900715809177632),(1670,132506923409584),(1671,616563963442885808728456102002),(1672,55919313131750608111542412),(1673,559615093345517799776568885302),(1674,123709756276893),(1675,132506990387373),(1676,67706930240854047609593887),(1677,10551947455322220896270),(1678,1008893188419747873),(1679,8043618171432042995739),(1680,1134992874514653262),(1681,616564261504849560192244039702),(1682,8671010164368401842290),(1683,132506990272685),(1684,19647258443765338347929626),(1685,98416425255046),(1686,869298094524858422),(1687,8338874179505261527154),(1688,16107962512),(1689,1017933926738837618),(1690,1017933926738862194),(1691,68312389450507019835555954),(1692,8523413684433464967302),(1693,11806208973588706598929),(1694,11806208973589243486237),(1695,69823878784448976517693554),(1696,9150449853955188408377),(1697,544759813427198308464242081834),(1698,916113412467674390415538610231),(1699,11437499272096421175334),(1700,9298276030114096889970),(1701,128107534688406),(1702,96718677547955175890878481),(1703,1139531115805270173),(1704,1121528813870399654),(1705,9297870661063897899023),(1706,129207784546474),(1707,8855419042361449373723),(1708,105560700362816),(1709,131956429291584),(1710,1080987068756779072),(1711,8265123235304366096417),(1712,12617969311018801094687),(1713,7563957791726800871560),(1714,120406858768467),(1715,6789217058629136621704),(1716,837756402579128347),(1717,8855274911783164182555),(1718,7084369466307731963937),(1719,14630469679),(1720,1139534415481421978),(1721,1134986279256858703),(1722,71335294367415393269940338),(1723,864777994169081871),(1724,131956630470770),(1725,138548129792097),(1726,277331515939638287204440408098),(1727,8264852999535111446559),(1728,810742502202261534),(1729,792352958149339777467081490464),(1730,864790096045736000),(1731,9298276030114432434290),(1732,623996741871657937073822146674),(1733,1040455773099180166),(1734,1058472919313989746),(1735,1058473471284396146),(1736,995415378779332754),(1737,123157785739322),(1738,139104395583661),(1739,1139539913509134509),(1740,1139539913509036205),(1741,66498041368780108440174737),(1742,1139543212648366256),(1743,131954281029696),(1744,284752808613717738307371589654),(1745,12214255663),(1746,83570467807256),(1747,1116971880478941263),(1748,128655074705455),(1749,1139547610761625714),(1750,127006881923171),(1751,309519768837001462063827255318),(1752,7933045807683017572498),(1753,6457072074813548388382),(1754,85771571437596),(1755,1085496717980590253),(1756,990912328102027403),(1757,1843233),(1758,9335137998015013798062),(1759,124259915178098),(1760,8892141388778314014750),(1761,3394610780561505247261),(1762,7416460396482029322385),(1763,15101075601),(1764,1121528814205984944),(1765,8634085152670979055647),(1766,1085494517279613073),(1767,128658296782878),(1768,139104932405362),(1769,132506721837225),(1770,3121495),(1771,990912328639144093),(1772,123709823377553),(1773,7084252339176946802713),(1774,66498483964537087903039633),(1775,1302607),(1776,864776895597092923),(1777,16175112368),(1778,1121523315976298665),(1779,131951998918686),(1780,76472675437228434505547921),(1781,5030631863957386563715866889134251),(1782,12802603403636021887036),(1783,8707921672960638042284),(1784,114852565094406981922807837),(1785,9298240006267967209642),(1786,1116991675178483832),(1787,66196547657538609962229900),(1788,139104395591853),(1789,564558995374124356240726499467),(1790,1884353),(1791,9150566931049000927325),(1792,9150404784419448447030),(1793,9150548930945954291766),(1794,1099002568590942322),(1795,120410952753266),(1796,990912328102273181),(1797,16913350780),(1798,869293696008462448),(1799,7859263322892843270280),(1800,132504909906093),(1801,132506721984681),(1802,132506654736553),(1803,1040418382992457758),(1804,11437499272096421175318),(1805,1425521),(1806,986406527370879090),(1807,76472675473257231524511897),(1808,98967590600782),(1809,1974501),(1810,15705358383),(1811,5903674260600472608903),(1812,1425515),(1813,75264524642109965081100456),(1814,284755831075917288663582760974),(1815,8338896710697806643314),(1816,139104664527073),(1817,8892389114799929794740),(1818,981886983951990811),(1819,56221766037669437796352171),(1820,1008893188151312417),(1821,986374640459890766),(1822,1049459124130619506),(1823,123705595469969),(1824,11437373169657520111647),(1825,1017931725836279922),(1826,8338896712343852466290),(1827,11806208974138932191257),(1828,777516413555760094553181634604),(1829,8043618172539877081231),(1830,9150666030035837517881),(1831,41875225666782005104206695762565955729),(1832,13282160193960348950568),(1833,2398328957001978265617),(1834,1058472916428152946),(1835,1916975),(1836,76473450479740095230066868),(1837,1121498023584800846),(1838,105563720744993),(1839,132506654679185),(1840,132504641413265),(1841,8855446058463669616776),(1842,16107913306),(1843,14905473674646081077292),(1844,122408351372412926619615298),(1845,123315045737123898500644930),(1846,1058470171944280203),(1847,10847144909444330348550),(1848,132506721837223),(1849,10847144907794660253719),(1850,123617129618052973334986786),(1851,56825306493165181198278795),(1852,1666447868389384290),(1853,68006689561794613394997280),(1854,1139547609687761010),(1855,96718677800160054364004384),(1856,1080966171660509242),(1857,113643491624268673533354039),(1858,64986551913254707258335368),(1859,8154420235271450837128),(1860,1121530463808970936),(1861,139103321694361),(1862,1116992768381034553),(1863,810742502202245148),(1864,1080962878159519856),(1865,1135026959375114318),(1866,9187537021625127215218),(1867,66797763742179984220291104),(1868,1139531664151781490),(1869,1053941280395296847),(1870,1139543211708489904),(1871,8338910223695174844530),(1872,123709756547229),(1873,9335137998015349260457),(1874,16644882552),(1875,136902151151730),(1876,111829881506892948957519927),(1877,132504641470633),(1878,56826044448500371395133588),(1879,71333560125763489681875089),(1880,9298212975316300472413),(1881,427413762655321143917864083924467887513646),(1882,139104395698349),(1883,3579060206900091281433),(1884,9187500967539676381337),(1885,864778000343506977),(1886,7018560508610361091499881717309471),(1887,1026919682966642856),(1888,1008902534402867233),(1889,711654509541703713),(1890,1139535513248047272),(1891,435807185773817442327222927495),(1892,68916815462319288170643570),(1893,10551974491763392094230),(1894,128658297012282),(1895,1499249),(1896,1008889885924794401),(1897,9335137998015349399721),(1898,1116976276981882958),(1899,16913399932),(1900,1121528812594897041),(1901,1008911880251097121),(1902,8486511163792654278743),(1903,869295894763380881),(1904,128658296922170),(1905,8043649714780571410522),(1906,9335137998015349252265),(1907,708156714351824009264122552334),(1908,284753715345052498618726211606),(1909,6493974576207536177291),(1910,8855148809891133005857),(1911,1540279456911450134),(1912,7121222423158084190348),(1913,1292581477406072854),(1914,8855401009271242760281),(1915,7896044216647773003834),(1916,8264843959344669401113),(1917,626472622171535567917967384691),(1918,11585046203638290464813),(1919,15100780689),(1920,8043618171438351753274),(1921,131956831895610),(1922,1085496716369961130),(1923,9297870667660967288857),(1924,8855148809893817745441),(1925,67706967192906584519057504),(1926,10469908508),(1927,8486484144393913065499),(1928,138554170458236),(1929,15436873824),(1930,16913318012),(1931,1035907084434268175),(1932,5903674262249538723979),(1933,15101075613),(1934,8486484127351483146333),(1935,16107929744),(1936,75264524642111064458494120),(1937,8892109852585470599310),(1938,716158662482206859),(1939,1302574),(1940,9150666047630171045977),(1941,9150593984536695742522),(1942,981871590654828571),(1943,1053922586415644719),(1944,136355549855864),(1945,9298240006262598221958),(1946,6494033124652764766344),(1947,864778000075071521),(1948,5132014178744612506526785484234889),(1949,68915413320603656676008073),(1950,8412584596254762442899),(1951,56825306493165181198278796),(1952,70428452356703584060072050),(1953,1139531116342124698),(1954,8486367051903113371681),(1955,58034269170230913495998497),(1956,7416311777693990502540),(1957,9335169515515353694236),(1958,614091105937131996633853861981),(1959,15705358510),(1960,15705358519),(1961,1884334),(1962,1884343),(1963,626472622171607639805522198643),(1964,74962293205176722878677106),(1965,1499182),(1966,126456119361560),(1967,126456722620463),(1968,15436562490),(1969,11879669806),(1970,7084401006901038776476),(1971,1139543211641364653),(1972,15705309280),(1973,1499215),(1974,66799940656189649328382088),(1975,47153494035810483368894497),(1976,37781108803955435071840270),(1977,136354877866031),(1978,1288072926284996630),(1979,702645114417717281),(1980,15705047104),(1981,3247018813573319352342),(1982,309521584070553915114385768480),(1983,309521584070553915114050027549),(1984,7932820613957418115208),(1985,864777999538044961),(1986,26599578120805276585287706),(1987,12765561280206010277919),(1988,15101075609),(1989,27808651527885493341773846),(1990,1884319),(1991,7084252335878412132379),(1992,16107372568),(1993,8634085138376321482785),(1994,1008911879311573025),(1995,1135039055814991951),(1996,1116971880478400527),(1997,1058472917166080071),(1998,117269494288334069109948482),(1999,128655813328926),(2000,7121204408760111603852),(2001,9187564043226448199794),(2002,1917102),(2003,1917087),(2004,106115086336030),(2005,9335174027361251942514),(2006,8707921672961107804332),(2007,963870379506655255),(2008,55312968343251016309014559),(2009,75264340192685826256576686),(2010,8855301948774091194429),(2011,864779099989835809),(2012,1008911879848075288),(2013,11843327641718031310870),(2014,8633787881006215995425),(2015,100059853537310),(2016,100067436920886),(2017,7121262920914006450205),(2018,9335110967620351402099),(2019,1013409981984587792),(2020,5050797891177048827859013934170145),(2021,819708462119526425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75c0e9cfc71219 0x6fc0e941d783b6 0x75c4818fa90386 0x3efa0ebc1bd03a7) (w 0x168c48681cd03c6 0x22c27dfc1d710ce 0x3c6678c867b01de 0xfc78c8b9d0231)) (q (w 0x19ea5cec9111752 0x2e7471381170322 0x4620c8c9111752 0x2e760dc80b300d6) (w 0x30f478cc06f106d 0xffc69683a50736 0xfc0c881df1206 0x2ea42d18fbf1042))) (q (q (w 0x24440de81d710ce 0x4fc78c41918376 0xe94385839b187a 0x77c48183ff1a5a) (w 0x6f65db81910376 0x33440c6811903d1 0x75e0598b9d00d6 0x328c13582731811)) (q (w 0x22c46f48e1f0ad6 0x254483811919a2 0x2edc48681d70122 0x37a470f8ca283af) (w 0x75c01c803d19a2 0x6f60c881bb037a 0x6f60de81d310cd 0x240c0f08dd91219)))) (q (q (q (w 0x6f44218191081e 0x222c0e48cfc83a7 0x6ec0de884303a6 0x73467e41bd8322) (w 0x20840c881bb1116 0x33f20e9c40f037a 0x6ec0e9890303c6 0x6460de88210322)) (q (w 0x3c9a0decfc31219 0x6f443341d38cc2 0x2ea0dec1bb0b92 0x106c67c41d7987a) (w 0x240c0e0888b120e 0x170a0dec867037a 0x77c7e041e99eda 0x5060dd81410232))) (q (q (w 0x30f45ce81df1205 0x7a40a080f3031a 0x6ec05980b900d6 0x389c0ef4141837a) (w 0x3bc21b88b11206 0x1ac0dd8195031a 0x2544584195837a 0xb4458426b8122)) (q (w 0x52a2b5c05b01b2 0x38fc0ef470b8376 0x6f461e8903173b 0x2ec0f481949813) (w 0x65638581bd0376 0x6540de80f31811 0x50438580ef04d6 0x389c4584141837a))))) (q (q (q (q (w 0x4640a180ef031a 0x6560de806b0376 0x2e720f4c1970b85 0x1bc1cd8903032a) (w 0x66a0cac141037a 0x30f465680b10ad6 0x6f40dd83a50756 0x17240ef40b1826e)) (q (w 0x240c0dd81190ad7 0x2c60a081950162 0x24c0a0ccf9120d 0x6540dd80b30162) (w 0x6ec0ca80b28163 0x1c2c135856a8e17 0x6ec058814301de 0x75c481456b837a))) (q (q (w 0x65405887b50ad6 0x17415940b18376 0x3d407784511162 0x6f40dd89110336) (w 0x1a1c0e9891680bb 0xabc656890303be 0x50202ec1bd00ba 0xfdc48181df0132)) (q (w 0x17465180f31e7e 0x145c36a405d837a 0x1ea45278ebd0d46 0x11c53b86df0ff2) (w 0xe942b6852f19aa 0x10dc0d2890b06fe 0x3840b780df195a 0x22c448180ef01b2)))) (q (q (q (w 0x334402d888b03be 0x24740dd891b00ba 0xe401f81bd0322 0x2c405380ab007a) (w 0x5065648da880bb 0x50465183a90289 0x3cfc0ce85bb15fa 0x334408980ef11c2)) (q (w 0x77c13580990122 0x243402e8fc91206 0xfc0de81bb1222 0x29c055803d0072) (w 0x1760de8e3f0162 0x6f204cc34f0769 0x33ac2e240ab9c7e 0x33a46514141807e))) (q (q (w 0x65665086a306ae 0x33746428dd51961 0x65437f86e91236 0x15b42dd890b1b22) (w 0x44c023820b00d6 0x4f409a811b0232 0x77c66881b901f6 0xf4465683ed1206)) (q (w 0x64448e81bb1222 0xf401c803f037a 0x2ac486805d0162 0x4d473b8118832b) (w 0x6f40dd8cd10372 0x65402e80b10072 0x240c09e8d2c8233 0x6ec055811903be)))))) (q (q (q (q (q (w 0xe6a09ac0b1032a 0x240c02e81451de2 0x4d4055811903be 0xe6c0a2405d8376) (w 0x6f40dd805d00de 0x2ac08c81df1206 0x30f421b405d826a 0x6f40dd80f3027e)) (q (w 0x4640ef890300ba 0x17605880ab032a 0x35b40f181eb1219 0x2ae02e88211206) (w 0x3e2448681cd1f51 0x176055805d1042 0x2432055c1e90285 0x1744218dbb1f96))) (q (q (w 0x2ce2058cc0d00bb 0x197448b41199ca6 0x10142e041359226 0x32da09ec91119ee) (w 0x163c592890b1c06 0x4f402385c10b46 0x1744888ca71086 0x245c77f8cf119ee)) (q (w 0x79c44589070cbe 0x2ebc33b86f4827b 0x163c012419587b2 0x2f5c30a88f6837b) (w 0x3c6c0e9cca719da 0x33c20ebc91119f6 0x17450f81df9dfe 0x7a648081e71116)))) (q (q (q (w 0x15940b98e071161 0x163c5d0804709e2 0x77c445420b827a 0x329c1b041df83ce) (w 0x82c28f81df0362 0x222c02e81e91216 0x329c05841df83ce 0x75c0ef873d0f06)) (q (w 0x6f453740b19202 0x30d448941df827a 0x19a4269859d122a 0x210c61985cb0cca) (w 0x33c40ef8047194e 0x2c40fd8eff1042 0x79c44589110dde 0x241c0eb891b027a))) (q (q (w 0x24742d185c08163 0x394c0da40b18162 0x2c409e81bd06c2 0x7ec4db89031042) (w 0x222c77f85c903ea 0x24440e985c103ce 0x245a09ec5c903f6 0x3bfc410813d19b6)) (q (w 0x2d7c2ba89cc827b 0x36ac1538e9c836b 0x38f434041bd9cfa 0x23a42648b5a83a7) (w 0x1d0c4fe41d799ea 0x15a40ebc1d71286 0x1c1435381d3008e 0xc0417f82a703b2))))) (q (q (q (q (w 0x15b4329835d0d0e 0x8c453a858d0b32 0x77e714894a83a7 0x74e32981d317e5) (w 0x31340f3c6150d15 0x39f46d58595054e 0x74e329823103a6 0x27741188b3b14e9)) (q (w 0x82e75a86ce83d3 0x7620f4c1d303d2 0x100c367426b98ea 0xace1788a56855f) (w 0x78c2288b2f1ebd 0x26a21abc7050d7e 0xe6e2288b2f0cd6 0x1144597866b1061))) (q (q (w 0x1afc118839b06ae 0x43c10586530e0a 0x1c242d382ff05e2 0xeb21abcdf90ca6) (w 0xd5c0ec439b8ca6 0x6ec2e48aed0736 0x9aa1abc6531a2e 0x9ae3298357073a)) (q (w 0x2ea426d82b303cd 0x79e329823116a2 0x9ae6dd835704d6 0xaba159cc5d18f5) (w 0x36547a742af83ce 0xed45978bac876b 0x100c15783410462 0x1e6c4a443b58ca6)))) (q (q (q (w 0x2a447b98a910cd6 0x325c1788ebf021e 0x8c4114822f076a 0x1c1435381e704d6) (w 0xeb43298403055e 0x2b6444641e78ca6 0x21a44938929124a 0x2ba157c35d008e)) (q (w 0x24c40ac888707ae 0xeb64cd887b1296 0x38a21dacd27021d 0x389459c43ed85e2) (w 0x3b822b4c92f1b2e 0x15a4335810f1b6e 0x19ac1da45698baa 0x2c0421443b58ca6))) (q (q (w 0x2cac504856b8f06 0x3c3c43c894907ae 0x79c1358653076a 0xed62b481e90736) (w 0x26822b4cf8f1281 0x2fc436e415982b2 0x23a44bd893d0b3b 0xed4303820a8b8b)) (q (w 0xed61c4859c8417 0x5661da81591101 0x17146b781d70901 0x1a04301810f076e) (w 0xe6c178830104d6 0x9402384410ada 0x145c2d5820b1b56 0xa9c38481e90e0a))))))) (q (q (q (q (q (q (w 0xd740f386531bf2 0x75c0ac856883af 0xe6c13586810c06 0x79c0f4820b1b56) (w 0x5663298df9054e 0x24dc1538bfb0769 0x9ac3298f670e12 0xed41f68bfa83af)) (q (w 0x2762153c9371262 0x1a043018e29076a 0x9ac32982a70826 0x3ad407442a782b2) (w 0xa9c22085ab0d7e 0x82c0f381e903ae 0x11040ef41d782b2 0x104c38285170b56))) (q (q (w 0x75c48f83f30e12 0xe6c0f381e90ca6 0x82c32981bd02b2 0x5643538c9c82b3) (w 0x296a0dec1ed02b3 0x5640de82311782 0x7b20acc65317e6 0x1c241188a5b165e)) (q (w 0x6f6329815907a2 0x11041cd8e291605 0x145c2d5868705e2 0x1c240f481bd0e0a) (w 0x5641e88dab03ce 0x27620ebc20b0ca6 0x11c5628e2919ea 0x75c2b6835d004a)))) (q (q (q (w 0x16ac220868705e2 0x36ac3538517037a 0x5641e887090e0a 0x7a413581e70416) (w 0x190437c41598ca6 0x1e743a6874707ba 0x95c23480230482 0xd9c7398364837b)) (q (w 0x77e331891283af 0x1004662809d1395 0x3b6c5328aa4813b 0x274105c64503cf) (w 0x27649a8ba90b32 0x100404e820b0c55 0xc0479a409d926a 0x82c730800e8417))) (q (q (w 0x21fc5d4803f013a 0x2760dd8a21126a 0x31fc23c809f0171 0xc242068de3175a) (w 0x8c61ff800b000e 0x5141d283ab001d 0x66c06c8a7f0483 0x8c471c807501de)) (q (w 0x2741ce83ff06ae 0x2c0dd85a50b4e 0x22740e18876813b 0xfc41b4231934e) (w 0x1a8a135c30908a2 0x102443482a7942e 0x34ac08a80dd10e2 0xe74440800b000e))))) (q (q (q (q (w 0xe6c07882408737 0x9ac28b859110e6 0xe6e005856d00ee 0xaba1f6c3091539) (w 0x45430d8409054e 0x264c4d882411a56 0x3c428885170b22 0x35fc1cd826b0386)) (q (w 0x1dc11880070ada 0x2c0dd8d1d07da 0x102c0c8839d06ae 0x1a8a153c09d1616) (w 0x1024157853b152a 0x3ec69581150c36 0x145c2c88241112e 0x75413580f10a22))) (q (q (w 0xa9c073889910c2 0xd5c11883ed00ee 0x3474205839d0322 0x1c005809d1616) (w 0x52a04ec56d0376 0x32073cb0f0072 0x3cea078c3a50756 0x3c421b814b07f2)) (q (w 0x64628c80e70f02 0x1144135803f0bf1 0x27444c81d50322 0x34741f683090462) (w 0x2c2c1ce83570376 0x3413a814a8323 0x1c0407c83f90d06 0x1f0207cc0f1086e)))) (q (q (q (w 0x3a1a120c8c90386 0x90401c826b17c6 0x6446bf80f900ee 0xe7418483ed06ae) (w 0x6ec5858d1d0462 0x2c3c7974077813a 0x103464b8437021e 0x73400841918612)) (q (w 0xc1421b40119192 0x3cc0088b0f0012 0x6140c880750336 0x169c2cc809d0376) (w 0xd5c03b840907fe 0x11dc6394011873a 0x514095814b004a 0x1144182800d01e6))) (q (q (w 0x4400280f101f2 0x16642d2809d0376 0xe741ab80770b4e 0x327c71240118816) (w 0x43c2d385a508a2 0x38e41848c97081a 0x46008807580ee 0x73c64f89c91db5)) (q (w 0x52c57b84d0830b 0xc1c0878d8501e6 0x82c0e7818505f6 0x1dc510887f007e) (w 0x47446441858376 0x6460cb806b0286 0x66c08e81711c95 0x1b8c20080f30f6a)))))) (q (q (q (q (q (w 0x64468c8a5d060e 0x21fc01f820b0b32 0x114451081850376 0x1dc2d285a7013a) (w 0x19fc01a41718022 0x1ed46b384d10256 0x27418386e30e06 0x6ec03b803f0416)) (q (w 0x50c01688c8806b 0x346405c819700d6 0xfc0dd8171006a 0x1144510818510fe) (w 0x1dc2d285a7013a 0x2f3c04f40118022 0x2e40cb806b1b66 0x2c1c268402d8176))) (q (q (w 0xbec6e0810f1ace 0x288443f803f005a 0x44228809d0376 0xb603b85a50b4e) (w 0x3e421b8b0f0f01 0xc2450c881a806b 0xffc03a8357006a 0x4444c802d073a)) (q (w 0x4603b809d0376 0x269c4a383ff14fd 0x2912008c0770022 0x103470d402d9bce) (w 0x21fc03ac9ad006b 0x1de0d385a30022 0x123c6bf8dc716fd 0x72403b409d834e)))) (q (q (q (w 0x43c0088853013a 0x2742d1887f081a 0x103c0084077834e 0x1984522409d8b46) (w 0x27603b809d0686 0x3e62d18acd10fd 0x11444b6841b025d 0x3ee407c81e1134e)) (q (w 0x16942d3809d10fe 0x78477c409d8b46 0x3e46ed894281f3 0x66441240f99f72) (w 0x123c435884703a2 0x395a097c09d01f2 0x6647bb4171946e 0x27424780f9025e))) (q (q (w 0x6160ea8898825f 0x1dc04e8dbb081e 0x103c68e4077825e 0x7ac03b409d83b2) (w 0x3e244f1412f813a 0x27603b809d025e 0x27604e8bb700ed 0x21f203ac1c300e9)) (q (w 0x2c2c0168075006a 0x274a016c09d0022 0x36c2d740759ae2 0x208204ecd371a66) (w 0x131c2648917114a 0x2b8c481412f9222 0x4ec6d881ef150e 0x2f7c37585c906fe))))) (q (q (q (q (w 0x4f42c68867123a 0x17c02c812f121a 0x27a44588477120e 0x2d34228856d1c0e) (w 0x12bc5ac8565167e 0x1a9c69a84f100ba 0x274699832b1c0a 0x3812097c9110ba6)) (q (w 0x38e04e8d3301c6 0x34fc4588beb025d 0x13c42d78b4d1c0e 0x244404e8d330656) (w 0x5f47038d12825f 0x2d5c097413b813a 0x244a071c0e30276 0x38c2e8812f8cd2))) (q (q (w 0x199448a40e3920e 0x334a071c90701c6 0x994651413b976e 0x1a646a882ab188e) (w 0x323453581ae82fb 0x338c38d87a3010e 0x41c085879914fa 0x1144620891c8323)) (q (w 0x12740c884ff0af6 0x22bc48789c10986 0x1544488805d120a 0x17445e380e3008e) (w 0x2fb415984508323 0x7462e88bc70c8a 0x2f7c301844717a1 0x120c35381d10db6)))) (q (q (q (w 0x1ea44fc852109a6 0x29dc0c887c30f8e 0x24442e8817d1236 0x4bc2da80e3008e) (w 0x5f648084c7122e 0x191460786b91485 0x1c246fc80688323 0x2eea034c6450b1a)) (q (w 0x34f4034891d144a 0xb8c17387770f06 0x235c39f873d05ae 0x208467889030ffa) (w 0x243c2e48bb70402 0x41c0d3836100ba 0x219c0a780e3008e 0x245a034c901027a))) (q (q (w 0x5f448680690276 0x1a607181a706c2 0x34e2083c65f122d 0x34bc2f380071b6e) (w 0x11442758bd90906 0x9a40838bc70c1a 0x244c2e88d8d1402 0x2444034845308aa)) (q (w 0x2dc2034c0e3008e 0x243c7348e010fb6 0x2662083c91b120a 0x35047b08923188e) (w 0xdac1b4831706fe 0x5f632f87d88277 0x25ac4bd83e10995 0x29246a241d58cda)))))))) (q (q (q (q (q (q (q (w 0x8c67b788b883df 0x9067b4853b07c9 0x3c82135c7d912d9 0xbc46238b9906a6) (w 0x1d244d842a785ea 0xbd474d8e20855f 0xe2421342b38cb6 0xcae5998b52860b)) (q (w 0xd0e5538b4512a5 0x25c21abca4b0609 0xe6e71189bf0cbe 0xfb61c4853b13f5) (w 0x1e407d80ad036d 0x2b67a388c880f3 0x26a20dbc5c91441 0x18c0ce43f39832))) (q (q (w 0x7c4478405980b2 0x11060e7894c87f3 0x279a16fc2df0851 0x2a9c48f44559322) (w 0x72442743438686 0x1645854469912e 0x156c6c840598376 0x12be1cd85868903)) (q (w 0xccc2cc86cd06b5 0x13f4012433393d2 0x13465a58cba8997 0x43c709860f1211) (w 0x23046b344ff881a 0x1046b34519800a 0xccc2654041800a 0x2afc0a584770a56)))) (q (q (q (w 0x1bac0208445088e 0xbfc00680f30a32 0x102c6fd84090612 0x1061cd84af03e6) (w 0x18c0308f051cad 0x4dc078806d0336 0x43c27f84af0082 0x4a40f984d1081a)) (q (w 0xe6c20580050256 0x1b8c264882e8083 0x47452b88bc80c3 0x395a031c40d0082) (w 0x4ac58786870c92 0x102c206810f00c6 0x329c03040638736 0x18c18482ff1c42))) (q (q (w 0x19ac3cb4061874a 0x1b84354845480c7 0xe6c719406d8dba 0x4de17f8e1081e3) (w 0x243448e8a8b1215 0x7560878caf03aa 0xbfe225848709f5 0x8ea0eac3cd03a9)) (q (w 0x113431d82f91f66 0xe6c32384a5119e 0x10342ea8fac8667 0x3162226c22f1d4e) (w 0xfec0398437075e 0x112c226823b14e6 0x1942039c39b0c8e 0x43c03183f7081e))))) (q (q (q (q (w 0x122c343846505f2 0x1cc608863b0952 0xccc323844b1772 0x10243238445168e) (w 0xbe452b40638736 0x191c5b98e210d0e 0x1942039c063026e 0xa2c608863b0952)) (q (w 0x191c20784b10c8e 0x11a09bc3f7045e 0x4da0eacc7303aa 0x1024039868705f2) (w 0x112c0ea41378c8e 0x17cc47f863883ab 0xe941a8819b03aa 0x8ee1fb822f0816))) (q (q (w 0x104199c0f30289 0x17cc14581d50016 0x8ec2078fad0c76 0x169c2cb84ad094a) (w 0xbe46ba8681026e 0x102c039822f0d0e 0x191c0318f1b0812 0x182c5aa82ca80e7)) (q (w 0x18c039839d16ee 0xe6c22840638896 0x4de1cd8a5a80e7 0x2df20eac39b14e9) (w 0xe6c61a423b8736 0x3e1cd800e8597 0x22006c39b0019 0xe6c59240098736)))) (q (q (q (w 0xd461cd8c4c85f3 0x283a226c39b0b75 0xe6c5d444518736 0x11961cd881c88ab) (w 0x18aa256c39b169d 0xe6c53944b18736 0x13ee1cd8c768997 0x2bd227fc39b11a5)) (q (w 0xe6c69f45198736 0x15a61cd8b408a43 0x3b222c3c39b19d5 0xe6c52e45918736) (w 0x16961cd86b68b3b 0x3afa2d3c39b1301 0xe6c1b845ab8736 0x16ee1cd89c486e3))) (q (q (w 0x2eb22e5c39b161d 0xe6c72c45f98736 0x18ae1cd8d0e8c0f 0x3cf2320c39b1e41) (w 0xe6c41e465d8736 0x10161cd84048cef 0x3e8a33fc39b1b11 0xe6c79c46818736)) (q (w 0x5061cd81408d07 0x742073c39b01cd 0xe6c0c841d18736 0xa9e1cd82a68323) (w 0x3f21cdc3471b0d 0x2b6c30f40fd8206 0x70408682068c3f 0x4c45fb81328383)))))) (q (q (q (q (q (w 0x19ac6254207893a 0x33ca345c10f1c52 0x255234cc43d087e 0x5bc0cf46b78cca) (w 0x2ddc4b246b9889a 0x2dec20989208d7f 0x4343d087b10e8a 0x1b3e2c785c08d9b)) (q (w 0x104c49087b712b2 0x3bfc4138081038a 0x10f421d8ca71092 0xb8c1c08a968877) (w 0x34ec39d8d3d07ae 0x10343bb87831276 0x53c4cb873f0e7a 0x2040df84131242))) (q (q (w 0x615a800112ba 0x5342b484e50ac9 0x1b341f8895912ae 0x24ec42483e90eba) (w 0x80c0ff836d12ce 0x1a1c3448c970376 0x209c17d8dcd0b92 0x10f421d886d0002)) (q (w 0x27ba000c6b712c2 0xf646aa857304f2 0x27449d807312b2 0x17445fa840d06ee) (w 0x80e2098921087a 0x39fc1bbc40d1275 0x10ee34c87ef0f16 0xf645cf8eb3175d)))) (q (q (q (w 0x1e2c39188eb1276 0x10ec34b89650fde 0x257421f8203062e 0x248415a835d087a) (w 0x2584000895b0826 0x175c21542038d6e 0x2c84548443b8712 0x1e0c5688c970592)) (q (w 0x24ec47689650876 0x80c4b38645081a 0x10f421f84131242 0xdda101c6b712c2) (w 0x10fc59042c9839e 0x1afa1bbc921087a 0x10344b3893b1cfe 0x284c4ac837703a2))) (q (q (w 0x209c17d84131242 0x2043c587450fd2 0x1e842d087b10f56 0xb241018957021a) (w 0x10f421c800112b6 0x64aa86b712c2 0x1af2101c66d12a9 0x2f1c70280730a2e)) (q (w 0x239a164c5d117ea 0x600083778406 0x4448841b06ed 0x257c33489548003) (w 0x197c4aa40018002 0x2412000c00112c6 0x325a000c001082e 0x2e6c2828b190b56))))) (q (q (q (q (w 0x361c1be43778ba2 0x239a190c22f0642 0x8ec2b240018002 0x1134246837d890e) (w 0x80c000443989f6 0x80e6aa84908003 0x34bc1a683c90c7a 0x2804134869f0d4a)) (q (w 0x9342e88007000a 0x17446df434d9b1a 0x2abc26785c48793 0x1a840fc86a70cda) (w 0xa840dd84310616 0x171c1b686870fc6 0x349403984511aaa 0xd341e484f9004a))) (q (q (w 0x174450082690c06 0x92c0878005000e 0x1ca150cd8d049a 0x18445ba86bb17fe) (w 0x9a42e882a1192a 0xa866c6824d1402 0x18dc2288c550b75 0xf2427c80251a4a)) (q (w 0x9341508299069a 0x9a42e88005000e 0x1702002cd8d1402 0xf2427c42a1804a) (w 0x3554248800b1a5e 0x363420982d119be 0xa8400285d11a72 0x17441ba86a4800b)))) (q (q (q (w 0xdd45ec42a19b1a 0xc2e0028d8d0ba2 0xa84185832709f1 0xa8600580051b1a) (w 0x1114208849118a5 0x280413485d10c42 0xa846c680050492 0x1a9425685c08493)) (q (w 0x17443088b7506ea 0xc846a4426984d2 0x9241bd837506ee 0x28046c685d104d2) (w 0x337a002c2a1000a 0x174415080050406 0x1bac32682ca800b 0x2a44122836f0bce))) (q (q (w 0x17446aa80730786 0x38c426282ca8407 0x3a7c27c82031a5e 0x116424888cb0016) (w 0x337c548807308ea 0x36fc00285d11aaa 0x9446542038ba2 0x17442e08b570df6)) (q (w 0x9262db85c0848b 0x2e2c0394245848a 0xa2a134c3c90492 0x23bc74f84110016) (w 0x232c13182c70bce 0x11d422c8c310d12 0x142e884450786 0x9241528631048a))))))) (q (q (q (q (q (q (w 0x1613483c90406 0x6ba101c61111ed 0x9ea122c08702c2 0x309c0d64249804a) (w 0xa2e4fb81ae84d3 0x17fa150c6c900e5 0x1da4665823b0c1a 0x14ba11dcbc508be)) (q (w 0x139403942a589e6 0x159c682817e858f 0xc2e50d807282ff 0x6b2190c2c70a5d) (w 0x12419b432796d2 0x202c647836b1c82 0xcde00087450ee6 0xb821a6c6131b1d))) (q (q (w 0x2ef21b7c909135e 0xdd600085710ade 0x20ea1bbc5d11a91 0x7240e289b31dfe) (w 0x25f20e2c8a91e0e 0x31ac039437b8cda 0x37bc12184ca8793 0x90e2fb8a371bd6)) (q (w 0x10c62228c5b1bd5 0x9d413782d31cc5 0x10c46f784cb0c1e 0x14cc19282431b1e) (w 0x13d472183290d4a 0x12a42458fab042a 0x11146aa864b182a 0x317c2d783c9000a)))) (q (q (q (w 0xb2a121c7690ba2 0x174400584f51c8a 0x277c73f893284df 0xb4e4f0894d122e) (w 0xf261e484e70a5d 0x305408786471695 0x9bc10a8065050e 0x17441e48d550ed2)) (q (w 0x98c1338e6280cb 0x2c4c002800d069a 0x18d432384c10ba2 0x355402b848b0506) (w 0x90c03285d10792 0x93c1148e3680af 0x1a946c7832505a2 0x13d472183291e82))) (q (q (w 0x35543b48057042a 0x15e2d785d10792 0x127a032c1e51965 0x225423585350d66) (w 0x1cfc39e8a790f86 0xde20f2c0010ae6 0x23e4223824389ca 0x98e61b8c54849f)) (q (w 0x99e33f86c10905 0xc34141c6a70d41 0xd362018eae8653 0x97a1bccedd130d) (w 0x12d44a7425f8b06 0x181a1e4c7410f5a 0xb7c4a6426384c6 0x10c66a58c6285bf))))) (q (q (q (q (w 0x1da4019845f1b19 0x3e0413881448067 0x399a138c0ef03ea 0x126c026829f0e32) (w 0x62c37c80c90032 0x29e40d68c510aae 0x1e1439e8a4f0e72 0x32600085790f06)) (q (w 0x10344a68fb507e1 0x14bc4c5418b9146 0x2f243bd87211016 0x534206894d1dda) (w 0x5dc45180e101b2 0x24cc18b816f10fa 0x20d20bbc91702f6 0x70c0df89ad176e))) (q (q (w 0x5ee43e88a31e12 0x196a14fc40d1299 0x5da21ec2e11caa 0x5de21e82b7082e) (w 0x5ec0e4858f1359 0x1484170443d9146 0x16bc06d86a30a2e 0x13dc0bb8565169a)) (q (w 0x11465a58f26887f 0x228a235c50112ed 0x3bd42df846b08a2 0x13dc0bb85650ada) (w 0x11ae48b843f1316 0x228c64784b712ed 0x282c4bc86e888eb 0x35ac19f894d075e)))) (q (q (q (w 0x15b44de88d110fa 0xcfe00089ad1266 0xdfc1d78b9f1299 0x7c44f0803f0296) (w 0xcfc7a1844d01de 0x24cc2b2873d0f06 0x11d427b8177169a 0x25da19fc43f1316)) (q (w 0xcfc23ac8350992 0x245c4d6846b08a2 0x29e45ed86a2867f 0x2dec4c6873f061a) (w 0xeca235c3df021a 0x2d74192840f03d6 0xb7a1d9c6a30dd2 0x204c3c5840f0836))) (q (q (w 0x6641d986a70dee 0x27841ef846b1146 0xcfc2c78d7110fa 0x13dc0bb85650ada) (w 0x245c21f898b1266 0x253401f8a7a8333 0x3bc0e681cf106a 0x11342c78859135a)) (q (w 0x1144451817b087a 0x5dc2b281990376 0x28a4351419989ee 0x7dc33d814b01b6) (w 0x6f20fbc03f01de 0x3f429286e10be2 0x1dcc3d48a7913f2 0x1f1c28086af0d62)))))) (q (q (q (q (q (w 0x33d43e687c30f8a 0x234421e838d1382 0x228c086856d137a 0x7dc23a40fd8002) (w 0x11344f080fd10b2 0x5dc2b28f430b26 0x262c4ef893309ee 0x3f621f8f29135a)) (q (w 0x5ec5bd8a051381 0x15b44d680fd10fa 0x24cc27b81770aca 0x262c451810d13be) (w 0x11ac4f040fd887e 0x163c6b8887d02f6 0x6f645189330ada 0x3ed41ec8f4313c1))) (q (q (w 0x3f44a681cf06ae 0x15b445181bd135a 0x24cc27b81770aca 0x11444ef843f1316) (w 0x35e207ec9170332 0x3f607e86b5082e 0x288c35284131af1 0x2c27b80fd000e)) (q (w 0x6663ee860881fb 0x73c4c58eb710b1 0xfc22641bd935a 0x105c15b41f78176) (w 0x21f40bd898c85bf 0x19b459c433f9146 0xf7e20989328767 0xe1c07f81c71b5d)))) (q (q (q (w 0x10fe6b5818a887b 0xada235c1150a5d 0x3dac4bb44758826 0x2ae0a080aa8917) (w 0xab40558cc70acd 0x7d42c7819f033a 0x8044a640ab81de 0x16343bb85c71792)) (q (w 0xcfc5bd89e10e7e 0x506451887d02f6 0x5042c787510155 0x2ae23a893302ee) (w 0x253441a80810e4d 0x25dc68a81fb03f2 0x43a0a0c917062e 0x5046b5866d0316))) (q (q (w 0xc5c08680ab10b2 0x24cc4bb848b122e 0x262c45180fd08ea 0xf2425b8a2a8157) (w 0x6f44a6840b122e 0x262c451897710b2 0x13b40394141935a 0x5ee226856505fe)) (q (w 0xd4c2cc8be11d21 0x18443758b550dca 0x3f40bb817b088e 0x2f220c5c2e10cb6) (w 0x62a0dececb14aa 0x6f443e82e11952 0x26b4794840d129a 0x3f423a8933062e))))) (q (q (q (q (w 0x2d2c087898b021a 0x3bcc0e78f7481fb 0x2c8c292418b821a 0x7d608684b5096e) (w 0x8061d583a51d21 0x25dc07e818b053d 0x5044d6898b1146 0x2ae5a5810f0156)) (q (w 0x2ac07ec2df122d 0x10fc3c6844c8157 0x11ac0918859122e 0x2d2c08785650a5e) (w 0x2c05584f305c2 0x221a055c47502ee 0x114405541239f76 0x5de09080568157))) (q (q (w 0x62e18289ed191d 0xa7e17080050cb5 0x3ec449942ad8156 0x2ac22888a3133a) (w 0xf26208840b129a 0xf244f085a31e3d 0x38fc63043c99dfe 0x228c1e481c710b2)) (q (w 0xf26205894d08a2 0x10fe4998d571855 0x10fc0fc81191069 0x21640fd894d070e) (w 0x329c21985c90376 0x228c15683c9122e 0x2f3208cc0ab08a2 0x1cfc549899d17f2)))) (q (q (q (w 0x2ac08c8bcb035a 0x2c5a0fdc4511146 0x4645e5899d17f2 0xf2622888a30156) (w 0x14ac0f68459026d 0x262c1e484d30b82 0x2aa41ef41ed83f6 0x21f44ce81ed13c2)) (q (w 0x1cfc53c8a930eee 0x2ac08c8bcb035a 0x36ec15b84511146 0x7b45db843283db) (w 0x15520fdc4511146 0x20429784d317f2 0x25dc0fd8835037e 0x4645e5887d133a))) (q (q (w 0x4344c580fb0156 0x3f422888a303da 0x43413440fd855a 0x4664a689171c9a) (w 0x15b42b9827b13c1 0x3e2c38b41bf933a 0x28f419c825509a6 0xa3418684270856)) (q (w 0x3a4472087d5129a 0x282c54d837f075e 0x4344de88d11ba2 0x1cf43c187410e3e) (w 0x87c0f241ed9016 0x18943f087f30c86 0x2e0424b83450f2a 0x14e429a81ed13c2))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c0df85bf11aa 0x1cfc39e8a9314f2 0x26b44ce89bd1016 0x6fe00086d71316) (w 0x52c753803d1d21 0xebc76f80ef075e 0x253442c883510fa 0x73c0e481cd0386)) (q (w 0x2ac05e81bf0376 0x122c48b80fd135a 0x52a0dfc4511146 0x7960f980ef007a) (w 0x15b44f083ff1765 0x1cf43e185bf112a 0x21f441a81cd1016 0x3640a241ed95b2))) (q (q (w 0xd6c36086c31c9e 0x79432e8e91064a 0x21f40f980ef03da 0x26b40df8f2915b2) (w 0x245c055899d01fa 0x1144451898b0916 0x10dc06c8eac83cb 0x3bc0f283fb028a)) (q (w 0x3ca456c887d03e6 0x267407e89ad037e 0x262c24589170156 0xdd20f2c4511146) (w 0x1b7c2df88950676 0x1cf423389f90f86 0x202c5cb87d50e82 0x145c22a86d483db)))) (q (q (q (w 0x2ec351803f03f7 0x6940cd80df01c2 0x73441a82fd00de 0xe94100865d03da) (w 0x7cc0f2837f0756 0x21f407789df137a 0x26b40df8f2915b2 0x245c055899d01fa)) (q (w 0x1144451898b0916 0x39340e781ec83cb 0x277c48b89bd129a 0x7241c681ec8403) (w 0x3ca410081e510b2 0x26f44c581bf13be 0x114445180ab133a 0x122c48b80fd135a))) (q (q (w 0xcec2368374837f 0x1b7c37085bf112a 0x1d0439e89f90f86 0x320a0f2c1ad1722) (w 0x26b44ef81e509ea 0x26f4055899d01fa 0x122c48b84511146 0x11ac42c41ed837e)) (q (w 0x245c0f6838d0403 0x122c4ef81bf09ea 0x9ee27a846a83db 0x228c0e48859037e) (w 0x7b407e89ad08a2 0x7b423589f283db 0x7b60df84f501fa 0x138454984970aad))))) (q (q (q (q (w 0x15cc0d68b170e7e 0x27840e485450a92 0x36c08a8a3d10b2 0x26f405e852f01f6) (w 0x26b422888a3133a 0x6fc27a851f01fa 0x253205ec1ed0156 0x28c1e883ff07e2)) (q (w 0x16fc44a856d13c2 0x260c39e887d0f86 0x8040e480ff035a 0x6fc27a81ed017a) (w 0x2ac4ce848b122e 0x3f44d684511146 0x2f600085368147 0xa06dc0010e25))) (q (q (w 0x438c40038002 0x7b6000871a837f 0x1e42100c0011809 0x422142ad8002) (w 0xc960008794856f 0x1e6219cc00114f9 0x438643458002 0xdd6000871086b7)) (q (w 0x5721e4c0011921 0x4671415d8002 0x110e0008c3887bf 0x39aa23ac0011cd1) (w 0x405f448b8002 0xcc60008330817f 0x8e2130c00104c1 0x45f342398002)))) (q (q (q (w 0x59600081648937 0x140a065c0010195 0x412d449f8002 0x12b60008cb884b7) (w 0x1cba217c001085d 0x403e44c18002 0x13160008f9c80fb 0x81a270c0011471)) (q (w 0x69c6bf40018002 0x61e0c38d1e840f 0x102273c1a71569 0x81c0c240418016) (w 0x81e2da8ed0830b 0x512276c1c31b85 0x13d628a8e0f170a 0x252c4988e7f13b1))) (q (q (w 0x3452281c9db122a 0xc641b545058376 0x14de04381ec8a67 0xce229cc4f10ac9) (w 0x1aac18c854586b6 0xc24686431986ce 0x73c4a98f970a93 0x22a44d981cd1076)) (q (w 0x160e4be8e0b1b76 0x35c039845b14b1 0x2a0c52c45a181ea 0x19ec0a180730056) (w 0x1ca4298852f0b42 0x160e7c485830376 0x1fd40e78eff1365 0x217c454858312a6)))))) (q (q (q (q (q (w 0x3e244d94583838a 0x20ec0e581cd12a6 0x22a40e2885f0b06 0x72e22f8ca4838b) (w 0x2dda2c1c3891889 0x19a46b445a1854e 0x2eac78a45b7957a 0x16dc69445d79ec2)) (q (w 0x32fa2f3ccbf1ec2 0x13c1de45d78bae 0x38fc42c404f8776 0x31840e781c7135a) (w 0x17de4a688a31dda 0x52407780390f65 0x10a2303c1f1028a 0x35ac77680af815e))) (q (q (w 0x1886499894d1f6a 0x18961c380ff087d 0x6bc25d8c4f0ab1 0x26744bb81ad01f6) (w 0x1c84405838f17d2 0x355c4998b2b0ef6 0x1ec30388348c63 0x6b407d8261008a)) (q (w 0xb8203dc8d1035e 0x1cfc3f4808f0bd2 0xe141c4871500f6 0xc5c46889bd06fe) (w 0xf4c31288591aae 0xf6420f8fb507aa 0x1ee49986230c62 0x1f242918d650b7d)))) (q (q (q (w 0x181e3c187890f52 0x11bc00a8571093d 0x1f2409981310b7e 0x2e4402487710e66) (w 0x3fc0e48cc106ce 0x540b080008093 0x4cc0d68a2b0b7e 0x72439987210f92)) (q (w 0x1a3c528400181fe 0xadc18f81610ae2 0x1cac396876506b6 0x5c061850f01da) (w 0x724099813108e6 0xc6406540158676 0x58400d857108da 0x1f340d68a2b0b7e))) (q (q (w 0x5439887350e7a 0x1df437083690676 0x12400088010ee2 0x62a581c901fe) (w 0x4b42da841b1d81 0x5e2078b82802b 0x78455781c9002a 0x197c3d94015802a)) (q (w 0x103400b4049917a 0x5c0e68828802f 0x30e206810f0cda 0x32e1dd82bf021d) (w 0x2b0a076c41b1441 0x17342e88ea909b2 0x43c3368828825b 0x3b62da80c301da))))) (q (q (q (q (w 0x3b40f18acd1441 0x101a076c5b50186 0x5141a7809909b6 0x29c0a140999e7e) (w 0x19472f80ef0132 0x105443781670832 0x44c20d810f0cda 0x44e6ef88bc8133)) (q (w 0x25ec70c8af11909 0x218c72d413191d2 0xf4437f81311d12 0x22ac21141318ada) (w 0x1674491897d0262 0x67420a80fb0236 0x1ac7928bd30336 0x174336886f02d2))) (q (q (w 0x6ec20d8419021e 0x6ec04c81130122 0x1ed400440999f72 0x2e401c83070602) (w 0x26404a81170072 0x547dc8acd03b6 0x2560dd80ed0b6a 0x114204cc5d11a5d)) (q (w 0x11044514095812a 0x25e04b81dc822f 0x43409684bd1c59 0x3d1a098c5d10b9a) (w 0x25c75d81bb1dd6 0x3b432f811705f6 0x16d476d866d021e 0x45c17d8b79012a)))) (q (q (q (w 0x3b6c336865f021e 0x547dc80ed0376 0x2232099c0950b6a 0x254a0edc91f039e) (w 0x6920eec8a9039e 0x3d1a0f0c06f0806 0x6ec05b8b7900d6 0x288404b8ebb1e6e)) (q (w 0x3d40a540978b6a 0x3aec79b803d04e6 0x374c0dd85b51442 0x78c755807283c7) (w 0x3cdc75d803d1ac6 0x16d40dd82f51442 0xa1e1438b8683c7 0x24f2183cb2d122d))) (q (q (w 0xc661ec816308c6 0x3c7218fc0ff1721 0xcee7498f150cd2 0x39942b987251d25) (w 0xc5c1c6831e86b7 0x100e2648760871b 0x101e5958a310609 0x91426182610989)) (q (w 0x15cc46e89c70e42 0x135c2a385448883 0x2bec2df8497009a 0x2fa43e481af17ba) (w 0x6c2026c5750e42 0x12fc19c84b704c2 0x25a436e446f8e42 0x11bc3c488010856))))))) (q (q (q (q (q (q (w 0x15cc62a893888e7 0x115411944978ada 0x1d5c19c449f8802 0x22c1ba811089af) (w 0x4461228a1f13ea 0xdd608e80390f69 0x210204bc2fb012d 0xd1c35144db802a)) (q (w 0x153c428434786a6 0x143e45f810e86a7 0x151621b8edf1e15 0x136c2a5c40d0a1d) (w 0x153e0208d2a89b7 0x363226dceff09b5 0x167602b85718a52 0x61231ac5d111dd))) (q (q (w 0x103c0dd84db0b92 0x6146dd8e38830b 0x3c3443e4185881e 0x474020822289b7) (w 0xf41d58e850292 0x2e2111c1bb030a 0x18f621b8055027e 0x78607781e1001d)) (q (w 0x392c0d0806b013d 0xe940f0863d0062 0x7861ff840d086e 0x6841d2806f11bd) (w 0xfec46f4643886e 0x4540e2467f87ee 0x18f2347ce4b00b6 0x237c347806f01a6)))) (q (q (q (w 0x19fc21b8643074a 0x6ec0c2822303c2 0x34c02d863c8c87 0x194603781a10ca2) (w 0x3b8c21b83a5118a 0x1b8c1fd86508d1f 0x1a3c2b98545074a 0x6ec0c28dbb0c86)) (q (w 0x8922a2c56d0446 0x34440d246438062 0x3ec5388078834b 0x694053818d0286) (w 0x190c47a87f7013a 0x10dc1d2837f0816 0x314a03cc17302de 0x1ecc3e780610abe))) (q (q (w 0x103408786610cce 0x6141d288f50b96 0x892053c17302de 0x5cc03c80a71d8e) (w 0x88c205805d02de 0x6ec21b85450ada 0x103404f4079830a 0x1ac09f85cb0172)) (q (w 0x1e40d08d9b00de 0x15b40dd8185086e 0x19cc14a8c7880f3 0x1bd41c1838b0c4e) (w 0x20241dd86df0db6 0x1fbc56887230ff2 0xc5c6fa87cb0e1e 0x29e26986d30dd2))))) (q (q (q (q (w 0x10345ca8aa11c75 0x17ac2fe87968173 0x1f2c36d86930c06 0x27e43f580b91bea) (w 0x15940a68b2b0ef2 0x8242dc842d014e 0x1b8c2bf809d062e 0x23d43fb80090b76)) (q (w 0xfec257865d0cfe 0x1e41e883ff07ee 0x102c02e856d0a8a 0x1e61118dbb030a) (w 0x1c8c1b5840d0195 0x10d440981a90ee6 0x190412740a7990a 0x1ba433387cf1e66))) (q (q (w 0x2420683af021e 0x2e40538df48173 0x23d43fb809d062e 0x291c257865d0cfe) (w 0xf441ff83f707f6 0x88c205805d030a 0x19b471040a780f2 0xe94111840d021e)) (q (w 0x6140dd80a7086e 0xe432188f28173 0x5cc0c940cb844a 0x61405c806f0196) (w 0x2e60dd80a7086e 0x4540778dc50d71 0x6ec0c280a70172 0x3cfc070852e814f)))) (q (q (q (w 0x454077800f00de 0x393c72580b48173 0x1444039845500e2 0x15429785310cf6) (w 0x392c66188f4816b 0x308c0f0863d1a92 0x3d409f852f09fa 0x2e451683af016a)) (q (w 0x2d62058437074a 0x18411280351d21 0x2e405a811d0082 0x6146dd8437074a) (w 0xd605382230376 0x6cc20682c3021d 0xc5c3bd8a8d0e42 0x22f2030c1631656))) (q (q (w 0x1cfc08781b3011a 0x3ec0308c17081a 0x1863fb81630012 0x202459582830efd) (w 0x3e1c3de8a4f0e46 0x313c3fb816311ea 0x328433f86e300c2 0x291c257865d1dc6)) (q (w 0xf441ff83f707f6 0x17403c80a7006a 0x10241118dbb0816 0x18608e8ba6806b) (w 0x1e607981150289 0x1e411380410289 0x1861d280f300c2 0x61403086611c19)))))) (q (q (q (q (q (w 0xd417b810f0376 0x18626986a4806b 0x116408a81d519b1 0x1e627889e90b5e) (w 0x43c3368ec30a1d 0xd66dd8035081a 0x29e10882930d25 0xd40618dbb0a1d)) (q (w 0x47401d4035881a 0x2d622c80728077 0x3e5201ac40f0069 0xd420d810f0cda) (w 0x19e33680668173 0x2baa065c8e31f19 0x1bc039800908b6 0xc4059413f80e2))) (q (q (w 0x6ec0db81bb0072 0x21fa018c0cb006a 0x6ec01881858b92 0x612018c0cb006a) (w 0x32c01a81858376 0x161c0cb803a831b 0x3d409f403b8b86 0xe41ba81490286)) (q (w 0x63408e803b1442 0x32c01a81bb0062 0x32c01a81bb1f6e 0xee7a289a88063) (w 0x158a065c1db1251 0x2b209fc4f302de 0x2c2c018813f1b72 0x116423d4143806a)))) (q (q (q (w 0x197c78989ad0c1a 0x3b6c510887f007e 0x1834631418d806a 0x43c166866b0076) (w 0x6ec04b80b30176 0x2c2c01880ad00d6 0xd4510887f007e 0x3b6c0c68a0706ba)) (q (w 0x82c1704097806a 0x2f94298800d08b2 0x25c02e811f072e 0x21fc226803f0376) (w 0xc405681431442 0x113204bc0351616 0x25c08a80ef0cf6 0x2884585887f0286))) (q (q (w 0x1d40e24097806a 0x2c08a84f302de 0x1d601a8b0b10fe 0x1ca05dc1dd1365) (w 0x122407a811f9e92 0x1664035805900be 0x6ec03a80bb015a 0x2884585887f0062)) (q (w 0x47a02cc097006a 0x1ac02f84891bee 0x2884585887f0376 0xfc7c04075806a) (w 0xd240c0411f889a 0x13cc072811f033e 0x6ec03a80ad01de 0x2884585887f0062))))) (q (q (q (q (w 0x2b203ac6ef006a 0x16403a817302de 0xc401a8b0b012e 0x278a03ac50500b3) (w 0xd404bc48f176e 0xa9202cc05900ea 0x19b445e40758242 0x1d4018811281cb)) (q (w 0x2b7c30f411f80b2 0x5246988b1315ba 0x2d5422c84770baa 0x353c27d8d4b18ce) (w 0x14bc792805f09ca 0x46c20c85af0372 0x4860dd841b006a 0x3ee40a1c015117d))) (q (q (w 0x47c090841b021e 0x47e02c8dbb006a 0x6e404882311191 0x47c07c81d90236) (w 0x6ec03a8031006a 0x2c1208fc0591b76 0x47c0bc816b0462 0xd402c80751b76)) (q (w 0xd403340598062 0x143a033c41b021e 0x81c09240758836 0x39208fc0350236) (w 0x106c0878ba309d2 0x2ae445c40e58062 0xd408f80e5040e 0x3ee2072c0750062)))) (q (q (q (w 0x3c9408d8015802a 0x1d4033803501ca 0x2dc136804281cb 0x5a407b40438166) (w 0x1dc12880428167 0x47c048806b0166 0x10e01881bb0236 0x31ba00ac0350029)) (q (w 0x19943e7409182ce 0x86410a88bd1aaa 0x3c9401881bb0122 0x18e4797409180e2) (w 0x395a059c219042a 0x59c0778f3f0eea 0x24457e84ab0166 0xc400a841b021e))) (q (q (w 0x16407280431e4a 0x2d2a00ac06700e2 0x35c0ce80a90d12 0x106c2978d4b021e) (w 0x6ec032816700e6 0x16427e852e80cb 0xc403281128123 0x16407280431e4a)) (q (w 0x3e02032c01500ce 0x1dc04881670d06 0x5403280250b52 0x19c02c81bb0086) (w 0x5605c807501ca 0x52021c51100e5 0x4cc7bc40159b76 0x43c20b805c80cb)))))))) (q (q (q (q (q (q (w 0xea03ac31700cf 0x24676d803b8cd2 0x2a600a80351b76 0x14bc03980e11bb9) (w 0x2ce08a80ef1506 0xa8c332863b1f25 0x3840cd834f001e 0x3e042978145007a)) (q (w 0x3b6c07781150376 0x12ac2528015006a 0x2a0c2c3807300e2 0x4540dd867b0166) (w 0x1e7c7c0400f81de 0x3c51082710a62 0x5401880350376 0x5401a8e5d022a))) (q (q (w 0x1c617c8b1e801f 0x26c21a866d00e9 0x357c0e7816300e2 0x32c1ec856d1db6) (w 0x9419e84550176 0x36ec58580a900b2 0x2a92038c035002a 0x3c03888990266)) (q (w 0xd400a8dbb0152 0x1c4032894280e3 0x2a401a8dbb001e 0x1d6177810e80e3) (w 0x36ec76d865f0bed 0x3b6a05cc015006a 0x392c28640d78cbe 0x38618084a10d0e)))) (q (q (q (w 0x392c05b82fb14ad 0x397c00640e5833a 0x2e407080e501e6 0x2b40358edb0376) (w 0x28845858031001e 0x1c401a80151b76 0x43a007c0a900b2 0x3c0c2403185f6)) (q (w 0x3b6a007c035002a 0x36ec01a800f0766 0x3e4a007c00f082a 0x26ea00ac5b51f4e) (w 0x541fd83f71f42 0xeac01e88fb0376 0x6ec1fb83fb1376 0xc245604035802a))) (q (q (w 0xe9402cc43705ee 0x7f40dd806f1376 0x162037c015006a 0x1c600a80350376) (w 0x2dc5c4805b0f9d 0xbf403781bb1e7e 0x7f403883a51376 0xbf46888015006a)) (q (w 0x6ec03883a51376 0x1bc00a803503fa 0x1a8c33d81fa80b7 0xdfc1d783a515ce) (w 0x15742b6840b122a 0x43402c8f3f029a 0x37c06c88a11336 0x3cfc498816702de))))) (q (q (q (q (w 0x16c077816d01a6 0x186c0dd803500de 0x542058915001e 0x215c0e48f9e806b) (w 0x3e7a01ac015006a 0x5401a8833039a 0x3ef42078014806b 0x119c2924035806a)) (q (w 0x1662bf848b095a 0x60c647801b06d5 0x148200dc10d0e7a 0x276a02dc62b088e) (w 0x1be35386a9185a 0xfac3b084cd08e9 0xc4415d82550442 0x166c1b38369052e))) (q (q (w 0x1b7c401878b0ee6 0x2334498806f14be 0x1b5c2b6835d1372 0x1a6c4a5803513f6) (w 0x2b2c2cd406f90f6 0x60c038c7830ff2 0x275436b835d1c32 0x1a6c4a5803513f6)) (q (w 0x1a6c01a80708153 0x24fc1b440718dae 0x2de1ae80710306 0x17b419287db0c11) (w 0x27e4370846d04ae 0xda405b842b0f0e 0x15f42c080710306 0x26e4054893100de)))) (q (q (q (w 0xd44fd89d506ba 0x43a037c69b1296 0x2a612982f50b9e 0x351c12b85ed0c11) (w 0x2a44dd8bbf1262 0xc940ac87db0d12 0x180c236849d13b6 0x1b8435586a70d52)) (q (w 0x1e1c0c189f90dbe 0x27542b689b90f06 0x1a6c4a5803513f6 0x2de0c180708153) (w 0x1a9c2f787e700e1 0x1c543a9870703ae 0xc5c6a382bb04aa 0x275405b89b9119a))) (q (q (w 0x1a6c4a5803513f6 0x2282038c33506ba 0x43c20d885701fe 0x183423c8e25028e) (w 0x2acc11983590d12 0x27540388931177e 0x1a6c4a5803513f6 0x2bba038c2d701f6)) (q (w 0x140c0ba8c13094e 0x8bc0388eb11556 0x1bc4fd89d50ada 0x252c182829707a2) (w 0x1b5c1ae80a90b36 0xf3a038c69b006a 0x19ac05385e5061a 0x1fe40878ad11826)))))) (q (q (q (w 0xf8c0ba86df0826 0x3ac455585030d52 0x23344dd815913b6 0xc1414b83d11372) (w 0x2dc36b80a90b36 0x252c01a89fb13aa 0x1c6038835d0d36 0x2aac28185e31c11)) (q (w 0x1a6c4a580351d62 0x146c0a340a78ada 0x215c05384ff0e0e 0x43c20d88a101fe) (w 0x186413a82731c4a 0x3ec2b686891c2a 0x1b5c1ae859b05ae 0x252c01a830507a2))) (q (w 0x27ec4ea80710d36 0x252c01a80a900de 0x19a41bc406f8d36 0x29e178810e80e3) (w 0x43a054c61103a9 0x30444740b79056 0x174413140b99286 0x183))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,164713282907300581937537245383196120678425),(1,1805962143481282566),(2,1058472921126355058),(4,98967590600839),(6,98967590600843),(7,1761313),(8,9335137991967364071457),(10,1053947873035296801),(11,1581086),(13,124824800856404757194203143),(16,846849518089030855946956030024),(18,121510666362994),(19,1121525515335147634),(20,1085494518219350198),(22,1139532212364083233),(23,127008760782983),(24,132503030603822),(25,1058472920454586482),(26,128649974784033),(29,8486511185786644848673),(32,869281600038428811),(33,121510196510920),(35,14362787926),(36,131951194357894),(38,321026965525019457111936381779941646952060755439140870),(39,1414163272303001611),(40,19109802617489906538005272892369387551),(42,4462669911486872350414054800654482),(43,1058472920454709362),(44,1010262439826583786834803482646),(45,75264155653179249926963314),(46,12214255649),(48,124256760250451),(49,8892389102153331114141),(50,8523260533453126893601),(51,3624255521),(52,4766908530817115286564888622915607),(54,7626810007714493832351594782195768),(55,4746383463504526401794694638403639),(56,8486511197880870182991),(57,14228750536),(58,475423383278327734429534240801),(59,139103053217825),(60,5132021624218644024554702972854386),(61,326710122738502948880034163708071736770591),(62,963203790936997240536834424849),(65,86871082655759),(71,4125806661722910743014263376384913609589063714),(72,1035951072483721249),(74,8671010151721199214625),(75,1013415479879106593),(76,71032915243979706371031154),(77,9150593972440189042721),(78,8338914727845095194738),(81,1080944732324888602),(83,132503030833198),(84,9335174025712856965339),(85,131956093378672),(86,67706930159792552986853409),(87,284745856294081232413839851546),(88,1013412182954844214),(89,544758604427789899019886682257),(90,1040449725651321031),(91,1121523314097201198),(92,5030619481231008661753662960197696),(93,9298167925029865488417),(94,14942407690241203429452),(95,309515236545769524621889232925),(96,9335137998015349604466),(97,106112536551457),(100,3579439764158967585178246059538173872339894287),(101,8265006138415519318049),(102,2028471242300489109506482273075206),(103,916177787583101432530488442964),(106,136905372786805),(107,1008911880251383841),(109,1787947744971800582),(113,986406528108871734),(115,58337017197027276717432967),(116,1139544862318485692),(117,10884029392041627942946),(118,9664471073),(120,1085496717980836020),(124,1008911880117485601),(126,131956496031856),(131,4192877687674215211631825992392432482469347382),(135,1425454),(136,389298149470488493894053819065873750753298),(139,8855301933377975492641),(140,41210936123061253803760776063729524762),(145,284745856257174233466464870422),(147,8043645194137707954209),(150,4766938253766190357717882698653718),(151,126456051654710),(152,4766938253766190357722830500978719),(153,8671010151720326799393),(154,131956831862838),(155,139103322218696),(156,9335169526510470668403),(157,767580859659285786415587442710),(158,123707273224246),(159,8117553798961654112403),(160,8855446079355464384624),(161,123148456697881),(170,136905372827849),(172,139104395567159),(174,14942272545964605792262),(178,222846737750257574251306500102),(184,139104396050479),(187,8671010164365583343730),(189,581898015048859899945064489075),(190,963853890725093465),(191,66499000662538279307149450),(192,5111711971772808855189187672096916),(193,3383607),(195,981886975428763675),(196,1121528814138876109),(197,299607786041985620508739362830),(200,9335174030111171895410),(202,940931148534666677368243314720),(204,15053047625036465766440),(209,13651694059682269716535),(218,1053962170041901149),(219,864779099989737505),(222,29318849468124207614500886),(223,1823976541990764550),(224,26296534919090934823247901),(229,1044962121572868231),(232,9335137998015349612658),(233,9335137989215363416119),(234,139103053766856),(235,767611684168065468537604784168),(239,126456051884086),(241,72844864969728566370246689),(242,1349350269887736214376938461898709597021224982),(243,1053965470993203233),(244,1139543211574140983),(245,15100797081),(246,1841990940500246534),(247,2535600816705977789725482202652727),(250,3247018813574862864415),(251,547235692546736558660801142924),(256,1012721393541430119660534218762),(257,75264155572101810371231896),(258,132506654941233),(265,91819019944070),(266,94018043199622),(267,98416089710726),(268,124804368777350),(274,95117554827398),(278,1445706064028319770),(282,194620672491619),(284,14351832620417824284678),(285,72846303995929545283813511),(288,1117021365481447511),(289,1035948325248606408),(290,10551947481160811274251),(291,8855301932278463569979),(292,1139547609553887346),(301,29233222134314316329594321042099601097795785900042),(303,309521584070576445756839034909),(304,14351814606019314769930),(305,1139543212648317146),(307,9150643533480057020530),(308,19647258430245742634549270),(309,1008923974476439630),(311,623996741871657929922768322674),(315,8892371075658583056529),(317,118207768846450),(318,10994736874783114616842),(322,475416730533405106881914126350),(323,1062978719373975691),(325,19647110820264355939172366),(328,16107987058),(332,9335174026812368273522),(334,1414190210337841178),(335,131956496613490),(336,1121531011081502901),(339,1121528813869998255),(341,136905372786861),(342,1787984033285242952),(343,9298276029017134923869),(344,12482723887),(345,1053941280730898604),(347,1805998431794724936),(355,986406530055766216),(356,8892389116448727556210),(357,76171477279255118197964914),(359,1581135),(361,6490995069910590485377454237941792),(367,1966263),(368,1966310),(374,549957784193497929607120731413282958934050),(377,623978001565770236149292228686),(380,9298280541963484373107),(383,8670960626972396986483),(385,1139547609620979900),(386,11806461178467179749408),(387,8855274924974552252467),(389,968390481808662663),(391,16107962464),(396,475406757412059753390685814815),(397,8670956121169920614514),(398,11289920813158069854226),(399,16926990841650492131721241),(400,986406529585971350),(401,102816485367922),(402,1824012830304206920),(403,18136064199188913963876374),(404,124252666609715),(405,76171514199764864320847987),(406,837769598330101906),(407,2398324453952106733582),(408,14942074387581001416719),(409,6789217058629136621718),(411,71946777681972486200700469567958466566),(412,1747451636638908488),(413,1135033564565086301),(414,1040451375120064627),(415,594258977182804472331392925718),(416,1139527816330846322),(417,1135012671697158205),(418,1837523629186318408),(419,115461137539186),(421,792729752825061391),(422,76473265746556739791331473),(424,9335174027361318961352),(425,118207701319704),(426,309512515282083774287235506198),(427,299610809352780439751368302624),(429,1135039062123225181),(432,963870386419859479),(433,1032479775902164654429017956383),(438,8892398125847945208020),(439,16711991465),(440,126458938450120),(441,9187537022178641166450),(443,76171477279255116050219122),(445,16912449583),(446,581898317464849823625718743178),(454,299616248301339463385859964953),(455,14362820694),(460,9187564043223428407410),(461,9298276030114432458866),(462,139104932995265),(463,19647258389713345988214801),(464,136905372393641),(467,15704997946),(470,38884340917427581238689006064270499872),(474,36574286156377732552253472),(481,127008761258150),(482,9150404799260976144438),(483,542278793642921171429886263318),(484,36272091640008665385730100),(486,1117015867252736089),(495,15089702383366206349318),(496,1135043453391888462),(498,16644915320),(502,36574175444400187866800160),(504,2398346975798534291481),(505,128658297323616),(508,66496713050082214595928203),(510,37783396492986988307603485),(513,18611220422133433212678941164939051042),(514,8523409193480435769459),(515,299616248522722925113529073690),(529,8671010163816297185394),(530,11806479192865622130736),(535,193132550029904561722414415878),(536,1040449724912812182),(537,1013393482733314071),(540,8670956121172806443162),(541,792358098593123057195991621664),(542,37783174906860529969782809),(543,39881261899389527615064919489227513878),(544,71284962681374712409746537798017736727),(545,33853944816845430664527916),(548,1288072926284996634),(550,121510733349021),(551,1139531116678127770),(552,1966239),(554,139103053611165),(555,15705333875),(561,3394610780561505247258),(562,98968060395688),(564,8043492068447883051041),(565,118211594100883),(567,583941158953879444111315615202447909445642),(569,407816918597724229794445466105931147458471871421546709437184299229194),(570,14942425704640249831496),(575,2028466290842674116885172300431366),(576,995413179554685074),(577,1099007517198532722),(578,1032495794575179479080858001434),(581,15053106169082507141192),(585,1053963273782313164),(587,596758130190459652250454941754),(588,864776895596863519),(589,15052993577442286829597),(591,1139543210299138205),(598,15052993577442018517068),(599,869298643206905995),(600,9335137998565105172637),(601,8782716688776668839248514517295126),(608,1010265462141132823407404638240),(610,14315123814493904920648),(613,98967590625448),(615,1134992873239355453),(616,1966273),(619,1472732059369308232),(621,16107405340),(623,139104396075177),(624,517249969361716922252418954640481151582236),(625,846853145309220564801958363154),(627,981886983817388059),(629,120410819158130),(630,3579082731498452017181),(631,117112149532786),(632,120410953375858),(634,527426234951974958342899630214),(635,120410684416114),(637,986399382491603098),(638,981901281160478835),(640,106690950599804599530684447),(641,6490995069910369124448569723273248),(642,123709756252193),(645,6937292252650342671580691286982687),(652,1085466478256726161),(662,29319808829428677921341469),(665,11437499269896189689875),(667,123615579794298910191771654),(668,990912328974418034),(671,72844901912760708811284618),(672,7121289988699447361689),(676,1085496716571451537),(677,15033966688),(679,7121249443657142165638),(681,1558366973212639306),(682,27808651527870649867649038),(692,123709890977992),(693,15201202613993601466400),(696,71032915266511447329529970),(705,7626953570371634206016490975977494),(709,1135039612953878729),(712,8043744285425212391538),(718,8671010164369073160306),(720,136905372786863),(722,9335137998014946975859),(723,1121528812528042168),(725,98967926169768),(726,9335174030110500823154),(727,120410952876146),(728,127008022667399),(731,1035930179481075739),(733,98967590600871),(734,111838699131638170830815282),(738,614076294640027436117242904608),(744,129208120270962),(745,15705358563),(746,15436898419),(747,623991300118846952941665255456),(751,206716307021912),(752,529893348768457662137108791310),(755,4665429634035850269335508341833760),(763,1080969474289303585),(764,9335137985368885264541),(770,15436283928),(771,794823699591872109683300106262),(772,13282160193960348811304),(781,14362001441),(782,126458670014677),(784,4868253730072366973605221719531568),(786,39881261899389527615105451885873848345),(788,940939013525403961419945697309),(792,4868318102952823195200553453092895),(793,120960977133715),(794,71032952232041246404968562),(795,1139539913509404845),(800,9187564043223227007144),(807,1058458625931321514),(810,136904701452472),(811,10670948406),(812,1135039063399170220),(813,1966314),(823,14905473672996545216558),(827,9187446934790850691186),(828,7932964726946336424000),(832,1121528813869924466),(837,95668115750942),(838,139103322169458),(845,1917121),(846,126035128862779262621941786),(849,134154512908402),(850,124258908258418),(854,262473513392659557448776220682),(858,1017933924591100018),(861,136905641074802),(869,8301904116411758010391),(871,15101288605),(872,9150688560678224183411),(876,859166961513258265664530341919),(881,1008905284121591904),(883,123705326968925),(886,2398324453952576544793),(894,1117025214578606280),(897,6752323570481717518472),(903,13651153631026661179442),(906,14315123789751604543522),(910,67964488909673283996701188193312374818),(911,3449143),(912,3514655),(913,3547451),(915,2398324455051618361358),(921,3514649),(922,3547417),(923,7859141724053636825224),(926,3383583),(929,9150593972441799458873),(930,3547423),(931,14499591230488700059682),(933,14794739135668052885538),(935,3187043),(937,3186983),(943,3383599),(944,2271877479334687806636249575604240),(945,86441406191729420733243409),(948,127008022642823),(949,36574286156372784414244886),(951,9150296712870456139806),(953,3547447),(955,3416379),(960,711649014735487006),(965,3547457),(967,9187564045425672847533),(969,849264650346164774728439889952),(971,1035926881885814886),(977,3187027),(980,3383639),(982,3449175),(983,3514711),(985,1080944184179867760),(986,815239503753166984),(987,27506087995559712257204238),(989,136905372827879),(996,3514721),(1002,26296202859679909463449626),(1007,12617964804669589348383),(1010,8892168412026620747834),(1012,3416435),(1013,3449203),(1019,837768498281513018),(1021,9335137998014275797193),(1023,2398346971400487747601),(1026,1053963273782313099),(1027,10551893412126692392977),(1030,72844643617810175551463482),(1034,15101288653),(1035,864777999537676319),(1036,9298280541963484291187),(1039,131956429242426),(1047,810742502202146832),(1062,10604134430),(1069,626472622171607621113018974323),(1074,9298240006267967611082),(1087,1008911880251703329),(1091,11806208973589243494429),(1092,128108541436114),(1101,10603585566),(1103,8486322015906839584791),(1110,1040455773166362759),(1112,819735405792378934),(1114,837749804301860922),(1116,864771402066083904),(1118,80273610948686),(1119,15033172015),(1122,981883686357368922),(1124,1008886590141939808),(1125,9003029041347177382002),(1131,19647221500728248306376718),(1133,76171182131347190468673708),(1138,12281446446),(1140,1116998272918601785),(1141,1121528813870129327),(1142,1139547611097555175),(1143,8560329705972183711912),(1145,53199119357155448965939336),(1146,124806650757288),(1147,9187523489386238115992),(1150,104576695600647841765384221),(1156,1884207),(1164,9298167939323516395550),(1174,309512515282083774287235506190),(1215,8043744286519219970071),(1218,1932094823784398874),(1220,138554572243041),(1222,37781108803955435071840278),(1223,819741997224288271),(1224,9298167937122211668057),(1227,10551803340134145040398),(1228,131953878229050),(1231,864778000074915873),(1243,1116998272919207993),(1245,1053941280395296874),(1248,12987052816778924843040),(1253,1917158),(1255,1135044010866090099),(1259,9335169526510873321587),(1266,777502511240898437642916806682),(1269,16108011694),(1272,11437373169657520209951),(1274,10551947470165694996502),(1276,3449209),(1277,4464621020978478514208),(1278,72846488039983529633185824),(1279,8264979067335235330075),(1280,1058473471284658290),(1281,36574286124867380446691360),(1284,3383611),(1286,9187564045425672822929),(1288,86446239720557494717898774),(1289,86441553801713007995387935),(1290,708131022280062442320593084447),(1294,16108011627),(1295,10551947470165694996494),(1296,1008911880251637793),(1299,11437526296992653131814),(1302,837771247731761298),(1303,26297162157915291007500302),(1305,309514328670813196232205615135),(1306,8154325639884241059904),(1307,139104396075240),(1309,1044962122311065775),(1311,19647258394216945615552526),(1312,71032730754029767500349595),(1318,940931153109499728499986358304),(1319,3383643),(1321,1085496717980688557),(1322,2580767),(1327,36574286084320138514333728),(1328,2629943),(1329,12618117929806504124441),(1331,26297162157928486757777430),(1332,16926990787607296603275286),(1334,26599578080260235488083990),(1335,123709823656093),(1339,9150593984536427307062),(1340,3416445),(1344,16107421726),(1345,118211795427475),(1346,16107700288),(1348,29319845722916825407553568),(1351,284752505349182113926925770781),(1352,1062978720179241074),(1356,1139547611097522345),(1357,139104932503705),(1359,1085494517078286505),(1361,15436333086),(1362,15704768542),(1366,12885426223),(1367,12886327360),(1368,19647110820264355939139598),(1371,131956429504602),(1373,139104932823221),(1378,128657894260832),(1379,1085494517279801480),(1380,129206173802669),(1382,12886204480),(1383,284755830743754298146871984154),(1384,3383667),(1385,1445719259778662482),(1386,1445719259778662450),(1387,132503030800430),(1392,37783211994006760236449824),(1393,37783211921949166198521888),(1394,8670987648570161209459),(1396,3039543),(1401,1855518784631537696),(1404,57123921881760154756759566),(1407,9298275992726473170974),(1409,9150639008432972570679),(1412,19647221536763092773609498),(1413,1008911880251736097),(1414,38386042735230309766337391595998986354),(1416,129207784136843),(1418,79172421296206),(1419,27808651527870649867649046),(1420,1139543212648317098),(1421,1139544862318485724),(1422,7084369466306188484638),(1423,131956428505167),(1427,139102986403957),(1428,139104060407989),(1429,11585073225236054728730),(1431,132506990731465),(1432,105557411676206),(1433,1135044011469906035),(1434,11437499272096353927190),(1435,16980386011),(1436,1531950),(1438,94905288935630121780789279),(1441,1139539913106604205),(1444,7084401006900703273116),(1445,1966127),(1448,1139543211641249949),(1450,1135044010866016371),(1451,124259646742642),(1452,1017933926604423282),(1454,16712106153),(1455,15705260122),(1456,1117024657037074511),(1457,10551929440923711389721),(1458,596758430023459518457370312736),(1459,309504657042854804172140847118),(1461,16926990841650492131688462),(1462,11806479192865420607517),(1463,73752592532275843088703636),(1466,9187537018878160076914),(1467,136905372786864),(1468,6494042131851751071879),(1477,15906644173),(1478,9335137998015349203089),(1479,1139509673315147823),(1480,16926990841650492131721238),(1481,26599578134303431016497166),(1482,136904768495769),(1483,26599578080272879938953242),(1484,136905574195431),(1487,11806479192865622130720),(1488,990912325082046578),(1490,118210789040281),(1493,37782916774043986778521632),(1495,11806479192865622065184),(1496,1139547610493149365),(1498,1058472916629209118),(1499,15100747921),(1500,136905372475561),(1505,136904701657257),(1506,14430126215),(1507,1085496717980950733),(1508,11584848044704326213661),(1510,12765664863547799822362),(1512,8671014676764995158130),(1513,47455983803686217311174796),(1514,1139547610761887858),(1515,16712081577),(1516,124259109585010),(1517,1711502556964552764),(1519,9298276030116244635762),(1520,1139539913106366621),(1524,3514715),(1527,1062978719844090060),(1532,1843293),(1534,711654509138894875),(1535,15101173963),(1536,86742604520875811462660118),(1537,990912328639283339),(1539,123617277192009961460531234),(1541,1121528813870293106),(1544,1085496717511073962),(1545,72846488039968136470396960),(1546,1062978720179503218),(1549,37783396492986989851140125),(1550,15436824666),(1551,616566985867709920896671506464),(1552,1040449725516537879),(1554,86742825904327641916506138),(1556,139104597278893),(1559,160950341171321142648986877966),(1565,215421213946507966182341214239),(1567,1540340479806816278),(1569,130306826453197),(1571,136905372786872),(1572,1878069771875745852),(1577,8670987639222433071242),(1578,1139543212648267957),(1579,9335169523761758765171),(1586,921139219441970303187357958226),(1588,8265123232005697019962),(1589,127008023060630),(1590,1666456664415027250),(1592,11806461196059701379097),(1593,981902930495455347),(1598,1085494518957662409),(1600,16980426977),(1602,14020088512500852293692),(1603,76170370253843043344187423),(1604,131954280882240),(1605,123616834470152191827386402),(1607,10551929453568162258958),(1609,1058466873409249419),(1610,9187577556224219463794),(1611,139104396075184),(1612,9187577554025263587538),(1613,9187564045425672831090),(1615,132506654941360),(1617,819754099772031030),(1619,15100780697),(1620,136904701190297),(1621,1085494518957547689),(1624,12618090910408166268950),(1626,309521584070535900715876286496),(1629,1581102),(1630,139104932528309),(1631,15436611648),(1636,4543735176413940246811616043212814),(1638,100065222598710),(1639,15704965174),(1643,4612122915974116933661),(1644,66499000698567076326113426),(1648,14020088505352482938909),(1650,11806479223652350337056),(1651,117269494144196338226946082),(1655,122105197422654854925770786),(1656,819734300642762767),(1658,36574286124867380379582496),(1659,15436529718),(1661,16107618358),(1663,1085497268340605103),(1664,126035128903319903525101618),(1665,57128423418805974448898184),(1666,120960977551507),(1667,1139544860908757149),(1668,1044962122311000233),(1669,309521584070535900715809177632),(1674,123709756276893),(1677,10551947455322220896270),(1680,1134992874514653262),(1681,616564261504849560192244039702),(1683,132506990272685),(1684,19647258443765338347929626),(1689,1017933926738837618),(1692,8523413684433464967302),(1694,11806208973589243486237),(1696,9150449853955188408377),(1697,544759813427198308464242081834),(1699,11437499272096421175334),(1702,96718677547955175890878481),(1704,1121528813870399654),(1705,9297870661063897899023),(1706,129207784546474),(1707,8855419042361449373723),(1708,105560700362816),(1709,131956429291584),(1710,1080987068756779072),(1711,8265123235304366096417),(1712,12617969311018801094687),(1716,837756402579128347),(1717,8855274911783164182555),(1721,1134986279256858703),(1723,864777994169081871),(1725,138548129792097),(1726,277331515939638287204440408098),(1728,810742502202261534),(1729,792352958149339777467081490464),(1730,864790096045736000),(1733,1040455773099180166),(1734,1058472919313989746),(1735,1058473471284396146),(1737,123157785739322),(1740,1139539913509036205),(1742,1139543212648366256),(1743,131954281029696),(1744,284752808613717738307371589654),(1745,12214255663),(1746,83570467807256),(1747,1116971880478941263),(1749,1139547610761625714),(1750,127006881923171),(1751,309519768837001462063827255318),(1754,85771571437596),(1755,1085496717980590253),(1757,1843233),(1758,9335137998015013798062),(1764,1121528814205984944),(1765,8634085152670979055647),(1766,1085494517279613073),(1767,128658296782878),(1771,990912328639144093),(1776,864776895597092923),(1778,1121523315976298665),(1782,12802603403636021887036),(1783,8707921672960638042284),(1784,114852565094406981922807837),(1785,9298240006267967209642),(1786,1116991675178483832),(1790,1884353),(1791,9150566931049000927325),(1795,120410952753266),(1797,16913350780),(1799,7859263322892843270280),(1802,132506654736553),(1803,1040418382992457758),(1804,11437499272096421175318),(1806,986406527370879090),(1808,98967590600782),(1810,15705358383),(1812,1425515),(1813,75264524642109965081100456),(1814,284755831075917288663582760974),(1815,8338896710697806643314),(1818,981886983951990811),(1821,986374640459890766),(1824,11437373169657520111647),(1825,1017931725836279922),(1827,11806208974138932191257),(1828,777516413555760094553181634604),(1830,9150666030035837517881),(1832,13282160193960348950568),(1834,1058472916428152946),(1835,1916975),(1838,105563720744993),(1839,132506654679185),(1842,16107913306),(1846,1058470171944280203),(1847,10847144909444330348550),(1848,132506721837223),(1850,123617129618052973334986786),(1852,1666447868389384290),(1853,68006689561794613394997280),(1855,96718677800160054364004384),(1856,1080966171660509242),(1857,113643491624268673533354039),(1861,139103321694361),(1862,1116992768381034553),(1863,810742502202245148),(1864,1080962878159519856),(1865,1135026959375114318),(1866,9187537021625127215218),(1867,66797763742179984220291104),(1868,1139531664151781490),(1871,8338910223695174844530),(1872,123709756547229),(1873,9335137998015349260457),(1874,16644882552),(1880,9298212975316300472413),(1881,427413762655321143917864083924467887513646),(1882,139104395698349),(1884,9187500967539676381337),(1890,1139535513248047272),(1893,10551974491763392094230),(1894,128658297012282),(1895,1499249),(1897,9335137998015349399721),(1898,1116976276981882958),(1899,16913399932),(1900,1121528812594897041),(1901,1008911880251097121),(1905,8043649714780571410522),(1906,9335137998015349252265),(1907,708156714351824009264122552334),(1908,284753715345052498618726211606),(1911,1540279456911450134),(1915,7896044216647773003834),(1917,626472622171535567917967384691),(1918,11585046203638290464813),(1919,15100780689),(1920,8043618171438351753274),(1921,131956831895610),(1926,10469908508),(1928,138554170458236),(1929,15436873824),(1930,16913318012),(1931,1035907084434268175),(1933,15101075613),(1937,8892109852585470599310),(1939,1302574),(1940,9150666047630171045977),(1941,9150593984536695742522),(1942,981871590654828571),(1944,136355549855864),(1945,9298240006262598221958),(1953,1139531116342124698),(1957,9335169515515353694236),(1958,614091105937131996633853861981),(1960,15705358519),(1961,1884334),(1962,1884343),(1963,626472622171607639805522198643),(1964,74962293205176722878677106),(1965,1499182),(1966,126456119361560),(1968,15436562490),(1969,11879669806),(1970,7084401006901038776476),(1972,15705309280),(1973,1499215),(1976,37781108803955435071840270),(1978,1288072926284996630),(1980,15705047104),(1981,3247018813573319352342),(1982,309521584070553915114385768480),(1983,309521584070553915114050027549),(1985,864777999538044961),(1986,26599578120805276585287706),(1988,15101075609),(1992,16107372568),(1993,8634085138376321482785),(1996,1116971880478400527),(1997,1058472917166080071),(2002,1917102),(2007,963870379506655255),(2008,55312968343251016309014559),(2018,9335110967620351402099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34e2b68e990369 0x1d040f289f90bbd 0x3e6a06cc9f502c6 0x160c29140df846e) (w 0x3864fc871f0f5a 0x2aba072c031192d 0x96a07bc10f190e 0x1cd41c38b6302c2)) (q (w 0x22cc495878b0e8a 0x3ba43d88901123e 0x96a089c1011962 0x57c39987210f06) (w 0x38645c887710306 0x242c4938387062e 0x44c46189951282 0x134c5c941018202))) (q (q (w 0x46e6058ed88227 0x3884320865f1d21 0x486475810e823f 0x1a4418b84d9124d) (w 0x27fc4c941258d26 0x5262108eb2828f 0x3dec49141679c32 0x10ba0b4c10d1e56)) (q (w 0x56c0af842b014a 0x36845c88787003a 0x25ec47485e101c2 0x11c0868f7b1176) (w 0x6c1ef401d862e 0x322c5d780af0f06 0x2c5a00dc3d9062e 0x59c5d740a582a2)))) (q (q (q (w 0x3863c587730e46 0x2cd20a8cc551b01 0x1d8c4184167821a 0x434774416b9226) (w 0x274433189d882db 0x434331891482e7 0x219a0bacdcf113e 0x61609e890b11fa)) (q (w 0x22046ff810d0149 0x12f43ef40a59236 0x1ebc5f48ee7030a 0x1a443f787ed0e8a) (w 0x61626c80a50d52 0x3c0405e816d10cd 0x2f320c6c5770af2 0x8d43e8818d1bda))) (q (q (w 0x61427383430bb2 0x219a052c4d9014a 0xf6460d8407027a 0xf641b1873e830b) (w 0x119c01180cc831b 0x60c2928d6106d2 0x1e0c3c9857f02be 0xf6473f835704d2)) (q (w 0x111423040238712 0x229c5b388388327 0x162c2264197926e 0x25bc45d80228337) (w 0x333c1d3810d1ef6 0x21341208f7907ca 0x6860f881f6833b 0x1a60868069120d))))) (q (q (q (q (w 0x75a011c53b0045 0x191425840eb81d6 0x2d4459488f4834b 0x279c1ec8b2a8353) (w 0x10ca0dcc9511236 0x1a341c741c5994e 0x329c42741c99426 0x25040d38127038e)) (q (w 0x71e1578462824f 0x7367b48eb108c5 0x130c122854308dd 0x125c39e87c90b7e) (w 0x10ec3fb87830f12 0x19b408781591dca 0x199449888b31256 0x151c2a1847283b3))) (q (q (w 0x280c1f183e702c2 0x1aa42b98ae308c6 0x24046a081d91272 0x24ac459891f126e) (w 0x58633885e91252 0x3b940ac8f4d1be9 0x26c41f2891b08c6 0x219a0ecc66d021e)) (q (w 0x31540d48e8f02b2 0x1914231856d0aea 0x21d419e849e8353 0x4c41eb88f5071e) (w 0x6a4486840702b2 0x19b408782631dca 0x21c3db413182c6 0x1314297826109a6)))) (q (q (q (w 0x4241c7854708fe 0x1f5403780fb020a 0xc5c1c4856f1722 0x23344dc8ccf08c6) (w 0x58c33281311ed2 0x36142b68b2880df 0x56423186451dca 0x76403789031ef2)) (q (w 0x5840b1866d021e 0x954075406f9ed6 0x1e243b8842b1a8e 0x2e441ea83d30882) (w 0x247418b8389080e 0x118c2b988dd138e 0x101a075c1630cda 0x26cc486813187b2))) (q (q (w 0x118a075c16301d6 0x250c4a981a98ae6 0x1bc0e380eb03b3 0x17a47b5816102c6) (w 0x12ec25c8a2e80df 0x17408686d90ab2 0x26c26c8163082e 0x1bc007861b0196)) (q (w 0x1be336810f034e 0x56447a85a518a9 0x3942075c2631dca 0x1d1c36e86df0fae) (w 0xc4417182e713f2 0x201c3938ab10e82 0x10cc77f88230102 0x24ac3388ca7108a)))))) (q (q (q (q (q (w 0x3c047bf41619166 0x24e4354816110d2 0x24c44808d4101d6 0x19942f4891f126e) (w 0x3dac037866d021e 0xf94075891a82c3 0x17c2fa82d483b7 0xa8c5648d9d0922)) (q (w 0x31543848ca31692 0x275c075813d0b4a 0x17e32282631dca 0xe341d68ca710ad) (w 0x76c02f8ccf1606 0x17e336810f0cca 0x287c6ff84bb0aad 0x21743908be9194e))) (q (q (w 0x279c0dc843d0ef6 0x3ae0b189511236 0x137440987450221 0x219c05281851be2) (w 0xe2409e88af123a 0x2960b18665072a 0x247443380c91259 0xd0c2038427115e)) (q (w 0x7145c8411182c6 0x294088813d062e 0x3ac0b186650ce2 0x211c653886a814b) (w 0x240c4a9838d07fa 0x58c02f80eb014a 0x1bc2f48f6b02c2 0xe3a02fc06f1b76)))) (q (q (q (w 0x1ac5e9406f82d2 0x3d64411809307f2 0x15c01981150992 0x4422806f004a) (w 0x118c276814d09ce 0x350406089390ae6 0x22cc49b89311202 0x43c33289291256)) (q (w 0x6336805f1eb6 0x1ae4dd82b31c29 0x372c7b4846301a6 0x17c08786650182) (w 0x24e00081630cda 0x29648681a91239 0x8dc02b85711c5d 0x17440f28a691322))) (q (q (w 0xe3a069c9c71366 0x3ae07d810d00ae 0x58c075835501a5 0x19940e640d38712) (w 0x44406981d88223 0x58c04981c7014a 0x19b402f8f5b0002 0x1e0c39e81c88003)) (q (w 0x3a6403540939a7a 0x564049887b0b46 0x329c43d406b874e 0xd5449684330192) (w 0x1ac705850307b2 0x23346678b0302c6 0x40028f79074e 0x43c33286711eb6))))) (q (q (q (q (w 0x26aa000c05f0cda 0x6ec06080150b92 0x16ec06e87b4802b 0xfc16584f91a12) (w 0x36dc223860d0786 0x374095406b8ba2 0xe6c0a581450072 0x183c2c8826701e6)) (q (w 0x17446db806b17a2 0x3c0dd887f1f26 0x105c00a85c91cba 0x17c00081bb102e) (w 0x19b40878665034e 0x21cc218849e8003 0x2f2407d897f046e 0x60c5048e191a8e))) (q (q (w 0x3b9421d88f50f06 0xe2418b826302b2 0x122c27040159216 0x141c53c818707be) (w 0x1e14084840708e2 0xf641da8a5f15c6 0x268c3548e7f1b5e 0x105c4858389002a)) (q (w 0x268449389951186 0x69c0938d5e802b 0x8dc2b8809880bf 0xda402b803304de) (w 0x1e0c0118183071e 0x242c182838901d6 0x264c4d1841707b2 0x17c00a80050182)))) (q (q (q (w 0x249c4a08b5f1342 0x43c00088c3132a 0x4dc2e040018cda 0x25ec21d8906802b) (w 0x39fc4be4023927a 0x24f4491897b120e 0x2e942f98a3680bf 0x3782035c2631daa)) (q (w 0x287c61283d10962 0x24e0878645127a 0x34a443783d10349 0x24c15e82c10a5a) (w 0x24e087896d127a 0x24c29d806b071d 0x69c71a8923082e 0x1ae000896d12f6))) (q (q (w 0x1ac049ce571eb5 0x395c2d285c080d7 0x1ae0358417021e 0x1154383849f0da1) (w 0x3ec0d2845718fa 0x2e441e88de1071e 0x23a418b84070faa 0x248c71a897b120e)) (q (w 0x29600081a7127a 0x292069c53b02d9 0x101c483406b80d6 0x25f407b83d9082e) (w 0x24f44918e3512f6 0x1ae000806b034e 0x2965a88e9911e9 0x2c2469e862d0459))))))) (q (q (q (q (q (q (w 0x3ce4ba81b510de 0x3a641598e151c41 0x38a44b680f30223 0x940ac80c112ea) (w 0x8142fc40f38d1a 0x1e0c1e8842b0682 0x70439e826910de 0x3cc1c78a13021a)) (q (w 0x395c7ad890711d2 0x24f44918e350182 0x3ce0358001034e 0x45649e8fb112f9) (w 0x21bc7498ca712d9 0x29e44ba86290d3a 0x212c0758a09149e 0xfc41aa87830f0a))) (q (q (w 0x45448388e900be 0x248c71a897d07b2 0x1ac00081a7127a 0x1ae000896b01e6) (w 0x267c76d8ca70931 0x403580f3834e 0x277a035c2df0003 0x145402a41158cbe)) (q (w 0x14bc19e80b309fa 0x132441a812783e2 0x3ec1c784630ada 0x1f5442c83d1048e) (w 0xc1c3128407087e 0x58c0d389171c9a 0x4ae2638001022a 0xcf422a81271629)))) (q (q (q (w 0x37841c7897d01f6 0x4c45c8884b07a2 0xc5c1c6840707da 0x25dc4bd890711d2) (w 0x207c0b181a70256 0x4187800100d6 0x248a093c001156e 0x3b3c4bb412b9ed6)) (q (w 0x5864cc89228297 0x21641238e8b13c1 0x245c31284070262 0x49c035816102c6) (w 0x408a865f0002 0x212c745897c82d3 0x101c1c681311bc2 0x58c0b4897b120e))) (q (q (w 0x49c000806b02c2 0x17da035c0011cca 0x49e0358001034e 0x49c03581a701ad) (w 0x267c5db8f8281af 0x49c06b81a70cbe 0x1ae0008a8500d6 0x29a479482370b39)) (q (w 0x196c075809901b2 0x26b47b589171c9a 0x277c4ce893312ee 0x1ac0008d570146) (w 0x28e0358001053e 0x8dc6c640d78cbe 0x15c7178a690a52 0xe3c32d829101d6))))) (q (q (q (q (w 0x25b448388e907da 0x69c06b8e3512f6 0x403580a31d9e 0x28e0358001053e) (w 0x2a1206bc3ed071d 0x3b6a051c0010146 0x73c0d38005163e 0x28c03580010cb6)) (q (w 0x1ac0008a8480d7 0x14c0d08c928003 0x12dc51f4053813e 0x7c0df406b87b2) (w 0xee411a82c50fa2 0x159426986950d22 0x29e4642856d013f 0x57c0ad875f15a2))) (q (q (w 0x1ffc3c18785029a 0x25f41ec8d4d073e 0x20a416e885b07c2 0x19b404188bb12f6) (w 0x17a40d38417021e 0x28e09580010c46 0x31543848eb5171d 0x3663228b2f03aa)) (q (w 0x5340af815b013d 0x1cf431181af147e 0x10a43c18ad10ebe 0x49e11a80ce813f) (w 0xf7c3e987a700b2 0x22416083bf0356 0x1bdc2b6857b013e 0x28243d48ad114f2)))) (q (q (q (w 0x154421487830f0a 0x35f2044c3d90c46 0x1e0c37a86f719ca 0x27e39f873d14f2) (w 0x14c79183331c41 0x6fc13b81f10026 0x31c4677837f1096 0x43c0d38ce5173e)) (q (w 0xb5c1ec88bb12de 0xc4c6be405381f6 0x29e41dd86f50dee 0x14c3c187851412) (w 0x6c40af815b1ad2 0xaf415c809f035e 0xf6404482db05b2 0x25b406c83e112fa))) (q (q (w 0x19b44b788bb12f6 0x4ac0518417021e 0x431185e9034e 0x11d43ed40538ce2) (w 0x3d2c62a409f8c12 0x20e47cc8df511ae 0x1c242cc8db48147 0x36632283d107ae)) (q (w 0x36d4597849f105d 0xd9a0b4c9970992 0xc5c1c484070356 0x4240df416d99e2) (w 0x22ec3378907030b 0x6bc0b480c502be 0x1cf40c1816d147e 0x17a406c84290f06)))))) (q (q (q (q (q (w 0x28c32286710c46 0x33242cc8c548147 0x25b441686e30102 0xad477282f10146) (w 0xb5c6c98053034e 0x216c00086450d0e 0x8043e881268147 0xd14192821b0f4a)) (q (w 0x15ec2ee8443056e 0x1bd425f84c302be 0x2b4453c81af190a 0x2ebc3c187850e7a) (w 0x3166bd83d90d52 0x354c09881ab00d5 0x69c6d380c519e2 0x5a60ad8184818b))) (q (q (w 0xf643378a09009e 0x1e0c18b81311b5e 0x17c48388e912fa 0x17a406288bb12f6) (w 0x1f2027c0010aa2 0x1dec38a872104c2 0xb9c17181490702 0x9f40df875a80fb)) (q (w 0x28cc0b6c109018b 0x57c0ad807d1b5e 0x279c18b82e3032e 0x236448d88391f32) (w 0x75a03ec1a71386 0x6163aa82ed15d2 0x13cc2268c931161 0x14c43b4852f08b2)))) (q (q (q (w 0x65e0298ccc830f 0x83414784750309 0x2b8c2ed825d08e2 0xe241da8a33196a) (w 0xf643548197062e 0x13c03e85e91ae6 0x14c6c980a30ce2 0x57c0b441978c46)) (q (w 0x25f40988daf0cde 0x65c45d890711d2 0x188c2f4804f00fa 0x28c6c980530ce2) (w 0x11c453c84e0809f 0xed403ec7850a0e 0x39fc7b88cb515c6 0x2041ec86a9062e))) (q (q (w 0x20b44d9890d0e86 0x2064d289b112da 0x2220b4c66d12f5 0x20a41f0897d05ba) (w 0x13c336896f1176 0x17a46c980a30102 0x13e02980010aa2 0x31543f28ea30fed)) (q (w 0x19140f48b2f03aa 0x1f443d181268103 0x130c2a183250672 0x2b444fc86df097e) (w 0x1bc3c187870a3e 0x42a885e90856 0x1aa449489231256 0x2de445a4089926e))))) (q (q (q (q (w 0x594022852f09e6 0x15441a183e903e2 0x27a051c9391166 0x2b8c1da854704ba) (w 0x112204fc6a9196a 0x42407f88450146 0x1dac3a080fb020a 0x97412a86dd13f2)) (q (w 0x284338810f0ec2 0xf8c16b88b31256 0x27c336893907ce 0x24e4354808900de) (w 0x24046a089290102 0x17a44958923126e 0x14c33880010c46 0x3b946fa4081809e))) (q (q (w 0x19b40f4810f0113 0x392051c97b1236 0x28c20389070cda 0x144c1e88565029a) (w 0x1cc58d8c550e12 0x4e43228b2f03aa 0x1f4426184748147 0x15942698697046a)) (q (w 0x110a072c6230ada 0x2eac28482950986 0x12fc0728a890dee 0x28245688a790776) (w 0x2bc3c18785029a 0xf6418b8623175e 0xa6c07286f882cb 0x28243b087eb1012)))) (q (q (q (w 0x9640a483810ef2 0x5341ec83170c46 0x36bc147816c81cb 0x57c0ad80e51466) (w 0x3960b283170c46 0x6e43bd87210891 0x279c46c89c301ca 0x3964bd866d1236)) (q (w 0x14ec3e887a5024d 0x15ec0838475056e 0x27e464284bf0986 0x1e143c38ad114f2) (w 0x49e354890f0f06 0xe3c53b81071381 0x12dc0d880fb030e 0xefc261814f10ce))) (q (q (w 0x1d1439187c913f2 0x1bd44098811101e 0x9643b0829b051e 0x49c6728baf173e) (w 0x22bc48e83d90d52 0x188c2a885e9121e 0x324c1be84fa820f 0xa2c1a589e4824f)) (q (w 0x10c42268127029a 0x8dc07d838f1106 0x289c70c89f11792 0x10ac3c181831412) (w 0x10e20a4c389062e 0x2dac07d853108b2 0x60c3fc806d096e 0x1d8412e82551a8e)))))))) (q (q (q (q (q (q (q (w 0x28433883d507a6 0x271c46e8389062e 0x5b60a78883029a 0x95414781bf0309) (w 0x289c70c83bb003e 0xc143c181831412 0x17a40af815b02da 0x23741c483170c46)) (q (w 0x21c062416d938e 0x1c843bb81af13ca 0x9546a387710eda 0xf4c08281090ec2) (w 0x5b42038b9107aa 0x188c46e89c70292 0x43c17d80a10ce2 0x122a043c389062e))) (q (q (w 0x151c2ed80c583da 0x57c0ad820d0212 0x36bc65a83b515c6 0xf6435481311466) (w 0xc5c1c480870293 0x28c072866d020e 0x14c02780a10102 0x21e2f480010ce2)) (q (w 0x1c3c2a3857f0199 0x32d4571815f0212 0xf640988daf15a2 0xf844be8783062e) (w 0x22ec02f890711d2 0x17a4072808712de 0x20405180a10ce2 0x21e0008053009e)))) (q (q (q (w 0xed4571814f00f9 0x1aa40988e7f196a 0x26cc486874307b2 0x28c04389a51362) (w 0x1544029804f0102 0x14e40f804f8002 0xe3a03ec04f05bd 0x38644f880fb0ed2)) (q (w 0x324c3c187b30306 0x69c310842b0b32 0x2d2c73740818156 0x1a5c3f78773144e) (w 0x6fc3e98755046a 0x134c3d9801307be 0x35ac7a185991926 0x69c0a6815f02b6))) (q (q (w 0x4e05588d10c46 0x166464985b10f65 0x1f541238859071e 0x2040098407071a) (w 0x2ac18389171c9a 0x131c2f481150002 0x4e029804f00fa 0x10c42cc8e3b024d)) (q (w 0x8dc07d886f0ed2 0x28246a38e191792 0x33a03ec3170306 0x75c3b687e9164e) (w 0x1d3c3a987a3046a 0xf4c6f087150b32 0xc1417282e907a2 0x150c03e87830856))))) (q (q (q (q (w 0xc5c1f689fb071e 0x43c20b890711d2 0x25bc45d897b1696 0x15442f4801312ee) (w 0x14c02780010c46 0x5941ec809e8027 0x26f448b8e4d13c2 0x17a47b584c7022a)) (q (w 0x4c029804f0002 0x1e143398c4880fb 0x43c20b805f0b8a 0xf844be8b4b07b2) (w 0x13c009807d12ee 0x4e027830f00a6 0xb247b5806f1201 0x24a474080130002))) (q (q (w 0x42c08982ca809f 0x17440a6823916b2 0x12b41e4871c80a7 0x109c25f82590702) (w 0x1cfc39e8a790f06 0x1ea4271406f8a6a 0x1bc7ba407d8f4e 0x279c1ec806b1ef6)) (q (w 0x130c4e188d91236 0x1be29d8f7a80d7 0xe3c7b5806900d6 0x4c00081d10592) (w 0x1bc5b0406b809e 0x3dac04e838f00d2 0x4c2e8800100d6 0x56c1ef807c80d7)))) (q (q (q (w 0x9a43c1808b097a 0x1d0c0348e7f0316 0x19b40878417121a 0xb244d9838f07b2) (w 0x4c000855103a2 0x1ac4d888c7009e 0x34a2027c06b163e 0x10a41608607029a)) (q (w 0x14c193406b947e 0x1ac15e82b919ce 0xac39b807280d7 0x22f41268d8d0786) (w 0x2a24437856d1926 0xae2e886b519ae 0xaf46738053185d 0x212c03580fb0056))) (q (q (w 0xf641bf83950722 0x22ec4bd897d0a76 0x135c010402b92de 0x2704269846d093a) (w 0x27e43e484830dc2 0x1e2435386af0f52 0x2e7c52f87830f0e 0x8629d83d90bd2)) (q (w 0x84474802b1eb5 0x744164897d071e 0x25bc2e88001178e 0x52c010c97b1246) (w 0xae009804f12da 0xac483809d01ad 0x25ec4b6802112ee 0x400985d1009e)))))) (q (q (q (q (q (w 0x863228cfe8027 0x8dc3f787730275 0x14c42ff869301f6 0x183463e84590b9a) (w 0x1aa405f886b089a 0x251445b802112a6 0x8648f8903062e 0x22e2015c64518ad)) (q (w 0x9e46498c110616 0x1aa405f8d4310d6 0x1584272802b12a6 0x22dc00080211a0a) (w 0x240c18b8951128a 0x5347c24021923e 0xe3c29d810d078e 0x239448180b90042))) (q (q (w 0x40d38aad021e 0x4c49e894312a2 0x14bc27988b88043 0x7d2015c6790476) (w 0x2e4015838f0a76 0x123455688e51206 0x40d38021090e 0x4c49e894312a2)) (q (w 0xce40298b968043 0x12fc2bd84b5096e 0x240c26185011382 0xe3c29d8aad11ca) (w 0x840e882c912a6 0x247c4a288b70002 0x4c49e894312a2 0x4e00989431b3e)))) (q (q (q (w 0x1a2416b8bab06f5 0x1634597860d0c7e 0x4ac2e0856d0ad2 0x4c0008417021e) (w 0xa42b4402185be 0x3e647b840298b82 0x16346e6888113ce 0x101a015c5690b1e)) (q (w 0x24e448e8883029e 0x10a43c28a79190a 0x18341a1868905ae 0x15b42b4858f0b1a) (w 0x7a462a8088809f 0x2174653888080a7 0x14c4f3843d131a 0x43418b810f0056))) (q (q (w 0xe3c49b891b02d2 0xac02785c08057 0x8400080130052 0x13e08a897a8057) (w 0x33ea029c02b02c1 0x136c1a1814f080e 0x1704000858f0b1a 0xac027801300a6)) (q (w 0x1204165402b8042 0x13e2e8858910ca 0x15a43068e710785 0x13ac72a809880a7) (w 0x1072035c5d116b2 0x14e2e885c100a6 0xd0c32f8d6b0231 0x1ea461f406f834e))))) (q (q (q (q (w 0xb4c12587831b1a 0x3ccc5a5865f021e 0x13dc027806f1926 0x14c59b82cb09a6) (w 0x2741c7806900d6 0x401580210ba2 0x149a037c013034e 0x60c3d48e4101be)) (q (w 0x241c474805f0f06 0x2cdc16584d300de 0x2741c7806900d6 0x4c01585d10042) (w 0xae55680218002 0x400980291911 0x263443540298042 0x16d42a8858f146a))) (q (q (w 0x247c48183170b82 0x240c014838f021a 0x4c000802b11ca 0x2392014c021127a) (w 0x8449e802b8cda 0x1bc0298c8880df 0x4009893d0052 0x3212009c021034e)) (q (w 0x15b400880bb07b2 0x69c7b58eda8043 0x3b9437140298026 0x2f2029cc5516a2) (w 0x1b7c14781850946 0x97464283bb0dea 0x1b41ec86a9084a 0x1fe401080530176)))) (q (q (q (w 0x43c3bb8a790f06 0x19b43b68183135a 0x1d0c18b89f10cbe 0x17a476d802900ba) (w 0x26c065861b0c46 0x2694463800f1616 0x8600981a7039e 0x11740878e6d0159)) (q (w 0x21941b68a010cda 0xb2c27b855b182a 0x2c2c22685930b32 0x146447940298ba2) (w 0x9dc38183770dc6 0xbe2e8802f0072 0x1ac039845d158d 0x17440e88bc7005e))) (q (q (w 0x2e844648b1f0072 0x476d80291926 0x2884585887f0376 0x8400981cf034e) (w 0xa628280968043 0x4c0d380010042 0x20243d48eee8043 0xbec342863f0de6)) (q (w 0xac02e810d155e 0x254c08b86a90c1a 0x15b42268599098e 0x250c29d81a71442) (w 0xae49e800f0c36 0x31545a88b8d1b09 0x37401f8d02805f 0x15940bd8181033e))))))) (q (q (q (q (q (q (w 0xbc032816f01de 0x288443f800f0376 0x69c72e802b1286 0x4009802112a2) (w 0xae01089431b3e 0x166416584f700c9 0x2e84032402f8b26 0x69c72e8001005e)) (q (w 0xac01080131286 0x4c0d380010052 0x72010c0930027 0xa66678e570482) (w 0x3df2015c1a7071e 0x333c1f28e0b0712 0xac63e81d50686 0x15b40098457074e))) (q (q (w 0x4c32d80210002 0x183451d8fa48057 0xa41d3402f88ae 0x69c63e802f071e) (w 0x113432d801308ae 0x79c00980010056 0x124a014c013034e 0x115c63e8139058e)) (q (w 0xe3c29d801c8057 0x2334062401d834e 0x524705402f9372 0xc5c1c4801d0056) (w 0xe9c72b8093199e 0x432d83e51ed2 0x69c0f380290026 0x150c260401d8026)))) (q (q (q (w 0xa625f84c3068a 0x76009801d1ef1 0x27041ed8e750935 0x119c3bb87c31656) (w 0x3b2c5cb873f0e7a 0x43429d814f151e 0xe600983e48057 0x166420e8a9f0149)) (q (w 0x14e00983a6807f 0x201410b82191a65 0x19627885991742 0x1e0c39e84b7132d) (w 0x19941c4887b110e 0x19422f803e80db 0x1e4425403f813a 0x69c6b48de107e2))) (q (q (w 0x38c0d3803f00da 0x19608481b0807f 0x14da036c4b707be 0x9a40d78109020a) (w 0x26e4466802900da 0x1cf41ec83890cca 0x39fc3c487c90f06 0x33843138b088053)) (q (w 0x69c4378d691a42 0x1be0cd853880db 0x53471d8c2104d1 0xa44ba806d00de) (w 0xf6473f878514f2 0x13c41c4803f1c16 0x1664088402981c6 0x74c0e08f7b10de))))) (q (q (q (q (w 0x14ec6678389021a 0x840298029071e 0xe40008013003a 0xfc0ce8e0a807f) (w 0x69c0298029071e 0xe400e80130002 0x840d3841d0042 0x4c32d80131ed2)) (q (w 0x7600981a703ce 0x7600e80131ef1 0x42c6858b0ad1 0x72000c013003a) (w 0x4c32d80010b82 0x7668a8e5c8003 0x42ea84171ead 0x44e5800119ee))) (q (q (w 0x24a44068c968043 0x42ea8f571246 0x3c4c06c85e68053 0x69c64b82d705f6) (w 0x2c6413c82631eae 0xa601480010baa 0x315426582f5192d 0x2c6413180290b32)) (q (w 0x56400085d51eae 0x8600089cb0042 0x249c2738c690aad 0xe600081728053) (w 0xb8201fc1df1229 0x8601080538002 0x1e2c20b812f00bd 0x321457188130712)))) (q (q (q (w 0x3a943548909021e 0x1b67b08f1507b2 0x244c0b28389013d 0x1be1ec8669136a) (w 0xc5c2f68183144d 0x25cc48385c50f06 0xcec7aa806f00be 0x3c4c35483d900da)) (q (w 0x47b08f151d4a 0x1b602986710042 0x8600080211e22 0x1be000806d02e5) (w 0x11c40848d01005d 0x2b8c3c2815f02b6 0x4c41da8d0b1b5e 0xfc18b83891cfe))) (q (q (w 0xf6403786a91ea2 0x40368ecd0042 0x86000806d07e6 0x2152017c0011902) (w 0x3c52036c879194e 0x3a92017c001005e 0x18fc570406f8002 0x1f60008f6080f3)) (q (w 0x39ec1ca8f5d136d 0x1bda040c3d90d52 0x2ebc3c28a7917f2 0x1ab2043c3d90d52) (w 0x3c5c025828f12de 0x24242db81af077e 0x204c3a28723034e 0x18fc2e486f503fe)))))) (q (q (q (q (q (w 0xf6435486230d0e 0x21c16b83930722 0x84017807d0102 0x329c73d806f0002) (w 0x1aa403e83d90102 0xbc010800100de 0xfa01cc03900df 0x15b45718389082e)) (q (w 0xf64712810f0b82 0x1bc01c86a91d9a 0xe601780210002 0x3cc41c484170269) (w 0x53c2c2406f93d6 0xab414e87bf02c6 0x1b7433984710886 0x17742518a0913f2))) (q (q (w 0x2b8428387830f0e 0x1bc6858b9f15c6 0x1aa478183d9143a 0x16d401780391e62) (w 0x32fa010c0010042 0x86010802f8002 0x13c432287fb0df9 0x21bc653884a8073)) (q (w 0x315426f88f480df 0x964e58263004a 0x2061c4812f11d1 0x941c7853b1826) (w 0x3c4c322810f1a4e 0x847aa89cb1212 0x14c0008c810002 0x478a80011d4a)))) (q (q (q (w 0x14e0a68606804b 0x3c4c01c8b65071d 0x3d5404086451902 0x940008ea51396) (w 0x3c5400082e10042 0x1e1402f40258002 0x3dc1ec841706c6 0x30740b184630042)) (q (w 0x1bbc000833b00fa 0x19a44374039804a 0xfc4219806d194e 0x1d9c13e821f063a) (w 0x32406d80030eb2 0xefc10780c70096 0x1e0c00c8a09167a 0x2045cf892d06aa))) (q (q (w 0x58c01c8f13082e 0x242407b8623183a 0x8400089cb1d4a 0x1f401283d90dde) (w 0xe00082e10ce2 0x3364608861d0b65 0x13c40058e1d0636 0x1a8c2b68bda8033)) (q (w 0xd9c0a6830d0a72 0x16ba01cc4f104d2 0xf64071803901f6 0x1e1453c87830306) (w 0x14c1344039973e 0xe3c034853b0097 0x105c0408b9f0072 0xc75283d91e26))))) (q (q (q (q (w 0x4010807d004a 0x6b40a683c6810f 0x40438f528113 0x14ec0ba804a810f) (w 0x27473f8389071e 0x174c1f98f51007e 0x40d38ea5010e 0xc03e802507b2)) (q (w 0x298c425403f8042 0x7e42b28f1709a6 0x16dc68a8ca70b1e 0x1a413481b1029a) (w 0x1e0c1c7873d0f52 0x105c0408b9f0072 0x47528909021e 0xc03e802507b2))) (q (q (w 0x272c01f81a70042 0x3c4a001c02f0002 0x36ec00181cf0002 0x60008cbf0006) (w 0x190417d8bb11c55 0x182c1558b771cbe 0x2f0c32485ba8007 0x17446c780f117de)) (q (w 0x1a02010c60b004e 0x1b14039402597ae 0xe60458064805f 0x19da01fc3df0689) (w 0x1a1c34486470c2a 0x1963228bd48097 0x1a617c88190ac9 0x182c03481cb1c75)))) (q (q (q (w 0x206432856680fb 0x21e0a681271ad1 0x182c51b84570005 0x37243298ca28007) (w 0x311c15388f70752 0x3722045c60b1532 0xf641bf86a700f2 0x24746238b99054e)) (q (w 0x1bac2d3888880f3 0x8dc2698d228127 0x31ac2ff852b01f6 0x3d9204bc61108b2) (w 0x147432686e9031e 0x1b14181844f09ca 0x26e0ea807306a2 0x145c3198c030431))) (q (q (w 0x139464c852f178a 0x2d543088072813f 0x381c10c409f813e 0x28e36585c88143) (w 0x16e278881500b5 0x14bc29884e50169 0x2ae35d86e8814b 0x119c24e803f0781)) (q (w 0x14944e082bf047a 0x1c7c3d687c302ce 0x1d0439e84d50eee 0x4346478b930e7e) (w 0x142a01fc53b062e 0x11343b887210f5e 0xb0c1848c9f06d6 0x14ec437803f0106))))))))) (q (q (q (q (q (q (q (q (w 0x25ec015810d062e 0x2d2c4b788bb120e 0x32ec0d3840b0cda 0x3cac0fa402b871e) (w 0x16d401589231202 0x29b2015c38f0816 0xd841e2814f096a 0x243405888671f12)) (q (w 0xe3c0d3840b120e 0xe347508d68807f 0x25ec4b68f891096 0xfc65d81a70cda) (w 0x2b61678922807f 0x18d2015c02b007e 0x1cc01fc60d1956 0x395c2e8806b178e))) (q (q (w 0x102c268840d021e 0xf7477e86f48163 0x1cfc73a877714f2 0x22f205ac1b116d6) (w 0x350a020c041023a 0x1a6c608848704f2 0x25f412f886f0b2e 0x3ec052813907c2)) (q (w 0x102c483831712f6 0x1f4c3f485bc8173 0xc5c0d880b50e7e 0x2940598040816b) (w 0x327c22681f30a92 0x21c0d640418612 0x327c3b8844d0e42 0x20c161830906d6)))) (q (q (q (w 0x25f412f886f016a 0x22ec4b785e907c2 0x102c483831712f6 0x2c401584d10172) (w 0x43c72b8e29034e 0x3b145978efa810f 0x19147ab8ed31c42 0x395c04380b382b2)) (q (w 0x241c26880b1021e 0x7b2043c40d0816 0x13cc1a288bd008a 0x2943b4852f092a) (w 0x25bc07d81050212 0x10404140459176 0x25f405f80b510de 0x25bc2f481a707c2))) (q (q (w 0x241c18b897b1176 0x38a472b80b30816 0x150c02284d1021e 0x21c76a897b0a8e) (w 0x2c4015840b120e 0x1061678923081a 0x35a4022c40514dd 0x25b47c48353071a)) (q (w 0x104205890712f6 0xb3c0d380b10056 0x39540cf402b815a 0x514205842d145a) (w 0x2d5c5ec81f301ea 0x300450840418ba2 0x69c3368e351246 0x15401e84ae810f))))) (q (q (q (q (w 0x13d47078511117a 0x18c0398a8301ea 0xf0201ec52f03e6 0x15543bd80558582) (w 0xf44378575009a 0xcf43b4852f09a6 0x21c07d81050212 0x34c1c6838f1096)) (q (w 0x25ec4b58e35062e 0x25bc49188bb120e 0x43c3368b4b1cae 0x103401581a70816) (w 0xc340308b16807b 0x3ac06080871d26 0x241c4b58e350ba2 0x69c3368b4b1cae))) (q (q (w 0xac205803d1976 0x241a026c54b007b 0x21a030c40b059e 0x18418b8cbb0146) (w 0x136056802b009a 0x1a6a030c29f061d 0xf4026854b000a 0x18bc3dd402b8056)) (q (w 0x1a4c37885be807b 0x1ddc3f487c31656 0x2240a6873f0e7a 0x25b4135803d078e) (w 0xc5c1ce897d0b9a 0x3c6c2058907021a 0x4344c6886f172a 0x2ee430588ef071e)))) (q (q (q (w 0x13441ce897d1cae 0x102c48383170056 0x136087866d1246 0x1cc5bb853f1821) (w 0x158443784e51926 0x25bc4b6803d017e 0x241c18b897d1176 0x2ccc17c89230816)) (q (w 0x114179403d873a 0x395c026803d1f12 0x102c08788ef0cda 0x2ee4305839d034e) (w 0x1344475802b09a2 0x2e54425403d8056 0x241c18b808701fe 0x484205866d1246))) (q (q (w 0xac268860b007a 0x43c64d8e56807b 0xf426888eb008b 0xb0c533402b8056) (w 0xb201ec10d145e 0xd4562402d8b32 0xfec07340359c52 0x6ec0bd819f117a)) (q (w 0x13607a8c93001e 0x1c843bb80550365 0x10da02ac7710eda 0xdfc15f82c315f2) (w 0x18e02a8e1902ce 0xbfc039804d029a 0xc244378c9f089a 0x25b442580c30386)))))) (q (q (q (q (q (w 0x186c08681bb0286 0x102c02e8317001e 0x134401a810f0cda 0x1504234404d8056) (w 0x58c0a388c51dc6 0x18a043c1bb034e 0x3c30d810d0376 0x18e205805d062e)) (q (w 0x1924031808709cd 0x43c72f83090d0e 0x13401584d1006a 0x114c11b8dac80c7) (w 0x1fc01e81671c5a 0x51c41684d900aa 0x186c08680ed1326 0x102c02e8317001e))) (q (q (w 0x18c026810f0056 0xaa01ec0ad081a 0xf601e804d9b76 0x1ca01fc5d1007d) (w 0x1562e8806b178e 0x10432480e70a9d 0x1cc5f78bd901ea 0x30c425886f0a92)) (q (w 0x1542a581430386 0xd433685d1007e 0x6ec0d3840b021e 0x1034268803d0056) (w 0x13dc02785c68057 0x13401540358596 0x13cc235402b9bfa 0x134c6368b10807b)))) (q (q (q (w 0x1e0424685610ace 0x18cc2974041807a 0xac00b404d89e6 0x25ec74989c0802f) (w 0x1062d880408057 0x43a031c07104d5 0x92c087407184fe 0x21e15a841c80ff)) (q (w 0x326a044c2d1021d 0xad41b940a3856a 0x2c615a88ee815b 0x314a059c2b51481) (w 0xad469c40b5856a 0x2ee6db810e8173 0x43a05ec2b51bdd 0xad46de40bf9d2a))) (q (q (w 0x316736810e8187 0x43a063c4b3021d 0x22b408740c99bca 0x3365bc810e8197) (w 0x2c32067cd99021d 0xa9c08740d3856a 0x36615a868a81af 0x3da06dc5a1021d)) (q (w 0xa1c08740dd856a 0x38e15a863481bf 0x43a072c1e3021d 0xad402240e79dca) (w 0xfe15a803e808b 0x43a045c08b021d 0x3c30d407980f2 0x3be30a807281db))))) (q (q (q (q (w 0xbe308802f0dd1 0x2d405c81930921 0x5c0008aa281e3 0x2b8c0f780ec81eb) (w 0x22a41ec88971232 0x41e00b8d5a81ef 0x3d64848f2701e9 0xc7a085c67d015d)) (q (w 0x282477e410f870e 0x295459e41118886 0x202452641139426 0x1baa08aca090f06) (w 0x3a2055c0ab01de 0x16ac077c3d10d8e 0x9e464b83bb15ae 0x90c03941179632))) (q (q (w 0x3d8c64b41199666 0x1b24710411d9632 0x2ccc37580730c2e 0x1b243cb41218dd2) (w 0x2ccc37580730c2e 0xdfc09086690dd2 0x3c54023810d1b5e 0x32fc551811d0232)) (q (w 0x2ec07a80171ec2 0xb842ea8bc706ba 0x32fa05dc0170122 0x45459e4119802e) (w 0x2a8c60e833b1e2a 0x3d8418b81191e26 0x175405d826301ea 0x2ee00b809105c2)))) (q (q (q (w 0x10a208ec3d101d1 0xb5c56b85ab01de 0x45c5048c970f06 0x40c6d740ef9632) (w 0x3c9c05d4117870e 0x6413d80a08177 0x27c200cc191013a 0x1e9a050c42714c2)) (q (w 0x17c411f84e307be 0x1e0c0c187a91c82 0x486086842704d2 0x30443238f630d0d) (w 0x323c25b8972824f 0x56c107873d0242 0x109c13480a10f06 0x43409380ab06fe))) (q (q (w 0x3c9c5518019008e 0x64478a83d90aa2 0x3d405d835d05c2 0x667b08017197e) (w 0x23d460883470125 0xdbc02580a71ec6 0xfc2049c09d09e2 0x3dec4258e4700a6)) (q (w 0x24c023806306c2 0x64478a83d90032 0x5c65f8f1306ba 0x2ec7938aa31ec2) (w 0x15aa00cc0f505c2 0x36ac50a83d10e7a 0xd741248645008e 0x2e7c1af81ac80a7))))))) (q (q (q (q (q (q (w 0xd8c1de87850e7e 0x3c5419d83d9022a 0x6460e816300a6 0x3c4c65f8f611546) (w 0xb8405d8f27002e 0x5c793809101ea 0x2ccc1b840199212 0x14e2ea831701de)) (q (w 0x18e036866900dd 0x2a8c036c10d1319 0x1be302806303d6 0x3c540298047022e) (w 0x4647b0831701de 0x6417080f506ba 0x192029c9090baa 0x18fc2eb40658b5a))) (q (q (w 0x12c2b6815505ae 0x19400b85c106e2 0x1bc1c380a08097 0x7e40b5406f87b2) (w 0x1e0c4b988790e7a 0xd7421381210382 0x2441bf80aa8123 0x49c037820f062a)) (q (w 0x3c541ec85510b92 0x1be793884d00ca 0x1cfc1f8848500c5 0x44c5098163061a) (w 0x12c023806f183a 0x32fc4268f1507b2 0x1941ae80171e4e 0x3d4170801900a6)))) (q (q (q (w 0x646dd89091ec2 0x5c0098a808033 0x3da025cf270032 0x3602029c8a715fe) (w 0x56407381a50802 0x2b442b6804080c7 0x342c3c18ae30ede 0x2bfc0298e7f07b2)) (q (w 0x229c58e80631152 0x226418b888f06ba 0x22a43228b648083 0xc82031c53b1a16) (w 0x8dc13c84311822 0x60c5048a270776 0x101c3c180fb1e5a 0x21841eb88870246))) (q (q (w 0x2c7403180470082 0xc5c447835d114e 0x440a840419132 0x327c0bd401182b2) (w 0x4cc008805302de 0x288458580e50062 0x2c7444c8041001e 0x46447835d114e)) (q (w 0x5642d180e702a1 0x153425181108063 0x2b8457187830a0e 0x2bfc73f83d91a16) (w 0x329c41f80311152 0xc5c45386710c46 0x75c10e8e488063 0x7c0df87550eb6))))) (q (q (q (q (w 0x54c0c18a09144e 0x48c203878302ae 0xc443083d7110e 0x221445385e90c46) (w 0x223c0088dbb062e 0xd744538b1d111a 0x12c00b80190026 0x7e5a580119e4e)) (q (w 0xc600b8aad0021 0xafc353811d0775 0x28245688a270d26 0xc5c21d87830306) (w 0xc406185cd12f6 0x4400f866d1246 0xeec15f8a26803f 0x1e0c1ec81831412))) (q (q (w 0xd7400b805f12fa 0x25ec00883170cda 0x19b40188923003e 0x2544b6401f8022) (w 0x44018c66d1db6 0x36ec00b8019003e 0x3c9c5da4011803e 0x4400c80170026)) (q (w 0x15c0bb80d2803f 0x2d2a020c5d10066 0x4400f85d10186 0x11445da401f8032) (w 0x5c00c80130022 0x8ac19683768097 0xb2c30684f70162 0x3c9c2e8806b00aa)))) (q (q (q (w 0x14e00b8013176a 0x5c0098acd1769 0x8ac277832c80ab 0x180c35380b10906) (w 0x14ec1c48e830dbe 0x4c5da8041008e 0x17445ec835d002e 0xd9202fc0110032)) (q (w 0x1e2c3b9842b0576 0x2f64186805f1006 0x4c5da8f270ba2 0xe2400b80190022) (w 0x1a9c7498cf480bf 0x11c2e8805f1196 0x3c9c33680530082 0x4c5da835d003e))) (q (q (w 0xe2400b80190022 0x3c9c336805512da 0x12c00b8013176a 0x3c9c0b480190022) (w 0x4400b8013176a 0x13c2e0404b8032 0x1ac02982cb09ee 0x3c9c020804b000a)) (q (w 0x5c0098bb5003e 0x106008835d0032 0x27e41b283290dbd 0x12e3e687c70ee6) (w 0x2ed47938095117d 0x4402080170026 0x14c01a40138032 0x7c009800500d6)))))) (q (q (q (q (q (w 0x4402081bb001e 0x3562008c01906ba 0x17cc6394013802e 0x7e37486eb0d8a) (w 0x4e00b80131299 0xd655d80a911ed 0x33c064811f1536 0x5c0088019010e)) (q (w 0x43c7c8404186ba 0x58454d8163062e 0x64008811f1cca 0x3bdc0808844809f) (w 0x13a029c047002e 0x33c00c80110192 0x21c00980411502 0x47a020c35d002e))) (q (q (w 0x13e00c8011197a 0x4400b80970135 0x117c05b40558032 0x4fc5a1821911ea) (w 0x121c06f8b2902fe 0x21c02a864b0b2a 0xd7400b80110032 0x68c0b040558b9a)) (q (w 0x31c30887ef0dca 0x47c326807106a2 0x17e00c80111536 0x47c308864d06a1) (w 0x173402f803511ee 0x154023810d1f8a 0x6404380130082 0xd61ae80170022)))) (q (q (q (w 0x5840a0817d1b41 0x2dc22986eb0762 0x11c08680350c26 0x64043804100aa) (w 0xd61ae80170022 0x17e326865506a1 0x17c02786130dd5 0x4400c803506fe)) (q (w 0x2a0402080551f8a 0x2aec0218c98806b 0x3692021c6c7067a 0xf44273863107e2) (w 0x192c594870508aa 0x1b1c54d8043088a 0x3262021c0190022 0x1cc3628c290a22))) (q (q (w 0x1a9c56a404f867a 0x5846148d83062e 0x18ec02784a50952 0x64008864d00e2) (w 0x1b145ae40558b9a 0x32a47c8405f80e6 0x5840b18317021e 0x18e00880191cca)) (q (w 0x23d402a837f003d 0x64008804300c6 0x10e71a87d4803f 0x10a029ca9b00a5) (w 0x10e086843f0cbe 0xc5c021837f1979 0xd400f804700a6 0x4404380130082))))) (q (q (q (q (w 0x2f82029c35d002e 0x249c01484d90aa6 0xa418b80428053 0x11c08680c70f7a) (w 0x1c4326863b08fa 0x4c01a8041003e 0x10e1ae8017010e 0x319465885090d21)) (q (w 0x1ee43f887ad0fd6 0x249c014874b09b2 0xa3437788b31256 0xbe01786ea8053) (w 0xbc2528be110dd 0x197c0148317037a 0xdfc1c2838100f6 0x1c431d847d0086))) (q (q (w 0x4342e686d70c9a 0x10401a801f008e 0x4400c80870026 0x23a014c35d002e) (w 0x230c1ea83d30fd2 0x4b4050876d132a 0x188c0b083171c32 0x43437786d70bd2)) (q (w 0x94c1ae801f008e 0x6400880b708a6 0x7c1bf86ea803f 0x14c01488f50c26) (w 0x5c0088019010e 0xd4020801306ba 0x44476830f1502 0x17a009c4510032)))) (q (q (q (w 0x23b4009401f867a 0x21a009c0190022 0x73c6c04029812a 0x33c43f8a9b1b0a) (w 0xa201acf270192 0xd400c801706ba 0x4c00c8011002e 0xbc5f08eb8806b)) (q (w 0x2a6c0078fc5005a 0x1934038834c805b 0x2a6c03a8ca911ea 0x3c9c510887f1616) (w 0x4c00c8011002e 0x3e403b8d06805f 0xba020c6c71536 0xd7400b80350052))) (q (q (w 0x33a014c0130032 0x1045e186e30cc2 0x5c00980190022 0x2c2a017c029135a) (w 0x44228887f005a 0xbc00b80130032 0x3c9c0288898805b 0x264c26c86610cbe)) (q (w 0xc5c01785cd005a 0x188c0148929135a 0x44476801301da 0xf0c00a40138032) (w 0x184409b40158b76 0x1b1c55d86e50053 0x2c200acbc3002a 0x8a406786370052)))))))) (q (q (q (q (w 0x2cdc0094015802a 0x4dc54d82028053 0x4b2016c8f51576 0x39940b08f910206) (w 0x11c13285ff08a6 0x7c3758a991952 0xa41ae8013002a 0x7e00c80110c26)) (q (w 0x4c00f859f0b81 0x640088015005a 0x7e009801706ba 0x2612016c5c10025) (w 0x1fb479384d917fa 0x4945a58e6502c2 0x4dc30886e50d4e 0x11c016856d0b46))) (q (q (w 0x4c00a85cd009e 0xa41ae80190022 0x2d0a00ac01f02b2 0x7c00a859f17fe) (w 0x3346c540138026 0x6ec0078a2110fe 0x1134519886a802b 0x3445b7837f131a)) (q (w 0x2943748f3301f6 0x7e03980c50196 0xea46d0853d1f21 0x11c08686e906fe) (w 0x5845408317003e 0x1b2400a830f1dae 0x18041e1845300e6 0x3240448f630996)))) (w 0x196413c80bd1e4e 0x441ae80171be6 0xac0190026 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(1,9335174030110902853747),(2,1058472921126355058),(4,98967590600839),(6,98967590600843),(7,1761313),(8,136355213951031),(9,1139539910824190007),(10,39881606799420940013146883775542485047),(11,1581242),(12,129208052826167),(13,37361029557394780168056576227783341733437218488351),(14,8302021227051547344929),(16,9187564045425673191538),(17,6490997545790706143284233966829600),(18,136905372786802),(19,1121525515335147634),(21,871585959134110333777847369760),(24,8671010169315599441953),(25,1058472920454586482),(28,10551893424771143294983),(29,8486511185786644848673),(30,120410952900755),(31,72846451641938078321229871),(34,1121528813869482031),(35,14362787926),(36,131951194357894),(37,874053976508912225204654497830),(38,120960977658003),(43,1058472920454709362),(44,1010262439826583786834803482646),(45,9187519003931036016754),(46,12214255649),(48,131956025999456),(51,3624255521),(52,76171514199764863850594419),(53,71032915284526946693070962),(54,309511306134885213076501815325),(56,129204227498030),(57,14228750536),(60,41875732783973080378949131845891375136),(62,41875732783973081744683801421137469518),(63,127004801294382),(64,76171182131347190535766170),(65,86871082655759),(67,864793395251626031),(69,626472924403044510372339302446),(76,71032915243979706371031154),(79,623997043955520868795463336051),(80,215421214094086426220741001247),(81,9187564045425672339503),(82,1040451924875903126),(86,9187537022178640674863),(87,284745856294081232413839851546),(89,71032730754029767500193839),(90,8670987639222432776239),(92,8523413684433464639535),(94,8707921672960638025775),(95,9187537021624724111406),(96,9335137998015349604466),(98,1058470171943985198),(101,1040455773166034990),(106,136905372786805),(107,1121528813869998126),(108,86869069389854),(109,136905372786734),(110,76170370280931161561890847),(111,1062978719373680686),(112,589389831027239135962893374267281216110614),(113,71032952232041246001872943),(116,1139544862318485692),(117,71032915135853724371771415),(120,39050758172415139412622378898407079983),(121,105558351028255),(126,131956496031856),(131,131956429242432),(133,284760363588388554500152229914),(141,9187564043222757023858),(143,1121523312889266344),(156,9335169526510470668403),(158,123707273224246),(172,139104395567159),(174,14942272545964605792262),(176,16107651130),(178,175867882701268329260168844433468435525355813688705056),(184,139104396050479),(193,3383607),(196,1121528814138876109),(198,710615365687965782955581202463),(202,940931148534666677368243314720),(204,15053047625036465766440),(210,9335137998015349358749),(219,864779099989737505),(232,9335137998015349612658),(265,91819019944070),(266,94018043199622),(268,124804368777350),(274,95117554827398),(282,194620672491619),(301,29233222134314316329594321042099601097795785900042),(307,9150643533480057020530),(315,8892371075658583056529),(322,475416730533405106881914126350),(332,9335174026812368273522),(336,1121531011081502901),(341,136905372786861),(344,12482723887),(380,9298280541963484373107),(383,8670960626972396986483),(386,11806461178467179749408),(391,16107962464),(396,475406757412059753390685814815),(401,102816485367922),(405,76171514199764864320847987),(406,837769598330101906),(407,2398324453952106733582),(408,14942074387581001416719),(411,71946777681972486200700469567958466566),(415,594258977182804472331392925718),(425,118207701319704),(429,1135039062123225181),(432,963870386419859479),(445,16912449583),(460,9187564043223428407410),(464,136905372393641),(481,127008761258150),(486,1117015867252736089),(496,1135043453391888462),(513,18611220422133433212678941164939051042),(529,8671010163816297185394),(542,37783174906860529969782809),(552,1966239),(562,98968060395688),(577,1099007517198532722),(615,1134992873239355453),(637,986399382491603098),(665,11437499269896189689875),(728,127008022667399),(744,129208120270962),(792,4868318102952823195200553453092895),(800,9187564043223227007144),(807,1058458625931321514),(811,10670948406),(812,1135039063399170220),(813,1966314),(850,124258908258418),(871,15101288605),(883,123705326968925),(886,2398324453952576544793),(911,3449143),(922,3547417),(926,3383583),(930,3547423),(953,3547447),(965,3547457),(967,9187564045425672847533),(989,136905372827879),(1012,3416435),(1036,9298280541963484291187),(1039,131956429242426),(1074,9298240006267967611082),(1087,1008911880251703329),(1101,10603585566),(1119,15033172015),(1133,76171182131347190468673708),(1140,1116998272918601785),(1146,124806650757288),(1156,1884207),(1220,138554572243041),(1223,819741997224288271),(1227,10551803340134145040398),(1243,1116998272919207993),(1253,1917158),(1255,1135044010866090099),(1274,10551947470165694996502),(1276,3449209),(1278,72846488039983529633185824),(1284,3383611),(1286,9187564045425672822929),(1318,940931153109499728499986358304),(1321,1085496717980688557),(1340,3416445),(1344,16107421726),(1346,16107700288),(1352,1062978720179241074),(1362,15704768542),(1366,12885426223),(1383,284755830743754298146871984154),(1384,3383667),(1385,1445719259778662482),(1392,37783211994006760236449824),(1393,37783211921949166198521888),(1394,8670987648570161209459),(1401,1855518784631537696),(1413,1008911880251736097),(1416,129207784136843),(1432,105557411676206),(1436,1531950),(1438,94905288935630121780789279),(1445,1966127),(1452,1017933926604423282),(1462,11806479192865420607517),(1466,9187537018878160076914),(1467,136905372786864),(1477,15906644173),(1478,9335137998015349203089),(1481,26599578134303431016497166),(1496,1139547610493149365),(1498,1058472916629209118),(1505,136904701657257),(1507,1085496717980950733),(1512,8671014676764995158130),(1516,124259109585010),(1519,9298276030116244635762),(1539,123617277192009961460531234),(1551,616566985867709920896671506464),(1565,215421213946507966182341214239),(1569,130306826453197),(1571,136905372786872),(1607,10551929453568162258958),(1610,9187577556224219463794),(1619,15100780697),(1620,136904701190297),(1655,122105197422654854925770786),(1659,15436529718),(1661,16107618358),(1666,120960977551507),(1677,10551947455322220896270),(1680,1134992874514653262),(1704,1121528813870399654),(1706,129207784546474),(1709,131956429291584),(1710,1080987068756779072),(1723,864777994169081871),(1729,792352958149339777467081490464),(1735,1058473471284396146),(1745,12214255663),(1757,1843233),(1771,990912328639144093),(1803,1040418382992457758),(1808,98967590600782),(1824,11437373169657520111647),(1825,1017931725836279922),(1835,1916975),(1838,105563720744993),(1842,16107913306),(1852,1666447868389384290),(1862,1116992768381034553),(1865,1135026959375114318),(1867,66797763742179984220291104),(1871,8338910223695174844530),(1899,16913399932),(1901,1008911880251097121),(1926,10469908508),(1939,1302574),(1945,9298240006262598221958),(1964,74962293205176722878677106),(1965,1499182),(1992,16107372568),(2007,963870379506655255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1a40268b110425 0x17ec195803705f2 0x4400a860b1aa2 0x85200ac0190026) (w 0x341458880b30196 0x3554572808110ca 0x6400a8bc7090e 0x16c410c40158026)) (q (w 0x1844150401f807a 0x32a437586e911ea 0x10f40508f9106fe 0x2a0418b83d9039e) (w 0xc3c76b8161150a 0x27c02380171e4e 0x640088013002a 0x1582014cb4b06ba))) (q (q (w 0x1eec317881905f2 0x4c0088029005b 0x3e42014c0150032 0x2a14540843d003e) (w 0x5c7938ed702c2 0xcfa00fc0130032 0xbe086806d1e1a 0x3b5c0b08a81062e)) (q (w 0xbfc2cb8f271616 0x5c06f801f008e 0xa400a801306ba 0xc5c1ec8ace803f) (w 0x53476b8161150a 0x310c25584d30ace 0x17340098017003e 0x2d2c0148487002a)))) (q (q (q (w 0x6400880290312 0x18c40b1810a802b 0x2a14540835b0632 0x5c732830f1dae) (w 0x7e7938013103e 0x2a02014c0171509 0x3c9c014830f039e 0xd65a58015003e)) (q (w 0xde00c801101b6 0x311c65483a90c81 0x10e40c852e8083 0x13601b801306f5) (w 0x19b44b68e93183d 0x5c0268aad0562 0x5400980110032 0xdc0188037006a))) (q (q (w 0x27a00ac019002e 0x894062848d0c9e 0x10f47c8803d0b62 0x356c0388f271502) (w 0x5440f89891696 0x5c00c80110026 0x16433a86f88063 0x38400d87b11026)) (q (w 0x43432f896f1176 0xc5c1ec80a10702 0x25dc20181648037 0xe1400d88d1137a) (w 0xc5c31180a10702 0x3c9c540401b87b2 0x11c146801b006b 0xc3c4c4835d0062))))) (q (q (q (q (w 0x542f4881f1ab6 0x2d2c00b80190026 0x6c5a5801e8037 0x5400c80110556) (w 0x2d2c0e780348037 0xaac00d8107061e 0x5600a80190022 0x31406f8b8b013d)) (q (w 0xd4c01e85b10092 0xbc023401b8b6a 0x3b5c540843d0036 0xd740b083170d9e) (w 0x5400980110032 0x1b9c414401b8052 0x1e0c40482eb149a 0x197c7c88a09015e))) (q (q (w 0x18c421e8b3d02c6 0x399476b8a8107b2 0x540098161062e 0x21c00d80290022) (w 0x6e228835d002e 0x182c00989cf0b81 0x5400d80110032 0x4c6dd80148027)) (q (w 0x182c4e785c68027 0x1bac1bf8ae0802b 0x1cc54886110c7e 0x47c353848700e2) (w 0x17440138c9516ea 0x1ac76b83d9017e 0x4414c81611ab6 0x5c1ae80190026)))) (q (q (q (w 0x3b5c0c689f48037 0x356c00d80611cca 0xd740088299002e 0x188c70b816101d6) (w 0x3c9c5a580190026 0x654542401b9696 0x29e43c18ed702c2 0x390407e876d0306)) (q (w 0x3c9c1bf8f331c2e 0x2b4375823700fe 0x121c03986110786 0x11c5e18b75091a) (w 0x3254035805b0d4e 0x188c00b801b000a 0x6400885d10532 0x2f200dc01306ba))) (q (q (w 0x357476d401f8cb2 0xc3a013c01b002e 0x188c70b8027039e 0x3c9c00d80190026) (w 0x14793801c804f 0x6c0dd8017004e 0x20200ec0190026 0x7a013c48d02f2)) (q (w 0x1cc30880e30452 0x1ac01380b5090e 0x236a00fc5d10532 0x13e4196844b045e) (w 0x9e2e880991d3e 0x9c003800b01e1 0x7c04340078ba2 0x6c007801d000e)))))) (q (q (q (q (q (w 0x640088299002e 0x4c012801306ba 0x196c003c0190022 0x5c0008aa48017) (w 0x395a007cf27000e 0x272a007c00f000e 0x301c0cc4011800e 0x4406d800e8027)) (q (w 0x1e0038e570016 0x40038f5b1115 0x1c033400b802e 0x3d6c0038cfa801f) (w 0x19b400540119696 0x600b80011126 0x2e00380171661 0x24247ad800719ed))) (q (q (w 0x1c7ad89008033 0x5c7ad808a8037 0x1e200ec011000e 0x6c005801d1eb6) (w 0x2ab2005c011000e 0x400c800b002e 0x4430581708037 0x7600080190016)) (q (w 0x348403e802d0655 0x241c4b6897d183e 0x7472b80dd0cda 0x5c00582b10036) (w 0x4400c8001000e 0x2ddc06b80108037 0x4400d80450022 0x2bca00dc0190002)))) (q (q (q (w 0x265c623873d06fe 0x4f44c7886707ae 0x1c00b89031202 0x190200ec00b0022) (w 0x2ec41d087bb0ca6 0xbe42e0401f8c16 0x4400d801d003e 0x401280010032)) (q (w 0x2a00dc0110032 0x224c00080190cda 0x2424007800b8036 0x21fc1d18c46801f) (w 0x1c005805d002e 0x540008011001e 0x400581bb0006 0x6da001c011001e))) (q (q (w 0x1902007c1bb002e 0xec1cc811b04ee 0xc2e48edb10fe 0x2c0dd805d001e) (w 0x4400380170002 0x195a001cf270003 0x400380030cda 0x2001c3b70003)) (q (w 0xc8c00040078812 0x3e1f780008017 0x2008c2810001 0xfd400040158512) (w 0x662088000802f 0x200dcb390001 0xf2c000401d882a 0x966eb8000803f))))) (q (q (q (q (w 0x2013ca530001 0xc19b40019c86 0xc01c88e88007 0xe08687731c82) (w 0x1b7436f84710025 0xe243c187f9060a 0xa6484801a8027 0x191407486a713f9)) (q (w 0xbe0828532805b 0xe1c19782bb06d1 0x974215403181fe 0x4e3548012806b) (w 0x6a01bce570035 0x1e0c01140399136 0xee0d8866d0e7a 0x69201ec1390149))) (q (q (w 0x1cf468d886f002e 0x1c011896b0f06 0x434023803d0cda 0x6c003803b01f6) (w 0x5e01b80390052 0xb40078b8d1c41 0x35dc041897b11d2 0x1c00d8017011a)) (q (w 0xdc0ac80390052 0xa401b86450f76 0x6a007c01b1696 0x368c00d40179696) (w 0x360a007c00f0047 0x44324878f0552 0x212c375804106fe 0x1cf438f87830062)))) (q (q (q (w 0x46336860b0e82 0x440d880fb0085 0x2db443740118036 0x2064623802506fe) (w 0x1a42012c97d05f2 0x944b584d901aa 0x1cf43f487830cda 0xcac64785cd0e7e)) (q (w 0x1c5568011008e 0x1c55640118036 0xb6c00940258036 0x107c0d882850e7a) (w 0x1b72016c8bb12de 0x27e43c18013006a 0x3a5a009c7410e7a 0x121c27d8567099e))) (q (q (w 0xc64be80a5088a 0x33bc2698ad30855 0x15cc57183e30a5e 0x1f44653823512da) (w 0x25ac68d815d10de 0x188c2f4801b0062 0xf844be88bb12de 0x4c7d781af029a)) (q (w 0x3ec07f81091096 0x3a341f0897b005a 0x19b44b788bb12fa 0x17a400d8011004a) (w 0x5c338800f0052 0x102008c01b1136 0xaf4376884b141a 0x1c49e8b4b0586))))))) (q (q (q (q (q (w 0x6c04680830052 0x8d473c40138022 0xcc407d87d10a5e 0x60c568802f06d2) (w 0x24f4474842b0f06 0x22ec31185e9000e 0x23a461d402d811a 0xb40238007127a)) (q (w 0x4c1f082c3057a 0x440078029011a 0xdc00d889b0036 0x6a007c0190046) (w 0x19b40794011955a 0x3c00d8025083e 0x4a2007c01d0072 0x4e2e880570002))) (q (q (w 0x1d14001898f0361 0x8dc22985250f62 0x17445da84230172 0xe023800f0036) (w 0x302009c0330025 0x5c484800f03a2 0x28c00b40238036 0x2f42012c00f0036)) (q (w 0x99c22380090c1e 0x262e8802717be 0x25bc45d825b1095 0x2343c587450e6a) (w 0x148c5c987b1010a 0x2d2c008800909a6 0x944db83cd0006 0x2ed4011801b10fe)))) (q (q (q (w 0x3c0098361008e 0x2f640058464804b 0xfc5e880730c1e 0x1400b8027178e) (w 0x6c2e88013004a 0x6400d8909001e 0x1c00e801b1cae 0x2d6400f8bd88017)) (q (w 0x2f1c01f80728027 0x3c2e880130036 0xa400c8013802e 0x2e4c2698008803f) (w 0x11c0078bb50006 0x242400780208007 0x2600d801f002e 0x25b44be8e930de5))) (q (q (w 0xdac3b68a790cda 0x18fc3078d8f046e 0x2a44353800d061a 0x5424182670d4a) (w 0x3ec05c8f590a52 0x6c02b80330002 0x600785d1004e 0xac00182c30095)) (q (w 0x25b4474897b0a76 0x4023810d0cda 0x8c00b801f0036 0x368c00785d10012) (w 0x6401c80290036 0xe00980288003 0x3c00180050051 0x6a000c0190002))))) (q (w 0x400881cf117e 0xe007801b01b2 0x39740018ca70015 0x1c00e80370002) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h95 h97 h103 h108
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,Z822,Z1545,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z309,Z3959,Z309,Z309⟩,Z1058,Z1866,(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z519,Z4034,Z519,Z519⟩,Z1224,(R u34 Z2119 34),Z3223⟩,⟨⟨Z667,Z4115,Z667,Z667⟩,Z1395,Z2344,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3901,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 (R Z900 u2 2) 18),Z1617,Z2699⟩,⟨⟨Z353,Z3976,Z353,Z353⟩,(R u82 Z1103 82),(R u40 (R u34 Z1918 34) 40),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z551,Z4051,Z551,Z551⟩,Z1265,(R (R Z2191 u47 47) u59 59),Z3337⟩,⟨⟨Z721,Z4131,Z721,Z721⟩,Z1429,Z2370,Z3690⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3922,(R Z190 u66 66),(R Z190 u66 66)⟩,Z940,(R u34 Z1720 34),Z2773⟩,⟨⟨(R u1 Z411 1),Z3996,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u55 Z1145 55),(R u40 Z2014 40),Z2998⟩,⟨⟨Z612,Z4069,Z612,Z612⟩,(R u18 Z1303 18),Z2233,Z3463⟩,⟨⟨Z780,Z4148,Z780,Z780⟩,(R (R Z1473 u31 31) u61 61),(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3756⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3940,(R u65 Z237 65),(R u65 Z237 65)⟩,Z995,(R (R Z1794 u97 97) u103 103),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u65 Z450 65),Z4017,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1192,Z2088,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z633,Z4093,Z633,Z633⟩,Z1355,(R (R Z2323 u111 111) u125 125),Z3546⟩,⟨⟨Z796,Z4164,Z796,Z796⟩,Z1512,(R u98 (R u82 Z2577 82) 98),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,Z830,(R u127 (R u95 Z1583 95) 127),Z2670⟩,⟨⟨Z317,Z3963,Z317,Z317⟩,Z1069,Z1887,(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z529,Z4039,Z529,Z529⟩,Z1228,(R u34 Z2131 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z694,Z4119,Z694,Z694⟩,Z1401,Z2356,Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3906 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z906 82),(R (R Z1630 u31 31) u64 64),Z2710⟩,⟨⟨Z382,Z3980,Z382,Z382⟩,(R u82 Z1114 82),(R u98 Z1938 98),Z2966⟩,⟨⟨Z559,Z4056,Z559,Z559⟩,Z1277,Z2211,Z3385⟩,⟨⟨Z725,Z4135,Z725,Z725⟩,Z1436,Z2376,Z3716⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3926,(R u1 Z205 1),(R u1 Z205 1)⟩,Z961,(R u98 Z1737 98),Z2783⟩,⟨⟨(R u1 Z421 1),Z4000,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u95 Z1157 95),(R u40 Z2020 40),Z3007⟩,⟨⟨(R Z616 u108 108),Z4073,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u82 Z1319 82),Z2241,Z3489⟩,⟨⟨Z784,Z4152,Z784,Z784⟩,(R u95 Z1484 95),(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3762⟩⟩,⟨⟨⟨Z247,Z3945,Z247,Z247⟩,(R u82 Z1000 82),(R u34 Z1802 34),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z472,(R Z4022 u103 103),Z472,Z472⟩,Z1200,Z2094,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z646,(R Z4103 u103 103),Z646,Z646⟩,(R (R Z1366 u31 31) u59 59),(R Z2327 u125 125),Z3560⟩,⟨Z808,Z1516,Z2594,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3878,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R u1 Z840 1) 18),(R u127 (R u95 Z1592 95) 127),Z2681⟩,⟨⟨Z328,Z3967,Z328,Z328⟩,(R u18 Z1081 18),(R (R Z1900 u97 97) u103 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z536,Z4043,Z536,Z536⟩,Z1239,(R u98 Z2148 98),Z3319⟩,⟨⟨Z704,Z4123,Z704,Z704⟩,Z1407,Z2361,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3912,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z912 82),(R u95 Z1640 95),Z2736⟩,⟨⟨Z400,Z3984,Z400,Z400⟩,(R u82 Z1121 82),(R Z1955 u104 104),Z2978⟩,⟨⟨Z588,Z4060,Z588,Z588⟩,Z1286,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3432⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4139,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,Z1440,Z2380,Z3724⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3931,(R u1 Z213 1),(R u1 Z213 1)⟩,Z967,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2793⟩,⟨⟨(R u65 Z434 65),Z4009,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u95 Z1166 95),(R u40 Z2034 40),Z3015⟩,⟨⟨Z622,Z4077,Z622,Z622⟩,(R u82 Z1328 82),Z2276,Z3496⟩,⟨⟨Z788,Z4156,Z788,Z788⟩,Z1500,Z2525,Z3773⟩⟩,⟨⟨⟨Z288,Z3950,Z288,Z288⟩,(R u82 Z1010 82),(R u34 Z1813 34),Z2859⟩,⟨⟨Z489,Z4026,Z489,Z489⟩,Z1212,Z2102,Z3196⟩,⟨⟨Z652,(R Z4107 u103 103),Z652,Z652⟩,Z1370,Z2331,Z3578⟩,⟨Z814,Z1534,(R u55 Z2613 55),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3896,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R u65 Z866 65) 82),(R u127 (R u95 Z1598 95) 127),Z2692⟩,⟨⟨Z334,Z3972,Z334,Z334⟩,(R u18 Z1088 18),(R u34 Z1910 34),Z2946⟩,⟨⟨Z544,Z4047,Z544,Z544⟩,Z1251,(R u98 Z2161 98),Z3325⟩,⟨⟨Z716,Z4127,Z716,Z716⟩,Z1424,Z2365,Z3641⟩⟩,⟨⟨⟨Z172,Z3916,Z172,Z172⟩,Z922,(R u34 (R u1 Z1663 1) 34),(R Z2749 u119 119)⟩,⟨⟨(R Z404 u104 104),Z3988,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u55 Z1133 55),(R u55 Z1970 55),Z2992⟩,⟨⟨Z596,Z4064,Z596,Z596⟩,(R u18 Z1293 18),Z2228,Z3452⟩,⟨⟨(R Z772 u111 111),Z4143,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1464,Z2448,Z3737⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3936,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z981 18),Z1780,Z2805⟩,⟨⟨(R u65 Z443 65),Z4013,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1184,Z2076,Z3087⟩,⟨⟨Z628,Z4083,Z628,Z628⟩,(R u82 Z1334 82),(R (R Z2302 u47 47) u61 61),Z3521⟩,⟨⟨Z792,Z4160,Z792,Z792⟩,Z1504,(R u34 (R u18 Z2551 18) 34),Z3795⟩⟩,⟨⟨⟨Z300,Z3955,Z300,Z300⟩,Z1023,(R u98 Z1841 98),(R u55 (R u40 Z2865 40) 55)⟩,⟨⟨(R Z510 u66 66),Z4030,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1217,(R Z2112 u97 97),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z659,(R Z4111 u103 103),Z659,Z659⟩,Z1381,Z2339,Z3593⟩,⟨Z818,Z1539,Z2636,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3864,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z823,Z1546,Z2647⟩,⟨⟨Z310,Z3960,Z310,Z310⟩,Z1059,Z1867,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z522,Z4035,Z522,Z522⟩,Z1225,(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z668,Z4116,Z668,Z668⟩,Z1398,Z2345,Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3902,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z901 82),(R Z1627 u31 31),Z2700⟩,⟨⟨Z354,Z3977,Z354,Z354⟩,(R u82 Z1107 82),(R u34 Z1922 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z554,(R Z4053 u103 103),Z554,Z554⟩,Z1268,(R (R Z2193 u47 47) u59 59),Z3339⟩,⟨⟨Z722,Z4132,Z722,Z722⟩,Z1430,Z2371,Z3697⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3923,(R Z191 u66 66),(R Z191 u66 66)⟩,Z950,(R u34 (R Z1729 u2 2) 34),Z2776⟩,⟨⟨(R u1 Z414 1),Z3997,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u55 Z1148 55),(R u40 Z2016 40),Z3001⟩,⟨⟨(R Z613 u108 108),Z4070,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u18 Z1305 18),Z2235,Z3465⟩,⟨⟨Z781,Z4149,Z781,Z781⟩,(R u95 Z1475 95),(R (R (R Z2483 u104 104) u108 108) u111 111),Z3758⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3942,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z997 82),(R (R Z1795 u97 97) u103 103),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u65 Z452 65),Z4018,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1196,Z2089,Z3112⟩,⟨⟨Z634,Z4095,Z634,Z634⟩,(R Z1362 u31 31),(R Z2324 u111 111),Z3547⟩,⟨⟨Z797,Z4165,Z797,Z797⟩,Z1513,(R u98 (R u82 Z2583 82) 98),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z833 1) 18),(R u127 (R u95 Z1586 95) 127),Z2678⟩,⟨⟨Z318,Z3964,Z318,Z318⟩,Z1070,Z1888,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z530,Z4040,Z530,Z530⟩,Z1229,(R u34 Z2132 34),(R Z3229 u128 128)⟩,⟨⟨Z695,Z4120,Z695,Z695⟩,Z1403,Z2357,Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3907,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z907 82),(R (R Z1631 u31 31) u64 64),(R u55 Z2713 55)⟩,⟨⟨Z385,Z3981,Z385,Z385⟩,(R u82 Z1115 82),(R u98 Z1948 98),Z2968⟩,⟨⟨Z564,Z4057,Z564,Z564⟩,Z1280,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3412⟩,⟨⟨Z735,Z4136,Z735,Z735⟩,Z1437,Z2377,Z3718⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3928 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,Z962,(R u98 Z1739 98),Z2787⟩,⟨⟨(R u1 Z423 1),Z4006,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u95 Z1160 95),(R u40 Z2021 40),Z3010⟩,⟨⟨(R Z617 u108 108),Z4074,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u82 Z1322 82),Z2242,Z3491⟩,⟨⟨Z785,Z4153,Z785,Z785⟩,(R u95 Z1485 95),(R (R (R Z2487 u104 104) u108 108) u128 128),Z3763⟩⟩,⟨⟨⟨Z275,Z3946,Z275,Z275⟩,(R u82 Z1007 82),(R u40 (R u34 Z1810 34) 40),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R Z483 u2 2),Z4023,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1202,Z2096,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z648,(R Z4104 u103 103),Z648,Z648⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3572⟩,⟨Z810,Z1525,(R u55 Z2595 55),Z3837⟩⟩⟩,⟨⟨⟨⟨Z88,Z3879,Z88,Z88⟩,(R u82 (R u65 Z859 65) 82),(R u127 (R u95 Z1594 95) 127),Z2682⟩,⟨⟨Z329,(R Z3969 u103 103),Z329,Z329⟩,(R u18 Z1082 18),(R (R Z1901 u97 97) u103 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z539,Z4044,Z539,Z539⟩,Z1242,(R u98 Z2151 98),Z3321⟩,⟨⟨Z705,Z4124,Z705,Z705⟩,Z1412,Z2362,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3913,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z914 82),Z1643,Z2745⟩,⟨⟨(R Z401 u104 104),Z3985,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1126,(R u55 (R u40 Z1961 40) 55),Z2989⟩,⟨⟨Z590,Z4061,Z590,Z590⟩,Z1287,(R (R Z2222 u111 111) u123 123),Z3437⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4140,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1441,Z2381,Z3730⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3933,(R u65 Z221 65),(R u65 Z221 65)⟩,Z970,Z1746,Z2794⟩,⟨⟨(R u65 Z437 65),Z4010,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u95 Z1169 95),Z2064,Z3016⟩,⟨⟨Z624,Z4078,Z624,Z624⟩,(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3498⟩,⟨⟨Z789,Z4157,Z789,Z789⟩,Z1501,(R Z2537 u97 97),Z3774⟩⟩,⟨⟨⟨Z293,Z3951,Z293,Z293⟩,(R u82 Z1011 82),(R u34 Z1815 34),(R u55 Z2860 55)⟩,⟨⟨Z497,Z4027,Z497,Z497⟩,Z1214,Z2103,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z653,(R Z4108 u103 103),Z653,Z653⟩,(R u95 Z1372 95),Z2332,Z3579⟩,⟨Z815,Z1535,Z2623,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3897,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z886 18),(R u127 (R u95 Z1599 95) 127),Z2693⟩,⟨⟨(R Z350 u103 103),Z3973,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u18 Z1089 18),(R u34 Z1911 34),Z2947⟩,⟨⟨Z545,Z4048,Z545,Z545⟩,Z1256,(R u98 Z2163 98),Z3327⟩,⟨⟨Z718,Z4128,Z718,Z718⟩,Z1426,Z2367,Z3642⟩⟩,⟨⟨⟨Z176,Z3917,Z176,Z176⟩,Z926,(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z405 u104 104),(R Z3993 u103 103),(R Z405 u104 104),(R Z405 u104 104)⟩,(R u55 Z1136 55),(R u55 Z1974 55),Z2994⟩,⟨⟨Z597,Z4065,Z597,Z597⟩,(R u18 Z1297 18),Z2229,Z3456⟩,⟨⟨Z777,Z4144,Z777,Z777⟩,(R (R Z1469 u31 31) u61 61),(R u40 Z2450 40),Z3739⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3937,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z982 18),Z1781,(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u65 Z446 65),Z4014,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1187,Z2080,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z630,Z4085,Z630,Z630⟩,Z1337,Z2307,Z3524⟩,⟨⟨Z793,Z4161,Z793,Z793⟩,Z1508,(R u34 (R u18 Z2557 18) 34),Z3799⟩⟩,⟨⟨⟨Z302,Z3956,Z302,Z302⟩,Z1038,(R (R Z1850 u104 104) u108 108),(R u55 Z2866 55)⟩,⟨⟨Z512,Z4031,Z512,Z512⟩,Z1218,(R Z2114 u97 97),Z3220⟩,⟨⟨Z663,(R Z4112 u103 103),Z663,Z663⟩,(R u95 Z1384 95),Z2341,Z3595⟩,⟨Z819,Z1540,(R (R Z2641 u119 119) u123 123),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,Z824,Z1547,Z2652⟩,⟨⟨Z314,Z3961,Z314,Z314⟩,Z1064,Z1875,(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z524,Z4036,Z524,Z524⟩,Z1226,(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z670,Z4117,Z670,Z670⟩,Z1399,Z2351,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3903,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z902 82),(R (R Z1628 u31 31) u64 64),(R u55 Z2703 55)⟩,⟨⟨(R u40 Z363 40),Z3978,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u82 Z1109 82),(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z556,Z4054,Z556,Z556⟩,Z1271,(R (R Z2195 u47 47) u59 59),Z3341⟩,⟨⟨Z723,Z4133,Z723,Z723⟩,Z1432,Z2374,Z3703⟩⟩,⟨⟨⟨Z194,Z3924,Z194,Z194⟩,Z952,(R u98 Z1735 98),Z2781⟩,⟨⟨(R u1 Z417 1),Z3998,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1150 u31 31),(R u40 Z2017 40),Z3003⟩,⟨⟨(R Z614 u108 108),Z4071,(R Z614 u108 108),(R Z614 u108 108)⟩,(R u18 Z1306 18),Z2236,Z3467⟩,⟨⟨Z782,Z4150,Z782,Z782⟩,Z1478,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3759⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3943,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z998 82),Z1799,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z455,Z4019,Z455,Z455⟩,Z1197,Z2091,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z643,Z4099,Z643,Z643⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3553⟩,⟨⟨Z805,Z4166,Z805,Z805⟩,Z1514,(R u98 (R u82 Z2586 82) 98),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z836 1) 18),(R u127 (R u95 Z1588 95) 127),Z2679⟩,⟨⟨Z320,Z3965,Z320,Z320⟩,Z1076,Z1898,Z2912⟩,⟨⟨Z531,Z4041,Z531,Z531⟩,Z1235,(R u34 Z2135 34),Z3317⟩,⟨⟨Z702,Z4121,Z702,Z702⟩,Z1404,Z2358,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3909,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z909 82),(R u95 Z1633 95),(R u55 Z2716 55)⟩,⟨⟨Z391,Z3982,Z391,Z391⟩,(R u82 Z1119 82),(R u98 Z1949 98),Z2969⟩,⟨⟨Z565,Z4058,Z565,Z565⟩,Z1282,(R (R Z2218 u108 108) u111 111),Z3417⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4137,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1438,Z2378,Z3719⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3929,(R u1 Z207 1),(R u1 Z207 1)⟩,Z963,(R u98 Z1740 98),Z2788⟩,⟨⟨(R u1 Z424 1),Z4007,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1161,(R u40 Z2029 40),Z3012⟩,⟨⟨Z618,Z4075,Z618,Z618⟩,(R u82 Z1323 82),Z2243,Z3493⟩,⟨⟨Z786,Z4154,Z786,Z786⟩,Z1490,Z2488,Z3764⟩⟩,⟨⟨⟨Z281,Z3947,Z281,Z281⟩,(R u82 Z1008 82),(R u40 (R u34 Z1811 34) 40),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨(R Z484 u2 2),Z4024,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1205,Z2097,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z650,(R Z4105 u103 103),Z650,Z650⟩,(R u95 Z1368 95),Z2329,Z3574⟩,⟨Z812,Z1532,(R u55 Z2601 55),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z862 65) 82),(R u127 (R u95 Z1595 95) 127),Z2690⟩,⟨⟨Z331,Z3970,Z331,Z331⟩,(R u18 Z1083 18),Z1905,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z542,Z4045,Z542,Z542⟩,Z1247,(R u98 Z2152 98),Z3323⟩,⟨⟨Z714,Z4125,Z714,Z714⟩,Z1413,Z2363,Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3914,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R Z916 u66 66) 82),Z1644,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R Z402 u104 104),Z3986,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1129,(R u55 (R u40 Z1964 40) 55),Z2990⟩,⟨⟨Z593,Z4062,Z593,Z593⟩,Z1288,Z2224,Z3439⟩,⟨⟨(R u95 Z756 95),Z4141,(R u95 Z756 95),(R u95 Z756 95)⟩,Z1442,Z2435,Z3733⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3934,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z971 18),Z1763,Z2795⟩,⟨⟨(R u65 Z440 65),Z4011,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1178 u119 119),Z2067,Z3017⟩,⟨⟨Z625,(R Z4079 u103 103),Z625,Z625⟩,(R u82 Z1331 82),(R (R Z2299 u47 47) u61 61),Z3505⟩,⟨⟨Z790,Z4158,Z790,Z790⟩,Z1502,(R Z2538 u97 97),Z3793⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3952,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1012 82),(R u98 Z1828 98),(R u55 (R u40 Z2862 40) 55)⟩,⟨⟨Z498,Z4028,Z498,Z498⟩,Z1215,Z2106,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z654,(R Z4109 u103 103),Z654,Z654⟩,(R u95 Z1378 95),Z2333,Z3589⟩,⟨Z816,Z1536,Z2624,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3899,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z890 18),(R u95 Z1600 95),Z2696⟩,⟨⟨(R Z351 u103 103),Z3974,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u18 Z1094 18),(R u40 (R u34 Z1916 34) 40),Z2948⟩,⟨⟨Z547,Z4049,Z547,Z547⟩,Z1259,(R Z2166 u108 108),Z3328⟩,⟨⟨Z719,Z4129,Z719,Z719⟩,Z1427,Z2368,Z3644⟩⟩,⟨⟨⟨Z184,Z3918,Z184,Z184⟩,Z934,(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z406,(R Z3994 u103 103),Z406,Z406⟩,(R u55 Z1139 55),(R u55 Z1977 55),Z2995⟩,⟨⟨Z599,(R Z4067 u103 103),Z599,Z599⟩,(R u18 Z1299 18),Z2230,Z3460⟩,⟨⟨Z778,Z4145,Z778,Z778⟩,(R (R Z1470 u31 31) u61 61),(R u40 Z2453 40),Z3741⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3938,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z983 18),Z1782,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u65 Z447 65),Z4015,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1190,Z2083,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z631,Z4087,Z631,Z631⟩,Z1341,Z2309,Z3525⟩,⟨⟨Z794,Z4162,Z794,Z794⟩,Z1509,(R u34 (R u18 Z2560 18) 34),Z3800⟩⟩,⟨⟨⟨Z305,Z3957,Z305,Z305⟩,Z1046,Z1852,(R u55 (R u40 Z2869 40) 55)⟩,⟨⟨Z513,Z4032,Z513,Z513⟩,Z1222,(R Z2115 u97 97),Z3221⟩,⟨⟨Z664,(R Z4113 u103 103),Z664,Z664⟩,(R Z1391 u123 123),Z2342,Z3596⟩,⟨Z820,Z1541,(R (R Z2642 u119 119) u123 123),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,Z826,Z1548,Z2668⟩,⟨⟨Z315,Z3962,Z315,Z315⟩,Z1065,Z1886,(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z525,(R Z4038 u103 103),Z525,Z525⟩,Z1227,(R u34 Z2128 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z671,Z4118,Z671,Z671⟩,Z1400,Z2354,Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3904,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z903 82),(R (R Z1629 u31 31) u64 64),(R u55 Z2704 55)⟩,⟨⟨Z380,Z3979,Z380,Z380⟩,(R u82 Z1113 82),(R u98 Z1937 98),Z2965⟩,⟨⟨Z558,Z4055,Z558,Z558⟩,Z1274,(R (R Z2196 u47 47) u59 59),Z3384⟩,⟨⟨Z724,Z4134,Z724,Z724⟩,Z1433,Z2375,Z3706⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3925,(R u1 Z195 1),(R u1 Z195 1)⟩,Z953,(R u98 Z1736 98),Z2782⟩,⟨⟨(R u1 Z420 1),Z3999,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1156,(R u40 Z2019 40),Z3004⟩,⟨⟨(R Z615 u108 108),Z4072,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u82 Z1316 82),Z2240,Z3488⟩,⟨⟨Z783,Z4151,Z783,Z783⟩,Z1481,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3760⟩⟩,⟨⟨⟨Z244,Z3944,Z244,Z244⟩,(R u82 Z999 82),(R u40 (R u34 Z1800 34) 40),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z460,Z4020,Z460,Z460⟩,Z1199,Z2093,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z645,Z4101,Z645,Z645⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3559⟩,⟨⟨Z807,Z4167,Z807,Z807⟩,Z1515,(R u98 (R u82 Z2587 82) 98),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z838 1) 18),(R u127 (R u95 Z1589 95) 127),Z2680⟩,⟨⟨Z323,Z3966,Z323,Z323⟩,(R u18 Z1077 18),(R (R Z1899 u97 97) u103 103),Z2922⟩,⟨⟨Z532,Z4042,Z532,Z532⟩,Z1236,(R u34 Z2137 34),Z3318⟩,⟨⟨Z703,Z4122,Z703,Z703⟩,Z1406,Z2359,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3911,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z910 82),(R u95 Z1638 95),Z2732⟩,⟨⟨Z393,Z3983,Z393,Z393⟩,(R u82 Z1120 82),(R u98 Z1950 98),Z2977⟩,⟨⟨Z571,Z4059,Z571,Z571⟩,Z1283,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3424⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4138,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1439,Z2379,Z3722⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3930,(R u1 Z211 1),(R u1 Z211 1)⟩,Z964,(R u98 Z1742 98),Z2789⟩,⟨⟨(R u1 Z426 1),Z4008,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u95 Z1163 95),(R u40 Z2031 40),Z3013⟩,⟨⟨Z621,Z4076,Z621,Z621⟩,(R u82 Z1325 82),Z2247,Z3495⟩,⟨⟨Z787,Z4155,Z787,Z787⟩,(R Z1498 u125 125),Z2511,Z3765⟩⟩,⟨⟨⟨Z287,(R Z3949 u103 103),Z287,Z287⟩,(R u82 Z1009 82),(R u40 (R u34 Z1812 34) 40),(R u55 Z2829 55)⟩,⟨⟨Z486,Z4025,Z486,Z486⟩,Z1211,Z2100,Z3177⟩,⟨⟨Z651,(R Z4106 u103 103),Z651,Z651⟩,Z1369,Z2330,Z3575⟩,⟨Z813,Z1533,(R u55 Z2607 55),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3895,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z864 65) 82),(R u127 (R u95 Z1597 95) 127),Z2691⟩,⟨⟨Z332,Z3971,Z332,Z332⟩,(R u18 Z1087 18),(R u40 (R u34 Z1906 34) 40),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z543,Z4046,Z543,Z543⟩,Z1248,(R u98 Z2160 98),Z3324⟩,⟨⟨Z715,Z4126,Z715,Z715⟩,Z1423,Z2364,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3915,(R u65 Z130 65),(R u65 Z130 65)⟩,Z917,(R Z1658 u128 128),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R Z403 u104 104),Z3987,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1132,(R u55 (R u40 Z1968 40) 55),Z2991⟩,⟨⟨Z594,Z4063,Z594,Z594⟩,(R u18 Z1290 18),Z2226,Z3445⟩,⟨⟨Z761,Z4142,Z761,Z761⟩,Z1447,(R u40 Z2446 40),Z3735⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3935,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z974 18),Z1769,Z2804⟩,⟨⟨(R u65 Z441 65),Z4012,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1182,Z2070,Z3071⟩,⟨⟨Z626,Z4081,Z626,Z626⟩,(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3510⟩,⟨⟨Z791,Z4159,Z791,Z791⟩,Z1503,(R Z2539 u97 97),Z3794⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3954,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1021,(R u98 Z1829 98),(R u55 Z2863 55)⟩,⟨⟨(R Z509 u66 66),Z4029,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1216,Z2109,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z657,(R Z4110 u103 103),Z657,Z657⟩,(R u95 Z1379 95),Z2337,Z3591⟩,⟨Z817,Z1538,Z2630,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3900,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z894 18),Z1606,Z2697⟩,⟨⟨(R Z352 u103 103),Z3975,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u18 Z1095 18),(R u40 (R u34 Z1917 34) 40),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z548,Z4050,Z548,Z548⟩,Z1260,Z2170,Z3333⟩,⟨⟨Z720,Z4130,Z720,Z720⟩,Z1428,Z2369,Z3670⟩⟩,⟨⟨⟨Z185,Z3919,Z185,Z185⟩,Z937,(R u34 (R u1 Z1669 1) 34),Z2753⟩,⟨⟨(R u1 Z408 1),Z3995,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u55 Z1142 55),(R u40 Z2013 40),Z2997⟩,⟨⟨Z605,Z4068,Z605,Z605⟩,(R u18 Z1302 18),Z2231,Z3462⟩,⟨⟨Z779,Z4146,Z779,Z779⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3745⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3939,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z985 18),Z1792,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R u65 Z449 65),Z4016,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1191,Z2086,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z632,Z4091,Z632,Z632⟩,Z1344,Z2320,Z3536⟩,⟨⟨Z795,Z4163,Z795,Z795⟩,Z1510,(R u34 (R u18 Z2561 18) 34),Z3813⟩⟩,⟨⟨⟨Z308,Z3958,Z308,Z308⟩,Z1053,Z1854,Z2898⟩,⟨⟨Z518,Z4033,Z518,Z518⟩,Z1223,Z2117,Z3222⟩,⟨⟨Z665,Z4114,Z665,Z665⟩,Z1394,Z2343,Z3602⟩,⟨Z821,Z1542,(R (R Z2645 u119 119) u123 123),Z3861⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
