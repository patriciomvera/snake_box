import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2577892 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 100065759117336) (lf 155655) (lf 155655)) (lf 1417261) (lf 5436448843) (lf 68726792478765)) (node (node (lf 3422724115) (lf 13825064995) (lf 3422724115) (lf 3422724115)) (lf 4094074931) (lf 118211795902611) (lf 136905641074869)) (node (node (lf 10330573028832560988168) (lf 138551351017536) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 7084382990303170461848) (lf 136904298930389) (lf 3473695)) (node (node (lf 15101075613) (lf 16108003440) (lf 15101075613) (lf 15101075613)) (lf 811075) (lf 1585320401323098192) (lf 3318163))) (node (node (node (lf 1122439) (lf 138548666662936) (lf 1122439) (lf 1122439)) (lf 11879669927) (lf 5436465227) (lf 843855)) (node (node (lf 15944596496403) (lf 16241680498) (lf 15944596496403) (lf 15944596496403)) (lf 1499191) (lf 7852433429) (lf 136904835801273)) (node (node (lf 50029859659787) (lf 16241279043) (lf 50029859659787) (lf 50029859659787)) (lf 12685107355) (lf 1558296054712582170) (lf 3162419)) (node (node (lf 1466531) (lf 133057014022256) (lf 1466531) (lf 1466531)) (lf 1876181) (lf 893029) (lf 3285391))) (node (node (node (lf 5033517067) (lf 131951865233436) (lf 5033517067) (lf 5033517067)) (lf 11879653521) (lf 62128917192777) (lf 132506722107568)) (node (node (lf 30238650343447) (lf 131953610063926) (lf 30238650343447) (lf 30238650343447)) (lf 101167352037526) (lf 119311441748119) (lf 1711436585662906428)) (node (node (lf 6862900449933387776138) (lf 138552290541646) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723839311917) (lf 68725718605853) (lf 3506497)) (node (lf 10847144904496058220550) (lf 1646665) (lf 127558852821158) (lf 3539321))) (node (node (node (lf 1302667) (lf 15369224222) (lf 1302667) (lf 1302667)) (lf 92487031319405306755432466) (lf 132505178546321) (lf 2007157)) (node (node (lf 118207768879239) (lf 133053390143546) (lf 118207768879239) (lf 118207768879239)) (lf 106115288719541) (lf 66526963769429) (lf 3350935)) (node (node (lf 10671579287) (lf 131956025983066) (lf 10671579287) (lf 10671579287)) (lf 7084401006900703232156) (lf 139103053766813) (lf 3162451)) (node (lf 11879653543) (lf 15638143177) (lf 8855486620552901755048) (lf 9664225296)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 7315529805) (lf 139104396091597)) (node (node (lf 10134659219) (lf 14630469667) (lf 10134659219) (lf 10134659219)) (lf 7852204085) (lf 120410953375891) (lf 9150688575524852891828)) (node (node (lf 14563877013) (lf 14362894422) (lf 14563877013) (lf 14563877013)) (lf 9150449853405433495704) (lf 123709622395033) (lf 3195173)) (node (node (lf 15101075601) (lf 16644874360) (lf 15101075601) (lf 15101075601)) (lf 1859779) (lf 15101305049) (lf 3490145))) (node (node (node (lf 11208417415) (lf 100066027552796) (lf 11208417415) (lf 11208417415)) (lf 11812552870) (lf 114912858300615) (lf 7584194609)) (node (node (lf 86321931657363) (lf 102266795671606) (lf 86321931657363) (lf 86321931657363)) (lf 11437233557518980268054) (lf 14295916693) (lf 136904768684216)) (node (node (lf 87421711769739) (lf 16912449603) (lf 87421711769739) (lf 87421711769739)) (lf 1548349) (lf 121510733439131) (lf 3424567)) (node (node (lf 10773348927599370633250) (lf 138554706460786) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 56630687948871) (lf 1941733) (lf 3391859))) (node (node (node (lf 1269899) (lf 10603487262) (lf 1269899) (lf 1269899)) (lf 16174686353) (lf 123709085573325) (lf 1666395641519816786)) (node (node (lf 47830836371475) (lf 105565599039546) (lf 47830836371475) (lf 47830836371475)) (lf 66524279136309) (lf 972895731106496662) (lf 16980549821)) (node (node (lf 1286173) (lf 15369683030) (lf 1286173) (lf 1286173)) (lf 106115557187757) (lf 53332555702301) (lf 3195205)) (node (lf 127005875314855) (lf 4899528713) (lf 1908841) (lf 3391869))) (node (node (node (lf 1695879) (lf 133051511095326) (lf 1695879) (lf 1695879)) (lf 102816485367955) (lf 8855446076609772716176) (lf 68727329415253)) (node (node (lf 118209782145171) (lf 13087801408) (lf 118209782145171) (lf 118209782145171)) (lf 106115288719513) (lf 66526963769369) (lf 3383707)) (node (node (lf 15100797085) (lf 15369764960) (lf 15100797085) (lf 15100797085)) (lf 1441187618913452080) (lf 123709890863261) (lf 3408215)) (node (lf 15637815465) (lf 50033081294923) (lf 7315742795) (lf 119856431841296)))) (node (node (node (node (lf 1597579) (lf 123155503644696) (lf 1597579) (lf 1597579)) (lf 12684992683) (lf 15906480331) (lf 1135039063399366828)) (node (node (lf 10403111059) (lf 1876131) (lf 10403111059) (lf 10403111059)) (lf 12148170901) (lf 8929206032956583854226) (lf 66528305946681)) (node (node (lf 7969822186296669536392) (lf 15033983072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064487963) (lf 8265118743802991411352) (lf 3326245)) (node (node (lf 1008911880251703440) (lf 131956831289446) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 1646787) (lf 1859683) (lf 3260771))) (node (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (lf 35737416572945) (lf 114363102478534) (lf 132507057856721)) (node (node (lf 117108525670547) (lf 113261912113206) (lf 117108525670547) (lf 117108525670547)) (lf 1396146124410372118) (lf 16443482325) (lf 1990875)) (node (node (lf 120407060603019) (lf 123159127523406) (lf 120407060603019) (lf 120407060603019)) (lf 68723839311931) (lf 1810525) (lf 3391803)) (node (lf 1417385) (lf 127008023060679) (lf 7047274567) (lf 3309941))) (node (node (node (lf 42333143965709) (lf 105563719991326) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607889) (lf 132506252353743) (lf 16443662563)) (node (node (lf 84022336846697872777953286) (lf 117660227125306) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279136297) (lf 1777753) (lf 139104664527069)) (node (node (lf 8117414155484147122316) (lf 133055269191766) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399599773) (lf 123709890978005) (lf 3342661)) (node (lf 127005875298439) (lf 7047028745) (lf 136905372803303) (lf 3539325))) (node (node (node (lf 1187977) (lf 12215148598) (lf 1187977) (lf 1187977)) (lf 133602945163411) (lf 63228026200147) (lf 112434528969722038816768052)) (node (node (lf 118209782145159) (lf 123158187999296) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297241) (lf 136903762043093) (lf 3375385)) (node (node (lf 12953313425) (lf 133055940280416) (lf 12953313425) (lf 12953313425)) (lf 12953559225) (lf 9298167940976811344076) (lf 3211609)) (node (lf 1400875) (lf 58829979607051) (lf 7181459531) (lf 131951059927056)))) (node (node (node (node (lf 2617319431) (lf 10201415704) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 14027432077) (lf 925799)) (node (node (lf 14161240211) (lf 1335402) (lf 14161240211) (lf 14161240211)) (lf 16443187381) (lf 7852433491) (lf 1693419987324829752)) (node (node (lf 50031738724379) (lf 868419) (lf 50031738724379) (lf 50031738724379)) (lf 1414162721943142426) (lf 51133398278219) (lf 3244331)) (node (node (lf 417827) (lf 16107044970) (lf 417827) (lf 417827)) (lf 1745097) (lf 8929260084949279064226) (lf 3359083))) (node (node (node (lf 1138699) (lf 123155772080156) (lf 1138699) (lf 1138699)) (lf 12953460909) (lf 62128917192783) (lf 132506990739664)) (node (node (lf 117110136348821) (lf 12214640694) (lf 117110136348821) (lf 117110136348821)) (lf 100617327796375) (lf 1540279456911474758) (lf 2072701)) (node (node (lf 102815008776331) (lf 13825294414) (lf 102815008776331) (lf 102815008776331)) (lf 68723570860077) (lf 53332555816989) (lf 3350935)) (node (lf 1876141) (lf 127008023044231) (lf 128108608643271) (lf 3408249))) (node (node (node (lf 13892722827) (lf 117658348077086) (lf 13892722827) (lf 13892722827)) (lf 63225878454323) (lf 123709085556881) (lf 16309313747)) (node (node (lf 87421443301511) (lf 15369453626) (lf 87421443301511) (lf 87421443301511)) (lf 35737953443865) (lf 66526963769431) (lf 3187075)) (node (node (lf 19193389078) (lf 14630559834) (lf 19193389078) (lf 19193389078)) (lf 139101174472877) (lf 139103053766869) (lf 3342667)) (node (lf 7046766631) (lf 13490512009) (lf 136904835915945) (lf 86871082516496))) (node (node (node (lf 14027202705) (lf 12886237248) (lf 14027202705) (lf 14027202705)) (lf 8929061900174174208146) (lf 102158438002440724053245970) (lf 136905641320661)) (node (node (lf 7896026205551489900678) (lf 12885770304) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288604825) (lf 123709622509721) (lf 3490077)) (node (node (lf 12953297049) (lf 15436914790) (lf 12953297049) (lf 12953297049)) (lf 1597507) (lf 9298154428528259072156) (lf 3440987)) (node (lf 12550774955) (lf 120410416439435) (lf 13355929156955920744490) (lf 85772107743256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102264782405656) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288703019) (lf 6241755211) (lf 68727060930637)) (node (node (lf 1812127763) (lf 13825761358) (lf 1812127763) (lf 1812127763)) (lf 7852171315) (lf 120410819158163) (lf 139104664330421)) (node (node (lf 10268893321) (lf 13825065027) (lf 10268893321) (lf 10268893321)) (lf 9150449853405433594024) (lf 123709622493337) (lf 3490079)) (node (node (lf 12953264273) (lf 16241279077) (lf 12953264273) (lf 12953264273)) (lf 1630403) (lf 193520556802136) (lf 3375457))) (node (node (node (lf 1237127) (lf 86871887822876) (lf 1237127) (lf 1237127)) (lf 1450155) (lf 5436465223) (lf 1648379043383132238)) (node (node (lf 46731190542357) (lf 16643981347) (lf 46731190542357) (lf 46731190542357)) (lf 31339772796967) (lf 14564368595) (lf 136905574121688)) (node (node (lf 50031738740763) (lf 16241942642) (lf 50031738740763) (lf 50031738740763)) (lf 12550824107) (lf 1558295504352788506) (lf 3277107)) (node (node (lf 1859747) (lf 136355548954736) (lf 1859747) (lf 1859747)) (lf 1026937276964864194) (lf 958565) (lf 3309935))) (node (node (node (lf 1155211) (lf 133051376877596) (lf 1155211) (lf 1155211)) (lf 16174686377) (lf 53331750363153) (lf 1085497268139327664)) (node (node (lf 47830836387863) (lf 133053121708086) (lf 47830836387863) (lf 47830836387863)) (lf 100617260679318) (lf 119311441649815) (lf 1711436585126035516)) (node (node (lf 8043492070650799079562) (lf 119861129461846) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 68723839311901) (lf 68725987057749) (lf 3522881)) (node (lf 12282306727) (lf 5436416071) (lf 1044962122311188646) (lf 3187075))) (node (node (node (lf 13892837515) (lf 126454441230366) (lf 13892837515) (lf 13892837515)) (lf 102816619602099) (lf 132506252353681) (lf 68727597867123)) (node (node (lf 118209782161559) (lf 136351925076026) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974297) (lf 53332287332377) (lf 3449251)) (node (node (lf 10671595673) (lf 133055537627226) (lf 10671595673) (lf 10671595673)) (lf 9298010295745849426076) (lf 139103322218709) (lf 3277139)) (node (lf 12416524455) (lf 15638012041) (lf 9150634525732254580904) (lf 13087408144)))) (node (node (node (node (lf 1597575) (lf 113259898847256) (lf 1597575) (lf 1597575)) (lf 3288702989) (lf 5436448781) (lf 139104396091565)) (node (node (lf 10403094675) (lf 14631067738) (lf 10403094675) (lf 10403094675)) (lf 7852236853) (lf 133605092909203) (lf 9298262528114529304756)) (node (node (lf 119309428007061) (lf 14630469699) (lf 119309428007061) (lf 119309428007061)) (lf 9150449853405299277976) (lf 136904298930329) (lf 3227941)) (node (node (lf 864778000343957648) (lf 16912449637) (lf 864778000343957648) (lf 864778000343957648)) (lf 598083) (lf 15101305041) (lf 3514795))) (node (node (node (lf 13355901063) (lf 102265050841116) (lf 13355901063) (lf 13355901063)) (lf 1450033) (lf 14027448523) (lf 7584161873)) (node (node (lf 99516071190675) (lf 105565330604086) (lf 99516071190675) (lf 99516071190675)) (lf 1396146674501828646) (lf 14832836821) (lf 2072819)) (node (node (lf 102814874558611) (lf 16913031292) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026805) (lf 14832853195) (lf 3506487)) (node (node (lf 1384611) (lf 138555109113976) (lf 1384611) (lf 1384611)) (lf 98531217785703672605851654) (lf 2007269) (lf 3424627))) (node (node (node (lf 1400971) (lf 10940039198) (lf 1400971) (lf 1400971)) (lf 132504104607917) (lf 132505178595533) (lf 1666395641519816754)) (node (node (lf 30238650327047) (lf 12482797626) (lf 30238650327047) (lf 30238650327047)) (lf 35737953558569) (lf 118761685926038) (lf 16980484317)) (node (node (lf 10478164998020038606868) (lf 126458199326806) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 106115557187741) (lf 68725987057693) (lf 3227973)) (node (lf 12282290311) (lf 5973352521) (lf 66527500755017) (lf 3416479))) (node (node (node (lf 1695903) (lf 136350046027806) (lf 1695903) (lf 1695903)) (lf 133602810945683) (lf 1728595) (lf 68727329415221)) (node (node (lf 100615985488007) (lf 113262583201856) (lf 100615985488007) (lf 100615985488007)) (lf 136902151184567) (lf 103972048106303450790821912) (lf 3178773)) (node (node (lf 10671562897) (lf 126458870415456) (lf 10671562897) (lf 10671562897)) (lf 175926223011896) (lf 139103322218653) (lf 3424599)) (node (lf 15637881001) (lf 58829979623499) (lf 7315742763) (lf 123154966773776)))) (node (node (node (node (lf 1335443) (lf 10201374744) (lf 1335443) (lf 1335443)) (lf 11611234445) (lf 13758980237) (lf 1080994217999302828)) (node (node (lf 12013723795) (lf 15435874339) (lf 12013723795) (lf 12013723795)) (lf 16443154611) (lf 8929206034056095482002) (lf 1693419988130267224)) (node (node (lf 1269787) (lf 1876163) (lf 1269787) (lf 1269787)) (lf 1414163272303001642) (lf 9150562459341049888920) (lf 3162407)) (node (node (lf 1008911880117485712) (lf 133056342933606) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 1679555) (lf 63229100089443) (lf 3309923))) (node (node (node (lf 40133852274697) (lf 113260167282716) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446953) (lf 1712209) (lf 132507057856689)) (node (node (lf 117110136283283) (lf 117659958689846) (lf 117110136283283) (lf 117110136283283)) (lf 101717107957927) (lf 16443416725) (lf 1990843)) (node (node (lf 120409073885339) (lf 13825253454) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504349) (lf 53332555817045) (lf 3506491)) (node (lf 1482921) (lf 127008023109831) (lf 7047274535) (lf 3342709))) (node (node (node (lf 95118293082253) (lf 10603749406) (lf 95118293082253) (lf 95118293082253)) (lf 8855301943827363070096) (lf 123709085573265) (lf 16443662547)) (node (node (lf 87421443301523) (lf 119859250413626) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136281) (lf 53332287348821) (lf 139104664395965)) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (lf 106115557138589) (lf 123709890977997) (lf 3162439)) (node (lf 8486322021408760414342) (lf 14027399367) (lf 132506789404873) (lf 3383707))) (node (node (node (lf 1450129) (lf 12482723875) (lf 1450129) (lf 1450129)) (lf 6863008549520194945170) (lf 63228026216531) (lf 112434676543674628493180980)) (node (node (lf 6715326495144419672198) (lf 12885729344) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288703129) (lf 119311441764505) (lf 3424537)) (node (node (lf 15100797073) (lf 136354475212896) (lf 15100797073) (lf 15100797073)) (lf 12953559217) (lf 8265136760400524181660) (lf 3293529)) (node (lf 58827831877675) (lf 99740291179273090748661770) (lf 7181459499) (lf 133050571571216)))) (node (node (node (node (lf 2617434119) (lf 131951596797976) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 15906611405) (lf 925775)) (node (node (lf 14161436819) (lf 16107044899) (lf 14161436819) (lf 14161436819)) (lf 12685058197) (lf 7852466261) (lf 136905641238745)) (node (node (lf 32437673615379) (lf 1597546) (lf 32437673615379) (lf 32437673615379)) (lf 103916399648939) (lf 51133398212635) (lf 3309867)) (node (node (lf 811043) (lf 16241279082) (lf 811043) (lf 811043)) (lf 1876169) (lf 1089996469384528034) (lf 3309933))) (node (node (node (lf 2885787659) (lf 10469810204) (lf 2885787659) (lf 2885787659)) (lf 11879686289) (lf 53331750412305) (lf 132506990739632)) (node (node (lf 954862087250813074) (lf 15369420854) (lf 954862087250813074) (lf 954862087250813074)) (lf 828762948696850582) (lf 1540279456911474710) (lf 68727329235005)) (node (node (lf 120407194820747) (lf 131955220676686) (lf 120407194820747) (lf 120407194820747)) (lf 68723570860061) (lf 51133398294557) (lf 3375425)) (node (lf 1876149) (lf 7896134315035445444742) (lf 128108608643239) (lf 3424633))) (node (node (node (lf 1187975) (lf 119857371365406) (lf 1187975) (lf 1187975)) (lf 63225878470707) (lf 132505178579089) (lf 16309313715)) (node (node (lf 100615985504407) (lf 126456320278586) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023593) (lf 53332287348761) (lf 3260675)) (node (node (lf 157232243359766) (lf 15369715802) (lf 157232243359766) (lf 157232243359766)) (lf 139101174472861) (lf 121510733455517) (lf 3457359)) (node (lf 3825606697) (lf 14564335817) (lf 136905372803273) (lf 10939924496))) (node (node (node (lf 1204243) (lf 548899) (lf 1204243) (lf 1204243)) (lf 8929061901273685835922) (lf 102158438020455122562727954) (lf 136905641320629)) (node (node (lf 7896026205551422750854) (lf 131954281152576) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136902151184553) (lf 136903762043081) (lf 3359007)) (node (node (lf 15100780697) (lf 868453) (lf 15100780697) (lf 15100780697)) (lf 581699) (lf 9298167940976408625308) (lf 3490139)) (node (lf 11611234443) (lf 927853687049044106) (lf 1941613) (lf 86871619387416))))) (node (node (node (node (node (lf 1138823) (lf 105563317338136) (lf 1138823) (lf 1138823)) (lf 4094009387) (lf 7315497035) (lf 68727060930605)) (node (node (lf 3422773267) (lf 14362001443) (lf 3422773267) (lf 3422773267)) (lf 4094107701) (lf 133604958691475) (lf 9298276040563618513108)) (node (node (lf 12416393367) (lf 13826023502) (lf 12416393367) (lf 12416393367)) (lf 9150449853405433594008) (lf 136903762026649) (lf 3522847)) (node (node (lf 15100747921) (lf 16242221170) (lf 15100747921) (lf 15100747921)) (lf 1663171) (lf 193520556802128) (lf 3408225))) (node (node (node (lf 1368199) (lf 10469269532) (lf 1368199) (lf 1368199)) (lf 1450151) (lf 5302214727) (lf 1974385)) (node (node (lf 10182981059645284720658) (lf 16644333688) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 31339772796951) (lf 14832804051) (lf 136905574121656)) (node (node (lf 50031738707979) (lf 16643981379) (lf 50031738707979) (lf 50031738707979)) (lf 12550758555) (lf 121510733439179) (lf 3359031)) (node (node (lf 434217) (lf 138554572243056) (lf 434217) (lf 434217)) (lf 1630279) (lf 1876195) (lf 3482023))) (node (node (node (lf 11476770955) (lf 136349911810076) (lf 11476770955) (lf 11476770955)) (lf 12953460881) (lf 62128917192721) (lf 1990771)) (node (node (lf 47832447000599) (lf 136351656640566) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 118211661586583) (lf 16980549869)) (node (node (lf 8043618171440365453450) (lf 123159664394326) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 95509714830349899516968988) (lf 53332555767837) (lf 3547567)) (node (lf 15503532199) (lf 5973286983) (lf 127558852591782) (lf 3219847))) (node (node (node (lf 1695883) (lf 10604068894) (lf 1695883) (lf 1695883)) (lf 100617462112403) (lf 8265082710607389065360) (lf 66528306159701)) (node (node (lf 100615985488019) (lf 138550948364346) (lf 100615985488019) (lf 100615985488019)) (lf 136901614297269) (lf 66526963769417) (lf 3514795)) (node (node (lf 10671595665) (lf 136354072559706) (lf 10671595665) (lf 10671595665)) (lf 1581121) (lf 123709890928797) (lf 3342675)) (node (lf 15637749927) (lf 8560262142083443769480) (lf 9150666052578913616040) (lf 113259361976336)))) (node (node (node (node (lf 1204363) (lf 117657945423896) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 14027432139) (lf 132507057627309)) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (lf 12416622771) (lf 8929206034056162730178) (lf 9298276040562678857908)) (node (node (lf 12416393353) (lf 14631329882) (lf 12416393353) (lf 12416393353)) (lf 1531963) (lf 136903761928345) (lf 3260709)) (node (node (lf 1008893188419813520) (lf 16913309820) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 630857) (lf 15101272273) (lf 3539297))) (node (node (node (lf 13356032135) (lf 105563585773596) (lf 13356032135) (lf 13356032135)) (lf 35737416605713) (lf 14027448519) (lf 7584161841)) (node (node (lf 117108257235091) (lf 12214362166) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501828630) (lf 16443449557) (lf 2072795)) (node (node (lf 120407060603027) (lf 117661569302606) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026797) (lf 14698504347) (lf 3522871)) (node (lf 1417379) (lf 118211393167559) (lf 1892455) (lf 3506547))) (node (node (node (lf 1663115) (lf 100066161770526) (lf 1663115) (lf 1663115)) (lf 132503030833297) (lf 123709085573321) (lf 1666395641519685682)) (node (node (lf 47830836371463) (lf 13087752250) (lf 47830836371463) (lf 47830836371463)) (lf 35737953558553) (lf 118761685827734) (lf 16980484285)) (node (node (lf 10478164998020038606860) (lf 14362165334) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139101174472891) (lf 68725718491165) (lf 3260741)) (node (lf 15503646887) (lf 7047094345) (lf 66527500754985) (lf 3441021))) (node (node (node (lf 927828394321723526) (lf 138549069316126) (lf 927828394321723526) (lf 927828394321723526)) (lf 102816619585683) (lf 50033618231379) (lf 68727597867093)) (node (node (lf 118208171532423) (lf 117660629778496) (lf 118208171532423) (lf 118208171532423)) (lf 101717107875993) (lf 103972048137830297449857048) (lf 3277077)) (node (node (lf 12953313433) (lf 15033253984) (lf 12953313433) (lf 12953313433)) (lf 175926223011888) (lf 139103053717661) (lf 3490135)) (node (lf 15637749897) (lf 58829979639883) (lf 59930565173323) (lf 126453501706256)))) (node (node (node (node (lf 1597587) (lf 15369175064) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 14832771277) (lf 1135037413527748780)) (node (node (lf 14161207443) (lf 15436374118) (lf 14161207443) (lf 14161207443)) (lf 12685090997) (lf 1744981) (lf 1693419988130267192)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 1414163272303001626) (lf 9150593986187708924056) (lf 3260711)) (node (node (lf 319523) (lf 136354877866086) (lf 319523) (lf 319523)) (lf 1745091) (lf 106993846205060452603936802) (lf 3211625))) (node (node (node (lf 756688309946753158) (lf 117658213859356) (lf 756688309946753158) (lf 756688309946753158)) (lf 62126769446929) (lf 53331750412365) (lf 132507057660081)) (node (node (lf 99516339658901) (lf 119858981978166) (lf 99516339658901) (lf 99516339658901)) (lf 101717107957911) (lf 9003002018649834406036) (lf 1794235)) (node (node (lf 102815008776339) (lf 15369617486) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860085) (lf 53332555817037) (lf 3522875)) (node (lf 1876137) (lf 118211393151111) (lf 6913024071) (lf 3252619))) (node (node (node (lf 918828891648401546) (lf 13087522846) (lf 918828891648401546) (lf 918828891648401546)) (lf 1466419) (lf 132505178595473) (lf 16443662515)) (node (node (lf 100615582834835) (lf 123157785346106) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542169) (lf 48934106603545) (lf 1139544861982818492)) (node (node (lf 157232243359766) (lf 138552827412566) (lf 157232243359766) (lf 157232243359766)) (lf 139101174472885) (lf 139103322218715) (lf 3342663)) (node (lf 3288670247) (lf 14564270279) (lf 132506789404841) (lf 83572547584016))) (node (node (node (lf 1712273) (lf 12483584058) (lf 1712273) (lf 1712273)) (lf 8929061901273753084066) (lf 50033618214931) (lf 112434676557187076642734132)) (node (node (lf 7895918115861830975622) (lf 15369502784) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136902151184565) (lf 123709622509769) (lf 3490073)) (node (node (lf 15101075615) (lf 138553498501216) (lf 15101075615) (lf 15101075615)) (lf 12953526449) (lf 9298167940976811344028) (lf 3359067)) (node (lf 58827831861259) (lf 120410416455883) (lf 7181262891) (lf 136349106503696)))) (node (node (node (node (lf 4764917767) (lf 133051108442136) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 15906480269) (lf 876647)) (node (node (lf 7748434236364146507923) (lf 16107462768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443220149) (lf 5973385237) (lf 136905641238713)) (node (node (lf 50029859659795) (lf 16107044931) (lf 50029859659795) (lf 50029859659795)) (lf 12685107379) (lf 1558296054712647754) (lf 3326251)) (node (node (lf 1368227) (lf 16643981418) (lf 1368227) (lf 1368227)) (lf 1745101) (lf 827491) (lf 3342701))) (node (node (node (lf 2885902347) (lf 126454307012636) (lf 2885902347) (lf 2885902347)) (lf 16174686381) (lf 62127843434513) (lf 1085497268139327664)) (node (node (lf 954862087519273109) (lf 126456051843126) (lf 954862087519273109) (lf 954862087519273109)) (lf 101167352135846) (lf 1540279456911376406) (lf 1711436585663037532)) (node (node (lf 120409073868947) (lf 133054732320846) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311925) (lf 68725718605901) (lf 3408193)) (node (lf 1026919682631073954) (lf 8486430125394151096454) (lf 128108608413863) (lf 3449251))) (node (node (node (lf 1302673) (lf 123155906297886) (lf 1302673) (lf 1302673)) (lf 92484965266054652776169490) (lf 132506252353737) (lf 16309182643)) (node (node (lf 118208171548823) (lf 12483117114) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023577) (lf 48934106505241) (lf 3285391)) (node (node (lf 1302683) (lf 126458467762266) (lf 1302683) (lf 1302683)) (lf 139100905971869) (lf 139103053766861) (lf 3211601)) (node (lf 7046832169) (lf 15638077641) (lf 136905372803241) (lf 100065222246416))) (node (node (node (lf 1543675923) (lf 1335363) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 120410953392339) (lf 139104933028053)) (node (node (lf 1253401) (lf 133053792796736) (lf 1253401) (lf 1253401)) (lf 136902151184537) (lf 119311441666201) (lf 3408159)) (node (node (lf 12953297041) (lf 1876074) (lf 12953297041) (lf 12953297041)) (lf 614467) (lf 1843297) (lf 3539291)) (node (lf 12550758539) (lf 981896882577490058) (lf 68727060930667) (lf 10200834072))))) (node (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 3020251149) (lf 6241787981) (lf 110016382146554406048989228)) (node (node (lf 5570453523) (lf 14362632278) (lf 5570453523) (lf 5570453523)) (lf 3825639445) (lf 133605361377491) (lf 9298276040563618513076)) (node (node (lf 14563877015) (lf 14362001475) (lf 14563877015) (lf 14563877015)) (lf 9150418326558640242840) (lf 136904298930377) (lf 3178789)) (node (node (lf 15101075609) (lf 16643981413) (lf 15101075609) (lf 15101075609)) (lf 1728707) (lf 193520556769360) (lf 3440993))) (node (node (node (lf 1630343) (lf 10940022812) (lf 1630343) (lf 1630343)) (lf 1400999) (lf 1504246261309063238) (lf 7584194641)) (node (node (lf 10182981059645553156114) (lf 16912769148) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 31339772698647) (lf 16443416787) (lf 136905573990584)) (node (node (lf 87421711769747) (lf 16644595832) (lf 87421711769747) (lf 87421711769747)) (lf 846779546229620890) (lf 14832853203) (lf 3408183)) (node (node (lf 434221) (lf 136355683172466) (lf 434221) (lf 434221)) (lf 56630687899719) (lf 1908965) (lf 3359091))) (node (node (node (lf 13624254603) (lf 138548935098396) (lf 13624254603) (lf 13624254603)) (lf 16174817457) (lf 101553901283135817486237712) (lf 64329148424243)) (node (node (lf 30238650327059) (lf 138550679928886) (lf 30238650327059) (lf 30238650327059)) (lf 35737953558581) (lf 118761685926086) (lf 16980549853)) (node (node (lf 8043618172539877081226) (lf 14362124374) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 106115557187765) (lf 68725987057741) (lf 3178821)) (node (lf 100616656707719) (lf 7047028807) (lf 127008761233574) (lf 3375485))) (node (node (node (lf 1302663) (lf 131951999451166) (lf 1302663) (lf 1302663)) (lf 133602945179827) (lf 8855378520966094717072) (lf 66528306159669)) (node (node (lf 118208171532435) (lf 12885450816) (lf 118208171532435) (lf 118208171532435)) (lf 106115288719529) (lf 53332287234073) (lf 3547567)) (node (node (lf 12953313437) (lf 138553095848026) (lf 12953313437) (lf 12953313437)) (lf 35738222010417) (lf 139103322218701) (lf 3359063)) (node (lf 12416589993) (lf 1663051) (lf 7315742819) (lf 117657408552976)))) (node (node (node (node (lf 1335435) (lf 119856968712216) (lf 1335435) (lf 1335435)) (lf 7315365933) (lf 14832738507) (lf 139104127393965)) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (lf 12685058227) (lf 8043744303020015894674) (lf 2039929)) (node (node (lf 14564139161) (lf 15033172035) (lf 14564139161) (lf 14564139161)) (lf 33539064487979) (lf 9150593986187843240136) (lf 3309861)) (node (node (lf 1008911880251736208) (lf 15435907174) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 11953940565911115726914) (lf 123709823844560) (lf 3162467))) (node (node (node (lf 13745036271623) (lf 10469531676) (lf 13745036271623) (lf 13745036271623)) (lf 62126769446957) (lf 13893198023) (lf 7583965233)) (node (node (lf 99516339626131) (lf 13087719478) (lf 99516339626131) (lf 99516339626131)) (lf 1396146674501730326) (lf 14564368533) (lf 2072763)) (node (node (lf 102814874558603) (lf 119860592590926) (lf 102814874558603) (lf 102814874558603)) (lf 35738222026781) (lf 990912328639266970) (lf 3359035)) (node (lf 1482915) (lf 127007486189767) (lf 7047274595) (lf 3539315))) (node (node (node (lf 11476885643) (lf 102265185058846) (lf 11476885643) (lf 11476885643)) (lf 132504104607913) (lf 132505178595529) (lf 1666395090623021106)) (node (node (lf 47832447049751) (lf 113262180548666) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023607) (lf 118211594469526) (lf 16980353213)) (node (node (lf 12684861589) (lf 131955757547606) (lf 12684861589) (lf 12684861589)) (lf 103916399665309) (lf 105181121531399715324264476) (lf 3293509)) (node (lf 15503515783) (lf 5436416009) (lf 108807456308923179341512744) (lf 3506557))) (node (node (node (lf 1187857) (lf 12214255651) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 63227757764691) (lf 68727597867061)) (node (node (lf 118209782210711) (lf 119859653066816) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 123709622509781) (lf 3162391)) (node (node (lf 15100797081) (lf 131956428636256) (lf 15100797081) (lf 15100797081)) (lf 175926222979120) (lf 139103053652125) (lf 3539287)) (node (lf 8560118009301034123400) (lf 50033081278475) (lf 59930564976683) (lf 9664544784)))) (node (node (node (node (lf 873787397950750854) (lf 126454038577176) (lf 873787397950750854) (lf 873787397950750854)) (lf 12685025453) (lf 15906513101) (lf 925803)) (node (node (lf 12013756563) (lf 868387) (lf 12013756563) (lf 12013756563)) (lf 12416622741) (lf 5973385299) (lf 1693419988130136120)) (node (node (lf 50029859676187) (lf 15436636262) (lf 50029859676187) (lf 50029859676187)) (lf 1414163272302936090) (lf 1794139) (lf 3309863)) (node (node (lf 352291) (lf 138553901154406) (lf 352291) (lf 352291)) (lf 1679561) (lf 1035953273856082082) (lf 3309929))) (node (node (node (lf 900812294115631238) (lf 119857237147676) (lf 900812294115631238) (lf 900812294115631238)) (lf 11216124826914660876304) (lf 53331750412361) (lf 132506789224625)) (node (node (lf 117108525703317) (lf 123157516910646) (lf 117108525703317) (lf 117108525703317)) (lf 101717107859607) (lf 1761367) (lf 138554707230906)) (node (node (lf 120407194820755) (lf 126457662455886) (lf 120407194820755) (lf 120407194820755)) (lf 33539064438813) (lf 68725987057755) (lf 3244349)) (node (lf 1482925) (lf 127007486173319) (lf 6913024039) (lf 3375481))) (node (node (node (lf 1187979) (lf 113260301500446) (lf 1187979) (lf 1187979)) (lf 32439284441139) (lf 132506252353741) (lf 134706483716307)) (node (node (lf 118207768879251) (lf 12483076154) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023605) (lf 53332287348809) (lf 3162371)) (node (node (lf 19193389082) (lf 123159932829786) (lf 19193389082) (lf 19193389082)) (lf 106115557073053) (lf 123709890977949) (lf 3162443)) (node (lf 3825541159) (lf 15638012103) (lf 136904835915977) (lf 85771570872336))) (node (node (node (lf 14026940553) (lf 12885426211) (lf 14026940553) (lf 14026940553)) (lf 8929043885775664726162) (lf 102157552558725185994768402) (lf 139104933028083)) (node (node (lf 7896026205551489900690) (lf 126456722931776) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 136901614280857) (lf 136904298930391) (lf 3391773)) (node (node (lf 10537345169) (lf 15435874405) (lf 10537345169) (lf 10537345169)) (lf 106115490054320) (lf 9298167940976811278492) (lf 3391835)) (node (lf 10994736873683535806474) (lf 113813212455051) (lf 58830516477995) (lf 138548129792016)))) (node (node (node (node (lf 4765048839) (lf 136349643374616) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 1695823) (lf 876623)) (node (node (lf 1220629) (lf 16241279011) (lf 1220629) (lf 1220629)) (lf 9002857885867424759956) (lf 6241820693) (lf 136905641107641)) (node (node (lf 32437673615371) (lf 16107724912) (lf 32437673615371) (lf 32437673615371)) (lf 12685107371) (lf 1558296054712647706) (lf 3244337)) (node (node (lf 1400995) (lf 16912449642) (lf 1400995) (lf 1400995)) (lf 1876173) (lf 860261) (lf 3162479))) (node (node (node (lf 5033385995) (lf 10469851164) (lf 5033385995) (lf 5033385995)) (lf 12953460905) (lf 53331750395921) (lf 132506990543024)) (node (node (lf 1237015) (lf 12214681654) (lf 1237015) (lf 1237015)) (lf 101167352135830) (lf 1540278906820018198) (lf 1711436585663037500)) (node (node (lf 120409073868939) (lf 136353267253326) (lf 120409073868939) (lf 120409073868939)) (lf 35738221912093) (lf 51133398229021) (lf 3440961)) (node (lf 1368103) (lf 8486466154191170060422) (lf 127558852821190) (lf 3506553))) (node (node (node (lf 1695889) (lf 10604027934) (lf 1695889) (lf 1695889)) (lf 92487031301390908245950482) (lf 123709085524113) (lf 1099011914909499570)) (node (node (lf 100615582834823) (lf 131953878499386) (lf 100615582834823) (lf 100615582834823)) (lf 66524279021593) (lf 66526426882073) (lf 3326211)) (node (node (lf 1302679) (lf 14630600794) (lf 1302679) (lf 1302679)) (lf 139100905906333) (lf 121510733389981) (lf 3244369)) (node (lf 7046897705) (lf 14027399305) (lf 132506789159081) (lf 102264245534736))) (node (node (node (lf 1812111379) (lf 1597603) (lf 1812111379) (lf 1812111379)) (lf 3825639475) (lf 133605092925651) (lf 139104933028021)) (node (node (lf 10330573028832560988180) (lf 136352327729216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 136901614182553) (lf 136903762043033) (lf 3440927)) (node (node (lf 15100780689) (lf 16107044965) (lf 15100780689) (lf 15100780689)) (lf 680003) (lf 1585320401323098192) (lf 3244381)) (node (lf 837764100167843978) (lf 1679437) (lf 68726792478797) (lf 10939990040))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26b630c861b126d 0x1bea4d7c3db0745 0x26ce39d89b18fa6 0x13a440b49b582aa) (w 0x26e63e9873a936f 0x268c4b784e91035 0x26f609181549377 0x25aa3a1c6e70e85)) (q (w 0x1d024dbc995136e 0x26fe381836f0dca 0x1cfc4e0c7bd0f75 0xdbc4e2c6951387) (w 0x272609188d4938f 0xe8a4e5c3db0a29 0x1ef43c344fd89fa 0x161c3ddc7bb139b))) (q (q (w 0x48c46d49cf8d2e 0x26c43c149d192ba 0x27563e987b693a7 0x161a4ebc7d30f05) (w 0x1f4c39749d993a6 0x219c22287d88e5f 0x1d3c3c0870e93b7 0x277e1c789dd8352)) (q (w 0x1c924f0c9d902a9 0xb1415f49d593aa 0x27960f285e493c7 0x1c124f3c6e50f7d) (w 0x33c4de47058dce 0x27ae197884093d3 0x27b61b5832f106d 0x161a4f7c0bf057d)))) (q (q (q (w 0x18744c849f1888a 0x48c0ab49f38c2e 0x250c1d9895c93eb 0x1c863e1872093ef) (w 0x97e0d4825f0e0e 0x178a4fcc2cf0555 0xda24fdc3d70b7a 0xa6434649fd8662)) (q (w 0x19bc19a86be93ff 0x190420b863a866b 0xf4c1ed84cc9403 0xef422583a29407) (w 0x3040ac4a0587a6 0x28261468272940f 0xc4c505c72f0e75 0x283e198836b141b))) (q (q (w 0x2402508c6ff02b1 0x284e47788f10aaa 0x1fe250ac5d10c75 0x1ed43a54a178302) (w 0x17023bfc38f0efe 0x23dc2e88a19839a 0x286e47f88fb1156 0x28761b689b302b1)) (q (w 0x287e37687a10e99 0x16143e487cb0f09 0x242444380169443 0x289603588b09447) (w 0x1e22374c6e90f8d 0x28a63a08a278f16 0x1e943ad4a2b8b0a 0x1b8e37187288eb7))))) (q (q (q (q (w 0x161237dc6e90df5 0x1f2c39e47a593a6 0x28be1b68a2d8f92 0x28c60968131002d) (w 0x1e0c3bac7d30ee9 0x28d637287329467 0x1bf4398c7cb0e61 0x28d651a877a946f)) (q (w 0x233443a8a3111a5 0x243444580169463 0x4cc095812f1117 0x1dd43e341339462) (w 0x229c49580169463 0x23a443c80169473 0x223c488801690f3 0x233443a8016911f))) (q (q (w 0xe3c50f80a490eb 0x158c22683a2814b 0xecc2184a1f8ace 0x159c2b183a29477) (w 0x13f627984fc947b 0x91c51fc1cd0451 0x290e15788aa9483 0x502522c4490745)) (q (w 0x5a0a0c011002a 0x1c92448c3a31122 0x27541574a478fa6 0x279e4f386969493) (w 0x1cea525c9c30d2d 0x293e1578a4d948e 0xabc528c6e50e55 0x1ef43b54a538e06)))) (q (q (q (w 0x12f452bc6ff14ab 0x296e3e9876694b3 0x1b8c37f4a5d8f6e 0x1c0c52882b094bf) (w 0x298e04880fa94c3 0x21c64578871002d 0x254a4f3c9e70ed9 0x299647688b3059e)) (q (w 0xe8a533c1cd0585 0x1364462455d8aba 0x1e0a534c8b71166 0x1f2c3e44a6b94b6) (w 0x1c0e372870294db 0x1d9a537c4ff0d4d 0xb3c4b947679372 0x16124dcc8b711e2))) (q (q (w 0x1c8a372c6e50f12 0x1b7638682610dba 0x1e264a488870379 0x6f2443c747071d) (w 0x215a453c98d114e 0x1c424c6c8670c36 0x2772370c1a90dc2 0x1a9a143c38f050e)) (q (w 0x28a41b647118cee 0x29c624484ca93bb 0x29ce0ce81a10585 0x29d61c18387099d) (w 0x1c9a53bc24706ed 0x1f2c3bb4a798e62 0x147c53ec76914f7 0x2a0633b86a294ff)))))) (q (q (q (q (q (w 0x2a0e4a785d11295 0x216a542c6090c7d 0x2842543c86908e6 0xefa394c7290f7a) (w 0x29640ac4a118706 0x245c30c891e9513 0x219c30b88649517 0x2a3e0e685c4951b)) (q (w 0x2a4642b861f10c9 0x2a4e198832f108d 0x2a5646d832f1079 0x2a5e421832f11c1) (w 0x2a1e35a86b3150d 0x1acc477847311f9 0xd0c4cf4a998d6a 0xe242e34a9b907e))) (q (q (w 0x8541144a9d8706 0x2a7e228823d0c7e 0x5a550c9bf02b1 0x252a539ca7514e6) (w 0x5a551c92d0c42 0x255a441c9051106 0x1902552c839022e 0x12042654aa7940a)) (q (w 0x178a555c4f31553 0x2ab631f863b07ba 0x2abe30e86191331 0x236c43181151079) (w 0x169c2d586a49563 0x2ad613682be9567 0xf843204ab781aa 0x15044ab4ab987b6)))) (q (q (q (w 0xf9255dc83912ea 0x1e6255ec44f0ba6 0x6cc18247998fa6 0x6dc18343058612) (w 0x1ef43d543098362 0x1f4e3e987a68f57 0x190431d84170c29 0x132255fc1b503d6)) (q (w 0xdaa264c383070e 0x1b02560c6c1145a 0x1f2c3934ac3945a 0x1e9a563c7a9158b) (w 0x5b418346e98dd2 0x2b262d486148f4f 0x1af4565ca6d0f71 0x282c18a4acd8d2a))) (q (q (w 0x1f0c36b4acf86d6 0x6a4001870715a3 0x1996332869695a7 0x21aa56ac4e90d2d) (w 0x1f2c3d44ad78cc6 0x2b663e987b68f53 0x203256dc22b0c7d 0x1cec1b64add82da)) (q (w 0x267416788f895bf 0x2b5e56b886c95c3 0x1b5e36c86d70005 0x1a6236cc6630c99) (w 0x2b961578ae393aa 0x2b9e16682cf103d 0xc5a574ca0b06d5 0xd8c1bb4aeb9416))))) (q (q (q (q (w 0x6c40d98aed849e 0x2bc622783a295df 0x20da373c6e70e69 0xb4c56a47358676) (w 0x68c2d2859895ab 0x2bce39787c68b33 0x1a6257ac2cf06dd 0x29e41554af78f76)) (q (w 0x2be6167885094f3 0x2bee47482cf124d 0x1a222acc5590ab9 0x2934156455d895a) (w 0x96c18a4afd86d6 0x29941698adc95ff 0xb9c1bb4add8542 0x2c0e2e986389603))) (q (q (w 0x1902582c5fb0c71 0x1f0c3b04b078456 0x1d5a584c7470ec3 0x61c3fd47578f86) (w 0x2c3633189409617 0x1a62587c4510b1d 0xf5c0f74b118b92 0x17f436141ef87b2)) (q (w 0x2c4e12a82be87b3 0xe8a58ac2d311fd 0x133c26583ad09de 0x13d41d684cc962f) (w 0x2c6e14c86d49633 0x20b258ec5530745 0x292434a4b1f8676 0x2c8625583a29493)))) (q (q (q (w 0x2c8e20a8a030996 0x94a592c3ad0861 0x7a42f14b27836e 0xe8a594c6390c7e) (w 0x132c595c4ef09ea 0x2cbe10b8360965b 0xe8a598c3b5099d 0x2b143bb4b338a0e)) (q (w 0x2cd62fd8ada958b 0xe8a59bc1b10615 0xa643454b39894a 0x2c7259dc6a30d52) (w 0x137c34b4b3d8aa2 0x1a9c0f585e0967f 0x11345224b418d46 0x2d0e2288430948b))) (q (q (w 0x1ffe40487ff002d 0xe3c0018ad10e8d 0x284019802f0e8f 0xbe07f81010146) (w 0xc4a019c1ab002d 0x11741d140a195e6 0x1a8c2d58b3a8147 0x250c08c88348357)) (q (w 0x7be0f783be88bb 0xeea2cbc5a50b2d 0x27742c14ad187aa 0x15d41ce857693bb) (w 0x121e24384ca8aeb 0x15de35181eb0d4d 0x6a25a2ca4d06dd 0x274c2c146dd8dba))))))) (q (q (q (q (q (q (w 0x5525a4c155168f 0x99415f4b4b8186 0x2d3e3e586fc969b 0xc545a8ca3702ad) (w 0xab25aac33116a7 0x11cc12d851f158a 0xfa41f78746958b 0xfbe51b831687d3)) (q (w 0x132a5abc1151696 0x1ca41564b5989ee 0x2d761a1836a96b7 0x1852525ca4b06d5) (w 0x93c31d46158836 0x2d862e8864096bf 0x12f45b1ca6b0b0d 0x1dde5a7877696cb))) (q (q (w 0x2d3e0918521137a 0x140e28485030745 0x8ac284c5c90c81 0xdbc5b4c69916cf) (w 0x14045994b6b85ba 0x28e22b80a29667 0x2db61f681170a41 0x190431c821b0c29)) (q (w 0x5c0fd81bc96df 0xe8a5b8c1cf038a 0x2dce55c863b0c1a 0x10ec5bac9d902ad) (w 0x2de608a815496ef 0x2d2c06184db14b1 0x2df61d984ce96f7 0x160a5bfc5370a41)))) (q (q (q (w 0x1eb25c0c51f1466 0x2e0e3bd86490f16 0xfcc36f87390eb1 0x29443b64b858006) (w 0xab25c3c2ad14a3 0x2e2e0aa8b8994be 0x1dae3b589cd0b05 0x273625d8a5702b1)) (q (w 0x2e360678a5902a9 0x2e3e0e485d50b81 0x160a21bc4370b0d 0x1f263e487cb0f0a) (w 0x1c923a8c751071d 0x28b4361472593ae 0x1612516c36b13af 0x18c43514b918866))) (q (q (w 0x1db63c5876c9727 0x2e563c6874316b9 0x132a396c7450e59 0x10c23a2c4c70056) (w 0x9c2184b978866 0x2e6e19d83149733 0x131a5cec4511731 0xefa5cfc745077a)) (q (w 0x55a1dfc4311732 0x2e8e2c28ba193a6 0x16125d2c4f70b1d 0x28843614ba79466) (w 0x2ea606781549443 0x2eae20d84170b1d 0x1ec25d6cb930b1d 0xe3c339874f0f02))))) (q (q (q (q (w 0x2ec652a84ba975f 0x1aa25d9c095057d 0x2ed62ec85c103c6 0xe3a5dbc1c90b81) (w 0xb41dd474b8e96 0x171a5dcc5bf0b82 0x27942e34bbb876e 0x174435149e58b7e)) (q (w 0x2efe0f285e0977b 0x15fa5e0c1230a41 0x38c28a457f94d6 0xe3a5e1c4c7099e) (w 0x1eec349474f8e9e 0x2f1e27b8b9e978b 0x1a9a584cb09071d 0x1e2c3bd4bc98a0a))) (q (q (w 0x2f2e06782ac8ef7 0xdaa5cacb950b05 0xca41bb4bcd9386 0x2f462198586979f) (w 0x18e25e9c3b3098d 0xbac3534bd58ba2 0x16661c4859897af 0x9e22cbc1a30b2d)) (q (w 0x16ac34242798342 0x123e1c3848e8d0b 0x1a2a344c5ab0d11 0x68c2cd468b8b56) (w 0xeee1c183ba8b37 0x124213bc1a104ed 0x67c0ff4491870e 0x12361c3848c83ff)))) (q (q (q (w 0x74a249c3870925 0x68413d41d3833a 0x27ee2d389fa84f7 0x1a1a1dec3830779) (w 0x68413a46878b56 0x9ce0d0827284eb 0x1a324ffc5ab13fd 0xe141fe468d8b56)) (q (w 0x184e2d4861287fb 0x17821fdc38507f5 0x169c2f245e18b4e 0x18462d486108bcb) (w 0x28222f1c5a70bc5 0x16ac2ae4a098342 0x2b461c18ad08abb 0x173a0fbc19703ed))) (q (q (w 0x168c33945cf8b3e 0xfce1be83f28ce7 0x19c233ac5a30ce9 0x66413046718b46) (w 0x9760cc825c84c3 0x11ea303c5a10c0d 0xdfc23b447b86fe 0x11e61bf847888ef)) (q (w 0xeaa0cac1950381 0x66c2ca41c186f6 0x165606b8aaa8757 0x2812555c3af1579) (w 0x2b744a94a058706 0x97e0cc825e957b 0x7ba56eca751645 0x67c5b841ef8706)))))) (q (q (q (q (q (w 0x2dc61be8b849647 0xfa258bca75162d 0xe0c55343e986fa 0x1b7e36f8002954f) (w 0x6a2001c6db0005 0x1c240d446db8e0e 0x1c2638581a88e0f 0x6a2385c70d0351)) (q (w 0x1d241c741a98e1e 0xe3e3a6838e8e1b 0x188a387c7a30c45 0x1f2c37b46238f3e) (w 0x1bce3de86f28def 0x1be237ac78b0de9 0x1f0c3c746f98f16 0x1d363e187528e93))) (q (q (w 0x1c4a377c7c30ddd 0x1f0c31147138f86 0x1c1e3e287068c47 0x1c22386c7c50e19) (w 0x1ed43a547098f6a 0x1d4e3d087908e97 0xa38ac7a10e29 0x1e8438540038f42)) (q (w 0xe3e3d0838e8e17 0x1d3a3b9c7810ee5 0x1ce438e474f8f02 0x1b7e39c86de8e3b) (w 0x5a0cec19d002d 0x68c00b41af835e 0x67e0cf80168347 0x5a0d0c1a1002d)))) (q (q (q (w 0x21f400b41ad835a 0x1e0642580168e73 0x5a3c5c895002d 0x227400b478f9142) (w 0x1e7e41380168f23 0x5a3d0c8a5002d 0x1f6c00b47a39132 0x2600481bc802f)) (q (w 0x6f2007c00f0379 0x21fc0de40138026 0x16741c083aa837b 0x165e1c485968757) (w 0x27ea2cdc5a50b35 0xe240d147b583ca 0x1ce61bc87388347 0x1e020dec9130379))) (q (q (w 0x245c3c5478190aa 0x1e3e491878e8f17 0x1e7a3c8c91f0f21 0x249c3d0479f9062) (w 0x1e8e48d87a28f43 0x10c200bc7e3002d 0x1cc418a47bd874a 0x6c42f186408f87)) (q (w 0x2ca43e2cac90436 0x1f6e08c8b9a8f97 0x6823f1c2b51411 0xdaa413c00f0012) (w 0x106c31f4831865e 0x277a43ec3751097 0xdb22e5c5cb0b9a 0x130415f45cd8e86))))) (q (q (q (q (w 0x22563bb815690ff 0x226634b8a5d0975 0x1bf244ec3f5077d 0x45c5d447c38f86) (w 0x22963048b289143 0x10c4489c04d07f9 0x190410d8ac893f7 0xd043704a098c72)) (q (w 0x1b0c5188520970b 0x2e6e19d85410232 0x2f4a5ecc6791779 0x137c5b54bdb88fe) (w 0x2f7e4eb836c97bb 0x55a247c095091d 0xdb237dc6c30df6 0x270c34c4be18456))) (q (q (w 0x8ac2e48be386de 0x97a5f2c63f0c72 0x2bcc18b4be783e6 0x2bce2f485f50d86) (w 0x2fa637385eb062d 0x18fc3be822b0b99 0xafa2e6c5210bf6 0x2dba5f5c27101ca)) (q (w 0x9544f14bed8ba2 0x17ec1158bde93c7 0x2f7e2e886390c82 0x2ec637f84df1761) (w 0x2f625e7c2c5179d 0x28c428f4bef8a02 0x2266062889897e3 0x18fa5f9c7770a3d)))) (q (q (q (w 0x2fd611586c30bf6 0xcec08c8bf10d81 0x19242f686bc97e3 0xefa2f6ca6d0a3a) (w 0x191c3604bf79226 0x1d9e3b3836e97f3 0x1b025fdc25b1715 0x198c2a08343145e)) (q (w 0x2ec60618bb0945f 0x6725fec0c50975 0x9544f74bff804a 0x2266169889893df) (w 0x1e6a600c0c30975 0x83c601c6070e9e 0x1e563ca85ce841f 0x150456147078e0e))) (q (q (w 0x1cec5b54ac396ba 0x301637f89b11382 0x277a5f8c54117e1 0x1afa301c6050c06) (w 0x17445dc460594da 0x302623584ca980f 0x147a605c2eb0d51 0x1de2606c1170a82)) (q (w 0x2e0c28e4c0f8f56 0x304658484789707 0x304e2e481bf0b81 0x132a0efc1df0b9d) (w 0x15bc1d14c1581ba 0x29b435e456d8ada 0x131c04a84908adf 0x174c2df4c17899a)))))))) (q (q (q (q (q (q (q (w 0x2c1260dc3b11833 0x2c1634986bd0b92 0x30761eb83d30c71 0x307e31f83dd0c75) (w 0x160a610c2510c81 0xa243394c23944e 0x2822339c6930d32 0x1a5a612c3970ba6)) (q (w 0x11da0efc69303be 0x309e3258649010e 0x160a614c7c90d81 0x309a615c36b1452) (w 0x1c5c0ca4b099612 0x171c1eb85c08e2f 0x30b619789dc984f 0x160a617c29d0d19))) (q (q (w 0x10cc31c4c318a96 0x30d61dc84cc9867 0x55261bc28f04ed 0x30c25e4c398f4a) (w 0x30f62fd86429877 0xda21d4c3a90971 0x19b430182db0466 0x180e36186c10cde)) (q (w 0x30fe1cc83b1182d 0x2c1653689c11609 0x310637e8a7b1819 0x156e2af855b0745) (w 0x1b0416286610d49 0x1e143a18a6d06d6 0x2f7c21985850f1a 0x1c2438c81f697bf)))) (q (q (q (w 0x3b60768c349887 0x28825efc5d117bd 0x9e2622c54b0676 0x311e16182c1051a) (w 0x1a9a624c0eb03a2 0x176c1d14c4b89a2 0x13ec27883a2989b 0x313e2eb85be89e3)) (q (w 0x31462df83d51771 0x314e28685050745 0x17445de84b11675 0x12ac20a89ae98ab) (w 0xe642ed8b3a935f 0x316617e86a898af 0xdb262dc33106d5 0xb943524c5d8662))) (q (q (w 0xf7459d4c5f8cfe 0x9b41614c618732 0x319617286a698c7 0x1aa2633c29d0d15) (w 0xcc44ee4c6985de 0xea623983a898d7 0x1472632c67b18c9 0xcc45ef4ba7974e)) (q (w 0x31be1ed8c2498db 0x1a9a638c0c102a9 0xcf41b54c7385e2 0x31de1a4837698eb) (w 0x12e428e83e70f79 0x16fa3deca5b0eea 0xf541df4c798766 0xe340e04c7b8862))))) (q (q (q (q (w 0x20c36f8b710eaa 0x147428f801d007e 0x277a041c4bb0972 0x8c266438d83aa) (w 0x2d024efc3b50eab 0xe8a5a0c3990cfa 0x136c5fe4b718cfa 0x12e400e81c097fb)) (q (w 0x11cc04141c18976 0x1e1458287868107 0xeb460b4b058b06 0x18b41b74c178732) (w 0x2c4c325462d8d32 0x31f60748b7c9627 0x160a63fc6630d81 0x8cc37047bb8f76))) (q (q (w 0x191c156422f845e 0x320606781588467 0x97a3dec4730f79 0x1ec43384c8384fe) (w 0xa2c24d8c858e9e 0x122c07484ca8937 0x1b0c24d86bc990f 0x322620886388937)) (q (w 0x322e22585d11476 0x2822578c44b15e1 0x32361d1844f0bb6 0x1902592c44f1649) (w 0x244c51d4c8f83ce 0xe5c1ce850e9923 0x30f661e86c29927 0xcc436185eb0625)))) (q (q (q (w 0x325e1d689fa992b 0x31723e2c4110f89 0xa3c1394c998456 0x32266448a089937) (w 0x2d7a3e2c7c51651 0x1eec34c4b5f8baa 0x296c3ba8082993b 0x972041c5830f06)) (q (w 0x9543274c9f8e46 0x328e3a787b09943 0x161a652c70502b1 0x174463c4ca789b2) (w 0x32ae217852e9953 0x96c57e4cad899e 0x7445dd4caf8662 0x32c61db85c483a3))) (q (q (w 0x2f4a659c4a30921 0x32d61d984cd012a 0x32de04c809116f9 0x32e62df83e113c9) (w 0x1eb25e2cbc50b0d 0xbfc3544cbb8eda 0xebc62742ff8bb2 0xdac1458694989f)) (q (w 0x32f623984ba8517 0x292a65fc4730971 0x11cc4e64a4b8cc6 0x27ea661c0c31983) (w 0x12fa662c39707aa 0xc5a53ec51d14fa 0x1b2c31c4a35946a 0x332633f86a6998f)))))) (q (q (q (q (q (w 0x1602665c0c1169d 0x3045ad4a339466 0xe8c20d8638999b 0x33460628ac4999f) (w 0x2cca669c5d10b7d 0x1ac459d4cd58892 0x335e17d86a89677 0x1a2a66cc555161d)) (q (w 0x33763528cdb895a 0x30a266fc29d0d49 0x104c02a4ce18a96 0x338e08c851e8827) (w 0x672672c31d0579 0x1332673c029012a 0x187c4584ce9876a 0x31aa676c8bf19d7))) (q (q (w 0x12741434c6b8a6e 0x52c0ed820b0816 0x13e4266420b829a 0x102e2a58b94850f) (w 0x12761a1854b13b9 0xdb25cac2dd1189 0x28ac62e4cef865e 0xd0c4634cf18a6e)) (q (w 0x33d619d86c299e7 0x30aa67bc9d718b9 0x1b7a615c4e905ba 0x31d267cc11b023e) (w 0xa243604c7585ae 0x3172144c33d06d6 0xe8a575c33115d6 0x163c67dc5690aca)))) (q (q (q (w 0x30b629c8c2c99fb 0x33fe19582d506d5 0x22ec009800f10e1 0x33ce67988289a03) (w 0x1922681c5690ace 0x187c45f4d058cc6 0x342635889fa9a0f 0xe5c45785bf0b36)) (q (w 0x22c41ed83d507c2 0x22fa683c8bd1a0e 0x341e6838d0b8c3a 0x230432082250b89) (w 0x22fc30e88bd0c2e 0x20a419d8ce09a1b 0x198c10f821d02a2 0x14b44638ac91152))) (q (q (w 0x12ac25786ad0d6a 0x18fc20883a313f6 0x134445d85c7044a 0x187c45884311a0e) (w 0x230468685d1118a 0x22fc30e88bd0c2e 0x22dc457859b1186 0x2740db82749a1f)) (q (w 0x1ad429680f91592 0x2cac25784a30d5a 0x10441d189fb0a06 0x343c2e382250c7e) (w 0x341c45d88af0b36 0x187445e86171182 0x1340348871144a 0x22fc30f88b10862))))) (q (q (q (q (w 0x34261ce8d088a5b 0x2f9416d8be715d5 0x48c5aa863f0456 0x1aac35988c71152) (w 0x91c68088ab04fa 0x104445a863f047a 0x191468483a307ea 0x17442ea88c50a5a)) (q (w 0x2134438807b1a1a 0x10c40268a2500d2 0x134445c88bb115e 0x22f430b88c11a0e) (w 0x22fc30f88b10c3a 0x198c29b8b048a5b 0x2f9e29c8b80960b 0x2dda684c0091a01))) (q (q (w 0x27d44544b778246 0x1e3438286af1a1b 0x114445b84d10b0e 0x187c45886171182) (w 0x343e2968433117e 0x2314688c6630d25 0x166c2df85c90ba2 0x185c46088af1186)) (q (w 0x344e45f861d117a 0x343668986b31a19 0x231a68ac5f50631 0x1e1c4e08d0f1a1a) (w 0x10cc2c3878d0e0a 0x185c4608451116e 0x22fc30f88b10a5a 0x28944264d0d89a2)))) (q (q (q (w 0x343645f861f1a1a 0x1ac468986ad118d 0x13442c387871382 0x22d42198451116e) (w 0x230430f88b11a1a 0x14b629688bf0c2e 0x34364608617117d 0x17e2687cd0b1179)) (q (w 0x11cc53f45f98b22 0x30ec4004a7f997e 0x22bc59585031166 0x14b41d284d11176) (w 0x1b0c59a836c9877 0x20a40bd8800966b 0x55c0ac81150186 0x345e2f586be9a27))) (q (q (w 0x231419d8663062e 0x44c096850b1052 0x11ac061852f1002 0x29b452a84b9097a) (w 0x344c37e86ff0e62 0xecc45983a509a2 0x187445e83b710e2 0x1ac446180650a5a)) (q (w 0x1ad445486ad118e 0x344e45f806b109a 0x344a58ec4ab1639 0x22ec4578b1d085e) (w 0x14b258ec52d1a0e 0x8942e04d13885e 0x143c2e88a011a33 0x230468388bb0746))))))) (q (q (q (q (q (q (w 0x166c58e83b30c2e 0x22fc30e88bd0d62 0x31fa68dc8af0a5a 0x314c3c288c514da) (w 0x152c19d88010b06 0x4b4426882916f6 0x128c2978113026e 0x231c4548d1b073a)) (q (w 0x1ac435686b51186 0x134445d88af1a26 0x21c41d988b3074a 0x22fc30e88bd076e) (w 0x2c7445b80650a5a 0x15645f6850e9a27 0x2c7468984ab135e 0x230468388bb115e))) (q (q (w 0x187445e83b30c2e 0x2b7a58ec52d117e 0x55c45589b11a06 0x20a41158247022e) (w 0x2f5428785690c7e 0xe8c20d806b109a 0x22ec45784ab135e 0xecc30b88c11a0e)) (q (w 0x14b445f861d117a 0x197a56fcb1d116a 0x230c235866104d6 0x270465f84b90d26) (w 0x340e39d873f14b6 0xcbc46386af1151 0x3404681836d0686 0x17542dc822b047a)))) (q (q (q (w 0xe9431c863f0b92 0xd0c2a086fa9a07 0x340c2fd8609118e 0x21344558829022e) (w 0x144c0b7818702f6 0x341c268839d1926 0xecc45986171182 0x187445e83b710e2)) (q (w 0x22d4032852d117e 0x2f7237dc8c5163a 0x296c40087430f6e 0x22bc61d85030ede) (w 0x22cc30b88c11176 0x14b430e88bd0766 0x2f7645f806b109a 0x1abc61dc1ff0451))) (q (q (w 0x340e29b88c70c16 0x230c689c6ab118d 0x296c5368cbf166a 0x340c2c187830f0a) (w 0xdb411586410b7a 0x230403283a509a2 0x22f41d988b30c2e 0x22d429688bf0c3a)) (q (w 0x14dc6894d1b963a 0x289c65f85831186 0x344e39d874114b6 0x344c1b68d1b15b5) (w 0xe942688bdd116e 0xecc45986171182 0x14b445f861d117a 0x7fa56dcb1d116a))))) (q (q (q (q (w 0x8545648d138d5e 0x190431f85bd0452 0x32544544d1b848e 0x1aac3598255118e) (w 0x29b465f88c30cbe 0x1e0c3c286e714b6 0x16e468185830f1a 0xe9426886410b7a)) (q (w 0x22cc30b88c100ca 0x22fc30e88bd0766 0x12b458e88b50a5a 0x166c68c45b98946) (w 0x8f43198ac90d56 0x22ec68383a30b72 0x22f468d88ab115e 0x22fc30b88c10c3a))) (q (q (w 0x230a2dcc52d00ca 0x340414f8b0504d6 0x175411e82c5118e 0x18e431f8be50daa) (w 0x2b6c45b83290b72 0xedc43884d117ba 0x12bc56f8b1d116a 0x22ec68383a3095a)) (q (w 0x22f468d88ab115e 0x22fc30b88c10c3a 0x231437d852d00ca 0x1bee216852c84d7) (w 0x182459985b9116d 0x22f45ea88bb115e 0x230437d826b0c3a 0x5422dcc8bf0c2e)))) (q (q (q (w 0x2ac45488290256 0x144463683290686 0x341c2be853717be 0x22d403288710766) (w 0x90c6808adf163a 0x231c11e852d076e 0x16e4504841d073a 0x190412388ab17aa)) (q (w 0x9ac30e88bd0ba2 0x22fc30b88c10df6 0x2a260618a888b73 0x16e445b850b1002) (w 0x1bec135806b109a 0x187445e83b31166 0x14b41d284d1117e 0x7142e0426b99da))) (q (q (w 0x123e251848e8a5b 0x34222dccca30ce5 0x7940e946739176 0x2b6e0e282288df7) (w 0xaba56fc11702ad 0x19841628649158e 0x1332582c6a30d52 0x2b9258ec4c719ce)) (q (w 0x16fc2e385c9037e 0x24c01181a097bb 0x6c411e8aac992b 0x103620684649947) (w 0x1332527ca4f06dd 0xed45988d019966 0x340e04981a09663 0x133c26583d50779)))))) (q (q (q (q (q (w 0x34260e682c09a0f 0x293a68cc4150a5d 0x29e418a4a4f859a 0x346e1d985c694f3) (w 0x133a68ec5611069 0x96c3264d019a02 0x347e55989888c9b 0x25e2690c25b0555)) (q (w 0x348e2d285a718f2 0x2b4e1c0859d15a5 0x1712692c24b18ed 0xf5c2664d278766) (w 0x1b4c6334d2987c2 0x9401385c68da7 0x34b633186949a57 0x280c64b4d2f9382))) (q (q (w 0x3945114d31872e 0x3ac6814d3381d6 0x1afa69ac2c1057a 0x17442e04acb9596) (w 0x142621985089a6f 0xff269cc3af1479 0xf5c5084d3b881e 0x34fe1ea8a109a7b)) (q (w 0x18e21b0c6af06c1 0x33c25d4d418bb6 0x35161a188389a87 0x20ca5c3cb8717f9) (w 0x351e4678857022a 0x237c43381151081 0x352e0f386a49a93 0x208a6a6c0cf16b5)))) (q (q (q (w 0x243c74d4f96ba 0x209a6a8c985001e 0x7fa6a9c23f0472 0x21d26aac2290422) (w 0x355e46c800f0012 0x240cf819d0451 0x2ffa6acc1bd001e 0x2e025ffc2290092)) (q (w 0x4c6ab4d5b88e6 0xc9c35982769aaf 0x35660098d589abb 0x14a629484a50921) (w 0x2184004800f0f01 0x1a526afc8610026 0x4c43c4acb9596 0x7e40fe80091ac3))) (q (q (w 0x3c6b04d6391ea 0x2b226b0c8f50012 0x359631d8641082e 0x67a5f8c66317e1) (w 0x8f411481fb00ce 0x1eee3dd86969acf 0x78c14682b30605 0x35ae61383ba9ad3)) (q (w 0x8a2372c6e50f7d 0x171a6b6c1e703c6 0x182c6514d6f874a 0x10ec222893a9ae3) (w 0x14dc29c88469ae7 0x35de1f68b9a9aeb 0x35e642284e90ff1 0x35ee4b284e9101d))))) (q (q (q (q (w 0x19026becd290bc5 0x14bc35b4d7f8146 0x10b426743fb87f6 0x235429c882a9b03) (w 0x361633187ba9b07 0xb0a6c3c0ef14e5 0x14dc5c04d898396 0x32d43508c789b17)) (q (w 0x363e24083a29b1b 0x259a6c8c3230585 0x35d66ba88370a96 0x3402586cb0d1279) (w 0x24c6ae4d018d66 0x1dac65e4d93864e 0xe5c1cc85788ed7 0x2aee6ba8aba9b2b))) (q (q (w 0x365e265874501e5 0x3666359859b0b81 0x116622c845f0745 0x117e121823d1abd) (w 0x366e30e81cd10c5 0x1a9435383e1177d 0xe645df86a89b3b 0x367e6ce868b095a)) (q (w 0xaf26d0c39d08c9 0x12c0ff4da38442 0x369e0d88d6d1b4b 0x30921a6c34d06ed) (w 0x30961cc83910146 0x218a6d4c0a30b1d 0x78c2e08dab8c3a 0x215435488650b36)))) (q (q (q (w 0x36b62bb86770bba 0x1b526d7c67d0aed 0x21925d6ca3d175a 0x2ef46d8c8630c3a) (w 0x36b66d68d5f0cfe 0x331a6d9c5d11b61 0x36b442a8861135e 0x1b146a54cc79b66)) (q (w 0x1a926a5c6390c82 0x18241d1867d1b4e 0x218442a845f0c76 0x1abc6af8d4b07b6) (w 0x1a926a5cdb31b5a 0x36d633f86d5052a 0x11cc062825b170d 0x21a442d884d058a))) (q (q (w 0x1aac3568c5f0d4a 0x1fec42e867f109e 0x13c46298b3310b2 0x331c6a58db50c12) (w 0x21543578dad1b66 0xfb42904b8790c2 0x352e23083a2998f 0xb0403280691a05)) (q (w 0xf842f24dad857a 0x36de35081eb1b67 0x17026dcc53710b5 0x137c44c4dbb8bb2) (w 0x2a342e88daa9133 0xbac63b4dab90ca 0x284420789fa9b7b 0xd7c36a4dbf877e))))))))) (q (q (q (q (q (q (q (q (w 0xbac15e4dc18ada 0x37162398a7c9b87 0x17926e3c02d1639 0x137c4084dc987ba) (w 0x136c4b94dcb89b2 0x20326e5cdcb103e 0x119a6e6c94509d2 0x163c6e7c399073a)) (q (w 0x372c6e689529ba3 0x374e14982bc9b9b 0x1afa539ca731445 0xf5c5cf46e98dd2) (w 0x136c40c4dd5898e 0x136c4b84dd792da 0xd641bb4dd9903a 0x12c1144ddb8472))) (q (q (w 0xaf404982789bbb 0x107402a4ddf8582 0x33966728dde9bc3 0x11cc65e8cbb0c9d) (w 0x378e2ee8d649977 0x379626383d70d51 0x1d6255ac0e51569 0xe7428847598e3a)) (q (w 0xe242cd4511872e 0x339e1c38ce68b37 0x1b4a247c4c1091d 0x26429446d38962) (w 0x11e02384128a53 0x2efa209c5a90c29 0x3bc69946158b4e 0x209e0098826977f)))) (q (q (q (w 0x35c2699c44f1a81 0x3c46c44d418372 0x315e1cd8c569ae3 0x2b4a662c3db1989) (w 0x13ec6f24ad38336 0x30461bf8c109b13 0x31225a0c3a11681 0x168c6424c49800e)) (q (w 0x36765598d9c990b 0x378a6e0c1b91b81 0x6e45b94de38362 0x22761cb889c96e7) (w 0x3e22e5c59f0b95 0x209a07bc0f7000e 0x13ec60b40f9837a 0x340635a8d00904f))) (q (q (w 0x328a59dc6ad1675 0x23646ab4ca38372 0x37960e58c469aaf 0x279e65f866313cd) (w 0x379e29c81191ab5 0x1bea6f4c30906ed 0xdda6f5c02d0b7a 0x35646f6c2e106aa)) (q (w 0x250421d87f69bdf 0x1f5c21d88329be3 0x377410a81fe9be7 0x1ac442d4df58452) (w 0x37e617083769bef 0x37ee17382e11ab1 0x18ea6fec3971591 0x18ea6ffc5a70b52))))) (q (q (q (q (w 0x11ac32f4e018d9a 0x10b42e34e038cc2 0x381e2c3885c9c0b 0x2ab2704c65b1a55) (w 0xb02705c1cd0386 0x37f42f14e0d8046 0x383e0e68d9c9bfb 0x394708c2710585)) (q (w 0x383e70782c09c27 0x179270ac04f17fd 0x2a3a2f2c5c1184e 0xaf270bc5c9074a) (w 0x198c6704e19992a 0x119c2c74e1b8676 0x119e1cc839d094a 0x1a926fbcdf710d1))) (q (q (w 0x72c0ce4e1d8ba2 0x2aec53f4d359a6a 0x1fac21e893094ff 0x1a40328780887b) (w 0x388613282bc9c3f 0x2400780130f41 0x35ac2e34e239312 0x288c5df8a749ad7)) (q (w 0x166c2f24bbf8016 0x389e0ba89709c4b 0x2544714c66312a9 0x18e420e8a089c57) (w 0x38be21987ca9c5b 0x50a718c4a70995 0x2440794e338122 0x38de0e182bc9c6b)))) (q (q (q (w 0x38e66068a310d81 0x38ee22a84510319 0x38f61a483471ab1 0x2c026dec24b1b79) (w 0x38c15f4b01849e 0x3c00981a29c7f 0x1792720c5a50012 0x98c07c4e43839a)) (q (w 0x391e009819c9c8b 0x31da724c1bd001e 0x129c3454e4b8472 0x269433189a09c9b) (w 0x21142a089649c9f 0x210c2a089629ca3 0x395633188c49ca7 0x395e17d823f06ed))) (q (q (w 0x31ee63d83830861 0x98c1934e598b1a 0x4ac1934e5b869e 0xafa72fc34b1cbb) (w 0xa601481c71c8a 0x1e020e3c59b0b8d 0xf545904e618092 0x2c8626584cf14ea)) (q (w 0x32f2731c58f10b9 0x947064e6589be 0x9bc131868a9c1b 0x39a6306863e9ccf) (w 0x9b41938091057d 0x39860118e609cd7 0x3592736c1e90bc9 0x3a415f4dfd9bfa)))))) (q (q (q (q (q (w 0x39c60e682bc9cdf 0xafc16081c91c89 0x39d666e8c0a9ce7 0x19845eb4e778bba) (w 0x39ee11f8ada9cf3 0x1aa273ec13d17fd 0x3a063528e7f99b6 0xb4c26f80c515c9)) (q (w 0x3a0e17d86a495cb 0x35aa742c0ef1a11 0x312662481cd00d6 0x96c1564e878b36) (w 0x1ba6374864a9d13 0x1a9474182f51c81 0xb941778e409d07 0x3c00987fe9d17))) (q (q (w 0x3a3640a8009102a 0x4c00780090f45 0x240cf4e8f92fa 0x244414e918026) (w 0x3a4e49a8013001e 0x27d474ac115106d 0x187446d4e9782ae 0x91c1144e9991ba)) (q (w 0x3c004819d033e 0x1a3c68f80131d37 0x29dc1aa8359037a 0x3a7e3d586fe9d3b) (w 0x29dc2ee86c90d49 0x19dc35246c99d3a 0x24c41f689568cef 0x3a560918e949d3b)))) (q (q (q (w 0x1e2a750c3710d91 0x54751c91b0c3a 0x3a9e00580111d4b 0x176c2e886a1175a) (w 0x18ea754c5a70d3a 0x3a847548eab86ea 0x1b446d44ea18d92 0x182459986a30cfa)) (q (w 0x3a8430581bd0b52 0x1b4636482f505f6 0x1a742ed83711759 0x18240de8b330da2) (w 0xbd475085a90c16 0x2d3a368c6c905f6 0x6f474d4bad87da 0xbd42d4860b0026))) (q (q (w 0x356274dc6c905f6 0xbec17a82471bfe 0x1ac0c64ea18d92 0x546e0807508ca) (w 0x3ab60e98ddc9d53 0x33444a54eaf835a 0xe542528eaf0e8a 0x14c441e85730232)) (q (w 0x1e2a2b9c95d117a 0x15cc6e0800b0022 0x32ea2b9c993102e 0x164c51184db018a) (w 0x223c43884c704b6 0x246c404888b0f1e 0x3abc6ee83870706 0x2ff441c4cd183a6))))) (q (q (q (q (w 0x2b1439581190eda 0x2b1606284731d12 0x2ff60df81f10451 0x1602758c61d1299) (w 0x255c39584db144e 0x3ac40628ac51d12 0x136c519851e8b03 0x22cc45b84730232)) (q (w 0x16062c088b51052 0x46428f8c0f0c9d 0x2034239825b0b26 0x203c40088190ff2) (w 0x18744cd45818b02 0xe8c25287450b02 0x15cc668800b1b82 0x14c42198c1f0372))) (q (q (w 0x32f22b9c63f082a 0x15fe06284db0afe 0x16060058b390e89 0x16040e98ddd10e9) (w 0x22a4469857f11a2 0x15cc47088d51006 0x1ab429884151d52 0x1a8421986af0daa)) (q (w 0x307c31f869d0ba2 0xbf417582c50c76 0x6e436886c905f6 0x3a841ac86ab0496) (w 0x333445945739d36 0x304406457f901a 0x14e44454581819e 0x4c004879f111e)))) (q (q (q (w 0x244474593801e 0x31c2364c00f0026 0x32fc45946d18246 0x22f42df8c79074a) (w 0x22d430f861d1162 0x1e343968d21117e 0x1d162c3878314b6 0x233c46d8c7911a1)) (q (w 0xabc30f861d018a 0x22a42c3878d0e5a 0xb143a288dd1006 0x264c63c89508e8b) (w 0x187c30e80c5127a 0x230c4cd881d055e 0x161c3c6872d0e8a 0x205a3a2c2c50b36))) (q (q (w 0x187c30e880b18f2 0x28ce2cd84e91032 0x187449f8c79136d 0x371a562cdcd0c3e) (w 0x267259cc0050016 0x1d146e68a33158a 0x24c23a2c1bf0b36 0x2b1663c8a338c3e)) (q (w 0x13446e68b3903a6 0xe9465f8944981f 0x940e985bf158a 0x3484395876d181e) (w 0x25b44b88957116e 0x6fc179874511aa 0x37ec6d38df51ab2 0x1d162d482c50b36))))))) (q (q (q (q (q (q (w 0x2b1608c81231045 0x2b146908a5f18e1 0x22c4467893d181f 0x3346548861f1016) (w 0x33446e3c61f125d 0x3a6e08b882a99a3 0x22fc4af8c0f10c9 0x33444cd88dd1032)) (q (w 0xb142cd85c1037e 0x334601281d2981f 0x30c4684ea183c6 0x22ca754c803109e) (w 0x3ac62c088010186 0x11446078ea11be9 0x61c0ba81811bf6 0xdd432084330e8a))) (q (q (w 0x15cc75585a90c16 0x1d1635586ad0d5e 0x1e2a364c9690d91 0x25e400780130012) (w 0x1d14700837692d3 0x37ee0c38818981f 0x303a6a8c0131aa1 0x33c1574e01848e)) (q (w 0x3aae08a8c709d43 0x2c82759c4ad13fd 0xb341b54b21817e 0x35c070819e9d6b) (w 0x3ae625686849d6f 0x250a326c4730c99 0x19846254ebb8d5a 0x16ac2d386a29897)))) (q (q (q (w 0x267c4fe88f89d7b 0x275e4eb89fc9d7f 0x38e61a185411c71 0x2ad60308ab51a69) (w 0x148259bc1b7166d 0x3ac45fd4a35946a 0x185c4a74ec19166 0x182c762c94d1d87)) (q (w 0x3b262a1874e9d8f 0x31725c2c33d1709 0x150c3a84ecb8e76 0x139421b4ecd8a8e) (w 0x3b262a38ec8886f 0x2eea767c6451bbd 0x7347364bbb839e 0x6c0ca4e6d9432))) (q (q (w 0xb4416486e09da3 0x3b4e0958a228593 0xb0a76ac0bf02a9 0x1c4c0ca4ed7817e) (w 0x161200dc01b0db6 0x181439e4ed98a6e 0x1d7c11884468c0b 0x13943a8874b0dc2)) (q (w 0x19bc336820d0bfe 0x2b0436185850b06 0x1d04513873d14da 0xfe467345ff86d6) (w 0x151c3e98b088e97 0x1cec27084e50a6e 0x1d7e1b58a4b1582 0x2512584c1351445))))) (q (q (q (q (w 0x47c36b4edb82f6 0x3b7e28586a69dbb 0x35926ddc1c51b75 0x18fa770ca15042a) (w 0x8f43c44ee388c6 0x18744a54ee58486 0x1d9433484769dcf 0x48c67c864b0c9e)) (q (w 0xc5406380cb0be6 0x1cbc3e98e890626 0xcc41b5873b148e 0x14c4587476584b6) (w 0x26c44fa4ee989a2 0x1aa433c8b729dd7 0x8ac5418e1d1aca 0xdac1b682c514ca))) (q (q (w 0x253c4a58eeb0e76 0x1ae448486170c3a 0x250c4a688ed0662 0x2532776c8590d62) (w 0x254444289070eca 0x1d9647688591166 0x170462982251401 0x18744a78a830d52)) (q (w 0x25342cd8ee70c2e 0x299416289091292 0x3bb43b282cd101a 0x1d9645988ed11a2) (w 0x2532776c1bf0561 0x1ac4964eef9dce 0x3bce4a6861f1de3 0x17be36185ef0a41)))) (q (q (q (w 0x3bc23b2cef30ec9 0x3042778c94f0c36 0x2d1c4de4ef58796 0x125c77a4ef78a6e) (w 0x147c2c185850802 0x1ec53d878316fe 0x27d451186fd1362 0x48c4a3806500d2)) (q (w 0x2fbc0514ef58a6e 0x3bee1ab87889df3 0x24b277ec1bf0451 0x253430f8ef59dea) (w 0x1b0c77486989dff 0x17242e885fb12a6 0x251422886410c7e 0x3bac3db87c71dfe))) (q (q (w 0x18744a5861f125a 0x253430b894f048e 0x60477f89449dd3 0x254a780c33b106a) (w 0x190440685d105a6 0x3bfc4a28451030e 0x252c1238f011dd2 0x185c30e892d129e)) (q (w 0x3ba64a688b30c3e 0x2d8277fc70502ad 0x3ba44a14f0188a2 0x1d9446886450d62) (w 0x1f40524ee990b2 0xf2c334866b0812 0x1b04361814b02aa 0x1be438185850b06)))))) (q (q (q (q (q (w 0x3bfc399878d0fa2 0x20d408a854b062a 0x251c48380fd02f2 0x29630b894c80fb) (w 0x3bea0a5c2471d89 0x254c6f1818d06a6 0x2d6c16282d314ee 0x1f44068eb100be)) (q (w 0x96c42c86b9128a 0x253c30f892d1166 0x28203ec94d0c2e 0x38ac37486bf0be6) (w 0x3c0431f89530bf6 0x253c4a5807d08a2 0x187c30b861d125a 0x96c35c814b129a))) (q (q (w 0x1f646888b312a2 0x253c53b82c50afd 0x20d40bc894d0c2e 0x216403e83290676) (w 0x2344459895104b6 0x1a9a03ec7651dd2 0x3b62050c67b05ea 0x1874541457f888a)) (q (w 0x1f6779807c8cd7 0x1b5a374c1bf13f1 0x1c0c0ab46f98196 0x2d4e08a8b528ecb) (w 0x14dc61c4ed98676 0xa3453b4ee98246 0x26c40ab4efb851e 0x18740e2894a9e07)))) (q (q (q (w 0x2552782c94d1bea 0x1902783c07d0d56 0x1bea1efc3e307be 0x7147774f09804a) (w 0x3c36522858e9e17 0xc54787c1231d75 0x23b41b6873b0e5e 0x8ac459895104b6)) (q (w 0x126433a4f1190b2 0x1ab44fa89428ceb 0x6a789c9b112aa 0x27e474485b303b2) (w 0x251c4a98a650d2a 0x22cc4a8825b110a 0x6e476832b065a 0x252c2e080a51505))) (q (q (w 0x3c562c881bf0b6e 0x32c569811f02ad 0x3c4c39d4ad3818e 0x25343198ec29e2f) (w 0xac2761c6d50d4a 0x1f4c3258f1515a6 0x254412d89b1148e 0x1f9c26889f095a7)) (q (w 0x7a4120894f0d52 0x3b1278ac9450486 0x3c543c44f19847a 0x19fc56987831e32) (w 0x29941658ec30cc2 0x22cc78b836f058a 0xcb4194822b12aa 0x21640bd88ed0656))))) (q (q (q (q (w 0x19aa569c9551e22 0x3b0e352894d0c2e 0x1b144a68a151dcd 0x3c56052894f1e23) (w 0xdac1628a651d86 0x2344789873b1d87 0x3c4e476807d12aa 0x1e2416280b5053d)) (q (w 0x37d40df8f0b1a42 0x2d646886d51d8e 0x2d43308f150035 0x1cec39f8a471382) (w 0x22cc4a8807d12aa 0x27d200dc32911a2 0x1cac4a18f0b8e06 0x2d646880b50d5a))) (q (q (w 0x252c2e9844f0c81 0x187c30e83a3125a 0x18243c4894d0d06 0x3b1448489491e0a) (w 0x3b1e03e89551d8e 0x289c3a785350b09 0x8c43df84e50352 0x1f9c24a8695139e)) (q (w 0x2bc42e4836f128a 0x2994219845108aa 0x3c4431f863b12a6 0x187c30b892d129e) (w 0x3b1c356894d1286 0x241c00d80b50cc2 0x24244428949128e 0x22cc4a8807d12aa)))) (q (q (q (w 0x3c4c195832d0652 0x234456988d111da 0x6e783885900fa 0x1e2205acbe111d9) (w 0x3b0c4aa44958c16 0x1cbc39d80b500fa 0x22cc4a8825b062a 0x23b441a832f022a)) (q (w 0x3c1c42c801b11a2 0x20d43558ad28037 0x1cec3978315022a 0x23b44aa822b06da) (w 0x1f44688f1310b2 0x2d600d825510b2 0x54436a81771bc1 0x25c04681b70526))) (q (q (w 0x1aac13d8275001a 0x2d4194832f106a 0x1f44aa88d10036 0x3c1c4a8401b91da) (w 0x2d645988d104b6 0x9ee08a87c31d55 0x1f0e4a88f0f1d81 0x1cac38189bd1d75)) (q (w 0xb3478389511d12 0x234400d880d1d62 0x23b403e89551166 0x3c2c399401b90b2) (w 0x250c091831515a7 0x55a5f0c8590ac2 0x176c6bf4de1822a 0x2f845a988349d87)))))))) (q (q (q (q (q (q (q (w 0x3c0c39d4b5390b2 0x13aa763c12317c3 0x1e0c28f858308e2 0x27d437e89b114f6) (w 0x6a43b9871112a2 0x299416782cb0a1a 0x22cc4428947058a 0x23b409183c101fa)) (q (w 0x8c41f6844688e3 0x6a4117875d03ee 0x1d3c3a8870d0e36 0x161402084970802) (w 0xc645e0851f0b06 0x26c43988a7b0f06 0x11c41b789f50dfa 0xf044a281231d8e))) (q (q (w 0x15842b6856b1286 0xcb4197832b106a 0x25244a3890716a6 0x21644768909110a) (w 0x125c1c644478a62 0x147c1548583065a 0x3ad467f836f0802 0x30e453d86e30f06)) (q (w 0x1bf437f89b11d8e 0x251409189bd169e 0x15b42b589430782 0x25244a389070ac2) (w 0xb342988909110a 0x20d4197827a8553 0x111c4068eb10552 0x22cc46880b50036)))) (q (q (q (w 0x2164476807d12aa 0x2d635589508037 0x117200dcef30035 0x254412d83150d5a) (w 0x1cbc57f427b8d56 0x61c40642a98e76 0x3b0405a438d85a6 0x52e0a5801a816b)) (q (w 0xddc16286ab0f85 0x2554468835b02f2 0x2d2223c01b00fa 0xd541bb82c505e6) (w 0x1e345c8863e88e3 0x45429c8eff1e0a 0x250c30b894f11a2 0xd643c486ad129a))) (q (q (w 0x111c41a811508e2 0x255400d814b128a 0x125224bc8d100fa 0x1b9434a44959b4e) (w 0x18fc33084330ac3 0x303c30585c90daa 0x1e2429c8617129e 0x1ab44a68da71286)) (q (w 0x11c424b8377058a 0x23442238835022a 0x52c00d807d12aa 0x3482223c953128a) (w 0x11c60df85c915c6 0x1aac6fa8c0f12a2 0x2946e686d5129e 0xddc0b68abd0532))))) (q (q (q (q (w 0x125e4a988d106aa 0x250c39985391845 0x5b46e686ad04f6 0x2344194835b106a) (w 0x6c2238859128a 0x9ee459807d12aa 0xddc0b68da7060d 0x111c42c849704f6)) (q (w 0x6c03e89551166 0x2d44aa427b8296 0x22cc4a9838d00fa 0x60441a8115030e) (w 0x234442c827b0036 0x9ee00d827b02ea 0x9ec03e86cf12a9 0x3aac68e8942888f))) (q (q (w 0x160c3c68705137a 0x22cc4068eb11b9a 0x2f0224bc9450a62 0x1b9c3ba825b1a2a) (w 0x1e343c18951129a 0x10cc4a185850d56 0x182c60f863f0ab2 0x3b1429889091292)) (q (w 0xbe441a8789022a 0xddc24b817905e6 0x255445988d1088e 0x9ec0a5801b00fa) (w 0x1d147784447928a 0x1e1c4e086990b92 0x5b455e8dcd0b06 0x111c42c86cf06ee)))) (q (q (q (w 0x1f44aa88b3128a 0x14c40a589530036 0x2d442c414b84f6 0x11741c68175030e) (w 0x9ec0a5856b0aaa 0x1f44aa88b311a2 0x3b1205ac9530036 0x255400d80b50ae6)) (q (w 0x10cc5ea401b80fa 0x134435f85870bf6 0x2a0c70e86a90cc2 0x2ef203ec94b129e) (w 0x1afc2c3866109a2 0x285432085fb0866 0x2d64a5894f1506 0x359435484ad16e5))) (q (q (w 0x24244a78a831c3a 0x106c1d1414b9296 0x3b7213dc63f1572 0x31c37c438d8236) (w 0x125e29b86c0888f 0x2bc22acc7490755 0x19d432746cf8cfa 0x1ecc1d586758c96)) (q (w 0x1b9636d86e10e92 0x9ea37cceb110b1 0x13442c7427b8956 0x1d1622886408e37) (w 0x48c2ff85ef15d5 0x250c30f86170a6e 0x251c48386b1129a 0x29b439d8775110a)))))) (q (q (q (q (q (w 0x2344198836b0e7a 0x25322ffc953128a 0x29b418b86c30bd6 0x2d7439d873d0e5e) (w 0x20340b1883508ba 0x25144a185371856 0x254c35888d10662 0x11764aa85ff10b2)) (q (w 0x1e4c2f385af0755 0x270476486bf0d2a 0x1cf439f84e514da 0xdac5608a4b0ebe) (w 0x1d761988ac08bff 0x251419885ff12a1 0x38ac483894711a2 0x11764a9895508ba))) (q (q (w 0x1ac430f8ef51285 0x251432288d1129a 0x34d22ffc95510b2 0x2fac00d890900c2) (w 0x1174162801b0bfe 0x166c0328d6a8bff 0x342415e80df1a06 0x6c4848eef039a)) (q (w 0xb1416e880d0bfe 0xc5a22ec95308ba 0x1d7e53685ff8bde 0x1dce17282ef0f11) (w 0x13ae386877109d5 0x18fc320860d1899 0x1f0e22d8d4a8f27 0x2146414abd8f26)))) (q (q (q (w 0x1f2571c3170626 0x1d045368a270c3a 0x8f41b687730e7a 0x255419889450456) (w 0x189400d845d11a2 0x289c30e80b480fb 0x251439e874114da 0x18740a540b58662)) (q (w 0x1f405a836b058a 0x23444aa8331129a 0x1f6762862508ba 0x342415e8ddd1929) (w 0x1f447640b5839a 0x36741498d9e80fb 0x1176216863e8297 0x1f02575c60b047a))) (q (q (w 0x373405f8699194a 0x1e2414682e30586 0x28642e385c915d6 0x1874496894b039a) (w 0x25342cd8da70c3e 0x254c00d82c50d56 0x27bc18a4aeb90b2 0x1cec4d8872f137a)) (q (w 0x340a4f7c12306da 0x166c2e383b700ca 0x8f4121878904ce 0x73468480b5057a) (w 0x187c30e892d1296 0x6c4848aeb129a 0x2d4e6ee8c3a95d7 0x3a1a575caeb129d))))) (q (q (q (q (w 0x6c30e894b0d56 0x2bae03e8aeb129a 0x289c2c285391d75 0x20d4197836b0e82) (w 0x307c34e84331b82 0x3b9424a863b0c7e 0x242416282e50ee6 0x317a24ac01b11a2)) (q (w 0x6c4a78ee50cd6 0x2d4773466b929a 0x6c484894d0cd6 0x2514575894f092a) (w 0x288a03ec07d11da 0x1aac2cd449581aa 0x6c6d381cd0bca 0x1f6052807c8cd7))) (q (q (w 0x4423b9c1eb176d 0xa5415e4aeb817e 0x99476b4b91851e 0x288c1158ee5143a) (w 0x1ac034822910b2 0x24b454f806503fe 0x1f430b861f129e 0x23b446889550662)) (q (w 0x252c4a6801b039a 0x23425dbc94d0c3a 0xa4c36a4beb9dd6 0xaf46ef8e6d0c66) (w 0xdbc19482c5016a 0x303e50c81cd06da 0x34ac31f84511ad5 0x8ac05a8df50cd6)))) (q (q (q (w 0x7346138a3d181e 0x1cec3558ee70b36 0x24244a4894d17d6 0x250c5db807d0036) (w 0x31244a5407d91da 0x253403e88590c3a 0x6c5db86ab0b36 0x286203ecbb70d5a)) (q (w 0x185c30e894b1506 0x25345db86ab0b36 0x377a03ec01b00fa 0x2abc4c7466b8386) (w 0x187c49e494993e6 0xb3c4144a839336 0x1b6623986d8976f 0x2fae4d5853712c9))) (q (q (w 0x1edc1b586bb0d2d 0xd3c1a88672981f 0x30ee30e87a29847 0x18744ce4c498f16) (w 0xdec1bf84be989b 0x161c2218ecc9907 0x33fe118836e992b 0x2e245d44d1d8596)) (q (w 0x10fc3a74d35819e 0x11602281509a97 0x28526cec3431065 0x3202736c21d042e) (w 0x1b8c7764e87968e 0x185c4b04ebb8dfe 0x187c30b893a9d83 0xf8e1f180369d8b))))))) (q (q (q (q (q (q (w 0x35cc3f284390fe1 0x2d2608b8b488873 0x399a6b9c5d90b89 0x10ec4974ec78962) (w 0x3b5e2c185870a6e 0x200276ec5370ed5 0x20125cacae7172a 0x1fea573cae7162a)) (q (w 0x2c5625b8eb1018a 0x202c773c61f1031 0x6f40078e909dd7 0x19fc17b86a69d23) (w 0x228429c8b469de3 0x3bd61d28cbe9de7 0x35425a4c5391691 0x67415e4d51930a))) (q (q (w 0x3c0e62689949dff 0x3c163fb85370fd1 0x26926dccdb910d9 0x2582783c8410686) (w 0x1d42785c841022e 0x2b7a2a2c5490a8a 0x3a1c13545498e0a 0x4644194f0f89a2)) (q (w 0x7246ef4f11925e 0x168c2cf86929e27 0x3c5e2e886a89e2b 0x3c664a180cf1169) (w 0x1af43608409041d 0xe241c185be841f 0x3c7629b8a389e37 0x3b4a78fc5391085)))) (q (q (q (w 0x2e147664ed3825e 0x1400381469e43 0x3c9609188a89e47 0x377a793c67d0d4d) (w 0x68477f4f2983ca 0x30ce2e48c329dff 0x20fa795ce670d4d 0x1e02796c83307da)) (q (w 0x19ec3534f2f81aa 0x136434c4f3185ee 0x543c54f33859e 0xd3c6af478b8022) (w 0x17f449d4f3586a2 0xd3c3c44f379272 0x2ede5db88449e73 0x3cee45882cf127d))) (q (q (w 0x3cf633982cf1c45 0x3c00480130f21 0x96c239864e9e7f 0x18ec10e8d649e83) (w 0x267c29b895e9e87 0x3d1e33d86a49e8b 0x2f527a4c5391059 0x87431d4f4b8c12)) (q (w 0x4841f885229e9b 0x24e41d4898e87e3 0x3d460bc883e9e9f 0x26727a9c5490ef9) (w 0x3d564cf89990ae6 0x3d5e29c87a515bd 0x3d6647289f510d9 0x222a7adc24b06ed))))) (q (q (q (q (w 0x3d76009800f0012 0x9461bb82510319 0x24fa79fc9811e7d 0x238a7afc80b09d2) (w 0x3d727b0c9650246 0x13a4471495b92b6 0x1fd427487d49ebb 0x160c2c28f5f0876)) (q (w 0x3d961728cc89ec7 0x3d9e41084e91355 0x2d2a7aecf5d1005 0x2de27b4c80b1a8e) (w 0x14dc6f84f6b8186 0x3d9a7b6c5870b06 0x25527b7cf630a6e 0x3db27b8c82109b6))) (q (q (w 0x38ec31f4f6d9ede 0x3dce26d88169edf 0x3e27bacb911bbd 0xd4c4ad4f779a3e) (w 0x3bdc497495b86ae 0x295c4de4ef7919e 0x12b42654f79997a 0x259c6bd8ed69ef7)) (q (w 0x35ee7b18f6d1e0a 0x3bda76bcf5912cd 0x2f5a77bc9411ebe 0x21fe329865d10fe) (w 0x3c1635285bb0cbd 0x3d66263869b0b7d 0x3d6426185bd1815 0xafc6e18f050ca2)))) (q (q (q (w 0x130c2e3465190fe 0x16f42674f058572 0x2f5c3528f050582 0x21fc328865b0caa) (w 0x92c7a683768ca3 0x28ec208863e90ff 0x3ba44cf4f059922 0x13327a6c8dd12be)) (q (w 0x10542b84f599972 0x3dfe1ce85149efb 0x3e0607480f10345 0xfea7c1c6171339) (w 0x14ba1fdc59b1a36 0x190435b84298852 0x92c1fd8d071afa 0x12ac1d0839d01f2))) (q (q (w 0x133c26583d50a2a 0x1c00680970136 0x19021d0cc470586 0x348c7ac43fb8b7a) (w 0x1d2c51d4f598766 0x27946e48bd3187e 0xecc6918c791972 0x3d623a5c5e50b5a)) (q (w 0x6cc78949e58b5a 0x3c4e2d385be9a47 0xddc0d981c919c9 0x39da7acc2e7049e) (w 0xdda73bc2e70366 0xecc2664f85863a 0x3d6e1ac8f5a9f0f 0x3c0de80091c8d)))))) (q (q (q (q (q (w 0x133c1ea8514837b 0x360c4694e478996 0x157471886889b07 0x194617586509c63) (w 0x93c7c4c5d51ac9 0x10444fd4f8b8362 0x1b527c7c63f1f1b 0x130c5684f918cc2)) (q (w 0x3545a64ad18056 0x38fc32e84ca969b 0x367c6ef4f9381c6 0x26f441b4d9f9566) (w 0x7a42e04f9596f2 0x12a408841c98392 0x2bb60d88aec8953 0xfe61c283f91dfd))) (q (q (w 0x37c66f8854b1be5 0x3e5e40d84db129d 0x25327ccc3d912c1 0x311441f4dd79bae) (w 0xadc54e81ac9f37 0x1ac70f4f9d81ca 0x39860b08e609c3f 0x2cea58ac2a11629)) (q (w 0xe6c6124b3b9d7a 0x2efe0088bbe984b 0x39da44ec3931139 0x37fc5564e778ae6) (w 0x31861cd8c60955b 0x300a233c4a308cd 0xe647614c038b42 0x3e760758f9c9d87)))) (q (q (q (w 0x1e4a553cdff154d 0x6e455e47938372 0x39d61758e74957b 0x52a757c1b11d5d) (w 0x3c542dc414b9566 0x39860488e608b73 0x31825dfc015177d 0xcc44eb4c6187b6)) (q (w 0x3b0e1c88ec293af 0x2af213dcdff04f5 0x37c42c14abd849a 0xe646d04df18b0e) (w 0x3ac072819e9b43 0x248465f89069f3f 0x8547484fa186f6 0x2f9e08c8be69f47))) (q (q (w 0x3ca27d2c60b0c7d 0x3ca66be81b305ce 0x17b27d3c6211261 0x2d5a2f6ca7b0f52) (w 0x4644234fa98676 0x397e1368e5e9f57 0x3eb61a483471c45 0x3ebe1a483471aa1)) (q (w 0x39d60d981e91ce9 0x20627d8cc83120d 0x25727d9c94d09be 0x33927dac83d0232) (w 0xddc0d98fb78386 0x25aa7dcc2e7047e 0x18644ca4fa79f4e 0x9b40d04fbb9346))))) (q (q (q (q (w 0x166c72189489f7b 0x136446a4fb99f72 0x188449d48d191a2 0x3a5a7dfc9ad1322) (w 0xc64f4fc18e0a 0x252c26f88168007 0x7345c88ce4993f 0x219c7b5884099cb)) (q (w 0x2a7405a4f6b9036 0x5741934fc3839a 0x356410a82290566 0x91c1708aad1bfe) (w 0x3e9a0aecb0114ee 0x1ad42e48abb193a 0xb1402f80750c82 0x5740c68251048e))) (q (q (w 0x2652128cdcd1f72 0x9447814fc58c3a 0x3f1e1748a7684a3 0x248c4048cc310a9) (w 0xc9c5ff81331da6 0x9440e582b31cbe 0x37fc6ac82150452 0x29dc12382e1155a)) (q (w 0x3734580830d02ba 0x2352128cfb91f8e 0x1afc6f888390676 0x1ee43df8a6d144e) (w 0x265a6f8c6630d2e 0x37c47e4c99f0c3a 0x5c40358f031506 0x2ac26f8cdcd02ce)))) (q (q (q (w 0x1c140ab8f690c42 0x2a445518ab18f82 0x17247818dcd0d32 0x63402f80750c82) (w 0x366c4324f69848e 0x201c67c8c949b37 0x20443ea88130ffa 0x1af475480c3019a)) (q (w 0x29b4513815902ae 0x1f043dc87bf0e0a 0x18744c947d58d2e 0x198c3ea47fd9336) (w 0x366c3fe8fc91dde 0x37c47b4817d1e06 0x35642fd82150452 0xb141708aad1bfe))) (q (q (w 0x2c041288a77048e 0x9467dc8fc71b9a 0x18fc2e3842d1ad5 0x356410a859b1a56) (w 0x91c17082291bfe 0x2c041288a77039a 0x3edc71e42519f72 0xdcc1b88fb91bfe)) (q (w 0x2ab23eac251068e 0x2ab410e88139bfa 0x1f5457783731327 0x1f567dc825106e2) (w 0xd4c1ab8fb71ab1 0x33941b98dff0faa 0x9467dc825106e2 0x264a1efc3df006d)))))))))) (q (q (q (q (q (w 0x1ed432047d595de 0x1b41fe8e3b1686 0x1ad430683270092 0x8a470581cb0566) (w 0x29dc6fc8d5903f2 0x5d40c381811602 0x264e1238dff0312 0x1b45a18e3b0f89)) (q (w 0xc6c15d802303de 0x35941148ddd0bbe 0xd2471e8ce50386 0x61c0c0899306e2) (w 0x91c6ff818902ea 0x328c2cd8d2a83df 0x377454f821500da 0x14ac6d4431b8452))) (q (q (w 0xe441cc8ab91686 0x38ec32087cb0f6a 0x2ac434b452b9bfe 0x366c3fe8aa30cc6) (w 0x3ecc30e8c9e8bbf 0x14ac7e48f030bbe 0x382c0e6860d0d6e 0x37e41628d590636)) (q (w 0x61c0c08b0114ee 0x7bc1238dff0312 0xc6e7dc825102ea 0xc6c1b88ce50fa9) (w 0x9440c0824703de 0x196c15e41ef9f72 0x8fc4a48e43039a 0x237a128c1ef06ea)))) (q (q (q (w 0x255218dc94f1ed6 0x1fba2efc97509b2 0x3d3402f87c5888a 0x186c30b893912da) (w 0x2a8e29b85828f97 0x1f2c4d2896f12c2 0x3ea441f47cb9b9a 0x185c4cf88dd1032)) (q (w 0x3ea44204ab1814a 0x26944a788df1036 0x1e0c3e581811562 0x3e7454681591362) (w 0x390c32d82c3017e 0x7c40ff82e905ce 0x2a741148ddd016a 0x9444a481cd0d62))) (q (q (w 0x3552128c1ef0d66 0x1f5453b47cb9bba 0x7945a947d5848e 0x32566b288131563) (w 0x327e41e861d107d 0x160c6cd806b1f4d 0x1f3c3828a271d2e 0x373455d8cf50fa2)) (q (w 0x257a672cc9f1f92 0x1f4267cc95d0c3a 0x5d467a8d9b1f82 0x3f2464f8ce50a82) (w 0x14f42e54ce599f2 0x147c487888d12d6 0x197c219846b0b0e 0x1724330866d0c82))))) (q (q (q (w 0xcd619a86990d2e 0x1e0c19a8aa312e5 0x26c453d8a6d1382 0x27d409186fd0dfe) (w 0x59c0c08d9b1b9a 0xacc74c8cf919ca 0x8747e48a77058a 0x80465185fb1bea)) (q (w 0x1acc12386b1192a 0x8060f782510b2e 0xcd67cf8e111acd 0x7340118e090585) (w 0x238c64e88d48a7b 0x289c0ac8e068b97 0x19b63e087bf0e0a 0x25944358ee91355))) (q (q (w 0x172c336869912e6 0x2fc04881510a62 0x2bc41618dcd0162 0x1b41388a9f1ede) (w 0x1d419a853d033e 0x10cc16282110426 0x18fc05a81ff0b92 0x8a454e8ddd0c76)) (w 0x91c0e68dff1bea 0x94410086b10d66 0xb183de 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,117660227911766),(20,68915671629080378624761991),(23,3122240455364105195389349438561857214248787978),(25,873791246241448070),(34,66497856824778177679360139),(35,111611974123661),(62,117660630597718),(65,156547503123621811077211596800599509188642),(80,1121529912375124149),(81,8892357587952331268290),(82,14362222678),(88,9298276023517899579544),(90,1040438178900009136),(118,1040450275608092807),(123,963870386419859607),(124,1026919683100868776),(153,707150362641645626),(160,878304192523108507),(165,623997044361407791257462661287),(174,614091105752551969758861779103),(202,1324114368224616454),(206,873790146729820294),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(212,14905419600110310195234),(213,9298280542513307254996),(214,873793445264703622),(215,873797843311214726),(222,1026919682631073959),(224,846849518089030855946956030024),(227,133056410730662),(228,1040455771018895529),(232,1040455772629557383),(233,1035927981128999046),(239,931039717331005828323848421448),(247,9298276038912471736503),(251,1342130966025822218),(255,102266125508746),(261,25942769225122153660684405521167855167062856146970),(263,517249969260297448407461202620828797698114),(279,123616834470152191827386402),(281,93696068076206599713513494),(296,9298276037812960108727),(302,11289668611578937106450),(303,282280554095039643588122443794),(304,11289920815357093109778),(309,14564114486),(313,837769598330101906),(314,1089973376620331187),(315,1089971177462849682),(316,1089973376486105234),(317,8892326058356624605360),(323,1013428126947156118),(324,14020966716625669070901),(325,113650833504975050414424117),(340,11843327642267988451354),(356,123617129618052973334986786),(383,1121523315305160857),(386,1116998273120780440),(388,1116994424628682904),(397,708174245916458614943049252976),(410,4929222279425946005168931030163594),(422,1139516821147680944),(432,9334917296341418082460),(454,117570471193471488694116358),(455,14794739153262386675778),(464,188591443229079285560206651719399924362591669461385366),(468,103367400792108542938767439),(469,194620672491619),(477,963883583378350214),(478,1035941177416278150),(479,69521130771167260737863874),(492,14020088508102268911676),(495,8892123369431062618246),(497,1049431081818857606),(500,2028466290842674116885172300431366),(503,1292566082363932698),(504,12765628834200420605963),(505,12175328513094859710474),(508,66196326490279354777616518),(509,8892371089404491858087),(510,119860459298954),(517,4612122915974116999197),(518,8265082710607321956496),(521,138554371711148),(532,66499000698579723998519450),(539,1585333595798102089),(540,1080977169931051089),(542,8265069165717538734161),(547,117570471175457090184601610),(556,8412728724089973784721),(558,1085497266461532336),(559,1085466478122352670),(563,8855450582408893153424),(568,576930535424586147048366473271),(571,12470404365078758055954),(572,12470512451469814947858),(573,12470512453668838203410),(579,1094495120471548054),(582,1089990970954121427),(583,119861331779735),(584,1089990970819895442),(585,1089990970954113170),(586,64684283546847403920375894),(587,14020088509750865256508),(589,517249969341432039186687935647780430217282),(590,4612122915974116933661),(596,65289853522526062416937096),(612,118761685803158),(629,2434136767347830231678982132613144),(632,9187505488733838868674),(638,8412692696941886718105),(641,8412728726838417309849),(644,132502963167313),(648,1008925627905581208),(660,133055739748507),(661,23021416408436760339725522782657443286640181346456),(662,127558852821161),(670,133606166421639),(674,123314123386407213708361757),(676,238050374574109),(684,213862125977699),(685,8412710713539151020189),(686,1117027414004408500),(688,36574286156395326885986360),(694,9335079443521531822237),(695,1878069771875745884),(697,139104932995265),(698,1135030266232520860),(699,136905573990569),(703,12987070839973862924305),(704,963853886832238615),(713,564568365803622983227350941789),(714,118211795427475),(715,1884387),(716,16242229475),(717,1982691),(732,62476231120297846563851675032787419202),(742,4888575730483018485642105547358234),(743,13282160193960348811304),(751,9298167937122211668057),(752,1080992019110232232),(753,1117020816129196200),(754,9150666051479267508390),(758,1032479775976032704315389599826),(759,7708172341677700124820318760296474),(764,13356465085861937627178),(767,63145348290970494991996903881989120026),(769,4237577169922119083631047376055497164277121058),(770,1445724207648178236),(771,13429734148749316948012),(776,138554573168812),(777,131957301805228),(778,1080992019110232231),(785,1751961834812653646),(790,113650833504979999760326712),(806,111829918476942290041921591),(808,9187573050424830730423),(818,13872496542212319518776),(821,8929061902373466046633),(822,13909853924760857739286),(824,13724918087124272185396),(825,819754099772031030),(826,921139219441970303187357696050),(827,1139547611231748280),(834,1135043461982863572),(835,1135043461982863540),(836,1117027414004367540),(837,1135041812513849524),(838,1135043461982617780),(868,1008905284121591904),(871,626472924550663518751311913154),(872,10551947470167238500377),(873,134706416558269),(875,14351864145614343323654),(876,111830250545370408986271794),(877,14315123789751604543522),(878,2312442300355490579888528234397714),(879,15089733908562725388294),(880,15089887040847405711394),(881,3449143),(882,4125806661722910743014263376384913609589063714),(883,3547451),(884,11437733493362508881970),(887,3186967),(889,3449113),(890,3514649),(891,3416349),(892,7896026205551489368087),(893,1049465169229701254),(897,3514655),(898,3547423),(899,2271889873848535090615370251567138),(900,14647165183078376472610),(901,14794739135668052885538),(902,14499591248083033849922),(903,1819515829223211086),(904,1139547611231617208),(905,3186983),(906,3285287),(907,1819510327235371014),(909,123709823778905),(910,3350827),(912,3186995),(914,2892087),(916,20871110678),(918,3547447),(919,3383611),(920,3416379),(922,8043483046404751335483),(924,80273610948675),(929,3547457),(930,1085495068646301872),(931,2028448957264014187361744988487686),(932,3187043),(933,5030636817228700979763500968902807),(934,3187015),(935,14942313105852063088706),(936,15052993570294320398402),(937,3285347),(938,118761685827719),(939,3187019),(940,2711851),(941,3481935),(942,4612208486566060318776),(943,69293027771475730904177011535785713690),(944,3187027),(946,28789956634),(947,188570606698544),(949,34760196396652087829258262),(950,3514711),(953,1040455771153162409),(954,3383643),(955,2842911),(957,3514715),(959,12876277769596593307714),(960,711649014735487006),(964,963869287847886934),(965,126456924520550),(967,1089951383434608754),(968,1080944184179867760),(969,75264524556531677361733805),(970,14462751814677760114728),(972,3383659),(975,702641815480746012),(976,1116972981198831736),(977,80273610948714),(978,157786428899408),(979,74960522092585459421347999),(980,3416435),(981,3449203),(986,136355079839911),(989,4464634536726975152184),(990,1022601344229814078840305811543),(993,8892357580805304238225),(994,648580475862655057),(996,209463475404888),(997,103916332515494),(1001,3383667),(1002,623996742093014343115645321372),(1005,11585118278274758623261),(1009,837771247530205330),(1022,16242229362),(1023,684627416971264024),(1033,76171477306276163790143656),(1043,9187568539678377894089),(1048,1441187618846343197),(1061,1085489020191482032),(1080,819735405792378934),(1082,837749804301860922),(1084,864771402066083904),(1086,8892326053408620945593),(1087,1085495066498629805),(1089,927821796849270862),(1091,14315123807345938333762),(1093,981864992377716826),(1095,1008886590141939808),(1096,64080595611984007657504902),(1098,23287029786),(1100,4464634531228745654297),(1102,8486488679886492393677),(1104,10551947485560401289245),(1106,626472622171585122908373622984),(1107,1135006073687965820),(1128,8265105217604838694970),(1161,14631403723),(1188,1966310),(1197,8043649714780571410522),(1204,1035926881885814886),(1222,131955221053470),(1225,74962293160166568484102327),(1238,15436726385),(1239,1026942225639678146),(1240,3383583),(1241,2629919),(1242,176473696845846),(1243,9150621011629736509529),(1244,9150593972441799458873),(1245,9150666047626010296409),(1246,1288079525166702614),(1247,157784281120816),(1248,3449209),(1249,3088705),(1250,1445722008624889912),(1251,4464634540573453647920),(1252,8264979067335235330075),(1253,9150593986187708997784),(1254,396364601467592726),(1255,4464634536726706651192),(1256,8486484160886587252763),(1257,2892063),(1258,3088695),(1259,37782916774043986778587184),(1260,157786428866640),(1261,8855148803293056737310),(1262,3579082729848245289008),(1263,118761685901447),(1264,3579064711049407315990),(1265,100615380738099),(1266,74962256293718162583183510),(1267,309521584070549424160954171448),(1268,10551947485560669921311),(1269,8855139778499468304443),(1270,96722109052197495596605496),(1271,455617246170867498827846647839),(1272,1585329197751664657),(1273,16108011627),(1274,157236270161951),(1275,8043712770668483002454),(1276,11437526296992653131814),(1277,981899081869263046),(1278,11806479192865622130736),(1279,1135043461982617785),(1280,132506722082992),(1281,118211527385238),(1282,72846267160992591470190726),(1283,157233854013465),(1284,1135039612819472588),(1285,2629947),(1286,1445688469694595114),(1287,4611978784842518511658),(1288,1035945575462789254),(1289,8154325639884241059904),(1290,1121528814205984944),(1291,1013416029231218712),(1292,127558852821175),(1293,68311392898444387619962934),(1294,292766964349394966),(1295,76472970819354333076381890),(1296,4612172460519632535612),(1297,963850593868234838),(1298,100066229076022),(1299,3514721),(1300,2892097),(1301,176478126571600),(1302,4612172457769041363000),(1303,37783396492986988710199325),(1304,3121499),(1305,123159127613536),(1306,27808651491857247890653210),(1307,2580767),(1308,1134987379708313724),(1309,1040449725382910154),(1310,9335079445721964413122),(1311,127005875372202),(1312,1085494516742807722),(1313,93698835389548385819475990),(1314,8412728724089973891266),(1315,3383607),(1316,36574286156372784414244886),(1317,37783396492985339442855992),(1318,2629943),(1319,2398324453952576495638),(1320,2810167),(1321,1292563883072208918),(1322,3449175),(1323,2810143),(1324,1292581477405999126),(1325,3383639),(1326,3088727),(1327,2547999),(1328,1292563332980850710),(1329,7896026205551691227270),(1330,9150548936445525671993),(1331,127005875388566),(1332,9150593984536427307062),(1333,2892119),(1334,3416445),(1335,1121530462063755417),(1336,986407080079573139),(1337,6752183951195412414550),(1338,14430003350),(1339,132504104698040),(1340,18136064262251954405949466),(1341,3416411),(1342,27808651550416138681237526),(1343,41875225666765077449196669880588877850),(1344,1139547611231748312),(1345,16242032754),(1346,1139543210836205744),(1347,842259997576028190),(1348,396364600662286361),(1349,16108011715),(1350,16107421726),(1351,127558852591799),(1352,13825720350),(1353,1134992872366907451),(1354,8486340029205837258813),(1355,8929061886975671803965),(1356,864793938631483456),(1357,1134992875118403645),(1358,15503745190),(1359,1085491219147366566),(1360,292764765326139414),(1361,1585335794821455960),(1362,8265123215508995563547),(1363,72846340956976084891861126),(1364,972895731307430035),(1365,8892371093803075444872),(1366,9150670557827942449320),(1367,1966183),(1368,1049440979571277993),(1369,16711983288),(1370,873801144396603551),(1371,842274297670213779),(1372,132505715417264),(1373,1135030266030686301),(1374,9187564032778806075537),(1375,9298244482376448442537),(1376,4612208486566060326968),(1377,37783211917445566571151389),(1378,711654509138894875),(1379,3039543),(1380,138554371571884),(1381,37783396497499936803749944),(1382,37783396497499936804012088),(1383,2398346977999235465242),(1384,119310837670039),(1385,173179188764703),(1386,13872496542762679066649),(1387,9298275992726473170974),(1388,3088755),(1389,127005405561001),(1390,8412710711340798976150),(1391,157236269932573),(1392,1116998267818156087),(1393,52174511276858908223245567086349860904),(1394,4464580488031405129753),(1395,1116998270905163831),(1396,173177443942456),(1397,7969822186296535220247),(1398,623994624701744423106663227548),(1399,76171218835662161023672476),(1400,8892357580805304344770),(1401,37782879880561336984756250),(1402,1441218405574565936),(1403,1589837195895308344),(1404,7084261359569871495198),(1405,1116999922856960055),(1406,2398346976349900914710),(1407,11585073225236054728730),(1408,1085473625686335657),(1409,1085497268072218825),(1410,5050894460773731803735194545209366),(1411,132506722107441),(1412,64684431147823790384267350),(1413,1013416029633888280),(1414,9298248997517256466510),(1415,1085491220020134095),(1416,1693481561116835896),(1417,111832427540413526741770338),(1418,711652309847171095),(1419,68917073721256414755258518),(1420,1013428127551529110),(1421,9335115471767989592245),(1422,7969961822627082592394),(1423,7084252354570109820987),(1424,8412710711340798935063),(1425,69823878671839741628178578),(1426,1085485721589465289),(1427,8855301946026721869968),(1428,74962293209726508034818248),(1429,8412728726839155589314),(1430,68917073721256414553850006),(1431,7084401006900703273116),(1432,73148055835488931839885447),(1433,9187505493132019597506),(1434,940931152814725640233459130428),(1435,1116998273120706712),(1436,118761685573767),(1437,1121523865262686420),(1438,8412728729038447247554),(1439,13872496542762007986201),(1440,9335174029561080512725),(1441,1085491219147604166),(1442,170978420654128),(1443,157786428899416),(1444,3579078226246335963158),(1445,1288077324264357913),(1446,828762948898070675),(1447,3394610777814538117142),(1448,21139546138),(1449,102266393952422),(1450,4611978784842115702810),(1451,26296350451642499535708185),(1452,1121520016703504534),(1453,252231819058208790),(1454,1441220604597829661),(1455,1085497268072095913),(1456,1121528813870252208),(1457,188572754444368),(1458,3579064714900986707990),(1459,132505110650929),(1460,113647919311233919278841905),(1461,931027632500442595834974445593),(1462,104576031414278396255133725),(1463,9298244508218461757648),(1464,76473745672681269380055234),(1465,72846340898429289400500397),(1466,436897547735523354),(1467,29319808829436374502596625),(1468,1288061931101593622),(1469,3579060201952221806617),(1470,1040449725517127830),(1471,12765709902292852490266),(1472,3579082731499056414746),(1473,35063091961364546388115530),(1474,123617277192009961460531234),(1475,9335174030106943537182),(1476,1292563883072307222),(1477,2066283061724846440470),(1478,3247018808627060531226),(1479,1085494518957400233),(1480,103916131229862),(1481,9187577559523492823249),(1482,1116992773347090489),(1483,113813011087441),(1484,114363102478471),(1485,4612172457219889520669),(1486,1085491219147604103),(1487,69521204589670402503540930),(1488,23689682970),(1489,436899746758778906),(1490,1121520017039089872),(1491,3579082731498653745226),(1492,1288077325875011610),(1493,130307229155533),(1494,32342160285471893740576790),(1495,2515308503280075497729613917339700),(1496,10588976081698453446681),(1497,950360688727310483),(1498,1121523315976634537),(1499,9150404801458388541468),(1500,70126220951341723301773506),(1501,127008761307271),(1502,1121530463808970968),(1503,107214665932886),(1504,12765561280205473407007),(1505,614085967264501865862003212471),(1506,4464634540575601393744),(1507,616563661100750440629039333570),(1508,1121530461929537689),(1509,11437373169657520209951),(1510,207262304403512),(1511,106114683740217),(1512,193528073035864),(1513,1040450275608510671),(1514,1121528814205984976),(1515,1121530462130938039),(1516,9187573055923462799573),(1517,8966158070098450620623),(1518,571996609764109550677930729494),(1519,616566985867709923647262564412),(1520,21542199322),(1521,4464580488581832179760),(1522,72846488431799447537066040),(1523,3579078226249758760989),(1524,15975371319019754184730),(1525,9298276025712023183453),(1526,76171514199764864455123152),(1527,9187573055923462873301),(1528,37783396492986989851140125),(1529,1292583676697788442),(1530,114856845130850747745271857),(1531,569518312424587249826945106114),(1532,114852565067372739238002739),(1533,34758794281953104282992662),(1534,11811512359),(1535,873795096142897298),(1536,12617969311018800898073),(1537,277331515939597768003812868140),(1538,86749319824808420141703193),(1539,616566985868164851538708725954),(1540,118761685434451),(1541,1121523865061171383),(1542,12765709898993713274909),(1543,1020159311048953521966351392824),(1544,282280555275775397087943393298),(1545,127008760471591),(1546,972895731106177177),(1547,8929206035155875651785),(1548,1085494518957547718),(1549,1085494518957662409),(1550,132506990485703),(1551,132506990485680),(1552,1085495067505336465),(1553,6973711533059362496566),(1554,1135039612752502985),(1555,127008761258150),(1556,4612208489316651565116),(1557,4464548965583463874585),(1558,29319808829428677921341469),(1559,1135043461982617789),(1560,1585335794821431325),(1561,132506989699153),(1562,1040450275608019079),(1563,1089975025887764626),(1564,3579082725447916797974),(1565,80273610948711),(1566,940907276197746886020248076348),(1567,8929264583050610270409),(1568,10588994098295986184221),(1569,262473513392650549699564290058),(1570,4612172460518827057181),(1571,8929061901822569136274),(1572,126453636219014),(1573,136901546647641),(1574,16643981415),(1575,1121523315976560841),(1576,70126220951343373106135234),(1577,9187505488733100589209),(1578,623997044361412295409798979800),(1579,9298280542513911234761),(1580,1121523865061171353),(1581,1441220604597854264),(1582,1441220604597854256),(1583,1139547610493149365),(1584,1135044011537080521),(1585,842273746773524627),(1586,1121529912375042229),(1587,1135041812513849533),(1588,1121523865061089449),(1589,37782510941183410327478320),(1590,616566985867709923647262564411),(1591,1135039612752437449),(1592,1288059732078313497),(1593,1121530462130856089),(1594,1441220608355999797),(1595,869297544769175725),(1596,1044962122311327951),(1597,8486479672687237652682),(1598,8523364151436311453843),(1599,14020088512500852293692),(1600,157236001693727),(1601,188022327369750),(1602,297140974714950986839901093940),(1603,1094493471136735379),(1604,1135039612819472587),(1605,9187564043225576104141),(1606,623997044324460250020454170818),(1607,1085495067505270953),(1608,8523377664984039940300),(1609,1117015867454570701),(1610,76171477306276164461265068),(1611,8043748804420351656137),(1612,1441249195926757435),(1613,851282596369686674),(1615,15436316700),(1616,1666430276136091730),(1617,1117025214578606253),(1618,29058392086),(1619,1585333595798167632),(1620,9187564043226314367183),(1621,8117553796213210931354),(1622,66499000721098271890817174),(1623,37783174906860530037088278),(1624,1044962121035858055),(1625,1089990971155439762),(1626,1040450275608486035),(1627,1040449725315375251),(1628,74962256293719262833090758),(1629,34760233285634986286137366),(1630,12618090910408166268950),(1631,12618090910408166268998),(1632,4243161012903637934102),(1633,4243161012903637934105),(1634,119861331747017),(1635,12765628834750780792858),(1636,1139547609419415733),(1637,27808651491856697866313753),(1638,252231819058208793),(1639,596757225045801650684908077250),(1640,126456052383911),(1641,1121528813870399686),(1642,75264044999737504878420162),(1643,1121523865061171369),(1644,9335137992516986142927),(1645,1135041812513890484),(1646,76171514204269013099806900),(1647,1121523863249158325),(1648,4612208489316382900253),(1649,12765561280206010277917),(1651,116009685147786),(1652,972895730904776839),(1653,113261912350774),(1654,13825916982),(1655,1441187618846277661),(1656,37782510941179012280967216),(1657,9297978754048064987190),(1658,14020088505352482938909),(1659,37782916774043986845720624),(1660,15436824666),(1661,8412728729037172129949),(1662,68917073725758914401157277),(1663,1441187618644893713),(1664,968382784086392978),(1665,873796744135131270),(1666,13651153631026661310546),(1667,8486470663288824971398),(1668,127005942538390),(1669,12214657078),(1670,16107618358),(1671,15436529718),(1672,13872514559911175979096),(1673,139099765039242),(1674,11585037204685372932122),(1675,14020088509751536091179),(1676,8080619775119255486618),(1677,1040455773166624934),(1678,1441187618577784849),(1679,15369437304),(1680,11437499272096421175334),(1681,8929264565456276480169),(1682,1085473625619234989),(1683,1044962121573064870),(1684,128107534688406),(1685,15503999111),(1686,13872514559911175979064),(1687,15532721526545035624504),(1688,981902930159935638),(1689,1121528814205788361),(1690,3209985700644520189978),(1691,1121528813870399654),(1692,626467483757213892971438072002),(1693,121510666264714),(1694,1049465171377447046),(1695,1035947225669755014),(1696,1139547061341700269),(1697,12617969311018801094687),(1698,8264843975289668640829),(1699,7600896314770914394139),(1700,8855274911783164182555),(1701,1002761658545695085601063714833),(1702,391843957598208031),(1703,96719895442927891903873054),(1704,1089970077414260850),(1705,68915929924028158407221394),(1707,837768498281513018),(1708,1026919682899542184),(1709,34760196396652087829258266),(1710,56826413423925238221193362),(1711,810742502202261534),(1712,864790096045736000),(1713,7084391996402309595200),(1714,1135039612819210412),(1715,8892204436974610931858),(1716,1116998273120755879),(1717,8523413693231168536710),(1718,12416532649),(1719,127008760971335),(1720,118209782366343),(1721,1121523314097201318),(1722,1135026963334570077),(1723,37782916841612276182507549),(1724,9150287705671201398812),(1725,871585959134110393705593700449),(1726,9150634525731381903510),(1727,72846340947976033335263408),(1728,968389382633021590),(1729,8265123232005697019962),(1730,37783396492990289057349688),(1731,7932924197847889428614),(1732,1121514518809747640),(1733,4612122917624928157722),(1734,75264155684704447117074579),(1735,68916704768357243050016915),(1736,842273747109200022),(1737,56826413423925238221193367),(1738,1135028616763613340),(1739,65289927304997658451706002),(1740,1044962120163614886),(1742,7600761188634916823101),(1743,5111783787408652625982233968566452),(1744,1008923428546789520),(1745,828762948696940715),(1746,12483657899),(1747,12483764393),(1749,136904835317790),(1750,932351787843117222),(1751,1139547609419653289),(1752,15436333086),(1753,1117024664621359272),(1754,9335174027362191507637),(1755,131957033476281),(1756,9298140884736309698590),(1757,136904701657257),(1758,9187564022332975931565),(1759,4665501444231601647912746288169094),(1760,76473561164692741804105885),(1761,1121502422369714342),(1762,34760011924705551143452694),(1763,119860592730202),(1764,1117024664621293736),(1765,1117015863091470423),(1766,1117015867252736089),(1767,1080981022584717456),(1768,72543851202621599353782416),(1769,1103483076057931942),(1770,70428415467721786926940354),(1771,1008923974476578905),(1772,8929233021562488823895),(1773,139101174431917),(1774,11812520075),(1775,8929061902373466046630),(1776,157234122448925),(1777,1135044011469701289),(1778,8929061901821495361671),(1779,34760196392146838867107869),(1780,74960522106096258035064984),(1781,128106460790951),(1782,1139516820879220912),(1783,76472970675218252064719016),(1785,7600761199081552486428),(1786,130304611582118),(1787,86869069742110),(1788,869298094457921712),(1789,123708011003928),(1791,16175112368),(1792,139104396050625),(1793,1094498966211305555),(1794,1040455772763971750),(1798,12349530247),(1799,9187577558970179969174),(1801,1094475325906346131),(1802,873795095136190603),(1803,127005874790471),(1804,7158165463547197448330),(1805,37783396492990288788676637),(1806,1121530463808970936),(1807,13892730910),(1808,828762948898177171),(1809,1116991675178483832),(1810,9150675063626660118694),(1811,1089977223366983776),(1812,9298122849998177460310),(1813,9298249001915302977622),(1814,1135039612819472525),(1815,623996742093014362358306898001),(1816,9150688575523980214422),(1817,8043492070650799120522),(1818,6715326496793754263686),(1819,101167352135849),(1820,37783211917454912755327005),(1821,8892272009660182266008),(1822,8412584596256037666984),(1823,968375087236792473),(1824,124806650757288),(1825,9150666051479267631272),(1826,8412557571359201657000),(1827,74961665925842512922214550),(1828,8412526040113757872262),(1829,106115422945453),(1830,1135041812513841332),(1831,9298249016208954138736),(1832,9150566931049000927325),(1833,8929206002164486258781),(1834,9150404784419448447030),(1835,136902151209129),(1836,8486515703133926711498),(1837,6899906541816393212058),(1838,6936818042713054355603),(1839,7121285486198928941203),(1840,10403110942),(1841,8117540284311528013854),(1842,103367622207080622914215958),(1843,9298262511619103187123),(1844,1085481873164337325),(1845,6936818046012461760659),(1846,1121528813870096557),(1847,968375087236792467),(1848,127005942538418),(1849,69823878640316744065187990),(1850,76171514204247570341306537),(1851,9187568552321285021865),(1852,1121515067424563317),(1853,127006546411689),(1854,8080547705428643233947),(1855,76171514217785310546690228),(1856,9298280542513306992820),(1857,9187577554575019221164),(1858,1040449723772100767),(1859,3579082729849721643039),(1860,11437499272096421175318),(1861,1121521114201645228),(1862,810742502202212376),(1863,98967590600810),(1864,1026919682631098536),(1865,927840490828922958),(1866,981870484633411611),(1867,1288149350664855583),(1868,15436562490),(1869,6862891406993494630427),(1870,8265123242997524987979),(1871,3039519),(1872,11437373169657520111647),(1873,1035935126477947014),(1874,126456924553350),(1875,1884355),(1876,7896044219949998620695),(1877,10551803352778528759833),(1878,8486322025806873845894),(1879,69520392784293677667336326),(1880,963870386016215063),(1881,1135043461982658745),(1882,1441187618913443865),(1883,7932973744041330139274),(1884,1135043461982863577),(1885,1292624905967648790),(1886,16711983320),(1887,96723363592932890121797680),(1888,131956025942106),(1889,9187564041576979701936),(1890,16107815019),(1891,9298262516566905512115),(1892,122408351372412926619615298),(1893,1855551770315939888),(1894,123315045737123898500644930),(1895,6863017558368784269427),(1896,1324114368224616471),(1897,7896048723000072126550),(1898,157240296464410),(1899,10552672637127211860092),(1900,562982392370028573),(1901,963856642188509270),(1902,37783175050993312446734358),(1903,1121530462734844057),(1904,76171514199765414411894955),(1905,1085497267669303441),(1906,1085485170021507158),(1907,10201194520),(1908,37782510941179011878084630),(1909,13825671192),(1910,1396207697397170198),(1911,15436791894),(1912,1139547609419391129),(1913,29319808829440772280672285),(1914,12618469225971206258775),(1915,41875712444610679281744410470527524886),(1916,616567590700032066023480500418),(1917,132504104640691),(1918,11812552743),(1919,7158165463545855164550),(1920,9187564043226247192752),(1921,16644882552),(1922,72846304009446391815987376),(1923,9298239962829606625341),(1924,128108541165735),(1925,8855419025868774957083),(1926,68917073743777711762563266),(1927,8006706636454615506975),(1928,8043708243427744768027),(1929,127008962789574),(1930,206716307021912),(1931,1121528813870317752),(1932,8043744286519219970071),(1933,15571148995),(1934,76167713706561583562072155),(1935,8928926755895965884507),(1936,20771215915288153484462613428554760226),(1937,981886983952621703),(1938,6863008500583537827867),(1939,1139547609419653304),(1940,5030636815113043852398060555919510),(1941,623997043402050974995499638963),(1942,927827291252809756),(1943,55314186107630342338822174),(1944,1121529912375025817),(1945,113643491624268673533354039),(1946,6973711525362110013470),(1947,1080977168656080974),(1948,64684505060910222651138134),(1949,9150512902143969075257),(1950,74960116241692341310070841),(1951,1080962878159519856),(1952,111829881506892948957519927),(1953,1135039612819316912),(1954,1135026959979126877),(1955,1121529913448792245),(1956,7084252339178893434944),(1957,9335174030110903369933),(1959,846820507706404479814253346903),(1960,106113140604956),(1961,190771374579741),(1962,869262905857409130),(1963,436899197002965021),(1964,8929309626192165789865),(1965,1139543209829400749),(1966,9150422813660022513722),(1967,9150512885652569923662),(1968,9150566947541339070491),(1969,106394622638973023098249308),(1970,1139547609419407541),(1971,9298275989428407902297),(1974,871585959134056320822714048603),(1975,72846488427326089177825432),(1976,9298122867041077305433),(1977,8486186877131357364311),(1978,8929075414271926919334),(1979,6789212565475876470904),(1980,34759975017706603835285526),(1981,1103500120501665942),(1982,9298167940976811344081),(1983,9150593986187239162008),(1984,1022435325195247754),(1985,16643981425),(1986,869297544769200304),(1987,1040450275608486038),(1988,9298244507665215881385),(1989,1135039612752240809),(1990,8744738590020196720838),(1991,72845824349060080711811248),(1992,1139540462862303349),(1993,8966090515552203628697),(1994,10552519480646496935958),(1995,8855401009271242760281),(1996,940906973449409311594649436220),(1997,47152719137436005583945787),(2000,12618662935181008764995),(2001,1067478468093370536),(2002,1139543210835968173),(2005,9297861642867312123931),(2006,9150454359204419666040),(2007,8929093430319905046642),(2008,188030850195478),(2010,8486484144393913065499),(2012,1117025764602552503),(2013,136355549855864),(2014,7158178974346951868550),(2015,16108011726),(2017,127005942538416),(2018,136354877866091),(2019,1085473625686335641),(2020,16913318012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577892,get4 s2577892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29dc3ea83571929 0x3f0a100c6b3048e 0x2c41748201048e 0x2f0a058c1ef04a2) (w 0x29ca0f7c383072a 0x1940348229056e 0x172e6bc883884a3 0x19aa446c2550cbd)) (q (w 0x8e41bb466b8366 0x7943a54bc386ae 0x1d2e63c8d1b13ca 0xcec4f2c1150629) (w 0x196c11f85e4993b 0x73454e82bd016a 0x196c7c082c299cb 0xb9c1ba8e431bba))) (q (q (w 0x2c47dc81cd19ca 0x186c4a043759292 0x28cc4b6465b934a 0xb9c11f80b49467) (w 0x35567c189a299cb 0x35fa59ccb390585 0x30941d14d7988fa 0x2bb22a8c5510aa6)) (q (w 0x5722a9c1b305ce 0x2efc55a82e71c7a 0xafa0aec2471bfe 0x38c1748fc7063a) (w 0x187430f8936956b 0x24e4310898e95db 0x2efe02f8aed95da 0x12dc0ae8ab5031a)))) (q (q (q (w 0x38da55ac3750162 0x366e1b88e3d063a 0x944036812f064d 0x8a472f81cb0566) (w 0x2ab455a8fa302fa 0x2c0453b89931bf2 0x5741238dff1b36 0x57605884b706ea)) (q (w 0x2804501806b08c9 0x5d40b88f290c82 0x1902128c24701de 0xadc0c68f2900ea) (w 0x9443ea8df505d2 0x5741238553155a 0x341a4c9c3750162 0x14ac53a8f291af2))) (q (q (w 0x37d430681cb056e 0x37fc35b8c950faa 0x91c2a98aad04a2 0x2c41ba8993030e) (w 0x11f46c0425182ba 0x190450183a308ca 0x37d415b8a751e52 0x32546518bc30c1a)) (q (w 0x14ae1238dff0d6e 0x14aa2a9c2e70cd5 0x574128818102fa 0x197a0aec3750162) (w 0x280c1d1847f1ef6 0xacc53a8d7d0c82 0x328c3068df5056e 0x8042cb8c9505ce))))) (q (q (q (q (w 0x37fc058815d0d66 0xe820aec375048e 0x34ac03680ef02ea 0x31f2100c59b1a36) (w 0x67c03682518916 0x1d4100853d066a 0x35647d181f90c7e 0x339405a82e105d2)) (q (w 0x7341148a9d1bba 0xdd41238dff02ba 0x57635780b18162 0x1e2471184d90d91) (w 0x253c26c896e8403 0x234447142b39346 0xb9e356895685c3 0xcd65628e9510b5))) (q (q (w 0x37b435585531ab1 0x25241238d411bfe 0x390a0aec0b102ba 0x1aac357859b0aa6) (w 0x391a1bac0b102ba 0xb0c0ba809b1b42 0x10b41dd80e900da 0x9c0d682e900ea)) (q (w 0x171c6ee8ddf1f4a 0x7346f68d59153a 0x166c2d385d3048e 0x1aac3578e011eb2) (w 0x2c6058815d06ea 0x7ba0aec26d1cdd 0x27d20f7c391070e 0x3772174c57f13a6)))) (q (q (q (w 0x9c473743758386 0x14ae0748a708743 0x125a29ec0e314e5 0x311a2a9c5370f92) (w 0x26622bfc2c30136 0x1daa306c9910c3a 0x1740c947c98a72 0x264e35788de8fab)) (q (w 0x3cba24ac0e30929 0x132c03e4a0381b6 0x1ffa538c4d109b2 0x1ffa24ac091092a) (w 0x2704316453d8a7a 0x18b63c687870e86 0x161c317862b17c5 0x3f4185462d8c5a))) (q (q (w 0x14f477f8033035e 0x23ba55ac4b703de 0x1c144fa4b019e92 0xe8c6438c1697c7) (w 0x305e2ca801509fa 0x70c14b810b0615 0xe8464382c3013a 0x42e07482710916)) (q (w 0x31f632f86ab1d65 0x325647b861d11f1 0x66e0cc819b0c9d 0x3241d387510dbe) (w 0x11cc65e8cbf019a 0x35e635789a8874f 0x360649c861d126d 0x187431080651271)))))) (q (q (q (q (q (w 0x187c03289369b37 0x3a3a6d4cd9b131e 0x16d44c74ded8c3a 0x1f4c2f68cbf0c92) (w 0x160c3c1878514b6 0x1ff429b866308e6 0x3bba6f8ceef1f92 0x37c66f88df989b2)) (q (w 0x14dc6c24dfd8d5e 0x2a9a6c2cfc90ffa 0x83a703c36f0456 0x16144bd8e099232) (w 0x1ff429b86630bda 0x1d045368a271f92 0x120464a8e070e7a 0x139426584cd08d6))) (q (q (w 0x18946c284d109c2 0x1abc0ae82c501d2 0x3a463181c31afa 0x15f40588dfd156a) (w 0x33e43598da91292 0xea41d388569bfb 0x33fe16d8cfe874f 0xe8a703c2e3001d)) (q (w 0x17ac62148a5914a 0xb6c1068ae3032e 0xdac3618c751e2a 0x1d0c3738a6d1382) (w 0x1e143c38c6b0662 0x14dc2c18c950f1a 0x2b8e15084d91f92 0x26dc705c61d1031)))) (q (q (q (w 0xdd612183749c23 0x3d3c1d383f110ad 0x154a1d3c4730752 0xea67e486630662) (w 0x1ac0688b6b11d5 0x38de03d82a102a6 0xe5c1cf84111651 0xe9a1cfc9fb0862)) (q (w 0x7478a86211c6e 0x3421d3ccbd197e 0x23dc36b8b6b07e2 0xe7c7a783a71126) (w 0x741e188870dde 0x11cc65e8cbf074a 0x1ec78a84330542 0x295439d87830b0e))) (q (q (w 0x26c453d87a91382 0x14d44fa86fd0dfe 0x760918b810a66 0x246449c806b10ca) (w 0x13644a4861d0c42 0x11cc6d48c491d32 0x3466fe80b100fa 0x24dc035801d10c5)) (q (w 0x34448a898f0c3e 0x3a643fe8c4908e6 0x1f426c89491b52 0x2e5a00ecdfd0162) (w 0xb1458940d187ce 0x270434986970b5e 0x160c3c187870fa6 0x238447285370cc6))))) (q (q (q (q (w 0xea464a43a791b6 0x1ff407480b1074e 0xe7422588a4874f 0x133c2168c048753) (w 0xe8c40c848113ea 0x34c443283a9182e 0x18844be893900d6 0x3a42be81ef0c3a)) (q (w 0x19aa2d7c0b1192a 0x27413289691b4e 0xe8c24084cb095e 0x187c49b8d310752) (w 0x3a642d78979131e 0x25246fe83a71a82 0x36a455a80e903de 0x7be00e80b10afa))) (q (q (w 0x325429b86630eb9 0xe9e16280b11f92 0x1cf411e8a6d1879 0xcc4171836b1aa2) (w 0x26a440e8a050a6e 0x2c41d388fd130a 0x134426684e91292 0x25a21d3c2c501d2)) (q (w 0x384417185af9bda 0x1ed474c83a71a82 0x26c2bf8e6f0386 0x13a453884cd0902) (w 0x2ad407481ef09a2 0x37f42be80b1003a 0x214200ec9491b52 0x160c035878d17c6)))) (q (q (q (w 0x2404310853711d6 0x380c5c041ef91ee 0x3d1419881250aa6 0x19142cb8fc915c6) (w 0x7bc03e861d074f 0x36a474c8c4904e2 0x2c400e86ab1bfa 0x4940fa83168aa7)) (q (w 0x1e3457183a70dce 0x265c29b83310b06 0x312413881ef0aa6 0x1aac32280b100fa) (w 0x37f46d4801d1d32 0x42e0858ab4824b 0x42c03e84d90249 0x15f40588da9003a))) (q (q (w 0xa3c36a401d9bfa 0x8a2085c2790526 0x33e2092c2430386 0x198c614401d803a) (w 0x9e63fe8fc903df 0x2eca1d3c6b50039 0x36a477f45538136 0x154e29783870aa6)) (q (w 0x328c10f821d02a1 0x2a45a68e8f0ddf 0x188440c893907f2 0x1bbc009475d8c3a) (w 0x24dc1fc80a9169a 0x25e44c788170c3e 0x327c33585530eba 0x14c42a582c505ba))))))) (q (q (q (q (q (q (w 0x1ff419882791496 0x741d38c951d32 0xfe67e480b11292 0x149c2a9823d1c0d) (w 0x1346cd8979154e 0x29c46be84cd08fa 0x2ad41ba8e1101c6 0x1364274807d0a56)) (q (w 0x15f405883f909a2 0x1ab41d3801d1292 0x7600e86b1003a 0x327a1d3caf10861) (w 0x9e47e48c950686 0x74058812f1aea 0xfe66f88cf884f3 0x5741628d8519f1))) (q (q (w 0x2c413c83f9156a 0x28bc402415d8afa 0x203c7b3881d0b96 0x8ac6fc84cb01c6) (w 0x34027812f17fe 0x742be80b10022 0x9e60ae84e909a2 0x9e41fc84950995)) (q (w 0x13a426c84d1003a 0x12429e427982ba 0x13a413c80990926 0x1adc00e815d09b2) (w 0x4f409f8c4882bb 0x325424e8c9e84f3 0x4c45ff822b1f92 0xfe6008800d009e)))) (q (q (q (w 0x327c3318a9319c1 0x1ff47e48e99192a 0x9e41fc8c49025a 0x4c402b818e87f3) (w 0x3124058857d0276 0x134426c807d0a56 0x2c40ae827907f2 0x80c12f4131803a)) (q (w 0x57655a8a228277 0x4c213cc2c50575 0x8ac5ff43f98d5e 0x33e474c8c9f185a) (w 0x514008804f192a 0x5161fc801d0162 0x740a281291891 0x51602481468253))) (q (q (w 0x4a61fc801d0252 0x13642be804902b9 0x4a600e80b10252 0x264048806b1a0d) (w 0x3a646f38c9e828f 0x51c03e8cf90ffa 0x24404c8a71024e 0x2c41fc801d0252)) (q (w 0x1d0c13c836e828f 0x19043b7822b044a 0xe7c1d28d3d0972 0x1c144fa8db082bb) (w 0x57421985870f1a 0x3a6464a8aed08e6 0x29c403e8cf90ffa 0x2c41fc81470132))))) (q (q (q (q (w 0x7409480970122 0x305c0c8415d9292 0x19042d486090492 0xb143da842d17ca) (w 0x341c64a8e6f0586 0x29c40a3815d099e 0x4a404b80910132 0x744a4857d0162)) (q (w 0x4c435683f90262 0x3122098c6b30253 0xe7471741478092 0xb144ff89cf0732) (w 0x197c15f86610b56 0x51c04b80910132 0x2c403e84d90d56 0x165c094801d1292))) (q (q (w 0x12455a41318262 0x2c42be8131003a 0x57663e8e6e828f 0x51c04b8099190e) (w 0x165c094801d0262 0x4a61fa852e803b 0xc52098c01d1e05 0x1d04399836b13c6)) (q (w 0x1ad40118c46828f 0x9e60e580070d62 0x2cc21fcc3f51665 0x365430a4495800e) (w 0x149e0c08c0b1b86 0x2c6400a8d8f162d 0x14f60df8ddc8a57 0x154e1c183850861)))) (q (q (q (w 0x172e1c38383098d 0x13dc27784f51149 0x16a431c461588a2 0x3c4c65c46ef8b4e) (w 0xfe61c283f88ebb 0x32d458e81a31a35 0x15542a848a58766 0x24de3b98d228aa3)) (q (w 0x1be24f1c10501e5 0x281615786f9962a 0xe8a511c0bf16f9 0x13dc27a8989124e) (w 0x28ec2078c90954f 0x2b8e00283fc956b 0xce0ce80330bc9 0x2c4e1a186631581))) (q (q (w 0xf6258bc4df17c9 0x198456043d98686 0x2c6635486a3058a 0x2392598c5d118a1) (w 0x20ac46e88df07b2 0x7860f08de287b3 0x13dc5ec847f178d 0x1a0418086a8972f)) (q (w 0x2ece5de8bb50ba2 0x197a5c9cb930da9 0xe8a5e3c4a50962 0x257a605c981123e) (w 0x187c4754c179d82 0x211261ec8f91853 0x2b9c4554c7d8676 0x2504663896695cf)))))) (q (q (q (q (q (w 0x187c3d14cb9933e 0x122c0138ce19106 0x341e0af84cb099a 0x233c691c61f11b9) (w 0x35f67d589669aeb 0x3b146c2c61b1331 0x366e5f68aec9b1f 0x257a574cae9062d)) (q (w 0x185c40d4da99f32 0x341a6f6c8191bcf 0xb4c40c4d0780c2 0x32e428f8da89be3) (w 0x2c726d4ca6d14f6 0x2eac5944df99bd6 0x129432c85790b8e 0x1bbc3558d95098e))) (q (q (w 0x2ca461a8ce08cb3 0x122c25285791756 0x1bbc3558d950996 0x2eae6fa863e8af3) (w 0xac0368dfd80e6 0x1acc68386590af2 0x1aac3778b6f1bf2 0x1aac3778d9b0b16)) (q (w 0x363c46745798b16 0x1d8c0ed870a8cb3 0x317414482030b46 0xdac360849908f2) (w 0x21c0cc8cb908f3 0x36a439d8315062e 0x26c43988a7b14da 0x2a4474a8e970dfa)))) (q (q (q (w 0x1acc32c86451526 0x9c3aa41998d56 0x30f40c4806d0e17 0x341c29884b70332) (w 0x187c4a045798af2 0x17f46bb4755933e 0x23e447589010ec7 0x35de47d882d11de)) (q (w 0x20cc41b8cc7107d 0x1cc453d83170676 0x331e74a8f950dfa 0x2194411876310cd) (w 0x11e23b1c85b10ae 0x36a418a8197010e 0x29b43988a93062e 0x3a5c37e89b10e76))) (q (q (w 0x3b5a23cc7631d2a 0x32e66be8cb90eee 0x26c4536873b1669 0x2a4c5488e970dfa) (w 0x37ac6ee4b358d56 0x61c07984cd048e 0x32e26bec00d000a 0x14c46be8c3d166a)) (q (w 0x1aac3778b6f0d66 0x278c3534b358b16 0x2e7c1de8653099a 0x278e37786ab17da) (w 0x1acc6838b351ae9 0x147c39a4b358af2 0x365a39aca7b1b52 0x1bf40c3873508d6))))) (q (q (q (q (w 0x3a540cc8e97187a 0x1aac29884b70ec6 0x19643558755001a 0x341c3598579166a) (w 0x19743da82c28333 0x222a2bcc4cb099a 0x1e043d18883175a 0x2ce232cc0bf01e2)) (q (w 0x19642658a730cba 0x62a32ccc87096e 0xdd402b85e31482 0x38c5488cc703e2) (w 0x1cd632c8579017e 0x2af45eb80e30315 0xef40078653099a 0x2fb463285dd173e))) (q (q (w 0x1bbc5b78005172e 0x259a3b1c58b0d56 0x21b44cf8941175a 0x1d8c2bc8735017e) (w 0x1aac6ca86ef16de 0x341c0cc86590b16 0x12dc23c47358a62 0x11e635586450a62)) (q (w 0x19445eb86550a4d 0x1aac23c8d770162 0x197453383bc88f3 0x2d3c05f84cb099a) (w 0x267c4a0896707da 0x1439a847910da 0x365468385310cb2 0x15e21dec1990d56)))) (q (q (q (w 0x11e6359884f1daa 0x21d432e80f11671 0x11e45f68763173e 0x321c2c586ab16de) (w 0x2c223cc6b311b2 0x17f446486bd1cf2 0x1f1c23c88df07b2 0x2db43be87750e0a)) (q (w 0x2374472882b022e 0xef442788d3119e 0x341c35985310332 0x2bb20ccc6ab1b2a) (w 0x162c3778cfb184a 0xf660cc86ab077b 0x202c11a82cd13ad 0x3cdc49d87e511d6))) (q (q (w 0x5fc2988d8f1162 0xf640cc818102f6 0x149e091851e88f3 0x1aac1ec84790cb5) (w 0x149a1ecc6b31aea 0x25f223cc9bd0eee 0x33f460585fd8c2e 0x8d416e89d68ca3)) (q (w 0x1f9449f88eb1016 0x180a32ecf371276 0x23e44ce89990662 0x29b439d889712f6) (w 0x1bf44d8837f07da 0x180e4de8479169e 0x132c23588950a4d 0x305c0918603017e)))))))) (q (q (q (q (q (q (q (w 0xb144f746038cba 0x23ac198823513ae 0x3cdc49d892f0fca 0x1fbc11a8ebe8cbb) (w 0xfb439d88f91332 0xb144de8b4f1362 0x1cd62658d89017e 0x11e435180bf1a51)) (q (w 0x1aac39a846b0ca6 0xf04301865d182e 0x5ec0bf8a8d0ca2 0x1594298858b0302) (w 0x6641de83d90ad2 0xef432d86ab1a0e 0x1acc6ba81990d56 0x321413e8e928333))) (q (q (w 0x31ac27384e3047a 0xb1431f8ac10456 0x1a9c1ff84150836 0x375425286530ae2) (w 0x24fc58c8c6d0bba 0x23ac40583311856 0x14c44988903125e 0xef60cc86ab0c8a)) (q (w 0x20641ecc3311855 0x15964b688f9133a 0x1bbc6cd86038c3e 0x59c0b183bd0a62) (w 0x194635581990aea 0x194432dcda11ef9 0x1aac0cc857502ca 0x1f1c5fa89fc8ca3)))) (q (q (q (w 0x267a32ec3310e76 0x19443aa47358c3e 0x17d45e046518d56 0x3cec32e8ae90eea) (w 0xcc449781231272 0x1d8e37785311b36 0x38c7c982f10af1 0x215c3b188ea8f6b)) (q (w 0x55c4d8865c8ec7 0x23e44ce8123059e 0x197630f8865117e 0x19743f2c61f12bd) (w 0x122c38589e28cbb 0x23665f685db1baa 0x2dbc3da87630cba 0x64435585310dde))) (q (q (w 0x375232ec1990ca2 0x3bdc23c8bed08d6 0x2c24f1c92f0a62 0x132c458865317ae) (w 0x202c4f180bf0182 0x664359893110ae 0x1aac3778b6f0ca2 0x3a74665885c93c7)) (q (w 0x290645b896d1022 0x1c1430f89f510c9 0x1f945208f630f1a 0x15c443e86a69483) (w 0x2fb46ea84a50ca6 0x1aac3778b6f0332 0x21f40588a4090fb 0x14c432e817913c6))))) (q (q (q (q (w 0x66432d86510aea 0xf643fd465b8d56 0x197642e885110d6 0x196e355865b0ea9) (w 0x14c40bb88d90c05 0x19443b1865b0aea 0x1aac3778b6f0332 0x24c4774892e8c07)) (q (w 0x2eb4774896c8ec7 0x2fc54887630fca 0x10542b884a50996 0x194429886030866) (w 0x2af2301c1990d56 0x37546af8763894a 0x19745f685dd18ca 0x1bbc5b787b50a62))) (q (q (w 0xf64407465d8d56 0x2eb44ab896511de 0x1ed42bc8565017e 0x37543b1800e87b3) (w 0xf645f685dd18ca 0x1ed42988659077a 0x197435586ef16de 0x664328865b0c06)) (q (w 0x159430f83bc87b3 0x132c5cf80e3177a 0x11842b884a50962 0x14c430183d9082a) (w 0xef632d81990d56 0x10cc2b882491095 0x1e0c2658585094a 0x2f045a78775017e)))) (q (q (q (w 0x267c4a0896707da 0x5f41de897510da 0x15d429886510cb6 0x25ba0ccc6ab0332) (w 0x3b1449c43bd8c2e 0x6660cc83d99b1e 0x6660cc86b31ae9 0x1cf43ba8a6d0bdd)) (q (w 0x3c445748c5b0e76 0x24fc4058cfb05ba 0x13dc27c84f50662 0x250449a892f11d6) (w 0x118629889311272 0x1182258c5890331 0x118635581990c3e 0x664230858912d9))) (q (q (w 0x13d61de896c88c3 0xfb408c833b1469 0x12c40b385748acb 0x2252230c4610d56) (w 0x3a7442e8bc10246 0x14c4258895712da 0x31ac475446188c2 0x1aac2688941125e)) (q (w 0x187c47c44b18456 0x1e343a18c5d0af3 0x1cd426885310b06 0x105413d822b0962) (w 0x664255857d0ae2 0x12c61ec86ab08c2 0x15c420a824704f5 0x12ac35584610afa)))))) (q (q (q (q (q (w 0x35d41ec84b10332 0xb4c5ee41998d66 0x241430f891a88c3 0x26d20ccc1990963) (w 0x2ef22b8ceb50182 0x371c4af45898cf6 0x1a9c1628c5a8c07 0x196620a884a8ca3)) (q (w 0x194232dc5dd18d1 0x1f8a328c6c10cc2 0xbc471f465d8126 0x1d8e52981548e6b) (w 0xc523dac1631021 0x27ac47d47e3958a 0x212e5ca836e8fcb 0x215a43ecd9d1281))) (q (q (w 0x3e2246cc833181a 0x67c5ff49b58362 0x35ca4f1c12f0256 0x73c2e349eb838a) (w 0x5e418343b98772 0x29ce0fe819e9483 0x1fba55ec0c1149d 0x123c15f4ae982e6)) (q (w 0x2c36586893e891f 0x24fc58cc61f1339 0x2ce62108ba2966b 0x2ce659c88950a41) (w 0xb0c6b880e9033d 0xb1412a8ace96db 0x2b3e0e68d090586 0x38742e8860b1cfd)))) (q (q (q (w 0x10444894b97942a 0x244e228863f077e 0x37d25cfca7b0a41 0x6044214ba3837e) (w 0x31ae2ee8cd697eb 0x31aa65ccc8110d1 0x6cc2ee82fb19ba 0x1be44264c6b8ae6)) (q (w 0x1bbc1fc46f99d62 0xfe627b845118f6 0x197a663c2671eed 0xe0c598448f891e) (w 0x1469d4b3199a6 0x28d2665cdbf077e 0x295c25f4a358232 0x335e59e858e94af))) (q (q (w 0x154c1fc8b3d161d 0x337676184511e02 0xbee17d82f51ab1 0x3a6a683cf090451) (w 0x1472694c155137a 0xfd451d4d3b87ce 0x35de1628ede9ae7 0x39326bec70b1149)) (q (w 0x36265de8f170532 0x3662180c2990601 0x3d2a0f0c5d103c2 0x26cc62d4d9588ae) (w 0x8ac05a4d9b93ea 0x2d61b6836b058a 0x36766db842d0b1d 0x36a61728dd30d4d))))) (q (q (q (q (w 0x3424011859b1ad5 0x26c45bc4dd5839a 0x2f846774df98e76 0x1ad44704be1822a) (w 0x9947374e0392c6 0x2aa60748aa89c0f 0x642674c0f119d1 0x87c0a84e1189fe)) (q (w 0x38de1368e5c9c5f 0x374e1728dd31c39 0x1fe24f807f0e8d 0x2ef224fc48916f9) (w 0x86c5b047478cfa 0x34c3c74e3f97aa 0xbcc6a840d381b2 0x3470a40d985f2))) (q (q (w 0x38561718d5085f3 0x397637f86e31d41 0x14725c2c1d51709 0x32f44774e5f8a6e) (w 0x39e603281a09cdf 0xd4471b4e7f80d2 0x198c52e8b3e9c6f 0x7342e34b3f9cca)) (q (w 0x3a6e2288e3e9ccb 0x34d274eca5702b5 0x34d2759c25b022a 0x1db465f4ec184b6) (w 0x3b1623985229d87 0x148a76acb8710d5 0x5ec41047778eee 0x3bde33e86a29daf)))) (q (q (q (w 0x27ea689c04b1a25 0x2fda69cc5531a72 0x2d8432086090bb6 0x1b525fbc5530c7e) (w 0x1744319869d1996 0x332e5fb85530bb6 0x137626e877f0a9d 0x13c469f8ae318f5)) (q (w 0x28022a7c55313f6 0x3c6a3bfc6d50d36 0x2e545734ae38ba2 0x3c2636286a295cf) (w 0x2ee2789c5cb1211 0x3cbe2e88f299e36 0x1774540859b1769 0x48c3bb89f49e6f))) (q (q (w 0x3d2e11e8a149e93 0x19fc79b8e930c16 0x313c4484f4d977a 0x4c00780090c12) (w 0x2bc471f8bd51c82 0x3cdc2d5867f1e9a 0x2ef43a385d11e36 0x224678486388e8f)) (q (w 0x4c00780091891 0x1774377860b0013 0x1bbc0044f099122 0x18fc11e88910bba) (w 0x11cc28f40099e12 0x18c02c81909e13 0x2c3c25a8481035e 0xa5c35686cb17ee))))))) (q (q (q (q (q (q (w 0x176c30483a30c66 0x3bc433f86a70dde 0x3a5a02cc8910012 0xdbc39d80639362) (w 0x1ac5c38e99192a 0x18fc36a822b0ada 0x6dc66589df00b2 0x1a9c14a86ad058a)) (q (w 0x22442ed80090cfe 0x154c3a386af0dde 0x25ac30e896c8013 0x1d04513858500b3) (w 0x332e1b58c949123 0x2422884331122 0x16ba7a6c3290e8e 0x3c9c5784f4f86be))) (q (q (w 0x3a9c7a783610372 0x1d1c0048f4d058a 0x2354418883886c3 0xcbc64f4f2791e2) (w 0xb1474c8ccb192a 0x19f435786a71122 0x114421981b915e2 0x2e4a448c5af1d4e)) (q (w 0x113c578856d0cfa 0xd844488ebd1997 0xd863a380091d4e 0xd840da8daf15e1) (w 0xd863a380091d4e 0x63a448cd2911a5 0x36be22a845106ba 0x1abc448cf951121)))) (q (q (q (w 0x10cc2c2878d0e0a 0x2fc56e86f89e9b 0xcbc35788d495bb 0x22dc4088aa50ae2) (w 0x2b747a688f11072 0x1a9c25282f705ca 0x36bc66586ad1726 0x6ec33f8b8715e2)) (q (w 0x3a9c2288361036e 0x1b3a1b0c0090e8e 0x2a942b845ab8b56 0x1b3e47888b71022) (w 0x84410b8d070d45 0xa542bb8f4f0b26 0x2e4c35384510d5a 0x15de2988ea70b56))) (q (q (w 0x164e793836b1601 0x217456ec53910b5 0x164c39d80631046 0x1abc2d7835f1b06) (w 0x11442bb865b0d5a 0x1a9c14a82c50652 0x14c475385ab1726 0x243a383611d7a)) (q (w 0x2bb4031c06b0013 0x38c6ea43618e8e 0xf4c2df45779a12 0x3cec47545939772) (w 0x16be26f8c008b57 0x7da32dc2d31621 0x100c3a3c3f30eb2 0x149c29182050082))))) (q (q (q (q (w 0x1b9c3bd8319062a 0x48c32787af0f5a 0x1d6608b8c70840b 0x8a222ac4550c7d) (w 0x3ce2580c6370b76 0x17543204b9386a2 0x300614a8cde9773 0x3d1a665c11302a9)) (q (w 0xd243c44cdf85ea 0xc043544d83868e 0x334411443018d46 0x3346357801a8d47) (w 0x21626d7c09b04ed 0x3af6089813502ae 0x3c9e320842d0b85 0x28f42b185d31afd))) (q (q (w 0x1c1e0ee87069e73 0xc9c42c81391611 0x23b41158221157a 0x300417a828d1aca) (w 0x2d8255ec1bf036e 0x17442df8ee5085a 0x2af44064b0992a6 0x2ef46288b0905ee)) (q (w 0x16fc01689090d4a 0xb64a985d10b82 0xa6462b8b09180d 0x2af64a989090d3e) (w 0x336c0db82251ac9 0x6c0168abd1e2e 0x17442e08cd11166 0xb6052894f12a6)))) (q (q (q (w 0xca412a8ed3064d 0x2d741b582ab106a 0x1a543e087430e5a 0x22cc00d88ed14ca) (w 0x3af45ff4abd8d1e 0x24241558255064e 0x1c143968229037e 0x29dc16286950f82)) (q (w 0x25544598abd1b06 0x6c11481bf004a 0x164a55ec0a5129e 0x172432085bf085a) (w 0x253c4848adb157a 0x9543744abd814a 0x3b4c2e483271b32 0x291c4e080690d2a))) (q (q (w 0x1cec39f8b93125a 0x28bc1b788350c3e 0x90c12388ed14ca 0x1ad44a18abd0456) (w 0x2944a788b31212 0x25544a6868f0036 0x1a542e48d988dd3 0x29941b7873f1382)) (q (w 0x8ac123822111da 0x2944a789090036 0x27145ae4abd8d1e 0x2c2634788ed14ca) (w 0x20343e087050eb1 0x29dc16282f30d2a 0x2944a788b31612 0x373429b87ba901b)))))) (q (q (q (q (q (w 0x29dc0c082c5128a 0x352a4a2c68f02f2 0x1eec2c284e509c2 0x34740d48edb0a6e) (w 0x22144a381770fce 0x5620d4c8b3120e 0xdac1a081a90df2 0x1efc3a18705144e)) (q (w 0x23b453286950f82 0x21644068835128a 0x1ad418f894300d6 0x35942e489550d1e) (w 0x253c4da878904fa 0x29600d81f9014a 0x2af4052861f1259 0xb4715894d0dd2))) (q (q (w 0x166c7778cd112a2 0x8ac2e489c6805b 0xb2052c63f0c72 0x1c8a00dc01b0d66) (w 0x17a4290402d8ea6 0x2bdc61841a98d86 0xbce1798a768dd3 0x1d4e1a8834f1ab1)) (q (w 0x350c74486910c99 0x29543be872d019e 0x1de623987790f56 0x23ba3bec40f0861) (w 0x135c3a847ab93da 0x1edc5b5480d89a6 0x2cac58748858e76 0x161c5358cbc9167)))) (q (q (q (w 0x110c443492d89b6 0x3c2c2904943887e 0x29ec298855512c2 0x29ec3af49458dfa) (w 0xcec4fa86fd0e62 0x1acc4cc88df0ebf 0x840868034928f 0xf942e281e300e2)) (q (w 0x141c2eb83af0d52 0xd6604851e8043 0x1e42038c1cd1291 0x3cfa0f1c12b025e) (w 0xa541148d6d042e 0x271e03283d887cb 0x9b43c8806907b1 0xbb479f49c7938e))) (q (q (w 0x271c16149ed85c6 0x1843c849c780e2 0x29964e380e501d6 0x2a220f3c1e71bb9) (w 0xe944a78abd89be 0x25246b685c516da 0x7ac532886703ce 0xad415b891f1e7e)) (q (w 0x268c4f6881b138e 0x1acc712894883cf 0x79c0d989c7056e 0xb941778f3e83cf) (w 0x12471941e783ce 0x8c193816103c6 0xad415b86b507ca 0x5860f381f9138e))))) (q (q (q (q (w 0x1e44032861f1275 0x271c01181611cd6 0x1c415e41e79332 0x5840f3831d00e3) (w 0x5841138e1883cf 0x79c4e3891f03fa 0x3a4078879082c3 0x79e05f8b7881e3)) (q (w 0x20fa1f2c4731761 0x216a2e2c99f0a82 0x271e65f84bd1e32 0x27b647182cf1191) (w 0x230a3d5c7ab11a5 0x48c46f4a659972 0x345c1894b0992c2 0x2ab25b5c73114da))) (q (q (w 0x1d625c9c1b10c16 0x28dc64e4bb19882 0x302612d8eab180f 0x3a22620c24315b5) (w 0x314628c4bd14a2 0x334635683fc9973 0x1a940d983e10bc1 0x34461c4cdb9b3e)) (q (w 0x3c5a068c123169e 0xb3c40e89a718a6 0x248c4c282c5059a 0xaac187836a9a87) (w 0x266a0eac1d503b6 0x60447e430f8c2e 0x35b653584ba9a97 0x360e16680c11541)))) (q (q (q (w 0x33326cfc06b14c9 0x295c6404e19859a 0x26bc13d4e25819e 0x98c72580f884f7) (w 0x3e12715c2b51566 0x38ac15a86af1cea 0x7a46ee4e2b84de 0xad4131826f1d02)) (q (w 0x15dc0c84e758572 0x15de02b806100ca 0x17841cc83e11e55 0x3af6131826f1d02) (w 0x2acc07c4ed3856a 0x15dc7698229047a 0xad4131826f1cea 0x15de71581fd0572))) (q (q (w 0x8a4715c23d01f1 0x399a769c263024a 0x13dc3538ec71ba2 0x3b4c1378ebd1baa) (w 0xae40fe82b51566 0x15c03285771cea 0x30ec54e878a8aef 0xae613681a10572)) (q (w 0xad615c82b51c19 0xae65228cd51681 0x25ba3c5ce6f11d9 0x15dc15a4b419f2e) (w 0x23ec783836c856b 0x30ee6dc885c8aef 0x25ba66acd4511e1 0xad221ec439087a))))))))) (q (q (q (q (q (q (q (q (w 0x177474042b58d5e 0x39cc0a54d4585de 0x3e41778d450582 0x98e15a826304de) (w 0x21b2137c2471bfd 0x351647288471bc2 0x36e60dc8ef91c7d 0x3746172867b1c39)) (q (w 0x99c33d848f18c9 0x1a6c2474c6585ca 0x3756571891e891f 0x136c733c0c50979) (w 0x39ce35a89569cdf 0x52a261c4c31a7d 0xa4c7bb8ddb0caa 0xafc7078d090386))) (q (q (w 0x2c4175868f0582 0x8e47e189ac8297 0x34fe49d80b105d6 0x26b649d81cd1359) (w 0x1a941f081c70bc1 0x331c6d4829315a2 0x2acc347823f1aa6 0x370c049890505d6)) (q (w 0x1ac44974e0f8162 0x215c49884391dd2 0xd8c0be81670302 0x3dd435588cf1282) (w 0x26b470783771722 0x2fc05882eb1a7e 0x70c5a943638296 0x15044a344399ab2)))) (q (q (q (w 0x25847858841134a 0x25224a3c6b110ce 0x26b605882eb1f86 0x336c54e80231cf1) (w 0x377c0498da90526 0x2c417582251b86 0xac03580f499b7 0xf842f085c71a36)) (q (w 0x24c6d48c5f020e 0x2c41758dc31bbe 0x8fc66d82250b36 0x331c1128dc299b7) (w 0x26b411f823919b6 0xbac347814b06c6 0x301c5bc414b8162 0x149c3238496847f))) (q (q (w 0x1cc453d8a6d062a 0x14dc4fa81230dfa 0xbac7e18d8086c7 0x26b60a582470162) (w 0x37ba603c2eb0161 0x17c0c64cdb9bb6 0xafc0358bd7020e 0x29dc77d829d06a6)) (q (w 0x1e7a69fc0b1180e 0x2154297888b1eae 0xe1c00a89110282 0x5062828c530af6) (w 0x244448680bf01a1 0x195457882bf119a 0x1adc55d8dab0cf2 0x2ffc048811081a3))))) (q (q (q (q (w 0x1b4c29783950966 0x3443588e4d0d16 0x10ac216814117ae 0x3dbc1ef84330896) (w 0x17c03280690c7e 0x21fc108821d00d6 0x2c469f8d591786 0x301c53b8dff19b6)) (q (w 0x6c421c40d1848e 0x91c6ff80d10366 0x37fc0d9843881a3 0x123c35b4141848e) (w 0x165c4098cdd17ae 0x336c6ac8efb053a 0x1d1431f821d0282 0x29dc7e180d108a2))) (q (q (w 0x91c6ff89ad180e 0x50635780d18296 0x2acc725826300e1 0x3440a080b105d6) (w 0x52e15a82c08283 0x342131c2eb1b86 0xd1c53b42bf8d66 0xa415f8e771c92)) (q (w 0xbac55982631b7a 0xa6058814101a2 0x160a068c46b1c49 0x52c15e414189b2) (w 0x98e2ee86408297 0x18e20f84f100c5 0x363a15fc5a91f45 0x37c50143df883e)))) (q (q (q (w 0x123e2778aa68873 0x822bdc57306c1 0xb8c5a64021889a 0xbe600882f88cab) (w 0x36e2369c00b1d45 0x172c58e487f95c6 0x15962a08564935b 0x782280c5011ded)) (q (w 0x37fc13d41e18d5e 0x280e3778b6e84f7 0xefa553c6ef1651 0x2c7602683bf8aa6) (w 0x310a2c9cf1b0b25 0x26c2654b29832e 0x1c1e2cf8706969b 0x271a3bfc6090efd))) (q (q (w 0xac26149c7896e 0x1b4e00886d28987 0x78200ec68f0039 0x6dc5cb41e195c6) (w 0x2d360498b4c96df 0x35921d4c3930751 0x13643dd4b978ba2 0x2be657c884c97af)) (q (w 0x203a32bc657098d 0x1b644354c078186 0x2b440e34c4390b6 0xa420f8fbe99b7) (w 0x2a747068d0299bb 0xbac0e68e711a12 0xa420f8fbf0162 0x331c66d8da89a7f)))))) (q (q (q (q (q (w 0x3f0c67282391aa6 0xa420f8dc30582 0x2c4175868f1a3e 0x337469f800d0022) (w 0x2e5a663ccdd039a 0x107c5764b979cda 0x91c7e1802919b7 0xa666380b105d6)) (q (w 0x136c7b88537101d 0x2c625b85870b0a 0x147a175caf71545 0x14c0a84895912a) (w 0x4440c1803680a7 0x14b40f48ada95ef 0x21b4678885095b7 0x233a663c85b109e))) (q (q (w 0x337642b892f0246 0x339674a83ef1d2d 0x33c6003800d00d9 0x22a269fcaf910d5) (w 0xb3c4d149ed93da 0x11926a9c8c111f6 0xb3c62d4d8187a6 0x219c11a87d89b1f)) (q (w 0x2502663ccc710a2 0x332c0a84da98a6e 0x1e343828a069997 0x2726d5c81f1af6) (w 0xd0c4724db981ae 0x542549ca931056 0x24ba021c043028a 0x90c71541459b52)))) (q (q (q (w 0x33de1988cf69b53 0x36f65a183a51d39 0x12fa6e1c61711f5 0x299a6efc2b114a2) (w 0x16643278def84aa 0x26a22ccc6450b22 0x33c4314e0d9ca6 0x26bc6674e0f917a)) (q (w 0xa400d4ccf8956 0x90c131407d80fa 0x38ae1018b2884c7 0xf618a8313007a) (w 0x62a105c3cb0415 0xcec2ff47358e6a 0x14c44118ac50bff 0x2154430858f19fa))) (q (q (w 0x335e1fc8cd69c93 0x280a724ce49109d 0x197a729c6390d96 0x321c13883a10d3e) (w 0x122c128859702ba 0x21420aecc8704e2 0x31a46af43a19a9e 0x37442e8887f199e)) (q (w 0x1a7e42a8861151a 0x31562e88ccf18a9 0x215451e869f151a 0xb741d0469f90c2) (w 0x3422634c8510ff6 0xb412e4c8781c6 0x192404285f10756 0x310c5f8851f0a3a))))) (q (q (q (q (w 0xb6435885b08e6 0xb5c0168c8710b1 0x1dd415085ad058a 0x21ac63f87c70fa6) (w 0xdac01488510686 0x31fc3e8874318d2 0xa4428834315ae 0xb6435886d1046)) (q (w 0x3f0c738826708bd 0xb44348a8d058a 0x2cf451e8cfb0d3e 0x216298886110aa) (w 0x17ac3598a35109d 0x1cf453686c30bd2 0x21a443280850742 0x21441a1869f005a))) (q (q (w 0x2cf442d85310052 0x33ec4118a3d10da 0x3922016c86110aa 0x216397877514da) (w 0x1cec39e86b309a2 0x1964115836917ca 0x114459e885b0836 0x21b44118343151a)) (q (w 0x218442a8cfb147a 0x1cec042873c84bb 0xe8c2558b5d0d66 0x2fb44358d3f04ba) (w 0x33ec411885b08a2 0xd945468a3d10da 0x215459e802d10ca 0x27ea042ca9110c2)))) (q (q (q (w 0x91c32c8bab1bd6 0x2a442288a031522 0x215451e8b3d0d66 0x214428802d10c2) (w 0x162c3204085951a 0x1a5442885c9048e 0x1f443a18ad706d6 0x21a463f87cd1382)) (q (w 0x21462a886b0a62 0x215451e886d151a 0xb4c585425d90c2 0xe86435884d1a7e) (w 0x18fc2e485fb1599 0x11cc44c441b8c82 0x162c123841a8957 0xe8412e834310a2))) (q (q (w 0x2a3462a886b15ae 0x14c4016808510d2 0x33ec4118a3d10da 0x3b7a016c86110aa) (w 0xb46d8408585e2 0x302c30c8978805b 0x2a2c2b38563147a 0x28f43658c1c84bb)) (q (w 0x25241c184510dde 0x3d4c29043a195da 0x257441e8863022e 0x2bb422889fa8ac7) (w 0x162e1d085550ace 0x2584433894515bd 0x14c42b186191082 0xf9c03585550ad6))))))) (q (q (q (q (q (q (w 0xe8412e844d0862 0x178212ec58b1f7e 0xf621d0c3dd0c6e 0x3722224c58f0892) (w 0x6e40d883dd16e2 0x212c37c8a4287bb 0x1be4665456395ce 0x2fc448458b8316)) (q (w 0x162e2c5817b0222 0x178646f861711b9 0x23e445f8af51339 0x354c41888fa8d3f) (w 0x5ec34f86171082 0x26c4371873b0ac6 0x1784546858b0dfe 0x6fc181803700d6))) (q (q (w 0x17045e9823900d2 0x373c28084b31292 0x6dc1158399094e 0x1ab435782190362) (w 0xf7403c86ab0b36 0x86c36a858f0892 0x29141ec4079842e 0x1e62c781b900f2)) (q (w 0xf7403c8a191291 0x1aac2cd86d50892 0x8f410b821b0b1e 0x2c78d8c4880f3) (w 0x2a7210cc0150022 0x1e410c83a1044a 0x237203cc1b10b1e 0x30fc12e42198d5e)))) (q (q (q (w 0x6e42e58a3d0aaa 0x29203cc6ab00f2 0xb3c45f43a1859e 0x112630f883e87bb) (w 0x234c08b8ac51055 0x2fcc0aa45019d2a 0x162e22488328ac7 0x1bbe419832f11d5)) (q (w 0x22124a2c50b1e2d 0x93c5dc4a3589be 0x3a245e78afe849f 0x1bfc37186fd0e62) (w 0x2a2e30f8e8e9487 0x20a2566cf251169 0x1fea57acadf1902 0x3d02585c86b09be))) (q (q (w 0x1ea418c85230bee 0x11cc37e873114f6 0x208c41b85011122 0x17de415825b107e) (w 0xd1416785f30ce9 0x1b8438487b30e6e 0xac414281f303ae 0x1b8c3f183191d12)) (q (w 0x1bf437f87310f52 0x1ae4412883b1122 0x208c3568501106e 0x1aac421825b107e) (w 0x134455142859056 0x2aec41c8035068b 0x1ac441b86ab108e 0x26c43c186fd14f6))))) (q (q (q (q (w 0x316c1528b54806b 0x6c01a8187105a 0x211c15080bf019e 0x26c439d85010d56) (w 0x1acc41586b11d2e 0x194c6bb46759046 0x20b42658c5b176e 0x211c01a818709f2)) (q (w 0x1cec359882b0d56 0x198468b46539362 0x316c5db831714de 0x1aac423882d0662) (w 0x29b43988501107e 0x3a5c4d8873b0dfa 0x208c359882b0d62 0x2eb403288328e6f))) (q (q (w 0x1e7c39b81871576 0x35c07080e3020a 0x20fc41b86ab017e 0x1ac435988231056) (w 0x20b419881468e6f 0xd432981870f67 0x140435588470e6e 0x20ac3588e970e06)) (q (w 0x1eca01ac8230d66 0x20ac35588470052 0x251455d46538d66 0xc5c16289470bde) (w 0x316c5db8617193e 0x1aac423882d0662 0x1cc4280883f106e 0x1cec37e8a6d14f6)))) (q (q (q (w 0x20ac3588e971362 0x126a39bc8230d66 0xfac2f481410886 0x1f5c5a78c391546) (w 0x61c0c18abb1072 0x20bc41486750e6e 0x20dc35588471076 0x1bf45368501107e)) (q (w 0x1ac474b89b10f06 0xd403e88231056 0x23621f5c8430d66 0x97c23a80650c3e) (w 0xc5413f81db03e6 0x317462d879f062e 0x20b406f80d50662 0xfac15080290ca6))) (q (q (w 0x29ec39d803500fa 0x1bf44d887030e62 0x1aac423883b1d2e 0x1404415883f106e) (w 0x210c35886b31046 0x28ec02688a4806b 0xa4416404d93be 0xfae16982dd1052)) (q (w 0x160a23ac0f70139 0xdb41b585850416 0x26c437b873b0f06 0x37ca105c32f0dfa) (w 0x1fe2329c16702e2 0x91c5b043eb87d6 0x1cde3228c568ceb 0x1ece50a841716c1)))))) (q (q (q (q (q (w 0x1f5e23f84f30995 0x1f8e45b8d3510b9 0x21e203fc3cf00fd 0x30f21e7c0d701c2) (w 0x7b41f1482580d6 0x11cc3bc852683db 0x149e30b88f887c7 0x149c47d47798052)) (q (w 0x20ee09185228a4f 0x236640c861d102d 0x1fda4a3c4d90971 0x1b663f487f50db2) (w 0x2d3e40b817b1079 0xb0416181eb1c89 0x1acc2cd4b718b4e 0x10542078b98975b))) (q (q (w 0x2c245a5881a882b 0x26cc4de4bb990ce 0x1c6f24bcf98b6 0x2fce578839e97e3) (w 0x359400286fb1bb9 0x378c351821103fe 0x2c9a605ca77048e 0x187c4194b278366)) (q (w 0x17040f585e498af 0x321e26c862c98d3 0x1dbc52d8743181d 0x332e30b883e981f) (w 0x316a329c653139d 0x28824e2c2c5138a 0x316a314c6290c5e 0x8d447c462f9452)))) (q (q (q (w 0x195c60d4a218fde 0x2a0450483a307a6 0x1ecc2788bd9177a 0xf4e2e88ae31bfe) (w 0x195e0de8e411a6d 0x662540c2251a35 0x26bc5ed4ab5956a 0x6660cc8ab515e2)) (q (w 0x132c353865d0cbd 0x165c646847f0cf2 0x197620f84f10af6 0x17762ee8c8f0d51) (w 0x4a139c2730cbd 0x311a1abc35306ae 0x35ac003802b1b22 0x25aa55ac59b038e))) (q (q (w 0x9c6b54bdb9ee6 0x38f2013c1cd1cca 0x39b4683437386e6 0x17446054c478422) (w 0x16fc2168d80991f 0x1a8c03a86b30b36 0x359420b81b103f2 0x345e014863b0c82)) (q (w 0x1b467880491ab9 0xd24114816d004a 0x357601481b703f2 0x37fc1b982f31ab1) (w 0x341c18f8a769aef 0x36066bb8f8b03d6 0x35766ae8d170052 0x378c17e8d251aed))))) (q (q (q (q (w 0x21745eb886a9b23 0x2aec5328af515ae 0x2b5c2f64dc98a2e 0x1ae44328a8710d2) (w 0x1ba446245ed8d66 0x3a8445b882914d2 0x1bf437f86e30bda 0x3e1c359801b1b92)) (q (w 0xb14082810f037e 0x7e472582291a0e 0x5b468b85c90052 0x364428b81791576) (w 0xa46ae8d810d72 0x2a42543c6b91a2e 0x11826aec78100d2 0x249c48880c109d2))) (q (q (w 0x35741c188af1012 0x4bc095832517fe 0xbaa6aec6b30b36 0x36ac46242eb89d2) (w 0x202a6c0c7a100d2 0x20643ff861f00d2 0x145c35c8d8105d6 0x24c40df8d1a9b03)) (q (w 0x198c30f801b1492 0x25cc4b880c1167e 0x166c4b688b71022 0x2cd46968a829b23) (w 0x1ae47b687871382 0x6c2688cb49a5b 0x20743318bd70f76 0x346a6d5c53705d6)))) (q (q (q (w 0x37343b54dc9844e 0x269c0608dc90036 0x34b46d5881f118a 0x166c6c885371b02) (w 0x21ac17587fa9b03 0xc9c0fe8d8110ba 0x204c77d86b31aba 0xb140f58309060e)) (q (w 0xa40c6834b14ee 0x1ae45438d170b92 0xb143598d2c9abb 0x1ae47c5837314ee) (w 0x35740358a3315da 0x1ae468b85c91bfe 0x7e417d4a87950e 0x17441b986a314ee))) (q (q (w 0x37fc0148a871bc6 0x25c2543c6b91a2e 0x31c435986ff1a5e 0x22dc4088973154a) (w 0x187c7af4aa590ba 0x1fe43ff86e91b56 0x2cd2696c2eb1032 0x2d2400d84d1196a)) (q (w 0x269c5d880c108e6 0x2314422886b0f42 0x1acc5528d2d103e 0xa417d881300b6) (w 0x5c40be85c91bfe 0xb14543818300ae 0x1ae428b8d1703d6 0xc242e88d0680b7)))))))) (q (q (q (q (q (q (w 0x60c014805b03f2 0x16e35c8d17150e 0x29dc1b98f8b177d 0x37fc35c8a8700b6) (w 0x204c0f28ddc80b7 0x2a1e683821103fe 0x2f9c3ed846b1119 0x1b9c4e0869907d6)) (q (w 0x161459a878d0f0e 0x2044572897287d7 0x2b9440147db916e 0xfac59a88a9111b) (w 0x133400d8dcd0fb6 0x36844e5868d0d6e 0x17240b6806b02be 0x2aec03a81bf1602))) (q (q (w 0x10cc1148deb0a2e 0x2f0c108821d0c7e 0x3d0c0148a87036e 0x57e02d86b914ee) (w 0xfae46a8f57109d 0x31143c68be910c9 0x2e7a346c5851eae 0x27d467286fd0bea)) (q (w 0x1a3442e896d0fb7 0x191401a83eb158a 0x1d40af818d0d6e 0x87455d863f0866) (w 0x29dc19485171786 0x1f6a01ac6b900b6 0xca442e896d0a2e 0x2b1428b86b91576)))) (q (q (q (w 0x17bc346883e82bf 0x1b9c3ba8a6d062e 0x16143c687830f0a 0x2aec1948ac502be) (w 0x20aa346c5170d72 0x2bda1f5c68d07d6 0x34a440184d1017e 0x20ac42787591546)) (q (w 0x1a3601488a911aa 0x2dfc4fa85f510c9 0x1a34562815f062e 0x1c143738775144e) (w 0x1b0c3e887c70f9e 0x2eac31f80250bf6 0x174c19483eb0866 0x35641a98abb0536))) (q (q (w 0x2a1c7c58dff006a 0x29dc014805b1e86 0x35ea0afc5170d72 0x112478843eb80d6) (w 0x266a224c5170232 0x11ac3238b010cbe 0xc5c28f81f10bde 0x18fc0358449062a)) (q (w 0x29b436086c30bf6 0x1e0c3c286e70eea 0x1ae455d83eb0f1a 0xb4c37443eb8a2e) (w 0x20ac7ae88030893 0x28cc1f588a911c6 0x57c0b8816d00d6 0x356477d8353053a))))) (q (q (q (q (w 0xa45438f8b006a 0x1724194805b1bfe 0xd635c8a771e86 0x1a8c0ff80051d59) (w 0xd46f185d1188e 0xa435c8a771e86 0x1744576403580b6 0xfae1138d0682bf)) (q (w 0x119405d865902a1 0x1a4791818d1b42 0x2ee03a800700ce 0x9ce1c3801504e5) (w 0x35344548ee9116d 0x1be432f8db104aa 0x2bc432e84850036 0x112c35b82731d5e))) (q (q (w 0xa428b86b900da 0xbec17e82c500b6 0x165c01a82f51bfe 0x2bb2139c0750866) (w 0x2ec13985ef80d6 0x7ec10a82130c7e 0x1a7417a8d07188e 0x17442ed82fd05f6)) (q (w 0x16c6ff80290a2e 0x340214035806a 0x2ee0358b348087 0x7344ca41fb90d6) (w 0x1e82139c61d0452 0x185c4d042f580ca 0x1a3626c8c308cbb 0x30463882d31711)))) (q (q (q (w 0x1f6e1a18d788f9f 0x25424e5c17b1085 0x1ac5414a879f0e 0x2b160328a82954b) (w 0x1e3257bc36d11f9 0x2e260a08b01994a 0x30ac40e80d712a2 0x23f429b8bdf134e)) (q (w 0xca47d789a912c6 0x24419386af0d6a 0x26843c78d031882 0x2a0c3fe861700d2) (w 0x2e7e4cd80bf1246 0x17540e282431e4d 0x16e123805a9763 0x34dc5dfc2211ac9))) (q (q (w 0x25445c489a70ba2 0x1ad44b18dc90a6e 0x185c4d086af1352 0x166c05f8a830ffa) (w 0x21a45cf81f91336 0x1b0a5cfcac5154a 0x18fc3a985fb1c1a 0x287437e822b14da)) (q (w 0x23f4035886902b2 0x2b6c4d08faf08a2 0x26a454187fd0c2e 0xc9c35786b50652) (w 0x2e7c4b880bf130a 0x248c681899b0b36 0x2b16562878f0122 0x2c3c1ce81070a25)))))) (q (q (q (q (q (w 0x34dc31f84131592 0x309422882270446 0x1ff430b8dc91342 0x166c5cf89711506) (w 0x1abc56281f91336 0xb4c1574ac58046 0x34c0ac8868973f 0x2ec44d040d3817e)) (q (w 0x266c5418d510c2e 0x35425f4c1f90b36 0x185c4d08bb1047a 0x30ae2cd899b1506) (w 0x91c638c30f1341 0x8ac1b688fd196b 0x33964d488430676 0x7dc303871d0f39))) (q (q (w 0xec02885eb0e3b 0x1e760a686c3040e 0x134416980c1005d 0x2c3c0fa89a7103a) (w 0x266c3fe8f01030e 0x14c42a6854b12e2 0x1fcc18789a10f3a 0x260c490889f00be)) (q (w 0x1bfc3798a6d0dee 0xc5c4d8873b19ca 0xcec08a86fd0e62 0x210c01488c31bc2) (w 0xbe4348a831352 0x7dc037803900d9 0x24f430d861f046e 0x17444d3406f8406)))) (q (q (q (w 0x97c3a287fd059e 0x1e3c11a807b1342 0x17c03287f3031e 0x1c2438c871f00de) (w 0xdac101827f03b6 0x9401788fd06da 0xc5c0f88ce50452 0x1bf44d887310e76)) (q (w 0x21a408a8de11db2 0x210c19d8983113e 0x9603589a911c2 0xbe115824715ed) (w 0x81c01d80510e8d 0x29ec0a683170a42 0x399a01dc6f70e62 0x94541405189be))) (q (q (w 0x35441b98ddb00df 0x160a0a6c371130a 0x25c456a84e90d76 0x3644d3881d0302) (w 0xa453b88c305f6 0xcc419d88fd1086 0x27043c183170652 0x1bf437f89b10e62)) (q (w 0x55c43441f7930a 0x2e8c3b1420780d6 0x207418380c1142a 0x6c45e18179058a) (w 0x81c43481f7036e 0x230c541830d00d6 0xc3c4d08cb50052 0x1ff435c830d00de))))) (q (q (w 0x1ccc381820683ef 0x7dc47e8331062e 0x81c54141f79506 0xc5c3998703046f) (w 0x1ab40b1804284ff 0x20744a880b7114a 0x15ec4d384e909b2 0x25c42b6858709a2)) (q (w 0x11442278af100d2 0x266c54187fd0c3e 0x10e49189850866 0x1ff430485bd13f5) (w 0x19045d586ad1506 0x26c43c180430c7e 0x2de1948a97046e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,626472924402976964624937893966),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,14362787926),(14,1035928528602734689),(16,1121523315909451977),(18,9298248998071374676082),(19,1040455773099507895),(20,1581239),(22,1013431425616298014),(23,11807006210786967044156),(25,614090803558139176332473483398),(26,616566985941942809087406219355),(29,69288159443515200121044408734784372753),(30,6368939089060312379133258705018920),(33,7140034651294170750332813180117106),(34,66497856824778177679360139),(35,111611974123661),(38,8523368657784785199298),(40,12618117929805699014681),(41,66497856833785376934101137),(44,15436873824),(45,8892339555959957332059),(49,5132066196709630052102306700738752),(55,1135040159487852658),(56,131953744863410),(60,9335065929974877135021),(62,14362820694),(63,136128400686889749762659555718424179056646),(65,156547503123621811077211596800599509188642),(66,1121530462734835865),(80,1121529912375124149),(81,8892357587952331268290),(82,72846488431799449416114232),(88,106394770266968805148909648),(90,11806956645352944967740),(91,5132048865547530354584744423301146),(93,16644300920),(104,950307354829053983),(105,10552627565394461278322),(108,8929093428119875035250),(118,1040450275608092807),(120,8855405529915917942896),(123,963870386419859607),(124,1026919683100868776),(133,76473487377727441545355410),(146,132503433461929),(148,8117553796213210980506),(152,1117019163707097185),(153,707150362641645626),(157,2312442299146564760276648040136722),(160,1585333595798208599),(162,9298140911124588765262),(163,129361814882671981649944602),(165,1121499123901980838),(166,73147133381176813851738226),(174,1094492920844050579),(175,136905372803278),(176,131953946189936),(202,1324114368224616454),(204,601711705396749299288270102722),(205,203417369329699),(206,873790146729820294),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(212,940939006552453628518105317402),(213,9298280542513307254996),(214,873793445264703622),(215,873797843311214726),(222,1026919682631073959),(224,846849518089030855946956030024),(227,133056410730662),(228,1040455771018895529),(232,1040455772629557383),(233,1035927981128999046),(234,792375319292005981896594251817),(239,931039717331005828323848421448),(240,1121528813870080169),(241,8855279414832968810608),(243,1288112510515535901),(246,128102769434758),(247,37783396492990289057349692),(251,8928787144304966844442),(253,16643981342),(255,102266125508746),(256,74961665921321318558793817),(258,2332739577330310856690096788619295),(259,1288162548227391514),(261,47688082829932397457944366957449158682),(263,517249969260297448407461202620828797698114),(268,16979411002),(279,123616834470152191827386402),(281,93696068076206599713513494),(283,157246404050970),(287,4611951758295274070038),(295,1085494517749522601),(296,8966158069548157690003),(302,139103657795805),(303,282280554095039643588122443794),(304,11289920815357093109778),(305,136905372598441),(309,14564114486),(311,16175112385),(313,9150409316060179136619),(314,1089973376620331187),(315,1089971177462849682),(316,14698340487),(317,1085489020795371696),(319,8928737575022251819034),(322,76471420991075221976088598),(323,1013428126947156118),(324,14020966716625669070901),(325,113650833504975050414424117),(340,11843327642267988451354),(345,9150666047630171045977),(346,1121499123834839191),(348,5132066196407472442731635341385922),(351,130304208887976),(356,123617129618052973334986786),(368,9150593984536695742522),(371,139103254085722),(372,37783101264017015661912081),(373,37783396443450693088903193),(377,1085473625686319257),(378,1117006516840349816),(380,11812429963),(381,9187505475537685840044),(383,1121523315305160857),(384,75264192533143952200892568),(386,1116998273120780440),(388,1116994424628682904),(391,16241279089),(397,708174245916458614943049252976),(410,981871590654828571),(418,1585386374235431003),(422,1139516821147680944),(427,8412584596254762442899),(432,9335174030109896605774),(433,37783175050993310567456799),(441,1026926830597660840),(442,132503433453707),(454,117570471193471488694116358),(455,14794739153262386675778),(463,74962293182698311858643142),(464,72846488431799449416114231),(467,72846193301955953345216706),(468,626472622171585122908306514120),(469,194620672491619),(476,127008761372807),(477,963883583378350214),(478,131956428595296),(479,8486466158589753508040),(487,7932964726946336424000),(489,9187573055923462791344),(492,1966286),(494,819721659748982841),(495,1966159),(497,299616249518986732075724759071),(498,86744892187379471762055193),(500,2028466290842674116885172300431366),(501,1049465169229775015),(503,1292566082363932698),(504,12765628834200420605963),(505,12175328513094859710474),(508,75264524637605818181296335),(509,8892371089404491858087),(510,119860459298954),(517,4612122915974116999197),(518,8265082710607321956496),(521,138554371711148),(522,121509928083591),(525,596749969571990183645884940344),(532,66499000698579723998519450),(539,1585333595798102089),(540,824242854582894622),(542,1080987069696835665),(547,117570471175457090184601610),(548,309521583664748076134960439321),(554,1085497266461343889),(556,8412728724089973784721),(558,1085497266461532336),(559,1085466478122352670),(560,571996609764109550677863374870),(563,8855450582408893153424),(568,576930535424586147048366473271),(570,4340955645010649875449451178524819),(571,12470404365078758055954),(572,3394610782212584628246),(573,12470512453668838203410),(579,1094495120471548054),(582,1089990970954121427),(583,1013429227600052344),(584,1089990970819895442),(585,1089990970954113170),(586,8929206034605582499975),(587,14020088509750865256508),(589,517249969341432039186687935647780430217282),(590,4612122915974116933661),(591,8523382168583599734931),(596,65289853522526062416937096),(597,36574286205931623916429337),(600,1687747),(609,126458401448087),(612,118761685803158),(622,168796671290074395025922142542957067337753),(629,2434136767347830231678982132613144),(632,9187505488733838868674),(634,16107962464),(638,8412692696941886718105),(640,8043618172539943247899),(641,8412728726838417309849),(644,132502963167313),(648,1008925627905581208),(659,16107700288),(660,133055739748507),(661,68917073721254765286047891),(662,127558852821161),(670,11812298791),(674,123314123386407213708361757),(676,238050374574109),(679,616563661211444419718603727052),(680,72846304054487886520344770),(681,13960339651),(684,213862125977699),(685,8412710713539151020189),(686,1117027414004408500),(688,36574286156395326885986360),(689,3394610782210705539094),(690,37782879876059936313393181),(694,9335079443521531822237),(695,1878069771875745884),(696,2398346975798534291481),(697,139104932995265),(698,1135030266232520860),(699,96723363809152957745594416),(700,12885549120),(701,1139547611097399374),(703,8929174493463661822102),(704,963853886832238615),(708,9187573055923462799541),(709,13825703964),(713,8560329705974331482318),(714,118211795427475),(715,1884387),(716,13651613032275862511698),(717,1982691),(725,9150512907648506642489),(727,12618117929806504124441),(732,62476231120297846563851675032787419202),(738,1134992875118633051),(741,14497276099),(742,4888575730483018485642105547358234),(743,13282160193960348811304),(750,1121528812863619241),(751,9298167937122211668057),(752,16107651130),(753,1117020816129196200),(754,9150666051479267508390),(758,8458378879505343916514096951517214),(759,1884319),(763,4422025855049004090773402630193174),(764,13356465085861937627178),(766,1876081),(767,63145348290970494991996903881921765402),(769,14631419994),(770,1445724207648178236),(771,13429734148749316948012),(774,16108011632),(776,138554573168812),(777,131957301805228),(778,5132046386344455527119172654457026),(785,1751961834812653646),(788,4612194978517769224241),(790,4464621025927824416824),(791,1589839392301080632),(806,111829918476942290041921591),(808,7708108006276379231926934898704443),(809,4178654271266674228337481227894812),(810,100617461899411),(811,75264524642111064458494120),(812,132505983885488),(813,13873000948669119651865),(814,133057014022251),(818,13872496542212319518776),(821,1089973376754573481),(822,13909853924760857739286),(824,13724918087124272185396),(825,819754099772031030),(826,1121528813870252225),(827,1139547611231748280),(834,1135043461982863572),(835,1135043461982863540),(836,1117027414004367540),(837,1135041812513849524),(838,12987070844371909402653),(847,11807033205447031865392),(849,1035927981665894568),(868,1008905284121591904),(871,4543799551110257259754182165364767),(872,10551947470167238500377),(873,15436636306),(875,14351864145614343323654),(876,7505115550092362133623752429551632),(877,14315123789751604543522),(878,2312442300355490579888528234397714),(879,15089733908562725388294),(880,15089887040847405711394),(881,3449143),(882,4125806661722910743014263376384913609589063714),(883,3547451),(884,37783396443450692887576605),(887,7600923335263932358715),(889,3449113),(890,3514649),(891,3416349),(892,963870386419859479),(893,1049465169229701254),(897,3514655),(898,3547423),(899,277330306866150144393750085666),(901,14497276039),(902,14499591248083033849922),(903,1819515829223211086),(904,1139547611231617208),(905,3186983),(906,3285287),(907,1819510327235371014),(909,123709823778905),(910,33853944816841030470295562),(912,3186995),(914,2892087),(916,20871110678),(918,3547447),(919,3383611),(920,3416379),(922,616559126411297644121320292496),(923,9298280541962477576307),(924,80273610948675),(929,3547457),(930,1085495068646301872),(932,3187043),(933,74962330121229603585056975),(934,3187015),(935,14942313105852063088706),(936,15052993570294320398402),(937,8412566580757278294173),(938,16913121404),(939,3187019),(940,10551947467966604615705),(941,3481935),(942,9150666051479267909830),(943,309517351981630529621526290458),(944,3187027),(945,2066283055127776673814),(946,28789956634),(947,188570606698544),(949,34760196396652087829258262),(950,3514711),(953,1040455771153162409),(954,3383643),(955,1292583126337929242),(956,12281847872),(957,3514715),(958,995409880751382726),(959,626472924402994984521878175920),(960,711649014735487006),(964,963869287847886934),(965,846816881224440323224990384150),(967,1089951383434608754),(968,1080944184179867760),(969,75264524556531677361733805),(970,14462751814677760114728),(972,3383659),(974,63144090313629804176096663906000519185),(975,702641815480746012),(976,1116972981198831736),(977,80273610948714),(978,157786428899408),(979,74960522092585459421347999),(980,3416435),(981,96722109214379864847237176),(985,1121528813870227632),(986,1008893738242277400),(989,4464634536726975152184),(990,1022601344229814078840305811543),(993,8892357580805304238225),(994,648580475862655057),(996,34760196392146838866862102),(997,103916332515494),(999,4464359791307088150553),(1001,3383667),(1002,1008911880318845080),(1003,1094492921246458006),(1005,8929066367482266624029),(1009,554652149554246349471216975898),(1010,8855301932278463569979),(1022,16242229362),(1023,684627416971264024),(1030,123314123386405015691821122),(1033,76171477306276163790143656),(1042,12886204480),(1043,9187568539678377894089),(1048,1441187618846343197),(1053,12765556771658043711519),(1061,11807033199947460124720),(1080,819735405792378934),(1082,837749804301860922),(1084,864771402066083904),(1086,9298086840439994327101),(1087,9187573055923462873261),(1089,927821796849270862),(1090,124528251687765581851271193),(1091,14315123807345938333762),(1093,981864992377716826),(1094,460559638259887306202719641638),(1095,1008886590141939808),(1096,10552519497145680912406),(1098,414381199000330266),(1100,4464634531228745654297),(1102,8486488679886492393677),(1104,10551947485560401289245),(1106,69823436044572409723961478),(1107,1135006073687965820),(1113,596756016009297069663049056450),(1128,8265105217604838694970),(1132,15436283928),(1161,4888630234908244944720902732923056),(1174,34760196392146288641253398),(1179,8929264587446643253417),(1185,117269494288329120636485649),(1186,9187564043226247004313),(1187,12618117935304398225478),(1188,1966310),(1197,8043649714780571410522),(1204,1035926881885814886),(1222,131955221053470),(1225,139104327958586),(1238,972895730300936330),(1239,1026942225639678146),(1240,3383583),(1241,2629919),(1242,1135039612752101545),(1243,9150621011629736509529),(1244,9150593972441799458873),(1245,9150666047626010296409),(1246,1288079525166702614),(1247,157784281120816),(1248,3449209),(1249,3088705),(1250,55917431388194360284160059),(1251,846816880043695580120248672326),(1252,8264979067335235330075),(1253,1089994815150374940),(1254,396364601467592726),(1255,4464634536726706651192),(1256,8486484160886587252763),(1257,2892063),(1258,3088695),(1259,37782916774043986778587184),(1260,157786428866640),(1261,8855148803293056737310),(1262,3579082729848245289008),(1263,118761685901447),(1264,3579064711049407315990),(1265,7158178970497184915590),(1266,11584825526706189361181),(1267,309521584070549424160954171448),(1268,10551947485560669921311),(1269,136904701427881),(1270,9150449853955188408377),(1271,455617246170867498827846647839),(1272,1585329197751664657),(1273,16108011627),(1274,157236270161951),(1275,8043712770668483002454),(1276,11437526296992653131814),(1277,981899081869263046),(1278,11806479192865622130736),(1279,1135043461982617785),(1280,132506722082992),(1281,1135039612819579088),(1282,767587508603611648236347383846),(1283,157233854013465),(1284,1135039612819472588),(1285,2629947),(1286,1445688469694595114),(1287,4611978784842518511658),(1288,1035945575462789254),(1289,8154325639884241059904),(1290,1121528814205984944),(1291,1013416029231218712),(1292,127558852821175),(1293,68311392898444387619962934),(1294,292766964349394966),(1295,76472970819354333076381890),(1296,864770300876505137),(1297,1040449725517127703),(1298,100066229076022),(1299,3514721),(1300,2892097),(1301,176478126571600),(1302,4612172457769041363000),(1303,37783396492986988710199325),(1304,3121499),(1305,15034073184),(1306,124528251687765581784162329),(1307,2580767),(1308,1134987379708313724),(1309,1040449725382910154),(1310,9335079445721964413122),(1311,127005875372202),(1312,74960522092585459421347997),(1313,710635919714376543991970873366),(1314,8412728724089973891266),(1315,3383607),(1316,36574286156372784414244886),(1317,37783396492985339442855992),(1318,2629943),(1319,2398324453952576495638),(1320,2810167),(1321,1292563883072208918),(1322,3449175),(1323,1292580927314640918),(1324,1292581477405999126),(1325,3383639),(1326,3088727),(1327,2547999),(1328,1292563332980850710),(1329,7896026205551691227270),(1330,10552627581337849446487),(1331,127005875388566),(1332,9150593984536427307062),(1333,2892119),(1334,3416445),(1335,1121530462063755417),(1336,63475689917244338323857497),(1337,873801143523885190),(1338,14430003350),(1339,132504104698040),(1340,18136064262251954405949466),(1341,3416411),(1342,27808651550416138681237526),(1343,41875225666765077449196669880588877850),(1344,1040455773166624945),(1345,16242032754),(1346,1139543210836205744),(1347,73148535455338447915335766),(1348,396364600662286361),(1349,98967590600783),(1350,16107421726),(1351,127558852591799),(1352,13825720350),(1353,1135009371148263485),(1354,8486340029205837258813),(1355,8929061886975671803965),(1356,864793938631483456),(1357,1134992875118403645),(1358,15503745190),(1359,1085491219147366566),(1360,292764765326139414),(1361,1585335794821455960),(1362,16241647730),(1363,9150670557827942711496),(1364,972895731307700371),(1365,8892371093803075444872),(1366,9150670557827942449320),(1367,1966183),(1368,1049440979571277993),(1369,16711983288),(1370,73148535446330701119840422),(1371,842274297670213779),(1372,132505715417264),(1373,1135030266030686301),(1374,544983388365512729),(1375,9298244482376448442537),(1376,4612208486566060326968),(1377,37783211917445566571151389),(1378,133053457555570),(1379,3039543),(1380,138554371571884),(1381,37783396497499936803749944),(1382,8043618185727237677083),(1383,69822218266651494795665434),(1384,119310837670039),(1385,173179188764703),(1386,13872496542762679066649),(1387,9298275992726473170974),(1388,3088755),(1389,127008761004201),(1390,8043492038211044360221),(1391,157236269932573),(1392,1116998267818156087),(1393,136905372786883),(1394,4464580488031405129753),(1395,1116998272919207993),(1396,123705729302544),(1397,7969822186296535220247),(1398,1884366),(1399,76171218835662161023672476),(1400,8892357580805304344770),(1401,37782879880561336984756250),(1402,10552357351062059540511),(1404,7084369466306188484638),(1405,1116999922856960055),(1406,2398346976349900914710),(1407,11585073225236054728730),(1408,23689682966),(1409,1085497268072218825),(1410,5050894460773731803735194545209366),(1411,132506722107441),(1412,8855419042361449373723),(1413,9150296712869919252510),(1414,9298276038911934242894),(1415,1085491220020134095),(1416,1693481561116835896),(1417,37783396492987538466078749),(1418,711652309847171095),(1419,596758433233301073673889185817),(1420,16643981391),(1421,9335115471767989592245),(1422,8486466158589753491595),(1423,7084252354570109820987),(1424,8412710711340798935063),(1425,69823878671839741628178578),(1426,1085485721589465289),(1427,1080969475833340048),(1428,32040223802813787805122570),(1429,8412728726839155589314),(1430,68917073721256414553850006),(1431,7084401006900703273116),(1432,75264524642109967430238414),(1433,9187505493132019597506),(1434,16644685944),(1435,1116998273120706712),(1436,3579082731498452017178),(1437,1121523865262686420),(1438,8412728729038447247554),(1439,309521584070549423609117614102),(1440,8855446079355061403737),(1441,1085491219147604166),(1442,170978420654128),(1443,157786428899416),(1444,3579078226246335963158),(1445,1288077324264357913),(1446,118761685672083),(1447,1035951616198672408),(1448,21139546138),(1449,102266393952422),(1450,4611978784842115702810),(1451,26296350451642499535708185),(1452,1121520016703504534),(1453,252231819058208790),(1454,1441220604597829661),(1455,1085497268072095913),(1456,1121528813870252208),(1457,188572754444368),(1458,3579064714900986707990),(1459,132505110650929),(1460,113647919311233919278841905),(1461,126035128903319903525101618),(1462,64986920965243517267132554),(1463,75264561580636857687212205),(1464,8597025012095827361942),(1465,72846340898429289400500397),(1466,436897547735523354),(1467,29319808829436374502596625),(1468,1288061931101593622),(1469,3579060201952221806617),(1470,1040449725517127830),(1471,12765709902292852490266),(1472,3579082731499056414746),(1473,35063091961364546388115530),(1474,1012672734756945604285275889698),(1475,9335174030106943537182),(1476,4464548965584940032022),(1477,2066283061724846440470),(1478,3247018808627060531226),(1479,1085494518957400233),(1480,103916131229862),(1481,9335169526511208628397),(1482,1116992773347090489),(1483,9298280541963484111024),(1484,114363102478471),(1485,4612172457219889520669),(1486,1085491219147604103),(1487,11437526291493953937430),(1488,23689682970),(1489,130304611581991),(1490,1121520017039089872),(1491,3579082731498653745226),(1492,1288077325875011610),(1493,1085481871889268902),(1494,1859771),(1495,2515308503280075497729613917339700),(1496,1085494518957596841),(1497,5050916748232006472816148891484312),(1498,1121523315976634537),(1499,9150404801458388541468),(1500,708174246064032567532456902743),(1501,127008761307271),(1502,1121530463808970968),(1503,9298244508214703251623),(1504,12765561280205473407007),(1505,106115221528733),(1506,4464634540575601393744),(1507,1094498969097773234),(1508,1121530461929537689),(1509,11437373169657520209951),(1510,207262304403512),(1511,37782289463144991978414102),(1512,193528073035864),(1513,1040450275608510671),(1514,1121528814205984976),(1515,4464634536726975143992),(1516,9187573055923462799573),(1517,8486511163792654278743),(1518,571996609764109550677930729494),(1519,616566985867709923647262564412),(1520,292766414593581085),(1521,238050374803487),(1522,72846488431799447537066040),(1523,3579078226249758760989),(1524,8929264566005763760242),(1525,9298276025712023183453),(1526,76171514199764864455123152),(1527,9187573055923462873301),(1528,1089973376687194247),(1529,5030634338326197143471489690419394),(1530,1089994817834729500),(1531,626472924402985975673557475504),(1532,114852565067372739238002739),(1533,34758794281953104282992662),(1534,11811512359),(1535,873795096142897298),(1536,136904768463029),(1537,277331515939597768003812868140),(1538,86749319824808420141703193),(1539,8043465012764586795031),(1540,37783174879836731571675161),(1541,623997044324469246772938997942),(1542,12765709898993713274909),(1543,103670001262959567227592760),(1544,282280555275775397087943393298),(1545,127008760471591),(1546,972895731106177177),(1547,16107913306),(1548,1085494518957547718),(1549,1085494518957662409),(1550,132506990485703),(1551,132506990485680),(1552,1085495067505336465),(1553,6973711533059362496566),(1554,1135039612752502985),(1555,127008761258150),(1556,113262583439424),(1557,1089998115497713778),(1558,29319808829428677921341469),(1559,1135043461982617789),(1560,1585335794821431325),(1561,132506989699153),(1562,1040450275608019079),(1563,1089975025887764626),(1564,3579082725447916797974),(1565,9298167939323516395550),(1566,13825998912),(1567,8929264583050610270409),(1568,132506654687401),(1569,7505105637502890508614596360028190),(1570,4612172460518827057181),(1571,75264524651096823370743981),(1572,126453636219014),(1573,136901546647641),(1574,16643981415),(1575,1121523315976560841),(1576,284752808613717738307371589654),(1577,9187505488733100589209),(1578,5111783787408689523997073242390722),(1579,113260167520284),(1580,1121523865061171353),(1581,1441220604597854264),(1582,1441220604597854256),(1583,1139547610493149365),(1584,1135044011537080521),(1585,842273746773524627),(1586,9187573047676252905653),(1587,1135041812513849533),(1588,9150666051479267647654),(1589,1121529364297031849),(1590,616566985867709923647262564411),(1591,1135039612752437449),(1592,16242311282),(1593,1121530462130856089),(1594,1441220608355999797),(1595,869297544769175725),(1596,1044962122311327951),(1597,8486479672687237652682),(1598,9150287690829337698363),(1599,14020088512500852293692),(1600,157236001693727),(1601,188022327369750),(1602,297140974714950986839901093940),(1603,4464621025927757307960),(1604,1135039612819472587),(1605,9187564043225576104141),(1606,623997044324460250020454170818),(1607,623997044324482757571821109430),(1608,8523377664984039940300),(1609,1117015867454570701),(1610,15436611648),(1611,8043748804420351656137),(1612,1441249195926757435),(1613,851282596369686674),(1614,11585118260681968443421),(1615,15436316700),(1616,1666430276136091730),(1617,1117025214578606253),(1618,29058392086),(1619,1585333595798167632),(1620,9187564043226314367183),(1621,8117553796213210931354),(1622,66499000721098271890817174),(1623,37783174906860530037088278),(1624,1044962121035858055),(1625,1089990971155439762),(1627,1040449725315375251),(1628,284752808613717738307371589657),(1629,34760233285634986286137366),(1630,12618090910408166268950),(1631,12618090910408166268998),(1632,4243161012903637934102),(1633,4243161012903637934105),(1634,119861331747017),(1635,41875550185329618828039415127968710686),(1636,1139547609419415733),(1637,10469908508),(1638,252231819058208793),(1639,72846340947973834647601346),(1640,139101912785034),(1641,1121528813870399686),(1642,8265006121920630620221),(1643,41377109999041321741717362206135877826),(1644,9335137992516986142927),(1645,1884239),(1646,8043708259925788049435),(1647,1121529913448865973),(1648,113259496685702),(1649,12765561280206010277917),(1651,116009685147786),(1652,972895730905047175),(1653,113261912350774),(1654,13825916982),(1655,1441187618846277661),(1656,113260302065808),(1657,9297978754048064987190),(1658,14020088505352482938909),(1659,4612172457769041354800),(1660,15436824666),(1661,8412728729037172129949),(1662,68917073725758914401157277),(1663,1441218405574451217),(1664,968382784086392978),(1665,873796744135131270),(1666,13651153631026661310546),(1667,1049465169229775018),(1668,127005942538390),(1669,12214657078),(1670,16107618358),(1671,15436529718),(1672,13872514559911175979096),(1673,16979951787),(1674,11585037204685372932122),(1676,8080619775119255486618),(1677,1040455773166624934),(1678,1441187618577784849),(1679,15369437304),(1680,11437499272096421175334),(1681,12482895930),(1682,1085473625619234989),(1683,1044962121573064870),(1684,10552375365460568563734),(1685,15503999111),(1688,981902930159935638),(1689,1121528814205788361),(1690,3209985700644520189978),(1691,1121528813870399654),(1692,5132021626939096211228068603879628),(1693,1558357077675171922),(1694,1049465171377447046),(1695,9150449851754554531870),(1696,1139547061341700269),(1697,599235825318070393513273925687),(1698,10552672619533146751100),(1699,7600896314770914394139),(1700,8855274911783164182555),(1701,1089994815418810432),(1702,391843957598208031),(1703,96719895442927891903873054),(1704,1089970077414260850),(1705,9150666030035837517881),(1706,16644964472),(1707,837768498281513018),(1708,1026919682899542184),(1709,34760196396652087829258266),(1711,810742502202261534),(1712,864790096045736000),(1713,7084391996402309595200),(1714,1135039612819210412),(1715,8892204436974610931858),(1716,1116998273120755879),(1717,8523413693231168536710),(1718,1589819052812550166),(1719,127008760971335),(1720,118209782366343),(1721,8523382168583667310797),(1722,13825949754),(1723,72844901917263758548598937),(1725,871585959134110393705593700449),(1726,8523368657784717983882),(1727,72846340947976033335263408),(1729,292764215570325529),(1730,16106995791),(1731,7932924197847889428614),(1732,76171514204273961841918163),(1733,4612122917624928157722),(1734,75264155684704447117074579),(1735,11806479223652350386231),(1737,56826413423925238221193367),(1738,9335174030110903509197),(1739,65289927304997658451706002),(1740,1044962120163614886),(1741,4612095881731566403615),(1742,72544146373046975464005817),(1743,10552627595083355406423),(1744,1008923428546789520),(1745,828762948696940715),(1746,12483657899),(1747,12483764393),(1748,1085492866602918065),(1750,932351787843117222),(1751,1089987120515678387),(1752,15436333086),(1753,1117024664621359272),(1754,9335174027362191507637),(1755,131957033476281),(1756,64987511238522682488291475),(1757,136904701657257),(1758,4888617850067095034816080254287894),(1759,4665501444231601647912746288169094),(1760,76473561164692741804105885),(1761,131954281111616),(1762,34760011924705551143452694),(1763,119860592730202),(1764,1040455773166624939),(1765,1117015863091470423),(1766,1117015867252736089),(1768,9187573055923462529205),(1769,9187564043223428407462),(1770,136904701403248),(1771,1008923974476578905),(1772,8929233021562488823895),(1774,11812520075),(1775,26297162157928486757777430),(1776,157234122448925),(1777,1135044011469701289),(1779,131951596757016),(1780,74960522106096258035064984),(1781,128106460790951),(1782,16107372568),(1783,127005875159091),(1784,684613670927802423),(1786,130304611582118),(1787,86869069742110),(1788,1445687918059560982),(1789,123708011003928),(1790,1085481871889186961),(1791,16175112368),(1792,139104396050625),(1793,133048558108730),(1794,1040455772763971750),(1795,968375087236817043),(1796,63140865388219903370051416335550390344),(1797,10201391128),(1799,8486322015906839584791),(1800,75263897389755017530163344),(1801,1094475325906346131),(1802,73146838206245638688153714),(1803,127005874790471),(1804,292764215704543257),(1805,37783396492990288788676637),(1806,1121530463808970936),(1807,13892730910),(1808,828762948898177171),(1809,1116991675178483832),(1810,391858252256043039),(1811,1089977223366983776),(1812,9298122849998177460310),(1813,32040223802816536584192010),(1814,1135039612819472525),(1815,71636972226331059042861204),(1816,9150688575523980214422),(1817,8043492070650799120522),(1818,6715326496793754263686),(1819,6899906537418346700947),(1820,37783211917454912755327005),(1821,8892272009660182266008),(1822,8412584596256037666984),(1823,1121528813870252205),(1825,9150666051479267631272),(1826,8412557571359201657000),(1827,74961665925842512922214550),(1829,106115422945453),(1830,1135041812513841332),(1831,9298249016208954138736),(1832,9150566931049000927325),(1833,132506722214096),(1834,9150404784419448447030),(1835,136902151209129),(1836,8486515703133926711498),(1837,6899906541816393212058),(1838,10588822942266880737311),(1839,12765709902292852555850),(1840,10403110942),(1841,8117540284311528013854),(1842,127008761233591),(1844,1085481873164337325),(1845,6936818046012461760659),(1846,1121528813870096557),(1847,12618009843414642122777),(1848,127005942538418),(1849,123157852455002),(1853,127006546411689),(1854,8080547705428643233947),(1855,113812474060946),(1856,9298280542513306992820),(1857,9187577554575019221164),(1858,1040449723772100767),(1859,3579082729849721643039),(1860,11437499272096421175318),(1861,1121521114201645228),(1862,810742502202212376),(1863,98967590600810),(1864,1026919682631098536),(1865,927840490828922958),(1868,15436562490),(1869,9187564043226247192749),(1870,3210102802479893921814),(1871,3039519),(1872,11437373169657520111647),(1874,126456924553350),(1875,1884355),(1876,7896044219949998620695),(1877,10551803352778528759833),(1879,69520392784293677667336326),(1880,963870386016215063),(1881,34759827313132582266462237),(1882,1441187618913443865),(1883,7932973744041330139274),(1884,1135043461982863577),(1885,1292624905967648790),(1887,96723363592932890121797680),(1888,34759827313132582266462234),(1889,15827824379233628250182),(1890,12765664862997775466522),(1892,122408351372412926619615298),(1893,1855551770315939888),(1894,123315045737123898500644930),(1895,6863017558368784269427),(1896,1324114368224616471),(1897,72846193189352766977687718),(1898,9335137963375833579550),(1899,1135030811692597272),(1900,562982392370028573),(1902,37783175050993312446734358),(1904,76171514199765414411894955),(1905,1085497267669303441),(1907,10201194520),(1908,37782510941179011878084630),(1909,13825671192),(1910,1396207697397170198),(1911,15436791894),(1912,1139547609419391129),(1913,29319808829440772280672285),(1914,12618469225971206258775),(1917,132504104640691),(1918,11812552743),(1919,7158165463545855164550),(1920,9187564043226247192752),(1921,16644882552),(1922,72846304009446391815987376),(1923,9298239962829606625341),(1924,12765664863547799822362),(1925,8855419025868774957083),(1926,68917073743777711762563266),(1927,8006706636454615506975),(1928,8043708243427744768027),(1929,14497112150),(1930,206716307021912),(1931,1121528813870317752),(1932,8043744286519219970071),(1934,76167713706561583562072155),(1935,8928926755895965884507),(1936,20771215915288153484462613428554760226),(1940,8560329705974331457736),(1942,927827291252809756),(1943,75264524642109967228846280),(1944,1121529912375025817),(1945,113643491624268673533354039),(1946,6973711525362110013470),(1947,9335174030110903435433),(1948,626470506182456906985476997296),(1949,9150512902143969075257),(1950,74960116241692341310070841),(1951,1080962878159519856),(1952,111829881506892948957519927),(1953,1135039612819316912),(1954,1135026959979126877),(1956,409872651033993247),(1957,1121528814205984941),(1960,106113140604956),(1962,869262905857409130),(1963,436899197002965021),(1965,1139543209829400749),(1967,9150512885652569923662),(1968,9150566947541339070491),(1969,106394622638973023098249308),(1970,1139547609419407541),(1975,72846488427326089177825432),(1980,34759975017706603835285526),(1983,9150593986187239162008),(1985,16643981425),(1987,1040450275608486038),(1989,1135039612752240809),(1990,8744738590020196720838),(1991,72845824349060080711811248),(1992,1139540462862303349),(1997,47152719137436005583945787),(2000,12618662935181008764995),(2002,1139543210835968173),(2006,9150454359204419666040),(2008,188030850195478),(2010,8486484144393913065499),(2013,136355549855864),(2014,7158178974346951868550),(2015,16108011726),(2017,127005942538416),(2018,136354877866091),(2020,16913318012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac64886e31409 0x18240df86ff01b2 0x8dc7d28a830ffa 0x230c31f8bab0d5a) (w 0x153653b82c50052 0x10cc0218f1f0b09 0x10e541845112e2 0x10c384c6ad12c5)) (q (w 0x153411b89b10f06 0x10e19480b711fa 0x2bc42b686830da9 0x261431a8a83089e) (w 0x90c11e8d511246 0x269c1d088c2816f 0xa6433f82931ce2 0x8de36a87fd0cc2))) (q (q (w 0x8dc2b68b030ff9 0x91c47e8923130a 0xe86121823d1aa2 0x153639d89b1040d) (w 0x28644618d4306de 0x18cc304859b0ffa 0x2a5c05b8a830742 0x10c115824711fa)) (q (w 0x26a4186827f0652 0x15b436a41f783ee 0xe860d88ab084ff 0x1ff231ac2ed1c29) (w 0x18d4684471997d2 0x30c067881d1186 0xbdc78b4635817e 0x13446ec84d9134e)))) (q (q (q (w 0xa34533471f8afa 0x24862e88ee08e8f 0x318a49ec3cd0e0d 0x104427e4a05839a) (w 0x37ac37d8431114a 0x1a424f878e9563 0x41c0818aaa95ef 0x84410981510ab6)) (q (w 0x1943c781ff0152 0x454091884312c6 0x261456288e103ee 0x1a455288691246) (w 0x185c4d08a830ffa 0x190a081c1f11336 0x258c2ad85d3089e 0x854109812302a2))) (q (q (w 0x23840ff81f70422 0x84e0f88923130a 0x14dc4a880cf1711 0x230c4b18dc9134e) (w 0x299c35a89a91242 0x84c38c82690d5e 0x268455288690152 0x40c2cd899b0c2e)) (q (w 0x2a0c3fe80690f1e 0x254406785628427 0x21a44b18dc9022e 0x1ff4541859b154a) (w 0x1c7c6b6868c8c87 0x190c57b8951019e 0x230c235854b134e 0x299c04e89a91242))))) (q (q (q (q (w 0x1c6413480ab0d5e 0x185c4d08aa510d2 0x1a43c781031336 0x84c4218a830ffa) (w 0x238408a81f68207 0x21a410988430206 0x266c30b89a1154a 0x40e541806503e2)) (q (w 0x84e2198b010b0d 0x190e55288690186 0x39942e1865b1185 0x2a2437f83a51382) (w 0x2d844d3822702b2 0x15f46ec80c30c86 0x26842cd8aa510d2 0x1ff440e899b0c2e))) (q (q (w 0x190c6e489508c87 0x2a0c3fe859b0206 0xddc2b98b968207 0xb3416988fd134e) (w 0x1bfc37182af058a 0x2a9443480c1140e 0x196e21685be8c87 0x2762581cb610ba2)) (q (w 0x25446cf89d989b2 0x26142198af10b2a 0xd5c0124b899246 0xddc31f8e3d0d9a) (w 0x3ccc75088fd058a 0x27045528869130a 0x2ac431f40258dc6 0x261437f802512a2)))) (q (q (q (w 0x1a43c781bf1246 0x962e481cd1186 0x34c4a88af71e09 0x2ec4552802514ca) (w 0x166c58189a71712 0x6fc4618643103a 0x73403480650f1e 0x185c4d087fd0452)) (q (w 0x2962012ca831336 0xe946cf84d9019e 0x9463c85bf12a2 0x7344618aa510d2) (w 0x268458189a70452 0x2a0c3fe899b0c2e 0x34e08180258b36 0x258c4d4871f1545))) (q (q (w 0x238409e86af0e32 0x254401281f103ee 0x81c4d88783196e 0x44c17c80690f1e) (w 0x185c4d087fd01a6 0x2a1a012ca831336 0x30ac54184d10e3e 0x185c4d080250ffa)) (q (w 0x35bc25e40d39336 0x8940ac86ff14aa 0x2a044a8863501a6 0x6dc2cd8a83158a) (w 0x2a9443480251856 0x250c2c340d38ffa 0x1d044ee8a270a86 0x170a081cc5d0662)))))) (q (q (q (q (q (w 0xe9429882370c66 0x26a425e8583016e 0xcc454b8a550f06 0x287437f89b10652) (w 0x1c7c31a822502b2 0x166c1158aa510d2 0x23f43fe8c2b036e 0x266c30b89a1048e)) (q (w 0x2de06988e1004a 0x1ff405b8a8112a1 0x96012859b1506 0x166c4a88a811505) (w 0x34e27b8db2816f 0x3ce4103cb0f1505 0x248c0128971016e 0x2a1211bcc71130a))) (q (q (w 0x31c411b8b2b0b1a 0x944b88923130a 0x2a0a11bc0b712a2 0x163431f84111476) (w 0x2dc49189851656 0x81c4a8802512e2 0x1ba103c02512e2 0x33ec25284cb158a)) (q (w 0x196413d8c3f0746 0x248c4c282070aa2 0x2dc4a8802512e2 0xdaa05bcc71046e) (w 0x1ba103c2cf0a9a 0x101438e423786aa 0x33dc29082090082 0x82662e873b0eea)))) (q (q (q (w 0x1cec54189b11b3d 0xbe646180b71d6a 0x25c44d88b791395 0x251432e4357804a) (w 0x316c16282cf134e 0xbe440e83570e76 0x944b888c3019e 0xbe6198899b016e)) (q (w 0x35ac0ff8a9f0cb9 0x73469582291bba 0x12dc012897105f2 0xc344cd859b016e) (w 0x2d843a2859285f3 0x81c54144058ba2 0x26a418681230086 0x268420289a705f2))) (q (q (w 0x25c425b859b061e 0x26a438480b7004a 0x10b455a404385f2 0x7342e382291756) (w 0xc3c4d080431186 0x166c05b84b7061a 0x1cec14586dc8087 0x26c4118822d1382)) (q (w 0x2d6c55087f30dfe 0x33c167805f1b3e 0x1e3c03d8a051186 0x1d1403480650b92) (w 0x23845628983113e 0x166c20289a70086 0x944b880b7096e 0x10e4cd865d1506))))) (q (q (q (q (w 0x10e0218aa510d1 0x10c47e80251c4d 0x60411b814c840f 0x25c44c2837706e6) (w 0x45c701414d804a 0xb143b18bf5022a 0x25c40df81c5029a 0x81c43480cf004a)) (q (w 0x23f401488c3016e 0x10c6a542378086 0x652145c02512e2 0x7c01887230e2a) (w 0x12f408087f304c2 0x16bc26f8189010e 0xc344d3881d04fa 0x7fc17d80d91aa2))) (q (q (w 0x944b885ad130a 0x29543798ddd0452 0x21a406782ad1d42 0x299437f86e31186) (w 0x81c05b8029046e 0xc602188fd029a 0x17046b58a3d1b39 0x7dc6958c270b8e)) (q (w 0x7e4470806f022a 0x248c4c2814d0062 0x23f42cd80b7096e 0x21a401289710086) (w 0x8dc11481f1040e 0x7fa018c28b1086 0x8a40d981b10e32 0xc2037c2371bba)))) (q (q (q (w 0x23f4037814d058a 0x91c32e40318086 0x23f2021c99b0062 0x287442180430fb6) (w 0x18d402188fd0456 0x21a405b8c2b036e 0x2a82037c031154a 0x1bc0bd881d059a)) (q (w 0x23f4115802512e2 0x30ac0db86350086 0x2a9443480b70062 0x1cec54b802e80df) (w 0x360c40e835702f6 0x944b8806f11c2 0x268402188fd0456 0x6dc31a899b0c2e))) (q (q (w 0x21a405b80311856 0x2c5c40e402f954a 0x1e3c7108655058a 0x374c31989a700ca) (w 0x230c0e68a1903a2 0x2a0c4d08451005e 0x944b886171856 0xc44cd859b016e)) (q (w 0x341a012c04311fa 0x943fe402f8c66 0xe5c3048aa6804b 0x10e4f388ee8063) (w 0x734634845d1cc9 0xa42cd8c3d1f86 0x1a3c30b8a1a80df 0x16b4150806f010f))))))) (q (q (q (q (q (q (w 0x37d4014859b11f2 0x21a037c1cd0446 0x166c47c85ad0542 0xc8c03740b78052) (w 0x137c021890080df 0x23fc40286af0d6a 0x2db417282e311da 0xa447481fd1ac6)) (q (w 0x35459b4043858a 0x36601481ff035a 0x1dcc02188e90096 0x1bc5338e710056) (w 0x942cd8e65074a 0x10e05b8029039a 0xa447c80651851 0x201455e885080df))) (q (q (w 0x3a406a80e511da 0x8f46b0806f035e 0xe9447488ff0bca 0x2b6c0e682291cca) (w 0xa4021859b1a56 0x23e42d682a1010e 0x370a037c0290b36 0x3424533828d1b52)) (q (w 0x23d4021822900de 0x10e01488f9039a 0x1be71f842d151d 0x37442e882ef0cae) (w 0x1a6470b84bc810f 0x23ec04388ff09be 0x1bfc4e08a550ef2 0x354162880502b2)))) (q (q (q (w 0x299c73888ed017e 0x214443c827102ba 0x23d4035806900ca 0x36a2043c0430052) (w 0x2de7388fc304ce 0x21e01480871879 0x1d2c782859b1501 0xfd427b86450b36)) (q (w 0x13bc52288d91476 0x20544048b2b1016 0x94403487fe81cb 0x2b9c5f2414d9016) (w 0x206c7828247100a 0x394012814d0c2e 0x28ec1fb83f50822 0x2cac268881911b2))) (q (q (w 0x202c52284f7103e 0x39627788151012 0x1ac4012414d9dce 0x6ce1948f9082bb) (w 0x15045cd81190b99 0x1acc01241f78662 0x3d0c6f48d64840f 0x2f1a11bc029048e)) (q (w 0x1ac0c5428b8b2e 0x114402642f9848e 0x53446c8eeb061f 0x954738414d9012) (w 0x5360a68dec86af 0xc4a22ec3310ca1 0x1cb43738d2117fa 0x14d444344ef84b6))))) (q (q (q (q (w 0x1aac012454d8a66 0x215c5ba89308aa3 0x15562aa8d388b1b 0x11cc40784df12c9) (w 0x20fa2d7c4bd097e 0x182436a45cd8302 0x3040a646358ace 0x194606088028c87)) (q (w 0xe0c1c28b431209 0x6c45208f5a8cbb 0x1aae2b98029036e 0x2fca358ca4302a9) (w 0xe662f1839907ae 0x21321ebc5c91c01 0x96418a45e382ea 0x8ac28442598666))) (q (q (w 0x3d0474f815a8667 0x1602366c0cf0246 0x32f400d45818c86 0x562321c4d109ee) (w 0x36f44b9470994a6 0x3b142b183e70a72 0x185c4d1820708e6 0x2ea437e8a7b133a)) (q (w 0x299c4a988c5019e 0x25946268995196e 0x4ac09e886b108a 0x44c0488097026a) (w 0x1ac0ac886a8e2b 0x39445fc8c0c8e33 0x1abc35a89ab12ca 0x8a442281bf0562)))) (q (q (q (w 0x1acc11580250ea6 0x287453d8a6d0dc6 0x1c6443586fd0dfe 0xca44c488c500d6) (w 0x267238ecfad11fe 0x21ac50e822b04e6 0x3eb447f871d00d6 0x9b4193471d8652)) (q (w 0x19403487a10e2a 0x8f477e471f8e3a 0x185c37189a30562 0x9a471187190dfe) (w 0x9544ce871f118a 0x249c73f871d064e 0xbd238ec71d064e 0x1c7438a82f580d2))) (q (q (w 0x8a41218fba8e3b 0x249c11481e91b32 0x1abc6b2894883d3 0x7a40e2822503ca) (w 0x33c38e41e98362 0x2bc4782471f92a6 0x254c40f8a810b2a 0x268c38e80cf0182)) (q (w 0xc7473888c50c2e 0x1ad40f489271312 0x2654359859b133a 0x2df438f471d989a) (w 0xc9c4628d030136 0x31344ca871d1cd6 0x3400381e9124e 0x35344a9471d8e2a)))))) (q (q (q (q (q (w 0xc0c11c86a316fa 0x26c13488c51c46 0x249c12a826d1a06 0x1c7e162800d000e) (w 0x388c181821704e5 0x1c7c1938fad052a 0x267438a81e90e3a 0x9ce035886a83d3)) (q (w 0x2cd40f4c2f503d2 0xbb41718e9085eb 0x231440f826d0576 0x2fc4c480cf0186) (w 0x254c68d8fc484db 0x19403487a104da 0x89c05d886b03f2 0x7a44ce86b30b36))) (q (q (w 0x35bc25f426d966a 0x346c4a9896508e6 0x18744ca80250d6a 0x89c359859b133a) (w 0x1c6437f8a5503d2 0x1552136cb3504da 0x3ae414f42bb8ace 0x162432b42ed821e)) (q (w 0x1c1464045899c7e 0x6a238ac78d0d67 0x213a0d4ca7b14da 0x1c66428886d13fa) (w 0xc5238ec4731c71 0xf218ac1230662 0xf60ed825b058e 0x76e58681450f75)))) (q (q (q (w 0x92133c2670049 0x197c012467b8cf6 0x1a1632286848cbf 0x1a2a344c6450d11) (w 0x19142cd468b8c8a 0x9de32282768b37 0x92248c6450921 0x1214012447f88fe)) (q (w 0x1236322848c890b 0x92249c6450925 0x191435b448b8916 0x1a1e32286868d6f) (w 0x9213ac64504e9 0x9c401246798cf2 0x1576322855c84e3 0x920d5c6450355))) (q (q (w 0x2fbc012471f97b2 0x1dce3228c608e47 0x319a3bcc645104d 0x1914294478f8c8a) (w 0x1f6e3228e4e8a53 0x9233bc6770049 0x19143a547118e22 0x1fce3228e308e97)) (q (w 0x19aa3fec6451f41 0x19142bf466b8c8a 0x125632284948aff 0x24da085c6450215) (w 0x191461b47ff8c8a 0x20563228b0c9013 0x362240ec64518d5 0x19145b748278c8a))))) (q (q (q (q (w 0x28605080249087 0x9242bc6451c99 0x3744012486999be 0x230e3228e80913f) (w 0x32ca43fc87f0049 0x319401248e18c8a 0x946128802491db 0x31520ccc1990049)) (q (w 0x19145f848f58c8a 0x121e243802491fb 0x36ba3ebc7d70049 0xf4c01249238c8a) (w 0x24de3228ab487a7 0x10a4a8ce130049 0x2dc01240438c8a 0xa2e1458024816f))) (q (q (w 0xbb20e3c645038d 0x162401242ed8c8a 0x9679880248b13 0xdb20edc64503b5) (w 0x1f9446f42038406 0x91c5cb8a768c8b 0x119c24847e58ae6 0x254e0d88abe88cf)) (q (w 0x1ac301805b0ea9 0x258e35781750d6a 0xf624b8c74b07b1 0x33824b1c06b12c6) (w 0x19c09c898380d6 0x187c4414139826a 0x19c4c1498580d6 0x265651385869313)))) (q (q (q (w 0x12bc0a7829b0179 0x2f6265809d0212 0xb3427b8a4b05e9 0x134447c88190326) (w 0xbd41678a4a8213 0x23e4268810909fe 0x37ac31d83d88213 0x8741148109135a)) (q (w 0x1ac1508e8f042e 0x267c4b1820700ba 0x426357831f0652 0x64a10bc2cf1625) (w 0x1a9453786a701a6 0xa5410b899d1c3a 0x1742e2883f0212 0x258c47c86b512be))) (q (q (w 0x2f4240878f133e 0x1abc09c80e7063a 0xc7c103859b15b6 0xd3c1a88e8e817b) (w 0x81c2cd8adb017a 0x26240358aed063e 0x119404d8b2c817b 0x89c5008641064e)) (q (w 0x1ac00a8d99044a 0x306c09c80e700ba 0x25b2084c2070b36 0x2a6c0b181691af6) (w 0x1efc3a18a2706d6 0xb3c33186950f82 0x258c47c805d0176 0x4242e485d1133e)))))))) (q (q (q (q (q (q (q (w 0x25f405e85ef07b2 0x1ac35a82070d5e 0x57c1ec40bd9312 0x3cec40a86948273) (w 0x35ec519415f91d6 0xdac43e816302d2 0x1f043df8743144e 0x2ec167861f02be)) (q (w 0x17403585c90272 0x209435782070d6a 0x3d0a0c9c9630542 0x2bb42e08109044a) (w 0x166c357806b07b2 0x64c0358935040e 0x2f64c480bd0c3e 0x2892084cd8710e1))) (q (q (w 0x2bb20c9c8bf0c3e 0x39c0358193140a 0x2f603380bd0212 0x212c40c8e1d1bcd) (w 0x18405e4109949e 0x4642a085fe8327 0x29d4030819c843b 0x291c744429b80ce)) (q (w 0xee4030898285eb 0x13c02244af81ce 0x13e0e68936808b 0x17fe4ab84d912c9) (w 0x91c6ee86fb1ac9 0x13a3c7c0050052 0x16a027c1cd16da 0x2bc0a848158312)))) (q (q (q (w 0xb3c5658a9b126b 0x2f4036881511f2 0x34ac331819f1ad6 0x17242ea899d057e) (w 0x166c2fd85c11a6e 0x104c18f832512be 0x2b2420e899f0c22 0xc8c02788bf0d5e)) (q (w 0x246c025821503fe 0x29dc47c40bd95da 0x270434a82c5059e 0x24d42e286bd0f9a) (w 0xafc4ce85c90cc6 0x73c0ce89211aca 0x22fc05e8221038a 0x18444cf841d009e))) (q (q (w 0xc7c19184131592 0x12c0ff86af064a 0x2bb410a85fb12be 0x1ad46d240bd9236) (w 0x248205ec215017a 0x1702110cd370442 0x18cc2e04815977e 0x2e40a849379bea)) (q (w 0xbb6176858e8173 0x198c2d5887d1595 0x1d5430f8b35187a 0x13c11080bd0bf6) (w 0x67c49a85c90646 0x175415f83931a56 0x1844576859b102a 0x1abc2098ac9083a))))) (q (q (q (q (w 0x12c0ff8325063e 0x150420d404f842a 0x180c59a86631066 0xddc16287550c3e) (w 0x105c35a80bd009e 0x34ac0cf89350442 0x175415f83930c66 0x1844576859b102a)) (q (w 0x1abc2098ac9083a 0x12c0ff8325063e 0x1594416404f842a 0x171205ec8f911d6) (w 0x28b42b2c54118ae 0x1146ba80bd1526 0xafc14a8413052e 0x8540ff85511b4e))) (q (q (w 0x17ec0f8804f040e 0x338c796851c817b 0x1f1c67a858a8bab 0x197c23585d50eea) (w 0x8dc2b28ddd0b76 0x2f43c7824705e6 0x27fc30885fb1aea 0x1141468ac9073a)) (q (w 0x7fc2a88413052e 0x8546d382bf052a 0x15443aa804f040e 0x13c0ae8603009e) (w 0x204c1338da2808b 0x16a41ba80b7057e 0x1544308820703fe 0x57430140bd842a)))) (q (q (q (w 0x30f21bac04f04cf 0x1b0c194833114ee 0x13442c78a330a6e 0x17246ba87550d32) (w 0x81c30884130bf6 0x8542a88ac9082e 0x1edc1ba804f008a 0x27f447548158f8e)) (q (w 0x35d475f861f1282 0x359411582471307 0x1844103873b102a 0x205602782150aa2) (w 0xcc44eb851b062d 0x26261158247187a 0xca419882f31879 0x337406083171016))) (q (q (w 0x2c8c15780611522 0x3400881f1037e 0x26242fc499b9aea 0x187c4cd8df5126e) (w 0x7fc0f885fb0b52 0x35d40ae82150c22 0x13c2a88755040e 0x25b40b488648bf3)) (q (w 0xc5c29b85c50246 0x91c61e833113ae 0x18440f885fb0456 0x1d541038d75042a) (w 0x23e22e2c04f0aa2 0x2064194833105e6 0x2a4409180c1062e 0x6fc59182af00c2)))))) (q (q (q (q (q (w 0x1d542fc85c51bba 0x1cbc3cc8ced1aea 0x7c42d48815148e 0x7fc00680110c22) (w 0x2f41038551042a 0x2bb41ba804f008a 0xdd62bc85aa808b 0x11ac3618a310ba9)) (q (w 0x1d541a9865f0aca 0x377415f85bb1aea 0x93c3208c9b185e 0x29dc194878f048e) (w 0x17ec67682cf06ea 0xe740ff800d0c22 0x154410a8ac9082e 0x11416280bd040e))) (q (q (w 0x13c0ae8603009e 0x165c4764045966a 0x17e42e240bd913e 0x1cec523872f0f32) (w 0x3a0c11582c51306 0x8842e889211c3a 0xafc05e8ced0cf6 0x114564841704c6)) (q (w 0x5742a882150c22 0x180c576804f040e 0x1b0a022c04f02ba 0x325437e834314da) (w 0x327c6d8805b15be 0xafc49a8abb1f92 0x104c2fd8263174a 0xc7c192819f083a)))) (q (q (q (w 0x2e645088cf900d6 0x12c0ff86b5072e 0xe7420883a70896 0x85456483930b52) (w 0x6a445f404f808a 0x2b7c10b83430dfa 0x36c464a8541022e 0x56210bcfc9193e)) (q (w 0x325413580c1180a 0x391c07284d11b62 0x23c04480a90996 0x7ac1bb821702a2) (w 0x33e4027839904da 0x104c20f8a1116da 0xe741d3841d072e 0x2e640cf82270b52))) (q (q (w 0x81c35a83250726 0x1ac0ff8323063e 0x12c20882231aca 0x8540228ac90896) (w 0x2fc5338af4809f 0x22656f8159106a 0x1364533858f116d 0x32fc71280bf09a2)) (q (w 0x1af210bc473097e 0x20d44aa8e290a82 0x1bfc5368a55042e 0x398a044c0890dfa) (w 0x1e14349868d09a2 0x21642a085ed0f72 0x2244368ad71046 0x299c78c4089840e))))) (q (q (q (q (w 0x2ac1764217817e 0x295435e85af1576 0x56437e86ff14da 0x27dc42d8663042e) (w 0xafc49a808912ce 0x372411089b504da 0x166c2e4804f0b5a 0xc7c191806b1aca)) (q (w 0x67c19286b5040e 0x2e640ff83a50446 0x104420e804b074e 0x2b241ce83930896) (w 0x8542fd85a90826 0x29ac65f4045808a 0x12e29c84d90282 0x11610a8d130089))) (q (q (w 0x8540228d130c21 0xbc46908672808b 0x1a9c7788d57058a 0x13e2a886af176a) (w 0xdc15882c515d5 0x29a402f825b1a42 0x8040d786550156 0x13c2688393072e)) (q (w 0x3422027c4d10aa2 0x1be47468dcd05ca 0x32fc268858f009e 0x2fc06186e314aa) (w 0x48c4fa8e9d0dfe 0x2b6c5468c1708e6 0x28ec03e85e100d6 0x1ab435780451292)))) (q (q (q (w 0x15442cd86c50d96 0x10c41d28b990c1e 0x1a9a027c4170822 0x3ac406782fd04d6) (w 0x48c01484731d3a 0x2a342f2825300fa 0x17c56d82291476 0x25242f08c1700d6)) (q (w 0x6fc21883a50b36 0x10443078417009e 0x1b1435686af008a 0x1ab460b404f8aa2) (w 0x2ae530815a8113 0x31e469880d308d1 0x33c03e8a3b1f0e 0x343412d80ab017e))) (q (q (w 0x6fc02f8a8d0246 0x1784114806b039a 0x6c410d80891292 0x114027861319a2) (w 0x15442cd86ad0d5e 0x34e0c38580809f 0x8a20adc6af16a5 0x1abc15b8ddd01b2)) (q (w 0x36b456840d98046 0x166c2e38a9d0582 0x1ac19a42018aa2 0x86e298856d0a3e) (w 0x2bfc091806b1519 0x17842a883d90112 0x194027424f8d5e 0x86c12783290daa))))))) (q (q (q (q (q (q (w 0x1abc2f083d904d6 0x29ec10080890d5a 0x32fc3b787690dce 0x171c613869b074a) (w 0x13442cd8a9d0b82 0x224357807d08e6 0x25243478d1f0aa2 0x36dc2e08948809f)) (q (w 0x13e2a8859b009e 0x13c4a48d1b07b1 0x2d2a027c5510b36 0x159c649420187ca) (w 0x93e1cb8f7e8437 0x92129c2470f65 0x2cfc10340258a16 0x200464b801b0df2))) (q (q (w 0x366c45442b7916a 0x22d40b4884d056e 0x15a42ab88c7089a 0x22bc45d856b19f6) (w 0xade57388ab118a 0xb0605f8f870df1 0xbb61358b0f1a19 0xade1768181056d)) (q (w 0xada176ccf101e5 0x22ec67e817b0042 0x1144687826b115e 0x162a15bcd0d19da) (w 0xdaa1bac6030a72 0x198434a4397859e 0xf6c72986d487cb 0x182c6e0835f07c2)))) (q (q (q (w 0x1b4a1edc1b70aba 0x1894209c0151baa 0x1a6c11e8b72882f 0x182c36a84170cfa) (w 0x107c7a58aec882f 0xd7c30584170af6 0x107666d857a882f 0x105c20e86c71779)) (q (w 0x104e20989ae883b 0x3a9c2b68d3315d9 0x105c20e84131c7e 0x105e30581b90c4a) (w 0x3a9c2878b2117b9 0x249c57d86d50ad6 0xe1c1c183950726 0x13441ed855d0722))) (q (q (w 0x166c30581b9036e 0xe5620b835f0d56 0x3c4c1f1898510a9 0x243448d8927119a) (w 0x1ab40058011002a 0x307460c43db8d5e 0x14c41ed856c87c7 0x166c1f183950372)) (q (w 0x2a421edc60b082e 0x1cac38189bd095e 0x166c61e82cf1d12 0x2f4c6ba80bf17a6) (w 0x10762658bd30c06 0x10cc46a82e1139d 0x27b440180a502f6 0x30cc349444d9192))))) (q (q (q (q (w 0x1eb451384d90b0e 0x21722aec7d30f6e 0x5a454845698f6a 0x27a42ae8569161e) (w 0x113432687af0e0a 0x1aac35782a10956 0x1b5420b8661072a 0x12dc305835f07b6)) (q (w 0x15765878dc6889b 0x15744ab84d9139d 0x257c16780a50866 0x1aac356844d11de) (w 0xf6c36a8661072a 0x6a226c60b06be 0x1ab4150844d083a 0x129c1ca86ab0d5e))) (q (q (w 0x1b5420b81b70d12 0x1076305835f07b6 0x9ca226cbd31669 0x1ebc59a870513d2) (w 0x238c226801b0c9a 0x1a24253841d12ca 0xa841ed86d50cc2 0x182c35786ad036e)) (q (w 0x35041ca841706be 0x1b52139c551082e 0x6dc34483a30cb2 0xd7e3058c1f0372) (w 0x21ac4718eb31089 0x13646ad885a872b 0x96c19a87e31a6a 0x3bcc42743db8542)))) (q (q (q (w 0x20ac46988d511a2 0x208a20bc2a10036 0xf6c3f18d3515ba 0xe5420b825b066a) (w 0xd7a1cac2a10036 0x132426586d5094a 0x5b408283950fe6 0xb141838187021e)) (q (w 0x92c35785511eb6 0x6dc150857306b2 0x9cc356860b0362 0xd7e25484ca86b3) (w 0x291c61e873b1061 0x96c35782ad050a 0x13f41af42858aa2 0xa1405f8a750f86))) (q (q (w 0x18fc03b845b1aea 0x6e40c7824d08aa 0x1abc1ac82730c16 0x30d40f6835e80ef) (w 0x2fc1428d74849b 0x18ec18780a3049a 0x3b8c2e58b930c7e 0x6e403b84f900f2)) (q (w 0xc0c35782730c16 0xd640d882a1036e 0x23c0f6811080ef 0x3054076824d0922) (w 0x1a6459a40ed81ba 0x35d427782858f82 0x13f436a844b0652 0x172407684d104f6)))))) (q (q (q (q (q (w 0x6e45c9863f0c76 0xc0c35786ad0c16 0x1fcc1ac81b10542 0x37453a8551036e) (w 0x1de03b816b047a 0x3b67508d21109d 0x1eac54889e91ae9 0x1cac52387030e76)) (q (w 0x11446b581bf01da 0xa8400d859b02de 0x3484396828482d7 0x35d451981bf09b2) (w 0xe540358d6b166a 0x18fc31d85c902d6 0x182c11e8ca31a56 0x1abc1ac82730d5a))) (q (q (w 0x1dc00d85510b36 0x17cc7a040778542 0xc6419788ef11f2 0x1bf439887a915fe) (w 0x96c0678ba90bee 0x14f4055416b866a 0x165412681ad017e 0x18fc31d8d2b0146)) (q (w 0x6c27c80791726 0x5bc69f833502d6 0x1ab430581b9030a 0x6dc181859b04e6) (w 0x27b412d8afb0362 0xa841ac86af00ee 0x1ac0c740798aa2 0x8f430f85ab08aa)))) (q (q (q (w 0xa8403b807915c2 0x1de1ac82730c16 0x20c203cc06b1c75 0x20cc3778f110552) (w 0x18fc03c8d75187a 0x1ab4305861f047a 0x2b9c2a886af04e6 0x1e61ac82a100ee)) (q (w 0x464418832f0551 0x257c41f88f911ba 0x1dc57380790157 0xd6413986ad0542) (w 0x1dfa03bc5510d5e 0x1a8c629827b0422 0x2064310857b047a 0x23e4055898f059a))) (q (q (w 0x1ab40dc81b11236 0x3d2c357835904e6 0xa84305855100ee 0x1a6c20986d480f3) (w 0x1894623861f0af6 0x1e415080770372 0x8f4305863b0c7e 0x6c40fc86a280ef)) (q (w 0x5ae5e6869480f3 0x3b44155424d859e 0x112c31f4273855a 0x30c49643038c12) (w 0x25742a7807d0866 0x13c435785510d5a 0x218c1818979122e 0x25ac629881700d6))))) (q (q (q (q (w 0x25e448b83031666 0x263c30f857b15da 0x3040358862861f 0xd7c744855086bf) (w 0x25721afc8db15da 0xe56356832913de 0x18cc03586d510c6 0xd7c45e8c5f05ca)) (q (w 0x160c29886af11b6 0x1cec3a08a47144e 0x187c2bd84d106de 0x25a433f822b15da) (w 0x23dc187823d0486 0x1b521afc98f0ae6 0x2a544ee4395872a 0x14c412e856d12d6))) (q (q (w 0x1abc43188db072a 0x317c31985db00d6 0x25e416282cd117a 0x187c2bd84d1122e) (w 0x25a433f822b15da 0x23dc187823d0486 0xe564c789490ae6 0x236c1ae8fb51d89)) (q (w 0x25744a5855107ce 0x13dc72c86af0c6a 0x25ac3ba8b3307f2 0xe541b7835f0e76) (w 0x187c2bd891712f2 0x25a433f822b15da 0x23dc187823d0486 0xd7e4c789490ae6)))) (q (q (q (w 0x30b441e835d04fd 0x182444e88db12ba 0x13fc3578af112d6 0x1414285850d18a6) (w 0x25a433f835f102e 0xc3c1158243047a 0x15cc2bd88f709a2 0x2524576891712f2)) (q (w 0x2c6a13fc98f0c3e 0x18fc22f8e211722 0x7347328937085a 0x15442cd8e1f0d5e) (w 0x1364731430f80d6 0x2be431b8be509a2 0x91c03e85c110a2 0xd7e0358a81044a))) (q (q (w 0xd5419a8af914f1 0x1a0c36a832906ba 0x18fc0ad8af1037e 0x5435686af06be) (w 0x154412d88611c3e 0x1dc76a8bb11abe 0x196a1afc06b109a 0xfec4fd43958c62)) (q (w 0x182449b8225072a 0x15442cd86ad0d5e 0x1ac187884f06be 0xc3e2a8859b0d5e) (w 0x77a070c0e1111d 0x22e47648e550f2e 0x77e4e088c5115a 0x9d20e9c1d31755))))))))) (q (q (q (q (q (q (q (q (w 0x169c794428f851e 0x198c44c435f8736 0x34845638f40872b 0xf6e2cd85928737) (w 0xd7a1fdc4a50919 0x136459a435f8b4a 0x1ecc1d144139466 0x10f220ec50f15c6)) (q (w 0x195a21ec43316c2 0x8f478b8bbd0532 0x3cdc180444d8486 0x116e5f5897288ab) (w 0xf641218a8b1d25 0x4d609a8ce0891b 0x185c4cf862912d9 0x12a61ce8684894f))) (q (q (w 0xdda264c06b07b1 0x166c6b544ef851a 0x1a52286c06700d6 0x3382287c6630b92) (w 0x19c09a832704d2 0xf6209ac22700c2 0x14f614a829d1c3a 0xf722aec5650ea9)) (q (w 0x14740af869507da 0x1f1c3e687751382 0x11cc2e4855d18fe 0x1d543018f430cc6) (w 0x2cd41948c3d07b2 0x4d43a986b50a7a 0x89400d835f037a 0x1ac28681c5039a)))) (q (q (q (w 0x21f209ac9630d5e 0x1cda0afca9b0c3e 0x24021afcf2f1662 0x3c221eeca93163e) (w 0x19d41ec43ed8a82 0x9bc4c0453d966a 0xe5c514814084df 0x25f430e89688acb)) (q (w 0x18744be45699432 0xb145598f3c8ad7 0x162e26886928af3 0x3a822c9c5fd1301) (w 0x17043c48d5f037e 0x25e463c806b148e 0xdbc2b5848d0e76 0x6d46b085a70456))) (q (q (w 0x37fc2d281b90376 0x6d46b082a10af2 0x22ea2b5c1b90376 0x169c2d2856b0ad2) (w 0x6d60dd81b9036a 0x164a0dcc2cf190d 0x185c13741b5836a 0x124a0dac1b512fa)) (q (w 0x387a0ddc2070d6a 0x1a407a426f812a 0x12ec52e869881eb 0x3d604a80f48927) (w 0xb142b4c22b1541 0x67c43c8eff0452 0xe1c05f806519ce 0x13046748029012a))))) (q (q (q (q (w 0x48c3bb456b84de 0x4c402c4579937a 0x3d62b580f48263 0x25407a80df1891) (w 0x171c01181a281bf 0x194673809501be 0x3d626c89cc81bf 0x390a2b5c0bf02b1)) (q (w 0x1c142b545938ffe 0x6ec03e84bf0ede 0xe94137846b017e 0x37e06f84c5012a) (w 0x37c04a802301f5 0x3ee2ef89aa81bf 0x6ee1ee8a931191 0x32ba137cb630975))) (q (q (w 0x13046be43dd859a 0x15e445444c1870e 0x8c624456b916a 0x37c03284c1012a) (w 0x18744b540df80d6 0x16962a88f448983 0x257446d8ee9132d 0x231a2d3c86312d6)) (q (w 0x22dc45a88a91dd2 0x165c32f45a9909a 0x1a6433180fa8b2f 0x92c73445af8d2a) (w 0x225c7a280828497 0xe8a041c95f1232 0x6d451e43a3836a 0x13f60da84fc8b8b)))) (q (q (q (w 0x2caa2eac1b51489 0x6d405145df836a 0x17b60da8b328147 0x2fb2281c1b50a05) (w 0x6d400945f7836a 0x3e0da800e8027 0x13c22fcc1b51919 0x6d44d744f1836a)) (q (w 0x156e0da855a8bfb 0x33f2307c1b518a5 0x6d42b64611836a 0x3e60da80f88adb) (w 0x2bc222cc1b508b1 0x6d46bf4613836a 0x18d60da8d588c63 0x38f232cc1b51c89))) (q (q (w 0x6d4748465b836a 0xe9e0da83a68cbf 0xea230ac1b50c29 0x6d429543a9836a) (w 0x19f60da8b3c8a57 0xbea341c1b519f5 0x6d42a742fb836a 0x1a160da87528a9f)) (q (w 0x3b4a0dec1b50379 0x6d415c4689836a 0x18e0da80628573 0x333a346c1b519ad) (w 0x6d46d4469b836a 0x6660da81988d57 0x195a362c1b511e9 0x6d45f94657836a)))))) (q (q (q (q (q (w 0x1b2e0da8f0c8d8f 0xe621b9c1b506e5 0x6d405b4399836a 0x16260da8588816f) (w 0x155215dc1b50575 0x6d450f4555836a 0x1d4e0da88b28da7 0x113220ec1b50839)) (q (w 0x3145cf41b5836a 0x1dde10e8956889b 0x39ca3bfc06b1465 0x6fc384478980b6) (w 0x30426089210452 0x25b416282fd1022 0x1dfc42e8029116e 0x323a260c573048e))) (q (q (w 0x130453b8f4306e6 0x91c01485731bc6 0x29b40ae87768983 0x96c37e873114f6) (w 0x1c2641c8ed91bc2 0x392c5e1897511aa 0xa445b896d06b2 0x1c221acc77f10ba)) (q (w 0xdcc36488d506a6 0x22dc4b689751f16 0x29dc014877f10ba 0x37d21a9c35900b2) (w 0xd343648b5f038a 0x1641ac835306aa 0xb9a1a6c24714ee 0x2d4c0df87630246)))) (q (q (q (w 0x1b2417988110182 0x1dfc42e88d51b4e 0xd341b882c5048e 0xb9e01488b700ee) (w 0x1e244ba43538d5e 0x5744ab435986a6 0x1d8c52481230cc6 0xbcc0df88110182)) (q (w 0x35943648b530b92 0xa43bf885d116e 0xdc416284c112e6 0x91c1a9895312ea) (w 0xdc61ac88d5069a 0x572384cf871465 0x22dc384801b1d66 0x6c37e89e88e13))) (q (q (w 0x2aec5198f870352 0xcec08a870912ae 0x5e4082810f1072 0xd6446a83710612) (w 0x22dc4b6835312ea 0xa4260877f10ba 0x204a1a9c34d058a 0xb9c55686a3042a)) (q (w 0x130412380291b4e 0x204a10ac353069a 0x85403c86af12a6 0x91c260834d06a6) (w 0x25b41de82e78052 0x33c6fc8830869b 0x3fc03f810086a7 0xcec01d407f880e))))) (q (q (q (q (w 0xd662a0821d066a 0xdc61bf83811a09 0x17ec0c38abb0d79 0x18ec11b81790d6a) (w 0x1f1c16286950b92 0x91c32d8a770f6e 0x3e2c33183710fa6 0x1a3c10386af1252)) (q (w 0x130630f8902877b 0x242c123805b1e02 0x24942b989290d6a 0x1acc3b743bd877a) (w 0x1ac42980cf1906 0x18fc20884fc8d67 0x3e1a026c04d1476 0x2492384cbd301be))) (q (q (w 0xfd42cd84f108c2 0x38d4485852f02ba 0x37c0838579100e 0xdfc1bc837d017e) (w 0x1c2426883b30542 0x127c485410790a6 0x41c0328f490e72 0x41e1bf837d10a6)) (q (w 0x41a374c5c90dd1 0x1ac1bc870904f6 0x1a446586b3120e 0x41e1de84c1048e) (w 0x322c1dec4f10e11 0x1aec75a88068d67 0x20bc487864902f6 0x150429b87430f52)))) (q (q (q (w 0x320c53e876f0ed2 0xe041be837b019e 0x1ac42946bb86fe 0x41c47386bb0e73) (w 0x1abc49482070982 0x1a6235dc6b51216 0x2494167837115b2 0x31e465484d10b92)) (q (w 0x24a435d89070e12 0x130408388e70d5e 0x1ce235dc2070b36 0x1eb43b68c83019e) (w 0xdfc1c0825b0c9e 0x1dde03584c08ec7 0x3ad45a583111795 0xc441b5477f859a))) (q (q (w 0xc464738bcb1752 0x31bc4948c990839 0x387478b8677095a 0xb3c49285d1128a) (w 0x1dfc4038311058a 0x1dbc3a187050e5a 0x1ddc42980cf1906 0x41c47384b70ec6)) (q (w 0xc4626086bb1196 0x112c6b98f491215 0xdfc1bc837d09fa 0x1a64492441d8e12) (w 0x1bfc1e987071382 0x95c12d822b045a 0x38646c18a070fc2 0x18941c5887b00be))))))) (q (q (q (q (q (q (w 0xb3438484d10b5a 0xc44483841d100e 0x239c26086bb1196 0x41e2608739020e) (w 0x95e1bf837d1075 0x2462188c4d10ff9 0xdf472f4107820e 0xdbc473438b86fe)) (q (w 0x1724320822b048e 0x1edc2c386990866 0x1dbc52d87430f06 0xdfc1bd84d90972) (w 0xf962e483e4883b 0x2462256c6790d4d 0x41c33bc9150c3a 0x1aee2a88928820f))) (q (q (w 0x251a39cc4f70e11 0x24623b1c37f06f6 0x5a441747778c2e 0x148c42981190eff) (w 0x1e261bf837d04ae 0x41c3bbc7771239 0xdfc1be8ba6820f 0x1e6429b86ba8f33)) (q (w 0x214a35dc15d1216 0xaec2c7477f8efe 0x1eae087830a8f33 0x87412b877f121d) (w 0x1cbc3ba8a6d0716 0x8ac1b4873b0e7a 0x73405b8bab058a 0x239c10388cb0662)))) (q (q (q (w 0x24a408388ad0052 0x95e48c815d1216 0x1aec48784510981 0x154412b84331232) (w 0xd1422e42578cee 0x95e12b8776868b 0x249440382f11a11 0x12e43b180bf09b6)) (q (w 0xdfc1bd89071f62 0x27921b4c107115a 0x17f451d437b865e 0x3284738438b8e12) (w 0x10743b482c50f52 0x346c492890706d2 0x187c48e89030ba2 0xe042cd8a190c2e))) (q (q (w 0x734487825706fe 0x246408388ad0cee 0x107633e8b0e86d3 0x1db41d98311161d) (w 0x1eb448e89030a62 0xdc430b861f1706 0x242c4948e650cc6 0x1ad435789190b36)) (q (w 0xda41bf838106fa 0x41c4568257124a 0x162c58743118cee 0x2864481891d0b92) (w 0x24642cd861f0c2e 0x1edc3e386c10a62 0x198c1b883310fa6 0x95c1b4802911ce))))) (q (q (q (q (w 0x1e221b8c107115a 0x1ab448587ad0ef6 0x5ec597437d86d2 0x39c45c880d90616) (w 0x198412a86d514ce 0x24dc1be86490c9e 0x309c3ff85c51c86 0x232c1b889290b36)) (q (w 0x249433b81cd0622 0xa41bf838106f2 0x41c456836904ae 0x34dc30b891c81b3) (w 0x73412b89190b36 0x37ba083c107115a 0x41c06c4257817e 0x26cc1b540d98cee))) (q (q (w 0x26fc0ab410782aa 0xda60b088de8623 0x1a6434b86670e0d 0xde622c858e86e3) (w 0x5521beca5f1901 0x276c663437f87de 0xdfe091837e8703 0x36429a8533175d)) (q (w 0x1c241f08c7887df 0x1166074849e87c3 0x12e64788d8b11dd 0xf2c2698671041d) (w 0x29b43c185851546 0x36429b86fd1362 0x13062a889a4841f 0x252a2c5c57f0a5d)))) (q (q (q (w 0x36840d545fd97b6 0x136c2c3464996c2 0x199e7108ece89b7 0x1d2a338c3b30eb9) (w 0x252233bc70909fe 0x15c235dc3d9093e 0x26923aec8fb0c8a 0x219c60487638d5a)) (q (w 0x32723b4c8df1082 0x219c35689a516a2 0x4b446f825b1082 0x23040898137027a) (w 0x252404b809114ce 0x274c0a0409782ba 0x1dde0bc8840826f 0x1dee5e589d50d2d))) (q (q (w 0x21023bfc3df1275 0x340c35d4789847e 0x1eb6003800d002a 0x23023c4c78910cd) (w 0x1e240678949159e 0x3400a8d031a92 0x237c47d8331000e 0x32aa3dac86704aa)) (q (w 0x390c2eb87c38ab6 0x543ff8a191cca 0x5743f0c9490b36 0x2244d2806b0f6a) (w 0x1dfc3d6894f0a2e 0x2d4a3dac09b012e 0x17c5938c811d76 0x9d40db8867019e)))))) (q (q (q (q (q (w 0x57403587b51182 0x1eb44a7877f04aa 0x1ff61d281c68f6b 0x2d041128a891292) (w 0x1e240bc81811036 0x5740358867019e 0x145c04489a5129e 0xa341bb80291182)) (q (w 0x1ed4014828f04ea 0x57446f877f0f5a 0x16144b7427584aa 0x3992147c4330baa) (w 0x170c4c845d5885e 0x7b42c885b5037e 0x1b8c088864f0562 0x1bfc1d284d10f52))) (q (q (w 0x320471289cd0dfa 0x11ac0ae8007019e 0x219c244894f011e 0x2d022c8c09500d6) (w 0x253c4e684d10d96 0x16441628d4c8b87 0x120c23580150b86 0x253c0358867019e)) (q (w 0xa3c21845918912 0x38944d883a50f06 0x164429885251902 0x219c244894f08d6) (w 0x54241805f00d6 0x26c533860c851f 0x96c1474095812a 0x254460815d11be)))) (q (q (q (w 0x1f0c2e340958d6a 0x25240df8d53189e 0x5439382b11d12 0xa8404b80950b36) (w 0x2fc0ae88df04b6 0xfd430786a6851f 0x313c330855b0a5e 0xb146a9894916d6)) (q (w 0x23ec19882a11332 0x32bc46f86ad134a 0x269447d825b0b36 0x206a292c8df0d5a) (w 0x2fc147852507ba 0x269447d815d002a 0x237c04b80950d5a 0xb340608cae851f))) (q (q (w 0x274054881b07bb 0x237c0ae88fb051e 0x269413a806b10ce 0xa3e04b80950d5a) (w 0x1bd40c08b4101fd 0x574744872b0d76 0x30404f828f11be 0x9d404e80a91036)) (q (w 0x1ac4338097012a 0x3cfc0a78e56813f 0xb1416989a31786 0x2bc054881b013e) (w 0x9d404a8097013a 0x4a4278409d851e 0xf84452874b0ab6 0x2744a4817901ee))))) (q (q (q (q (w 0x3400a8007051e 0x57404b80950b36 0x1d8a04ec06b0542 0x19dc4a780cf047e) (w 0x237c12d859b1292 0x2743b4881b1082 0x2760ae806b10ce 0x24c15e82c5020d)) (q (w 0x252456781cd017e 0xcc403588671a92 0x23ec28b8089134a 0x237c04e88c10052) (w 0x25404e88c10fc2 0x24e35a815d012e 0xdea04aca671f7d 0x252204bcb79146e))) (q (q (w 0x24c1ec409d94ce 0x3de0e68950813f 0x4a63c18aa30981 0x53e29b8a2b18b5) (w 0x20c213ac21d1331 0x9d44d2428f859a 0x13e426542758aa2 0xaf64a780d70916)) (q (w 0xe5c1f0c9b31901 0x27c6cd89608a4b 0x237c26084c910ce 0xb140c088fb040e) (w 0x2c2419885708b23 0x269410385c391be 0x1c2306c8c10aa2 0x23ec30682710b22)))) (q (q (q (w 0x27c0bd81811036 0x2582038c4c910ce 0x1324433809f13ea 0x3407881470e06) (w 0x219c584802911f6 0x164646f809f0992 0x51c381817b1771 0x27c26488671612)) (q (w 0xa447d88df0662 0x237c1988591129e 0x2ca20a3c02911f6 0xb6416a873b0406) (w 0x206c4d880410bea 0x5541bf81070af2 0x11cc0a380bf01aa 0x1c44bf8591129e))) (q (q (w 0x13244338b090662 0x258401488fb11be 0xc2a0a3c161013e 0x26c1328da716b2) (w 0x34078802914ce 0x252400680f11a12 0x80e0a389a50d5e 0x100c25d84d509b9)) (q (w 0x1bfc23c857914aa 0x25fc2398bb90186 0x206c46f886712c2 0x80c4a7440381b2) (w 0x15f4264809f0806 0x269435780710292 0x19320a3c17b028e 0x1c244a442038f52)))))))) (q (q (q (q (q (w 0x266430f893b0807 0x237c5848bfa89ab 0x13dc4b8894889bb 0xb3426e84d5175a) (w 0x160440d818111f6 0x1c40a388c102f6 0x135604f84c910ce 0x16462648c8110cd)) (q (w 0x12fc4a481bf0ff9 0x1bfc3718a551d42 0x23ec16684730b22 0x51c46085810302) (w 0x2584264886700e2 0x253c0bd881b013e 0x16d4387407189aa 0x264a0a3c4250be2))) (q (q (w 0xf143a781470d9a 0x12fc4d2853b0a7e 0xfb47848ec5197a 0x21044b0897f08e6) (w 0x1bfc52a86fd14f6 0x27c0388f0b02aa 0x51e06c84c910ce 0xf6226ac2b91f7d)) (q (w 0x2e9426a8591914a 0x3400a800709ee 0x17d40208b2889ab 0x2bfc1688319066e) (w 0x237c26e825b04b2 0x1bf4398884112fe 0x268c3578f0b02aa 0x158c291853109aa)))) (q (q (q (w 0x55437e8a7b12c2 0x219c04f80711e16 0xb460a3894f0992 0xb4c6a981871035) (w 0xa8434786af09ba 0x148e2648867013e 0x131c12e83b10b89 0x148c4d184f709aa)) (q (w 0x253c00a82d108d6 0x13dc2c842d1828e 0x13560068015000e 0x2522291c5e91331) (w 0x1af43ed89a309aa 0x26942a085210a46 0x29ec420896105a2 0x3c2c0aa86fd14da))) (q (q (w 0x1324433809f00e2 0x25220a3c147129e 0x160427c83d9114a 0x33c4a78015001a) (w 0x1c2648867028e 0x58404f86b6800f 0x219a0a3c0071182 0x2522168c473112a)) (q (w 0x23ec46f8645159e 0x3c2c00388c10052 0x219c05f809f00e2 0x13560a386af0992) (w 0x27cc67f80411c55 0x19141bf825919de 0xda42cc8e6509da 0x62c07e80d502c2))))) (q (q (q (q (w 0x24ec22987710fe2 0xf14212858f0e1a 0x32f425f84d1074a 0x1ea452a873b1d8a) (w 0x1bfc4d8873114f6 0x14fc26a81550dfa 0x11cc16885310a76 0x21042be896112fe)) (q (w 0x23ec04f88671e16 0x1c400388c10052 0x2522020c0d90992 0x13dc2cd83d90ce2) (w 0x25207ec041129e 0x132c04d85670a56 0x1044a7800d01e2 0x51e0a380071182))) (q (q (w 0x5407e8aa906f2 0x1044a780071182 0x1c4264818a81fb 0x3f400388c10052) (w 0x1b2c04d809481fb 0x13e42ca84cb028e 0x1044a780f101fa 0x3400a80071182)) (q (w 0x1b7204ac5510083 0xa0419f873b1a3a 0xd4c5c581071362 0x23046a980cf1142) (w 0xf6425686ca81e3 0x33c08382c51aa6 0x27207ec8fb1182 0x3f40a3c27101aa)))) (q (q (w 0x61c47d80951e0e 0x1c47858015057a 0x10404f84c910ce 0x25fc44d80f0812b) (w 0x1fc40c3814711f6 0x13e4285894f030a 0x21044b0807b012a 0x132443380711e16)) (q (w 0x1bf204ac041013e 0x266456f80f18352 0x140c10d89a51e0e 0x3c2c42089610a16) (w 0x7ec4b70a62 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(3,8855450546118566215735),(4,626472924402976964624937893966),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(13,14362787926),(14,1035928528602734689),(16,1121523315909451977),(18,1121520014421336178),(19,1040455773099507895),(20,1581239),(22,1013431425616298014),(23,8892398124748231852202),(24,9335169526511208890573),(25,614090803558139176332473483398),(26,616566985941942809087406219355),(29,69288159443515200121044408734784372753),(30,52174531574135881825911143057186021425),(32,1080987615492989040),(33,127005874872384),(34,1941675),(35,111611974123661),(37,36574249231378683204780061),(38,596756922334672851566291452057),(39,1139547611030298790),(40,12618117929805699014681),(41,66497856833785376934101137),(44,15436873824),(45,8892339555959957332059),(49,626472924402972461026116124864),(55,75264524646616315165335725),(56,1080987616164339824),(59,139104395567159),(60,1035930730847666349),(62,14362820694),(63,25577393817150391245302906748612830453105021763590),(65,5111706996737877855719272752013390),(66,1121530462734835865),(67,15503646784),(68,16980508762),(73,1080984320984899696),(74,8855450586253291053168),(75,2398342469450127876118),(78,131953677713558),(79,131956093378672),(80,1121515067424546930),(81,1085491219483205826),(82,72846488431799449416114232),(85,539799892430658722247259652151),(88,106394770266968805148909648),(90,11806956645352944967740),(91,1085494516138827890),(92,66498779238556251163148428),(93,16644300920),(94,9187564036076602826866),(104,950307354829053983),(105,1013416022721683479),(108,67),(111,14161666199),(112,67707778687504694805348448),(114,8302012232496138797080),(118,767579045237236939775961128998),(120,86745039725303814443991066),(122,4464548962835825418262),(123,1040432129908039794),(124,98968060395688),(125,9298276029016866521177),(126,2676395714678249107777915991164194653183942687),(129,64470093344386203849763575853694189585),(131,2398346976348290105366),(132,435601975798364908556968846929230509162518),(133,76473265944722270825103475),(146,132503433461929),(148,124528214370934122261209176),(152,1117019166458962054),(153,707150362641645626),(154,8523359635189951357043),(155,1292599620019126359),(156,16712016078),(157,2312442299146564760276648040136722),(160,1585333595798208599),(162,9298140911124588765262),(163,1080964526151721074),(165,1121499123901980838),(166,123709487775768),(167,37782510941179012280967224),(173,139100033482918),(174,1794162),(175,1135020366264541245),(181,4464634540573453680696),(201,14429937823),(202,1324114368224616454),(204,72846304022958840435196018),(205,203417369329699),(206,873790146729820294),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(212,126035128862779262621941786),(213,9298280537014675341427),(214,873793445264703622),(215,873797843311214726),(217,1139540462861721661),(218,1121528813870317745),(220,4464621025927757307959),(221,1135012671697158205),(222,98967590600871),(224,846849518089030855946956030024),(227,127006881923187),(228,1040455771018895529),(232,1040455772629557383),(233,596756619844864437940158529670),(234,792375319292005981896594251817),(237,41875712444610676883501047702744580152),(239,4694644454641154232316379653527020616353906742),(240,1121528813870080169),(241,8855279414832968810608),(243,1288112510515535901),(244,1117006519592108152),(246,128102769434758),(247,37783396492990289057349692),(251,596749967690269139898234003485),(253,16643981342),(255,102266125508746),(256,36574249204354882658844697),(257,126034796857414182844719159),(258,2332739577330310856690096788619295),(259,1532018),(260,20771459326486016481161409988389068826),(261,47688082829932397457944366957449158682),(263,4148329271855542747257631058510855112529469492),(265,941305654340214806),(266,1085490668452135008),(267,69823509827029155035996183),(268,16979411002),(270,940939013525403961419945697309),(272,9298280541963484414123),(279,123616834470152191827386402),(281,93696068076206599713513494),(283,9298276038363923882136),(287,4611951758295274070038),(293,1085481873164476589),(294,4464634540573453680695),(295,1117015867454496920),(296,8523364149785433104498),(297,1121528813870227649),(299,127005874348055),(302,139103657795805),(303,282280554095039643588122443794),(304,11289920815357093109778),(305,136905372598441),(307,13825359962),(309,14564114486),(310,16644530296),(311,3579064714901121007638),(312,100617327632498),(313,93702598165047054264844328),(314,7708172398804352034625892760641565),(315,819754100241612915),(316,14698340487),(317,1085489020795371696),(319,139104932905062),(322,15939103885649318182968),(323,1013428126947156118),(324,14020966716625669070901),(325,1035949424625729650),(327,11806208973589176360985),(333,968365739777114258),(340,11843327642267988451354),(345,9150666047630171045977),(346,1121499123834839191),(347,123707273224246),(348,626472924366146536769047879874),(349,9335092956520846590159),(350,72543850900842484524253270),(351,130304208887976),(352,69823436008529866393845783),(356,123617129618052973334986786),(368,9150593984536695742522),(371,132506185113696),(372,37783101264017015661912081),(373,37783396443450693088903193),(374,62266395036648546917023878),(377,1085473625686319257),(378,15237528551280588808214),(380,8892262985968118857872),(381,1121502422503915692),(383,1121523315305160857),(384,75264192533143952200892568),(385,1139543210769096880),(386,1116998273120780440),(388,1116994424628682904),(391,9335137995815588061214),(392,292764765326139418),(394,94905288935630121780789279),(397,708174245916458614943049252976),(409,132498198241329),(410,981871590654828571),(418,63145470000320874737957369572219166779),(422,15033966688),(425,26296534919090934823247901),(427,127005942538291),(428,38094624035527350563450348921659253947937195270161),(431,623997044324473768516387455091),(432,9335174030109896605774),(433,37783175050993310567456799),(440,511804786755282129721090455014657052999714),(441,106115557187752),(442,981897978934206557),(445,11584848044704326213661),(446,170979897040927),(448,5111761497232619485844655166988318),(453,8523391175782854901954),(454,117570471193471488694116358),(455,14794739153262386675778),(458,37783396492984790827851801),(459,1441218405574606903),(460,614091105863399083881348481192),(461,284755831075917288663650066470),(463,74962293182698311858643142),(464,128105588326569),(465,116561924391106),(467,8892285520462017511618),(468,76473708761179823164465352),(469,194620672491619),(476,127008761372807),(477,963883583378350214),(478,9187518998432672481474),(479,8486466158589753508040),(487,7932964726946336424000),(489,9187564043225575850098),(491,139104395731049),(492,1966286),(493,8560329699376926146675),(494,37783174906860529969782809),(495,1966159),(496,176477455179807),(497,1085497268072366281),(498,1693488165703065656),(500,2028466290842674116885172300431366),(501,1049465169229775015),(502,104576695600647841765367834),(503,2515308503280075556285756197109812),(504,12765628834200420605963),(505,12175328513094859710474),(508,75264524637605818181296335),(509,995415378779332723),(510,119860459298954),(513,131955892609231),(514,75264524642109967967109296),(517,4612122915974116999197),(518,8265082710607321956496),(521,1117015866715349079),(522,121509928083591),(523,4543799557759496850596632258363447),(525,596749969571990183645884940344),(526,72846082653021656617386178),(532,66499000698579723998519450),(539,1585333595798102089),(540,824242854582894622),(542,75264155675692297979297873),(547,117570471175457090184601610),(548,309521583664748076134960439321),(550,11437526309087280939033),(554,5132066196709777698117437411999896),(556,8523382168583600005267),(557,9298276029017134923869),(558,940931153109909574209830920251),(559,1085466478122352670),(560,571996609764109550677863374870),(563,594279228978066643760893263987),(568,576930535424586147048366473271),(570,4340955645010649875449451178524819),(571,12470404365078758055954),(572,3394610782212584628246),(573,12470512453668838203410),(575,118211795902578),(578,117112149532786),(579,986407080079573106),(581,118211661160562),(582,113261778706604),(583,1013429227600052344),(584,981901281160478835),(585,36573843362474465589395478),(586,8043748803866770071667),(587,14020088509750865256508),(589,517249969341432039186687935647780430217282),(590,4612122915974116933661),(591,8523382168583599734931),(595,9298167881594726481969),(596,1135043461982560371),(597,36574286205931623916429337),(599,1040455773166231703),(600,1687747),(604,554663031141132083086733344794),(608,131949717766256),(609,126458401448087),(612,1966239),(621,1585320400987488281),(622,4868318102952823195198354429829142),(629,2434136767347830231678982132613144),(631,869298094323687600),(632,1121515618656944322),(634,16107962464),(638,977399330331181209),(640,8043618172539943247899),(641,1013429226861772953),(644,132502963167313),(646,1040449172808130675),(647,13873000950870357991480),(648,1008925627905581208),(658,4464503914743447609375),(659,16107700288),(660,121510196109427),(662,127558852821161),(670,1040445876957880440),(674,123314123386407213708361757),(676,238050374574109),(678,117269494288334069109948482),(679,75264118755188602257924300),(680,2072690),(681,13960339651),(682,76473081499818775266582732),(684,213862125977699),(685,995415927595483293),(686,1135020366264770651),(688,36574286156395326885986360),(689,3394610782210705539094),(690,36573585126071831024336951),(692,797172871930830870),(693,539798078894022058797917528086),(694,1139532215182966941),(695,1878069771875745884),(696,2398346975798534291481),(697,139104932995265),(698,1135030266232520860),(699,96723363809152957745594416),(700,3357676757270472679446),(701,1139547611097399374),(703,7785363769252576936051),(704,1013393482733314071),(708,75264524642104469267742834),(709,4462672391598191393412995985096819),(710,67707446668594727124320282),(713,74962256293718160636829811),(714,118211795427475),(715,1099004767009914994),(717,1859699),(722,981847398043885661),(723,5111736740246181738352931024535574),(724,5111721883151140974732571075592214),(725,9150512907648506642489),(727,7626810007714493832351594782195768),(732,62476231120297846563851675032787419202),(737,4868318102953192130084776423186457),(738,1139534415615557826),(741,14497276099),(742,123708011003932),(743,13282160193960348811304),(746,1040455772629721271),(750,1121528812863619241),(751,1013429227600052418),(752,16107651130),(753,1013416031244697630),(754,9150666051479267508390),(758,1121520016837673154),(759,1884319),(763,9298280541963484373200),(764,76171514199754417685233858),(766,8486511197880870289497),(767,9150593986729276547159),(769,14631419994),(770,1445724207648178236),(771,13429734148749316948012),(775,1121515617918664857),(776,8302007725051442905245),(777,1085484072456282306),(778,626470506145549903640726724802),(785,1751961834812653646),(788,4612194978517769224241),(790,4464621025927824416824),(791,1589839392301080632),(792,8892375602350840627376),(794,98967859069096),(801,846826250805483333048840445974),(802,8855301948774091194429),(804,343046002966309965159637920885452076875891),(808,6862873374452841963543),(809,4178654271266674228337481227894812),(810,100617461899411),(811,9187564043223227007144),(812,842273747646120104),(813,869298644482130088),(814,132506252238926),(815,98967590625448),(818,13872496542212319518776),(819,6863017558367844589683),(821,837770698042974323),(822,13909853924760857739286),(824,74962256293718162717466831),(825,819754099772031030),(826,1121528813870252225),(827,72544072590571531473723507),(828,136905641074802),(829,136905640812658),(830,1013431426891710658),(833,1013431425616593053),(834,851283145722757277),(835,1135043461982355571),(836,8892172917275649982630),(837,1135041810500321395),(838,5050916747929738137932395288527042),(845,8892375600152152965314),(847,11807033205447031865392),(849,1035927981665894568),(853,132503232209073),(856,477898052143236709364611104790),(857,9187564043225576104130),(859,138553096355955),(866,623997044324473765766668763251),(867,614091105752664572945027875010),(868,1008905284121591904),(869,8302025743848804311234),(871,4543799551110257259754182165364767),(872,10551947470167238500377),(873,9335065932723253797058),(875,14351864145614343323654),(876,7505115550092362133623752429551632),(877,14315123789751604543522),(878,2312442300355490579888528234397714),(879,15089733908562725388294),(880,15089887040847405711394),(881,3449143),(882,4125806661722910743014263376384913609589063714),(883,3547451),(884,70424541223559463946354717),(887,7600923335263932358715),(889,3449113),(891,3416349),(892,963870386419859479),(893,1049465169229701254),(897,3514655),(898,3547423),(899,277330306866150144393750085666),(900,127008090284239),(901,14497276039),(902,14499591248083033849922),(904,1139547609419415666),(905,3186983),(906,194069641224223),(907,1819510327235371014),(908,792357794553666578273781809182),(909,123709823778905),(910,309520072913274905323253260317),(911,9187564043225643262066),(912,3186995),(913,9187564043226247241842),(914,2892087),(916,20871110678),(918,3547447),(919,3383611),(920,3416379),(922,616559126411297644121320292496),(923,9298280541962477576307),(924,1121523315909517519),(929,3547457),(930,1085495068646301872),(931,1040433231030558870),(932,3187043),(933,74962256293718162583183475),(934,3187015),(935,14942313105852063088706),(936,15052993570294320398402),(937,72846082657524706488975554),(938,16913121404),(939,3187019),(940,10551947467966604615705),(941,3481935),(942,4868253730072292988437552492134425),(943,309517351981630529621526290458),(944,3187027),(946,28789956634),(947,188570606698544),(949,34760196396652087829258262),(950,3514711),(953,1135044009322422387),(954,3383643),(955,1080970023709573148),(956,9187460451637516640371),(957,299616551602849651702133833759),(958,995409880751382726),(960,711649014735487006),(965,846816881224440323224990384150),(967,9298244507116600918155),(968,1080944184179867760),(969,75264524556531677361733805),(970,14462751814677760114728),(972,9335092956520511045839),(974,63144090313629804176096663906000519185),(975,702641815480746012),(976,1116972981198831736),(977,80273610948714),(978,157786428899408),(979,74960522092585459421347999),(980,3416435),(981,9150562447244609880232),(985,1121528813870227632),(989,4464634536726975152184),(990,1022601344229814078840305811543),(994,648580475862655057),(996,34760196392146838866862102),(997,103916332515494),(999,4464359791307088150553),(1001,3383667),(1002,1008911880318845080),(1003,968391028141899890),(1009,554652149554246349471216975898),(1010,1121528813870129336),(1017,9150688560678224183411),(1028,851280397144834163),(1030,123314123386405015691821122),(1038,1121528811319795827),(1042,12886204480),(1043,76171514199764863649734771),(1057,75264524642086874934255731),(1061,11807033199947460124720),(1067,1135041810433212531),(1076,1121523863517569138),(1080,819735405792378934),(1082,837749804301860922),(1084,864771402066083904),(1086,9298086840439994327101),(1087,9187564043226246914162),(1089,927821796849270862),(1090,124528251687765581851271193),(1091,14315123807345938333762),(1093,981864992377716826),(1094,460559638259887306202719641638),(1095,1008886590141939808),(1096,10552519497145680912406),(1098,414381199000330266),(1102,8486488679886492393677),(1104,10551947485560401289245),(1107,1135006073687965820),(1121,9298280537012527595635),(1132,15436283928),(1136,981904029939548275),(1150,837770146072289395),(1161,4888630234908244944720902732923056),(1168,9298280541963484004523),(1169,950359589014364275),(1174,34760196392146288641253398),(1178,66497856869814173953056908),(1179,8892398123648451821734),(1182,277330306866190676790396420130),(1185,117269494288329120636485649),(1188,1966310),(1193,1135039609665093801),(1197,8043649714780571410522),(1204,1035926881885814886),(1222,131955221053470),(1226,235851754438736),(1240,3383583),(1242,1135039612752101545),(1243,9150621011629736509529),(1244,9150593972441799458873),(1245,9150666047626010296409),(1246,1288079525166702614),(1248,3449209),(1249,3088705),(1250,55917431388194360284160059),(1251,846816880043695580120248672326),(1252,8264979067335235330075),(1254,396364601467592726),(1255,4464634536726706651192),(1256,8486484160886587252763),(1260,1292599620019085392),(1262,3579082729848245289008),(1263,118761685901447),(1264,3579064711049407315990),(1265,7158178970497184915590),(1268,10551947485560669921311),(1269,136904701427881),(1270,9150449853955188408377),(1272,1585329197751664657),(1274,157236270161951),(1276,11437526296992653131814),(1277,981899081869263046),(1281,1135039612819579088),(1282,1040434330541932691),(1283,157233854013465),(1284,1135039612819472588),(1285,2629947),(1286,1445688469694595114),(1287,4611978784842518511658),(1289,8154325639884241059904),(1290,1121528814205984944),(1291,1013416029231218712),(1292,127558852821175),(1294,292766964349394966),(1296,864770300876505137),(1297,1040449725517127703),(1298,100066229076022),(1299,3514721),(1303,37783396492986988710199325),(1305,15034073184),(1306,124528251687765581784162329),(1307,2580767),(1308,1134987379708313724),(1309,1040449725382910154),(1311,127005875372202),(1315,3383607),(1317,37783396492985339442855992),(1318,2629943),(1320,2810167),(1322,3449175),(1323,1292580927314640918),(1325,3383639),(1328,1292563332980850710),(1329,7896026205551691227270),(1331,127005875388566),(1332,9150593984536427307062),(1334,3416445),(1335,1121530462063755417),(1336,63475689917244338323857497),(1337,873801143523885190),(1338,14430003350),(1339,132504104698040),(1341,3416411),(1343,41875225666765077449196669880588877850),(1344,1040455773166624945),(1348,396364600662286361),(1350,16107421726),(1351,127558852591799),(1352,13825720350),(1356,864793938631483456),(1358,15503745190),(1359,1085491219147366566),(1360,292764765326139414),(1361,1585335794821455960),(1364,972895731307700371),(1365,8892371093803075444872),(1366,9150670557827942449320),(1367,1966183),(1371,842274297670213779),(1372,132505715417264),(1373,1135030266030686301),(1376,4612208486566060326968),(1377,37783211917445566571151389),(1381,37783396497499936803749944),(1382,8043618185727237677083),(1383,69822218266651494795665434),(1385,173179188764703),(1386,13872496542762679066649),(1387,9298275992726473170974),(1389,127008761004201),(1392,1116998267818156087),(1393,136905372786883),(1394,4464580488031405129753),(1395,1116998272919207993),(1396,123705729302544),(1398,1884366),(1399,76171218835662161023672476),(1401,37782879880561336984756250),(1404,7084369466306188484638),(1405,1116999922856960055),(1406,2398346976349900914710),(1407,11585073225236054728730),(1408,23689682966),(1409,9187564043226314301616),(1410,5050894460773731803735194545209366),(1411,132506722107441),(1412,8855419042361449373723),(1413,9150296712869919252510),(1415,1085491220020134095),(1416,1693481561116835896),(1418,711652309847171095),(1420,16643981391),(1422,8486466158589753491595),(1426,1085485721589465289),(1434,16644685944),(1436,3579082731498452017178),(1437,1121523865262686420),(1439,309521584070549423609117614102),(1440,8855446079355061403737),(1441,1085491219147604166),(1442,170978420654128),(1443,157786428899416),(1444,3579078226246335963158),(1445,1288077324264357913),(1446,118761685672083),(1447,1035951616198672408),(1449,102266393952422),(1450,4611978784842115702810),(1451,26296350451642499535708185),(1452,1121520016703504534),(1453,252231819058208790),(1454,1441220604597829661),(1456,1121528813870252208),(1458,3579064714900986707990),(1459,132505110650929),(1460,113647919311233919278841905),(1461,126035128903319903525101618),(1462,64986920965243517267132554),(1464,8597025012095827361942),(1466,436897547735523354),(1467,29319808829436374502596625),(1468,1288061931101593622),(1469,3579060201952221806617),(1470,1040449725517127830),(1471,12765709902292852490266),(1472,3579082731499056414746),(1474,1012672734756945604285275889698),(1475,9335174030106943537182),(1477,2066283061724846440470),(1478,3247018808627060531226),(1479,1085494518957400233),(1482,1116992773347090489),(1486,1085491219147604103),(1488,23689682970),(1489,130304611581991),(1490,1121520017039089872),(1492,1288077325875011610),(1493,1085481871889268902),(1494,1859771),(1496,1085494518957596841),(1497,5050916748232006472816148891484312),(1499,9150404801458388541468),(1501,127008761307271),(1502,1121530463808970968),(1504,12765561280205473407007),(1506,4464634540575601393744),(1508,1121530461929537689),(1509,11437373169657520209951),(1511,37782289463144991978414102),(1512,193528073035864),(1514,1121528814205984976),(1515,4464634536726975143992),(1518,571996609764109550677930729494),(1519,616566985867709923647262564412),(1520,292766414593581085),(1521,238050374803487),(1522,72846488431799447537066040),(1523,3579078226249758760989),(1531,626472924402985975673557475504),(1534,11811512359),(1535,873795096142897298),(1536,136904768463029),(1537,277331515939597768003812868140),(1538,86749319824808420141703193),(1539,8043465012764586795031),(1541,623997044324469246772938997942),(1543,103670001262959567227592760),(1544,282280555275775397087943393298),(1545,127008760471591),(1546,972895731106177177),(1547,16107913306),(1549,1085494518957662409),(1552,1085495067505336465),(1553,6973711533059362496566),(1554,1135039612752502985),(1555,127008761258150),(1560,1585335794821431325),(1562,1040450275608019079),(1564,3579082725447916797974),(1565,9298167939323516395550),(1566,13825998912),(1568,132506654687401),(1569,7505105637502890508614596360028190),(1570,4612172460518827057181),(1572,126453636219014),(1573,136901546647641),(1575,1121523315976560841),(1576,284752808613717738307371589654),(1580,1121523865061171353),(1581,1441220604597854264),(1582,1441220604597854256),(1588,9150666051479267647654),(1590,616566985867709923647262564411),(1593,1121530462130856089),(1594,1441220608355999797),(1595,869297544769175725),(1596,1044962122311327951),(1597,8486479672687237652682),(1598,9150287690829337698363),(1599,14020088512500852293692),(1600,157236001693727),(1602,297140974714950986839901093940),(1604,1135039612819472587),(1608,8523377664984039940300),(1610,15436611648),(1615,15436316700),(1618,29058392086),(1619,1585333595798167632),(1620,9187564043226314367183),(1622,66499000721098271890817174),(1623,37783174906860530037088278),(1624,1044962121035858055),(1627,1040449725315375251),(1628,284752808613717738307371589657),(1629,34760233285634986286137366),(1630,12618090910408166268950),(1631,12618090910408166268998),(1632,4243161012903637934102),(1633,4243161012903637934105),(1634,119861331747017),(1636,1139547609419415733),(1637,10469908508),(1638,252231819058208793),(1641,1121528813870399686),(1642,8265006121920630620221),(1644,9335137992516986142927),(1646,8043708259925788049435),(1653,113261912350774),(1654,13825916982),(1656,113260302065808),(1657,9297978754048064987190),(1660,15436824666),(1663,1441218405574451217),(1664,968382784086392978),(1665,873796744135131270),(1667,1049465169229775018),(1668,127005942538390),(1669,12214657078),(1670,16107618358),(1671,15436529718),(1672,13872514559911175979096),(1674,11585037204685372932122),(1676,8080619775119255486618),(1677,1040455773166624934),(1678,1441187618577784849),(1680,11437499272096421175334),(1681,12482895930),(1682,1085473625619234989),(1683,1044962121573064870),(1684,10552375365460568563734),(1685,15503999111),(1689,1121528814205788361),(1690,3209985700644520189978),(1691,1121528813870399654),(1693,1558357077675171922),(1694,1049465171377447046),(1695,9150449851754554531870),(1698,10552672619533146751100),(1699,7600896314770914394139),(1702,391843957598208031),(1703,96719895442927891903873054),(1705,9150666030035837517881),(1706,16644964472),(1707,837768498281513018),(1711,810742502202261534),(1712,864790096045736000),(1714,1135039612819210412),(1715,8892204436974610931858),(1716,1116998273120755879),(1717,8523413693231168536710),(1720,118209782366343),(1721,8523382168583667310797),(1722,13825949754),(1723,72844901917263758548598937),(1730,16106995791),(1734,75264155684704447117074579),(1735,11806479223652350386231),(1737,56826413423925238221193367),(1738,9335174030110903509197),(1739,65289927304997658451706002),(1740,1044962120163614886),(1741,4612095881731566403615),(1747,12483764393),(1752,15436333086),(1754,9335174027362191507637),(1756,64987511238522682488291475),(1757,136904701657257),(1759,4665501444231601647912746288169094),(1760,76473561164692741804105885),(1761,131954281111616),(1762,34760011924705551143452694),(1764,1040455773166624939),(1765,1117015863091470423),(1766,1117015867252736089),(1769,9187564043223428407462),(1770,136904701403248),(1771,1008923974476578905),(1774,11812520075),(1775,26297162157928486757777430),(1776,157234122448925),(1777,1135044011469701289),(1781,128106460790951),(1782,16107372568),(1783,127005875159091),(1784,684613670927802423),(1786,130304611582118),(1787,86869069742110),(1789,123708011003928),(1790,1085481871889186961),(1792,139104396050625),(1794,1040455772763971750),(1795,968375087236817043),(1796,63140865388219903370051416335550390344),(1797,10201391128),(1799,8486322015906839584791),(1800,75263897389755017530163344),(1804,292764215704543257),(1805,37783396492990288788676637),(1806,1121530463808970936),(1807,13892730910),(1808,828762948898177171),(1810,391858252256043039),(1814,1135039612819472525),(1815,71636972226331059042861204),(1817,8043492070650799120522),(1819,6899906537418346700947),(1820,37783211917454912755327005),(1823,1121528813870252205),(1825,9150666051479267631272),(1829,106115422945453),(1832,9150566931049000927325),(1833,132506722214096),(1834,9150404784419448447030),(1837,6899906541816393212058),(1838,10588822942266880737311),(1840,10403110942),(1842,127008761233591),(1846,1121528813870096557),(1847,12618009843414642122777),(1848,127005942538418),(1853,127006546411689),(1854,8080547705428643233947),(1855,113812474060946),(1858,1040449723772100767),(1859,3579082729849721643039),(1860,11437499272096421175318),(1861,1121521114201645228),(1863,98967590600810),(1865,927840490828922958),(1868,15436562490),(1869,9187564043226247192749),(1870,3210102802479893921814),(1872,11437373169657520111647),(1874,126456924553350),(1875,1884355),(1876,7896044219949998620695),(1877,10551803352778528759833),(1879,69520392784293677667336326),(1881,34759827313132582266462237),(1883,7932973744041330139274),(1888,34759827313132582266462234),(1889,15827824379233628250182),(1893,1855551770315939888),(1894,123315045737123898500644930),(1895,6863017558368784269427),(1898,9335137963375833579550),(1899,1135030811692597272),(1900,562982392370028573),(1902,37783175050993312446734358),(1907,10201194520),(1908,37782510941179011878084630),(1909,13825671192),(1910,1396207697397170198),(1911,15436791894),(1913,29319808829440772280672285),(1914,12618469225971206258775),(1917,132504104640691),(1919,7158165463545855164550),(1920,9187564043226247192752),(1921,16644882552),(1922,72846304009446391815987376),(1923,9298239962829606625341),(1924,12765664863547799822362),(1925,8855419025868774957083),(1927,8006706636454615506975),(1928,8043708243427744768027),(1929,14497112150),(1930,206716307021912),(1931,1121528813870317752),(1934,76167713706561583562072155),(1936,20771215915288153484462613428554760226),(1940,8560329705974331457736),(1943,75264524642109967228846280),(1945,113643491624268673533354039),(1946,6973711525362110013470),(1947,9335174030110903435433),(1951,1080962878159519856),(1953,1135039612819316912),(1954,1135026959979126877),(1956,409872651033993247),(1960,106113140604956),(1962,869262905857409130),(1963,436899197002965021),(1967,9150512885652569923662),(1968,9150566947541339070491),(1969,106394622638973023098249308),(1970,1139547609419407541),(1975,72846488427326089177825432),(1980,34759975017706603835285526),(1985,16643981425),(1989,1135039612752240809),(1990,8744738590020196720838),(1991,72845824349060080711811248),(1997,47152719137436005583945787),(2014,7158178974346951868550),(2017,127005942538416),(2020,16913318012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577892 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ac1628fc31aa5 0x6a439e857716ba 0x269442089991292 0x3c2c4b088fb1e0e) (w 0x1b4c2aa416190ce 0xf640b0856704ba 0x25404f80150a62 0x41a0b0c0710992)) (q (w 0x1a9c46082c5019e 0x15243e84085810a 0x3c1c04286610d82 0x3c2c4208961134a) (w 0x5842a880fd0a62 0x10404a82bd11f6 0x27c264886700e2 0x237a042c187002a))) (q (q (w 0x29ec398820704ea 0x23043ac86fd14da 0x25640d89610052 0x3c2c46082070eb9) (w 0xb5412f837a81fb 0x41c0f9873105b2 0xc6c0618b570dfa 0x94446f8645129e)) (q (w 0x266407e82a1040e 0x25447d83d91292 0x25fc03d80851036 0x219c0388f0b1082) (w 0x106020809f0992 0x1c613880e90139 0x2d2c042c9b10251 0x206c038894f1682)))) (q (q (q (w 0x219c04f8961028e 0x1c6020896f0992 0x258404ac5370981 0x181c0d3820e813b) (w 0x1d3c2f4879b0f62 0x26945bf84010936 0x30e426b84d30aa2 0x29b43c1809d0b06)) (q (w 0x2ea437e89b114f6 0x33c4b7896112fe 0x27c06c868f129e 0x219c03888c10082) (w 0xa0c1f7409d8992 0x1e0c34b85831546 0x1bfc4d883c31382 0x2ea45c689e11a6a))) (q (q (w 0x3bcc3bb40e9819e 0x1044b7809d0566 0x1c4460809f12c2 0x3f62648867129e) (w 0x23044bf8d5301d1 0xb4c07441299346 0xacc09480fd1036 0x25fc4a7809d1346)) (q (w 0x1324433809f12c2 0x1c4460804112de 0xa0c1e683ee813b 0x1a5c34c85831546) (w 0x1bfc4d889c10f06 0x3f60aa89e11716 0x2584020809512dd 0x2e842c14095813e))))) (q (q (q (q (w 0x1044b784c910ce 0x35c2654095812a 0x25426889bb0253 0x25604e848b0082) (w 0x304453d84010a41 0x5542b18c390dfa 0x269427184e70a6e 0x2fc06b85511036)) (q (w 0x25fc03d84d10996 0x25bc264886712c2 0x27424584b70082 0x2140aa4147813e) (w 0x13fc09440858182 0x2540a380851036 0x1c4460809d0916 0x1324433809f12c2))) (q (q (w 0x1b7a038c04112de 0x3641c7408581b2 0x27606c874e812b 0x1d420a3c0d9110d) (w 0x364386416181b2 0x83e06c86d6834f 0x16e210dc0d91909 0x364601425981b2)) (q (w 0x9d606c8ecc84bf 0xe32140c0d9088d 0x3642a242bd81b2 0xb5606c84ea85a3) (w 0x250a16cc0d91019 0x364105431b81b2 0xe06c80028417 0x3c82081c0d90205)))) (q (q (q (w 0x3642a6433f81b2 0x1fe06c807e86d3 0x1f206cc0650f21 0x54c2804379861a) (w 0xd86014836086ff 0x29c2031c57300c5 0x114415c438d8052 0xe3e0148c0a8573)) (q (w 0x2df2084c2a10211 0x2ea21e2c70911c2 0x3432200c0cf14ae 0x3592212ca8d019e) (w 0x2672223cddd1bd6 0x22fc47c88dd1b1e 0x254c5774453933e 0x126e0e68dd28917))) (q (q (w 0x8ce16782330d2d 0x12b62e881b50c91 0x317225fc1cd1bf9 0xaa41b644c1941a) (w 0xb3406084dc8553 0x15e43988d1489ab 0x2ea423984e38dfa 0x166c33b801b019e)) (q (w 0x139e12d82a11332 0x166c4a4867707b1 0x34d403e84d51036 0x135646f825b1612) (w 0x2e02275c703140d 0x98409085350c8e 0x1bb4390820f012a 0x20425080a70dd6)))))) (q (q (q (q (q (w 0x40407f83d10032 0x26c450340818506 0x1a6415780810de2 0x13ac3df872b15aa) (w 0x20627480c1199a 0x25649f82d31015 0x20ca053c20f0db5 0x171a07fc61f00d6)) (q (w 0x67c1c181a3044e 0x67e32e891e8243 0x67a107c3831cc9 0x32020cfc6170c3e) (w 0x27d2130c92713b2 0x3122141c5370f4a 0x304c34c41218242 0x296c39687b7089a))) (q (q (w 0x11841d284bd0ede 0xf4616980c50b36 0x128674486b51ae9 0x1edc34b86630ea9) (w 0x11841d984a1148e 0xf4400d86ad05a6 0x194a250c59b0052 0x198c6ba82e71c36)) (q (w 0xf643aa819302ea 0x127c0ce42e79522 0x29d417380651a36 0xee425080bf0182) (w 0x6c35682d30b36 0x482173c02907a2 0x4865b68d71002a 0xf463d984f11779)))) (q (q (q (w 0x12862e888431ac9 0x2b8c3d984f11e2d 0x2b8c14c83d089db 0x26c40aa429989da) (w 0x14063a38d0889db 0x148647585ab0621 0x8ac76782c50621 0x96c3e74523839a)) (q (w 0x2bfc50583968a57 0x27e45fe83188a77 0x1d9429fc72b0e66 0x22c412d893f11d6) (w 0xb140df82aa8a8b 0xca40f883770452 0x1cac3998aff0632 0x5e4419454d84b6))) (q (q (w 0x63e6bb818e8aab 0x159e47781231191 0x31fa070c0d701c1 0x53440845778a6e) (w 0x12dc2478f128af3 0x332c420448f8726 0x16661d883a28b23 0x16ae244812d0a5d)) (q (w 0xaaa2dac4d10e11 0x1c3c842ab858a 0x165e33c85968b73 0x17d616e808715cd) (w 0x181e08c879d062d 0x13fc62c87090271 0x2524103838e8c1b 0xbf427f87110c1a))))) (q (q (q (q (w 0x19162b9838e8c1b 0x5e41c78c77031d 0x20742b98183048e 0xbf409c87091292) (w 0x15f430684ff18b2 0x16c4af418f82da 0x183635786b5133e 0x454324c7650a99)) (q (w 0x20fc30688dd0c9b 0x15f44a4824702f2 0x5b44328029117e 0x5e4326883e8ca7) (w 0x219401488bf048e 0x186c49c464d82da 0x1aee2cd89990cee 0x1aec326860d11b9))) (q (q (w 0x3b647a8464d8afa 0x193632686528d77 0x122c35180451559 0xa4123820702f2) (w 0x19342a8864d031e 0xa0a0c7c98f155e 0x154402f899f0f8a 0x5b4432899907b2)) (q (w 0x91c78242838c9a 0x246c38484fd0896 0x5e41ba418f831e 0xa0c0c789391672) (w 0x21940ae895f0246 0x81c46e864d02da 0x2d247a8418f8c9a 0x63c4a680cf12be)))) (q (q (q (w 0x5b44328029117e 0x1bf4313856e8507 0x15be06789e91dd2 0x15bc313c20711b9) (w 0x1c443308999133e 0xbf435385a51e2e 0xa0c26884d9133a 0x5b44328029117e)) (q (w 0x15be4af818f129a 0x30e453686191c11 0x20fc45081170dfa 0xbf435381790cc2) (w 0x134c26c84d7133a 0xa0c4cf8f4509a2 0x2534067897b0d5e 0x219401488bf031e))) (q (q (w 0x15bc4c7895f02da 0x267417e86448507 0x5e441f8ef309b2 0x25342b782831292) (w 0x219401488bf031e 0x3d42141c95f02da 0x1abc7a28563022e 0x219401488bf019e)) (q (w 0x257c141847302da 0x3d42269c18f129a 0x134c46e84790a72 0x33c4af828308e6) (w 0xa445f818f129a 0x1ab40c7c16d10ca 0x134e12d8d4c8507 0x96c0b686bb10c9))))))) (q (q (q (q (q (q (w 0x267c01488bf11ba 0xf0c2c342838506 0x151c13a82d9097a 0xa0c35a818e8adf) (w 0x132a0c7c18f02ba 0x4e2073c48901ce 0x11f459d87a300ca 0x5f425641399b2e)) (q (w 0x16aa141c3d915da 0xa0c1d6855b085e 0x20fc09c8489098e 0x267c48d88651db2) (w 0x57446e825b0d5a 0x1ad43858029117e 0x375c40c84e9133a 0x4e6268857d031e))) (q (q (w 0x4e407380610f45 0x15f42688dd70e16 0x12b40ae40e7831e 0x186c4cc8aed0ae6) (w 0x19449c857d02e2 0x209c75784468273 0x186c4cc8573048e 0x246c6cb8487099a)) (q (w 0x4e407980651272 0x63c0068029000a 0x19d41ed815c8273 0x18844cc898f0ba2) (w 0x4e4141c9390c36 0xb9c37d413980ca 0x1ab40ae8ddd046e 0x36140028029048e)))) (q (q (q (w 0x39c0c78819117e 0xa44ce80651272 0x1e3a09cc139075b 0x15cc12382531d5e) (w 0x246c278861b1332 0x24e400680050052 0x161d6813900ca 0x141d680650505)) (q (w 0x10cc51384da800b 0x114156863f0e56 0x20741c786a3058a 0x3140148949048e) (w 0xeb61238b028273 0x21940df8a61140d 0x2534062806b0452 0xa445f818f1032))) (q (q (w 0xe9411381c687b7 0x8441bb82c518a2 0x1407383db03fe 0x63c40c894d018a) (w 0x22fc35a88dd04b6 0x3bb40e341ff8052 0x2d943c683a50e5a 0x9143f7844513e2)) (q (w 0x4e41d6899903fe 0x1ab435a88dd04b6 0x253406280e70506 0xa445f818f1032) (w 0x346209cc15d0b36 0x35cc1fa8489196e 0x25245dd83bd0f46 0x246c4cc861b1272))))) (q (q (q (q (w 0x4e40ae859b000a 0x11f421684c6800b 0x18ec31f86a10c26 0x32a41c786a3008a) (w 0x166c35a86ad0052 0x7fe0ae881d048e 0x306c129807508c9 0x7fc3478aed0a7a)) (q (w 0x246c0ae859b000a 0x8da002c1390afa 0x263c30c89990d5a 0x219209cc005031e) (w 0x1c140ffc06b140e 0x4e42e486990f82 0x20644ce82d315da 0x1401488bf031e))) (q (q (w 0x39c0ae82e701ce 0x63c40c8005133a 0x572002c029117e 0x108c54440e785ce) (w 0x113209cc71509b6 0xdd40df85830e4a 0x1abc03b816716a6 0x17241754211848e)) (q (w 0x8444cf8237048b 0x107c4af868f05a6 0x186c4cc813910ca 0x63c40c894d000a) (w 0x3e6a108c029117e 0x10cc2fd88dd02ce 0x3d5429e8a1500b6 0x4e44328211133a)))) (q (q (q (w 0x186c4c78999048e 0x257c2be841f0c42 0x63c40c894d000a 0x219209cc029117e) (w 0x1c14368821180d6 0x2a8c02d878d11ba 0x257c2be86251eaa 0x22fc0c78819000a)) (q (w 0x1b4431342538052 0x1e34382806b10ca 0x22fc35c8aa30106 0x257c0c788190052) (w 0x24e41298aaf000a 0x15641b44083929a 0x96c3b584411976 0x1abc46e8551125a))) (q (q (w 0x26645578083133e 0x144af897b04a6 0x63c40c894d018a 0x20e49c8029117e) (w 0x1cac744812301d1 0x219477984eb0102 0x225c04182d300d6 0x314002895f12f6)) (q (w 0x22fc0c78819129a 0x20e09c89390052 0x29dc2d681eb0731 0x188c12385730c82) (w 0x1fbc222831b1332 0x3d14299835b02fa 0x144af891b12f6 0x22fa09cc4331272)))))) (q (q (q (q (q (w 0x63c40c802903fe 0x160c0f5c78d0e0a 0x4e649c813903ff 0x24e409c81eb0b0d) (w 0x20fc29c81fe8273 0x144af89390272 0x26742e484488273 0x15441e9899f046e)) (q (w 0x4642c18a270a9a 0xa445f883f06ea 0x91c4af818f1032 0x107c576860d11ba) (w 0x4e430d89990106 0x1fba041c57d000a 0x59c432817d16ee 0x266430688dd0106))) (q (q (w 0x257c2be81390c36 0xafc3514083800a 0xd41e980a10c76 0x378c3068f550d6e) (w 0xa431282470ae6 0xf6401ac99d12be 0x63c6eb881909d2 0x15f4002808309a2)) (q (w 0x375c27480350806 0x20642be808309a2 0x1e8a002c005031e 0x132c2668489076a) (w 0x6403f403580ca 0x40415785870b06 0x26c437986e30f06 0x6627482d30dfe)))) (q (q (q (w 0x161c34f83330d31 0x291c513873b0f6e 0x1a3c1508e890e56 0x1447c862d1332) (w 0x1edc5b4869e80ff 0x20e34780050e76 0x34840ec85b30b9d 0x2743cb86af11ba)) (q (w 0x198c1e68407133e 0x1a5c34c86650b0e 0x1d0452389c1144e 0x18b44bd873b0e7e) (w 0x2e8a050c00511f2 0x2f4404141398456 0x20e3958a47144e 0x8ac69081bf02b5))) (q (q (w 0x23e431689990106 0x8640db82a1000a 0x3d1435a845282fb 0x28434f817d031f) (w 0x5f6002868f0542 0x2847478077031d 0x23e431689990d1e 0x5f60be82a1000a)) (q (w 0x7940ad8005031d 0xa8434f822b0c82 0x63e0d880050d1e 0x1abc09c8d2111b9) (w 0x1984331899f0daa 0x5f40c78433139e 0x18b44cc85310106 0xca434782a10d3e))))) (q (q (q (q (w 0x1447c80a1072e 0x28612d82b08107 0x23bc4b3849d12ad 0x32f44b24139906e) (w 0x63e2198be482fb 0x8020f5c3311495 0x2020ffc8ef0ace 0x48c2cf856b10e6)) (q (w 0x1f2410084930a36 0x234a10cc4730ed6 0x86610c88b509a6 0x1a62129c62f1545) (w 0x52404042839382 0x21cc46b8417109e 0x16c42e742bf9152 0x27412c87970c56))) (q (q (w 0x160c551846d0a6a 0x29543c183c30976 0x26c45bd89e11382 0x21344de81230dfe) (w 0xb7c45c88b51152 0x7fc428425985a6 0x22a419a820083ff 0xa415b88b5109a)) (q (w 0xa0c37f41ff83fe 0x8cc25d42838b92 0x8ce4e086e314aa 0xb7e4698edd11c9) (w 0xc6e239853708f1 0x3a22199c70302b1 0x22d446982cd0e52 0xcd60618cc311de)))) (q (q (q (w 0xd6e4268f791151 0x3cfa1dac00512d9 0xef674986570c36 0xf21edc9c912ad) (w 0x100e744803d86ce 0x8be11783e118b9 0x5f2211c1170ac5 0x29543c58a550466)) (q (w 0xacc26c8f8282fb 0x261c1b485628883 0x135c06784730246 0xde453485ff09b2) (w 0x1b9c2018c5c86d3 0x2821bcc7430e5a 0x33c7bc40a1819e 0x383c0678d0a8807))) (q (q (w 0x8f403c44459b62 0x22fc4f488dc80f3 0x27a4472444992be 0x20a2226c967118e) (w 0xb3c1a9445382f2 0xd4e45a883712ca 0x2b3c39d80bf09d9 0x2d641c832f016a)) (q (w 0xcbe454841711c5 0x3f606782cf01f9 0x4de29b813713d1 0x105e4d28617133d) (w 0x562232c61712d9 0x2f72236c43b13b2 0x39746404479874a 0x12762ed8682890f)))))))) (q (q (q (q (q (q (q (w 0x2bfa263cf15130d 0x23fc46289ab0662 0x136e05f8ace89af 0x22420d9c1b30d29) (w 0x37ba275c37f09b6 0x146440c864f01c6 0x11b421384e900fa 0x1bf43d4843b16ee)) (q (w 0x1d241d587010eb6 0x26c43c18437028e 0x14d44bd8533137a 0x187c2d681231672) (w 0x109e03a84be8757 0x2fc1c6c57f0719 0x109c3f78b770756 0x28cc59a85c7074a))) (q (q (w 0x23740e6841f0b36 0x38c1c643ab8c3e 0xc541628356871b 0x26f437e8731179e) (w 0x28cc7a28b3886af 0x132c2358f48884f 0x1f426884e507d2 0x20c05f80c70196)) (q (w 0xb3c2998b8b1a6a 0x25ec6768b3904b6 0x187c20f8a33112e 0x107c58c8c3d0246) (w 0x14ea041c3ab1a46 0x6cc08343ab8662 0x3b3c710810a8367 0x6ca085c1cd1ce2)))) (q (q (q (w 0x1b520d9cca50f82 0x14046b583290fe6 0x6cc05f88fd159e 0x17242e2810b058a) (w 0x2cd450c8c27126e 0x6ce0e68a9d0b36 0x48c19884db06ad 0x48c0d986b686af)) (q (w 0x187c20f804311ba 0x5ec40c43e98106 0x2b8429580ab0877 0x187c20f8b3519da) (w 0x20c1f48d230246 0x35d41ab87548107 0x109a1f4c0870aa2 0x1d52213c61f083e))) (q (q (w 0x33b457085511b36 0x107c1f48c3d1aea 0x107c30180830c3e 0xfa62da807c8107) (w 0x24fc4588d8f1281 0x3d7a236c8eb119e 0x14021c6c93f071a 0x18fc405852301c6)) (q (w 0x16344fa8433180a 0x24fc1c688cf02a6 0x23f225fc1cd1262 0x24dc25f8d6b0046) (w 0x3374475859b039a 0x33740d9808302a6 0x20c0a988eb119e 0x42c16286988047))))) (q (q (q (q (w 0x20ac52d856d0f6e 0x1f4170804b197e 0x309c1d289370b92 0x7347328a191a36) (w 0x166c46688e311aa 0x6ce1d98e648097 0x18fc05f85010a45 0xe9449b842d1d3a)) (q (w 0x166c0e68e650086 0x295477a8430897f 0x2dd437f83e70866 0x11cc09189f51e92) (w 0x1f423984be89b7 0x166c02581230366 0x2f9440f404b8046 0x42c162810f1512))) (q (q (w 0x346c49b83a500fa 0x166c0e68e650086 0x11443cc84d10576 0x29a011c0230096) (w 0x1cec18c81f503aa 0x1bfc4d887310dc6 0x31c4fa83110dfa 0x1482025cb8b0196)) (q (w 0x233c66e85450456 0x34a2053c08302a6 0x13f4401410b82f6 0x2f7478280c10896) (w 0x1c241d98a8109a2 0x6ce45488e3119a 0x10cc2e48b0706dd 0x8cc13784930e7e)))) (q (q (q (w 0x33c47188d505c2 0x42c40141d580fa 0x134411983350dfe 0x33c0ea84510f32) (w 0x27b40d9807d08e6 0x29c46488e31152 0x207a085c59b0046 0x249c4f084fd0182)) (q (w 0x14fa0d9c4d112e6 0x13f44088805132a 0x2fc4f041d589a2 0x14ac0ea8a751222) (w 0x10cc228844b0366 0x13441358f0504b6 0x6ce2cd87091502 0x27a412d80cf09c5))) (q (q (w 0x11cc09188c5133a 0x96c16787e283ab 0x22da0faca6909b2 0x54c0fa840309b6) (w 0x136420141f58246 0x7d445588f104df 0x100c13541d583aa 0x754228879909a2)) (q (w 0x42c09181b300fa 0x8e35b8023014e 0x29e0918ad309ad 0x27ea085c19d1a35) (w 0x13645c641b38efa 0x7564ce88bf12da 0x25020fac0230aa1 0x24c215dc8eb06ae)))))) (q (q (q (q (q (w 0x6a4419814502f6 0x1dd45368939043a 0x1cec39e880b0e5e 0xaec458846d0ae2) (w 0x233c66e89410662 0x7d4041815311d6 0x1a40328874828b 0xaee011814504a2)) (q (w 0x299c6ee82710341 0x32941b780bf0456 0x2a8a18cc1cd0e86 0x2eaa19ac8d505c2) (w 0x3aa4228846d8ad2 0xcd454f8d5705c6 0xb146d383190f1a 0x54c0e68069016e))) (q (q (w 0x51446482bb11ca 0x68a15dc02303ea 0x9440348e6500ca 0x8c0a282518766) (w 0x69c0d2879485c7 0x14cc29a844307de 0x1a5c34c8583194e 0x262c4d580fb12ea)) (q (w 0x69e05f8500834b 0x114454f846d114e 0x1fdc3c687c1034a 0xb146d383570632) (w 0x73403480b7010e 0x1f431285ad00be 0x7d40a282bb05c6 0xe2410741a58046)))) (q (q (q (w 0x18f20d2c1a5041f 0x172430983a70822 0x1a6427984fd0456 0x1d0c4e0880306de) (w 0x102c3c687870102 0x21cc46b84d11546 0x2d0c2088be48577 0xaec46a84510ea6)) (q (w 0x238c47288a913da 0x2f0215dc4d11192 0x29ec06b80e11e3a 0x27d423586fd16fa) (w 0xfdc1f380691e92 0x1c246488a3b049e 0x27845e7897481c3 0x11fc5738b7d017e))) (q (q (w 0x10cc225861309fa 0x48c38484d101c2 0x2b9c1158310849f 0x93c22884f91e0a) (w 0x30e2127c1230e12 0x14dc23584331446 0x134447884b901c2 0x38648081230e12)) (q (w 0x2b9c64482830da1 0x114427c8b430af2 0x22ac47f80e10afa 0x66426882bb049e) (w 0x7d401187090766 0x1b72070c1a5028a 0xdbc5e58f3303ba 0x1d0c39689c10682))))) (q (q (q (q (w 0x1e1c2b2811d0cde 0x14dc0748bd70f1a 0x1f446a82e1066a 0x3a6471887311ae) (w 0x2c3c20884d117c9 0x11440d98b4313f6 0xdfc0dd8106823b 0x28d452d80508333)) (q (w 0xe940cc817b1006 0x33c0748451023a 0x238c47288a913da 0x5140fa80231192) (w 0x231a074c1a500fa 0x262c07d897501fa 0x366c5bf89b881fb 0x29ec5e0845b01fa))) (q (q (w 0x10c41f389f50dfa 0x3f44d541b38246 0x116c07889e881fb 0x1e120eec123118a) (w 0x22dc29b8aa30352 0x2f3a127c12314d2 0x77412782cf019e 0xe940ea80fd0662)) (q (w 0x23c20d9c1230366 0x22ac48088ff026e 0x3b5c0cc41378366 0x26c416780cf146a) (w 0x6664d5844d118e 0x20a42a08af303ed 0x6ce19888bf056e 0x2e540d4817b1ca1)))) (q (q (q (w 0x1bf45e78ae1059e 0xcc40d989e9019e 0x27ea0ccc1230332 0x144c028839d074a) (w 0x20b40bd8611100a 0x29ec5368a55043a 0x27a437e86ff0e62 0x22ac48088ff11f2)) (q (w 0x7d409b8c250332 0x38407481a500fa 0x22fa09bc023028a 0x3ba44dc4199849e) (w 0xcc40cc80cf179e 0x278207ec12301fa 0x23fc47880cf09b2 0x10cc22880fd1156))) (q (q (w 0x1f40748123026e 0x5140fa802301c2 0x2bec6cd4023834a 0x23a446688af1256) (w 0x8e0fa81a50046 0x3861d9859b1cc9 0xb14132821708d9 0x222c11e86670026)) (q (w 0x399421680651756 0x734034859b171e 0x8c49788ef01c2 0x1a4a070c5510106) (w 0x8ac2e48c5d1386 0x3a6331863f0c72 0x270462e8b670d25 0x1afc3e887cd0e86))))))) (q (q (q (q (q (q (w 0x198c19880e90bf6 0x32423d81c081d3 0x51c0ac874d0ec2 0x50421f84430a86) (w 0x25644ab85ff194e 0x301c23640fd92ca 0x1f407e845102f6 0x1cec4d884eb04a2)) (q (w 0xc641b5876f0f1a 0x2dc03487e9058a 0x24342d6805f039a 0x1adc46989670662) (w 0x23bc04180e1125e 0x134423840e18046 0x3f63848d1b18f2 0x3ccc65383cd06e1))) (q (q (w 0xb3c44489570bfe 0x28d4407413792ca 0xcb409b845102f6 0x1cec3db839706de) (w 0x2f2c3958a47144e 0x166c07e807d06a6 0x20c49786250b5a 0x96c4778965059e)) (q (w 0x8c46980e1116a 0x89431e41378aa2 0x10cc6488a3b0822 0x255c2e485871a4e) (w 0xecc268811d0d32 0x149403e41458e12 0x1d044e08a27028a 0x259c1988d8f0e7e)))) (q (q (q (w 0x38445a82cf026e 0x24bc46988ef12ca 0x164a011c0830046 0x8c1ec40838b36) (w 0x134438482e081c3 0x51601185e0826f 0x1f20ccc1230621 0x69626884d90e12)) (q (w 0x8c04141b38c5a 0x23046a984d48107 0x23520e0c0830046 0x4dc47189ed0c5a) (w 0x1b945f187ae83ab 0xb2c18841f584b6 0xaa4196832b03ea 0x7d609185ad046a))) (q (q (w 0x100c102855906d1 0x96c4b9807d08e6 0x3e0c0e041f7918a 0x1f453484da840b) (w 0xb3c4dc826b0e12 0xfa4316426583aa 0x1f743f581b90507 0xaec11a83108577)) (q (w 0x17c0ea812304ca 0x20c07081c1040a 0x6e4167828283ab 0x25944b08957116a) (w 0x20c070802303aa 0x261c30b81f483ab 0x81646288e31146 0x2b9c132c5811715))))) (q (q (q (q (w 0x1ae410287f5030a 0x2314053812304b6 0xb3c68640a791c6 0x992053c0a7030b) (w 0x1c2413584f904b6 0x20a411a8be0840b 0x1f476082b70fba 0x17c09180a7040a)) (q (w 0x38401181c1028a 0x8c60b81d50106 0x1bf434882028107 0x1f420189e91a6a) (w 0x8c0418526814f 0x70633887088107 0x17841ab8551082d 0x8c60b80830046))) (q (q (w 0x80e37082d883ab 0x3620dcc1b908c9 0x1c603880d980d2 0x48c07080830046) (w 0x17c5104083828a 0x48c0c283110c2e 0x8c0a280831f06 0x8c60b81d501c2)) (q (w 0x1612011c0230a4e 0xc4a041c4350a8e 0x26c4397815904ae 0x1582070c36b0e76) (w 0x139419e833f0e0e 0xa040ac4145939e 0x1ccc36d8703030b 0x8c4116803d058e)))) (q (q (q (w 0x167c042827483ab 0x46c0cb80cb09ca 0x292c1268ac1023e 0x46e1d58a0f195e) (w 0x1f20cbc3310cc6 0x81649f84d9071a 0x13640f78565118d 0x8c60678cae83df)) (q (w 0x33c119424d92ea 0x2edc11888468467 0x8fc41642319052 0x15f428b85571426) (w 0x996356802284af 0x79a140c4c50afd 0x4542a58acf0416 0x83412f41e78662))) (q (q (w 0x1afc04184370a86 0x29b45138c5d18fe 0x1f043dc87bf0e86 0x1f2041c6630662) (w 0x1364684881901c6 0x1a5434982c505ba 0x28642e4861f0106 0x2daa041c6630b36)) (q (w 0xb143dc8e7104aa 0x24e410281eb0d26 0x1d5419886630106 0x28640e686ad0b92) (w 0x18946ba8b350b36 0x65c3aa408387b2 0x33b412d82cf0d5a 0x2cd45198d750106)))))) (q (q (q (q (q (w 0x672041cc3d0046 0x7440328d1b08b2 0x9ac16780fc832f 0x33fc19f42058e12) (w 0x2f5c3e084430e86 0xb143498bc51496 0x172447286670cc6 0x28640e686ad0fbe)) (q (w 0x235409b887500be 0x19446b887311c6 0x162a105c59b03a2 0x4b42ad852f01be) (w 0xebc4d581e7108a 0x39940e686ad0baa 0x261c45189730f42 0x1f410581d100ca))) (q (q (w 0x37e2cd820f032e 0x7340f3c6671dfd 0x74403282c5041b 0x162a12fc59b041e) (w 0x351405f812d0ab6 0x16bc3e08705194a 0x17541d785c91472 0x399450c81cd0d5a)) (q (w 0x83c0cb81d100ca 0x97c0f5859b02a6 0x65c03e84d90416 0x97e06f859b041e) (w 0x198c56585eb01c1 0x17244ba82c50662 0x25b450c86ad041a 0x1f410580df04be)))) (q (q (q (w 0x744032820f032e 0x32bc4d540df8b36 0x2fc06b86ad15ce 0x346c1dc819d093e) (w 0x386462892700ca 0x80a0cbc3e106d9 0x161436184090c02 0x1fd2101c7d10f1a)) (q (w 0x160a105c22d00be 0x29543c1856f0406 0x56437f89b10e0a 0x228c4c3820b0dc2) (w 0x26ac19880cf133a 0x65c46282c70596 0x32bc4d58331118a 0x1f406786ad1356))) (q (q (w 0x238c4b988c501c2 0x8c04180df0b36 0x13f43288bdc81c3 0x35cc46687090766) (w 0x3a845c2856e8417 0xdbc105807d019e 0x303c3a1872d144e 0x1eec3e087bf0866)) (q (w 0x198c5258697139e 0x22a44f686ad11ca 0x235c43988d5026e 0x8c04180df0b36) (w 0x33c03f425f81c2 0x1fe4b688bf09b2 0x2f143c383c703bd 0x3a42198ca716ca))))) (q (q (q (q (w 0x77e26c86630c4a 0xdc141c2431369 0x4440bb80e9089e 0x21c405481df017e) (w 0x7bc13580650b5a 0x231c70d88290662 0x26e41678bbb09b2 0x81403e82c5172a)) (q (w 0x38401180df04be 0x77e132859b0106 0x13640f584d3118d 0x7bc12688b683df) (w 0x81403e826503be 0x37c2cd80e104be 0x1e42070c0230106 0x1fc049c6170126))) (q (q (w 0x1f45dd8d55059e 0x384686874b0bc2 0x20c032859b01be 0xf3c573407f8046) (w 0x23fc03280fd093e 0xb2416840df9156 0x1e0c57f8141066e 0x1bf44d883c30e62)) (q (w 0x3acc5bc8b8d13c2 0x38606784d9022a 0x87c297842b0c7d 0xe8c02a8483047a) (w 0x9d40a883c102ee 0xce41648e870a62 0x136447480650652 0x38441680a9025a)))) (q (q (q (w 0x3202054c87711e6 0x198c12d8b6b0dfa 0x14bc1d280d08283 0xe741fa855f074e) (w 0x3440548ae681a3 0x23fc070882d025a 0x23a4455887711e6 0x240433181410ef6)) (q (w 0x37c03e84d90d5a 0x22ac12d8bbb10f2 0x20c032859b0086 0x23e447f88c90046) (w 0x23e46e1807f11e2 0x10e011815d00fe 0x28a03fc725055d 0x163c78984cb08fa))) (q (q (w 0x20e25b84f901c6 0x20c0a685f502d5 0x172433e83310cc6 0x2a7461387551ad6) (w 0x73435682791432 0x8c1ec8b351aea 0x57461e859b0086 0x69c23640838046)) (q (w 0x834162810f0616 0x2e3c0e88065039a 0x309433e8b0f0b36 0x1144011820f04ca) (w 0x164c04380830086 0x20e011815d0b36 0x1cf408a8b6b107d 0x96c1cb853b0cc6))))))))) (q (q (q (q (q (q (q (q (w 0x2cd46ba8ced0eaa 0x2a604182650376 0x1ab46ba8caf0ea9 0xadc0bd8ae70b02) (w 0x20c02180230152 0x2a661e802302ba 0x1f411986ff1901 0x166c47189ed0416)) (q (w 0x2c3c13584d108a2 0x8c1328c250cfa 0x10c054841f0cba 0x160457e40e18106) (w 0x4545c640e395ce 0x1f42188231074a 0x38c28184f907ea 0x96c26884510376))) (q (q (w 0x19f4587826b01c2 0x19740118265184a 0x20c02180a9083e 0x26ac442882081c7) (w 0x16041568caf148e 0x96c071817b15ce 0x2c3c268826b01c2 0x114432e8c250cfa)) (q (w 0x2a420f80430046 0x3432070c08304ca 0x1782071c0e10106 0xb3c7c1414181c2) (w 0x32bc20b414d9aa6 0x38c0678141029a 0x166c070874b00fa 0x38613280a90106)))) (q (q (q (w 0x41c2f081150b21 0x3840ae40e38376 0x11e462840e18046 0x2c3c0bd84d115ce) (w 0x20b46e180cf0b36 0x1f40678257047e 0x24045dd887901be 0x10c2cd825b04ca)) (q (w 0x232401180a900ca 0x38445588f911fe 0x8e011815d0106 0x8c74c404395da) (w 0x2a60118f028107 0x2a400ec0690039 0x51a06fc0430046 0x37c68740e18e26))) (q (q (w 0x1e8a06fc02300b2 0x41e03280690b2a 0x246c59283a90746 0x506091852b1032) (w 0x246c083842f0d8d 0x48c29588190282 0x25dc449804a820f 0x96c16781070c3a)) (q (w 0x48c29d832d0656 0x33e4137807d19f2 0x37c02180230152 0x1ab401180590106) (w 0x8c7e480231292 0x7600e8aec8097 0x343c12d82cf0235 0xcc40548663003a))))) (q (q (q (q (w 0x1640118e990096 0x382c5a7401d8046 0x37e3568cf88097 0x11446028b4b0246) (w 0x9745768b0f09a2 0x1854281807d11b2 0x1144587865d0062 0x2bb474c825d083e)) (q (w 0x3f24054801d0046 0xc601189490046 0x41e2fd860506d5 0x327a074c71b01d1) (w 0xe841cc85571bc2 0x1d0c3828c5d0456 0x14c45018c7f0fa2 0x2bb4228855301d2))) (q (q (w 0x8c0548e990662 0x252401886b9003a 0xf2c704401d8046 0x3252018c5850b06) (w 0x154400ec023003a 0x168c2d086be8153 0x8c0548fc881d3 0x3a409d8c5c8153)) (q (w 0x29b439d8315062e 0xb3c16b807b0e62 0x312437e89b105b6 0x19403489f51b36) (w 0x10c7818cf90246 0x20c0548331003a 0x325400e815d0046 0x17742c4401d8046)))) (q (q (q (w 0x19ec17b86a48087 0x20e2cd8a1880f7 0x3b3c6fa869d1b81 0x175c0e680b50a46) (w 0x2a62ec86c911aa 0x18fa05ac2e51c0d 0x215c265411b808a 0x4ee3d983d109e2)) (q (w 0x19aa0a0c4fb0e6d 0x182c339416b85de 0x6d418082f7142a 0x17441358f371e2e) (w 0x19840838a14834f 0x2ef40da8331058a 0x41e13588c71e2e 0x29d42e584ff01e5))) (q (q (w 0x29ba0e8c00b002a 0x185c44b41df8cc2 0x82e0c08d4683df 0x83e49c821d1065) (w 0x132c266847d0b31 0x8c60bc8d46843f 0x2f22085c1a30215 0x114c37c42338cf2)) (q (w 0xa40ac8de1049b 0x3954463425782a6 0x19042e486930d5a 0x27043c185870866) (w 0x91c12b86ff1362 0xa453488c51a1a 0x27438b42578afa 0x11bc1e1801f080e)))))) (q (q (q (q (q (w 0x131c25e85870b06 0x1f2c53b409d939a 0x1f404e8441048e 0x2840eb81bf0afa) (w 0x27043718a550f06 0x353437f89b1058a 0x1f406785ad1902 0x107212bc25704b6)) (q (w 0x9ac6868cd9184a 0x97601488b7115e 0x16e212fcdf11339 0x61c587825f0c2e) (w 0xebc25e867d09a2 0x71c1d28383076e 0x1b8c52a80a1037e 0x1946408d4d0dfe))) (q (q (w 0x1f412e825b019e 0x71e0ae8257069a 0x172415886470d25 0x10cc5d58641037e) (w 0x27043718783194e 0x32044e686ff1362 0x22a412bc4d9019e 0x9762f082470052)) (q (w 0x61c2e481bf1119 0x235422887451756 0x22a42f0824704ba 0x238c0ae807d0052) (w 0x29d408541c7838e 0x2392085c065093e 0xac412d88e31a22 0x2fc19987bf0e56)))) (q (q (q (w 0x17241dc86ad0216 0x166c68d8c79037e 0x71c384826b09a2 0x2cd2085c15d0052) (w 0xa4676824704ae 0x61c50b41c787b2 0x71c1a68d4d05a6 0x33c12386b1022a)) (q (w 0xf646ba8ced04b6 0x71e0858029166a 0x1e0c05081d70139 0x26c44e086e314aa) (w 0x33c6408b5b0dfe 0x82c295409d84b6 0x71e0e3807c83af 0x87a105c10b07b1))) (q (q (w 0x386c2aa425789fa 0x30440586ad1282 0x97601488b1127e 0xb9c35882311015) (w 0x54c0ae825d048e 0x24fc01488b10416 0xe404242318216 0xffc24481611106)) (q (w 0x32c12b8c350996 0x241449980bf018e 0x351c35840399102 0x138401c824702f2) (w 0x8c42688f5f09ca 0x71c01488b1127e 0x82c0a9810b02ba 0x21630f80048073))))) (q (q (q (q (w 0x42c0428039119d 0x61c0eb85788073 0xa4458893f1262 0x54c0ae81c70072) (w 0x8fc2e640858216 0x1d5412d81870b02 0x187c3568ced069a 0x57401c8029010a)) (q (w 0xe60858d750216 0x3de4042cbe70499 0xa453488b508e6 0x268a063c57d02a6) (w 0x7da085c96104de 0x185c04e85ff09b2 0xa403e80c70216 0x1d2a04ec41f0afa))) (q (q (w 0xe42d6809d0b36 0x2aec5a3409d8bc2 0x1182063c57d1122 0x48c4078a89074a) (w 0x1c2085c0cf1ec2 0x1409180718c2e 0x178404e8039182e 0xd6c2398084813b)) (q (w 0xa44548a69116a 0x21603e857d02a6 0x5e440782d30431 0x3d841bf812309b2) (w 0x33c01482470d62 0x1f401c809d010a 0x234c09b8cc082c3 0x1f404280cf02c2)))) (q (q (q (w 0xdda042c57d0072 0x1e341aa872d0556 0x1adc03b8587037a 0x79478281bf0866) (w 0x166c63c8a811a36 0xa4384826b09a2 0x184c026851482c3 0x2ae45be8a750946)) (q (w 0x96c0b0404d8e12 0x1c24135809d0072 0x2020b0c029010a 0x20ac0bc880305a6) (w 0x91c02680bf1692 0x235c43988e311a6 0x1c24268826b02c2 0x15f401c8029010a))) (q (q (w 0xb040aa4081813a 0x1e34414870502f2 0x231c1278aa30676 0x22d45668551000a) (w 0x54c014826b14d2 0x216040857d0072 0xe942198f8f0861 0x5560678b8d13c2)) (q (w 0x16ec1bb830916a5 0x554091810b12b6 0xa40638179046e 0x91c4da80cf0072) (w 0x31e04e80810aa2 0x3ec0ee817918f9 0x31c2ff84d91b96 0xa40428551000a))))))) (q (q (q (q (q (q (w 0x1f4040857d0072 0x200c12c82be810b 0x4dc19780cf02f2 0x21447188d31152) (w 0xe40a9802900fa 0x3c12040c0810afa 0x91c02680bf0426 0x274040870909a2)) (q (w 0x33b2040c57d0072 0x2041ec40858052 0x31e1aa82f2813b 0x14ac0f281bd1016) (w 0x187c03b8e0102b6 0x2cd400286b70246 0x20404282470c06 0x2046ba809d0072))) (q (q (w 0x202c04a8244813b 0x1d7c41940fb846e 0x187c29b80fb02f2 0x35d400287550246) (w 0x15441ec8603166a 0xe4040809d010a 0x7fc0c38800800b 0x231445b870900fa)) (q (w 0x206014836504d6 0x48c3a5825b014d 0x305c2cd85e11aaa 0x54c01c80050102) (w 0xdfc0c083da813b 0x3c12053c0cf0d62 0x15e207dc95708a2 0x2fc060804d050e)))) (q (q (q (w 0xecc07d81230d62 0x1404080a700fa 0x27412381530072 0x804782807c8103) (w 0x61c0c0880306fe 0x238c46988d508a2 0xe404e82470102 0x141a64081800a)) (q (w 0x29e02f87ee813b 0x54c2c88359043a 0x29ec3988c17083e 0x42e37e80fb94da) (w 0x305c20b89e90302 0x34342a8807d013a 0x4de04080290072 0x1644072810b1d55))) (q (q (w 0xd3420b818109f2 0x154420f81370e12 0xa401c80051a1a 0x2d0a040c5e10102) (w 0x2eac31f85bd1f1a 0x91c1a684510e8a 0x20600280390102 0x20404240e587b2)) (q (w 0x91c06986b0810b 0x27404286030246 0x35d407280810072 0x1cc410740858102) (w 0x1fba04eca6d14f6 0xcec0c483170f3a 0x29b404e861f107e 0x26f437e86f70e62))))) (q (q (q (q (w 0x1d540c0855d01a6 0x35d467681230aa2 0xf64312834d0c06 0xe40028081010a) (w 0x2eec04940058052 0xe6032859b076a 0x16440c38581047d 0x343420b825b0302)) (q (w 0xa401c86ad0bc2 0x6fc027403987b2 0x1b8c79f82b11992 0x1ac437f82c50472) (w 0x206c06086d109ba 0x36ec30b825b09ce 0x178468686b70246 0xe460b859b076a))) (q (q (w 0x171a040c0050052 0x8e41d28cc9037a 0x1ac420084d1058a 0x33c23984031a6a) (w 0x1adc12d8dbb0246 0xa460b859b1a1a 0x20439c807d0072 0xe61ec85e1000a)) (q (w 0x1aca040c59b0759 0x20401c408595c6 0x1d41764093800a 0xd7c1dc84f1043e) (w 0x19d417e859b0f66 0x54c01487e5048e 0x1401c8ae30ae6 0xe42b986b70126)))) (q (q (q (w 0x1c41da4039800a 0x3ea049c12300e3 0x27a437e80930302 0x34342f0815d182e) (w 0xe42a884170052 0x1f439c80708127 0x305c2f081230126 0xf6401c800502ba)) (q (w 0x16a40df848680e3 0x285421986f91bea 0x57416282fd1e02 0x1f43f282470cea) (w 0xe40a98029010a 0x24e00280710ae6 0x1be443f8ee90699 0x10cc6ba87550c06))) (q (q (w 0x57417e82fb07a6 0x24c3f282470cea 0x1401c80710ae6 0x2524002c1530052) (w 0x192c24c84768073 0xe3c78140718c9e 0x5645ad8019058a 0x304002889312ee)) (q (w 0x33e408f825b0d5a 0x327c0bc88170246 0xed430e8005022a 0xe412386490072) (w 0x6600280291a1e 0x1f5c245861303a5 0x205c2a8806902f2 0x2fc06780c100fa)))))) (q (q (q (q (q (w 0x1448b82470052 0x1904022802e8127 0x5742d384330c7e 0x187457680930aa2) (w 0xed400281530052 0x343c00c8039048e 0x16200cc0050052 0x3a6200cc019000a)) (q (w 0x1d1200cc019000a 0xa41238bab07d6 0x6600c8451000a 0xbe497809d1281) (w 0x1457680190071 0x3d7c04a81da800b 0x12240944019927e 0xbe01788ce8073))) (q (q (w 0x24e2688709136d 0x1e4204ec0051519 0x1ac04e40d39776 0x146d8409d87b2) (w 0x42e576806b01cb 0x3f403e83d715c9 0x2d4c2a881bf0b36 0x1fec1698a91048e)) (q (w 0x3b54427810b02f2 0x3f604e8077000a 0x7140de80c70319 0x2a441238b5300be) (w 0x1dc085800501fa 0x24c6e640c7813a 0xa1428485868127 0x3484395872d144e)))) (q (q (q (w 0xb140358d751ebe 0x7140de835514ee 0x187c1238b53037e 0xed4063816d0aa2) (w 0x2742b980770216 0x29b41ac885a818f 0x1e140ae86e70eea 0x30c470d878d0f06)) (q (w 0x3f6435841f1046 0x172417580e710b5 0x5e43fd823705a6 0x21b443581a501fa) (w 0x1f64427810b018e 0x39e002809d00be 0x2c5405881bf00fd 0x10cc16282fd1bea))) (q (q (w 0x1f9450a815d00fa 0x39c04080850cea 0x27408580c7048e 0x1ac03fc0051522) (w 0x2cd404a86e88163 0x2563aa8f5f046e 0x285421e85fb1889 0x35d43aa8833012a)) (q (w 0x59c30f82470162 0x31c03f816d02e2 0x85404e83b50216 0x5d442a407f813a) (w 0x163c2ed8a02812b 0x2c622883f90d1a 0xca063c17501c9 0x1fc45f40338346))))) (q (q (q (q (w 0x107c51240e58052 0x1fc00280e7909a 0x33ac07240fd8052 0x1fe014807f01fa) (w 0x174443f88690cad 0x10442ef885881cb 0x1fec5a18b0f15ca 0x61c0df8deb005a)) (q (w 0x19045d585c90ba6 0x2a4422882470c7e 0x1fc00280291b62 0x5d4002886b013a) (w 0x5d4548402d80fe 0x15cc7c580e50102 0x1404e802d018e 0x1fc002809500fe))) (q (q (w 0xa4002807f0bc6 0x13640c78ca6800b 0x168c2ce864a805b 0x2060bd87fa80ff) (w 0x256478831b11dd 0x2764f48a370629 0x25642880cf0129 0x289c39d87c70689)) (q (w 0x1daa063c7330e5e 0x6c268860f0df2 0x62c24e830081cb 0xb340628cae81fb) (w 0xdac5268bca8217 0x4a6067823e822b 0x163a09bca51055d 0xe0442e41538b8a)))) (q (q (q (w 0x11cc7124155800a 0x59e0bb84ac82c3 0x195a0b6c53718d9 0x183c78b82ff05ee) (w 0x209c265417195c6 0x312206ec4ff01ba 0x13fc01c41758912 0x2064147883e8073)) (q (w 0x1400e8ad682ef 0x63600285268303 0x1401184c91519 0x38646f640239292) (w 0xf6433b806b151a 0x7d4053418f8b36 0xf6435c86ad182e 0x17840118a8d0d1e))) (q (q (w 0x225c4bd8949031a 0x139c5a040a78c2e 0x1ab460b8b090806 0x6c1ec8a8d014e) (w 0x6342f0825b031e 0x71e26482a11292 0xf64053800701b1 0x1e1ec806b038e)) (q (w 0x1e340cb856f094d 0x25b41bc822f0ede 0xb1c0f7861712f6 0x29e12d8331022a) (w 0x34e032809f01a5 0x34c30b843b014d 0x4a404e8591182e 0x63c1ee801b084a)))))))) (q (q (q (q (q (w 0x25242cd82a1151a 0x96c003841707b2 0x1ac00285270bc2 0x29e2a8800787b2) (w 0x11920c7c4ff0e11 0x305a0cbcf830366 0x268c0d2815d04a6 0x5340cb89a512de)) (q (w 0x178400382a1031a 0xf644a48005014e 0x65e0538416829b 0xb340608bcf182d) (w 0x1ac40c815d10ca 0x3b2a0d9c3d9031e 0x11247a289b10c52 0x57430b83310542))) (q (q (w 0x185c0d9801b014e 0x5340c68949032e 0x84415080070bc2 0x3620d9c3d90c2e) (w 0x3c204fc3d9013e 0x305c58489e90a6e 0xa840c7801b013e 0x65c1988949029a)) (q (w 0x26641ec818d0bc2 0x5742e1409f8366 0x1c04f80f19036 0x27e0d98197031a) (w 0x6cc04f806b10cd 0x23ba04fc4f507b2 0x67c48d414d82ba 0x3ec33e86ca832f)))) (q (q (q (w 0x2de416286fd0466 0x142c0bd859101c6 0xf640108417000a 0x305a071c1971292) (w 0x20641668bcf02ba 0x105c07884170c2e 0x1ce400d842501c6 0x2a34150894907b2)) (q (w 0x27c0c680a70046 0x2ba2011c0070bc2 0x4640bb873d0076 0x206c39e828e8077) (w 0x5bc01d86170352 0x305c2c881190a82 0x105c0ae81690662 0x6342f0802307be))) (q (q (w 0x1e04f8007014e 0x1400e882510a1 0x213c0358d748047 0x1c1a01dc005003a) (w 0xdbc34c83c3065a 0x1edc4e385870626 0x1db451387310e76 0x1cac3938a470be6)) (q (w 0x357c076839b04fa 0x18940ad8bb1037e 0x34fc12d800700ee 0x694432861d1092) (w 0x8c2cd82050036 0x216c150803b10d6 0x745488db10d5a 0x18244fd409f800a))))) (q (q (w 0x161c01683a50866 0x1d0452d8a27138e 0x27c115836f0e76 0x8140d2801b0d5a) (w 0x34fc4358a911b62 0x1400e82a110ba 0xec2cd80070046 0x14ea053c5ef013f)) (w 0x2ac30f86ef1e22 0x1435681630157 0xe3859e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,143617366974359995321851920390),(2,1581242),(3,16107651127),(4,626472924402976964624937893966),(7,98967590600843),(9,98967590600851),(11,657604719695413264),(12,5111781304273764407617087435554871),(13,14362787926),(14,136352328269855),(16,1121523315909451977),(17,16644522048),(18,1121520014421336178),(19,1040455773099507895),(20,1581239),(22,871582634144947686614732644408),(23,126039814835736222025089102),(24,63145469517484062153582066820149117012),(25,74962256293700565766062214),(26,8080646800015688384618),(28,1121516718168154259),(29,16644522042),(30,6368961373795884011951493940174897),(32,131956496031856),(33,9187564043225643221106),(34,1941675),(35,111611974123661),(37,1035951619554115608),(38,614091105789585084339478462614),(39,1139547611030298790),(40,12618117929805699014681),(41,66497856833785376934101137),(44,15436873824),(45,8892339555959957332059),(49,76473745654659724246352066),(55,75264524646616315165335725),(56,916177787546131378791088799762),(59,139104395567159),(60,1085493966584332461),(61,1121523862712033394),(62,14362820694),(63,203417369485362),(64,1013396788113293336),(65,127558852468851),(66,1121528813870309583),(67,15503646784),(68,16980508762),(73,9150593980686123450457),(74,37222805922687972773123801819881365559),(75,2398342469450127876118),(78,309512516093767536779031101471),(79,76473708684594436954284087),(80,93695994163116321102151711),(81,1085491219483205826),(82,72846488431799449416114232),(83,76473708711636927318482999),(84,189339823310878076347268736474859398412953617934049306),(85,296760455470633006472096408558509580812343),(88,623997044324469264367339823298),(90,1121514516997644435),(91,1085494516138827890),(92,66498779238556251163148428),(93,16644300920),(94,9187564036076602826866),(99,779977484994183502027458879547),(104,40047435733292931257496566101455593503),(105,8855477611154019836016),(108,131955288064112),(110,623997044324473762465382080627),(111,16980426842),(112,1328616871293452360),(113,42041014003638071785430060523615379511),(114,338957297103581168809677108429736664334427),(115,113811667730462),(116,208915598712892),(122,4464548962835825418262),(123,1040432129908039794),(124,98968060395688),(126,2776770846807794694621878520554611222594650256),(127,87421644267548),(129,7869884441453394024628792597020689),(131,623997044324473744317131218998),(132,53174069311323840269386648109233520662),(133,37783175005943020575449113),(138,26296534923594534450774047),(141,132505111232683),(142,596755109056619385512457150520),(144,7932924208294927843466),(146,132503433461929),(148,37782141862168605111869469),(152,1117019166458962054),(153,707150362641645626),(154,8523359635189951357043),(155,1544765462204956694),(156,623989487689375270816709279792),(157,41875732783973081597015271591294189683),(160,9298280541962410467443),(162,766338323979516204508748961412578217652476616693493596194),(163,1747451636638908488),(165,1121499123901980838),(166,105560767414336),(167,37782510941179012280967224),(169,9335065929974407561410),(170,623994323614131768305472634910),(174,1794162),(175,1135020366264541245),(176,4243161012352741466143),(179,41875732783973081929155758402244386931),(181,1121498574078943347),(182,616566985867709923647195455547),(184,9187564043224837619865),(186,8486488680436448968838),(187,96719821637926753195745335),(190,69955653855569445169670854628402978838),(192,9298276008122387439731),(194,14352854949078310838282),(199,1121523315238363289),(201,14429937823),(202,1324114368224616454),(203,1843395),(204,3357600187830268985375),(205,203417369329699),(206,873790146729820294),(208,873796743799586950),(209,124804368777350),(210,8523328109439380889689),(211,76473745654668519332560950),(212,126035128862779262621941786),(213,9298280537014675341427),(214,873793445264703622),(215,873797843311214726),(218,1121528813870317745),(220,8264686342705036927031),(221,1135012671697158205),(222,98967590600871),(224,9150666051479267893455),(228,1040455771018895529),(232,1121514517802959006),(234,1282437145255753758576651899352900768559669258),(239,1121514517064523893),(240,1121528813870080169),(241,8855279414832968810608),(243,480376957082565696043135058035),(244,1117006519592108152),(245,37783396492985339442847800),(246,128102769434758),(253,16643981342),(257,4817131121846527992575238000453777203944292386),(258,4685796232328693435870563699007547),(259,1532018),(260,20771459326486016481161409988389068826),(262,571986937915114554884334076019),(267,69823509827029155035996183),(269,36272091640008665385730100),(270,940939013525403961419945697309),(272,9298280541963484414123),(293,1085481873164476589),(296,1040449725315604594),(297,37782510941183410327478328),(304,74960595483192753536819231),(305,136905372598441),(307,13825359962),(309,14564114486),(310,16644530296),(312,100617327632498),(313,93702598165047054264844328),(315,819754100241612915),(317,1085489020795371696),(319,139104932905062),(320,64987548226604016281632883),(321,138554640228521),(322,15939103885649318182968),(324,14020966716625669070901),(325,1035949424625729650),(332,9187564043225575891120),(333,968365739777114258),(340,34759015660898587941142554),(345,9150666047630171045977),(346,1121499123834839191),(347,123707273224246),(348,76473745605125626037657794),(350,14351832620417824284678),(362,297135835857889432578000748568),(367,5111707018196643172749321368453142),(372,37783101264017015661912081),(377,1085473625686319257),(378,15237528551280588808214),(380,8892262985968118857872),(381,1121502422503915692),(385,1139543210769096880),(386,1116998273120780440),(388,1116994424628682904),(391,9335137995815588061214),(392,292764765326139418),(394,94905288935630121780789279),(422,15033966688),(427,69822218154075798098108447),(431,623997044324473768516387455091),(432,9335174030109896532046),(433,37783175050993310567456799),(441,106115557187752),(442,981897978934206557),(445,11584848044704326213661),(446,170979897040927),(453,8523391175782854901954),(458,37783396492984790827851801),(459,1441218405574606903),(460,614091105863399083881348481192),(463,74962293182698311858643142),(465,116561924391106),(474,15033966698),(476,127008761372807),(477,963883583378350214),(478,9187518993483057954984),(479,8486466158589753508040),(482,69823509831548701609443443),(492,1966286),(494,37783174906860529969782809),(497,1085497268072366281),(498,1693488165703065656),(502,104576695600647841765367834),(504,12765628834200420605963),(505,12175328513094859710474),(508,75264524637605818181296335),(509,995415378779332723),(510,119860459298954),(513,34759975017706603835482143),(514,75264524642109967967109296),(517,4612122915974116999197),(518,8265082710607321956496),(521,1117015866715349079),(522,121509928083591),(523,16913399932),(525,596749969571990183645884940344),(529,3394610782210705563670),(530,1080963976730959895),(531,76170591758901411733299226),(532,66499000698579723998519450),(540,824242854582894622),(541,123705595084824),(544,74962256262186360202010711),(546,1035927980457254935),(547,76171218862681559227793547),(554,5132066196709777698117437411999896),(558,940931153109909574209830920251),(559,1085466478122352670),(563,594279228978066643760893263987),(570,4340955645010649875449451178524819),(578,117112149532786),(579,391843957598109727),(582,113261778706604),(583,123709488128120),(584,981901281160478835),(586,8043748803866770071667),(587,14020088509750865256508),(589,1121528813870047413),(592,76171514199764861501964403),(596,1135043461982560371),(597,36574286205931623916429337),(598,5111783787106089102680146289229939),(599,1040455773166231703),(600,1687747),(608,37781330209935160542363690),(609,126458401448087),(612,1966239),(631,869298094323687600),(632,1121515618656944322),(638,977399330331181209),(640,127005875413142),(641,1013429226861772953),(644,132502963167313),(646,1040449172808130675),(647,13873000950870357991480),(648,1008925627905581208),(657,4685697187453147901830258028175386),(658,4464503914743447609375),(659,16107700288),(660,121510196109427),(662,127558852821161),(676,238050374574109),(679,75264118755188602257924300),(680,2072690),(685,995415927595483293),(686,1135020366264770651),(689,3394610782210705539094),(694,1139532215182966941),(695,8276094731445308154166524626264086),(696,2398346975798534291481),(697,139104932995265),(698,1135030266232520860),(699,114852565094406982325723196),(701,1139547611097399374),(704,1013393482733314071),(712,16107405340),(715,9187514493733734596722),(717,1859699),(725,8117553798961654112403),(727,7626810007714493832351594782195768),(738,1139534415615557826),(752,16107651130),(754,9150666051479267508390),(758,1121520016837673154),(759,1884319),(763,9298280541963484373200),(764,76171514199754417685233858),(766,8486511197880870289497),(767,9150593986729276547159),(769,14631419994),(771,517281375679174868712554183172882679701521),(775,1121515617918664857),(776,8302007725051442905245),(777,1085484072456282306),(792,8892375602350840627376),(794,98967859069096),(801,846826250805483333048840445974),(810,100617461899411),(811,9187564043223227007144),(812,842273747646120104),(813,869298644482130088),(814,132506252238926),(815,98967590625448),(818,13872496542212319518776),(822,13909853924760857739286),(825,819754099772031030),(827,72544072590571531473723507),(829,136905640812658),(833,1013431425616593053),(834,851283145722757277),(835,1135043461982355571),(836,8892172917275649982630),(837,1135041810500321395),(838,5050916747929738137932395288527042),(845,8892375600152152965314),(849,1035927981665894568),(853,132503232209073),(859,138553096355955),(866,623997044324473765766668763251),(871,4543799551110257259754182165364767),(876,7505115550092362133623752429551632),(877,14315123789751604543522),(880,15089887040847405711394),(887,7600923335263932358715),(889,3449113),(891,3416349),(892,963870386419859479),(897,3514655),(898,3547423),(899,277330306866150144393750085666),(900,127008090284239),(905,3186983),(906,194069641224223),(908,792357794553666578273781809182),(910,309520072913274905323253260317),(911,9187564043225643262066),(913,9187564043226247241842),(916,20871110678),(918,3547447),(919,3383611),(922,616559126411297644121320292496),(923,9298280541962477576307),(924,1121523315909517519),(929,3547457),(930,1085495068646301872),(933,74962256293718162583183475),(938,16913121404),(939,3187019),(944,3187027),(946,28789956634),(947,188570606698544),(949,34760196396652087829258262),(950,3514711),(953,1135044009322422387),(954,3383643),(956,9187460451637516640371),(960,711649014735487006),(968,1080944184179867760),(969,75264524556531677361733805),(972,9335092956520511045839),(975,702641815480746012),(977,80273610948714),(979,74960522092585459421347999),(980,3416435),(981,9150562447244609880232),(989,4464634536726975152184),(990,1022601344229814078840305811543),(1001,3383667),(1002,1008911880318845080),(1028,851280397144834163),(1042,12886204480),(1061,11807033199947460124720),(1082,837749804301860922),(1086,9298086840439994327101),(1087,9187564043226246914162),(1090,124528251687765581851271193),(1093,981864992377716826),(1095,1008886590141939808),(1098,414381199000330266),(1102,8486488679886492393677),(1104,10551947485560401289245),(1121,9298280537012527595635),(1161,4888630234908244944720902732923056),(1168,9298280541963484004523),(1169,950359589014364275),(1178,66497856869814173953056908),(1179,8892398123648451821734),(1182,277330306866190676790396420130),(1188,1966310),(1204,1035926881885814886),(1222,131955221053470),(1240,3383583),(1246,1288079525166702614),(1248,3449209),(1250,55917431388194360284160059),(1255,4464634536726706651192),(1256,8486484160886587252763),(1262,3579082729848245289008),(1263,118761685901447),(1265,7158178970497184915590),(1269,136904701427881),(1274,157236270161951),(1276,11437526296992653131814),(1281,1135039612819579088),(1282,1040434330541932691),(1283,157233854013465),(1284,1135039612819472588),(1290,1121528814205984944),(1292,127558852821175),(1294,292766964349394966),(1296,864770300876505137),(1299,3514721),(1303,37783396492986988710199325),(1305,15034073184),(1308,1134987379708313724),(1311,127005875372202),(1315,3383607),(1322,3449175),(1325,3383639),(1329,7896026205551691227270),(1331,127005875388566),(1332,9150593984536427307062),(1334,3416445),(1337,873801143523885190),(1338,14430003350),(1339,132504104698040),(1341,3416411),(1343,41875225666765077449196669880588877850),(1344,1040455773166624945),(1350,16107421726),(1351,127558852591799),(1352,13825720350),(1356,864793938631483456),(1358,15503745190),(1360,292764765326139414),(1361,1585335794821455960),(1364,972895731307700371),(1365,8892371093803075444872),(1371,842274297670213779),(1373,1135030266030686301),(1376,4612208486566060326968),(1377,37783211917445566571151389),(1387,9298275992726473170974),(1389,127008761004201),(1393,136905372786883),(1395,1116998272919207993),(1398,1884366),(1404,7084369466306188484638),(1407,11585073225236054728730),(1408,23689682966),(1409,9187564043226314301616),(1410,5050894460773731803735194545209366),(1413,9150296712869919252510),(1415,1085491220020134095),(1416,1693481561116835896),(1418,711652309847171095),(1422,8486466158589753491595),(1434,16644685944),(1439,309521584070549423609117614102),(1441,1085491219147604166),(1442,170978420654128),(1446,118761685672083),(1449,102266393952422),(1450,4611978784842115702810),(1452,1121520016703504534),(1453,252231819058208790),(1456,1121528813870252208),(1464,8597025012095827361942),(1470,1040449725517127830),(1475,9335174030106943537182),(1478,3247018808627060531226),(1479,1085494518957400233),(1486,1085491219147604103),(1490,1121520017039089872),(1492,1288077325875011610),(1493,1085481871889268902),(1494,1859771),(1497,5050916748232006472816148891484312),(1501,127008761307271),(1502,1121530463808970968),(1509,11437373169657520209951),(1514,1121528814205984976),(1515,4464634536726975143992),(1518,571996609764109550677930729494),(1519,616566985867709923647262564412),(1522,72846488431799447537066040),(1531,626472924402985975673557475504),(1535,873795096142897298),(1536,136904768463029),(1539,8043465012764586795031),(1546,972895731106177177),(1547,16107913306),(1549,1085494518957662409),(1552,1085495067505336465),(1553,6973711533059362496566),(1554,1135039612752502985),(1555,127008761258150),(1565,9298167939323516395550),(1566,13825998912),(1568,132506654687401),(1569,7505105637502890508614596360028190),(1572,126453636219014),(1573,136901546647641),(1575,1121523315976560841),(1581,1441220604597854264),(1582,1441220604597854256),(1588,9150666051479267647654),(1590,616566985867709923647262564411),(1593,1121530462130856089),(1594,1441220608355999797),(1596,1044962122311327951),(1597,8486479672687237652682),(1599,14020088512500852293692),(1600,157236001693727),(1604,1135039612819472587),(1610,15436611648),(1615,15436316700),(1618,29058392086),(1619,1585333595798167632),(1622,66499000721098271890817174),(1623,37783174906860530037088278),(1624,1044962121035858055),(1627,1040449725315375251),(1628,284752808613717738307371589657),(1634,119861331747017),(1641,1121528813870399686),(1642,8265006121920630620221),(1654,13825916982),(1656,113260302065808),(1657,9297978754048064987190),(1660,15436824666),(1664,968382784086392978),(1665,873796744135131270),(1667,1049465169229775018),(1670,16107618358),(1671,15436529718),(1677,1040455773166624934),(1678,1441187618577784849),(1680,11437499272096421175334),(1682,1085473625619234989),(1685,15503999111),(1689,1121528814205788361),(1691,1121528813870399654),(1693,1558357077675171922),(1694,1049465171377447046),(1695,9150449851754554531870),(1703,96719895442927891903873054),(1706,16644964472),(1712,864790096045736000),(1714,1135039612819210412),(1715,8892204436974610931858),(1716,1116998273120755879),(1717,8523413693231168536710),(1722,13825949754),(1734,75264155684704447117074579),(1735,11806479223652350386231),(1737,56826413423925238221193367),(1738,9335174030110903509197),(1740,1044962120163614886),(1752,15436333086),(1754,9335174027362191507637),(1756,64987511238522682488291475),(1757,136904701657257),(1759,4665501444231601647912746288169094),(1760,76473561164692741804105885),(1762,34760011924705551143452694),(1764,1040455773166624939),(1766,1117015867252736089),(1770,136904701403248),(1775,26297162157928486757777430),(1777,1135044011469701289),(1786,130304611582118),(1787,86869069742110),(1789,123708011003928),(1794,1040455772763971750),(1800,75263897389755017530163344),(1806,1121530463808970936),(1807,13892730910),(1814,1135039612819472525),(1815,71636972226331059042861204),(1817,8043492070650799120522),(1819,6899906537418346700947),(1820,37783211917454912755327005),(1823,1121528813870252205),(1825,9150666051479267631272),(1829,106115422945453),(1833,132506722214096),(1834,9150404784419448447030),(1837,6899906541816393212058),(1840,10403110942),(1842,127008761233591),(1846,1121528813870096557),(1847,12618009843414642122777),(1848,127005942538418),(1853,127006546411689),(1854,8080547705428643233947),(1855,113812474060946),(1858,1040449723772100767),(1860,11437499272096421175318),(1861,1121521114201645228),(1863,98967590600810),(1868,15436562490),(1869,9187564043226247192749),(1872,11437373169657520111647),(1874,126456924553350),(1875,1884355),(1883,7932973744041330139274),(1889,15827824379233628250182),(1895,6863017558368784269427),(1900,562982392370028573),(1902,37783175050993312446734358),(1907,10201194520),(1908,37782510941179011878084630),(1909,13825671192),(1911,15436791894),(1917,132504104640691),(1919,7158165463545855164550),(1921,16644882552),(1922,72846304009446391815987376),(1924,12765664863547799822362),(1927,8006706636454615506975),(1931,1121528813870317752),(1940,8560329705974331457736),(1943,75264524642109967228846280),(1946,6973711525362110013470),(1951,1080962878159519856),(1953,1135039612819316912),(1954,1135026959979126877),(1963,436899197002965021),(1967,9150512885652569923662),(1969,106394622638973023098249308),(1970,1139547609419407541),(1975,72846488427326089177825432),(1989,1135039612752240809),(2014,7158178974346951868550),(2017,127005942538416),(2020,16913318012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577892 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x289c1428509194d 0x6fc690872b0e5a 0xec003807716a6 0x9ca076c023059e) (w 0x7641e6840701c2 0x1fc3328583194e 0x2704513828513f2 0x1d043a18a470fa6)) (q (w 0x8ac1b7873b0e7e 0x16b412d841301da 0x29c0358a33059e 0x386011803b013e) (w 0x15430484190c7d 0x15b40d78127126a 0x1bba076c06102ca 0xca407681770c3e))) (q (q (w 0x18d4523873b06d6 0x2d4c0df81c51a42 0x306c1dc8077000a 0x166c2578a75000e) (w 0xd741f286d481db 0x14c41ba89370b82 0x289c4fc8f63037e 0x1cfc3a08a471382)) (q (w 0x924246884b0e76 0x38c35680ed0456 0x1ac51980e10036 0x1c03b82a1059e) (w 0xec12d859b0046 0x27c05d80a7013e 0x1be417a8884813f 0x2f9430485030ff6)))) (q (q (q (w 0x1144102879909a2 0x1c0118a911b62 0x34fc04f803b0b36 0x7442a886b0542) (w 0x1405540a7800a 0x1ac0b486ad059e 0x8c01d809f014e 0x27e2a880a70176)) (q (w 0x19fc69082c51c39 0x36ec2e08657037e 0x29e2e880770b36 0x30400d84ff1031) (w 0x96c1508e891796 0x1c0c4fa80de8157 0x15ec74c80ab0e56 0x9fc30e85510c42))) (q (q (w 0x2e1a055c007013e 0x1dc05580c180d6 0x2ae003809f15da 0x1ab44af84030181) (w 0xb3440c84ff0036 0x15ec26885510156 0x3a6457686210c3a 0xa840028c9504fe)) (q (w 0x2ae04f800700ee 0x200c06281371cdd 0x3b0c40740c191aa 0x3040538cb90e56) (w 0x36d430484f10036 0xb1417b86ad0d36 0x2ef470e84d107aa 0x6fc1d286570cfe))))) (q (q (q (q (w 0x166c2e085bf0a5a 0x18946ea80770542 0x1544003809f0ba2 0x5c422a40a78156) (w 0x37542e88d950bda 0xa8400280a70156 0x27c00380770c4a 0x27e6f186a280ef)) (q (w 0x74053c06b1b61 0x32b2055caed000a 0x44c03281750ab6 0x33e40e8814100d2) (w 0xc5400d8aff193e 0x36c4222872f06f6 0x32bc035873b017e 0x2bb400382a118b6))) (q (q (w 0x325403b8fc90662 0x2ac74c825b000a 0x2fc26880348183 0x28415881030036) (w 0x26c4523818519f2 0xaa439d811f0246 0xcc457682a118ba 0xd644b897b04b6)) (q (w 0x754399811f0ec9 0x312c081403d807a 0x26c43e981850c96 0xd439d811f0b6e) (w 0x1fbc01e8c5d0552 0xcc44bd8897131e 0x6a01ac2c504b6 0x1f1c64086bf03be)))) (q (q (q (w 0xc4c399872f0e06 0x96c15085e70be6 0x15bc10184bc807b 0x29543c1836300e2) (w 0x1c14000801f0f52 0x65437e86ff1362 0x1b84389876102b2 0x8b426040018db6)) (q (w 0x200fc33103e6 0x2d52000c25b054e 0xac2038c0cb057a 0x1b6c00080710e52) (w 0x205c3f6803d003e 0xd430e889312ee 0xb1c162825b0662 0x30405382cb059a))) (q (q (w 0x3a6457680ab00be 0x147e48059192a 0x8ac04f400180ee 0x2e94298845c803f) (w 0x6c39d87c709ee 0xa8418a809d0e5e 0x2c467c80a7006b 0x65c03b8fc90156)) (q (w 0x3a6412d8005192a 0x1c0008aed08a2 0xf611e87928003 0x1c6131811b0d45) (w 0x17e204ec00102b9 0x82204fc613113a 0x48c18b81f1003e 0x27467c8f45018e)))))) (q (q (q (q (q (w 0x1dc7e483310c4a 0x2ac0028c951d32 0x26f200fc0070542 0x1bf418a8c5b054a) (w 0x14dc0d480c70e7a 0x187404e8cf913a2 0x1dc7e48331003e 0x2ac0028c951d32)) (q (w 0x8f41458792803f 0x142c747809d8b1e 0x29e1318819004a 0x94285809d12d1) (w 0x954053861d102e 0x33e409180350ae2 0x65c22880b104c6 0xcc4576801f00b2))) (q (q (w 0x325474c80771f92 0x40558007000a 0x42f78db08003 0x2ecc082813a8003) (w 0x128431884f70532 0x17443128dd5080a 0x1d54035886c803f 0x7ec28785c0804b)) (q (w 0x291c4e08d21037e 0x462d873b0e7e 0xd62cd8005003a 0xd469f82cf0175) (w 0x94002801d0542 0x8c002801d00ee 0x1dc01240358076 0x37da012c005003a)))) (q (q (q (w 0x217454881a504a6 0x41508d3f10d6 0x9401a8005003a 0xfca04ec0230076) (w 0x147401f85e90842 0x51c23587570a3e 0x13842728409182a 0x2a8c0a786c309a2)) (q (w 0x3a40ae86030a6e 0x3b9c7af403f8662 0x99a053cb3509d2 0xfc05380ab84a6) (w 0x1d043ba8a6d144e 0xb3c6c7873b0e7a 0xfe0358a33166a 0x2aa05dc06b0139))) (q (q (w 0x28cc59a8413059e 0x27401f801b0176 0xa84011803b004a 0x1440404023806a) (w 0xecc10e801b1046 0x296c3ba8a6d074a 0x1cf442d811d0e5e 0x2a4462d815d0e76)) (q (w 0x21ac428886510da 0x403b82a11a7e 0x8c002801d000e 0x2092012c03b006a) (w 0x1ac3aa403f800a 0x181c3f7405180ee 0xbc2ae861f107e 0x1dc312817302d2))))) (q (q (q (q (w 0x574301803f0662 0x1cbc53686f7000e 0x2cd46c7873b0e7a 0x9401f805100d6) (w 0x8e01180350076 0x34423584291411 0x1b14416812d1bbe 0x1940df819d074a)) (q (w 0x2eec2df8c4f1db2 0x166c12d80951a6e 0x24042e886251baa 0x21400d8851019e) (w 0x73c65840258542 0x10cc7878042805f 0x21400d85371dd2 0x23c40678025029a))) (q (q (w 0x14464890110a2 0xa84042801b00ee 0x9600080070046 0x282401ac4830851) (w 0x4cc43a80d10bf2 0x21400d851700ca 0x1b142e885bf0542 0x375403b859b189e)) (q (w 0x400386250046 0x37142f88b048077 0x234c268853708e6 0x213c067803b05be) (w 0x1dc46e88e511aa 0x6fc15080850036 0x166c2df83a51a6e 0x1c00080230ba2)))) (q (q (q (w 0x35947a18e2e8077 0x6d40d584b3142a 0x12f408984d1177a 0x1cac381876d1752) (w 0x34dc0df80cf0142 0x17442cd85bf074a 0xd601a8612807f 0xd2028c22516c1)) (q (w 0x216c0328781025a 0xfc42e886d02da 0xbc042801b0076 0x1b142e885bf004a) (w 0x1443128dd5189e 0x4011859b1a6e 0xbe150800700ee 0x2354415854b17bd))) (q (q (w 0x8c000800711ca 0xd600280770376 0x21b442380cf012d 0xb143078f168077) (w 0x375409481150ff2 0x152c636403f8c4a 0x42c01f885d1046 0x6ec01a825b0076)) (q (w 0x34dc028844b005e 0x6c03b80050b36 0x40038023010a 0x1442012c0250542) (w 0x98c504865700f6 0xbe2e88e3f0086 0x1c7c28280050321 0x17c012802f0c26))))))) (q (q (q (q (q (q (w 0x8c6ea8077010a 0x9600080070c4a 0x1e7a017c4ff02cd 0xe401784ad00ae) (w 0xd7c0e78eeb09fe 0x8c2cd83dd1a6e 0x1dc3aa80070002 0x35d40028c3d1522)) (q (w 0x31b4301854b02ba 0x30f45198d7502da 0x1c00280250eaa 0x96011800100ee) (w 0xa6c2d5840d1911 0x12bc06e805d0faa 0x34dc2df835f0762 0x180c298815d0b36))) (q (q (w 0x28cc6ba816d18da 0x940358755187a 0x8c2e88077000a 0x1c62012c0070002) (w 0x44c1628743171a 0x12f449a8e1d0ede 0x2c540d1867b1802 0xbe403580650cae)) (q (w 0x6c74d800504c6 0x2e741158e2d010a 0x1cc2c7850b09a2 0x2d0c1d287450bee) (w 0x34dc2cd85d11912 0x1dc012845100a2 0x8c00080070542 0x13dc0da801e805f)))) (q (q (q (w 0x86a00fc59b06be 0x40425e84990792 0x29b437984bb0d7e 0x1cec39e873f14b6) (w 0xb34062833118ba 0x9f42fd801b1dd6 0xffc26884f70a16 0x8ac0da848d17aa)) (q (w 0x1c8c6b280a30746 0x30f46ba801f10fe 0x94612802f0eaa 0x8c3478dd50ba2) (w 0x1c31280770002 0x2a32000c0050542 0x3432003c005003a 0x1ac00340238002))) (q (q (w 0x223c1748016804b 0x17c06c888b1472 0x37042c8401780ca 0x148c29c86351bea) (w 0x21c09188950152 0x3b3c34e8a9d02d6 0x17845468083039a 0x13c03e84731eca)) (q (w 0x166c6278d1b0112 0x252401181cd004a 0x20640618a1c805f 0x105c30b83311442) (w 0x83417886b701a6 0x17c0328a8d0bc2 0xbc2cd8d1b00fa 0x1a40e68087153a))))) (q (q (q (q (w 0x944a480050046 0x316c20b402580d6 0x2fc0ac89b10e76 0x9c47388a67058a) (w 0x178402f8155002e 0x15440ae808700d2 0x1ac4a48023004a 0x1de415c8152802f)) (q (w 0x96347848f09ee 0xbe0ac89f5180d 0xbc435086110315 0x17c032842d041a) (w 0x142cd8e651432 0x8c03481cd153a 0x252400b80070042 0x6641628e708043))) (q (q (w 0x1fdc51c823504e2 0xd604389a512ce 0x9c411a82171439 0xcc44b0888b0fd2) (w 0x2a34043803506ae 0x15442f0805f00ca 0x1c39c802102ba 0x8c0348949002e)) (q (w 0x4687400780d6 0x9ac2bd8106802f 0x8400e80e68043 0x144558007083e) (w 0x5e00b80011152 0x5042788aa90745 0x7b405681108043 0x195406a88c30d16)))) (q (q (q (w 0x8e178860f18e6 0xd6002801d1b61 0x26c43c1858700b1 0xe40178db08073) (w 0x153c307807d0866 0x3a6426886ad00c6 0x107c00380050012 0x1a840f3402f806a)) (q (w 0x112c01cc639044a 0x19401786090606 0x14004801700d2 0x3a9c20f8035000e) (w 0x2c743048038805f 0x1974012854f17ee 0x1ab4662802f08a2 0x1a420f80050012))) (q (q (w 0x2600b8035000e 0x3122011c0230321 0x8a012c06500d2 0x2d40094023800a) (w 0xe74225809f007a 0x1a402f80250046 0xd400486b702d6 0x1a47528017000e)) (q (w 0x1974058402380ca 0xd400486b70046 0x260358007083e 0x4a011c4850b2d) (w 0x8c309803d04c6 0x57405e801504e2 0xd403480651892 0x1ac00b80070012)))))) (q (q (q (q (q (w 0x14c45878c3a8013 0xcc40f58ac109a2 0x2714106402390da 0x1ab4032886d0302) (w 0x17240348a9d010e 0x5c0e6859b1432 0x74427886b0012 0x19546e6402f800a)) (q (w 0xc3c22f8be50b8a 0x21c0038bab126e 0x7346138d1b153a 0x10b4002801d10d6) (w 0xd600480171cca 0xb1401a81810045 0x21c003820d0f02 0x7342cd8069153a))) (q (q (w 0x213c4358009002e 0x1ac0178005003a 0x166c69b402380ca 0x240e680070046) (w 0xe9408e4023802e 0x2c2c55184bd10ba 0x9c453380bf0872 0x2dc16280870f02)) (q (w 0x1544436885b10d6 0x1d0452d8a2700ca 0x213c4368c5b0e76 0x1a405b82c5010e) (w 0x15440ae825100fa 0x1c0118005003a 0xbe0358009002e 0x174469b806f1d15)))) (q (q (q (w 0x73401180b7005e 0x1e00380170012 0xfe434683610e6d 0xf62004c451083e) (w 0x1840d04017800e 0x2a42011ca6700ce 0x76002801d000e 0x35d2017c00715d9)) (q (w 0x21c4554035800e 0x69a01cc001000a 0x174400080050106 0x20c083403b802e) (w 0x401a80390076 0xd601780170ba2 0x126c32b403b803a 0x8f40da824304d6))) (q (q (w 0x28fa01fc0170002 0x154401f8ced1242 0xec00b80070002 0x33b200ec02f003a) (w 0x1eaa01dc0070002 0x3a1414084cb0a02 0x2e3c2e3802701de 0x1401d81cd0b36)) (q (w 0x5c017801d000e 0xd60ae8027806a 0x35d406d80a704a5 0xb143018a330eaa) (w 0x2dc07b80870046 0xbc0138551000e 0xd400e803b002e 0xe601c802e807f))))) (q (q (q (q (w 0x10e00e8169007d 0x270454784df1621 0x1cfc1dd8eeb00fa 0xdac07580db01de) (w 0x3dc1628023166a 0xfc6128007016e 0x154402181bb0072 0xec00b802f004e)) (q (w 0xef2002c005003a 0x3dc0e682ef1ace 0x2f4003802f016e 0x14013801d006a) (w 0x245a002c03b002e 0xe0c1c48e650c42 0x1c4828001115e 0x161868001800a))) (q (q (w 0x2003c6af0001 0x9a400040178d6a 0x8e1a38000803b 0x2013c34f0001) (w 0x4f4000402f827e 0xe61908000806b 0x201dc12f0001 0xd2c000403f864a)) (q (w 0x13e09580008087 0x202ec3270001 0xc7c0004061840e 0x19e0fc800080c7) (w 0x2037c1fd0001 0xc8c00040738692 0x1ee18e800080ef 0x203ec3510001)))) (q (q (q (w 0x2a640004081956e 0x22668080008107 0x204acd930001 0x392c00040979b32) (w 0x27e32c8000813b 0x2050ce5b0001 0x2eb400040a98cb6 0x2b673e80008157)) (q (w 0x2058cf350001 0x278c00040b79a4a 0x2f60f080008177 0x2060ce370001) (w 0x308c00040c38d0a 0x31e0f18000818b 0x2065c14b0001 0x1a2400040d1856a))) (q (q (w 0x3561b9800081a7 0x202dc05b0001 0x1400140d996e2 0x1650280008007) (w 0x206dc26d0001 0x29cc00040dd83d2 0x1e603c800081bf 0x2070c1930001)) (q (w 0x3ef400040e3826a 0xbbc0e180ca8003 0x3ae167831081cf 0x8ac22f8d610ce6) (w 0x182076c243048e 0x187404940ef8cc6 0x120430940939032 0x125426580a501be)))))))) (q (q (q (q (q (q (q (w 0x3f243318eb7008a 0x341c6b240f19e06 0x10cc05240f780f2 0x289c35e85850bf6) (w 0xdbc39e874114da 0x24c07880f70456 0x1eec77784d109d2 0x14dc64a82cf17ae)) (q (w 0x33e47e4805b0cc6 0x1c4a480651e06 0x24e0308d0f002e 0x378c17d80a914ed) (w 0x13c02e40a9848e 0x2fc2668eee81e3 0x1e343828ca51902 0x1c42198585085a))) (q (q (w 0x33e47e485371a1e 0x1a3c50382d481f7 0x34ec1df41019a1e 0x34cc08084b708e6) (w 0x3a433485fb0812 0x14dc03084970d86 0x3c2074c3cb0866 0x3c64ef8c49169a)) (q (w 0x2f2c089825500b9 0x327c078801b1752 0x88c07483290686 0x1dd45368a270b0a) (w 0x1cf43a089b1148e 0x3ec115836f0e76 0x2a464a8d0f00ca 0x33e47e4853700f2)))) (q (q (q (w 0x30c64f410189a2 0x1a04059829f1eae 0x312400e84330c26 0x378c034863500e2) (w 0x2ce67c806500f2 0x88c07887150035 0xdb41948343193e 0x343c032878d0e86)) (q (w 0x29b407441038456 0x1cec39e89b10eea 0xa4435540e986da 0x103c089805d02a2) (w 0x11cc1fe80470ac6 0x3c400d83bf019e 0xd0c3548c9f0bb6 0x10cc11180e90652))) (q (q (w 0x2cc11581030b0a 0x1942688101058a 0x3254687806100be 0x3f2429b80790152) (w 0x1a8407d404799f2 0x2ce03c8d650166 0x3bba072c4f101c9 0x39422587bd1c22)) (q (w 0x2a8c3c180b30206 0x3f2464a8537008e 0x2a40308db119f2 0x252403c805f0126) (w 0x2bb402c8017000e 0x11c0348130808f 0xec02781ae8127 0x24e0498aec8167))))) (q (q (q (q (w 0xf61ce844b0079 0x39c05a80211d1e 0x19462440e5800e 0x32a072c06901ca) (w 0x19c113865f05ca 0x28474740e981ce 0x45c64f80e90182 0x19444a87a30226)) (q (w 0x3d14072894d08e6 0x1a4073886512be 0x11c0498949000e 0xf44b440a1802e) (w 0x187401280b50042 0x864a4800701ce 0x147400185f10c9d 0x324066828907e2))) (q (q (w 0x1d0c3ba87d314da 0x1e343c187851602 0x20477f400388e6 0x2a8c2fe82f100ca) (w 0x3bbc29b88930006 0x33e47e48c950c3a 0xa8405080211b62 0x24c00380690052)) (q (w 0x2bb402c8017008e 0x86576806b00c2 0x252422882230235 0x13bc13b40258042) (w 0x94576403d9012 0x1c12380f6804b 0x32542c08aa0808f 0x31ec27c8ae71b62)))) (q (q (q (w 0x280c6448b0f04d6 0x90c57684510732 0x11c00380f70456 0x5c01080251292) (w 0x231c1a1836c804b 0x16645582b71052 0x21b2040c4670995 0x21ac57c88511a9e)) (q (w 0x1c05489488127 0x2522050c02500ce 0x2a2023c0a1008e 0xa5408840a18ae6) (w 0x2d34009808f00ba 0x23e26584a50922 0x88c04780d71891 0x38cc5ac408f80ca))) (q (q (w 0xdc038808f0a52 0x2e9403480fd0c22 0x5c02384f70ef2 0x98c02f806500f2) (w 0x2524012802108a2 0xefc20a83fc80f3 0x114439b8b0f1b7e 0x190c1668766811f)) (q (w 0x33c67c8c950096 0x5246d8850b0036 0x23c135850b0316 0x5c02380710456) (w 0x9402f8065000e 0x1e44a4802108a2 0x962f7806115da 0x1bc00082270241)))))) (q (q (q (q (q (w 0x1902023c02500d2 0x1a40238d3d0446 0x11e0108451073e 0x2c3c11284c30585) (w 0x190411e809f1ca6 0xe7c02381250732 0x842288025002e 0x18440008734808f)) (q (w 0xa427b877900ca 0x2402f845100d2 0x12e01280610042 0x322411286a10195) (w 0x23c2838c7b1226 0x84004800708a2 0x12c032802500c2 0x1f9a004c949008e))) (q (q (w 0x8ec04f40218db2 0x72c00040258482 0x601280570452 0x262f7800915d9) (w 0x305c20b84411db9 0x6c003834d084a 0x105a012c59b0e96 0xacc3b58537000e)) (q (w 0x305c29381b912de 0x946868d55084a 0x5c2cd874b0036 0xe546fd40258012) (w 0x305c30b841708e6 0x1c00b8d0d1aaa 0x166c004874b0036 0x2592023c0250082)))) (q (q (q (w 0x343429388a1072e 0x22ac45088ee8097 0x231c450896680af 0x24c02580570686) (w 0x10ec2c8404b8b22 0x105c3318e39167e 0x185c1678473000e 0x2a342128c170a4e)) (q (w 0x11c00b8d0d1aaa 0x166c004874b0036 0x37a012c0250082 0xf64030802500d2) (w 0x8c03981bc804b 0x291c7508a8c808f 0xe5c167801b0e76 0x17940df80dd0382))) (q (q (w 0x11c29383d915b6 0xca456d8d0d0bca 0x24012805d0156 0x305c0b08d0c804b) (w 0x1c603b802480af 0x109420b8edd182d 0x194019407389b2 0x242cd8d2b0067)) (q (w 0x1cc0c3834c80f3 0x74009809d0612 0x3743a5801b00f2 0x240038e7b0b36) (w 0xf640128071002e 0x1f7411a8a2e80f3 0x23e45588c7116a 0x22da019c0330011))))) (q (q (q (q (w 0x24e478896f0372 0x149c0bd82350211 0x1ea439d804b0042 0x1cac3938a470e06) (w 0x1cc04980cf0562 0x166c3a5801b151a 0xadc04788288043 0x1cc04980410042)) (q (w 0xcc00e868700be 0x2b6c2f281bf1ad2 0x1d2c00d8007002e 0x954004806901ba) (w 0x166c03c8071004a 0x11d2010c06107b2 0x15405c838b07f6 0x3dbc225861307fa))) (q (q (w 0x1bc033800900be 0x62012c045002e 0xd341da8ced0c3e 0x37c0128cf108c6) (w 0x5c022863f1a56 0xddc1798efb052e 0x3e2c123865f01aa 0x19c0108009000e)) (q (w 0x89c70240198b36 0x9602282230c7e 0xce00480210b36 0x180c3aa855d18fd) (w 0x30f41cb873d14da 0x180c2bb87548083 0xe5c39e8a6d1466 0x12a402a404b987a)))) (q (q (q (w 0x1a0c1828935053e 0x1c6057817f02f6 0x2cd4025c04b19d9 0x1a540cd870680e7) (w 0x1f4c4e0846b06de 0x1e0c3c38db90e86 0x13942c280a70f1a 0x28cc3018537139e)) (q (w 0x198c1a080a50866 0x197c13e86250b5a 0x37c03380070506 0x1d542cd80090772) (w 0x1c461e8073059e 0x1bc031804507c6 0x19c141865f015e 0x1c00b83b901be))) (q (q (w 0xcc00480210b36 0xcc6768b350032 0x1ce0af804080e3 0x5c0388079987a) (w 0x2cd400c8033000e 0x28ca038c03319da 0x16bc3df8a27005a 0x2e2016cc3d059e)) (q (w 0x29422b80a300aa 0x5fc3aa8663187a 0x1560bd868315ce 0x6c02a802d19d9) (w 0x30f40398cec805b 0x3ca42e48b35005a 0x11403183e300e2 0x1c141865f002e))))))) (q (q (q (q (q (q (w 0x1bc03380210012 0x1dc01980190b36 0x2fc5738bdc8033 0x1144225804d09fa) (w 0x3c14268826b008e 0xecc3848d1b1502 0x242cd8c4101ba 0x5fc007806c805b)) (q (w 0x33b2007c07d004e 0xca4025800f0082 0x2cd42cd80090772 0x2462080d5005a) (w 0x8ac50e8d60801f 0x30c0588027019e 0xb619480c500fa 0x23bc04185410845))) (q (q (w 0xce00b8901105a 0x1c72020c0cf0a4a 0x231c45a88291caa 0x10600b80411156) (w 0x21b456b8ac31045 0x1164288d3f10b6 0x11402080dd1669 0x354007801b005a)) (q (w 0x1c02e80170652 0x6400480211882 0x184c12583a2801f 0x15d467884b51556) (w 0x61c0bc8183021e 0x3e43438307021a 0xddc00b809b011a 0x91c01e80d51df6)))) (q (q (q (w 0x240108c41000e 0x340c026403d8032 0x2a04782806508a2 0x14a023c0090772) (w 0x234265806d04f6 0x3e43558095001a 0x2462082771246 0x22405f8b5a801b)) (q (w 0x179c018404b888e 0x1fc32586bd09c2 0x1f4c5368a270f76 0x1cf43a085370cc6) (w 0x28cc30187550e76 0xb3c025822b06de 0xc661e8ced0c4a 0xab41158b451879))) (q (q (w 0xadc57385810096 0xc459a404b82f6 0x740d78a910096 0x954003800d036e) (w 0x5c02383b900f6 0x3c0048019007a 0x2cd2006c0210b36 0x3461e8ced00e6)) (q (w 0x5c2cd8007008e 0x36010800f007a 0x23c404180cf01e9 0xb3c24340319156) (w 0x2a8c29b8002808f 0x22d4001ca69116e 0x11c43788bf118e 0x121a018c01b0062))))) (q (q (q (q (w 0xc40bd82b715ce 0x6c3558229037e 0xc00d403181ba 0x7473f400390de) (w 0x24f40a240318062 0x347434a885d0682 0x5ec63a839706de 0x1f4c3fd87430f6e)) (q (w 0x1f6462184ab0f5e 0x34fc42d886d15ae 0x212442f884d10a2 0x189400485ad0062) (w 0x17c06e801b04aa 0x22ac06780328063 0x33c1678b5a8067 0x1040198cf30097))) (q (q (w 0x208c1a18044809b 0x134022c85110da 0x6c12a80dd0062 0x2a440258cec8063) (w 0x6c0188b35187a 0x95401e8017001a 0x640108007001e 0x29ec1f6400d80c2)) (q (w 0x1bf420b8c17001f 0xfc00640199752 0x29ec78485fe8043 0x33c37e86ff02fa) (w 0xc45540319752 0xc445f88c7116a 0x102a001c01b1576 0x1d545198413059e)))) (q (q (q (w 0xc66768b35187a 0xf60488099099d 0x1a43d186170f21 0x343201fc04f0076) (w 0x12e2c88a8d0032 0x1d2c00d803f000e 0x166c00681130012 0x3b201fc3d9002e)) (q (w 0xbc05681af035a 0xbe0348113006a 0x231c45a800f1051 0x3e0ab84870dfa) (w 0x16c2a084510835 0x216c4368ad71046 0xd653b82c5001e 0xd9c167873b00b1))) (q (q (w 0xc02080331362 0x6c06e8157001e 0xe401a8045001f 0x2ec0df8cb70036) (w 0x1a4089822917fe 0x374003802f0012 0xd60068021007e 0x217456b8d3f17ad)) (q (w 0xe00d80031576 0x2b9c151826b0221 0xcc0078311058a 0x3e00d80dd009a) (w 0x21b44118a2f10a1 0x50c045800f10b6 0xc61280370092 0x3b45408a630166)))))) (q (q (q (q (q (w 0xd41158247047a 0x37402f802f000e 0x3104006811300d2 0x166c0048021007e) (w 0x3e03a8c208007 0x8a401e85bd00f2 0xbe0048bff009e 0x16f437c8dcd17b9)) (q (w 0x3c0c18189058a 0x8a462080d514ee 0x11c548400f81b6 0xbc00d800f187a) (w 0x6fc06d8cf119da 0x34004822917fe 0xc2cd803f0042 0x33b2007c007002e))) (q (q (w 0x2a4461e80db01d6 0xc007822b048e 0x1840068113007e 0x31a40e48fc28007) (w 0xc05581cd1c86 0x946b5400d8012 0x27c06c802b0242 0x166c5c785c11cca)) (q (w 0x340e6806700de 0x292007c0090006 0x170456b86370c66 0x2fc16280ab1542) (w 0x36c1158a671ce2 0x21c007822901a6 0xc0068007039a 0x2a32001c0610012)))) (q (q (q (w 0x89c2e383a500ae 0x166c00b8dc90036 0x62006c3d90012 0x305c2c88a8d022e) (w 0x19dc079400f9a1a 0x10c0164019878a 0x9603281ac8043 0x9479f86171d1d)) (q (w 0x2400680ab15b6 0x9403281ae804b 0x2544918b7c804b 0x27ac009807d00ba) (w 0xdf4158402b8766 0x8a40df8d0d084a 0x171c1d28056805b 0x954546802d044a))) (q (q (w 0x166c56d802100ba 0x24001802b0036 0x860128017001a 0x305c2c885490f19) (w 0x3354367402b8b06 0x274546802b12ea 0x63c6c68abb09a2 0xc00387390e12)) (q (w 0x6a016c59b0012 0x4c016800f801e 0x1c006859b15b6 0x9400b80210012) (w 0x2a3401586ce8027 0x1c39c818f1576 0x134400780090006 0x8c14a829d0d4e))))) (q (q (q (q (w 0x7402e8329004e 0xc00380250026 0x361ec8017001a 0xec06386170f45) (w 0x62007c00d009e 0x12c00d4013996e 0x166c00b800f0026 0x340898009000e)) (q (w 0x2ac695400d87b2 0x360308009001a 0x4ec04a809117fd 0x8f43b98b031e5e) (w 0x2f432b8e3f1cda 0x1c030859b0442 0xa3470e400f8012 0x29fc09c40138526))) (q (q (w 0x21402884510036 0x2a44213887c8033 0x4e455d8a3313ba 0x2cc00c801f187a) (w 0x1344009805d0226 0x3594050822b036a 0x73c00781b71802 0x334c04b8221074a)) (q (w 0x1842e8859b002e 0x240018007001a 0xeec0408190801b 0x1416180011cfe) (w 0x399469582f10052 0x286400b86a1184e 0x32c07480610b36 0x340048003039a)))) (q (q (q (w 0xca450e80b08027 0x4c05f80d100ba 0x39c114822b010e 0x2400181cd01d2) (w 0x40c54013801a 0x2a3455080bf0586 0xb1404380290026 0x3a4114822b05e2)) (q (w 0x240e680030196 0x387c4c64001801a 0xb14043804f0622 0x44c07482290456) (w 0x73400180cb0002 0x50a009c009001a 0xc447308005002e 0x408980490026))) (q (q (w 0x8a411582c5010e 0x73400180cb01d2 0x195a000c009001a 0x3a41148001047a) (w 0x73407380cb05ca 0x60048003001a 0x1e9c05b40038992 0x6dc00781b10002)) (q (w 0x3fc41f40058006 0x3bac0b7803102c6 0x1d5430186630956 0x1c00d801719da) (w 0x1407080db00d6 0x2407181b7001e 0x184001800101c2 0x4070850c8007))))))))) (q (q (q (w 0x1840048003039a 0x2001c00b0003 0xe1c00040058722 0x2e1c180008013) (w 0x2006c0110001 0xe14000400f802a 0x4e1c980008023 0x1ac00ac4b10001)) (q (w 0x540058430802f 0x215400040118022 0x17c00a4019802e 0x7621980108037) (w 0x24ac33680ef0d25 0x13442e480bf124e 0x31e45be8ae3000e 0x542348c490e12))) (q (q (w 0x440008017003a 0xc00680ab0012 0x14009801b001e 0x2b8c13088ae800f) (w 0x1c4848c491cca 0x6400e891108d2 0x34055800b0002 0x1400d800f0006)) (w 0x2001c0110026 0x3032e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  intro h55 h59 h71 h80 h87 h117 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u61 := (R u125 Z3124 125)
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
  have good : Claims4 f s2577892 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3923,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1076,(R u34 Z1906 34),Z2762⟩,⟨⟨(R u1 Z414 1),Z3993,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1293 18),Z2094,Z3007⟩,⟨⟨(R Z590 u16 16),Z4078,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1441,Z2261,Z3464⟩,⟨⟨(R u80 Z819 80),Z4146,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u34 (R u1 Z1669 1) 34),(R (R Z2457 u16 16) u47 47),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3939,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u87 Z1156 87),(R u55 Z1961 55),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z460,Z4012,Z460,Z460⟩,Z1341,(R u34 Z2137 34),Z3117⟩,⟨⟨Z633,Z4097,Z633,Z633⟩,(R u125 Z1483 125),(R (R Z2300 u47 47) u61 61),Z3553⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4162,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 Z1742 98),(R u34 (R u18 Z2560 18) 34),Z3823⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3957,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u87 Z1214 87),Z2028,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z518,Z4046,Z518,Z518⟩,(R (R Z1392 u95 95) u123 123),Z2200,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z665,Z4113,Z665,Z665⟩,Z1515,Z2339,Z3618⟩,⟨(R Z940 u23 23),Z1799,(R (R Z2642 u119 119) u123 123),Z3864⟩⟩,⟨⟨⟨(R u87 (R u71 Z340 71) 87),Z3974,(R u87 (R u71 Z340 71) 87),(R u87 (R u71 Z340 71) 87)⟩,Z1260,Z2056,Z2965⟩,⟨⟨Z547,Z4062,Z547,Z547⟩,Z1421,Z2235,Z3328⟩,⟨⟨(R u71 Z761 71),Z4129,(R u71 Z761 71),(R u71 Z761 71)⟩,Z1547,Z2365,Z3697⟩,⟨(R u82 Z997 82),(R u98 Z1839 98),Z2696,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),(R u34 Z1917 34),Z2793⟩,⟨⟨(R u65 Z434 65),Z3997,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1303 18),Z2103,Z3015⟩,⟨⟨(R u80 Z604 80),Z4082,(R u80 Z604 80),(R u80 Z604 80)⟩,Z1445,Z2267,Z3489⟩,⟨⟨(R u80 Z823 80),Z4150,(R u80 Z823 80),(R u80 Z823 80)⟩,(R u98 (R u65 Z1695 65) 98),(R u80 Z2474 80),Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z1985,(R u55 Z2863 55)⟩,⟨⟨Z486,Z4034,Z486,Z486⟩,(R Z1362 u31 31),(R u98 Z2152 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z646,Z4101,Z646,Z646⟩,Z1500,Z2309,Z3575⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4166,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1763,(R u98 (R u82 Z2586 82) 98),Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3961,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u87 Z1218 87),Z2039,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z525,Z4050,Z525,Z525⟩,Z1398,(R Z2218 u111 111),(R u125 Z3210 125)⟩,⟨⟨Z671,Z4117,Z671,Z671⟩,Z1528,Z2344,Z3633⟩,⟨Z952,(R u34 Z1803 34),Z2647,Z3874⟩⟩,⟨⟨⟨(R u87 (R u71 Z345 71) 87),Z3978,(R u87 (R u71 Z345 71) 87),(R u87 (R u71 Z345 71) 87)⟩,Z1267,Z2063,Z2971⟩,⟨⟨Z554,Z4066,Z554,Z554⟩,Z1426,Z2242,Z3341⟩,⟨⟨(R u80 Z807 80),Z4134,(R u80 Z807 80),(R u80 Z807 80)⟩,(R (R Z1628 u31 31) u64 64),Z2370,Z3718⟩,⟨(R u82 Z1009 82),Z1854,(R u55 Z2703 55),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3931,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1107 82),(R u98 Z1937 98),(R Z2801 u117 117)⟩,⟨⟨(R u65 Z443 65),Z4004,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1322 82),Z2115,Z3087⟩,⟨⟨Z615,Z4086,Z615,Z615⟩,Z1453,Z2271,Z3496⟩,⟨⟨(R u80 Z828 80),Z4154,(R u80 Z828 80),(R u80 Z828 80)⟩,(R u98 Z1730 98),Z2488,Z3771⟩⟩,⟨⟨⟨Z158,Z3948,Z158,Z158⟩,Z1199,(R (R Z2005 u111 111) u119 119),Z2897⟩,⟨⟨Z492,Z4038,Z492,Z492⟩,(R (R Z1367 u31 31) u59 59),(R u98 Z2160 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z653,Z4105,Z653,Z653⟩,Z1504,Z2329,Z3591⟩,⟨(R u82 Z906 82),Z1780,(R u55 Z2600 55),Z3848⟩⟩,⟨⟨⟨Z262,Z3966,Z262,Z262⟩,Z1228,Z2045,(R u125 Z2943 125)⟩,⟨⟨Z533,Z4054,Z533,Z533⟩,Z1403,Z2223,Z3220⟩,⟨⟨Z722,Z4121,Z722,Z722⟩,Z1534,Z2356,Z3641⟩,⟨Z963,(R u34 Z1815 34),Z2678,Z3879⟩⟩,⟨⟨⟨(R u80 (R u71 Z384 71) 80),Z3984,(R u80 (R u71 Z384 71) 80),(R u80 (R u71 Z384 71) 80)⟩,Z1277,Z2070,Z2989⟩,⟨⟨Z558,Z4070,Z558,Z558⟩,Z1430,Z2252,Z3432⟩,⟨⟨(R u80 Z811 80),Z4138,(R u80 Z811 80),(R u80 Z811 80)⟩,(R u80 Z1644 80),Z2376,Z3726⟩,⟨Z1023,Z1872,(R u55 Z2712 55),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3935 u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1114 82),(R u98 Z1944 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u65 Z450 65),(R Z4008 u117 117),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1329 82),(R u34 Z2125 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z628,(R Z4093 u117 117),Z628,Z628⟩,(R (R Z1473 u31 31) u61 61),Z2281,Z3521⟩,⟨⟨(R u18 (R u1 Z838 1) 18),(R Z4158 u117 117),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u98 Z1736 98),Z2538,Z3801⟩⟩,⟨⟨⟨Z194,Z3952,Z194,Z194⟩,(R u87 Z1210 87),Z2019,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z504,Z4042,Z504,Z504⟩,Z1381,(R (R Z2191 u47 47) u59 59),Z3177⟩,⟨⟨Z658,(R Z4109 u117 117),Z658,Z658⟩,Z1509,Z2333,Z3613⟩,⟨(R u82 Z912 82),Z1792,Z2623,Z3859⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3970,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1242,Z2052,(R u125 Z2955 125)⟩,⟨⟨Z543,Z4058,Z543,Z543⟩,Z1411,Z2229,Z3318⟩,⟨⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),Z4125,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,Z1541,Z2361,Z3670⟩,⟨(R u18 Z974 18),(R u98 Z1829 98),Z2682,Z3897⟩⟩,⟨⟨⟨(R u80 Z399 80),Z3988,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1286,Z2088,Z2994⟩,⟨⟨Z563,(R Z4074 u117 117),Z563,Z563⟩,Z1437,Z2256,Z3456⟩,⟨⟨(R u80 Z815 80),Z4142,(R u80 Z815 80),(R u80 Z815 80)⟩,Z1659,Z2380,Z3737⟩,⟨(R u87 Z1051 87),Z1893,(R Z2725 u61 61),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3924,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1077 18),(R u34 Z1910 34),Z2767⟩,⟨⟨(R u1 Z417 1),Z3994,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1297 18),Z2097,Z3010⟩,⟨⟨(R u80 Z596 80),Z4079,(R u80 Z596 80),(R u80 Z596 80)⟩,Z1442,Z2262,Z3465⟩,⟨⟨(R u80 Z820 80),Z4147,(R u80 Z820 80),(R u80 Z820 80)⟩,(R u98 (R u65 Z1689 65) 98),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3940,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u87 (R u71 Z1158 71) 87),(R u55 Z1964 55),(R u55 (R Z2829 u23 23) 55)⟩,⟨⟨Z472,Z4013,Z472,Z472⟩,Z1343,(R u98 Z2145 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z634,Z4098,Z634,Z634⟩,(R u125 Z1491 125),(R (R Z2302 u47 47) u61 61),Z3559⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4163,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2561 18) 34),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3958,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u87 Z1215 87),Z2029,(R Z2911 u128 128)⟩,⟨⟨Z519,Z4047,Z519,Z519⟩,(R (R Z1393 u95 95) u123 123),Z2205,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z666,Z4114,Z666,Z666⟩,Z1516,Z2341,Z3619⟩,⟨(R u87 Z948 87),(R u34 Z1800 34),(R Z2643 u119 119),Z3866⟩⟩,⟨⟨⟨(R u71 Z341 71),Z3975,(R u71 Z341 71),(R u71 Z341 71)⟩,Z1262,Z2057,Z2966⟩,⟨⟨Z548,Z4063,Z548,Z548⟩,Z1423,Z2236,Z3333⟩,⟨⟨(R u80 Z804 80),Z4130,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1551,Z2367,Z3703⟩,⟨(R u82 Z998 82),(R u98 Z1841 98),Z2697,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3928,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1088 18),(R u34 Z1918 34),Z2794⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1306 18),Z2106,Z3016⟩,⟨⟨Z607,Z4083,Z607,Z607⟩,Z1446,Z2268,Z3491⟩,⟨⟨(R u80 Z824 80),Z4151,(R u80 Z824 80),(R u80 Z824 80)⟩,(R u34 Z1714 34),(R u80 Z2476 80),Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1182,(R u71 Z1988 71),(R u55 Z2865 55)⟩,⟨⟨Z488,Z4035,Z488,Z488⟩,(R (R Z1363 u31 31) u59 59),(R u98 Z2154 98),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z650,Z4102,Z650,Z650⟩,Z1501,(R u125 Z2310 125),Z3578⟩,⟨⟨(R u82 Z901 82),Z4167,(R u82 Z901 82),(R u82 Z901 82)⟩,Z1769,(R u98 (R u82 Z2587 82) 98),Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3962,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1223,Z2040,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z529,Z4051,Z529,Z529⟩,Z1399,(R (R Z2219 u111 111) u123 123),(R u125 Z3211 125)⟩,⟨⟨(R Z694 u16 16),Z4118,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1529,Z2345,Z3635⟩,⟨(R u87 Z960 87),(R u34 Z1810 34),Z2655,Z3875⟩⟩,⟨⟨⟨(R u87 (R u71 Z346 71) 87),Z3979,(R u87 (R u71 Z346 71) 87),(R u87 (R u71 Z346 71) 87)⟩,Z1271,Z2064,Z2972⟩,⟨⟨Z555,Z4067,Z555,Z555⟩,Z1427,Z2247,Z3412⟩,⟨⟨(R u80 Z808 80),Z4135,(R u80 Z808 80),(R u80 Z808 80)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2371,Z3719⟩,⟨(R u82 Z1011 82),Z1860,(R u55 Z2704 55),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3932,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1108 82),(R u98 Z1938 98),(R Z2802 u117 117)⟩,⟨⟨(R u65 Z446 65),Z4005,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1323 82),Z2116,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z618,Z4090,Z618,Z618⟩,(R (R Z1469 u31 31) u61 61),Z2273,Z3498⟩,⟨⟨(R u80 Z829 80),Z4155,(R u80 Z829 80),(R u80 Z829 80)⟩,(R u98 Z1731 98),Z2499,Z3773⟩⟩,⟨⟨⟨Z159,Z3949,Z159,Z159⟩,Z1200,Z2011,Z2898⟩,⟨⟨Z495,Z4039,Z495,Z495⟩,Z1369,(R u98 Z2163 98),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z654,Z4106,Z654,Z654⟩,Z1506,Z2330,Z3595⟩,⟨(R u82 Z907 82),Z1789,(R u55 Z2601 55),Z3849⟩⟩,⟨⟨⟨Z287,Z3967,Z287,Z287⟩,Z1234,Z2046,(R u125 Z2944 125)⟩,⟨⟨Z539,Z4055,Z539,Z539⟩,Z1404,Z2224,Z3222⟩,⟨⟨Z724,Z4122,Z724,Z724⟩,Z1538,Z2357,Z3642⟩,⟨Z967,(R u98 Z1826 98),Z2679,Z3881⟩⟩,⟨⟨⟨(R u80 (R u71 Z387 71) 80),Z3985,(R u80 (R u71 Z387 71) 80),(R u80 (R u71 Z387 71) 80)⟩,Z1282,Z2076,Z2990⟩,⟨⟨Z559,Z4071,Z559,Z559⟩,Z1432,Z2253,Z3434⟩,⟨⟨(R u80 Z812 80),Z4139,(R u80 Z812 80),(R u80 Z812 80)⟩,(R u80 Z1646 80),Z2377,Z3730⟩,⟨Z1032,Z1875,(R u55 Z2713 55),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3936,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1115 82),(R u98 Z1948 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R u65 Z452 65),Z4009,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1331 82),(R u34 Z2131 34),Z3111⟩,⟨⟨Z630,(R Z4094 u117 117),Z630,Z630⟩,Z1478,Z2285,Z3524⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R Z4159 u117 117),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u98 Z1737 98),(R Z2539 u117 117),Z3816⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3953,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u87 Z1211 87),Z2020,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4043,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1388 u95 95),(R (R Z2193 u47 47) u59 59),Z3196⟩,⟨⟨Z659,Z4110,Z659,Z659⟩,Z1510,Z2336,Z3614⟩,⟨(R u82 Z914 82),Z1794,Z2624,Z3860⟩⟩,⟨⟨⟨(R u87 (R u71 Z332 71) 87),Z3971,(R u87 (R u71 Z332 71) 87),(R u87 (R u71 Z332 71) 87)⟩,Z1248,Z2053,(R u125 Z2956 125)⟩,⟨⟨Z544,Z4059,Z544,Z544⟩,Z1412,Z2230,Z3323⟩,⟨⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z4126,(R (R (R Z750 u7 7) u31 31) u47 47),(R (R (R Z750 u7 7) u31 31) u47 47)⟩,Z1542,Z2362,Z3684⟩,⟨(R u18 Z981 18),(R u98 Z1836 98),Z2690,Z3899⟩⟩,⟨⟨⟨Z406,Z3989,Z406,Z406⟩,Z1287,Z2089,Z2995⟩,⟨⟨Z564,Z4075,Z564,Z564⟩,Z1438,Z2257,Z3460⟩,⟨⟨(R u80 Z816 80),(R Z4143 u117 117),(R u80 Z816 80),(R u80 Z816 80)⟩,(R u34 (R u1 Z1663 1) 34),Z2381,Z3739⟩,⟨(R u87 Z1052 87),(R Z1901 u117 117),Z2753,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3925,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1081 18),(R u34 Z1911 34),Z2768⟩,⟨⟨(R u1 Z423 1),Z3995,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1299 18),Z2100,Z3012⟩,⟨⟨(R u80 Z597 80),Z4080,(R u80 Z597 80),(R u80 Z597 80)⟩,Z1443,Z2265,Z3467⟩,⟨⟨(R u80 Z821 80),Z4148,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u98 (R u65 Z1692 65) 98),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3941,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u87 (R u71 Z1161 71) 87),(R u55 Z1970 55),Z2859⟩,⟨⟨(R Z483 u2 2),Z4014,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1344,(R u98 Z2148 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z638,Z4099,Z638,Z638⟩,(R u125 Z1493 125),Z2307,Z3572⟩,⟨⟨(R u18 Z891 18),Z4164,(R u18 Z891 18),(R u18 Z891 18)⟩,Z1746,(R u98 (R u82 Z2577 82) 98),Z3830⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3959,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u87 Z1216 87),Z2031,Z2912⟩,⟨⟨Z522,Z4048,Z522,Z522⟩,Z1394,Z2211,(R u125 Z3208 125)⟩,⟨⟨Z669,Z4115,Z669,Z669⟩,Z1526,Z2342,Z3620⟩,⟨(R u87 Z950 87),(R u34 Z1801 34),(R (R Z2645 u119 119) u123 123),Z3868⟩⟩,⟨⟨⟨(R u87 (R u71 Z342 71) 87),(R Z3976 u117 117),(R u87 (R u71 Z342 71) 87),(R u87 (R u71 Z342 71) 87)⟩,Z1264,Z2059,Z2968⟩,⟨⟨Z550,Z4064,Z550,Z550⟩,Z1424,Z2240,Z3337⟩,⟨⟨(R u80 Z805 80),Z4131,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1606,Z2368,Z3706⟩,⟨(R u82 Z1000 82),Z1850,Z2699,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3929,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),(R u98 Z1932 98),Z2795⟩,⟨⟨(R u65 Z440 65),Z3999,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1316 82),Z2111,Z3017⟩,⟨⟨(R u80 Z608 80),Z4084,(R u80 Z608 80),(R u80 Z608 80)⟩,Z1447,Z2269,Z3493⟩,⟨⟨(R u80 Z825 80),Z4152,(R u80 Z825 80),(R u80 Z825 80)⟩,(R u34 Z1719 34),(R u80 Z2479 80),Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3946,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1196,(R u71 Z1991 71),(R u55 Z2866 55)⟩,⟨⟨Z489,Z4036,Z489,Z489⟩,(R (R Z1364 u31 31) u59 59),(R u98 Z2157 98),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z651,Z4103,Z651,Z651⟩,Z1502,(R u125 Z2322 125),Z3579⟩,⟨(R u82 Z902 82),Z1777,Z2594,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3964,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1224,Z2042,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z530,Z4052,Z530,Z530⟩,Z1400,(R (R Z2221 u111 111) u123 123),(R u125 Z3212 125)⟩,⟨⟨(R Z695 u16 16),(R Z4119 u117 117),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1530,Z2349,Z3637⟩,⟨(R u87 Z961 87),(R u34 Z1811 34),Z2656,Z3876⟩⟩,⟨⟨⟨(R u71 Z348 71),Z3980,(R u71 Z348 71),(R u71 Z348 71)⟩,Z1273,Z2065,Z2977⟩,⟨⟨Z556,Z4068,Z556,Z556⟩,Z1428,Z2249,Z3417⟩,⟨⟨(R u80 Z809 80),(R Z4136 u117 117),(R u80 Z809 80),(R u80 Z809 80)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2374,Z3722⟩,⟨(R u82 Z1012 82),Z1866,Z2706,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3933,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1109 82),(R u98 Z1942 98),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z447 65),Z4006,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1325 82),Z2117,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z621,Z4091,Z621,Z621⟩,(R (R Z1470 u31 31) u61 61),Z2275,Z3503⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4156,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u98 Z1732 98),Z2511,Z3794⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3950,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1202,Z2013,Z2901⟩,⟨⟨Z497,Z4040,Z497,Z497⟩,Z1370,Z2166,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z656,Z4107,Z656,Z656⟩,Z1507,Z2331,Z3596⟩,⟨(R u82 Z909 82),Z1790,(R u55 Z2606 55),Z3854⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3968,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1235,Z2047,(R u125 Z2945 125)⟩,⟨⟨Z541,Z4056,Z541,Z541⟩,Z1406,Z2227,(R Z3229 u128 128)⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4123,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1539,Z2358,Z3651⟩,⟨(R u18 Z971 18),(R u98 Z1827 98),Z2680,Z3895⟩⟩,⟨⟨⟨(R u80 (R u71 Z388 71) 80),Z3986,(R u80 (R u71 Z388 71) 80),(R u80 (R u71 Z388 71) 80)⟩,Z1283,Z2077,Z2991⟩,⟨⟨Z560,Z4072,Z560,Z560⟩,Z1433,Z2254,Z3437⟩,⟨⟨(R u80 Z813 80),Z4140,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u80 Z1649 80),Z2378,Z3733⟩,⟨Z1043,Z1880,(R u55 Z2716 55),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3937,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1120 82),(R u98 Z1950 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z455,Z4010,Z455,Z455⟩,(R u82 Z1332 82),(R u34 Z2132 34),Z3112⟩,⟨⟨Z631,Z4095,Z631,Z631⟩,(R u125 Z1480 125),(R (R Z2297 u47 47) u61 61),Z3525⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4160 u117 117),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u98 Z1739 98),(R u34 (R u18 Z2551 18) 34),Z3817⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3955,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u87 Z1212 87),Z2021,(R Z2908 u119 119)⟩,⟨⟨(R Z511 u66 66),Z4044,(R Z511 u66 66),(R Z511 u66 66)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2195 u47 47) u59 59),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z663,Z4111,Z663,Z663⟩,Z1513,Z2337,Z3615⟩,⟨(R u82 (R Z916 u66 66) 82),Z1795,Z2630,Z3861⟩⟩,⟨⟨⟨(R u87 (R u71 Z334 71) 87),Z3972,(R u87 (R u71 Z334 71) 87),(R u87 (R u71 Z334 71) 87)⟩,Z1256,Z2054,(R u125 Z2957 125)⟩,⟨⟨Z545,(R Z4060 u117 117),Z545,Z545⟩,Z1413,Z2232,Z3324⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z4127,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,Z1545,Z2363,Z3690⟩,⟨(R u18 Z983 18),(R u98 Z1837 98),Z2691,Z3901⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3991,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1288,Z2091,Z3003⟩,⟨⟨Z565,Z4076,Z565,Z565⟩,Z1439,Z2258,Z3462⟩,⟨⟨(R u80 Z817 80),(R Z4144 u117 117),(R u80 Z817 80),(R u80 Z817 80)⟩,(R u34 (R u1 Z1666 1) 34),Z2435,Z3741⟩,⟨(R u87 Z1063 87),(R Z1903 u117 117),Z2755,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1082 18),(R u34 Z1916 34),Z2776⟩,⟨⟨(R u1 Z426 1),Z3996,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1302 18),Z2102,Z3013⟩,⟨⟨(R u80 Z598 80),Z4081,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1444,Z2266,Z3488⟩,⟨⟨(R u80 Z822 80),Z4149,(R u80 Z822 80),(R u80 Z822 80)⟩,(R u98 (R u65 Z1694 65) 98),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3942,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u87 (R u71 Z1167 71) 87),(R (R Z1980 u7 7) u47 47),(R u55 Z2862 55)⟩,⟨⟨(R Z484 u2 2),Z4016,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1349,(R u98 Z2151 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z645,Z4100,Z645,Z645⟩,(R Z1494 u95 95),(R u125 Z2308 125),Z3574⟩,⟨⟨(R u18 Z894 18),Z4165,(R u18 Z894 18),(R u18 Z894 18)⟩,Z1754,(R u98 (R u82 Z2583 82) 98),Z3833⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3960,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u87 Z1217 87),Z2034,Z2922⟩,⟨⟨Z524,Z4049,Z524,Z524⟩,Z1395,(R (R Z2217 u111 111) u123 123),(R u125 Z3209 125)⟩,⟨⟨Z670,Z4116,Z670,Z670⟩,Z1527,Z2343,Z3632⟩,⟨Z951,(R u34 Z1802 34),(R (R Z2646 u119 119) u123 123),Z3873⟩⟩,⟨⟨⟨(R u87 (R u71 Z343 71) 87),Z3977,(R u87 (R u71 Z343 71) 87),(R u87 (R u71 Z343 71) 87)⟩,Z1265,Z2060,Z2969⟩,⟨⟨Z551,Z4065,Z551,Z551⟩,Z1425,Z2241,Z3339⟩,⟨⟨(R u80 Z806 80),Z4132,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1617,Z2369,Z3716⟩,⟨(R u82 Z1007 82),Z1852,(R u55 Z2701 55),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3930,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1094 18),(R u98 Z1936 98),Z2799⟩,⟨⟨(R u65 Z441 65),Z4000,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1319 82),Z2112,Z3071⟩,⟨⟨(R u80 Z610 80),Z4085,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1452,Z2270,Z3495⟩,⟨⟨(R u80 Z827 80),(R Z4153 u117 117),(R u80 Z827 80),(R u80 Z827 80)⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2482 u111 111) u128 128),Z3765⟩⟩,⟨⟨⟨Z146,Z3947,Z146,Z146⟩,Z1197,(R u71 Z1997 71),(R u55 Z2869 55)⟩,⟨⟨Z491,Z4037,Z491,Z491⟩,(R (R Z1366 u31 31) u59 59),(R u98 Z2158 98),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z652,Z4104,Z652,Z652⟩,Z1503,(R Z2324 u111 111),Z3589⟩,⟨(R u82 Z903 82),Z1778,(R u55 Z2595 55),Z3841⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3965,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1226,Z2043,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z531,Z4053,Z531,Z531⟩,Z1401,(R (R Z2222 u111 111) u123 123),(R u125 Z3213 125)⟩,⟨⟨(R u80 Z709 80),Z4120,(R u80 Z709 80),(R u80 Z709 80)⟩,Z1532,Z2355,Z3639⟩,⟨(R u87 Z962 87),(R u34 Z1812 34),Z2670,Z3878⟩⟩,⟨⟨⟨Z353,Z3983,Z353,Z353⟩,Z1274,Z2067,Z2978⟩,⟨⟨Z557,Z4069,Z557,Z557⟩,Z1429,Z2250,Z3422⟩,⟨⟨(R u80 Z810 80),Z4137,(R u80 Z810 80),(R u80 Z810 80)⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2375,Z3724⟩,⟨Z1021,Z1867,Z2710,(R Z3913 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3934,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1113 82),(R u98 Z1943 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u65 Z449 65),(R Z4007 u117 117),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1328 82),(R u34 Z2119 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z622,Z4092,Z622,Z622⟩,(R (R Z1471 u31 31) u61 61),Z2276,Z3505⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4157,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u98 Z1735 98),(R Z2537 u117 117),Z3799⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3951,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1205 u23 23),Z2016,Z2904⟩,⟨⟨Z498,Z4041,Z498,Z498⟩,Z1375,Z2170,(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨Z657,Z4108,Z657,Z657⟩,Z1508,Z2332,Z3601⟩,⟨(R u82 Z910 82),Z1791,(R u55 Z2607 55),Z3858⟩⟩,⟨⟨⟨(R u87 (R u71 Z329 71) 87),Z3969,(R u87 (R u71 Z329 71) 87),(R u87 (R u71 Z329 71) 87)⟩,Z1236,Z2051,Z2946⟩,⟨⟨Z542,Z4057,Z542,Z542⟩,Z1407,Z2228,Z3317⟩,⟨⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z4124,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,Z1540,Z2359,Z3661⟩,⟨(R u18 Z972 18),(R u98 Z1828 98),Z2681,Z3896⟩⟩,⟨⟨⟨(R u80 Z397 80),Z3987,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1285,Z2086,Z2992⟩,⟨⟨Z561,Z4073,Z561,Z561⟩,Z1436,Z2255,Z3452⟩,⟨⟨(R u80 Z814 80),Z4141,(R u80 Z814 80),(R u80 Z814 80)⟩,(R (R Z1654 u95 95) u128 128),Z2379,Z3735⟩,⟨(R Z1046 u23 23),Z1882,Z2719,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3938,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1121 82),Z1958,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z459,Z4011,Z459,Z459⟩,Z1337,(R u34 Z2135 34),Z3113⟩,⟨⟨Z632,Z4096,Z632,Z632⟩,(R u125 Z1482 125),(R (R Z2299 u47 47) u61 61),Z3547⟩,⟨⟨(R u82 (R u65 Z862 65) 82),(R Z4161 u117 117),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 Z1740 98),(R u34 (R u18 Z2557 18) 34),Z3818⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3956 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u87 Z1213 87),Z2026,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z512,(R Z4045 u117 117),Z512,Z512⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2196 u47 47) u59 59),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z664,Z4112,Z664,Z664⟩,Z1514,Z2338,Z3616⟩,⟨Z917,Z1796,(R (R Z2641 u119 119) u123 123),Z3863⟩⟩,⟨⟨⟨(R u87 (R u71 Z336 71) 87),Z3973,(R u87 (R u71 Z336 71) 87),(R u87 (R u71 Z336 71) 87)⟩,Z1259,Z2055,(R Z2962 u123 123)⟩,⟨⟨Z546,Z4061,Z546,Z546⟩,Z1414,Z2233,Z3327⟩,⟨⟨(R u80 (R u71 Z755 71) 80),(R Z4128 u117 117),(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,Z1546,Z2364,Z3691⟩,⟨(R u18 Z985 18),(R u98 Z1838 98),Z2692,Z3902⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3992,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1290 18),Z2093,Z3004⟩,⟨⟨(R Z588 u16 16),Z4077,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1440,Z2259,Z3463⟩,⟨⟨(R u80 Z818 80),Z4145,(R u80 Z818 80),(R u80 Z818 80)⟩,(R u34 (R u1 Z1668 1) 34),(R (R Z2456 u47 47) u64 64),Z3745⟩,⟨(R Z1074 u117 117),Z1905,Z2761,Z3921⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
