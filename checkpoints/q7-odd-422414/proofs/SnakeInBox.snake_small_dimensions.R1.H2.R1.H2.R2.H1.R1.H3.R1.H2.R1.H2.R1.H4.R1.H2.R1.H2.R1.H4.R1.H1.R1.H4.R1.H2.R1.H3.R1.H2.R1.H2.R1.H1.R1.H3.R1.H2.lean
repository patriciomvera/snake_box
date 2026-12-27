import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2505101 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981414) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622097) (lf 972895731106496662) (lf 3227973)) (node (lf 792721505079361672) (lf 66524279136281) (lf 139103053717661) (lf 100065222246416)) (node (lf 120409073885339) (lf 12953460897) (lf 843855) (lf 11678277678)) (node (lf 10773348927599370633250) (lf 5302214727) (lf 1711436585663037500) (lf 12885450816))) (node (node (lf 10134610055) (lf 132503030800529) (lf 123709622509781) (lf 3359067)) (node (lf 7748434236364146507923) (lf 1414163272303001626) (lf 15101264032) (lf 11677319192)) (node (lf 8117414157133615939732) (lf 56630151028807) (lf 132506990739632) (lf 16107462768)) (node (lf 3825606697) (lf 62128917192721) (lf 3350935) (lf 835651))) (node (node (lf 11476885643) (lf 1482805) (lf 121510733373595) (lf 3244397)) (node (lf 47832447049751) (lf 68723839311925) (lf 6913024071) (lf 95667980976156)) (node (lf 53328528793629) (lf 99135754527527676485877768) (lf 68727329415253) (lf 11677777966)) (node (lf 6862972516324592599178) (lf 133605092909203) (lf 3490079) (lf 15369683030))) (node (node (lf 113811198713999) (lf 11437233557518980268054) (lf 68725987057693) (lf 3449251)) (node (lf 32437673631771) (lf 1532087) (lf 15839543466) (lf 100066161770526)) (node (lf 123705863954589) (lf 5436448843) (lf 2039929) (lf 133053121708086)) (node (lf 15906349229) (lf 16443416787) (lf 3424567) (lf 15033221216)))) (node (node (node (node (lf 1204363) (lf 138554572243056) (lf 1204363) (lf 1204363)) (lf 35737416572945) (lf 1777753) (lf 3342663)) (node (lf 1812127763) (lf 66524816023577) (lf 9298154428528259072156) (lf 113259361976336)) (node (lf 6862900449933387776138) (lf 680003) (lf 1974385) (lf 12483584058)) (node (lf 1482921) (lf 113813078204559) (lf 139104664527037) (lf 123158187999296))) (node (node (lf 109962438189190) (lf 32439284441139) (lf 136903762043081) (lf 3539291)) (node (lf 10182981059645553156114) (lf 12685107371) (lf 860261) (lf 548888)) (node (lf 1288047087694561294) (lf 118211393167559) (lf 1666395641519816754) (lf 16644333688)) (node (lf 15637749927) (lf 63228026216531) (lf 3383707) (lf 117661569302606))) (node (node (lf 918828891648401546) (lf 3825639445) (lf 120960977551514) (lf 3285391)) (node (lf 118209782210711) (lf 139100906021021) (lf 62129454243913) (lf 113260167282716)) (node (lf 35736342749201) (lf 15638012041) (lf 139104933028083) (lf 138550143057966)) (node (lf 7315234859) (lf 1089990970819895442) (lf 3227941) (lf 136353804124246))) (node (node (lf 113810124955783) (lf 1396146124410372118) (lf 139103322218715) (lf 3219847)) (node (lf 32437673615379) (lf 1499295) (lf 13429734148748914294828) (lf 113260301500446)) (node (lf 123708011454621) (lf 7315529805) (lf 1693419988130136120) (lf 12482797626)) (node (lf 3288719375) (lf 16443416725) (lf 3391803) (lf 138553498501216)))) (node (node (node (lf 1105927) (lf 132503030849709) (lf 53332287348761) (lf 3359055)) (node (lf 5570256915) (lf 136902151184565) (lf 1585320401323098192) (lf 9664512016)) (node (lf 51131384569877) (lf 1679561) (lf 7584161873) (lf 14362632278)) (node (lf 1876149) (lf 113813011087502) (lf 139104060407996) (lf 131954281152576))) (node (node (lf 2885804043) (lf 63225610002451) (lf 1117012018962530504) (lf 3408225)) (node (lf 17044108140551) (lf 1548349) (lf 1908965) (lf 15033171992)) (node (lf 10805829775) (lf 117661167575174) (lf 134156727894226) (lf 105564793733166)) (node (lf 15637881001) (lf 102158438020455122562727954) (lf 3424537) (lf 13825261646))) (node (node (lf 25840603766799) (lf 12416622771) (lf 53332555817037) (lf 3506547)) (node (lf 963870385950048390) (lf 139100905971869) (lf 136905372803273) (lf 10469818396)) (node (lf 35736342732825) (lf 13893214411) (lf 139104664576181) (lf 113261912113206)) (node (lf 7315365933) (lf 7852433491) (lf 3244331) (lf 15369715802))) (node (node (lf 1187857) (lf 828762948696850582) (lf 139103053766861) (lf 3441021)) (node (lf 50031738740763) (lf 35738222010417) (lf 16980484301) (lf 10604027934)) (node (lf 352291) (lf 15906480331) (lf 136905641107641) (lf 123157785346106)) (node (lf 11879702699) (lf 1540279456911474758) (lf 3350935) (lf 16108003440)))) (node (node (node (lf 2617368583) (lf 132503030849681) (lf 66526426865689) (lf 3408215)) (node (lf 14161207443) (lf 1116998273120780456) (lf 123709890961569) (lf 138548129792016)) (node (lf 121506840682651) (lf 1876173) (lf 16175169768) (lf 15033720928)) (node (lf 56628540137479) (lf 62128917192783) (lf 3260675) (lf 13825065027))) (node (node (lf 5033517067) (lf 133603213631667) (lf 1558296054712647706) (lf 3539297)) (node (lf 30238650327059) (lf 68723839311931) (lf 57731273482279) (lf 16241279000)) (node (lf 1318945) (lf 7047094345) (lf 133605831098546) (lf 119858445107246)) (node (lf 10994466657705893576714) (lf 133605361361107) (lf 3391773) (lf 138552290541646))) (node (node (lf 87420906365067) (lf 16443187381) (lf 68725718605901) (lf 3252619)) (node (lf 84628054144109948558278664) (lf 1581243) (lf 1117020815994978472) (lf 138548935098396)) (node (lf 35736342700049) (lf 13893197963) (lf 9298276040563618513076) (lf 12214640694)) (node (lf 15906218155) (lf 6241820693) (lf 3277107) (lf 136354072559706))) (node (node (lf 44533509398537) (lf 35737953558569) (lf 123709890928797) (lf 9663873040)) (node (lf 102814874558611) (lf 1441187618644951072) (lf 9298240007367613317292) (lf 133051511095326)) (node (lf 1400995) (lf 1695823) (lf 136904768684216) (lf 131953878499386)) (node (lf 792729753094504590) (lf 119311441748167) (lf 3506497) (lf 16644874360))))) (node (node (node (node (node (lf 1138823) (lf 16912449638) (lf 1138823) (lf 1138823)) (lf 62126769446959) (lf 118761685926038) (lf 3260741)) (node (lf 1204243) (lf 35737953542169) (lf 139103053652125) (lf 102264245534736)) (node (lf 120407194820755) (lf 106115557171377) (lf 843823) (lf 12214255651)) (node (lf 1417379) (lf 5302214671) (lf 1711436585662906428) (lf 113262583201856))) (node (node (lf 13355835527) (lf 132504104607889) (lf 136903762043093) (lf 3391835)) (node (lf 15944596496403) (lf 1414163272302936090) (lf 13060754226330580041762) (lf 12214255640)) (node (lf 1302559) (lf 43435608825863) (lf 1990771) (lf 16241279011)) (node (lf 3288670217) (lf 1728595) (lf 3449251) (lf 16107044931))) (node (node (lf 13624369291) (lf 3825639475) (lf 120410684874907) (lf 3309933)) (node (lf 118208171532435) (lf 68723839311917) (lf 6913024039) (lf 100066027552796)) (node (lf 18144022437905) (lf 14564270279) (lf 68727597867061) (lf 131953073193006)) (node (lf 3288703019) (lf 133605361344659) (lf 3522847) (lf 14362132566))) (node (node (lf 113810124955787) (lf 1396146674501828646) (lf 105180088500219139439820828) (lf 3506553)) (node (lf 50029859676187) (lf 1532079) (lf 15839346858) (lf 102265185058846)) (node (lf 123705863954577) (lf 6241755211) (lf 66528305946681) (lf 136351656640566)) (node (lf 1433647) (lf 14832836821) (lf 3506487) (lf 131956428636256)))) (node (node (node (node (lf 1335435) (lf 136355683172466) (lf 1335435) (lf 1335435)) (lf 62126769446953) (lf 53332287348821) (lf 3375433)) (node (lf 3422740499) (lf 136901614297269) (lf 9298167940976408625308) (lf 117657408552976)) (node (lf 8043618172539944263826) (lf 811075) (lf 7584194665) (lf 12885426211)) (node (lf 1876137) (lf 13893189830) (lf 139104597410012) (lf 12885729344))) (node (node (lf 1138699) (lf 63225610018867) (lf 136904298930389) (lf 3244381)) (node (lf 117110136348821) (lf 12550824107) (lf 893029) (lf 13825064984)) (node (lf 1288046537603203086) (lf 113812943986823) (lf 1666395641519685682) (lf 16912449571)) (node (lf 12416589993) (lf 50033618214931) (lf 3178773) (lf 119860592590926))) (node (node (lf 1171471) (lf 7852204085) (lf 120410617757850) (lf 3359091)) (node (lf 118209782145159) (lf 139101174472885) (lf 66527500755017) (lf 117658213859356)) (node (lf 53328528793617) (lf 1663051) (lf 136905641320661) (lf 102266795671606)) (node (lf 4094042157) (lf 1744981) (lf 3260709) (lf 138552827412566))) (node (node (lf 113811198697607) (lf 12416639155) (lf 123709890977949) (lf 3375485)) (node (lf 50029859659795) (lf 1433759) (lf 16980517101) (lf 117658348077086)) (node (lf 123708011454609) (lf 5436448781) (lf 1693419987324829752) (lf 113262180548666)) (node (lf 3154468903) (lf 1761367) (lf 3440955) (lf 835685)))) (node (node (node (lf 1006706695) (lf 97318524493969) (lf 66526426882073) (lf 3162451)) (node (lf 10134659219) (lf 136902151184553) (lf 1585320401323098144) (lf 131951059927056)) (node (lf 85837127537679366701088780) (lf 1745097) (lf 7584161841) (lf 14630469667)) (node (lf 1026919682631073954) (lf 53331750412365) (lf 3162371) (lf 133053792796736))) (node (node (lf 5033287691) (lf 92487031301390908245950482) (lf 1117015867454554312) (lf 3440993)) (node (lf 30238650343447) (lf 35738222026805) (lf 1941733) (lf 1875992)) (node (lf 10671579279) (lf 1646665) (lf 134156727894194) (lf 11677491246)) (node (lf 15637749897) (lf 120410953392339) (lf 3490073) (lf 131955220676686))) (node (node (lf 43432789811215) (lf 12685058227) (lf 68725987057755) (lf 3539315)) (node (lf 31338296188951) (lf 139100905906333) (lf 136905372803241) (lf 131951865233436)) (node (lf 53328528777241) (lf 14698520779) (lf 139104933028053) (lf 117659958689846)) (node (lf 7315234829) (lf 6241853525) (lf 3326251) (lf 14630568026))) (node (node (lf 44531361898505) (lf 1515577) (lf 121510733389981) (lf 3506557)) (node (lf 50031738707987) (lf 11806208974138999439392) (lf 16980484269) (lf 15369224222)) (node (lf 417827) (lf 13758980237) (lf 136905574121688) (lf 12483076154)) (node (lf 97318524510351) (lf 1540279456911474710) (lf 3375425) (lf 16241279077)))) (node (node (node (lf 4764917767) (lf 132504104607917) (lf 66526963769417) (lf 3424599)) (node (lf 12013756563) (lf 1531963) (lf 15101296856) (lf 10469212184)) (node (lf 121508719763613) (lf 1876181) (lf 132506990739632) (lf 835619)) (node (lf 783718705347707014) (lf 53331750412305) (lf 3285391) (lf 14362001475))) (node (node (lf 10403045515) (lf 133602945163411) (lf 1558296054712582170) (lf 3195235)) (node (lf 47830836371475) (lf 68723570860085) (lf 7047274567) (lf 16643981336)) (node (lf 18144022470681) (lf 5436416009) (lf 2007157) (lf 123156980039726)) (node (lf 11745468587) (lf 133604958691475) (lf 3359007) (lf 119861129461846))) (node (node (lf 113809185431691) (lf 16443220149) (lf 68725718605853) (lf 3375481)) (node (lf 84628054252200188107210772) (lf 1581239) (lf 15906660555) (lf 10603487262)) (node (lf 53328528744465) (lf 14698504331) (lf 9150688575524852891828) (lf 15369420854)) (node (lf 12685025453) (lf 7852433429) (lf 3309875) (lf 138553095848026))) (node (node (lf 97317584773263) (lf 35737953558553) (lf 139103322218701) (lf 85771570872336)) (node (lf 120407060603027) (lf 12953559217) (lf 925799) (lf 136350046027806)) (node (lf 1466531) (lf 5436465227) (lf 2072701) (lf 133053390143546)) (node (lf 1450033) (lf 119311441748119) (lf 3522881) (lf 16912449637))))) (node (node (node (node (node (lf 1204359) (lf 133057014022256) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 118761685827734) (lf 3293509)) (node (lf 1812111379) (lf 66524816023605) (lf 9298167940976811344076) (lf 105562780467216)) (node (lf 120409073868947) (lf 581699) (lf 647215) (lf 12215148598)) (node (lf 1482915) (lf 5302181903) (lf 1711436585126035516) (lf 117660629778496))) (node (node (lf 13355901063) (lf 7084346957107568115856) (lf 123709622509769) (lf 3440987)) (node (lf 29139004497941) (lf 1414162721943142426) (lf 133056209641634) (lf 12482723864)) (node (lf 1288047087694594070) (lf 56630687948871) (lf 64329148424243) (lf 16241680498)) (node (lf 7046832169) (lf 50033618231379) (lf 3514795) (lf 16241279043))) (node (node (lf 13624500363) (lf 4094074931) (lf 120960977617098) (lf 3342701)) (node (lf 118209782145171) (lf 68723839311901) (lf 6912794663) (lf 102265050841116)) (node (lf 35736342749209) (lf 15638012103) (lf 112434528969722038816768052) (lf 133052584837166)) (node (lf 4094009387) (lf 981902380739747986) (lf 3178789) (lf 131955757547606))) (node (node (lf 113811198697611) (lf 1396146674501828630) (lf 123709890978005) (lf 3539321)) (node (lf 50029725442067) (lf 1532063) (lf 15168258218) (lf 105563719991326)) (node (lf 123708011454623) (lf 7315497035) (lf 1693419988130267224) (lf 138550679928886)) (node (lf 3288719403) (lf 16443449557) (lf 3522871) (lf 133055940280416)))) (node (node (node (node (lf 1335443) (lf 138554706460786) (lf 1335443) (lf 1335443)) (lf 62126769446929) (lf 53332287348809) (lf 3162443)) (node (lf 5570224147) (lf 136902151184567) (lf 1843297) (lf 119856431841296)) (node (lf 8043618172539944263818) (lf 630857) (lf 7584194641) (lf 12886237248)) (node (lf 1482925) (lf 13893189774) (lf 139104597409980) (lf 15369502784))) (node (node (lf 2885787659) (lf 32439284424723) (lf 136904298930377) (lf 3318163)) (node (lf 1237015) (lf 12550758555) (lf 958565) (lf 14362001432)) (node (lf 88521357582479) (lf 118211393151111) (lf 1666395090623021106) (lf 100067235512366)) (node (lf 11879653513) (lf 63228026183699) (lf 3277077) (lf 123159127523406))) (node (node (lf 17043571204107) (lf 4094074901) (lf 1810525) (lf 3391859)) (node (lf 819742003734659206) (lf 139101174472877) (lf 66527500754985) (lf 119857237147676)) (node (lf 53330676293663) (lf 12175202411205714526218) (lf 136905641320629) (lf 105565330604086)) (node (lf 3288702989) (lf 5973385299) (lf 3309861) (lf 123159932829786))) (node (node (lf 113811198828687) (lf 101717107957911) (lf 139103053766869) (lf 3391869)) (node (lf 32437673615371) (lf 864793395251757214) (lf 16175177933) (lf 119857371365406)) (node (lf 864779649745649808) (lf 7315628109) (lf 136905641238745) (lf 117660227125306)) (node (lf 3154468879) (lf 48934106587159) (lf 3506491) (lf 1876070)))) (node (node (node (lf 2617319431) (lf 132503030849705) (lf 66526963769429) (lf 3342675)) (node (lf 10403111059) (lf 864792845495992488) (lf 1585320401323032608) (lf 133050571571216)) (node (lf 85837127663781805736280084) (lf 1876169) (lf 7583965233) (lf 14631067738)) (node (lf 1368103) (lf 53331750412361) (lf 3187075) (lf 136352327729216))) (node (node (lf 2885902347) (lf 92487031319405306755432466) (lf 1794139) (lf 3490145)) (node (lf 47830836387863) (lf 35738222026797) (lf 2007269) (lf 835608)) (node (lf 10671546511) (lf 5436416071) (lf 134156727763122) (lf 113261375242286)) (node (lf 1400875) (lf 133605092925651) (lf 3522841) (lf 133054732320846))) (node (node (lf 43432789794823) (lf 16443154611) (lf 53332555816989) (lf 3309941)) (node (lf 48932092846103) (lf 7084401006900703232156) (lf 132506789159081) (lf 133051376877596)) (node (lf 35736342732817) (lf 14698537163) (lf 139104933028021) (lf 119858981978166)) (node (lf 11879686315) (lf 7852466261) (lf 3211569) (lf 131956025983066))) (node (node (lf 44533509398543) (lf 35737953558581) (lf 139103053766813) (lf 3539325)) (node (lf 50031738707979) (lf 1441187618913452064) (lf 139104396091597) (lf 10604036126)) (node (lf 811043) (lf 15906611405) (lf 136905574121656) (lf 15369453626)) (node (lf 11879702671) (lf 1540279456911376406) (lf 3408193) (lf 16242221170)))) (node (node (node (lf 4765048839) (lf 132503030833297) (lf 53332287234073) (lf 3490135)) (node (lf 14161240211) (lf 33539064487963) (lf 123709823844512) (lf 10603446296)) (node (lf 6936696433977169445004) (lf 125358554317000) (lf 16175169712) (lf 1335398)) (node (lf 819747502366670982) (lf 53331750395921) (lf 3293443) (lf 14630469699))) (node (node (lf 11476787339) (lf 133603213598867) (lf 1558295504352788506) (lf 3309923)) (node (lf 30238650327047) (lf 68723570860077) (lf 7047274535) (lf 16912449560)) (node (lf 18144022470673) (lf 7047159881) (lf 68727597867123) (lf 11677769774)) (node (lf 11745452171) (lf 133605361377491) (lf 3408159) (lf 123159664394326))) (node (node (lf 113809185431687) (lf 1499191) (lf 68725987057749) (lf 3408249)) (node (lf 84628054252200188107210760) (lf 1581231) (lf 15906463915) (lf 10940039198)) (node (lf 53330676293657) (lf 981897982156300426) (lf 9298262528114529304756) (lf 12214648886)) (node (lf 15906250925) (lf 14564368595) (lf 3359031) (lf 15033213024))) (node (node (lf 720655664502898824) (lf 66524816023607) (lf 123709890863261) (lf 86871082516496)) (node (lf 102814874558603) (lf 12953526449) (lf 925775) (lf 138549069316126)) (node (lf 1859747) (lf 5436465223) (lf 68727329235005) (lf 136351925076026)) (node (lf 35737416622125) (lf 118211661586583) (lf 3547567) (lf 16107044966))))) (node (node (node (node (node (lf 1335431) (lf 136355548954736) (lf 1335431) (lf 1335431)) (lf 62126769446957) (lf 118211594469526) (lf 3342661)) (node (lf 3422724115) (lf 66524816023593) (lf 8265136760400524181660) (lf 9664225296)) (node (lf 120409073868939) (lf 614467) (lf 1648379043114500142) (lf 12482723875)) (node (lf 1417385) (lf 12322785372643846045710) (lf 139104664527069) (lf 119859653066816))) (node (node (lf 13356032135) (lf 1466419) (lf 136904298930391) (lf 3490139)) (node (lf 46731190542357) (lf 12685107379) (lf 827491) (lf 12885426200)) (node (lf 1288047087694594062) (lf 98531217785703672605851654) (lf 1666395641519816786) (lf 16643981347)) (node (lf 11879653543) (lf 63228026200147) (lf 3547567) (lf 16912449603))) (node (node (lf 42333143965709) (lf 7852171315) (lf 120960977617050) (lf 3211631)) (node (lf 118208171532423) (lf 139100906021045) (lf 1908841) (lf 105563585773596)) (node (lf 53328528793625) (lf 15638143177) (lf 112434676543674628493180980) (lf 136351119769646)) (node (lf 3020251149) (lf 1089988771796639890) (lf 3195173) (lf 133055269191766))) (node (node (lf 96217938911367) (lf 1396146674501730326) (lf 123709890977997) (lf 3187075)) (node (lf 50031738724379) (lf 1499311) (lf 1941613) (lf 10603749406)) (node (lf 123705863938193) (lf 6241787981) (lf 1693419988130267192) (lf 105565599039546)) (node (lf 3288719399) (lf 16443482325) (lf 3359035) (lf 136354475212896)))) (node (node (node (node (lf 89070240874630) (lf 138555109113976) (lf 89070240874630) (lf 89070240874630)) (lf 91882494582086001678942224) (lf 66526963769431) (lf 3342667)) (node (lf 3422773267) (lf 136901614297257) (lf 53332555800657) (lf 123154966773776)) (node (lf 1286173) (lf 11953940565911115726914) (lf 7584194609) (lf 14362001443)) (node (lf 1876141) (lf 13893157006) (lf 139104597278908) (lf 12885737536))) (node (node (lf 1812062219) (lf 63225878470707) (lf 9150593986187843240136) (lf 3375457)) (node (lf 17044108140563) (lf 846779546229620890) (lf 1876195) (lf 14630469656)) (node (lf 10805829783) (lf 113263121064070) (lf 134706483716307) (lf 102266258800686)) (node (lf 15637815465) (lf 102158438002440724053245970) (lf 3375385) (lf 15369617486))) (node (node (lf 17043571204103) (lf 7852236853) (lf 53332555817045) (lf 3424627)) (node (lf 963857191810515078) (lf 139101174472861) (lf 108807456308923179341512744) (lf 123155772080156)) (node (lf 18143888220177) (lf 120410416455883) (lf 139104664576213) (lf 12214362166)) (node (lf 7315267629) (lf 6241820755) (lf 3326245) (lf 14630559834))) (node (node (lf 6420178585566483398790) (lf 12282388631) (lf 121510733455517) (lf 3416479)) (node (lf 50029859659787) (lf 1581121) (lf 16175177901) (lf 123155906297886)) (node (lf 1008911880453079184) (lf 14832738507) (lf 136905641238713) (lf 119859250413626)) (node (lf 3154436111) (lf 47834326425623) (lf 3522875) (lf 16107044965)))) (node (node (node (lf 1543626759) (lf 132504104607919) (lf 53332287332377) (lf 3359063)) (node (lf 12013723795) (lf 1116998273120780468) (lf 1585320401054597152) (lf 136349106503696)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 132507057856689) (lf 15033172003)) (node (lf 56628540153895) (lf 62127843434569) (lf 3227907) (lf 138551351017536))) (node (node (lf 5033385995) (lf 133603213615283) (lf 1558296054712647754) (lf 3514795)) (node (lf 47832447000599) (lf 35738222026781) (lf 7047274595) (lf 16107044888)) (node (lf 720663361889681550) (lf 5973352521) (lf 1099011914909499570) (lf 117659421818926)) (node (lf 32438747504683) (lf 118211795902611) (lf 3375389) (lf 136353267253326))) (node (node (lf 43433863667727) (lf 12685090997) (lf 68725718605909) (lf 3342709)) (node (lf 31337759285257) (lf 9298023808194401697964) (lf 1080992018976014504) (lf 136349911810076)) (node (lf 53330676293661) (lf 120410416439435) (lf 136905641074869) (lf 123157516910646)) (node (lf 12684992683) (lf 5973385237) (lf 3162419) (lf 133055537627226))) (node (node (lf 44531361882121) (lf 66524279136309) (lf 139103322218709) (lf 3383707)) (node (lf 120407194837147) (lf 1441187618913386528) (lf 139104396091565) (lf 131951999451166)) (node (lf 1368227) (lf 14832738445) (lf 136905573990584) (lf 12483084346)) (node (lf 11745452175) (lf 1540278906820018198) (lf 3440961) (lf 16643981413)))) (node (node (node (lf 9597689991) (lf 132504104607913) (lf 66526963769369) (lf 3539287)) (node (lf 14161436819) (lf 1414163272303001642) (lf 15101296800) (lf 1335320)) (node (lf 8117288054694580748428) (lf 1630279) (lf 16175136944) (lf 16107044899)) (node (lf 3288670247) (lf 53331750363153) (lf 3326211) (lf 15033172035))) (node (node (lf 13624270987) (lf 6863008549520194945170) (lf 121510733439179) (lf 3309929)) (node (lf 47830836371463) (lf 68723570860061) (lf 57731273252903) (lf 86871887822876)) (node (lf 35736342749213) (lf 7047028745) (lf 66528306159701) (lf 15369355310)) (node (lf 12550758539) (lf 120410953375891) (lf 3440927) (lf 14362124374))) (node (node (lf 113810124972175) (lf 31339772796951) (lf 68725987057741) (lf 3424633)) (node (lf 1269787) (lf 1581215) (lf 15839543498) (lf 95668115193886)) (node (lf 53330676293649) (lf 1679437) (lf 9298276040562678857908) (lf 131953610063926)) (node (lf 12684992653) (lf 14832804051) (lf 3408183) (lf 15369764960))) (node (node (lf 792721505079378060) (lf 66524279136297) (lf 139103322218653) (lf 95667175669776)) (node (lf 120407060603019) (lf 12953526433) (lf 925743) (lf 11677319203)) (node (lf 434221) (lf 5436465167) (lf 1711436585663037532) (lf 138550948364346)) (node (lf 35737416622121) (lf 118761685926086) (lf 3178821) (lf 16241279078))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x816102820d0e61 0x81433f82030d09 0x13ec27e87b0840b 0x1d0403086909023) (w 0x1d02409c4fb09fe 0x1d0a40ac7fd09fe 0x205640a84fb0a06 0x17cc40bc6770b75)) (q (w 0x1ad240dc1251033 0x19dc2f9481d883e 0x1f8c20f86b6903f 0x3c40924821900e) (w 0x209601e806e9047 0x17ea413c0610719 0x20a617c85fb8b4e 0x2076400881d0fc1))) (q (q (w 0x170417c85a50bf1 0x20b6330865e9057 0xbe42b3882f8bee 0x20ce07887709063) (w 0x197c41ac6610c65 0x20de0a684968cbf 0x20e63e980f10eed 0x18ba41dc8170c5d)) (q (w 0x19dc2f3483d8cee 0x1ab241fc62f0bcf 0xd542224841883e 0x2116010838e9087) (w 0x1ac22e1c5a70b85 0x115436948478826 0x30441148498faa 0x1b4a426c14d1097)))) (q (q (q (w 0xc7c1c7484f856e 0x214e078812690a3 0x5243474855829a 0x8f40074857829a) (w 0x199c2eb423d82f6 0x60411985c50baf 0x216e13e826290b3 0x4a242ec2590abd)) (q (w 0x8fa42fc1470166 0x179c2f9486184a2 0x1e24234879690c7 0x13ac28c48658f0e) (w 0x21a62a4853490cf 0x4a2435c4eb09bd 0x18c2436c2f71032 0x15ca437c66d0cde))) (q (q (w 0xb7436f487189a2 0x1c44007487385be 0x21de2d4866a90eb 0x17e443cc6370c69) (w 0x178243ec49510f7 0x21dc2dd45a38b46 0x21fe41d84948bc3 0x2206336866f0be9)) (q (w 0x220e07d80ff001d 0x18bc442c6770c41 0x22262d285ec910f 0x16f42f4c66f0bd1) (w 0x222644486269117 0x223638488830edd 0x3f438ac715001d 0x3e6446810101f2))))) (q (q (q (q (w 0x3a07ec8850cd5 0x1c64007470d8e1a 0x1c26384800e8e33 0x173c18785a10c0d) (w 0x11ec23b831c911b 0x224643d82f6911f 0x12cc25a82d50b19 0x42a449c18f0322)) (q (w 0x1772085c10d0012 0x20bc2b4410d8cee 0x225e08685f2912b 0x89c150489984ce) (w 0x22762d285e29137 0x186a44fc5c104ce 0x228e2df88a18cc2 0x19dc30b48a587ea))) (q (q (w 0x16fa454c65b114f 0x1c1400748ab8b46 0x1d4c13e87c88e0b 0x11c418e48ad8f0a) (w 0x1d4c2078762915f 0x229c31748b18eae 0x22d6337866c9167 0x185a2d2c5a50b81)) (q (w 0x9f43f345c1903e 0x176245bc7570f12 0x166e2e582350b36 0x172e3e087110325) (w 0x1632388c5ff061d 0x173a45cc4b3096a 0x181c2d0c1810b42 0xfd2124c30f0492)))) (q (q (q (w 0xd5c22445cf8c2e 0x22ee2a485768c2f 0x22f63c180630e19 0x177a45fc09b001d) (w 0x152429948c18bd2 0x184633b86109187 0x1864462c66f0c45 0x2326194838e918f)) (q (w 0x1472465c5490ae5 0xfc03748cd89ea 0xc72467c38f0716 0x234624f838b06de) (w 0x1b7c39b88a50251 0x1bd428086e891a7 0x235e1d487d291ab 0xadc36c48d98ffe))) (q (q (w 0xadc36848db8572 0xadc3bd48dd8eee 0xb143a448df8daa 0x14143c148e18d82) (w 0x20ac09448e38e62 0x239e380800e91cb 0x23a63d485010f85 0x23ae25784b50a61)) (q (w 0x66a476c3b70805 0x384368419b82ee 0x15d2477c7770dea 0x147a478c4b1096a) (w 0x103c3a348f3868e 0x78427148f58e6e 0x62414b48f783ae 0x198432742978532)))))) (q (q (q (q (q (w 0x192a2f5c5eb0533 0x220417a464f8cee 0x192a47dc58311f3 0x30c007464b90ee) (w 0x199c2c94877818e 0x60400085c511fb 0x14fe29f856891ff 0x1bea480c41f0ad1)) (q (w 0x19bc32649038a7a 0x24160fd851c8c9b 0x1ab2481c9030df9 0x164c000490784f6) (w 0x941c745938b2a 0x242629e852a8b2b 0x1aea485c3df0915 0xa8a486c27b04fa))) (q (q (w 0x9f4398490f90c6 0x9ec3a549118e5a 0x169e2d385ee9227 0x24022f7c4e70b09) (w 0x12bc25249018502 0x179c33544a582fa 0x245e1aa8390922b 0x163a48cc4eb09c1)) (q (w 0x98a48dc53b0562 0x13ac2c548c19182 0x247e13e86e4923b 0x22ba490c22f0a59) (w 0x248e22288af88da 0xa82492c89704c9 0x139c28c4927845e 0x24ae1f385909253)))) (q (q (q (w 0x184e2ff86670c25 0x239a306c6670c19 0x112a333c06900da 0x154c2c7492d86aa) (w 0x1d0c1008692925f 0xa043ca4931840a 0xca4210831c9267 0xcba49ac4070806)) (q (w 0x101c20189378686 0x109419484049273 0x24f61de844a9277 0xc7249fc03b0719) (w 0x1194222494188ce 0x251623384449287 0xc724a3c2bf0d8d 0x1b41c6494987c6))) (q (q (w 0x2536194838a9297 0x22f63c180691179 0x111a4a7c3430805 0x6bc26c495186de) (w 0xc7226cc5190a3a 0x101a4a9c421084a 0xf8c2234955865a 0x10b418e4957863a)) (q (w 0x256e1ef831c92b3 0x15cc2bc82590ab9 0x250623289408abb 0x135a4aec4130ad1) (w 0x135e2b985770362 0x161234fc69f001d 0x17fa2d4c5a90cd6 0x17fe187800111fa))))) (q (q (q (q (w 0x162a446c88d0301 0x9ec35048fd87ca 0x264068495f8e5a 0x2246448849281a3) (w 0x100a4b0c3a1092d 0xd4c2244963877a 0xd541c5447188e2 0x259e234858e92cb)) (q (w 0x6c62b981b10aed 0xbe24a7c94f080d 0x1d1c4888265112e 0x6024b4c72d0e62) (w 0xaa42c6459b8b36 0x25ae45183f28553 0x25b6092883b0925 0x4924a8c9510895))) (q (q (w 0x19bc2de496f816a 0x25ce445812692e3 0xa8a4bac16b093d 0x109c20149779116) (w 0x994455812892f3 0x25f616282f492f7 0x18824bfc89505e9 0x125a2d4c4370b52)) (q (w 0x188a4c0c3f51166 0x10ec411897192e2 0x131c28f498381e2 0xa2417c856b03f6) (w 0x25662158958930b 0x49c4c3c83b092d 0x262e07081249313 0x4f633c813d0d35)))) (q (q (q (w 0x20403f801f0051 0x2636229843a803f 0x124a021c043127d 0x263e21c8887910e) (w 0x189c29386370ca1 0x167c2f8860e9323 0x137a4c9c001069a 0xe3a4cac35109e2)) (q (w 0x51c350499780be 0x99444e861c9333 0x22ae4558264913b 0x13ac3a4499b824a) (w 0x267e2778192933b 0x15dc0d884d704a2 0x186c41a84929343 0x178c2628268906b))) (q (q (w 0x268e06086350c6e 0x26961f988a30251 0x4924c3c9870249 0x269e06088a5914a) (w 0x1a820d3c1a70335 0x26ae33f89a982b6 0x26b6229899d1029 0x16ec33b862f0926)) (q (w 0x18c424945bb9046 0x1b7c2dd872e935f 0x1d2416486c08b77 0x173a4d8c45308aa) (w 0x173e31789a30cee 0x124a4d1c0b50d41 0x1b7a2e7c0c10b9e 0x107c35049999332))))))) (q (q (q (q (q (q (w 0x181e303830e9367 0x124c1fa80d30d41 0x197431886190ad2 0x114c2bf866d0cde) (w 0x34e29d854f0e92 0x26d6398815d0d41 0x100a4dbc4130d41 0x108c29a89b984de)) (q (w 0x51c2dd49bb8a96 0x126c39d49bd8dbe 0x270617089bd137f 0x1a844e0841f137d) (w 0xf9c20180ad0192 0x263a064c74707ca 0x17c430a83af135a 0x2c405780010b3e))) (q (q (w 0x1ccc35089bd028e 0x3c41f583cb0dfe 0xac174872f0dbe 0x1cfc13789348057) (w 0x1cec4d9802a8163 0x8ec11c800f0162 0x26ec3a380c90a6a 0xae18b85230e02)) (q (w 0x2c60d8899f09ad 0x2c2064c8610aed 0x100c04b80c9046e 0x2c62a584230a6a) (w 0x19bc32e89010d41 0x139c229857f0cda 0x153c3a4853b0e5a 0x8de1f283e7137e)))) (q (q (q (w 0x994249883d0bb9 0x20f605981470473 0xbd44cfc8810b09 0x1cc24d6c2b902ba) (w 0x1cbc4d689bb90e6 0x114c41e86df05ca 0x139c40a84eb0e92 0x10243508281044e)) (q (w 0x26f611b85350e5a 0x1cc4488814d0471 0x1d2422982d90e5a 0xe3211cc81509d6) (w 0x16ec0a5867f00b6 0x8e611386df0472 0xb9439889ad0e5d 0x13ac3a4845305be))) (q (q (w 0x8e43508281102a 0x100c056872d09ce 0x100c04b800f1366 0x1d1c11b8535137a) (w 0xac380873f0162 0x18c1c642398e72 0x24d404b800f019a 0x8dc29a82390e76)) (q (w 0x1c0401580b10e8e 0xae39c83170e7e 0x15fa058c3310715 0xae4397423790de) (w 0x1a822ddc7310473 0x15aa4dec72d0502 0xac05849c18502 0x2c628087408057))))) (q (q (q (q (w 0x18724e1c4110d41 0x6fc11e461d8c6e 0x271e2808734938b 0x1612015c7410056) (w 0x1cbc15f82a1122a 0x89c04d800f020e 0x1c0444186c101be 0x11b41f387490a6a)) (q (w 0xac2258445089a 0xd64007402b89ce 0xffc201832f012e 0x12fc1f78268820f) (w 0x159421b872d01a6 0x19742ef86210476 0xd643378677001e 0x15fc39a866d0cd6))) (q (q (w 0x139c38084530a02 0x14e4113853b0696 0x153c3a4854b0e8e 0x1b7a1f7c4db0a62) (w 0xfbc4df446d85ca 0x1ce43a083e707ca 0x1d1c4db84db0a62 0x1cdc26d85310a96)) (q (w 0xd6c45f844687df 0xf941f3810707de 0x136c38085310a72 0x17f42f2402b8056) (w 0xffc012840287df 0xe34011838a897f 0x220e4e187368bcb 0x255419680210721)))) (q (q (q (w 0x21cc17285ba917f 0xb6c2dd49b78dbe 0x179439a45bb85c2 0x272601587410a02) (w 0x19742b284bb01a5 0x114c2bf866d0cde 0x1d242a587470a76 0xf943a089bf0a9e)) (q (w 0x23d44df40d387ce 0xf9c25f873701a6 0x136c29883e50a96 0xac27387391392) (w 0x34e15f82a08057 0x2724336c355138d 0x127a015c7410056 0xcbc1ff49bf8272))) (q (q (w 0x17c36f49c9897e 0xcc24e6c67f1397 0x49a4e7c38b0bca 0x15e24e8c4951076) (w 0x13b440a49d3851e 0x1cfc01589d5863a 0xf44e281c08057 0x275e213849a938b)) (q (w 0x271a4ecc4090935 0xc741da8741139e 0xac39f881509da 0x19fc0a586de93b7) (w 0xe3c007805d00d2 0xc7c192873506b2 0x268447a849307e2 0x19dc337862f0c32)))))) (q (q (q (q (q (w 0x114c21b86210c46 0x14cc40a84eb0e92 0xed41ee83e10e6e 0x136c1b8831d0776) (w 0x1cfc38089db0696 0x1cec3a0802b0746 0x188e06081248777 0x1ce439f83b913a9)) (q (w 0x126a1ddc02b0776 0xa2435049a186ea 0xf741ef849a93ab 0x205427689db863a) (w 0xae015873f0776 0x151c302862d0ca9 0x22841f943bb861e 0x15da4efc63313bb))) (q (q (w 0x13f439a49e184d6 0x1806300830e93c7 0x10dc4f2c34b139d 0x186e30d86610c4a) (w 0x26624f3c5490b15 0x273a43bc70110ee 0x27a618e899986a2 0x160a4a2c3531289)) (q (w 0x3c421d49eb8a76 0x1816302830e93db 0x14c429c82550abd 0x27c648882f493df) (w 0x64c4e2854d0a69 0x146428e84d303aa 0xd44271838d0bca 0x51c0ae89ba938b)))) (q (q (q (w 0x27d621389c893e7 0xac38089c5138d 0x205439f831d0e82 0x5340af89cc938b) (w 0x1cfc01584d8939b 0x27144fcc81513ef 0x184e309830e938b 0x138c0df826f0191)) (q (w 0x12fc04b8107001e 0x41e38084230806 0x6fe39782e10e59 0x1cc2137c0f10b9e) (w 0x9bc43989b705ee 0x19dc2fc8621131a 0x124c31a862f0c6e 0x88c33f426f88a6))) (q (q (w 0x173e0a6814b0e62 0x18d62e788731369 0x188413283ed086d 0xbe42f986770bba) (w 0x9ac17e872d0e62 0x9bc204857704e6 0x273c0fd834b0c6a 0x2054113854b0a3a)) (q (w 0x114c01587410e6e 0x189a137c741138e 0x222421d43ed8c6e 0x23dc073834b0542) (w 0x6c436081930e5e 0x12041588253054e 0x279c2c6844d07c6 0x89c2a5873f0e02))))) (q (q (q (q (w 0xa9c1378748854f 0xa52137c73b0056 0x944135851d05fa 0x256426b81b10aee) (w 0xac39f810704de 0x27142a58535062e 0xf8c4f080c8820f 0x112c22282ab0136)) (q (w 0x11b439740c989c6 0x1c0433680c884d7 0xac08387390e82 0x3264e2854b0a6a) (w 0x992083c81f0c41 0x136440a426f8182 0x32606489f8854f 0x9ae07180e704d5))) (q (q (w 0x138c155c03d0719 0x11b64f986a085fb 0x3c4249883f0541 0x1141ae45dd829a) (w 0x1cc21aec4e109be 0x11dc2c5462193aa 0x30439646278a9e 0x127c1f184a08c6b)) (q (w 0x19de263851a8cdb 0x1592380c88f0b15 0x24542c1481f898e 0xa361468576907f) (w 0x26d6064873f13b5 0x7022adc4b50ab5 0x5dc0ce41c182f2 0x67625a855882ef)))) (q (q (q (w 0x217211fc17b047d 0x12d42af4559896a 0x204e40988108abf 0x218227cc4b309f1) (w 0xbbc498485d82f6 0x199e031866690c3 0x133a0dcc1710371 0x12b42a344cf8952)) (q (w 0xd36183834c8a8f 0x8d22a2c4ad0a89 0x5cc119423582e6 0x13a625584e88467) (w 0xeba1d8c3090761 0xc1419343af8612 0x128e0ba84a2864f 0x264a42cc17310b1))) (q (q (w 0xc444684931860e 0x16762ce800091a3 0x22cfc59f0001 0x166400045978b2e) (w 0x16662e281808003 0x6022e2c5c70301 0x17340c045c78b92 0xc3e301830e8303)) (q (w 0x141a1a0c60b0681 0x19bc2dc45078c8e 0x16c633085b08b73 0x16d22d9c6370b65) (w 0x19a431d45b58bfa 0x171633485c48b93 0x171a2cbc6590b2d 0x196430045c78cb2)))))))) (q (q (q (q (q (q (q (w 0x632480008b9b 0x1672187c649061d 0x18b4302459d8c5a 0x174e2f885d28bfb) (w 0x3a2cfc5f10b3d 0x5f40074185830a 0x5e60bc800e82fb 0x3a0bdc17b001d)) (q (w 0x1b7400741838306 0x180638e800e8be3 0x3a301c725001d 0x1ca400746058e42) (w 0x1e0038192801f 0x64a005c00b0325 0xc2c251400d801a 0xecc4a14193894e))) (q (q (w 0x182e18c88d08947 0x1d0439f89e9138d 0x239a316c9b5062e 0x179431bc38d007a) (w 0x140439a835109c6 0x26d406483c10e82 0xc7c1c5463b8056 0x18b631d862c8c8f)) (q (w 0x34a31dc5e90541 0x9b442e40d381ce 0x2c003817a84db 0x1966144897c8c93) (w 0x27e1e2809f0a65 0x1c02330c3750a39 0x13d426c466989ea 0x132c266888c8cdf)))) (q (q (q (w 0x1b7617486de8997 0x2dc36f82e90e59 0x1c861f980b50e3b 0x176a392c971024d) (w 0xae415045db8b3a 0x15a445483f28e53 0x250e1a789ce91a3 0x14e231dc63b0b79)) (q (w 0x10f24c9c53307c2 0x49c36f49b5918e 0xae414482f4938b 0x1a842098984938f) (w 0x267c17b49d58e62 0x278604c83c493b7 0x11f44fcc167093d 0x8e6170823893f7))) (q (q (w 0xbe44fec82f0ad5 0x14640fd84c713ff 0x1c4734a018a3a 0x14d2501c00b001a) (w 0x281e1138a058746 0x25ba504c04b024d 0x1a843608a0b81c6 0x2772506c13902d2)) (q (w 0x18d24eec5bf0826 0x1cba31ac87305b6 0xbd436082b90202 0x3dc36f410192fa) (w 0x4040a881450d82 0x139c2bf40f78512 0x283e2fd82f48203 0x2d421c88c707e5))))) (q (q (q (q (w 0x15fa508c3a90826 0x136427381250bc2 0x1cdc4e48935015a 0x1b7c35080e31422) (w 0x1d1429e83df02ca 0x1b0425081390c5a 0x1ce423b874908f2 0x1d1c40a844d08ca)) (q (w 0x178639f831d07c6 0xbd2508c26b0871 0x160c33a85fb0c42 0x14f42f0873111c2) (w 0x128409c862d0e8a 0x113423b874908f2 0x1cfc18e83e30e8e 0x188605b88d08bc3))) (q (q (w 0x9ac4be81070871 0x128409c82ff0e62 0x25f2468c3a904e6 0x4bc39886df1036) (w 0x2b409c826b05fe 0x1cdc4fa89350942 0x1d142bb827311a2 0x1ce41ef844d0c5a)) (q (w 0x1b0423b874908ca 0xc741f383e308f2 0x280a232c5e10e7e 0x178639f82910526) (w 0x25bc468c9710871 0x59436f86a101c6 0x149421c49358272 0xbd2069c58301a6)))) (q (q (q (w 0x170417c49f59032 0x104c14480b507e6 0x81439886a10dbe 0x4e40b3816902c2) (w 0x17064f18742840b 0x266a4f1c4650935 0x1cbc0598a13845e 0xb64350872d137a)) (q (w 0x26f609c887305b6 0x13e2164c2c90b1d 0x137c2728a1583b2 0x17ec32c86a0942f) (w 0x116c16285830cea 0x196609c853d0e62 0xea450680b513b9 0x277635081650dbe))) (q (q (w 0x1c8244ec22f1139 0x127a390c5f3114e 0xa043104a0d88ca 0xac439082f48c43) (w 0x1cc43a482890b1e 0x1b0409c89dd0cb2 0x28343a183a9040a 0x10841f287370d42)) (q (w 0x1cfc18e89e30812 0x18b43a2874708ca 0x25fc11c872c840b 0x8e6144853d0c42) (w 0x190a32cc4eb06b9 0x744390c4e90bfa 0x286626085268e87 0x8e44ce4a1b87e2)))))) (q (q (q (q (q (w 0x277439882891402 0x108439b86a10752 0x283409c89e30812 0x1d1c39f831d040a) (w 0x239a102c62d0e8a 0x12c4284239807e 0x254473442187ea 0x239a428c403097e)) (q (w 0x110e22180430bca 0x267613285250ad1 0x127a2e0c8430b81 0x3da4dec0df137a) (w 0x26f43988289112a 0x111c48e87490a7a 0x20b42f9898481ef 0x170244ac5bf102e))) (q (q (w 0xf741f286a101ee 0x81439c89e30812 0x1d1c232873f063a 0x24c207bc62d0e8a) (w 0x10ac4f1420586ca 0x3de07b873f063a 0x1122215c0df088d 0xd5450b446581be)) (q (w 0x26f61d184028b83 0x9cc4f1c53b0aed 0x116c07380d2941b 0x38c22d843881a7) (w 0x287612d8590942f 0x189212dc25b0ab5 0x96c2c842998532 0xdbc26f425b8b16)))) (q (q (q (w 0x280e39f8a02943f 0xeba510c1571121 0x26c42c843af8c26 0xdf42484613889a) (w 0x2314450863107e2 0x22cc1f849b18c4a 0xdec1c084911167 0x26c61d489b1086e)) (q (w 0x288e24084830639 0x10ca512c1db0b21 0xf8c47e4a27862e 0x28a64f9849291fb) (w 0xbd2515c8fd04b5 0x2641e44a2d82ba 0x13a2517c40507fe 0x28c62bf858303a2))) (q (q (w 0x24a2320c64109d1 0x28ce2b2857f098e 0x60251ac3450a31 0x88c28f4a378586) (w 0xc741dc80c89473 0x3ec4734a3b8e7e 0x13b41a984de947b 0xf941a18432947f)) (q (w 0x29060628535080e 0x2442521c4eb1469 0x28e42e786dd8dba 0x15942b484c70a3e) (w 0x173e2e7851c948b 0x291e49e80ff0915 0x160c524c86f0925 0xbd443d84929497))))) (q (q (q (q (w 0x17f43218a30949b 0xc441898a469463 0x291e1de80c906b6 0x28824efc9df0925) (w 0x11b42494a21856e 0x289e1888a26949f 0x492528ca3507fd 0xd1c4334a5390fe)) (q (w 0x29462758a5114ab 0x295e1ae852f0b19 0x2966224809d078d 0xc5c2338353128a) (w 0x14d406f889a94b7 0x2d41fa4a5d888e 0x29864a9849a94bf 0x14aa4dec0ad1379))) (q (q (w 0x20b45194a638746 0x64c2934a33916a 0x299e52a84a094cb 0x96a508c8c51421) (w 0x13d412d4a6989e2 0x10244d183f294d7 0x26f64de84389347 0xc72536c4eb1401)) (q (w 0x2852237c47308de 0x11ce26f84e506ea 0x28562e385d10371 0x1254437c86f0b09) (w 0x162e27a858a94df 0x100c538c0c311cd 0x136c28c4a73897e 0x29de276851894eb)))) (q (q (q (w 0xc7253cc4ed09bd 0xc7253dc55d09a2 0x157253ec4290846 0xbd253fc31309a2) (w 0x283615c8583141a 0x1112540c0e10545 0xae417a4a5994b2 0x2a1607d84469507)) (q (w 0x1642543c2b905ed 0x11a424d4a89859e 0x2a360d5851e9517 0x2a3e28c84ef1406) (w 0x15da4dec9bd0249 0xb4c2c84a918516 0x6ac2bc4a9389e6 0x2a5627584d30a36))) (q (q (w 0x3da54bc1d50449 0x137a54cc313062e 0xdbc4eb4a9b894a 0xb441698a02953b) (w 0x2a8615c8890953f 0x1b02551c0f10dbd 0x2a9622684551526 0x124a553c2b50b31)) (q (w 0x153454845cf8b9e 0x2aa645789e69523 0x1192555c0b30249 0x24a42bf4aad889a) (w 0x1632494c4530cd6 0x27c2984aaf89ee 0x2ac61a58646813f 0xd442528a791029))))))) (q (q (q (q (q (q (w 0x34e15f80d29567 0x1cd439f8ab314f9 0x2ac421b4ab58162 0x2ade453888507e2) (w 0x102455b862f149d 0x2ad439b83a90e6a 0x2962527c7450162 0x17062e08473062e)) (q (w 0x112c06f81331389 0x170c45383f10746 0x12c24986390c5e 0xe2c1c6831f08da) (w 0x1cdc20480b10e6a 0x293c39c8355156a 0x271639d80b10e6a 0x293e1c58343139d))) (q (q (w 0xc9a55ac3dd1085 0x167c4988609061a 0x10e400d80370112 0x6e1f983f1086e) (w 0x1b7c33380c311d9 0xca4025831d10a6 0xde39f838b071a 0x3c41d18a730dbd)) (q (w 0xd2c1ac898d086e 0x18bc2e18885006e 0x2c439a84930c72 0xc360ec81c08113) (w 0x139426f82d9007a 0xe344e684a50e62 0x12c42f86a0864f 0xb0c47f4609871a)))) (q (q (q (w 0xbd411581970332 0x1a844af883d04ce 0xe8c2018741015a 0x3ac304834b086e) (w 0x1b7c39889bd01de 0xb8417282d90e5a 0x17ec2e183ef110a 0x22431c862f0e5e)) (q (w 0x1bfc399873d0926 0x2263a280b10e6a 0x2c439a8ab308da 0x23b653886de907b) (w 0xa920cfc19f1119 0x1834292834d0072 0x10e41b087111462 0x199a446c0f11306))) (q (q (w 0x2b444686df0186 0x2c439a87330e7a 0x10e43338aa2911b 0x223420183a3076e) (w 0x22d43178495066e 0x16f440b85e9118a 0xc741e5838d006e 0x2c439a838b0652)) (q (w 0x155c2bb40378e7e 0x86c2f08a030ccf 0x83c2e285d48bc3 0x99c1618197041f) (w 0x16fc45a85a30b0a 0x182403888e50b7a 0x1cc4350827b0166 0x90439686df00de))))) (q (q (q (q (w 0x280c17082e505b2 0xf427381d90e5e 0x139426f84d3006e 0x1d04252881509f6) (w 0xe342f283270096 0x20f43a286ff0e7a 0xde05887351566 0x14942ce8a3711f5)) (q (w 0x3bc00c81970456 0x217c1338265086e 0x205c0868885137a 0xabc26e851c80e3) (w 0xbd417c82b103f6 0x20c04b80710be6 0x2b406686a112be 0x1cf420184bf10a2))) (q (q (w 0xd641a586ff0e66 0xb8439680b10e6a 0xb6439882e50dbe 0xcb4422840480e3) (w 0x260c038872e8457 0x2b406186df10ee 0x8ac47383b70806 0x1d0440a8a7f063a)) (q (w 0x2acc01b834b06b2 0x1d1405887350e7e 0x2a3c40a40378e92 0x15cc2bc855d0aae) (w 0x135a01bc73f006e 0x13ac18e80718aa6 0xca425284df09e2 0xc4c03843278716)))) (q (q (q (w 0x154c15481c080e3 0x1344270831d03aa 0x205443384eb0a3a 0x2acc1938359094a) (w 0x2c439a80370e7e 0xaa61f0831c806f 0xc9e02e805b11cd 0xde4e280370e75)) (q (w 0x135e388860d0699 0x1cd431789c3156d 0x104451445c58752 0x2c42e285d58d42) (w 0x13ce279858c8b8b 0xdc39b85c50e89 0xf8442140378e76 0xab422545c587ce))) (q (q (w 0xf447381c1077e 0x764156c22b071a 0x1cdc1aa84df09ca 0x182639c80b10e6a) (w 0x29642b985870ab9 0x273c1c58313068a 0x1cfc252835509be 0x1ce4252860907d6)) (q (w 0x271401b80b10e6a 0x157609486de806f 0x276a2e0c3550b81 0x11bc224460991c2) (w 0x8409488ec8c1b 0x10dc1d18407015a 0x2b409a855c8e7b 0x29a418e455d8096)))))) (q (q (q (q (q (w 0x6e1d4801a907b 0x18ca40fc81f1251 0x211624986311466 0x14f420486a113e6) (w 0x295426c48518e8a 0x1cfc428874909d6 0xca4517488d8e8e 0xaac27248ed8626)) (q (w 0x222498c3591253 0xedc20189b310ee 0xc743a4893111ce 0x8ac26c84ed09d6) (w 0x2c439a87470e7e 0x2234476888d094a 0x22639c80b10e6a 0x286a40fc65b103d))) (q (q (w 0x14f440f88a70c9e 0x172453248778752 0x21dc40f85070c9e 0x141e1d485090a7a) (w 0x1b7c43982e91221 0x196c26385cf0ad6 0x13ac55b88670c5e 0x23d41d485070e92)) (q (w 0x1ce440a80890e6e 0x1d1401b87470e76 0x2ad2044c0b10e6a 0x2144156450787c6) (w 0x13bc275874906aa 0x1cec25284df09ca 0x2241aa80370e8e 0xab640a80b10e6a)))) (q (q (q (w 0x124c4d48a450cfd 0x19cc3388879105a 0x13ac3a4853d0afe 0x23d425284df09ce) (w 0x2241aa8815055a 0x1d1401b87470e76 0xbe201bc0b10e6a 0x29e2044c56b0a26)) (q (w 0x27422142ad86a2 0x110e1aa88430892 0x124a2e4c53d0b05 0xc4c24345cf8cbe) (w 0x81c10585a08cbf 0x82e0608128840f 0x216240fc3a9156d 0xd2c1c642438486))) (q (q (w 0x21de19480c890a3 0x19562fe86550a89 0x27a446c36f1291 0x122a488c57f0a76) (w 0xc441898a47147a 0x32442188bf0896 0x1952245c3bd06aa 0xe32127c24f07aa)) (q (w 0xc9c47388bf86b2 0xf0406284029263 0x1614127857e937b 0x21de43b83fe849f) (w 0xc9c1c7832b1261 0x270e1a8838c9263 0x1cfc4988327063a 0x3241fc838a864f))))) (q (q (q (q (w 0x1cfc53e842906a2 0x322498c0b10e6a 0x139c48849c587ba 0x293c28c835509b6) (w 0xe2a488c31309a2 0xfc418e831f06a2 0x244406483a307ba 0x18bc31888a7116a)) (q (w 0x1cdc2ea87370e7e 0x1cec49880b10e6a 0x17563a48815006e 0xac271822b0c6d) (w 0x253431bc8770782 0x18bc44284370696 0xc9c33f89a90926 0x1ce41d183b50782))) (q (q (w 0xdc39d848b10ee 0xc9e2ea80b10e6a 0x2a3a488c3111331 0x24c62b985790a9a) (w 0x18bc1c789cd0925 0x186c1f88ab7063e 0x1ce42f087310e6e 0x28ec18e83a30a3a)) (q (w 0x134426980c90056 0x1cd439f89111262 0x1cec2ea83270162 0x18da015c815006e) (w 0x24c447384d106b2 0xc9e43b83c10456 0x2c439a87470812 0xdc39d802b1106)))) (q (q (q (w 0x1cc2015c8150e8e 0x7ec15882fb1122 0x13d44f9851d0b1a 0x102439f8a7d0d42) (w 0x295447e831c85f7 0x20a431c45d589d6 0x1cfc48885d48bc3 0x2c439a854905f6)) (q (w 0x2c4193873485f7 0x24741ef80c8864f 0x152439f8911063a 0x15242b984d1064e) (w 0xac058873505f6 0x205401b873b0e8e 0xac2b08a268057 0xc741da80c885f7))) (q (q (w 0xd2c39e43278e7e 0xe3c1c5804b007e 0x122c39c83270686 0x221439d86a113e6) (w 0x124c31c862f0b86 0x1cec17d86a113e6 0x10240588735006e 0xd1c53a89ee85f7)) (q (w 0x2adc1d180c90626 0x1cd439f83550e72 0x18bc52784090162 0x205401b873b0926) (w 0x1cdc20480b10e6a 0x122e015856105f6 0x26aa217c9c5085d 0xe3c4e687311472))))))))) (q (q (q (q (q (q (q (q (w 0x122c2178343068e 0xdc39d80b10e6a 0xbec0158561102a 0x18dc1a8832685f7) (w 0xe3c11c838a864f 0xf0419383290456 0x8e6058873510ee 0x160a193c56113ed)) (q (w 0xba44f8442f8572 0x122e39886df136e 0x21cc31a84210251 0x3c406081be8843) (w 0xd5409381290e72 0x6fe1c7838b0096 0x7ec39685bb05ed 0xd141fa851f0182))) (q (q (w 0x1cc424581bf063e 0x2c439a87490842 0x229c31c85c30bf6 0x23d439b84930c5e) (w 0x8e611c83270ac2 0x3c421d89710255 0xbec2368238864f 0xac40a80370e76)) (q (w 0x8e627584d8806f 0x101217dc5610e7e 0x18e42e1855d0baa 0xca41c789b30926) (w 0x1cd417d83110e7e 0x6fc36e448b8162 0x1cc4058873514da 0x170c31788a70842)))) (q (q (q (w 0x158447a84930c72 0x2c439a848b0e6e 0xdc23682fb1486 0xae39d88150056) (w 0x6a01bc36f12b5 0x124c31788a7110a 0x6fe22684428037 0x1cec01584530e72)) (q (w 0xbee3a480b10e6a 0x2c439a81bf0055 0x10861e18a84837f 0x137c27083590381) (w 0x11b62758aa50c26 0x1cec39c84a5102a 0x2c439a802b05f6 0x157618b8a6a8917))) (q (q (w 0x219a245c1bf0915 0x14bc54f80c909aa 0x11b4275891d0b22 0x205422a86c1089a) (w 0xac17d848b0e72 0xae05887350e76 0xaa064c89b0a69 0xcac1c7402b837e)) (q (w 0xbee1d483f2837f 0x27021f8c3a907e1 0xb843a0872d0976 0x234c39785bf105a) (w 0x2d43a389830252 0x2052236c7370dbe 0x11b40a287311472 0x12c02f834b0dbe))))) (q (q (q (q (w 0x1a8439c838f0716 0x113423583470686 0x102407b895912a6 0x1cd425089fb093e) (w 0xac0b3873f0162 0x16ee29e897e8917 0x184e19483c107fd 0xe3c1a1835101ed)) (q (w 0x2c439a802b071a 0x2d41d489a48c37 0x1cdc55989528c6b 0x1cd401585230c6a) (w 0x18de204873f0162 0x2d409488951029 0x10b421287470e6e 0x12c31b87450c5a))) (q (q (w 0x102401587390c36 0x1b7c221861b8d42 0x4e40b481610e62 0x1cd4015849b093e) (w 0xea431046378162 0x48c43946218a7a 0x14dc1d18ab68dbb 0x89c17c855f0be6)) (q (w 0x8944b487310312 0x13bc26d81fb0dba 0x1d1440a85190a3e 0x1cb405b82810c42) (w 0x1134245846d05d2 0xd1c20487490e72 0x254c39b86a10e8e 0xe3c025846b12b2)))) (q (q (q (w 0x12841a1838b0696 0x2a6431b847d01ee 0x1cfc05887350056 0x5640a189ba8a6f) (w 0x122c33f86a10a6e 0x10dc46383f68a6f 0x137411e82ae8c43 0x1d1440a851906b2)) (q (w 0x260c39786210752 0xd141958737016a 0xe3c1a5831f0652 0x3dc0588735071a) (w 0x100211ec6a10056 0x233c00280210792 0x2ac41fb42af8652 0x16fc46288a1086e))) (q (q (w 0x2d41d481290b7a 0x2a6429182af0e6e 0x1ce405887350056 0x233a195c04b0dbe) (w 0x8d2200c3290456 0x17644bd82f50582 0xb84000872d12be 0x10ec39783ab01de)) (q (w 0xd2c0088983086e 0x1bfc399838b119e 0x16f446280b10e6a 0x2d409488170be6) (w 0x1d1a008c6df0d42 0x234c40a84131262 0x2d4008831f068a 0xcac3a284010e6e)))))) (q (q (q (q (q (w 0x1b7c350823d0096 0x46408d81610e62 0x14dc09c849902d2 0x11f423580f70e72) (w 0x1cd40158637089a 0x4624587490162 0x1cfc0158427054d 0xfc450886188233)) (q (w 0xc7c08c87370752 0x1224188860b06ea 0x2a64250849f0812 0x116c05887350056) (w 0x4436087490e72 0x205427681188237 0x1cfc015842512a6 0x270c30d89ca8233))) (q (q (w 0x1d1c28e895910c2 0x161429e81fb09ce 0x19ac470858305ee 0x24d455b87310be6) (w 0x102408c87370752 0x1cfc05887350056 0x1b043a4873908b6 0x46608d81390022)) (q (w 0xdbc4d085231535 0x46424d80110912 0xa8a08cc02b1532 0x129451f411b9112) (w 0x1cfc0158953102a 0xd0c4b2423d8a46 0x2562195c0f7054f 0x148c39f802b14b6)))) (q (q (q (w 0x2a6418884308757 0xac1d5832b0056 0x46411e80b10e6a 0xe2c21f83fe847b) (w 0x3dc05887350652 0x1702195c02b08ce 0x126c1958523094a 0x8f401580b10e6a)) (q (w 0xca44b243ab8232 0x119c07b80b10e6a 0x182439844018056 0x148c39f8a7e8863) (w 0x17ec41689d48917 0x209433a867102ca 0x139c272807b0afe 0xd1451a84a50a3e))) (q (q (w 0xd542f2838b071a 0x1d1c29e81390a46 0xeac20087370916 0x126c226846701ee) (w 0xac08c823d0942 0x3de3a480b10e6a 0x12c1a5813108d9 0x4e4350838f0716)) (q (w 0x102421684250686 0x122422d849b093e 0x2c439a8a990e72 0xc4400886c10e92) (w 0xac07b87450c5a 0x2c415387348233 0xac07b87450c5a 0xcac08c423d8232))))) (q (q (q (q (w 0xcae015823d0936 0x234a1d5c4d11261 0x1a8436f8413016a 0x10c439b813902ca) (w 0x12c28f84e703f6 0xe3418f8345146a 0xd5409c87490716 0xcac40a83ab0e8e)) (q (w 0x1d1408c862d0022 0x126c22684a101ee 0xac0588735047a 0xef419483fe8023) (w 0x18d409886de81ef 0x1a844e1804b0233 0x223c24f81390e6e 0x2c439a873f0022))) (q (q (w 0x10b44ac84270056 0x8f6204802b0e7e 0x462195c88f1079 0x1a84204849f0272) (w 0xe3c02584250e6e 0x2c439a802b0686 0xfcc4d1871c8233 0x113421b86251142)) (q (w 0xe2c1d4834b0232 0x10941a187370d42 0x2c439a8a990656 0x102401580110e7e) (w 0x46639c8745047a 0x134428c85870ae5 0x1cfc08c849b111e 0x8f640a80110056)))) (q (q (q (w 0x27740b282af0e6d 0x138403d81d5044a 0xd1428e84a5071e 0x1ce443384eb09aa) (w 0x126c44784a10e8a 0x1cfc0088a990232 0x2c439a88150056 0x175208cc23d0e8e)) (q (w 0x1c9436f41658622 0x4e413581310876 0xe2c1c7834b0096 0x128439c8867068a) (w 0x126c23f86c1089a 0x464316881502ca 0xac05887350e7e 0x11a422141198022))) (q (q (w 0x1cd401580110232 0x10b444740118162 0x25ea015c4a1093e 0x15442c741198166) (w 0x8f6149857882cb 0x1012135c0e70871 0x114c55042af865a 0xdac1eb82488657)) (q (w 0x45c08a81a1039a 0x9261448762839b 0xeae229887d150d 0x16121ebc38f0ea1) (w 0xcb41c74401857e 0x10c64cf8a86885b 0x2932221c3550ea9 0x167a236c41f0512))))))) (q (q (q (q (q (q (w 0xbd2245c0e901da 0x160a24cc2850582 0x92e16082f50496 0x14de0fe81ff0b31) (w 0x167e15c890f150d 0x11e623e84790639 0x115451045c18936 0xacc14182f48c13)) (q (w 0x182e240892e8507 0x1d6c006800b0e09 0x1886280875c8c37 0xd1c1c781f50a3d) (w 0x1d7c31087510686 0x1d74281872d09f6 0x18de0fa851c8c5b 0x19fe29e84531089))) (q (q (w 0x247230dc0070c35 0x17542b684a5143e 0x1cb2360c86709d6 0x129428184e103e2) (w 0x1a0236ec51d0eba 0x51c0ad86e100be 0xe3c40f862f0926 0x1d4c22989b10ea2)) (q (w 0x256453e87570d46 0x1b043b286dd09da 0x1b063b084090eb6 0x5743408a390e99) (w 0x159426386a302b6 0x19fc2bf8671105a 0x19fe29e840908a6 0xfc421b83810ea1)))) (q (q (q (w 0x19ac4538885103e 0xf5a1c0c3a90afe 0x1b8431a804b00a6 0x1b0c0b381610d02) (w 0x1d4c09c838108b6 0x1d5c4a9849f0d46 0x1d941f1853d0cfe 0x139c27684eb063a)) (q (w 0x1d8431684090eb6 0x1d6c360876309b2 0x18843a843818c5a 0xe043aa896507af) (w 0xf941ee85308703 0x7d426d851c886f 0xc741f283dd0a62 0x1d6c1c5838f06a2))) (q (q (w 0x14043a883810c5a 0xe063ae85030e5a 0x18d63af84fb0eb9 0x2d435143818702) (w 0x1b06175872c8cff 0x1b761d4896b1045 0x26d236fc3dd0789 0x1d8407883f10752)) (q (w 0xb8c21b86e10e96 0xe0418f840905d6 0x1bfe281875c886f 0x1c7637082df0e99) (w 0x1d8c35189c70e99 0x138c0f8851c8e5f 0x140c3af872d09da 0x1cc61a8875d09f6))))) (q (q (q (q (w 0x1cb42f2834b086d 0x1d7425283310a06 0xc7428387550702 0x1d4c3ad862d0e62) (w 0x114c15c846c886f 0xb8c3b2874d0e96 0x1d7c39685d505ba 0x1d8c27d8503028e)) (q (w 0x29f43ae87570d46 0x141c3aa843712a6 0x1d6c3168731063a 0x1d7428186c0886f) (w 0x1a8a21bc4370dc2 0x1d6c4a9875314be 0xe061c0831f0812 0xe043ab84530bb9))) (q (q (w 0x3c415085ed0c3a 0x1d343a582270572 0xb7417185350dc2 0xf741f2840905d6) (w 0x1d943ad862d063a 0x140c3af872d0baa 0x1d5421b875d09f6 0x1d6c398831d0a0e)) (q (w 0x27422243818c5a 0xae42dd44378892 0xe061c083d68bbb 0x2782316c06d071d) (w 0x1d6c30d46c187ba 0x6cc1a4801e8c37 0x7742c8401f8102 0x6a40bb408183b6)))) (q (q (q (w 0x6ce0ed851c82ef 0x76e04a80430e09 0x111a1a4c0e3024d 0xd5c1c54731915e) (w 0x1ce6108851c8e6b 0x5ea39dc89905f1 0xef429c473d812e 0x14c412a85388e7f)) (q (w 0x8fc29c4255877a 0x255a12ac3bd04aa 0x9ec39d474192a2 0xadc0aa82f68e77) (w 0x25541ee84048e93 0x253c3a043dd865a 0x230415047418806 0x139418684de903f))) (q (q (w 0x16341ba8486861b 0x17ac29548258b1e 0x20a6117852a8bd7 0xd2c41ec4e709c5) (w 0x21de47887f8908b 0xe3a131c22f04c5 0x129c47f488387f2 0x14643f844a78616)) (q (w 0xd1c1a28404912b 0x100c01189369133 0x8045434023880e 0x20f60da883c9183) (w 0x1cc21e3c3df078d 0xcc2398c31d0772 0xd0c19848c7868a 0x394051811491a7)))))) (q (q (q (q (q (w 0x39626885188147 0xdc6270837109c9 0x1a12470c0c107e5 0x239e3c486e50296) (w 0x1dac37480e10d91 0x23d605988e491e3 0x25ea47ec4ef09c1 0x1c384490f8182)) (q (w 0x24be00687750016 0x1bcc003800b0be1 0x15a2498c6f3001a 0xc943c245cf8b9e) (w 0xf7c1e243258f1e 0x156e495855a926b 0x672495c4f70e71 0x107c357419d8ab6))) (q (q (w 0x13ac28d455b8fb2 0x25461e08938926f 0xbea4abc5490b19 0x22d42f74835906a) (w 0x257e29d8a0492b7 0x25a618883130911 0x25ae20184bf0199 0x25ee10a82111261)) (q (w 0x17c20ddc1bb11f9 0x24c202ec05b00ba 0x128247ec21d0442 0x287448e416b82d6) (w 0x13dc0d9499989d6 0x1554163858c8367 0x57434e42c789d6 0x268e2698866933f)))) (q (q (q (w 0x24c24d4ca8d0af1 0x15ca163c2c71346 0x223c2c749a38aaa 0xcdc20883ae9357) (w 0x124c117836b014e 0x28c08b8115092a 0x16e443c82a104d6 0x17d42fc85e7110a)) (q (w 0xadc07382f50be6 0x22bc51186ed0d7e 0x1bbc0ae858f089a 0x1b9434e86e11356) (w 0x9cc12b82910516 0x155437886e70de6 0x13ac2c640a389a2 0x268c051857686d7))) (q (q (w 0x1b8c54a89310aaa 0x19a44ac40a3858e 0x15b448e46698de6 0x1b9448286089347) (w 0xc7427a858d0596 0x288c1f186ed0d7e 0x19a437789a3115e 0x134c268856d1262)) (q (w 0x102416386e30de6 0xcba051c8670146 0xb1e1e48a2f000a 0x1a72197c4530dd9) (w 0x16420a9c6bf02a6 0xd541c6456d889a 0x19a620788468c13 0x19a435d84110fcd))))) (q (q (q (q (w 0x1f2442087bc8cd3 0x10443d446698cd2 0xd144e446f38d56 0xfb413547a987fe) (w 0x2dc34e48418746 0x24c6269851e908f 0x183a4d1c13b1555 0x57c377460f8ba6)) (q (w 0x164242bc8570cfa 0x11f424f49ab89e2 0x26ce235849e9363 0x1d4a4dac9530941) (w 0x58c24f467f8cfe 0x1b061fd86c0936f 0x17242bc85711cd 0x1414058405d80be))) (q (q (w 0x192600686488163 0x282a473c31514fd 0x5d425349bb8276 0xebe18483ae82eb) (w 0x1952038c31b00e1 0xc1c26b431b895a 0x135e1888942894f 0x23b2265c4a90995)) (q (w 0x57423646558852 0x1dd63ba892e88db 0x24be4c9855f0a65 0x250e00180050211) (w 0x209a4e0c0b30d49 0x113422349c586aa 0x9e0138176938f 0xc640bbc4b306b9)))) (q (q (q (w 0x12cc28d49cb895e 0x1140e049cd8962 0x1a724eac4e109be 0xdc427c49db82b6) (w 0x3400744f989c2 0x1fe63fc80070016 0x1a724eec0950199 0x67455749e18826)) (q (w 0x11f44a9419d89ee 0x27c601280ce93df 0x1c005800d02f9 0x14f43b149f3895e) (w 0x28161de84be93ef 0x100c20383431291 0x282e20982fa9293 0x28462a983e30aed))) (q (q (w 0x17224e3c3a3138d 0x257c2c1464b8c96 0x13ec37a495f8872 0x28761aa89ce9437) (w 0xa92510c22f04c9 0x111406f83a30bd6 0x1c0bc45eb8892 0x162428d4a27801a)) (q (w 0x87c49845898aea 0x154c466831c9453 0x13d4508831c8aa7 0x13442a9858d0b1e) (w 0x154e2b088770a3e 0x23362c685170ae9 0x154a508c0e10d99 0x5e448c48cd919a)))))))) (q (q (q (q (q (q (q (w 0x27cc006800b000e 0x233425a8555145f 0x154e2a9821b1452 0x28ba466c2dd1405) (w 0xb2c166856110ee 0x15242ba42cb8aa6 0x21de0788a108aeb 0xb2c10f84d30b11)) (q (w 0x140c300421f8aa6 0x154e28187ec8597 0xa4c14882cb000e 0x154c00542cb843e) (w 0x87c14882930596 0x12c4181851a8597 0xa4c27582cb001a 0x12d42c6821f0522))) (q (q (w 0xa4427582cb001a 0xa44466821f0526 0x2aba149c21f0526 0x86c10f851b0ade) (w 0x87e2758293059a 0xa4e06080b30d59 0x2c00680070e31 0x39c07886be8597)) (q (w 0x1b8c05a876c8607 0xa4c33f451b8d4a 0x162605986b48aa7 0x19fe0a181470d1d) (w 0x1802165c7df0595 0x1fb4005800d000e 0x1d061de87408fbf 0x268a466c0c104cd)))) (q (q (q (w 0x20643114a0381c2 0x28a60a286b09423 0x28c613d814505e9 0x2392519ca290f11) (w 0x20a2472c20100a2 0x12c42b948298752 0x51437a4a37896a 0x25c2014a398d6a)) (q (w 0x28f608d843a9477 0x284a522c5b10c65 0x49a523c7530aa6 0x1e12526c0f100a2) (w 0x7ec09c8169150e 0xd141a1851f0942 0x205c4294a598716 0x5843dd85f30dd6))) (q (q (w 0xe34025846b14b2 0xe2c1a184a10272 0x2a1c180878494b3 0xafc2c286750bf6) (w 0x28d42738a590d96 0x4e424d844d03f6 0xd1428f83430942 0x29663e0838b063a)) (q (w 0x17f2321c64309d1 0xd5447445fd88ba 0x117c22e860694b7 0x17f622f85fc88bb) (w 0x27b252fc5530dd5 0x5143564a658696 0x1eec21086ca94d3 0x1086226845308c2))))) (q (q (q (q (w 0x21d2535c355086d 0xd542f248758bca 0x29b61ab838c8bcb 0x73c3904a7180b6) (w 0x16141e68361066e 0x19ac21c84950926 0x17b42f383ed10f2 0x3c42cf82a3147a)) (q (w 0x28f60a682b908a6 0x179c2f98a310d59 0x29d6076859294e7 0x29ca53cc4fb0f85) (w 0x296c2244a738572 0x3c43dd846b01be 0x6d415c8a730546 0x28f627d8a3c94ff))) (q (q (w 0x1eec47481f70c11 0x6d43df879b147a 0x190251ec7850f86 0x2a0436545c78b8e) (w 0x6d415c8a7f14e6 0x1ef437587850ea6 0x19063b686eb147a 0xd543dd80f11319)) (q (w 0x3fc43a4a3d8696 0x1eec22684210892 0x28d41c740ff88a6 0x1b2a210c63709b2) (w 0x139c2c2846101fe 0x221445a8a3d09c6 0x53417a85f30bea 0xc4c52c40ff8572)))) (q (q (q (w 0x3f42c04637939e 0x14ec1d180f1087a 0xd5429985390f76 0x139c31b834b09b6) (w 0x3fc3de89110842 0x1bac15c87c111d2 0x108653c87c481fb 0x3f63c288ad01fa)) (q (w 0x1eec17a810713d9 0xd2c1aa844d0272 0x256431b849b0942 0x1f0407f87bd1222) (w 0x13ec3e288e90572 0xd4427140ff8f86 0x3fa26dc4ed020f 0x1d4c07e86eb120e))) (q (q (w 0x29cc15040fd8f0a 0x13941aa87bb01e2 0x8bc15c84a511d2 0xd4c27140ff8f8e) (w 0x3fc3c2435389da 0x3f607e86eb0ea6 0x23ec204844d0935 0x1db432080fc81ff)) (q (w 0x14e44c983c481fb 0x3f617580fc8c6f 0x190645a88c512bd 0x21d62a682910aed) (w 0x28c207ec2dd01f9 0x1ab42a9827b124a 0xae407e82270ea6 0x3f6375876d0f0a)))))) (q (q (q (q (q (w 0x7e2483c0bd0b25 0x12c0ca895f836a 0x179c0948261053e 0x6562f98817021a) (w 0x294a07ec2eb01f9 0x3f24c9c0f108a6 0x85421040fd85ba 0xb4416985ca939f)) (q (w 0x108427b851c947b 0x1f2c4e78a3c89ef 0x152448087c894b3 0x11d452c858f0a76) (w 0x205c41688230f76 0x1ef417c85f30bee 0x1f260fd827b0f96 0x1f0c27d89370f89))) (q (q (w 0x12c4af41a98352 0x179c40b81270546 0xc7426a851e926f 0x172c21087c109ea) (w 0x163c2c8854f0aa2 0x3c422487ba8843 0x5942e544d581be 0x11fc04089cf147a)) (q (w 0x1d4c37587cb0f92 0x135452d87ba82cb 0x17cc40b89371046 0xac451e8a310352) (w 0x154c07e87cb0eda 0x10820d4c7530d5a 0x1f2c0d4842189ee 0x1bac2a9816501fa)))) (q (q (q (w 0x6a63b680fd0d5a 0x124c1d188690cd1 0x205c462862f0872 0x1ef407888230b7a) (w 0x113423a847f0f76 0x1e143b685530352 0x6a607e87cb0dd6 0x268a26ac45504d5)) (q (w 0x28c227ac0e1102e 0x1ab415b84f50be6 0x6a43c286eb0d96 0x1f2a0d4c7530eda) (w 0x1f0a27ac2b10b1e 0xc409344f78986 0x2f40ba80ed054a 0x9a413c81758172))) (q (q (w 0x14ec29484f704c6 0x4342f3864f09ea 0x1f1c11785f3102e 0x1e1415982b50ea6) (w 0x13dc0ba826889eb 0x4342f3864f0a52 0x5d63e3822f102e 0x15e4345840912c1)) (q (w 0x8540d782130f8a 0x18bc54985cb0f7a 0x163c29d855502ea 0xbe413988ad04f2) (w 0x7ec3e5875309ea 0x1e1415982b50562 0x8bc0d487c682eb 0x6a63a9876d044e))))) (q (q (q (q (w 0x154c0fd892505e5 0x1d4c356827b0dd6 0x9ec0ca8a308427 0x84c35687530aa6) (w 0x18ec50141958dd6 0x14ec531421381c2 0x19343dd8967088e 0x291c2ef80df01e2)) (q (w 0x5943e381751442 0x9ec37585530f96 0x1b2c15887530d5a 0x5963c28195056e) (w 0x65415884210f95 0x3f40d481650f0a 0x10ac52341658eda 0x163c29d852b0746))) (q (q (w 0x169432688230f76 0x1f1c51085e30bbe 0x9ec0ca82b102ca 0x1d4c3b686ad0aa6) (w 0x1bac3c280fd0f96 0xd842ff41658352 0x134428f4175879a 0x2f40188174832b)) (q (w 0x10e424984950172 0x49409382a513da 0x205c2f3888510f2 0x5d607885f30bf2) (w 0x124c15a83cd033d 0xbe41b0843904c2 0x168c3178a310506 0x205c0ba8a53118a)))) (q (q (q (w 0x208c4c185bd0b7e 0x1eec19987bd01e2 0x1e6c23a8a2308fe 0x113438787c10f7e) (w 0xadc109417584f6 0x1ab42a981750d96 0x1d4c3b681a902ca 0x1bac3c280fd0f96)) (q (w 0x3f63c286eb14d2 0x3f20b2c5490b1d 0x179c49340fd85d6 0xb7407e41758be6) (w 0xd54494830c81fb 0x1cdc28187c2833f 0xc7207ec0fd0353 0x84e28e88f306ea))) (q (q (w 0x241a130c0e914e9 0x256425040b98172 0x127c210c47d05e7 0x13d62a7858e8857) (w 0x84a27bc4eb0a39 0x3c4320421387c6 0xb9c07e452b88a6 0x226c29545cb8352)) (q (w 0x774271452b81e2 0x23c121463b83aa 0xe32334c2a3053e 0xd1c511468b80be) (w 0x15d645d857502ca 0x159c2b583d50a8d 0x1ab623589f88a8f 0x8d202bc05710a5))))))) (q (q (q (q (q (q (w 0x114c3ec45db8bb6 0x14c10546cb901e 0xbd42be85688e1f 0x2064093457d8cb6) (w 0xc1418483f68e6f 0x5cc04785da8ea7 0x9e410482f8811f 0x176e50d86f68413)) (q (w 0x1ef606088ab0c45 0x1ec23dfc4530b05 0x1fb23e0c5050a06 0x38c4b647c98a02) (w 0x243412486a29157 0x243449986a68493 0xfac2a98846915b 0x23ce13d86bc908f))) (q (q (w 0x41a483c00b144d 0x1154455410789e2 0x141427f87b29157 0xcbe19786fc921b) (w 0x249636980e30fa9 0xa92499c5c30691 0x79417b493783d6 0x205c2f485f30546)) (q (w 0x2586093895f8b7a 0x259e3d580e70d91 0x25b62f381ed0545 0x214c0f481ed0b3d) (w 0x167e15c80f112be 0x12a625684a90ac9 0x1eee3dd80c10ea9 0x15fc2c183690e85)))) (q (q (q (w 0x273e078874a8e87 0x17ca4b0c14d12c1 0x53417b896112da 0x1eda4b0c96103d2) (w 0x1fe24b6c75104fa 0x181230dc61b04fa 0x27e60058007001a 0x47a501c1570d91)) (q (w 0x167208fc2d703be 0x241a079c0f301ea 0x77e0d780f583aa 0x1a2216bc9330c51) (w 0xd22499c6e9149a 0x18da43fc45510fe 0x5044c546378c92 0x256e4ad851c944f))) (q (q (w 0x28f635b815d0f21 0x291e0a681470d4d 0x18da4cfc14d133d 0x1c5231bc00d13e6) (w 0x1e006800b000e 0x54c0a381410d35 0x54e3f889f88017 0x1df2003c7d1000d)) (q (w 0x107c4074715883e 0x1c5435247d18d7a 0x27e623086d68e2b 0x1f2e35e84110f95) (w 0x276a4fcc9f9101d 0x51c33c49db8296 0x1ad24edc9db0cfa 0x19244614a4d8822))))) (q (q (q (q (w 0x230e27589d48c93 0x157a2acc5c50ab1 0xd2c4c1455f8b8a 0x1dfc07887da8b8b) (w 0xb3616684f293ab 0x1392279c0e30edd 0x10443e24a5982f2 0x10443b64a5b8d6e)) (q (w 0x9744234a638d4a 0x6360c6819c908f 0x171a0cec4ab0e41 0x52447245c78956) (w 0x84e4e682128e43 0x21fa455c1411155 0x76448341418282 0x21fe0e4829e83b3))) (q (q (w 0x1bb434681430d5d 0x241e0a1867a91cb 0x1b4a09ec13d0d39 0x241a4e6c6f70276) (w 0x1e6a483c13d0276 0x39c3e947538ea6 0x103c3b84a738da2 0x14043d9476d8eda)) (q (w 0x1ad23d9c8110ffa 0x1eb2408c7c30826 0x1ee253ac7e10a02 0x104c35c4a798a02) (w 0x14c280869094ff 0x27364e686b680a7 0x1f4a540c13b0d9d 0x7cc1c64a8588a6)))) (q (q (q (w 0x281c13541f389c6 0x2a362f388850542 0xa82222c3bd0889 0x88c1094a8f81c2) (w 0x2a562508a93893e 0x19f253cca791005 0x241c09e86bf029e 0x1de427d8776827b)) (q (w 0x1f8c27d87e0920f 0xe8c22688429533 0x1f1420787e29537 0x13ec4004a9f900e) (w 0x1db63b6877c9543 0x2a8e18188770dd9 0x13e2552caa1100d 0x8ec52044f982f2))) (q (q (w 0x1b92520c3c1137a 0x1a12555ca47133e 0x13ec35a415b82b6 0x9c40c4819a955f) (w 0x2aaa0c4c5590abe 0x13ec300455985d2 0xf9c29a455f8c0a 0x2ace17388149563)) (q (w 0x29262298a490f7d 0x11ce1aa8473086d 0x22fa55ac2e90de9 0x11344ef4ab780b6) (w 0x277e22584490746 0x129a0adc15b0d4d 0xf4621d843907a2 0x222253c3b50a69)))))) (q (q (q (q (q (w 0x18e431985fb105a 0x145428889fe8113 0x1afa044c089092e 0x1ba20abc157029a) (w 0x1bd2288c783029a 0x15624ffc78f029a 0x5342f8455985b6 0x11415545f18e1a)) (q (w 0xaae337831c808b 0x44337c5030eed 0x7940ff86689573 0xae454382f503fa) (w 0x1fac3c785fb0b4e 0x114c24985030c72 0x7fe2cf8ab483fb 0xb6c00885030f1e))) (q (q (w 0x200a334c2e11572 0x19a40088ab58a06 0xbf61ac82fc8cd3 0x13ac28185050f62) (w 0xb9c0088ab30cd2 0x24640eb818c8cd3 0x7fc401418d9186 0x634281878f0eee)) (q (w 0xb6c1708011094a 0x7f440141d79566 0x4412e85030eee 0x88400641fd881e) (w 0x28d428e88cf043a 0x16342c885511446 0x3c44b082b111ba 0x1fb430087770f62)))) (q (q (q (w 0x140c28286f50f1e 0x440fe84eb05d2 0x2464497400d8a46 0x5f40bc818502f6) (w 0xb6c00685ca82f7 0x75c33482e11566 0x12340eb817b1482 0x3617386691566)) (q (w 0x420c2c5030fa5 0x6160c281d785ce 0x6120fec4ef0e71 0x140c008400d801a) (w 0x9c40d384f6830b 0x7fe281878e834f 0x67c3d8421d8022 0x4425285030a0a))) (q (q (w 0x1daa334c00d05c2 0x1aaa461c7770a02 0xb9c33448cf8a02 0x24be2738a348cd3) (w 0x44281835b0c01 0xc96192878292c3 0x11241e182e712c1 0x25860068669088e)) (q (w 0x2adc44882010d21 0xf0c2e58601081e 0xae41aa844b127a 0x1e3c3bb88030f62) (w 0xb6c00885030a0a 0x19a44b082e1089a 0xe2a4b0c2e7001a 0x1cc41aa8a41946a))))) (q (q (w 0x1fb43d884eb08e2 0x19a400885030a0a 0xb9c5598961001a 0x1cc628181d688e3) (w 0x14e24b0c2eb0021 0x1f0255bc09b013a 0x440bd803b117e 0x22fe3348ab308e2)) (q (w 0x62600881890f81 0x27cc04084410c75 0x15440d384f70356 0x27455b85350312) (w 0x2acc45f809b012a 0xb9c006866908e2 0x1b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,981883686357368922),(5,86871888371745),(6,9150409292967146430496),(7,1116972981198831736),(8,1425454),(13,156546838408199490898281799097936335093792),(15,1049435480939176076),(17,968389382431228047),(19,128106460790951),(21,1139547610225057952),(27,1026942225236975816),(33,13892804747),(34,13892935819),(41,79170139054095),(43,86441553765684210439553055),(46,932325396946477086),(56,1139547611030290645),(68,36574175444400737622622240),(71,282270278373146871828672757766),(79,9003105606939157643476),(81,9335174030106943537182),(88,1425487),(92,117570471175457090184601610),(100,94909679945346522674585626),(104,963886330949066886),(105,940939013525403965817992208413),(114,136905372827849),(121,122407096840672632358789126),(122,1026919682966642856),(123,8966104026902922125513),(124,707150362641645626),(126,117660227911766),(127,557110800890329562071922311200),(128,1711498158918238300),(131,139102114128042),(133,981886983952629915),(134,3383607),(140,16926990841650492131713038),(141,1562782060006162458),(143,41875144472763757057525538908229812372),(158,86871888756769),(160,3579078221848289452046),(169,1080962878159519856),(171,711654509541597217),(173,864770299802419233),(178,1139547611231649980),(181,123709555220625),(186,11843327642267988451354),(187,1031448574113202380),(188,94018043199622),(189,9150679567770338803846),(190,124804368777350),(192,14905419600110310195234),(193,95117554827398),(194,1425511),(198,76473708765689471380701358),(201,23757373539),(202,136905372541104),(205,95668787273862),(206,33853944717761840547381292),(207,1017933926202032302),(212,14362722390),(216,136905573990569),(217,139104395698349),(220,1342097980676988938),(221,132506319184045),(223,113812943519879),(224,837765199746654346),(230,212523165492200682788326650029407069528578917757329434),(235,1499182),(236,1067478468093370536),(237,7637771786870221488182),(239,1049464069583937707),(249,1062963325070352559),(254,16174669997),(255,12885426223),(258,32946106614362808659296262),(259,123616834470152191827386402),(260,11806208971389213605905),(261,10551929453568162258958),(263,2271877479334687806636249575604240),(265,132505983983792),(270,12886327360),(271,139104932995265),(277,118761685901447),(281,11289920813158069854226),(282,11289920815357093109778),(283,1589839395724034140),(284,1139547061341683912),(286,1121523865061171369),(287,837769598330101906),(289,282280554205729115229634494482),(292,136351656190009),(293,114859759342597481028821024),(295,517249969341432039186687935647780430217282),(298,73450582456316567458594962),(301,9335169527061367455956),(304,117570471193471488694116358),(305,11437499272096421175334),(309,12765561280206010277917),(310,837771247530205330),(311,11437373169657520209951),(321,11806208973589042167833),(326,1121530462130938039),(329,117651435413527),(331,136352328261814),(332,3039579),(339,120411087560905),(340,1103507267192979656),(341,9335169526511074705608),(342,132506319446221),(343,972895730904776839),(355,599228873441254880666002768072),(356,1139544860908806301),(357,1008905284121591904),(358,139104597057709),(363,12802450232314786193422),(377,1121521666641985696),(381,12618090910408166268950),(382,15839387787),(385,711654509138894875),(390,1017924578943811722),(391,14794739153262386675778),(397,297140974714950986839901093940),(402,963883582840430656),(403,27808651491856696255627278),(405,309514329630174497402702397472),(407,9298140884736309698590),(416,124523196739434889154707464),(420,10551947455322220896270),(422,1486230763086635018),(425,132505849667754),(430,1062973771504795852),(437,139104597450940),(440,15168282794),(448,14564114486),(469,309514329630138468605683433504),(471,282280555275775397087943393298),(472,12470512453668838203410),(477,2515308503280075497729613917339700),(483,1089992620221554834),(488,57491484107237055257115192608715653130),(491,13825916982),(494,968391031765778567),(502,3514715),(503,3547447),(504,12618090910408166268998),(512,14020088505352482938909),(528,9187505493132287672477),(533,1121521666641625245),(534,118211392684167),(535,14020088509750529499195),(536,309517654212968340240143351840),(539,120960977551507),(545,932356735510462518),(546,1094495670428688586),(558,123315045737123898500644930),(562,120960977551387),(566,4464548965583463874585),(567,1026942225773822109),(569,9298240001319695409299),(572,1026944424931295389),(581,123615100291544634567647238),(588,11806479223652350337056),(593,1013430327111753930),(594,1982691),(595,1099011914171326642),(596,206716307021912),(607,118761685926023),(613,2454431560583041301546289728946210),(615,13282160193960348811304),(618,12765583798204147130397),(619,120410886234317),(620,1117025214578589896),(621,132505044361386),(628,1639371844329504812),(633,8043618117555973234715),(634,1139544311153205436),(635,16980517040),(636,76171182090785102176010374),(643,120411087610063),(648,7600923336364719194145),(653,963872585442344983),(661,8458542304514273450104985848602655),(667,117269494144196338226946082),(671,13872496542212319518776),(674,13724918087124272185396),(675,931043344219167655751412285492),(681,117659958239255),(684,12281716769),(685,1117012560865607769),(686,9335169527061703000269),(687,131951194357894),(694,139104060145757),(698,76473745663674069051441309),(702,8357145076113027251948350610014240),(708,56078784258071),(709,1139544862318362829),(713,14351864145614343323654),(714,113809588076679),(715,14647012050793696149510),(716,14315123789751604543522),(717,2312442300355490579888528234397714),(718,14942159955973048975366),(719,37782289463144991374442527),(720,15089887040847405711394),(721,3449143),(722,3514655),(723,3547451),(724,37782916774058281973399612),(728,3449113),(729,3514649),(730,3547417),(732,3416349),(733,309521584070535900715876286496),(736,1026944424595751069),(737,3547423),(738,61356379956211997005307926),(739,33853944681719847509622818),(740,14020088512500852293692),(741,14362820694),(742,14647165200672710262850),(743,36574286124867380446691360),(745,3350827),(746,1139543212178481356),(747,3186995),(749,16107421726),(750,309521584070535900715809177632),(752,1589806406348177440),(754,14698537095),(755,3383611),(756,3416379),(757,544759813427198308464242081834),(759,1711498158918041660),(760,58034269170230913495998497),(765,3547457),(766,122408351372412926619615298),(767,2028448957264014187361744988487686),(768,80273610948710),(769,1089951383434608754),(770,1080944184179867760),(771,15052993570294320398402),(772,14698537102),(773,1139547609218121885),(774,8412701696994047139994),(775,2711851),(776,3383631),(777,8966090515553747280019),(779,990912328437547147),(781,74960116241692341310070841),(782,3514711),(784,12214460470),(785,10551929453568162258970),(787,1139544312227045589),(790,113812742463647),(794,16107618358),(795,73450656238788712510881960),(797,13557440685),(800,1032515441575152628765896966170),(801,1819515829424324652),(803,13893189703),(804,626472924476817994559859818664),(805,13688047119174080364604),(806,3416435),(807,3383667),(810,9187568539678377894089),(812,9335137993066674766028),(815,8265136760399987286172),(816,132505983885488),(819,1121515068766748853),(822,15101239456),(823,12482723887),(827,132506990280809),(831,1008885483583037465),(837,113813010768017),(847,80273610948632),(854,123709756252305),(864,119861331779735),(869,9298276025712023183453),(878,284753715345052498618726211606),(879,981904030141407378),(889,963883576465236046),(895,12214255663),(896,9335151509363786260680),(898,819735405792378934),(900,837749804301860922),(902,864771402066083904),(903,86441406191729420733243409),(904,14315123807345938333762),(906,1116994968679555130),(908,1008886590141939808),(910,100059853537310),(912,2398328957001978265617),(914,1562766664964194318),(916,11585118263981107462170),(919,792356585627828931104357138464),(920,1499239),(922,120410416398475),(923,1445673074652561422),(924,132506990272685),(925,19647073926779507122053142),(926,98416425255046),(927,1094498968963571890),(928,8966144560948835467414),(929,63140865388219903148654454255768895554),(932,11806208973588706598929),(937,188030850195478),(950,9150593984536695742522),(954,837768498281513018),(980,1049457474863251662),(985,1966286),(989,8043744286519219970071),(990,26296202859679909463449626),(991,14020088509750865256508),(992,1687599),(996,1876047),(997,1135024762163830873),(1000,1135043453861503065),(1007,98967590600806),(1020,1116991675178483832),(1032,117655865180249),(1033,9597493264),(1034,1966254),(1035,3383583),(1036,2629919),(1037,1445673074652561430),(1038,136354475065433),(1039,18136064262251954405949466),(1040,1117024664016519257),(1041,10551947470165694996502),(1042,76473561110659443088392348),(1043,113813010899089),(1044,111829918476942290041921591),(1045,1292568830941724704),(1046,3449209),(1047,3088705),(1048,36574286156377732283760672),(1049,8264979067335235330075),(1050,284755528881373903497283764246),(1051,12986944725439260139551),(1052,981886980193509403),(1053,2892063),(1054,13556883499),(1055,1418702609883824188),(1056,15828256725347812728861),(1057,120960977617103),(1058,11409399883),(1059,86867257516055),(1060,8855419025868775497821),(1061,86441553801713007995387935),(1062,708131022280062442320593084447),(1063,8855139778499468304443),(1064,13892698187),(1065,10551947470165694996494),(1066,86441775180659589822799886),(1067,1008911880251637793),(1068,282280554095039643588122443794),(1069,11437526296992653131814),(1070,837771247731761298),(1071,10551974489564368805902),(1072,1080959577744744497),(1073,2629947),(1074,8154325639884241059904),(1075,16980517096),(1076,1139547611231568050),(1077,139104396001482),(1078,19647258394216945615552526),(1079,1589839395187032124),(1080,1121530463808848073),(1081,12952387614),(1082,1121529912375124149),(1083,981870484633411611),(1084,3514721),(1085,2892097),(1086,1445708812874547232),(1087,11585046203638290464813),(1088,3121473),(1089,977399330801049742),(1090,3383643),(1091,1562802403186245664),(1092,2842939),(1093,2580767),(1094,1026942225639629000),(1095,1139536065151606984),(1096,29319845722916825407553568),(1097,1139536612692541596),(1098,129757943210096),(1099,2629943),(1100,128107534688406),(1101,1414228693312036890),(1102,12654984380961251581974),(1103,1292563883072208918),(1104,3449175),(1105,2810143),(1106,26599578080260235488083990),(1107,3383639),(1108,3088727),(1109,3579078226246335963158),(1110,136352327213111),(1111,1139536064883155144),(1112,9150593984536427307062),(1113,1589819052812550214),(1114,3416445),(1115,9150593972441799458873),(1116,16980418748),(1117,1139547611231617208),(1118,7084265876919165763648),(1120,96718677547955175890878481),(1121,13825949754),(1122,3416411),(1123,128107467563142),(1124,118211393167502),(1125,1139547611231748312),(1126,11437373169657520111647),(1127,13825269784),(1128,1292583676697788442),(1129,119311374540934),(1130,13825720350),(1131,981847947531182163),(1132,1089990963436904531),(1133,1134992872366907451),(1134,837755299443515453),(1135,8929061886975671803965),(1136,12617969311018801094687),(1137,113262583988288),(1138,981871589849776161),(1139,9298280542513911234761),(1140,14362984534),(1141,16309330130),(1142,8929206035155875651785),(1143,837756402579324955),(1144,7600896314770914394139),(1145,1134975280180830263),(1146,160949132097932079029763121166),(1147,13557538989),(1148,1715907196183052320),(1149,37783211921949166198521888),(1150,8892141388778314014750),(1151,2028404384168011861222355525255174),(1152,13872496542762679066649),(1153,9298275992726473170974),(1154,16175169585),(1155,16107651130),(1156,13651153631026661179442),(1157,9298167940976341516444),(1158,16107814959),(1159,26296202859679909463449614),(1160,14362992845),(1161,6863008486290155315225),(1162,3121467),(1163,120410416398478),(1164,139104396001450),(1165,139102985822269),(1166,139104597450972),(1167,7084261359569871495198),(1168,13651108582383788974135),(1169,9335079442422691348680),(1170,8855419025868774957083),(1171,11585073225236054728730),(1172,124258707128459),(1173,139104395583661),(1174,120410617798810),(1175,132504641658989),(1176,136905372336297),(1177,5801279225698446264863704062746656),(1178,995415378779332754),(1179,11584821018158558404634),(1180,968389382431228038),(1181,1013428127551529110),(1182,1094495120404332698),(1183,113813010735243),(1184,1026944424931451080),(1185,837756402579759239),(1186,123709756686541),(1187,7084252354570109820987),(1188,8412710711340798935190),(1189,113813010899103),(1190,118211393175753),(1191,118211594494102),(1192,8966086007002491936902),(1193,1026944424662982860),(1194,968389382498336903),(1195,1139547611231781052),(1196,1121521666642092236),(1197,15385670021749374943292),(1198,13872496542762007986201),(1199,86742825904327641916506138),(1200,1302574),(1201,1094495120471548054),(1202,14698537158),(1203,8043708243427744768027),(1204,1135028616763613340),(1205,7969961829223346978962),(1206,9150512902143969075257),(1207,10551929440923711389721),(1208,2842911),(1209,1418651476888338446),(1210,123709823656081),(1211,1292566082363932698),(1212,1121520016703504534),(1213,8892141388779454971934),(1214,11806479192865420607517),(1215,36574286084320138514333728),(1216,29319698144468883111936022),(1217,27808651491856696322809878),(1218,931027632500050764523907579929),(1219,29319698112917294823981078),(1220,29319698112917294823981070),(1221,10551803340134145040406),(1222,12765709902292852490266),(1223,29319845736440270149648410),(1224,1562812850090295378),(1225,309514329630138465305336471574),(1226,139103389212877),(1227,113812742332561),(1228,139104395952309),(1229,16926990841650492131721238),(1230,7626953570371634206016490371997718),(1231,86867928686625),(1232,130307229155533),(1233,10551785325185745502233),(1234,26599578134303431016497166),(1235,26599578080272879938953242),(1236,1121528813937426601),(1237,139102986543292),(1238,309517654397557380915957006361),(1239,1873550777474809888),(1240,123708816752797),(1241,123709756276893),(1242,1026944424528674976),(1243,123709823377553),(1244,972895731106373811),(1245,10551947485558790660121),(1246,1094493471136735379),(1247,15101296673),(1248,837701420219359255),(1249,13893214350),(1250,120410416210065),(1251,120406858768467),(1252,972895731106562248),(1253,15369715918),(1254,1080950782457413665),(1255,6863008500583537827867),(1256,29319845686869884500393998),(1257,1121523865061089449),(1258,9298140900131283918875),(1259,136904298954967),(1260,15101296729),(1261,86871083065377),(1262,819742004003135622),(1263,542278793642921171429886263318),(1264,711635267551420446),(1265,136903694680181),(1266,117661637345355),(1267,1139547611231781084),(1268,1026938377013420232),(1269,1711502556964552764),(1270,12765561280205473407007),(1271,8412728729038313152669),(1272,963879732268687506),(1273,124806650757288),(1274,1292568831210225696),(1275,9150404784419448447030),(1276,9298275991627162722397),(1277,123708816728209),(1278,1445722007819452472),(1279,864777996719628321),(1280,72846488039968136470396960),(1281,7600761173241754034209),(1282,1094495120471548039),(1283,134156726722611),(1284,1288108110657085466),(1285,103367622207080622914215958),(1286,7708108006276379231926934898696224),(1287,1950094376806318112),(1288,11843201538727830872090),(1289,284744042757759830836367278102),(1290,247603725590029681966163705866),(1291,12765709898993713274909),(1292,13651113095330674655303),(1293,10604126238),(1294,120410886234312),(1295,129757540491469),(1296,11437499272096421175318),(1297,1139536064882999453),(1298,1139540462862213293),(1299,10551974491763392094230),(1300,1008859097451470879),(1301,9335169527061367455961),(1302,11806353092076122865689),(1303,9335137994163635978408),(1304,11806208974138932191257),(1305,1008911876089978911),(1306,132506990485703),(1307,16711983320),(1308,86868264230945),(1309,972895731106341011),(1310,1080969471202172961),(1311,132506319544525),(1312,1085497266461556937),(1313,139104395796679),(1314,2892057),(1315,105559626096671),(1316,37783211944481459865616416),(1317,37783211944482009621430304),(1318,56081603305559),(1319,119311374606538),(1320,1139543211306008777),(1321,29319845686869884500394006),(1322,139104395927753),(1323,626471110829789111343298216124),(1324,1017924576259162246),(1325,1080981565830078553),(1326,777500098112323837167787278395),(1327,963870386419318807),(1328,1026944424864309452),(1329,963872581348958266),(1330,12766061180315008196639),(1331,1139543211977023648),(1332,963817603619627039),(1333,120960977592467),(1334,120410415939723),(1335,37782916796576829731733536),(1336,120410415964299),(1337,981870487519322139),(1338,15034073184),(1339,16175136973),(1340,16913121404),(1341,623997044361412293759726158028),(1342,1121521666105204940),(1343,1089937637928280151),(1344,8264843959342521901081),(1345,11806479192865622130720),(1346,981853445089402973),(1347,11806479192865622065184),(1348,1139540462862344349),(1349,139103322202328),(1350,8377239354492949303023205873852442),(1351,11584825526706189361181),(1352,1121529912375042229),(1353,8892344072754127175825),(1354,1085491218207735953),(1355,7084346957107501006992),(1356,16107962464),(1357,120410415538259),(1358,1121520016703463627),(1359,9150666047630171045977),(1360,16643981425),(1361,981871590654828571),(1362,16644964472),(1363,960671696029296940649682370594),(1364,76473745663678469782593736),(1365,105563720261665),(1366,120410079993883),(1367,925720),(1368,1094496219781808306),(1369,1966263),(1370,16912449583),(1371,133605830647955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2505101,get4 s2505101 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2505101 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2060af815d0cf1 0x17c2006c5590019 0x140c3a3418981f6 0x14aa0d3c00d1002) (w 0x69a220c5e90572 0x140c40041a785ce 0xd3e1a7895888e3 0x141ee83c912a9)) (q (w 0xc4427887008793 0x129e2a784a687bb 0x14622a7c03f071d 0x16022acc4b10966) (w 0x13b44a9466991f2 0x1c0624d842509b2 0x5b23a3c84714bd 0x55433c4847842e))) (q (q (w 0x5440ac867a82ab 0x5560aa869a8cf7 0x23ea0c1c18309f1 0x60a27cc2c50a7a) (w 0x4c4304418382fa 0x1fc63f8831c917f 0x55247cc2810d6d 0x22b43a641558cf6)) (q (w 0x255607884388cf7 0xe8c52fc82312e2 0x19fc3774ab9815a 0x1eb233fc9db0d62) (w 0x51c35b45118a22 0x1a9c09d86e493b7 0x51434d4abb8d8e 0x2afe0b084a0957b)))) (q (q (q (w 0x138c28e84d3152d 0x26841b78a7709b2 0x128424481630632 0xbac4b489c907be) (w 0xbb254bcabf05be 0x7c42bb89f30516 0x134c29781d50602 0x136426f84e30a3a)) (q (w 0xc644d0836f14ee 0x27241ef84a10912 0x268654b829b12d2 0x29de51880b31035) (w 0x4449988191181 0x1a2453b875105ce 0x128409c81670d56 0x1ba43c180f10572))) (q (q (w 0x1cda344c7b90f56 0x3c41248a8300a6 0x8542a682949267 0x13440ca85730af2) (w 0x59c2ac84791266 0x12bc0bb493385ce 0x4e449988d482ef 0x2afe280878e9267)) (q (w 0x1f4a499c4a11266 0x24ce4998ac18a02 0x2c244dc89b0c81 0x140440140b19266) (w 0x268454b86890162 0x2c64d084a102d2 0x20435881590d1d 0x1a263e080108103))))) (q (q (q (q (w 0xbac471493385d6 0x7ec4ad86309343 0x19f41cd83ab092a 0xe6e15c86ef0dd2) (w 0xf7c1f385a70191 0xdd42c284850cea 0x226a064c44d09ce 0x2a1c2f985f50bce)) (q (w 0x3c4064851d03f6 0xe6e15c844d0736 0x3c415c80c90a39 0x226e55f87828193) (w 0x5341cd82190191 0xe6e56087aa8193 0x29d4008889b0192 0x2c449988d50f82))) (q (q (w 0x3c408d89548163 0x256e16e80108193 0x8fa54bc37509b1 0x1f044ad4abf85b6) (w 0x274a058c0b11583 0x2c453c49d389a6 0x2b0e17487508163 0x52433cc1450cf1)) (q (w 0x2b1e0b484a0958b 0x99a11fc3c1047d 0x1eca564c27f032e 0x25c13640b18162) (w 0x2b2e106869084db 0x16f4295c5e90a55 0x7e1bb801e959b 0x14c42998291047d)))) (q (q (q (w 0x10aa11fc28d0aee 0x109c26c428d82d2 0x4fc55e4377884a 0xdd41bb87b28a63) (w 0x2c41f184890632 0x27bc23e817686ef 0x2afa1bbc0b106ee 0x13643d94abd8782)) (q (w 0x11044d74abf86ea 0x1eac3c186e90a22 0x9ec56144418f5a 0x124c31c85fb145a) (w 0x1e0c35582b902ba 0x7c400846e98f5a 0x14142718213135f 0x10243748ac38f66))) (q (q (w 0x12141ba836f089a 0x1ba605883e306ee 0x1102567c2e70e99 0x102422686e91586) (w 0xddc242836f06ea 0x2c656080b107c6 0x15e3e680570ddd 0xdde40184fb1011)) (q (w 0x11060a6888713d9 0x1ea2058c0b114f1 0x1bba242c8991572 0x1ba655587891452) (w 0x2352443c89f0249 0x1ecc18e8867090a 0x113423d84771126 0x24cc53a80b10536)))))) (q (q (q (q (q (w 0x151e32b8546890b 0x1214514c47f14e9 0x2afa242c39b0162 0x27241ef84870632) (w 0xc4432f4aab891a 0x12142468aab0cbf 0x1ebe3e487ae890b 0x295c1ae82d113e5)) (q (w 0x294427b81fd042a 0x1f043d9801109d6 0x2c424187af1446 0xf7c2434485890a) (w 0x1ebe44789c9152e 0x224c3d78a670cbd 0x4e4058829b0f66 0x2c451487c9890a))) (q (q (w 0x884040815a9453 0x295c16882d313e6 0x5dc18e8a5109ee 0x120c24684eb06ba) (w 0x28a43e487b30902 0x283a110c0b1090a 0x1afc3728629056e 0xb4e1818a5f0872)) (q (w 0xd7615b89f51315 0xb4c3c386cd0dda 0xac0568139025e 0x28dc226888f1132) (w 0x22ec13985490ae6 0x95c47b82d48057 0xac32f8825006e 0x22ec51b85490536)))) (q (q (q (w 0x1e22015c3df0746 0x1eca0adc08102b6 0x1ea40158a2309a2 0x8842a48573146e) (w 0x2af4299402b8162 0x223c0c884af11d6 0x299c18084f68443 0xb4e23d81770f5e)) (q (w 0xb4c32f89cb0f5d 0x88425a831c85a7 0x2432110c47708f6 0xac16e801105a6) (w 0x294418e42d38162 0xb56275817714ae 0xb3c16a890d0021 0xb7416984830902))) (q (q (w 0xa82169c0b10056 0xb344f942d58606 0x22ec0d8823f0522 0xa6c01582d30a92) (w 0x1094447402b8162 0xb365018782847f 0xb4e1f1865f0865 0x2c40158893047e)) (q (w 0x5dc2ea423f8536 0x2c411f8483090b 0x213c3c8423f8056 0x8fe11f87b2896b) (w 0x8fc16984250441 0x88614d80b10056 0x88424184850f65 0x28f2110c02b0162))))) (q (q (q (q (w 0x124c24882cd0732 0xb545038438847f 0x221431c85a70606 0x39c54642cd8c5e) (w 0x14d442085ec85a7 0xb2c0da82530546 0x219c26984e311ee 0xb2e07382b10a92)) (q (w 0xe5c19084c90681 0xbd410380d70c0e 0x29c16587e305ee 0x17cc2db8115014a) (w 0x1e240738151151a 0x1eb435886cf0fc2 0x10243ee879f0e2e 0x2961588549084e))) (q (q (w 0x1b1c073811b04d5 0x10409b81391122 0x7c411281c100b2 0xe8c36080c90146) (w 0x27cc0da82530a6a 0x137c27188f703f6 0xa6c43384f709a6 0x10615885490812)) (q (w 0x1664b38a8d0d91 0x1b4c101815d1121 0x44169869b0d8e 0x8fc31782cd05d6) (w 0x152420480a50082 0x281c4aa40418562 0x16f42f488c505aa 0xb7c377813b00ae)))) (q (q (q (w 0xb7436787ad0022 0x1b4a02bc5490d62 0x16602c82d309fa 0x18bc16f800b0925) (w 0x10410f805700b2 0xac42a484270812 0xd7c1ba836f0736 0xf8c2268487104a)) (q (w 0x8840588549084e 0x5dc51140418056 0x88421480410906 0x1afa015c0b10056) (w 0x2aec298869d02a2 0x15e51d896a8083 0x230a02cc3df1561 0xae34482e30056))) (q (q (w 0x2722051c0b30d6d 0x1282052c3df07c6 0x22e411c40b182c6 0x35e4f986488193) (w 0xac4e480a5058d 0xa8448a85c8814b 0xe0c1bd89d081cf 0x49c1bf8494822b)) (q (w 0x18a444285c30c5e 0x10ea08ac1150876 0x2504052411b92e2 0x4de16f86f8814b) (w 0x199a09dc4d30479 0x1d1c37041638522 0x15641a741778aa6 0x18da101c427149e))))))) (q (q (q (q (q (q (w 0x15cc2bc854d0356 0x65407284d103ba 0x18ec28e41ab946e 0x228c1fb41dd89de) (w 0x223c4ac81aa8443 0x11ec234809f095e 0x223a04fc54908ee 0x109c51b857309a2)) (q (w 0x1dda04fc549013e 0x126a0d5c6d1057e 0x198424442399282 0x116c2e2423d8936) (w 0x94e12c8294847f 0x2a0a135c2df0f25 0x1d22148c8531032 0xaba14ac0e10e6e))) (q (q (w 0x1344154429b8196 0x49a154c5790aee 0x57435c42af81c2 0xf3c04885fe858f) (w 0xf6404285fe8123 0x36c04281248597 0xb1c1354085815e 0x9ae27f8744815f)) (q (w 0x2bc37c81470d71 0x84e109849e815f 0x2a4c40282dd04d5 0x2bc3f2813902d6) (w 0x1a540a1813684d7 0x127a09bc6b904d6 0x265c3da426b88fe 0x11e405883430a0a)))) (q (q (q (w 0x1be405787e50fea 0x1b540ac8695028a 0x4dc3c986b902a2 0x1f940a286f9136e) (w 0x1ae40ac8695015e 0x1be44b081370f26 0x4dc3c986b9028a 0x4de05986b8815f)) (q (w 0x1a9a163c0b50d4d 0x343ca42cd8286 0x14f4454895c85ab 0x14f44ae43219416) (w 0xb1c110812a8683 0xd3e10a8010858f 0x1ada1afc94b02d9 0x3944f4436f84f6))) (q (q (w 0x145c2b7858c86f7 0x1ec1c7438389ee 0xa8a1cbc51d146a 0x19ea0e8c1d10392) (w 0x11ec2ae42498492 0xf66173875e8733 0x28ba1f1c22f103d 0x120e43384d30ab2)) (q (w 0x7544ab84a51231 0x13ac24181b30a3a 0x7561d484388367 0x15542bb82570705) (w 0x1cea0d9c8670366 0x29da1c1c0b3028a 0x25b43c14483828a 0x104c05a83f2890b))))) (q (q (q (q (w 0xd3430781b8890f 0x71401c8363069b 0xa941508955087a 0x194c32885a707da) (w 0x420e2c0f10a5a 0xb94375436385c6 0xb642e5449194d2 0x12bc2488784895f)) (q (w 0x114c24944918b96 0x15cc1298578895f 0x13261d0849484a7 0x3f2122c2450b35) (w 0x131c41840fd85c6 0x13be28e851903f6 0xa8a07ec0fd0351 0x6a615f8401107a))) (q (q (w 0x13f6205840d0c0d 0x145e2f9865b1309 0x4c0e5824d11fd 0xbe404280db0346) (w 0x1c42042c12901ba 0x22320d1c39d073e 0x72e1c6838f0686 0x11a43ea89250875)) (q (w 0x16f4462824d889a 0x29c1e781128a63 0x275c21380a48227 0xf3403b80d8814b) (w 0xbd203bc0a70226 0x9f43b34085810a 0x3c43bc40a78efa 0x22741fa40d98faa)))) (q (q (q (w 0xf3e2ea81b28227 0x14ce51088971505 0x7e22aec4fb0ffd 0xf341d841f989ba) (w 0x421d8c3f507ee 0x1ae21e6c2dd09fe 0xfde40682b91462 0x1e4c53f880b0366)) (q (w 0xe141fa44dd8812 0xdee276837a89ff 0x28022b7c4a50319 0x140c3ff458d881e) (w 0x16de175859b8022 0x1be407886090fad 0x9c0fc45ff8b6e 0x147c28e838d071e))) (q (q (w 0x9e173821900c2 0x7e62ae88050b36 0x203427382b90b09 0x113423a838b146a) (w 0xd5436a84490c1a 0x49c3eb80df01c2 0x1be405787f510a6 0x22d42f988170b6e)) (q (w 0x4dc3b046078bea 0x17fc3a2812505ce 0x205c303804b00a2 0x16dc37c80af0be6) (w 0xd640de84e48c0f 0x2bc09b8124837b 0xb9c3b085b70df2 0x120c1418aa6826f)))))) (q (q (q (q (q (w 0x180c04185930d72 0x1c8c3f987a5065a 0xa0e2db86f9015e 0x137606084dd07e9) (w 0x1be40de82830f8e 0xb9c3b082ef0b6e 0x17fc09b85bf1142 0x8241c784a5063e)) (q (w 0x1343a282e70ec2 0x1be4057804f00a2 0x1372026c6070b6e 0x1d842df88a105de) (w 0x49c1c7831f05ce 0x2bc2db86f90bfe 0x203430580c8826f 0x120c54182b111be))) (q (q (w 0xca418e86b904f6 0x129415681370f8e 0x1fd41738761071e 0x7e434a804d0c0e) (w 0x1dec2ff855d100a 0x166c05785b70df2 0x288c072856e809b 0x1b5415884eb0b22)) (q (w 0x230414a82f7101a 0x2bc3fa80110402 0x2be3bd85b70df2 0x7d43b084f707ed) (w 0x13402580af05ce 0x1be40fc86950c0e 0x1574402877b0b6e 0x2be0f884f6809b)))) (q (q (q (w 0x1343da85010ffd 0x1e4c16e859a809b 0x13ac544404d809a 0x4de39b82f68193) (w 0x219a0f8c3551251 0x18220d7c4f7035e 0x9ec47a41f98096 0x304110820a8507)) (q (w 0x1124485844a852b 0x1f840a386b485df 0x22043df43f78dea 0x296c3f144dd85ee) (w 0x15be19786ee8abb 0xfd22dbc2e70ec5 0x295444745ff816e 0x180e2ac84a1093e))) (q (q (w 0x181e4aa85250f7d 0x17a446288b50542 0x114c42980f10b7a 0x183e5238a328c17) (w 0x76231bc40f0925 0xc641ee41d98966 0xa0e0a2828287bb 0x2a5a26cc55909b1)) (q (w 0x5c450a43118622 0x24618480908c77 0xf4203bc14f00ed 0x158400643d1895a) (w 0xc4618c8310801b 0x4de0288201026d 0x1b8218cc40f0b9d 0x21ec31b4649923e))))) (q (q (q (q (w 0x13ce43b84f28cb7 0x118422480f90d89 0x14d207cc435089a 0x2a04358426d84da) (w 0x1c9421c44618016 0xae456688548cbf 0x14740ef85188ccf 0x1d520efc37109da)) (q (w 0x4821b8c6af0166 0xa243be411f823e 0x192437d41218d4a 0x29e053874a8c93) (w 0x1d7c3c8827d100d 0x77e0ef86588cf7 0x7860b281e113cd 0x120a344c27d1505))) (q (q (w 0x2cc35346958572 0x1b0622987b88d73 0x1dfa366c6950f11 0xb1646d86c5058a) (w 0x1b3e35e85171011 0x2002360c6c10f55 0xaaa36ac7b70a02 0xf1c22546eb8a92)) (q (w 0xae421843c78892 0x22d408084e28863 0x61c22986310382 0x66c29d8797095e) (w 0x14d443482e70dd2 0xba4062840904e2 0x144de82e10476 0x4063c387890782)))) (q (q (q (w 0x6120c3c1f709b5 0x764272419b85d6 0x24743cb41d989be 0x1e3a138c44d08a6) (w 0x200a37cc79109f6 0xbac40a471789f6 0x1c9610a89308e47 0x1cf404a817d0a71)) (q (w 0x12fc1ad8403088e 0x18ea1adc445077a 0xa8414f80350386 0x73619b81cc806b) (w 0x12fe194854f1299 0x8e229cc9fb1369 0x140c37a42038406 0x153e27d86f68473))) (q (q (w 0x1cde37a850310e5 0x5b239dc50306c5 0x13ec5654745804e 0x1fc427d87ec8e8f) (w 0x11de23d8477111e 0x1ad44dd80e30235 0x1bd43e986d10f86 0x9344b889ba8237)) (q (w 0x1b4c3e287d50d6e 0x2c408d84fb0dee 0xe3c0e5834b0652 0x11fc2268061104e) (w 0x11dc18a881508d2 0x25bc35b40b18f66 0x249412686290b86 0x128409c846908fe)))))))) (q (q (q (q (q (q (q (w 0x11dc19487c50686 0x290c447424d8f66 0x1d8635b86b3062b 0x1bda18ac5590629) (w 0xc5440a824d05d6 0xbac08d424d8696 0xca4126881509f6 0xd2c18a87b308ee)) (q (w 0x46e234847f089a 0x1d7c4d384130ec1 0x201446582e7100e 0x1bdc492865f0752) (w 0x11fc22687d50f8a 0xd14194831f08d2 0x46c1c6806d0096 0xd0c2508139102a))) (q (q (w 0x269a126c4770f66 0xb9c400875d1022 0x38c32f88d91196 0x1f4c36887c30dea) (w 0x128409c824d09f6 0xd141a1804b00da 0x205423b838d0652 0x11a423f844d0f66)) (q (w 0x4208dc11b063e 0xc5408d424d83ea 0x104c46788108237 0xb9c09c82491402) (w 0x23a410b889b14ce 0x27c01584f70daa 0x19644e584a5111e 0x11ec3e0801109d6)))) (q (q (q (w 0xb5c21d431588d2 0x1f4c36886f501c6 0x140c423801085af 0x4e41cb813105ae) (w 0xd2c025888f0c06 0xe3c2ac84f709d6 0x11fc22683150716 0xd2218ac11b08d2)) (q (w 0x1b4c3ea86f70a62 0x11fc22682d709f6 0xd2c40a862d08d2 0x46c1c7804b0716) (w 0x18b409e83150f66 0xc543d988150162 0x1b12058c47f0236 0x21dc3b780e30606))) (q (q (w 0xb5e46881248237 0x145a0d8c5490361 0x246c41443038826 0xc5632685e9124e) (w 0xe5e357827b0f0d 0x1bea23bc9cf0ea9 0x1024257447b93c2 0xfd41be88368a2f)) (q (w 0x205c31785bf1142 0x12540e6849286fb 0x17cc31782f705ea 0xadc2de88170b72) (w 0x14c60028950839b 0xdea2acc52311cd 0x65418e4317862e 0x28dc12b80d686f7))))) (q (q (q (q (w 0x35e0b288bb0362 0x1aec3ca88ad1459 0x120624084f48363 0x13d628382a70639) (w 0x1d9a283c33b0595 0x16f445a84010e76 0x100c09686e50692 0x11341ef86c70f0e)) (q (w 0x126c2e084a30272 0x254c18e89b50f2e 0x138c27384ed09d6 0x1e3c1c6804b0f1a) (w 0xe340fb8184825b 0xa8a096c12d0f1e 0x6bc11244a3907e 0x40c496422589ee))) (q (q (w 0x18b63c188bd0786 0x18b631683791341 0x226c32fc06b0021 0x1c323b0c78f0a06) (w 0x226a3bdc03b01f6 0x1d843bd8793925a 0x1ebe03281848f4b 0x1e941e1870d1136)) (q (w 0x38416347a58ec2 0xa52163c6c70dca 0x1d9c170874d0082 0xe8c3d78325058e) (w 0x1b94025803f0896 0xfe3d283eb0c5a 0xfc38683c30f25 0x6a43cb403f8ec2)))) (q (q (q (w 0x18dc20487950366 0x24bc20041b38926 0x1e2443289651282 0x22d431786f90366) (w 0xabc2de88170bd2 0xd54421844d0082 0xf0c08287671136 0xfc06f803b0e1a)) (q (w 0x1e3402587a50d8e 0x18b437284350ec2 0xef43c9403f8f1e 0x292a0d9c03f0f0a) (w 0x11343c48797057e 0x210c0208945115e 0x14ec20484f5054e 0x1d9c29a89630046))) (q (q (w 0x1b1c082809b012a 0x6cc01d877b0e1a 0xef431687610f1a 0x170201fc03f0f0a) (w 0x7dc26d89530c26 0xdec330811e8367 0x15242a5854d03ea 0x1e240b789010f2a)) (q (w 0x14ec353878d0366 0x1dc1d7411f80c2 0x50426a839d073e 0x16c42de88c50b72) (w 0x1de078812b0b7e 0x1dc3c481871369 0x1a1408f86c702da 0x1e2c3c6852300c2)))))) (q (q (q (q (q (w 0x20b4353808307d6 0x1d9c078812b0b7e 0x1b94025803f0f0e 0x140c37c80111136) (w 0x31429a874d0e76 0x2b4061873d0126 0x1d8438683c10f1e 0x1e5c1f286ea80ef)) (q (w 0x1e2424984af04e2 0x24e204878d025a 0xca420181430df2 0x1840c240c3880e) (w 0x205c31780c30d0a 0xe243c7804b0256 0x1c341e08023080e 0xfc3c380f10ec2))) (q (q (w 0x402061c6a70ece 0x8ec29a84330ae2 0x13ec3c840c58782 0xfa4062812d0203) (w 0x1d3411d80a10a6a 0x1e3c35380c30166 0x101c1c483290806 0x1c341e080770046)) (q (w 0x872050c03f0ec2 0x8c05086e500da 0x1d8438683c100ee 0x226a011c78f0e76) (w 0x24c3c8407780ca 0x262440b83a10c5e 0x10243c48857024e 0x402049c6850dca)))) (q (q (q (w 0xfc3c6810b0366 0xe2404982e300da 0x101c03680610686 0x25406f85310806) (w 0x1dc3868023013a 0xfc3c387610096 0x8e3c781850f1e 0x1962036c1e101ad)) (q (w 0x1a1203bc4eb143e 0x1e1a049cac5059a 0x82c411804b0c12 0x14f441440a18182) (w 0x28605087668187 0xb9c00882db03fd 0x35e078843c818b 0x40654188191045))) (q (q (w 0x1af437e89d512dd 0x47e01085948217 0x4b637a859f0fa5 0x140c0964141956a) (w 0x6ce28187e0830f 0x24b20fac5030d69 0x148210ec099012a 0x12c14a423b86ea)) (q (w 0x17ec2be4271863e 0x29ba163c61f114e 0x2a0a166c50f0a2a 0x9b42bb432590f6) (w 0x9b61da854b0806 0x7cc0e04343863a 0xd4427681dd0a3a 0x134c4d441c189b6))))) (q (q (q (q (w 0xe8605988228713 0x9821f2ca4d0fc1 0xfa60948125009e 0x132219c1670a71) (w 0x119c179404d85c6 0x84c25044d5893e 0x13dc51282248427 0x1342cd422589d6)) (q (w 0x14561408266809b 0x6e427485d30c89 0x16140e3802d008e 0x11c1a644e9822e) (w 0xa8c21d81c7005a 0x16e42f488c5022e 0x11e20985fe805b 0xe420e3c1cb0941))) (q (q (w 0x72e1aa832d00d6 0x1ada196c3110e01 0x109c35a832d09f6 0x2972196c6b312a6) (w 0xd36026853b077a 0x1a82290c73b0d69 0x24c54145398a06 0x9c35382490d3a)) (q (w 0x4435582dd05d6 0x1a942fd85030a02 0x1a9c226842e8a9b 0x140c00882dd0936) (w 0x1af4196854d0cea 0x10be29086a50d6a 0x14d404b812f0199 0xef44b18a05136a)))) (q (q (q (w 0x153619686b308ce 0xafc20082d30cd5 0x136423c84e70d36 0x1abc22685210d4a) (w 0x13424d853b0a9a 0x1aec35e842f0a7a 0x1a7a169c6b3065a 0xb4c200c613097e)) (q (w 0x126c2a6802b0456 0x10bc29d853d009a 0xb4e35d86bd065a 0xb4c217c7310d69) (w 0x148646786b485a7 0x206a200c40111cd 0x1a9c34e897d01c6 0x2b409c82ff025e))) (q (q (w 0xf9c4bc857704e6 0xcb4250849b07be 0x14e410b835e81c7 0x8f454e838d00f6) (w 0x1abc34d80e3063a 0x8ac200820308f2 0xb4c290849b0942 0x1af419686b30d6a)) (q (w 0x38e058849a80f7 0x127203dc07b065a 0x4be09c804108fe 0x1ee03d8aaf0d6d) (w 0xbac101c1f50d41 0xb4e53e8342847b 0x8f6358823d133d 0x132101c2dd0405))))))) (q (q (q (q (q (q (w 0x14ac02642ff8e7e 0x1adc05b875e8687 0xf7e059807a86bf 0x297a1f3c3150b79) (w 0x29ea18ac315089a 0x58e10f887502c6 0xa4a200c8690099 0x14c4026429387be)) (q (w 0x229c27f820a87bf 0x30431c862f0b86 0x1eac2cf876a893b 0x4227fc5050f72) (w 0x8f4353452b8e4a 0x73e0e785c68a63 0x1a7229cc6790cf9 0x14e629c81590292))) (q (q (w 0xd22a6c0f10e51 0x15c60d0822f04ea 0x4a41c2837f1301 0xef4026438586fa) (w 0x15462a8804c877b 0x13229ac5350099 0x1524026452f8a5e 0xed61da804c8a93)) (q (w 0x1321dcc3b90099 0xf0402643c38786 0x152e2a5804c8783 0x12922bec93d0099) (w 0x279c02644a58a46 0x166e313804c8b2b 0x13212dc52304b5 0x2a4402645d3937a)))) (q (q (q (w 0x184e29188ec8bff 0x132313c5231455 0x148c32a40f781ee 0x95612a804c8c5b) (w 0x132322ca050099 0x2aa4026465592ae 0x19863a0804c8cb3 0x1320b2c1650099)) (q (w 0x190402645758aea 0x129e253804c8c83 0x1320c6c5230319 0x148c1e4417b82f6) (w 0x19e655b804c8793 0x132015c02b0099 0x148c1cc4445888a 0x27e04f804c8733))) (q (q (w 0x1321e3c523078d 0xd6c02641e183c2 0x148e333804c86b7 0x132240c4810099) (w 0x1b4026403f807e 0x9b6136804c80db 0x132333c9630099 0x16402640238046)) (q (w 0x136169804c80b3 0x13e2169c4b50ef1 0x24542c044f984fa 0x57411e469b853e) (w 0x51c0ae871c8d3f 0x26e04d85348d43 0xe04359c1390941 0x1bac35087568dd7))))) (q (q (q (q (w 0x59c25046a18d46 0x1bae350872e8d47 0x26d2386c169093d 0x1c360b4870d08fa) (w 0x1d7417185030e59 0x1c9639083628e3b 0x12c4428a650719 0x1d2c37582910be6)) (q (w 0x12840b086e10e3a 0x11fc23587650eaa 0x1d341c086a1089a 0xe0424d46eb8492) (w 0x1c7456386ea8e3b 0x11fc24d46eb8702 0x1ca627384308e3b 0x3943a5872f83f6))) (q (q (w 0x1cb437582e3032a 0x11e428085030ea2 0x1c743b2849b089a 0x1a843ad81690e9a) (w 0x128431a875d0702 0x143c2c041958702 0x94a287c2b9150e 0xc621c4c38909a2)) (q (w 0xc663be8771014e 0x1ad2108c2110021 0x6ec00846eb84f6 0x17cc48282f68377) (w 0x159c41782f48e3b 0x12143db87830e5b 0x1cb613e872c8e63 0x2e230800b0ddd)))) (q (q (q (w 0xbfc33c80970cc1 0x76c496425584aa 0xe043338645077a 0x295443841db87ae) (w 0xbfe27586590a92 0x30a230c1db0aa5 0x1bcc3d640c38c96 0x191613e82f48aa7)) (q (w 0x192e16289470f2d 0x191232cc66b1419 0x13ec44a465b8cb6 0x62c3ef84b30962) (w 0x98a0c5c18f0322 0x103c044418f821a 0x32c1e4419184fa 0x16c2f887188197))) (q (q (w 0x47c06744b190ae 0xd6430044b38132 0xe2c17380110a06 0x17c604c83fb0536) (w 0x2640678021122d 0x247455a40218be2 0x140c40a8777025a 0x31417082e70022)) (q (w 0x2641e283e1126a 0x1b7a010c5f10042 0x10429c86a30d5a 0x31401080990dd2) (w 0x27c2010c5f105b6 0x8604c802107fa 0x31632582c50ecd 0x33e3ea84fb0fa5)))))) (q (q (q (q (q (w 0x8404c822b0199 0x2052010c4b307f6 0x12c19340cd85c6 0xb161718768825b) (w 0x4208fc11f01a1 0xba401043278366 0xf861758326878b 0x180208fc3c5023d)) (q (w 0x47c06382eb030a 0x266010809906b2 0xf1401283fd01a1 0x9409a8390804b) (w 0x10ca010c0210132 0x62c18e40258316 0x31e0c588ae8133 0x2562068c18b12a5))) (q (q (w 0x62c53e411f8316 0xc760c585d4826b 0x17021acc18b08dd 0x62c51143918316) (w 0xfee0c58922878b 0x252201bc18b006d 0x62c33043fd8316 0x11be0c585748867)) (q (w 0x10aa210c18b0841 0x62c306442b8316 0xaae0c582aa8967 0x25022bac18b0e01) (w 0x62c4f745c18316 0x11e60c584788bab 0x26d2154c18b0551 0x62c07a45f18316)))) (q (q (q (w 0x2960c580a481eb 0xdea1e7c18b079d 0x62c18b437b8316 0x77e0c581de862f) (w 0x13520e3c18b038d 0x62c27a44d58316 0x58e0c5816289eb 0xbca026c18b0099)) (q (w 0x62c38642f38316 0xa360c5828c8c03 0x952306c18b14c1 0x62c17f42558316) (w 0xbfe05b85148317 0x4fe09f80c106b9 0x3721aec3a30801 0xd9e1b380db0a0e))) (q (q (w 0x84a283c2390021 0xfe44694515842e 0x192e05986a887f3 0x1b9a14ec29d04dd) (w 0x864109466185d6 0xb8c54187688cf3 0xbe40fd84f68d47 0x248236fc27d0d5b)) (q (w 0x35a185c3090616 0xd6206bc309060e 0xef41aa8843129a 0x1da4425879c860f) (w 0xa5402582e30c12 0x1e72182c309060a 0xb8c3b480d70c12 0x14543cf43098dce))))) (q (q (q (q (w 0x1a1c0a4814b0f02 0xc1409c830900c2 0x187c30c85c3118a 0xbac37380c10ea6) (w 0x14043d043058f36 0x1e62182c3050f32 0x13dc3d343098a02 0x52417c86a303f6)) (q (w 0x14043cc80270d0e 0x1b9c06b86290bf6 0xff20a4c7690f02 0x10c0e08109012a) (w 0xef4183892d1086 0x5243ce83090087 0xc1417582dd05c6 0x192c37341498f42))) (q (q (w 0x1982182c3551296 0x1e64182879d01ae 0xfbc1f68a210a02 0x1e8418586530ca2) (w 0x1cca06bc2c50292 0x1e8406b81498a06 0x9ec16e878081af 0x1e840a480d70d52)) (q (w 0xfec15380f681af 0x10b207bc3bd06aa 0x13ec3d0414980d6 0x27ca06bc0d70f46) (w 0xa9e0ee89d30bfe 0x1524036858b0269 0xc1628b8a0c858b 0x1e82184c2b7151d)))) (q (q (q (w 0x1d3c17387330a06 0x161c24d40d781ae 0xb1601582c48617 0x49a1fdc9f50249) (w 0x102420145159056 0x161e1d980988a2f 0x162e22484370211 0xf04203832907bd)) (q (w 0x18661aa857c8bff 0x4922c3c58707f9 0x50c372462992ee 0x192e29c86a70d0a) (w 0x19863e0852b0f65 0x1a92343c0f10c51 0x17ec19582f91226 0x12ba351c4af0c72))) (q (q (w 0x132211bc453046e 0xeea0afc15f0bc2 0xeee06b8451089e 0xef41ad894501a1) (w 0x113e1da840286b7 0x2022264c1e31029 0x1dc4cc446f88de 0xf961f287c280ef)) (q (w 0x125a2f0c40f092d 0x1dc0ef46a98822 0xd7c2ae89de80ef 0x1ada0efc7e307d6) (w 0x1674321435f8906 0x5c1b2803303a6 0x10ec08b8585011a 0x16e445a8125142e))))))))) (q (q (q (q (q (q (q (q (w 0x17cc2fa8817110a 0x120a046c0d708b6 0x25ca08bc79105a6 0x6d41c682a50096) (w 0x1ecc1aa89cd09ca 0x40c37b80fb01be 0x1d7c0828779045e 0xf7a0e9c4a51566)) (q (w 0x13a2169c0950c12 0x18a42de85b9116a 0xafc3e280c10c46 0x170440486930bfe) (w 0x25406f8469138a 0x1b4c08287790dee 0x140c40a8ab30ebe 0x1ecc421844d0ffa))) (q (q (w 0x3ec0e989cd013a 0xb743c842bf8206 0x1fbc38f81cd07bf 0x1f12234c0d70fc6) (w 0xabc311804b05a6 0x210c22682bf08d2 0x74c4e688150f66 0x27406f8ab30ebe)) (q (w 0x4143bc81030dee 0x68a04ec0fb0da6 0x18da081c0d707d2 0x52c0ef41059076) (w 0xe343f180610d26 0xbac37b843f08d6 0x126c2ae414b84ba 0x1adc0a189a50812)))) (q (q (q (w 0x3041d186930f8a 0xefc3e282eb0dee 0x273432382948347 0xe8c0d1843f0296) (w 0xbac37b83bf0f8a 0xf640fc809d138a 0x182413889648297 0x20520e9c3a30347)) (q (w 0x514299414b8296 0x24b20efc27b0166 0xc2204ec09d0296 0x1eca0a5ca271116) (w 0x21f45414271813a 0x206410542bf88a6 0xae41af43098c8a 0x20221afc77901b2))) (q (q (w 0x36424182b904d6 0x20541ef86b70ef2 0x1c8c37b8271019a 0x9ae16e8814819b) (w 0xae414480b507f5 0x175440488070f8a 0x51424f847f0842 0x3643bc82db0f22)) (q (w 0x1bdc066875f05c2 0x1adc25082710e46 0x33609b81d6816b 0x4de39186f70572) (w 0x4dc404847f03c1 0xb840a9877901b2 0x1bdc138828b051e 0x5a43c881390e46))))) (q (q (q (q (w 0x4de05a81670d26 0x163c06c82b10905 0x1adc23f85490592 0x1a520a9c1690f22) (w 0xb8c0f0c77901b2 0x1c8400881531012 0x9c409b875f0526 0x1e4435b87230dee)) (q (w 0x2d40b3869302d2 0x14428a413784e6 0x146173801110c2 0x4dc14b82e101b2) (w 0x1c8c37b827104e6 0x1a4c0b487910272 0x14209bc0b502ce 0x1a4c35b88070512))) (q (q (w 0x9c439186f701b2 0xac415c846e80a3 0x36402880cd02a7 0x1c8c37b82710ef2) (w 0x1a4c0b487910272 0xb8409b80b502ce 0x1adc13d872480a3 0x59c34981690f22)) (q (w 0x2d4028875f0526 0x15a2066c7230dee 0xa2e2c7853b13b2 0x54c23f882d100e) (w 0x120c40485bf0562 0x1de406c81e10742 0x1443af827b019a 0x5a435b8791026e)))) (q (q (q (w 0x9c43ea80b50272 0x284a028c7230dee 0x1a4a066c77901b2 0x9ec06681670e4a) (w 0x4e435b81690f22 0x2acc3af8293016a 0x9c439186f700a2 0x1d7c171811680a3)) (q (w 0x1adc492881505ce 0x14413886f704d6 0x89c1ae40518e46 0x10243bc82a111c2) (w 0x59403682c90562 0x212422988090a92 0x16f42f487d5089a 0x124a05ac5bf1142))) (q (q (w 0x205c31780b50aba 0x2d63e287e30c46 0x1443f1827113b6 0x1c8c37b8ab30ebe) (w 0x12bc12383ba822f 0x20b431785690926 0x1ef42df8817066a 0x30431189a7130e)) (q (w 0x1e4433d814d026f 0x54e403875f0fde 0x1adc0a38281026d 0x1f1408b8807153e) (w 0x1bdc13887d50fde 0x1d7c02887e30e46 0xce41dd41179566 0x15ac24984af048e)))))) (q (q (q (q (q (w 0x205c416862f0ad2 0x4944c3899b0b7e 0x1f8c40380a3026f 0x1fbc13887d500a2) (w 0x2acc3af87230dee 0x2acc403875f11f2 0x1f8c39186f713b6 0x28e028882100a2)) (q (w 0xebc46283610875 0x49416b8a530b7a 0x51c20b841d08a6 0x25c20086b71012) (w 0x20c2048403015a 0x1c8c37b87d50fde 0xf041f580510fc6 0x20e0518271022e))) (q (q (w 0xac416784830f21 0x12bc226880902ca 0x205c369862f0926 0x51c05981251156) (w 0x1d7c05180830d6e 0x1bdc13887d51566 0x20e02887e30e46 0x204bc0d70b2d)) (q (w 0x35c2ce400181ae 0x45e06b85cc8147 0x1c420f0c0d7061d 0x35c2c9428f81ae) (w 0x93e06b824e852f 0x6a164c0d70635 0x35c245401b81ae 0xb5e06b84ca859f)))) (q (q (q (w 0x17f20cec0d70339 0x35c22e42e381ae 0x2e606b80b8861f 0x1d0a130c0d704c1) (w 0x35c047431b81ae 0x3ce06b80f2811f 0x212165c0d70595 0x35c27e408581ae)) (q (w 0x73606b81cc86bb 0x49a06bc0d706cd 0x4442494367902e 0x205c2d8862f01b6) (w 0x2cc24189a30b7e 0x1812088c14d04f6 0x43c27943af80ca 0x46e091811a821f))) (q (q (w 0xaba1ecc48d0d3d 0xabe07082b712be 0x19ba1efc5030da1 0x7fc28383df055e) (w 0x1a5a157c0110082 0x8041bd868f001a 0x138a100c00303f6 0x19bc28188030e52)) (q (w 0x4402282e10402 0x11ac23a84b1007e 0x12c03284d7055e 0x240018a71071a) (w 0x15f417482e105b6 0x1124226844b0772 0x19440a404586ae 0x29b2022c04514da))))) (q (q (q (q (w 0x7c201dc0450076 0xee01d8045894a 0x188a032c06514d9 0x19fa100c0c10442) (w 0x886536806300b6 0x4f411081391365 0x886536806300b6 0x18d2157c3f90715)) (q (w 0xe8c07e8239052a 0x18c1108735063e 0x1940088a6d0096 0xc040b643b98076) (w 0x1cd41a283b90a3e 0x16c1ab82af0942 0xc30b85c108d6 0xd5c2258a6d00c6))) (q (q (w 0xd5c30b85c1129a 0xd5c022857c80b7 0x22c44598636808b 0xc7c46385730ec6) (w 0x141c07e838b0346 0x7c4297837509ea 0x1124226803d09c6 0x241e3844b0746)) (q (w 0x18c110805b008a 0xd5c01d806514da 0x68c3ab40038006 0x112c1d185070006) (w 0x88402d804501fa 0xec1ab8a6d00c6 0xe1ab893f00ca 0x5f40018a6b14b1)))) (q (q (q (w 0x111a004c4370006 0xa5c147403b877a 0xf6132853f0462 0x11627682fd0381) (w 0x127a02dc27d1339 0x70c1214063838e 0x153435740658342 0x140447841a18d7a)) (q (w 0x10c453c41a391de 0xbda0e0c89b1186 0x2cc066417582ea 0x1612066c6b704f6) (w 0x124a0f8c2bd03a2 0x229c43c83f3138e 0xb2a110c5f30bf2 0x125c19d801308a2))) (q (q (w 0x21e406e80db0926 0x266c01785e30b66 0x2cc0a3811904ca 0x4c07780d6805f) (w 0x49442f8493092e 0x16cc2d2887901ba 0x263a009c0b3028e 0x8d407784510a4a)) (q (w 0x16b42eb829703c2 0x21c1ed80a90b56 0x37406d833f002a 0x23a00ac247028e) (w 0x642288339007a 0x217c249849701de 0x16d440b8639024a 0x99c12380150b5e))))))) (q (q (q (q (q (q (w 0x198c2f189010ad6 0x51c059802f0026 0xa5c2cc4013883e 0x661aa8008802b) (w 0xb74374402f8bca 0x141a01ec48d05d6 0x1e3c0a3803d05be 0xf4008850302ba)) (q (w 0x762043c531007b 0x114c41a40a993e6 0xa8c44481d481af 0x46625c852881b7) (w 0x2a120a3c0b31335 0x5763608a790a02 0x7661178281028d 0x78649388630c89))) (q (q (w 0x8c63c380f10ecd 0x3ee1df80fb1259 0x80a11ac42304d9 0x94429a4203807a) (w 0x1ec358424384b2 0x94616e8326848f 0x8ea101c0250406 0x273411185f1003e)) (q (w 0x80c0058975079a 0x17c2005c2df0272 0x19fc09e813908fa 0x19fc24f82df0016) (w 0x2e09c82df0016 0x242200fc3c10135 0x1f0204dc4390532 0x19e033801100d2)))) (q (q (q (w 0xbac008842d0f81 0x53c363406780ce 0x1f82034c1550d0a 0x94325413d93fe) (w 0x9600586e90082 0x2c043406780ce 0x6b4014408787c2 0x1a2014c07d00fe)) (q (w 0x4e4250832d1362 0x4e42f880870016 0x14143644069810e 0x26fc2ea88e302a2) (w 0x1acc17580110016 0xdcc014400b80f6 0x19c09c842501a2 0x2c02f868b0942))) (q (q (w 0x9403480870272 0xca401083fe8017 0x86400840259276 0x19e19480988053) (w 0x101a034c4f10b29 0x44a03dc4051106 0x1f6247838f063e 0xd741fa8335092d)) (q (w 0x37203fc45f061e 0xc7c0234087948a 0x53e28083e48227 0x54610084c10389) (w 0x17ec2e185b50109 0x1aa44c3863901da 0x55619284ae810b 0x16fc09b882d0951))))) (q (q (q (q (w 0x176a0d6c82301e2 0xd043ed415382a6 0x71630f866505f6 0x42e08583210edd) (w 0x14f400d8a1907e1 0x193c45384530752 0x125a00dc4af0c5e 0xdf424e812906fe)) (q (w 0x228402d83f28403 0x1dfa02dc82d0b46 0x297a06bc76f01ae 0x238a101c3a908a6) (w 0x1dc211dc01109fe 0x20cc3e640d781ae 0x9b6178857084b3 0xa3e3ae870f0d21))) (q (q (w 0x6c52482b90e15 0x2a7a00dc40f0a7a 0x16f214bc40f1542 0x30436e4299862a) (w 0x1d94425877e855f 0x41442542cb8fb6 0xcd400e8090820b 0xfd44708267092e)) (q (w 0x117c076810d10f2 0xfec2f985f9058e 0x9f415c86890cb6 0x1544168836a803b) (w 0x86610c851c8123 0x1182168c86f0c6d 0x103c00e42eb8182 0xbc62268640803b)))) (q (q (q (w 0x249a17dc4d108f1 0x1e543b1880f0572 0xc0615c81e085fb 0x4da18ac0130d49) (w 0x1fec3e886bd0166 0xc9614981008643 0x1abc2ad82890b75 0x1a243dc43278fb2)) (q (w 0x1e0c3b587b70ea2 0xabe20782ae865b 0xce61da89b9094d 0xfea19dc3030d49) (w 0x40219fc11b018a 0xc0c35e43418182 0xd5e40782cb102e 0xeba1b9c0cd0ebd))) (q (q (w 0x11c353437580d6 0x117c24a4047863e 0xb8c31f437d8726 0x1cb420d81a5099e) (w 0x69629e85bb11f6 0x1541ca8323070d 0x64c31e80a305c6 0x11241d1834b0a5a)) (q (w 0x67202ac44d088e 0x12541ea81c9072a 0x15444885830862 0x22d443c829f06fa) (w 0x3a42f386110c9e 0x17d42fc80df01da 0x8bc54381750be6 0x76435b40558572)))))) (q (q (q (q (q (w 0x31e063802e8147 0x16a074c44d005d 0x13ac12d405b8182 0x4a405f82608327) (w 0x72629b81e9024e 0x12c31b807d0bc1 0x30402d890f0c66 0x103c2ee8765045e)) (q (w 0x1f624186ba80b7 0x170c0e4425b856e 0x292c44886390a86 0x72615c840f0c6e) (w 0x11340c9831309b1 0xa942f683ed13da 0xd2c48c81b501e2 0x8bc252886b09d6))) (q (q (w 0x63405789188327 0x98648380af894a 0x100c2af83b70131 0x20543d981490c26) (w 0x33c07880a28293 0x22420481488147 0x266c2e580ad0146 0x18d4117827d055e)) (q (w 0x3c440a81bd05ce 0x12943d98995019e 0x2bc1308aa51532 0x526106815e8147) (w 0x27604e83750c11 0x27427d881d0111 0x2054173863504fa 0x28c54c87b3154a)))) (q (q (q (w 0x188c2e54089815e 0xb9c310832c8147 0x23ec33a827d0bf6 0x14f43e080110b92) (w 0x230c53c82b90daa 0x57e3e081d6815f 0x1d7402a827d0349 0xae428087eb0e36)) (q (w 0x12f4086885a80ab 0x1d4439885f3045e 0x57c02a832d0f62 0x14f415c80af02ba) (w 0x230c53c86d514ea 0x153202ac5090112 0x179c44288b50c0e 0x2be15c85f30bea))) (q (q (w 0xcc19b836107a1 0x27b425784950f7e 0x179c1f688790cd6 0x182c17382fd0bda) (w 0xde43ec86cb01e2 0xce3be880f0572 0x22d41518aad0b09 0x6962f985f50bce)) (q (w 0x11240e580df0145 0x19ac2c2844d0012 0x9b42f685e70b4a 0x2a0c54382e70ec6) (w 0x139427381b5034a 0x44019835509be 0x1df440785030572 0xce25287f71002))))) (q (q (q (q (w 0x18cc41686770acd 0x15fc18d84e7092a 0x173c20d84150a12 0xe7410740a388a6) (w 0x12542b384cd05ae 0x19cc3388879105a 0x140c28481fb0146 0x28e22985cf082a)) (q (w 0x22d443c831b0929 0x28c17c85f50bf2 0xb0416184150836 0xb9c05388fb0b9e) (w 0x1c1c3b9850908a6 0x1ddc28180110a7a 0x3ec0e587088147 0x2a6c1f9420d8006))) (q (q (w 0x1db40608319058e 0x986053874b0b96 0x83407c84f90d89 0xb9c3a582610396) (w 0x44051876f06aa 0x1dfc3bb853d0a06 0x28e04480550066 0xb9c3b281d90d79)) (q (w 0x200c4ea85030022 0x28c04480550066 0x172c00d832684c3 0xae41bc800d0196) (w 0x1264143863a8197 0x23ec3ac80310386 0x137418084a3015e 0x14f407884530c16)))) (q (q (q (w 0x12f40c740af8572 0x9f4344872d0be6 0xae429e87d30eaa 0x2be2cf80ae831f) (w 0xcc13080cb031e 0x32e051808900aa 0x24b406280df03c1 0x72c0bc83bf01f6)) (q (w 0xc13e805b0b96 0xb444a685ca80b7 0x1124177844d0966 0x19d42d382a301be) (w 0x1d944fb82b90b02 0x139c17381b500b6 0x67c1aa84df09ca 0xcc05180cb147e))) (q (q (w 0xce02a8089094a 0x96418082e70ead 0x1dc404487e90fce 0xcc3f085030022) (w 0x2a0c17388b680b7 0x139427381b5034a 0x4402d835509be 0x1f843f485030572)) (q (w 0x129402a80330ee2 0x2bc06740338112 0x157a02acaa51566 0x16e23985e50006) (w 0x241c1bb80550f66 0x2a640198089094a 0xc7407140338066 0x203c02ac0330732)))))))) (q (q (q (q (q (q (q (w 0xa4c5104089954a 0x2be17387648147 0x28e3bf810d0146 0x172c20480250721) (w 0xa2405183030d9e 0x2ba051c5090d7a 0x31436c80e103c2 0x29e428180110146)) (q (w 0x22402a877f1006 0x13d454540558066 0x205417383728147 0x1ecc25289950146) (w 0x7645598634815f 0x2ba065c90701e2 0x28c06780cb155e 0xddc3d984a5132a))) (q (q (w 0x156044803300aa 0x16da00cc46b0031 0x15400886bb03be 0x22640085030efa) (w 0x257422685750b95 0x17dc45a882d0afe 0x146c08540af8bea 0x11342ba802f0b96)) (q (w 0x19742e188b50afe 0x147c26385670cca 0x139c05782f903f6 0x15ec09086a509de) (w 0xcc09188c30a7a 0x922057c0550112 0x1772065c289085e 0xae429e80cb01fe)))) (q (q (q (w 0x1540198089015e 0x2be38f85c68113 0x9f4065c2e70c69 0x118a07fc815154a) (w 0x74431580f101c2 0x142c19e819d022e 0xdb42f3882d0ace 0xf4c2f985f70956)) (q (w 0x177454188fb0cd2 0x14f448382b901fe 0x123402a8089154a 0x64c56740338066) (w 0x21ac0c683550f0e 0x1e5c3b384a51136 0x15601986f90066 0x1d3418f82950b95))) (q (q (w 0x12cc16a838b129a 0x1b1c1d1804b0ec2 0x384496860906aa 0x226c3b380df0462) (w 0xc410240898066 0xa944c6857f017a 0xfb43358125024e 0x194432785c30b4e)) (q (w 0x18ea07fc4530ca6 0x159c01cc03904fe 0x231441682a5131a 0x42e2de85bf0bd2) (w 0xc6a08bc517046d 0x48624a8493066e 0x98c15280391319 0x18bc1f785a7110a))))) (q (q (q (q (w 0x39c15e82bb0c72 0x67201cc453045e 0x124c1b4818f866e 0x2b408b8039092a) (w 0x130c25b810b024a 0xeb41d380ff0a52 0x26c15d82bd0746 0xb9c3a6822f01ce)) (q (w 0x1c2c229801b0b96 0x140429e87670f16 0x1e3c281801109f6 0x179c335857e8037) (w 0x8bc2f582a5089a 0x6d427382e70e9a 0x1e1c1aa84e509be 0x1d9c25280890036))) (q (q (w 0x226c3ca80550a7a 0xcc3c785030022 0x179400c86c68037 0xe63b3823101c2) (w 0x15d423c85d50049 0x1b1c1d485cb004b 0x193445a80d30a4e 0x14f43b385e9118a)) (q (w 0xff42ba40898f2a 0x26e1d183a90b96 0xd4404d89910879 0x2b4025838d0696) (w 0x2242de8125024e 0xe43ca80550a7a 0x1be444d801b0f12 0xd940ce40898066)))) (q (q (q (w 0x10642bf89ed03e2 0xe44353844d0666 0x159436384090936 0x231445a882d01a6) (w 0x14f42de85bf0bd2 0x159c06a856481c3 0x10f4312882d0d4e 0xe341a583510136)) (q (w 0x49409380ad0096 0x1d9c04484b701c2 0x13ec3ca80550a7a 0x6c3c480390f1e) (w 0x22601986f91136 0x113406281b50945 0xd54017801909ca 0xe404487870bca))) (q (q (w 0x14f444d801b0f12 0x1d9c3ca80550af6 0x216a00dc4a50066 0x27f417a4033832e) (w 0x205c4e081248073 0x1563a586df0be6 0x1a9438a81110025 0x4e3be87070ee6)) (q (w 0x262044c8c90131 0xa6c19c817b097e 0x26e022831d0ba6 0x26206ac34509b1) (w 0x114194831d089e 0x35443340e180f6 0x294426c40d589d6 0x3a431b40e789d6)))))) (q (q (q (q (q (w 0x28e26b80a281d3 0x1f9c11382f10c19 0x17a41a184db0a9a 0x208c31485bd036a) (w 0x19207fc0f10572 0xa8c5418a870116 0x205c2f485f30a9a 0x19607882b90b7a)) (q (w 0xff2085c1a70fcd 0x15d41c68045006e 0x10b403d83290216 0x2b403281270096) (w 0x1f6407887f701fe 0x99201bc25d0efa 0x1662032cac9048a 0x2f405c808f0066))) (q (q (w 0xce07780eb00ca 0x19625684ab0b01 0x14ec1ad844d0b05 0x22d415082270a6a) (w 0x1dd2047c3bd0bd2 0x2e604884f7042a 0x46c1aa81f309ed 0x24ac17380550172)) (q (w 0x241c3be801b09d6 0x1ddc28180111186 0x1264161803280ab 0xce2fc85e305ea) (w 0x1d2c38387730629 0x1ddc281801105ce 0x241c46180250ee2 0x44c1c740b98efa)))) (q (q (q (w 0x82c02586a5017b 0x169430e80b90b96 0x1dbc08d810f0066 0xb9c3a587070ee6) (w 0x230c3bb85030022 0x1ac38440338efa 0xc49686090786 0x4446180df0066)) (q (w 0xd9a019c7770a06 0x1b1417a85f3011a 0x2363bf8707018a 0x4e00980250ee1) (w 0x172c31188170675 0x1d2c27d808d0026 0x4417380a70066 0x241c46187770a06))) (q (q (w 0x6c02a877f0efa 0x23ec29d801e8027 0x31408480f9003f 0x1dfc18386190396) (w 0x3a2046c3550006 0x2342e586231076 0xc242e5408d8246 0x64021804b018a)) (q (w 0x2343b885e5071a 0xcc009876f06aa 0x1dfc173874b014e 0x230c281801100aa) (w 0x48c3be8777120e 0x12c07040138036 0x6bc3fc4033815a 0x96c3b140558122))))) (q (q (q (q (w 0x31a046c7d901e2 0x2341aa80a79482 0xb9c0fe80550dae 0x1b5428184eb0022) (w 0x156400880f154a 0x18bc158856d0c6d 0x1362046c81712be 0x234093804b037e)) (q (w 0x1f842e580f1001a 0x140c04d84eb0fa6 0x2acc0af82e70022 0x295427584d8801b) (w 0x340588ab30936 0x26640d789f2801b 0x1212015c0770056 0x2804046c27d0c42))) (q (q (w 0x1ce401585cb081e 0x1f0453a84eb0022 0x1d2403a84948057 0x7342fa86310692) (w 0x26e15b8455005a 0x6c009800d0491 0x13dc10a80068173 0x1e078811b0122)) (q (w 0x1c0c340809b0d85 0xcc093409b8eb2 0x17cc3564033824a 0x2e40038033102e) (w 0x6c009800d0056 0x6bc30d40339256 0x22dc3aa809b0122 0x8640f1837904fa)))) (q (q (q (w 0x284436f409b89d6 0x1c04d858d0eae 0x4c006802b09d6 0xcc2e5892b0036) (w 0x4c006812305da 0xd1c15540078036 0x13ac2cd80e310ce 0x1e00d80070057)) (q (w 0xce25a84fb11b9 0x1ec253810700cd 0xa8c0258227036a 0x205c2f381270542) (w 0xbd41fd85f3015a 0x81c289854680cf 0x26e3f5871b0ffa 0xe3c1a883290fe1))) (q (q (w 0x20c1ba80b9871a 0x17cc17c809b09f6 0x1ecc2df8817105a 0x26aa04dc27d102a) (w 0x1ec1948099078a 0x49409380ad0096 0xcc3d984810136 0x1ecc03382b10566)) (q (w 0xce31a827d01e2 0x172c14b819102a5 0x1540918a990066 0x4c07886350036) (w 0x163c068830a8067 0x19c15885911356 0xa2a033c0b10f66 0xfec2df82b1105a))))))) (q (q (q (q (w 0x19c2e580c10c46 0x3c413e80330162 0x3400380cf0c6a 0x1e00d801300aa) (w 0x1f6c4ea83210fd1 0x44173876504fa 0x3602a88030a06 0x172c0128293067d)) (q (w 0x1d9413e800d06ae 0x140c404801105ce 0x1c4018a7909f6 0x1e00d801300aa) (w 0x882006c3bd01cd 0x16342e5403381be 0x13ac0158a75001a 0x4c02a815f011a))) (q (q (w 0x29a006c01b000e 0x34033c35509d6 0x644065400d800e 0x172c0518a99013a) (w 0x343d9881501ee 0x6c003801300aa 0x12c0e68126801b 0x11342e082d30fd2)) (q (w 0x253436c80df0212 0x48c1838619088a 0xd54001872b0ff6 0x191414e862280f7) (w 0xfbc173876504fa 0x3a431c85fb0b86 0x31418487648137 0xe3400c82e70096)))) (w 0x172c04d87e90bca 0x140c1aa801100f6 0x1c006880314f2 0x1e009801b00aa)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,14698537099),(3,74960485203569018073776159),(4,990912328437940358),(5,1761313),(7,1116972981198831736),(8,1425454),(9,74960485203536582010994719),(10,247603725516224686323537100806),(13,9150449853950691901471),(14,1393961288191071237026515345867653634431639574),(15,35726146524200334781242300260686430240),(16,14161666199),(17,968379482598424640),(18,9150670551779622117533),(19,132505044115601),(20,132503030603822),(21,1139547061341659250),(22,567606275991969294303941984082779070218257),(23,14765744335),(25,794823697488902752330318045206),(26,6368924221690545833409223779008552),(27,22655962915187369328610086678779601529162770415647),(28,36573843362462369485094944),(29,990912328974418034),(30,6509830169),(31,986393881107906624),(32,105563720744993),(33,72845861274073424381329522),(34,132505044361402),(35,103370500245949785586532407),(38,9187446934790850691186),(40,131956496031856),(41,79170139054095),(43,7969961829223347151006),(44,121510330515570),(45,1135039062661095631),(46,932325396946477086),(49,123708950970510),(50,208915598712892),(51,139104395944143),(52,1139547609688023154),(54,1139547609688113266),(56,1139547611030290645),(59,1139543212044271822),(62,74957828327451663943327770),(63,67797768039999964398932169738355474454),(64,123154966519841),(65,1080944732324888602),(66,9135466939254122107373613117001444179679960571926),(67,106690950460167170545598472),(68,968390482010407054),(70,74961001739456569301016633),(71,8458321943937046274774980425637914),(72,1139543209023873138),(73,105562780213279),(75,1787947744971800582),(76,14228750536),(79,9335174030110500823154),(80,5801281711855943810828698088898591),(81,1139534415481454799),(82,1121520016703471816),(84,111062755410088),(87,72539681738484405737193512),(88,16980386013),(90,338961118836927814842548535442753462722586),(92,8855405545862594674800),(94,103370795168674983570759705),(97,2535600816705977789725482202652727),(98,1135012671697158205),(100,1139543211641413789),(102,4868318102952823195203302232162335),(103,16107913306),(104,123709622509772),(105,940939013525403965817992208413),(106,139104865886407),(107,41875225666774144392830268248814780438),(108,8855419042361449373723),(109,284754017687187867269845041178),(112,626470505592066499589354668146),(114,136905372827849),(115,1139547061341577426),(116,106393552732303301987196960),(121,14942272559708702466054),(122,98967926169768),(123,1139531116678078578),(125,986406529786945683),(126,14362787926),(128,309512515282083774287235506198),(129,389299645075102643614248539636182877913105),(130,2454411750218125035474440857845791),(134,3383607),(138,29319845736435318991872026),(140,111829918476949987696984103),(141,981886983817388059),(143,136904298930380),(144,63145469517484062153555043572781842464),(150,43222492662000807533862934),(151,9335065929973333475361),(154,136903762043084),(155,1349350269887736214376938461898709597021224982),(157,1121528812863496361),(158,1008911880251293729),(159,26296534919090934823247901),(160,623987672086631186031477907488),(163,16926990841650492131721241),(164,4169401060404111015953),(165,29318849468124207614500886),(167,123159664336975),(168,10505691630570827628707259464676212057058280988698),(170,309514329630174497402702463008),(171,711654509541597217),(173,123158188392481),(174,1135026966690013277),(177,9187564034978500583605),(178,1139547609687883890),(181,123709555220625),(186,284745856294081232413839851546),(187,117659959279639),(188,94018043199622),(189,9150670508343744839794),(190,124804368777350),(192,14905419600110310195234),(193,1135039057291722886),(194,1425511),(195,65892286903110273748820000),(196,4442323119933164259420824033566753),(197,1139547611097423986),(198,76473708761177622731669619),(199,33853944740284237334806572),(202,123707273224246),(205,1302631),(206,4132561611054912176172),(207,1017933926202032302),(208,777502515040927716826748805144),(209,927843788424183835),(212,940929337986776363627123548186),(213,837755300987322429),(214,164715609056293214607369159134857245483030),(216,96723216018987999576948791),(217,15033172015),(220,1342097980676988938),(221,132506319167534),(222,124258706907275),(224,623984046563929265166617018400),(226,71783423479384008735369059903935291414),(227,1013431426086076558),(228,1393961288191071249412565052108287273867673631),(229,986406529787093127),(230,47688082829932397421023843468236267546),(231,33853944681719847845167138),(233,66196474082193008058695711),(234,12765664863547799822362),(235,1499182),(237,986406528108871734),(238,16174891181),(239,37783174906860529969782809),(248,114859537981668596111482906),(249,1062963325070352559),(250,385048),(252,14698536975),(255,12885426223),(256,1967611635298177712997310776205334),(257,2535585955985303265378411156332566),(259,123616834470152191827386402),(260,11806208971389213605905),(261,10551929453568162258958),(262,66196621656200031614771258),(263,2271877479334687806636249575604240),(264,132503030833198),(265,132506252083360),(268,132506990272657),(270,120410416013459),(271,139104932995265),(274,9335137989766394790032),(277,118761685901447),(280,8043645209524696244251),(281,11289920813158069854226),(282,1121514519010951282),(284,10603585566),(285,623987673857924007602229084191),(286,123149664657432),(287,502641438239300500158173913110),(289,115461137539186),(291,14429192216),(292,136352328237113),(293,114859759342597481028821024),(294,11879440430),(295,63140865398124028221031242144504447048),(296,15033966688),(297,9187523502581048852648),(298,8338914727845095194738),(300,8265123232001669980187),(305,11437499272096421175334),(309,1966273),(311,11437373169657520209951),(312,131956093378672),(321,2398324453952106733582),(326,136904298733725),(327,708156713909151691094148513823),(328,309512515282083774287235506190),(329,123698749366295),(332,3200501320853966764643850474150350518963355670),(339,75264524624090070355730546),(340,9187564034978970435768),(342,132506319446221),(351,309514329630138468605683499040),(354,76473745654661374050680946),(356,36272091640008665385730100),(357,5801393134317497750423480742182943),(358,37783101264017565484982304),(359,15089702383366206349318),(360,309521583812322030925807845408),(361,8080642263426685583474),(373,8080493622094966546455),(375,76170591763467142023053466),(377,136904298823840),(381,9187564044325758935197),(383,11437526309087280939033),(386,517287690242628605853346771535619414253600),(387,986406529786945650),(388,299607786041985620508739362830),(390,1017924578943811722),(391,15053106169082507141192),(392,136355616891085),(395,1121528812729393357),(398,139104395927756),(402,4563851673336907929162420318371871),(405,309514329630174497402702397472),(406,6490995069909336106780441988153376),(407,9298140884736309698590),(415,41875103907943641952497364479131246614),(416,2535526531840143661294372874616863),(417,1032479775902164654429017956383),(422,777492843671939859775008243771),(423,132503030800430),(425,132505849667754),(428,121510733349021),(430,15052993577442018517068),(431,594277112176903336191989309471),(433,1531950),(437,139104597450940),(439,1080925487582617655),(440,981884780364947479),(442,8855369496720516964464),(443,16913399932),(445,1121528812595151024),(448,14564114486),(449,2398324453952576544793),(450,240186967199484584104573526038),(452,9187564034978299248822),(459,981890277923299383),(461,14631419994),(464,86441553675610017862246425),(469,309514329630138468605683433504),(472,846853145309220564801958363154),(474,118211795902578),(477,2515308503280075556285756197109812),(478,120410953375858),(481,120410684416114),(484,8043748803866770071667),(487,139104932995276),(491,13825916982),(492,6510092321),(494,139104597319885),(496,15033688160),(497,34758831188952601950732314),(498,123159664443481),(499,5821678020403071053908916688052250),(503,3547447),(507,123155906347041),(509,19647258430245742634549270),(510,995413729243398294),(512,1139547609016713330),(528,1121520017105748125),(533,136904298463389),(536,37782916774043986778521632),(537,986406526230118514),(544,240188176272918688670088126495),(545,932356735510462518),(546,990912328974811250),(562,120960977551387),(566,4464548965583463874585),(568,16643981359),(571,8043618185727237677083),(573,1116979574979878942),(577,2398346975798534291481),(579,12618117929806504124441),(584,14362001441),(593,37783211921946417352228890),(594,1859699),(599,12987070831177367224352),(612,1966127),(618,136904298946720),(619,120410886234317),(622,309520072249192106574746091552),(634,120411087560908),(635,16980517040),(647,940931148534666677368243314720),(648,8265069192108837552161),(656,1687576),(657,309519467786282299260091490318),(661,136905372278830),(665,309519768837001462063827255318),(666,134154512908402),(668,86871082803233),(674,13724918087124272185396),(676,139104933027954),(677,136905641074802),(678,94905288935630121780789279),(679,131951999377438),(681,1008923978100318286),(684,9298280541962477576307),(695,9298167939323516395550),(707,8154447287109207785622),(708,56078784258071),(709,66499000662538279307149450),(710,596758430023459518457370312736),(714,1139547610761887858),(720,15089887040847405711394),(721,3449143),(722,3514655),(723,3547451),(724,37782916774058281973399612),(728,3449113),(736,123709890977992),(737,3547423),(738,61356379956211997005307926),(741,14362820694),(749,16107421726),(754,14698537095),(755,3383611),(756,3416379),(759,1711498158918041660),(760,123709488201888),(765,3547457),(768,123709488111773),(769,139104395993248),(772,14698537102),(773,2535585955985303143781221217329166),(774,123709823836364),(775,123158187483167),(780,986406529786921074),(785,10551929453568162258970),(787,9335169523761758806131),(788,18136064199188913963876374),(790,9187460451637516640371),(794,16107618358),(795,12987052816778924843040),(804,9150449851754554531870),(805,105563720646689),(807,3383667),(810,1139547610761625714),(812,8357145113593232685493246939848736),(815,113809051148334),(816,16711794857),(819,986407080079573106),(822,15101239456),(823,12482723887),(828,1085491216999776401),(835,27505276271257128777539606),(836,96718677800160054364004384),(845,37783211994004011390222378),(847,123151812403233),(848,12214255649),(849,3772978834236021518457662347804704),(860,864726316518465559),(870,4543735157975533664551676160458777),(874,16644685944),(879,96723400707105666021908512),(884,123158188507169),(885,56079455559735),(892,16107700288),(895,12214255663),(898,819735405792378934),(900,837749804301860922),(907,16912449649),(910,15201202613993601466400),(913,1966239),(919,71635385522569407101362208),(923,12953305118),(930,72845418448615270058803356),(931,79172421034033),(954,837768498281513018),(980,1049457474863251662),(985,1966286),(989,8043744286519219970071),(990,26296202859679909463449626),(991,14020088509750865256508),(992,1687599),(997,1135024762163830873),(1007,98967590600806),(1033,9597493264),(1034,1966254),(1035,3383583),(1038,136354475065433),(1041,10551947470165694996502),(1046,3449209),(1052,981886980193509403),(1053,2892063),(1058,11409399883),(1061,86441553801713007995387935),(1062,708131022280062442320593084447),(1064,13892698187),(1067,1008911880251637793),(1068,282280554095039643588122443794),(1070,837771247731761298),(1071,10551974489564368805902),(1078,19647258394216945615552526),(1084,3514721),(1087,11585046203638290464813),(1090,3383643),(1091,16926990787607296603275286),(1093,2580767),(1096,29319845722916825407553568),(1099,2629943),(1101,13825998912),(1103,1292563883072208918),(1104,3449175),(1106,26599578080260235488083990),(1107,3383639),(1112,9150593984536427307062),(1114,3416445),(1115,9150593972441799458873),(1119,120410416095391),(1121,13825949754),(1122,3416411),(1123,128107467563142),(1126,11437373169657520111647),(1130,13825720350),(1131,981847947531182163),(1138,981871589849776161),(1145,1134975280180830263),(1149,37783211921949166198521888),(1150,8892141388778314014750),(1153,9298275992726473170974),(1155,16107651130),(1159,26296202859679909463449614),(1160,14362992845),(1164,139104396001450),(1174,120410617798810),(1177,1687711),(1179,11584821018158558404634),(1180,968389382431228038),(1185,837756402579759239),(1191,118211594494102),(1197,1581102),(1200,1302574),(1202,14698537158),(1204,1135028616763613340),(1207,10551929440923711389721),(1213,8892141388779454971934),(1215,36574286084320138514333728),(1217,27808651491856696322809878),(1219,29319698112917294823981078),(1222,12765709902292852490266),(1225,309514329630138465305336471574),(1226,139103389212877),(1229,16926990841650492131721238),(1235,26599578080272879938953242),(1238,309517654397557380915957006361),(1239,11879669806),(1241,123709756276893),(1243,123709823377553),(1247,15101296673),(1249,13893214350),(1250,120410416210065),(1252,972895731106562248),(1258,9298140900131283918875),(1262,819742004003135622),(1263,542278793642921171429886263318),(1265,136903694680181),(1266,117661637345355),(1269,1711502556964552764),(1273,124806650757288),(1276,9298275991627162722397),(1277,123708816728209),(1280,72846488039968136470396960),(1284,1288108110657085466),(1293,10604126238),(1294,120410886234312),(1296,11437499272096421175318),(1302,11806353092076122865689),(1304,11806208974138932191257),(1308,86868264230945),(1311,132506319544525),(1319,119311374606538),(1321,29319845686869884500394006),(1327,27808651527885493341773846),(1329,963872581348958266),(1337,981870487519322139),(1338,15034073184),(1340,16913121404),(1345,11806479192865622130720),(1347,11806479192865622065184),(1354,1085491218207735953),(1356,16107962464),(1361,981871590654828571),(1362,16644964472),(1370,16912449583),(1376,1687745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2505101 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb9c1a185f50659 0x45400d823b0572 0x574009839b01e2 0x8ca006c0070af6) (w 0x17640dc817f0526 0xc404b80010ba2 0x153415181730116 0x4042f980170bce)) (q (w 0xb9c0468a830522 0xe6c078800d14ea 0x6c36a87c10476 0x4c00382b90af6) (w 0x1d8c2fa81b0801b 0x1c15c80370686 0x1f6400d800d0026 0x16f44b786ba802f))) (q (q (w 0x1f6407882b90686 0x6c3f380170b96 0x83a00bc013000e 0x158c03a84a30386) (w 0x18c454384af092a 0x114c29183430bea 0x11dc3aa87590e06 0xae4143827d050a)) (q (w 0xc3c08184948033 0xb3c01c841b082a 0x4a4133804f097a 0x21e42f9810d102e) (w 0x17d445a80650bf2 0x1a341b882b91506 0x1c4c3e98011004e 0x2a0c2fa83430eaa)))) (q (q (q (w 0x48c0c385090032 0xdc41fd40318572 0x2a0c2fa83430062 0x48c0c382b90032) (w 0x120c12340198a12 0xb9c00c82590eae 0x61c00882b9002e 0x340918013000e)) (q (w 0xd0c2fa40198036 0xd940e740318d12 0x114c19582d10882 0x9f414287550e06) (w 0xde20782b9050e 0x1f3c3aa87bb0039 0x103c01b81550e26 0x1d5c45b8340803b))) (q (q (w 0x5c173801d0f9a 0x4c00381870022 0x642e585090246 0x1d8c078807c802f) (w 0x17c200cc2b90fb2 0x7602280250e8a 0x48c12481770201 0x1abc45380bc804b)) (q (w 0x1a2418485f30096 0x742e580250eaa 0x4415c82e70032 0x48c0098007030e) (w 0x18d2006c00d002e 0xae454c82e70062 0x4c00381870022 0x3455280cf0246))))) (q (q (q (q (w 0x9f419240178036 0x2a9400b82e70c6a 0x61c008800d019e 0x3600380130246) (w 0x18241e1806b001d 0xb4a007c003125a 0x4240e680179412 0x48c18386d713f2)) (q (w 0x37c00187270fee 0x16142d0807e8033 0x138c54384e70386 0x22d445085f30c5e) (w 0x205c13c8275036a 0xfec31485bd0b7e 0x642e580c10c46 0x3c06f82e70ec6))) (q (q (w 0x1f9c28183550022 0x1fdc39388010daa 0x27aa007c2b90af6 0x89c01d8535089a) (w 0xef41fd826501be 0xd641a6897e8033 0x253c49c89430812 0x6405684330cce)) (q (w 0xae409183bd03b6 0x22d42f985e7021a 0xfea00cca830bea 0x172c175840f0066) (w 0xb9c0468a830032 0x3400782b914ea 0x9600d8013000e 0x5ec13e844d003d)))) (q (q (q (w 0x18640e581db088a 0x277a00fc3550006 0xa8a018c12501be 0x17640e1800101da) (w 0x2ec05f823310b2 0x169c54380350062 0x3a431c85fb0b86 0x22dc3ac87031162)) (q (w 0xae4143827d050a 0x7e4105400186aa 0x205c43c80e90eae 0x454185f30bf2) (w 0x94173801f0b96 0x3400782b903c6 0x600d8013000e 0x8742e5804507f9))) (q (q (w 0x11340be81c90786 0x1c6c3f0802f0bca 0x140c001819f0fd6 0x3c00080110f82) (w 0x6c0098007001a 0xe8c24386aa8003 0x11ac0b3844700a6 0x4a406f81a31366)) (q (w 0x205c45382eb07f6 0x2a0c00c85f30b96 0x1f0400882e7011a 0x4c00382b90daa) (w 0x4091801b001a 0x147c39785188003 0xbc02188c7089a 0x41aa85e50716)))))) (q (q (q (q (q (w 0x6c00680070026 0x5c0c140018246 0x172c30c81cb01be 0x17e440b887901d2) (w 0xb9c31a86890be6 0x1c2bd80131532 0xc55288150036 0x3e00680010f66)) (q (w 0x5e30c80df011d 0x5c2e581f90611 0xb9c31a86890bea 0x1ecc40a8aa5001e) (w 0x1c15c800d0002 0x4da000c01b0026 0x2b43538249083e 0x226c3c5802301c2))) (q (q (w 0x1d343ca87870462 0x1e3c281801105ce 0x1592003c0010036 0xcd425d86370776) (w 0x261c416862f04ee 0x16fc40b81ad134e 0x172c425840f0182 0x44173874d000e)) (q (w 0x1d9c3c5801b0a06 0x8c43c3878f0f2a 0x1e22003c0010f2e 0x6c3cb80070056) (w 0x21444c140078002 0x8c35c800d88a6 0x3c08285ca801f 0x140c00882e70e9a)))) (q (q (q (w 0x1e3c3b384531136 0x11c1c5400f8f0e 0x1a9c26282fe8027 0x113424d8409134e) (w 0x2284009834b0876 0x16f42df88c50b46 0xb9c2e5874d1096 0x226c2818011003a)) (q (w 0x48c003800f0f12 0x1e1c3c787950ece 0x1be400d80010462 0xfc30440078002) (w 0x1c000801b1136 0x28e2003c60f0003 0x19e435b400f8246 0x140c00881390c96))) (q (q (w 0x1612009c00f09f6 0x1a00bc43b108a 0x40a281230026 0x4e0138010800f) (w 0x1be444d85030126 0x600080070f1e 0x147c27684d10099 0x4d403640078a3a)) (q (w 0x13ac2ca401980d2 0xecc21189c88037 0x9621485588047 0x1344072872f0a3d) (w 0x1ea2013c44d06b2 0xc201ac5790552 0xd54074840f1076 0xde0f682a48063))))) (q (q (q (q (w 0xa0451083ef0389 0x180c06086af0826 0xfe53180d68077 0x1a92023c0d90169) (w 0x46a029c6830286 0xdc0954055851a 0x178c2ef85a50bd2 0x4e454a8052806f)) (q (w 0x16940fc812680a7 0x13940da82a50bda 0x1a61aa84a5045e 0x20e2035c9c30111) (w 0x443e08503033e 0x2cc0fa4075894a 0x1f616e807b8022 0x16f413485e9126d))) (q (q (w 0x1d403e8125006e 0xde16e8011045e 0x1f0428186191071 0x74c496407581be) (w 0x1f04281883900fb 0x4406f80750b96 0x10a03ac2dd006e 0x86c3ef40438246)) (q (w 0xdec09a81630276 0x20742574089846a 0x49440b862f0117 0x11404480430fa6) (w 0x1ec03a87c10a06 0x9ac01b82dd0022 0x23606a84048087 0xc74046802101cd)))) (q (q (q (w 0x22402188030043 0x443e080450a06 0x10e01b826b05ba 0x58c09d81dd0151) (w 0xc41aa84f51002 0x48415d82c88063 0xd0c205840d06c2 0x12bc4c684531326)) (q (w 0x14242b0821f156a 0x18bc2de88b5118a 0x200a044c125102e 0x115422986d10192) (w 0x2244008105089a 0x10c2e580310fa6 0x1f0428180450fd6 0x9ac01b807b00ea))) (q (q (w 0x4437f82dd0022 0x612018c2db05ba 0xc4128403785ba 0x4428183f68063) (w 0xc6018812305ba 0xc4021c0370eed 0xc4300811a8063 0x1bc10b851e80eb)) (q (w 0x170427a816b068a 0x18244b2802f08ce 0x9ac56080030bca 0x1d72037c1230062) (w 0xb6c149807b806e 0xec2e540898062 0x15403a87d902d2 0xb6c078811b08ee))))))) (q (q (q (q (q (q (w 0x7ac4ad403b8062 0x15611782a504d2 0x2c436180d30ec9 0x1d616d86010c1a) (w 0x172c24d844d03a9 0x1543aa80750702 0x17a446288b50b46 0x22409285bd0b7e)) (q (w 0x10c01d82db0062 0x1294156826b00de 0x15c02c403b84d6 0x3440588489076a) (w 0x15616d86010c1a 0x1f4c527844d0b89 0x5a401b84a1093e 0x8fc55a40378526))) (q (q (w 0x15e24d831d149e 0x2c44b489e51305 0x1f4c3688057089a 0xdc16e80110a06) (w 0x10c091829300aa 0x1bc018803b008a 0x2b0416d807b04d6 0x128426b84f4806f)) (q (w 0xd2c09688e48077 0x293c111844d038e 0x12841098053093e 0xc4091803b04d6) (w 0x2c24880c10272 0x2b0416d80370d42 0xf0c252830c8063 0x24b4304805d00c2)))) (q (q (q (w 0x1f4a01bc00306aa 0xc439b403b8116 0xa8c0da80168063 0x1f4c3bb81ab14e6) (w 0xd609a80348087 0x159a029c14f0aa5 0x8bc29e82630232 0xd54001858a80ab)) (q (w 0xc616f803080af 0xbb202ec31705e5 0x7dc008406183c6 0x1d64bd801080df) (w 0x4203dc9c50021 0x78c0c6408983e6 0x2360f1819e8117 0x892047c1bd0021))) (q (q (w 0x72c008409383c6 0x26e1ba8010812f 0x4200ec01d0021 0x834008409d8432) (w 0x4600f8010814f 0x176a00fc00b0921 0x602054c0310002 0x6640cb82b501e6)) (q (w 0x98c14f82a50482 0x13dc08685e700ea 0x1bb442b86df0be6 0x1bc436d8067013a) (w 0x235411784eb0dca 0x129404584e1036a 0x192437a86fb0dc6 0x13ac12e80310002))))) (q (q (q (q (w 0x23f428e408b8152 0x1bbc0ab88570122 0x13da05ac4eb0dca 0xb203ac09100ea) (w 0x1afc5518455056e 0x140c04e867d00ea 0x1bb405a86df0bea 0x1bbc371837900ce)) (q (w 0x235427580310dca 0x1bd437d80a90116 0x1a6a016c0310002 0x139426f81b509ce) (w 0x30c00f406786aa 0xae4376856f11f6 0x19c46a401f8dfa 0x8bc2528903003e))) (q (q (w 0x1b9437186fd0572 0x1bec12e8649005a 0x3f200fc0310002 0x140c43c801101d2) (w 0x192437d8a830bf2 0x437286e30572 0x17940c440118062 0x440ab8857006e)) (q (w 0x1b9437a86ef0006 0x1a72008c0310002 0x1bbc008856f08da 0x1b8c37e82b90df6) (w 0xc400086f70dca 0xb427d801f11aa 0xc4000825d0dea 0x7e01886f88023)))) (q (q (q (w 0x2a62016c7230021 0x2584008403787b2 0x22e01881fe80eb 0x114010409180ea) (w 0x3f42c681b28043 0x1d4275825d0042 0x1f04016809104fa 0x8603a847100ea)) (q (w 0x20402f80d5071d 0x24401680210022 0x7a010c0750f82 0x66c008402d806e) (w 0x19c3df87d2806f 0x1294117853d00aa 0x37c22681a880ab 0xc1c30c84450da2))) (q (q (w 0xee07e803b06aa 0x103c07481550fa5 0x21e428180550076 0x179c32788b5105a) (w 0x17d42fb85f9021a 0x19bc34482b90be6 0x8412e8075156a 0x1d2010c09104fa)) (q (w 0xe2010c0210f82 0xf8201cc2ff097a 0x242010c0110042 0x441f080210d3e) (w 0x4401b88008023 0x2c4313849a8023 0x1bd42a784eb0056 0x76018801c8043)))))) (q (q (q (q (q (w 0x3f434e847b0071 0x235437b810d003a 0xae434484fb0be6 0x1b8c00880210dfa) (w 0x432486e50dea 0x14e200ec25d0062 0x286c37b82130052 0x4400e81390dca)) (q (w 0x1bd428180310002 0x258400ec0310002 0x13244db80928043 0x4401880210162) (w 0x17bc5004029803a 0x128424f8409089a 0x13d4244402b82c2 0x128424f866d0622))) (q (q (w 0x1f4c22d8042806f 0xac3688037117e 0x17d42f38885116a 0x9f415c86890be6) (w 0x1f043bb878f1006 0xa439180210a06 0xa600e80110062 0x82015c08b0041)) (q (w 0x56434840378a06 0x1f04031805f0d6a 0x4e400e802b006e 0x4600880210052) (w 0xc400089610df5 0x4440085030022 0x7601880a08023 0xd54304806f09c9)))) (q (q (q (w 0x4d403880990c5a 0x20e2010c4a5132a 0xa63de890f03f2 0xd54034847508c9) (w 0x235c14c81248057 0x1b4401588390fa6 0x4401080fd0182 0xac066403784ba)) (q (w 0x52c01b84fb0da6 0x3f4483822f0182 0x97400887b30042 0xde409806a8057) (w 0x13ec01b86eb0291 0x20c04d80b8806f 0x33c22680f1006e 0x241c07b8019046a))) (q (q (w 0x4454c802b0f66 0x2432f838c8033 0x592004c35508ea 0x297c1fd844d0562) (w 0xe8c00480cf1072 0xa436882270802 0x1ecc4838011027e 0xfea004c6eb0182)) (q (w 0x1b415884f501b2 0x11d4023402982ca 0x241c09f86d30052 0x244412e80fd0182) (w 0x13ec1b780110f66 0xac00c80fd0012 0x7c12e8a990bb6 0x264b080310dd2))))) (q (q (q (q (w 0x66018801d0dc9 0x2200ec03100c1 0x3c41f340098992 0x28c2ed80cf1096) (w 0x1ecc48380090162 0x844b0825d01fa 0x102010c0110f66 0x4bc08f864b13f6)) (q (w 0x44018802112c2 0x2c403640218012 0x842a483dd023e 0x2626480090022) (w 0x20e422982cd02e9 0x1be415c84fb019e 0x16c06687170062 0x2a6437c87b30bb6))) (q (q (w 0x241c25280090062 0x14341d5402192c2 0xae422982cd0862 0x82014c4fb1006) (w 0x5342ed40218992 0x840188a990df2 0x200a010c4c912c2 0x3342f484fb0a9a)) (q (w 0x8bc00481250b7a 0x176c14980cf01e2 0x84252800900b6 0x25843d98907003e) (w 0xde21089be8057 0xdc02040398272 0x4e400880210062 0x10aa010c9610056)))) (q (q (q (w 0x1324010402b82c2 0x3ec0e686d08043 0x37c0be844d024a 0xd5430c8097088a) (w 0xde3f5871b0006 0x2a1c166820700fd 0x22842f9862f04ea 0x4942df881707f6)) (q (w 0xdc07e807d01be 0x13ec38d87eb0b12 0x182201bc2b904ba 0xdc138803b8136) (w 0x842ed87b300b6 0xd7a01bc00906ee 0xddc01b80cf0052 0x241c00f8a990bb6))) (q (q (w 0x21b200fc4c90012 0xea014c2b903f2 0xa4c014874700a2 0x1be4483801f00f6) (w 0xddc2ed87b30062 0x143c05740298012 0x168432b85450b02 0x2a1c22c84570386)) (q (w 0x22d42f9801700ca 0x9d40b881b5118a 0x1a1c2de881704f2 0x3c414988230202) (w 0xddc15c8029019e 0xc448386f90bb6 0x8400480110ac2 0x9740188061003e)))))))) (q (q (q (q (q (q (q (w 0x5e13d81548013 0x1ba2004c7230011 0xb4004401f8062 0xa601c80408043) (w 0x2401084c912c2 0xf3a004c0110062 0x95c08e4021932a 0x2ac0b780490aee)) (q (w 0x2643ba80130aae 0xc415681bb011e 0x4d41c4804c805b 0x2542c340378062) (w 0x25c02b82ef0e12 0x28fc0018355014e 0xb0c02780148073 0x28c4104885f0496))) (q (q (w 0x3ac2fd85c3116a 0x294c31c863101de 0x560598453092a 0x9ec19f89dd0059) (w 0x8ac38483b70806 0x26435280b30a56 0x974156808f026a 0xe437180310ece)) (q (w 0x4401087770a06 0x22428e402d8012 0xb201cc4ed06a2 0x242528021004a) (w 0x156450e402d8022 0xee252802109ea 0xb407e80c1007e 0x1ddc37185030072)))) (q (q (q (w 0x1294010825d0ee2 0x100a016c0110012 0xecc2728179043a 0xe0018355012e) (w 0x275435e827b028d 0xfe01887970dfa 0x179c22985f30cb1 0x77c35881a10d5e)) (q (w 0x6742f3887e8087 0x9cc4f18120808f 0x205c4cd88b50c5e 0x114c1d080b30b7a) (w 0x1e243c382310d4e 0x8bc02180310f16 0x10741b480468087 0xafc0aa89ad0be6))) (q (q (w 0x1a7415c827b145a 0x1b94377832f0dda 0xf2c001803f0086 0xc401281350132) (w 0xb411780210a12 0x129400880090072 0x27541d48150807f 0x8bc37e88030fb6)) (q (w 0x1e2410187868087 0x1260ef86ae808f 0x124425888b0a99 0xd2c27385a88093) (w 0x11a026c4e509c2 0x122023c6e50182 0x19ac1824049845e 0x17b42f388790be6))))) (q (q (q (q (w 0x1360da804c809f 0x1bb41d4804f053e 0xae402486ef0ade 0x3f401d8043008e) (w 0x9740188039007e 0x24252802106f2 0xfe016822f0022 0x140c04681410f1d)) (q (w 0x84018802d007e 0x25840088009094a 0xda42a0818e805b 0xeac26e88910862) (w 0x13c14f81e5036e 0x1f4c11782b908a6 0x1ddc3c787e11006 0x840168503011a))) (q (q (w 0x242848031094a 0xc4c1bd402d8022 0x1143048a1d049a 0x10e3e58492807f) (w 0x13142d0835d1149 0xfec4438229056a 0x114447980c10f7a 0x17cc31782090086)) (q (w 0xb2c34c89d5102e 0x1cac3f488030fb6 0x1dfc3cb87fb0dfa 0x10e12e80fd0062) (w 0x12bc3518079010d 0x1a94531827b002a 0x1b8c3b786830182 0x1c1c3b987710ece)))) (q (q (q (w 0x5612e80fd0062 0x16c4105807301b9 0x2142f985f7102e 0x1abc1cb84111462) (w 0x1f3434682b90182 0x1e1c37687130f9e 0x12bc0ce824e808f 0xe941cf839d03e2)) (q (w 0x294c2f488b50c5e 0x16f440b80c114be 0x6437282310d0a 0x14242b080310f16) (w 0x24022803701fa 0x66229825d0022 0x126291804b0019 0x1a7413d841102a9))) (q (q (w 0x3f400c81770092 0xdc01f801312c2 0x44004825d008a 0x96436686b08033) (w 0x5402380190dde 0x2584009803f0086 0xdc07e83cf0062 0x44004802d008a)) (q (w 0x4cc177401584ba 0xd540178609004e 0xf9400b4019879e 0x1f8400c87d30d6a) (w 0x18428187770f1e 0xdc1e78015156a 0x974018802d008a 0x56a00ac0110012)))))) (q (q (q (q (q (w 0x8f43c740178026 0x2400b8503007a 0x5c0d980150062 0x560188009002a) (w 0x4c0b682fb04a5 0x47c179849b12c2 0x97401880390a56 0x5e00480150022)) (q (w 0x6628181870f1d 0xc43378027956a 0x23400880090042 0x172016c017094a) (w 0xf8a005c1390016 0x1ad40ba827b03ce 0x19bc281878f14e6 0x234016802b018a))) (q (q (w 0x5c01884a50042 0x4400480150016 0x1442e85768017 0x1224198854b00b2) (w 0x4c40158969071e 0xf3c030849b117e 0x11401b811f05e6 0xc400a80170016)) (q (w 0x16008800904ba 0x2e158855506d5 0x13dc14f834f01ea 0x26200ac919036a) (w 0x5e09a85590046 0x8e48c89af09ed 0x26426985570fbd 0x10242bb85590af2)))) (q (q (q (w 0x9cc35585010402 0x3f40ef80c10a66 0x2354011801714f2 0xc44618a751136) (w 0x9740dd80050022 0x1ba400484a5147e 0xc444d40178062 0x29e4027854c8047)) (q (w 0x29d446a839b02ba 0x44461822f0046 0x24252801700ee 0x14042884017800a) (w 0x140188017027a 0x3d400582f6802f 0x13dc2f981fb069e 0x2e48c80150bce))) (q (q (w 0x5613d80b70a65 0x9ba00bc961002d 0x1852011c2f5112e 0x13140cc83b1059e) (w 0x17cc08688a7119a 0xae06082f507f6 0x27cc1a982430069 0x19840038211135e)) (q (w 0x120a016c255077a 0xe143558a310066 0xb407e805302ee 0x9740c58a790572) (w 0x230c018889b14ea 0x2400b896111aa 0x1c72016c0050022 0x195442682b1102e))))) (q (q (q (q (w 0x97416284eb01fa 0x2a0c12f8124805f 0xd0c15085f50b7a 0x29e40ae82b9009e) (w 0xb41cd80f1005e 0x29d444d88c311aa 0x5c4b080050062 0x258437480110012)) (q (w 0x5e00287c10062 0xb601880051135 0x8bc00580250149 0x542904025894a) (w 0x2c53c802501fa 0x97401688c3045e 0x5c00280090022 0x2e00287c1094a))) (q (q (w 0x230a00ac09f0035 0x139c0e0401b800a 0x1c22680e503f6 0xc4213849b014a) (w 0x9ec0114007802a 0xa3a011c2b90a42 0x1ec4368881702ce 0xbd4015813f0be6)) (q (w 0x9ec290402584ba 0x8c0b9822d004a 0x29e415c843509aa 0x8e4b088d5002a) (w 0xe6c07884830a41 0xae400380fd0046 0x258444d88d514f2 0x5412e80050062)))) (q (q (q (w 0x4400480170016 0x1e00287c10036 0x4e421589330081 0x440028017000e) (w 0xc401440058062 0x75c0028634800f 0x2e0eb86a08013 0xea008c16d0941)) (q (w 0xedc38240158072 0x3405683c90806 0xe1c080030eaa 0xea4229804d01b5) (w 0x172c00a875508ee 0x1d2c3b282b90006 0x264252808f0e9a 0x141e783810ab2))) (q (q (w 0x2401880010072 0x182c22184e48007 0x1294001804b00de 0xe41e787650572) (w 0x1d2c00486e10002 0x143ab80310e9a 0x1d540bb80488007 0x1d5c0018037007e)) (q (w 0xf3c3b2874b0e9a 0xc437080010072 0x42001c0050012 0x4c0018195023e) (w 0xc437080010072 0x75c4b080050012 0x1324001c0050016 0x411c80028013))))))) (q (q (q (q (w 0x1437f40018062 0x4005c2e90006 0x3600e80028003 0xa008c66f0005) (w 0x12940048021156a 0x23400880190002 0x4e25280030062 0x40048045079d)) (q (w 0x2341aa82a6802b 0x34000800309ea 0x9c008400d8012 0xc0188045001a) (w 0xe00980150012 0x40018007003e 0x141eb40018016 0x43e081d70002))) (q (q (w 0x2001c2d90003 0xd8c000400585c2 0x61728000800f 0x4a2004c2830d69) (w 0x1ad2005c0b3113e 0x3c3c7400d8706 0x340f78008801f 0xc3c786f5000e)) (q (w 0x1ad413d800a8013 0x2400381e703d2 0x140c001878f0dea 0x2600386ff000e) (w 0x8e40038503001d 0x140048003000e 0x2 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h76 h95 h97 h104 h115 h117
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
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
  have good : Claims4 f s2505101 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4156 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1190,(R Z2218 u111 111),Z3635⟩,⟨(R Z405 u104 104),Z1404,Z2374,Z3901⟩,⟨Z654,(R u95 Z1640 95),(R u63 (R u55 Z2823 55) 63),Z3982⟩,⟨(R u18 (R Z900 u2 2) 18),(R u55 Z1970 55),(R (R Z3199 u61 61) u64 64),Z4065⟩⟩,⟨⟨(R u65 Z125 65),Z1227,Z2250,Z3733⟩,⟨Z455,(R (R Z1470 u31 31) u61 61),(R (R (R Z2486 u104 104) u111 111) u128 128),(R Z3922 u76 76)⟩,⟨Z720,Z1752,(R (R Z2911 u104 104) u128 128),Z4010⟩,⟨(R u18 Z981 18),Z2031,Z3328,(R Z4091 u115 115)⟩⟩,⟨⟨(R u65 Z237 65),Z1288,Z2311,Z3813⟩,⟨Z531,Z1513,(R u55 Z2606 55),Z3943⟩,⟨Z781,Z1824,Z2971,(R Z4028 u115 115)⟩,⟨Z1070,Z2106,Z3465,Z4117⟩⟩,⟨⟨Z336,(R Z1362 u31 31),Z2345,Z3861⟩,⟨Z621,(R u127 (R u95 Z1592 95) 127),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3964⟩,⟨Z807,(R u34 Z1906 34),Z3071,Z4047⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3575,(R Z4135 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4164,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1199,Z2223,Z3651⟩,⟨(R u1 Z417 1),Z1413,Z2380,Z3906⟩,⟨Z665,(R u34 (R u1 Z1668 1) 34),Z2859,Z3986⟩,⟨(R u82 Z907 82),Z1997,Z3221,Z4070⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1236,Z2257,Z3741⟩,⟨(R Z484 u2 2),(R u95 Z1475 95),(R u34 (R u18 Z2557 18) 34),(R Z3926 u76 76)⟩,⟨(R (R Z749 u31 31) u47 47),Z1777,(R (R Z2934 u59 59) u61 61),Z4014⟩,⟨(R u82 Z1000 82),Z2076,Z3341,Z4103⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1302 18),(R (R Z2326 u111 111) u125 125),Z3823⟩,⟨Z557,Z1536,Z2653,Z3949⟩,⟨Z785,(R u98 Z1841 98),Z2992,Z4033⟩,⟨(R u18 Z1083 18),(R Z2115 u97 97),Z3491,Z4122⟩⟩,⟨⟨Z344,(R (R Z1367 u31 31) u59 59),Z2358,Z3868⟩,⟨Z630,(R u127 (R u95 Z1598 95) 127),(R Z2776 u53 53),Z3969⟩,⟨Z819,(R u34 Z1917 34),(R (R Z3094 u59 59) u64 64),Z4051⟩,⟨(R u55 Z1139 55),(R u98 Z2163 98),Z3591,Z4140⟩⟩⟩,⟨⟨⟨Z88,Z1212,Z2230,Z3680⟩,⟨(R u1 Z424 1),Z1433,(R (R Z2456 u47 47) u64 64),(R Z3912 u115 115)⟩,⟨Z690,(R u98 Z1735 98),(R u55 Z2865 55),Z3996⟩,⟨(R u82 Z914 82),(R (R Z2010 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),Z4075⟩⟩,⟨⟨(R u1 Z206 1),Z1251,(R Z2273 u76 76),Z3759⟩,⟨Z517,Z1500,(R u98 (R u82 Z2583 82) 98),(R Z3931 u76 76)⟩,⟨(R u95 Z758 95),(R (R Z1796 u97 97) u115 115),(R (R Z2959 u123 123) u125 125),Z4019⟩,⟨(R u82 Z1011 82),Z2089,Z3434,(R Z4108 u115 115)⟩⟩,⟨⟨Z308,(R u82 Z1316 82),Z2331,Z3840⟩,⟨(R Z562 u76 76),Z1545,Z2690,(R Z3955 u115 115)⟩,⟨Z789,(R u117 Z1881 117),Z2998,Z4038⟩,⟨(R u18 Z1094 18),(R u34 Z2125 34),Z3521,Z4126⟩⟩,⟨⟨Z353,(R Z1391 u123 123),Z2363,Z3876⟩,⟨Z634,Z1617,(R u117 Z2787 117),Z3973⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z3113,Z4056⟩,⟨(R u95 Z1157 95),(R (R Z2191 u47 47) u59 59),Z3613,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1218,Z2239,Z3718⟩,⟨(R u65 Z447 65),(R Z1445 u76 76),Z2474,Z3917⟩,⟨Z701,(R u98 Z1740 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4000⟩,⟨Z937,Z2019,Z3323,Z4079⟩⟩,⟨⟨(R u1 Z213 1),Z1274,(R (R Z2299 u47 47) u61 61),Z3764⟩,⟨Z524,Z1504,Z2598,(R Z3937 u76 76)⟩,⟨Z777,(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),Z4024⟩,⟨(R Z1046 u53 53),Z2096,Z3452,Z4113⟩⟩,⟨⟨Z328,(R u82 Z1329 82),Z2337,Z3854⟩,⟨Z587,(R u127 (R u95 Z1583 95) 127),(R Z2697 u115 115),Z3960⟩,⟨Z794,(R u117 Z1894 117),Z3013,Z4042⟩,⟨(R u82 Z1109 82),(R u34 Z2135 34),Z3559,Z4131⟩⟩,⟨⟨Z372,Z1399,Z2368,(R Z3895 u76 76)⟩,⟨Z650,(R (R Z1631 u31 31) u64 64),Z2805,Z3978⟩,⟨(R u82 (R u65 Z862 65) 82),Z1958,(R (R Z3122 u123 123) u128 128),Z4061⟩,⟨(R Z1178 u119 119),Z2198,Z3618,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4157 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1191,(R (R Z2219 u111 111) u123 123),Z3637⟩,⟨Z406,Z1406,Z2375,Z3902⟩,⟨Z657,Z1643,(R u63 (R u55 Z2824 55) 63),Z3983⟩,⟨(R u82 Z902 82),(R u55 Z1974 55),(R (R Z3200 u61 61) u64 64),Z4067⟩⟩,⟨⟨(R u65 Z127 65),Z1228,Z2252,Z3735⟩,⟨Z460,(R (R Z1471 u31 31) u61 61),(R Z2511 u53 53),(R Z3923 u76 76)⟩,⟨Z724,Z1753,Z2912,Z4011⟩,⟨(R u18 Z982 18),Z2064,Z3333,Z4095⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1290 18),Z2320,Z3816⟩,⟨Z551,Z1515,(R u55 Z2607 55),Z3944⟩,⟨Z782,(R u98 Z1827 98),Z2978,Z4030⟩,⟨(R u18 Z1077 18),Z2109,Z3467,(R Z4118 u115 115)⟩⟩,⟨⟨Z341,(R (R Z1363 u31 31) u59 59),Z2351,Z3863⟩,⟨Z622,(R u127 (R u95 Z1594 95) 127),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3965⟩,⟨Z812,(R u34 Z1910 34),Z3087,Z4048⟩,⟨Z1129,(R u98 Z2154 98),Z3578,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4165,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1200,Z2224,Z3652⟩,⟨(R u1 Z420 1),Z1424,Z2381,Z3907⟩,⟨Z667,(R u34 (R u1 Z1669 1) 34),(R u55 Z2860 55),Z3987⟩,⟨(R u82 Z909 82),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3224 u125 125) u128 128),Z4071⟩⟩,⟨⟨Z194,Z1239,Z2261,Z3745⟩,⟨Z504,(R u95 Z1484 95),(R u34 (R u18 Z2560 18) 34),(R Z3928 u76 76)⟩,⟨(R (R Z750 u31 31) u47 47),Z1779,(R (R Z2935 u59 59) u61 61),Z4015⟩,⟨(R u82 Z1007 82),Z2077,Z3412,Z4104⟩⟩,⟨⟨Z300,(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3833⟩,⟨Z558,Z1539,Z2655,Z3950⟩,⟨Z786,Z1852,Z2994,Z4034⟩,⟨(R u18 Z1087 18),Z2117,Z3493,Z4123⟩⟩,⟨⟨Z345,(R u95 Z1368 95),Z2359,Z3873⟩,⟨Z631,(R u127 (R u95 Z1599 95) 127),(R u117 Z2781 117),Z3970⟩,⟨Z823,(R u34 Z1918 34),(R (R Z3096 u59 59) u64 64),Z4053⟩,⟨(R u55 Z1142 55),Z2170,Z3593,(R Z4141 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1214,Z2233,Z3697⟩,⟨(R u65 Z434 65),Z1438,(R (R Z2458 u47 47) u64 64),Z3914⟩,⟨Z693,(R u98 Z1736 98),(R u55 Z2866 55),Z3997⟩,⟨(R u82 (R Z916 u66 66) 82),Z2013,Z3317,Z4076⟩⟩,⟨⟨(R u1 Z207 1),Z1259,(R Z2275 u76 76),Z3760⟩,⟨Z518,Z1501,(R u98 (R u82 Z2586 82) 98),(R Z3933 u76 76)⟩,⟨(R u95 Z764 95),Z1799,(R (R Z2960 u123 123) u125 125),Z4020⟩,⟨(R u82 Z1012 82),Z2091,Z3437,Z4110⟩⟩,⟨⟨Z309,(R u82 Z1319 82),Z2332,Z3841⟩,⟨Z571,Z1546,Z2691,Z3957⟩,⟨Z790,(R u117 Z1886 117),Z3003,Z4039⟩,⟨(R u18 Z1095 18),(R u34 Z2128 34),Z3525,(R Z4127 u115 115)⟩⟩,⟨⟨Z360,Z1394,Z2364,Z3878⟩,⟨Z637,(R Z1627 u31 31),(R u117 Z2788 117),Z3974⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1938 98),(R (R Z3118 u123 123) u128 128),Z4057⟩,⟨Z1158,(R (R Z2193 u47 47) u59 59),Z3614,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1223,Z2240,Z3719⟩,⟨(R u65 Z449 65),Z1447,(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z3918 u76 76)⟩,⟨Z713,(R u98 Z1742 98),(R (R Z2907 u119 119) u128 128),(R Z4005 u115 115)⟩,⟨(R Z966 u115 115),Z2020,Z3324,Z4081⟩⟩,⟨⟨(R u65 Z231 65),Z1277,(R (R Z2300 u47 47) u61 61),Z3767⟩,⟨Z525,Z1507,(R u55 Z2600 55),(R Z3938 u76 76)⟩,⟨Z778,(R u34 Z1812 34),Z2965,Z4025⟩,⟨(R u117 Z1053 117),Z2100,Z3460,Z4114⟩⟩,⟨⟨Z330,(R u82 Z1332 82),Z2339,Z3858⟩,⟨Z588,(R u127 (R u95 Z1586 95) 127),(R u117 Z2732 117),Z3961⟩,⟨Z795,(R u117 Z1898 117),Z3015,Z4043⟩,⟨(R u82 Z1113 82),(R u34 Z2137 34),Z3560,Z4132⟩⟩,⟨⟨Z387,Z1400,Z2369,Z3896⟩,⟨Z651,(R u95 Z1634 95),(R u63 (R u55 Z2811 55) 63),Z3979⟩,⟨(R u82 (R u65 Z864 65) 82),(R u55 Z1961 55),Z3177,Z4062⟩,⟨Z1182,Z2200,Z3619,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4162,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,(R (R Z2221 u111 111) u123 123),Z3639⟩,⟨(R u1 Z411 1),Z1407,Z2376,Z3903⟩,⟨Z663,(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2826 55) 63),Z3984⟩,⟨(R u82 Z903 82),(R u55 Z1977 55),(R (R Z3201 u61 61) u64 64),Z4068⟩⟩,⟨⟨(R u65 Z129 65),Z1229,Z2254,Z3737⟩,⟨Z471,(R (R Z1473 u31 31) u61 61),(R (R Z2538 u97 97) u115 115),(R Z3924 u76 76)⟩,⟨(R (R Z747 u31 31) u47 47),Z1763,Z2922,Z4012⟩,⟨(R u18 Z983 18),Z2065,Z3337,Z4097⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1293 18),(R (R Z2323 u111 111) u125 125),Z3817⟩,⟨Z554,Z1516,(R u55 Z2613 55),Z3945⟩,⟨Z783,(R u98 Z1828 98),Z2989,Z4031⟩,⟨(R u18 Z1081 18),(R Z2112 u97 97),Z3488,Z4120⟩⟩,⟨⟨Z342,(R (R Z1364 u31 31) u59 59),Z2356,Z3864⟩,⟨Z625,(R u127 (R u95 Z1595 95) 127),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3966⟩,⟨Z813,(R u34 Z1911 34),(R (R Z3092 u59 59) u64 64),Z4049⟩,⟨(R u55 Z1133 55),(R u98 Z2157 98),Z3579,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4166,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1202,Z2228,Z3661⟩,⟨(R u1 Z421 1),Z1427,Z2435,Z3908⟩,⟨Z668,(R u34 Z1719 34),(R u55 Z2862 55),Z3988⟩,⟨(R u82 Z910 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z3225 u125 125) u128 128),Z4072⟩⟩,⟨⟨(R u1 Z200 1),Z1247,Z2266,Z3756⟩,⟨Z512,(R u95 Z1487 95),(R u34 (R u18 Z2561 18) 34),(R Z3929 u76 76)⟩,⟨Z755,Z1790,(R (R Z2938 u59 59) u61 61),Z4017⟩,⟨(R u82 Z1008 82),Z2083,Z3417,Z4105⟩⟩,⟨⟨Z302,(R u18 Z1305 18),Z2329,Z3835⟩,⟨(R Z559 u76 76),Z1541,Z2656,Z3951⟩,⟨Z787,(R Z1875 u53 53),Z2995,Z4035⟩,⟨(R u18 Z1088 18),(R u34 Z2119 34),Z3495,Z4124⟩⟩,⟨⟨Z346,Z1370,Z2361,Z3874⟩,⟨Z632,(R u95 Z1600 95),(R u117 Z2782 117),Z3971⟩,⟨(R Z824 u76 76),(R u34 Z1922 34),Z3111,Z4054⟩,⟨(R u55 Z1145 55),Z2174,Z3595,(R Z4142 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1215,Z2235,Z3706⟩,⟨(R u65 Z443 65),(R Z1441 u76 76),(R (R Z2459 u47 47) u64 64),Z3915⟩,⟨Z694,(R u98 Z1737 98),(R u55 Z2869 55),Z3998⟩,⟨Z917,Z2016,Z3318,Z4077⟩⟩,⟨⟨(R u1 Z211 1),Z1260,Z2276,Z3762⟩,⟨Z519,Z1502,(R u98 (R u82 Z2587 82) 98),(R (R Z3934 u76 76) u115 115)⟩,⟨(R u95 Z767 95),(R u34 Z1800 34),(R (R Z2961 u123 123) u125 125),Z4022⟩,⟨Z1023,Z2093,Z3439,Z4111⟩⟩,⟨⟨Z318,(R u82 Z1323 82),Z2333,Z3848⟩,⟨Z575,Z1547,Z2692,Z3958⟩,⟨Z791,(R u117 Z1892 117),Z3004,Z4040⟩,⟨(R u82 Z1103 82),(R u34 Z2131 34),Z3546,Z4129⟩⟩,⟨⟨Z363,Z1395,Z2365,Z3879⟩,⟨Z638,(R (R Z1629 u31 31) u64 64),Z2793,(R Z3975 u115 115)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128),Z4058⟩,⟨(R u95 Z1163 95),(R (R Z2195 u47 47) u59 59),Z3615,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1224,Z2241,Z3722⟩,⟨(R u65 Z450 65),Z1453,(R (R Z2484 u111 111) u128 128),(R Z3919 u76 76)⟩,⟨Z718,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4006 u115 115)⟩,⟨(R Z967 u115 115),Z2026,Z3325,Z4083⟩⟩,⟨⟨(R u65 Z232 65),Z1280,(R (R Z2302 u47 47) u61 61),Z3773⟩,⟨Z529,Z1509,(R u55 Z2601 55),(R Z3939 u76 76)⟩,⟨Z779,(R u34 Z1813 34),Z2966,Z4026⟩,⟨(R u117 Z1065 117),Z2102,Z3462,Z4115⟩⟩,⟨⟨Z333,Z1341,Z2341,Z3859⟩,⟨Z590,(R u127 (R u95 Z1588 95) 127),(R u117 Z2736 117),Z3962⟩,⟨Z796,(R Z1900 u97 97),Z3016,(R Z4044 u115 115)⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3572,Z4133⟩⟩,⟨⟨(R Z401 u104 104),Z1401,Z2370,Z3897⟩,⟨Z652,(R u95 Z1637 95),(R u63 (R u55 Z2814 55) 63),Z3980⟩,⟨(R u82 (R u65 Z866 65) 82),(R u55 Z1964 55),Z3196,Z4063⟩,⟨Z1184,Z2211,Z3620,(R Z4154 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1197,(R (R Z2222 u111 111) u123 123),Z3641⟩,⟨(R u1 Z414 1),Z1412,Z2377,Z3904⟩,⟨Z664,(R u34 (R u1 Z1666 1) 34),(R u55 (R Z2829 u53 53) 55),Z3985⟩,⟨(R u82 Z906 82),(R Z1980 u47 47),Z3220,Z4069⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2255,Z3739⟩,⟨Z472,(R u95 Z1474 95),(R u34 (R u18 Z2551 18) 34),(R Z3925 u76 76)⟩,⟨(R (R Z748 u31 31) u47 47),Z1769,(R (R Z2933 u59 59) u61 61),Z4013⟩,⟨(R u82 Z997 82),Z2070,Z3339,Z4101⟩⟩,⟨⟨Z262,(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3820⟩,⟨Z556,Z1533,Z2647,Z3946⟩,⟨Z784,(R u98 Z1839 98),Z2990,Z4032⟩,⟨(R u18 Z1082 18),(R Z2114 u97 97),Z3489,Z4121⟩⟩,⟨⟨Z343,(R (R Z1366 u31 31) u59 59),Z2357,Z3866⟩,⟨Z628,(R u127 (R u95 Z1597 95) 127),Z2753,Z3967⟩,⟨Z818,(R u34 Z1916 34),(R (R Z3093 u59 59) u64 64),Z4050⟩,⟨(R u55 Z1136 55),(R u98 Z2160 98),Z3589,Z4139⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4167,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1205,Z2229,Z3670⟩,⟨(R u1 Z423 1),Z1429,Z2446,Z3909⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),(R u55 Z2863 55),Z3995⟩,⟨(R u82 Z912 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z3226 u125 125) u128 128),(R Z4073 u115 115)⟩⟩,⟨⟨(R u1 Z205 1),Z1248,Z2270,Z3758⟩,⟨Z513,(R Z1498 u125 125),(R u98 (R u82 Z2577 82) 98),(R Z3930 u76 76)⟩,⟨(R u95 Z756 95),(R (R Z1795 u97 97) u115 115),Z2946,Z4018⟩,⟨(R u82 Z1009 82),Z2088,Z3432,Z4107⟩⟩,⟨⟨Z305,(R u18 Z1306 18),Z2330,Z3837⟩,⟨(R Z560 u76 76),Z1542,Z2670,Z3952⟩,⟨Z788,Z1880,Z2997,Z4036⟩,⟨(R u18 Z1089 18),(R u34 Z2122 34),Z3496,Z4125⟩⟩,⟨⟨Z347,(R u95 Z1379 95),Z2362,Z3875⟩,⟨Z633,Z1606,(R u117 Z2783 117),Z3972⟩,⟨(R Z828 u76 76),(R u98 Z1936 98),Z3112,Z4055⟩,⟨(R u55 Z1148 55),Z2185,Z3596,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1217,Z2236,Z3716⟩,⟨(R u65 Z446 65),(R Z1443 u76 76),(R (R Z2460 u47 47) u64 64),Z3916⟩,⟨Z695,(R u98 Z1739 98),Z2898,Z3999⟩,⟨Z926,Z2017,Z3321,Z4078⟩⟩,⟨⟨(R u1 Z212 1),Z1268,(R (R Z2297 u47 47) u61 61),Z3763⟩,⟨Z522,Z1503,(R u55 Z2595 55),(R Z3936 u76 76)⟩,⟨(R Z772 u111 111),(R u34 Z1810 34),(R Z2963 u125 125),Z4023⟩,⟨Z1025,Z2094,Z3451,Z4112⟩⟩,⟨⟨Z320,(R u82 Z1325 82),Z2335,Z3849⟩,⟨Z579,Z1548,(R Z2696 u115 115),Z3959⟩,⟨Z793,Z1893,Z3007,Z4041⟩,⟨(R u82 Z1107 82),(R u34 Z2132 34),Z3553,Z4130⟩⟩,⟨⟨Z366,Z1398,Z2367,Z3881⟩,⟨Z648,(R (R Z1630 u31 31) u64 64),Z2794,Z3977⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128),(R Z4059 u115 115)⟩,⟨(R u95 Z1169 95),(R (R Z2196 u47 47) u59 59),Z3616,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1226,Z2242,Z3724⟩,⟨(R u65 Z452 65),(R (R Z1469 u31 31) u61 61),(R (R (R Z2485 u104 104) u111 111) u128 128),(R Z3921 u76 76)⟩,⟨Z719,Z1746,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4009⟩,⟨(R u18 Z971 18),Z2029,Z3327,Z4085⟩⟩,⟨⟨(R u65 Z233 65),Z1282,Z2307,Z3799⟩,⟨Z530,Z1510,Z2604,Z3940⟩,⟨Z780,(R u34 Z1815 34),Z2968,Z4027⟩,⟨(R u117 Z1069 117),Z2103,Z3463,Z4116⟩⟩,⟨⟨Z335,Z1344,Z2343,Z3860⟩,⟨Z618,(R u127 (R u95 Z1589 95) 127),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3963⟩,⟨Z797,Z1905,Z3017,Z4046⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),Z3574,Z4134⟩⟩,⟨⟨(R Z403 u104 104),Z1403,Z2371,Z3900⟩,⟨Z653,(R u95 Z1638 95),(R u63 (R u55 Z2815 55) 63),Z3981⟩,⟨(R u18 Z894 18),(R u55 Z1968 55),(R (R Z3198 u61 61) u64 64),Z4064⟩,⟨Z1187,(R (R Z2217 u111 111) u123 123),Z3632,(R Z4155 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
