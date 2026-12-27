import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 101167352135830) (lf 3514795) (lf 17314234374)) (node (lf 100615985504407) (lf 15638012041) (lf 3482023) (lf 100615985504407)) (node (lf 88521223381137) (lf 14832803989) (lf 128657491050586) (lf 88521223381137)) (node (lf 1360113478899417102) (lf 15638257833) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 1663147) (lf 1414163272302936090) (lf 3244331) (lf 1663147)) (node (lf 32437673631771) (lf 14027432139) (lf 102264245534736) (lf 32437673631771)) (node (lf 127005875314855) (lf 119311441666201) (lf 127005875314855) (lf 127005875314855)) (node (lf 3288719377) (lf 15906717868) (lf 3288719377) (lf 3288719377))) (node (node (lf 13892722831) (lf 103916399665309) (lf 3408193) (lf 13892722831)) (node (lf 85837127663781805736280076) (lf 114363102478478) (lf 119857237147676) (lf 85837127663781805736280076)) (node (lf 15637815465) (lf 120410617757850) (lf 15637815465) (lf 15637815465)) (node (lf 133602945179827) (lf 134156727763122) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 7674638256168252850316) (lf 127008023060679) (lf 3473755) (lf 7674638256168252850316)) (node (lf 720663361889681550) (lf 133605092925651) (lf 126456051843126) (lf 720663361889681550)) (node (lf 1053944579064430763) (lf 16242262243) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12416622741) (lf 2007257) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 110511187435657) (lf 1515577) (lf 3375389) (lf 110511187435657)) (node (lf 100066162573463) (lf 120410416455883) (lf 3252619) (lf 100066162573463)) (node (lf 88521156264080) (lf 5839151127) (lf 128658296356966) (lf 88521156264080)) (node (lf 96218744414351) (lf 59930564976683) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 13758505101) (lf 846779546229620890) (lf 3506479) (lf 13758505101)) (node (lf 50031738740763) (lf 15906513101) (lf 126453501706256) (lf 50031738740763)) (node (lf 126456052383911) (lf 1794139) (lf 126456052383911) (lf 126456052383911)) (node (lf 97318524526737) (lf 202317387923504) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 11745353871) (lf 175925887434800) (lf 3195205) (lf 11745353871)) (node (lf 121508719730829) (lf 5436465229) (lf 100066161770526) (lf 121508719730829)) (node (lf 58827831894059) (lf 6241869853) (lf 58827831894059) (lf 58827831894059)) (node (lf 133053122248883) (lf 7852679221) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 5570224147) (lf 126458200129735) (lf 3318163) (lf 5570224147)) (node (lf 87421510402190) (lf 133055269994707) (lf 126456320278586) (lf 87421510402190)) (node (lf 7315234829) (lf 128108608643271) (lf 7315234829) (lf 7315234829)) (node (lf 1499191) (lf 1908921) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1269901) (lf 12416639145) (lf 3490079) (lf 1269901)) (node (lf 84122774184073) (lf 15772262603) (lf 3391869) (lf 84122774184073)) (node (lf 1482921) (lf 118211661586583) (lf 1482921) (lf 1482921)) (node (lf 96768768688270) (lf 1630361895557480490) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 25840603766799) (lf 102816283967642) (lf 3359031) (lf 25840603766799)) (node (lf 14698127515) (lf 8707854109071898132620) (lf 119856968712216) (lf 14698127515)) (node (lf 3825606697) (lf 1558296054712582170) (lf 3825606697) (lf 3825606697)) (node (lf 97318457376912) (lf 7852679219) (lf 97318457376912) (lf 97318457376912))) (node (node (lf 927837191354318991) (lf 178126521466952) (lf 3359055) (lf 927837191354318991)) (node (lf 8117414157133615939724) (lf 114912858316945) (lf 1294366) (lf 8117414157133615939724)) (node (lf 11745468587) (lf 121510666338508) (lf 11745468587) (lf 11745468587)) (node (lf 7852171315) (lf 134706416484532) (lf 7852171315) (lf 7852171315))) (node (node (lf 117108525703317) (lf 14564270279) (lf 3342697) (lf 117108525703317)) (node (lf 2214846489) (lf 7852433429) (lf 133054732320846) (lf 2214846489)) (node (lf 12685025453) (lf 127558852821190) (lf 12685025453) (lf 12685025453)) (node (lf 3691405351) (lf 208914994659388) (lf 3691405351) (lf 3691405351)))) (node (node (node (lf 1400975) (lf 833265998702641304) (lf 3309861) (lf 1400975)) (node (lf 7969822190145161576596) (lf 15772377291) (lf 83572547584016) (lf 7969822190145161576596)) (node (lf 56628540203047) (lf 118211594469526) (lf 56628540203047) (lf 56628540203047)) (node (lf 3288719405) (lf 129207784521898) (lf 3288719405) (lf 3288719405))) (node (node (lf 43432789794823) (lf 4094124061) (lf 3506491) (lf 43432789794823)) (node (lf 120409073901723) (lf 1504246261309030414) (lf 100066027552796) (lf 120409073901723)) (node (lf 11342766217) (lf 120960977617098) (lf 11342766217) (lf 11342766217)) (node (lf 32439284424723) (lf 134706483585203) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 114910844690577) (lf 14228750536) (lf 3539279) (lf 114910844690577)) (node (lf 1288047087694594070) (lf 114912791167120) (lf 102266795671606) (lf 1288047087694594070)) (node (lf 12550791339) (lf 1859683) (lf 12550791339) (lf 12550791339)) (node (lf 12685058227) (lf 843863) (lf 12685058227) (lf 12685058227))) (node (node (lf 17044108140563) (lf 15638077641) (lf 3539307) (lf 17044108140563)) (node (lf 2214797329) (lf 14295916693) (lf 128657222615126) (lf 2214797329)) (node (lf 15906218125) (lf 127008761233574) (lf 15906218125) (lf 15906218125)) (node (lf 101717107957911) (lf 3293443) (lf 101717107957911) (lf 101717107957911))))) (node (node (node (node (lf 2617368583) (lf 828762948696850582) (lf 3547567) (lf 2617368583)) (node (lf 118208171548823) (lf 8560262142083443769480) (lf 3539313) (lf 118208171548823)) (node (lf 88521290514584) (lf 16443416725) (lf 1884262) (lf 88521290514584)) (node (lf 1360113478899384334) (lf 15638012073) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 909820593553129612) (lf 103916399648923) (lf 3359023) (lf 909820593553129612)) (node (lf 50029859676187) (lf 14832738507) (lf 113259361976336) (lf 50029859676187)) (node (lf 127005875364007) (lf 14564384921) (lf 127005875364007) (lf 127005875364007)) (node (lf 401453) (lf 15906472108) (lf 401453) (lf 401453))) (node (node (lf 96217938927759) (lf 103916399599773) (lf 3473729) (lf 96217938927759)) (node (lf 121508719730843) (lf 114363102445710) (lf 1277980) (lf 121508719730843)) (node (lf 15637749897) (lf 1810525) (lf 15637749897) (lf 15637749897)) (node (lf 133603213615283) (lf 133605831098546) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 7674638256168252833928) (lf 127008023109831) (lf 3490139) (lf 7674638256168252833928)) (node (lf 87971601793174) (lf 133605361361107) (lf 128655075131446) (lf 87971601793174)) (node (lf 3288703019) (lf 1892455) (lf 3288703019) (lf 3288703019)) (node (lf 12685058197) (lf 2007225) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 109962438246537) (lf 3825655833) (lf 3359007) (lf 109962438246537)) (node (lf 117658348617879) (lf 129206509478091) (lf 3187075) (lf 117658348617879)) (node (lf 434217) (lf 119311441748167) (lf 133056342933606) (lf 434217)) (node (lf 792729753094504590) (lf 1630362445917470794) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 11611119757) (lf 103366643826858) (lf 3522863) (lf 11611119757)) (node (lf 10671595675) (lf 14027432077) (lf 85772107743256) (lf 10671595675)) (node (lf 126456052433063) (lf 51133398278171) (lf 126456052433063) (lf 126456052433063)) (node (lf 97318524493969) (lf 202317119488048) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 13892837519) (lf 175925887434784) (lf 3227973) (lf 13892837519)) (node (lf 6936696433977169445004) (lf 5436465225) (lf 113260301500446) (lf 6936696433977169445004)) (node (lf 1342130966160048171) (lf 12839352759550854397980) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 133053390684339) (lf 1675403390463148084) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 3422773267) (lf 1646665) (lf 3514795) (lf 3422773267)) (node (lf 1318945) (lf 133055538430163) (lf 128655343566906) (lf 1318945)) (node (lf 11879686315) (lf 128108608643239) (lf 11879686315) (lf 11879686315)) (node (lf 3825655859) (lf 134155989614776) (lf 3825655859) (lf 3825655859)))) (node (node (node (lf 1400973) (lf 12416639129) (lf 3522847) (lf 1400973)) (node (lf 119307280507029) (lf 129207314800843) (lf 3416479) (lf 119307280507029)) (node (lf 1482925) (lf 118761685926086) (lf 1482925) (lf 1482925)) (node (lf 96768768655502) (lf 129758144512202) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 43432789811215) (lf 1548349) (lf 3359035) (lf 43432789811215)) (node (lf 120409073885339) (lf 1695823) (lf 1245208) (lf 120409073885339)) (node (lf 7046897705) (lf 1558295504352788506) (lf 7046897705) (lf 7046897705)) (node (lf 97318323159184) (lf 7718199347) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 82209907429036952849072140) (lf 1679561) (lf 3408207) (lf 82209907429036952849072140)) (node (lf 8117414155484147122316) (lf 114912858284177) (lf 126454441230366) (lf 8117414155484147122316)) (node (lf 129204361732267) (lf 121510666338460) (lf 129204361732267) (lf 129204361732267)) (node (lf 4094107701) (lf 942183) (lf 4094107701) (lf 4094107701))) (node (node (lf 116560313385109) (lf 15638012103) (lf 3359083) (lf 116560313385109)) (node (lf 2214846481) (lf 14564368595) (lf 119861129461846) (lf 2214846481)) (node (lf 15906250925) (lf 127558852821158) (lf 15906250925) (lf 15906250925)) (node (lf 3691405335) (lf 208914457788476) (lf 3691405335) (lf 3691405335)))) (node (node (node (lf 1663119) (lf 1531963) (lf 3326245) (lf 1663119)) (node (lf 7969822190145161576584) (lf 1053962173398221003) (lf 85771570872336) (lf 7969822190145161576584)) (node (lf 10847144912192706764806) (lf 14564384981) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 3288719401) (lf 1941613) (lf 3288719401) (lf 3288719401))) (node (node (lf 43433863667727) (lf 499765) (lf 3522875) (lf 43433863667727)) (node (lf 14698373275) (lf 1504245711217672206) (lf 102265050841116) (lf 14698373275)) (node (lf 15637749927) (lf 990912328639266970) (lf 15637749927) (lf 15637749927)) (node (lf 11289920813158069854226) (lf 133605898215603) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 6493974569610265067656) (lf 1630279) (lf 3342675) (lf 6493974569610265067656)) (node (lf 1288047087694594062) (lf 114912656949392) (lf 117659958689846) (lf 1288047087694594062)) (node (lf 129205167055019) (lf 133606435250403) (lf 129205167055019) (lf 129205167055019)) (node (lf 12148170901) (lf 843831) (lf 12148170901) (lf 12148170901))) (node (node (lf 17044108140551) (lf 14027399305) (lf 3375473) (lf 17044108140551)) (node (lf 88521357631641) (lf 14832836821) (lf 133055269191766) (lf 88521357631641)) (node (lf 8707709976289488486540) (lf 1908841) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101717107859607) (lf 3326211) (lf 101717107859607) (lf 101717107859607))))) (node (node (node (node (lf 2617434119) (lf 101167352037526) (lf 3383707) (lf 2617434119)) (node (lf 118209782161559) (lf 1663051) (lf 3309941) (lf 118209782161559)) (node (lf 88521290514576) (lf 9003002018649834406036) (lf 1917034) (lf 88521290514576)) (node (lf 1360112928808026126) (lf 128108541313192) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 10537279629) (lf 103916399583387) (lf 3408175) (lf 10537279629)) (node (lf 50031738724379) (lf 15906480331) (lf 119856431841296) (lf 50031738724379)) (node (lf 100067236446375) (lf 14564368537) (lf 100067236446375) (lf 100067236446375)) (node (lf 401449) (lf 202317388120144) (lf 401449) (lf 401449))) (node (node (lf 113810124972175) (lf 103916332548268) (lf 3506497) (lf 113810124972175)) (node (lf 121508719763613) (lf 113813011087502) (lf 126454307012636) (lf 121508719763613)) (node (lf 1400875) (lf 6241869909) (lf 1400875) (lf 1400875)) (node (lf 133603213631667) (lf 2007157) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 1812127763) (lf 117661570236615) (lf 3539291) (lf 1812127763)) (node (lf 87971601793166) (lf 133605361377491) (lf 119859250413626) (lf 87971601793166)) (node (lf 4094009387) (lf 7047274535) (lf 4094009387) (lf 4094009387)) (node (lf 16443220149) (lf 16443449529) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 109962438312073) (lf 12416639157) (lf 3408159) (lf 109962438312073)) (node (lf 117659959230615) (lf 13893214411) (lf 3219847) (lf 117659959230615)) (node (lf 160532187676712) (lf 119311441748119) (lf 160532187676712) (lf 160532187676712)) (node (lf 96768768688294) (lf 1630362445917470762) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 13758603405) (lf 103366643826842) (lf 3162419) (lf 13758603405)) (node (lf 102815008792731) (lf 15906611405) (lf 86871619387416) (lf 102815008792731)) (node (lf 3825541159) (lf 1558296054712647754) (lf 3825541159) (lf 3825541159)) (node (lf 97318457409704) (lf 1990771) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 13892968591) (lf 175925887369248) (lf 3293509) (lf 13892968591)) (node (lf 8117288054694580748428) (lf 5436465169) (lf 117658348077086) (lf 8117288054694580748428)) (node (lf 1342130966965354539) (lf 121510733455517) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1482805) (lf 16443662549) (lf 1482805) (lf 1482805))) (node (node (lf 5570453523) (lf 7047094345) (lf 3211625) (lf 5570453523)) (node (lf 2214846493) (lf 133055538446547) (lf 1687630) (lf 2214846493)) (node (lf 12684992683) (lf 128108608413863) (lf 12684992683) (lf 12684992683)) (node (lf 3825655847) (lf 208914994790492) (lf 3825655847) (lf 3825655847)))) (node (node (node (lf 1663117) (lf 12416622745) (lf 3178789) (lf 1663117)) (node (lf 119307817394327) (lf 14698537163) (lf 3539325) (lf 119307817394327)) (node (lf 12081004712) (lf 118761685926038) (lf 12081004712) (lf 12081004712)) (node (lf 96218677297294) (lf 129758144512170) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 43433863553039) (lf 4094124061) (lf 3391803) (lf 43433863553039)) (node (lf 12550660251) (lf 1504246261309063238) (lf 126454038577176) (lf 12550660251)) (node (lf 11879653543) (lf 121510733439179) (lf 11879653543) (lf 11879653543)) (node (lf 1466419) (lf 134706483716307) (lf 1466419) (lf 1466419))) (node (node (lf 97317584773257) (lf 1745097) (lf 3457359) (lf 97317584773257)) (node (lf 8117414157133615890572) (lf 114912791199944) (lf 133051511095326) (lf 8117414157133615890572)) (node (lf 12550774955) (lf 121510666272924) (lf 12550774955) (lf 12550774955)) (node (lf 7852204085) (lf 942167) (lf 7852204085) (lf 7852204085))) (node (node (lf 116560313417877) (lf 13490512009) (lf 3391851) (lf 116560313417877)) (node (lf 2214830105) (lf 14832804051) (lf 1753174) (lf 2214830105)) (node (lf 12684992653) (lf 1044962122311188646) (lf 12684992653) (lf 12684992653)) (node (lf 3691307031) (lf 3162371) (lf 3691307031) (lf 3691307031)))) (node (node (node (lf 1400987) (lf 1414163272303001642) (lf 3309863) (lf 1400987)) (node (lf 7969822190145161560200) (lf 6241755211) (lf 86871082516496) (lf 7969822190145161560200)) (node (lf 100617059377319) (lf 119311441764505) (lf 100617059377319) (lf 100617059377319)) (node (lf 3288719377) (lf 893035) (lf 3288719377) (lf 3288719377))) (node (node (lf 10671497359) (lf 499757) (lf 3350935) (lf 10671497359)) (node (lf 981886983952629915) (lf 114363102478534) (lf 113260167282716) (lf 981886983952629915)) (node (lf 12416589993) (lf 120960977617050) (lf 12416589993) (lf 12416589993)) (node (lf 11289920815357093109778) (lf 134156727894226) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 7674566190327676371080) (lf 118211393167559) (lf 3359067) (lf 7674566190327676371080)) (node (lf 1288047087694561294) (lf 1728595) (lf 119858981978166) (lf 1288047087694561294)) (node (lf 15772016811) (lf 15705358563) (lf 15772016811) (lf 15772016811)) (node (lf 16443154611) (lf 712759) (lf 16443154611) (lf 16443154611))) (node (node (lf 30238650343447) (lf 15638143177) (lf 3408241) (lf 30238650343447)) (node (lf 88521357631633) (lf 16443449557) (lf 1785946) (lf 88521357631633)) (node (lf 1433647) (lf 1621353597059530792) (lf 1433647) (lf 1433647)) (node (lf 100617327796375) (lf 3350935) (lf 100617327796375) (lf 100617327796375))))) (node (node (node (node (lf 92919001391241) (lf 100617260679318) (lf 3457297) (lf 92919001391241)) (node (lf 118209782210711) (lf 58829979639883) (lf 3342709) (lf 118209782210711)) (node (lf 88521290481808) (lf 1761367) (lf 1982578) (lf 88521290481808)) (node (lf 97318524510375) (lf 1925227) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 11611021453) (lf 102816351084699) (lf 3457327) (lf 11611021453)) (node (lf 50029859659795) (lf 14832771277) (lf 1179664) (lf 50029859659795)) (node (lf 126455515512999) (lf 14564270233) (lf 126455515512999) (lf 126455515512999)) (node (lf 401425) (lf 202317388120112) (lf 401425) (lf 401425))) (node (node (lf 113811198713999) (lf 103915929829532) (lf 3522881) (lf 113811198713999)) (node (lf 121508719730837) (lf 1712209) (lf 128653330300956) (lf 121508719730837)) (node (lf 58827831877675) (lf 6241869901) (lf 58827831877675) (lf 58827831877675)) (node (lf 102266796671155) (lf 7852679253) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 3422740499) (lf 126457663258823) (lf 3244381) (lf 3422740499)) (node (lf 87971601760398) (lf 119861130461395) (lf 1523770) (lf 87971601760398)) (node (lf 4094009357) (lf 6912794663) (lf 4094009357) (lf 4094009357)) (node (lf 9002857885867424759956) (lf 1908953) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 1171597) (lf 101717107875993) (lf 3473695) (lf 1171597)) (node (lf 117659959279767) (lf 14698520779) (lf 3375485) (lf 117659959279767)) (node (lf 1417385) (lf 119311441649815) (lf 1417385) (lf 1417385)) (node (lf 792729753094504590) (lf 1630362445917274154) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 1171471) (lf 103366643761306) (lf 3309875) (lf 1171471)) (node (lf 12550643867) (lf 14832738445) (lf 100065759117336) (lf 12550643867)) (node (lf 7046766631) (lf 1558296054712647706) (lf 7046766631) (lf 7046766631)) (node (lf 97318457409680) (lf 7852679251) (lf 97318457409680) (lf 97318457409680))) (node (node (lf 113811198828687) (lf 175925618933792) (lf 3342661) (lf 113811198828687)) (node (lf 8117414157133615939732) (lf 5436416017) (lf 119857371365406) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 121510733389981) (lf 102816082665643) (lf 102816082665643)) (node (lf 3825639475) (lf 16443662517) (lf 3825639475) (lf 3825639475))) (node (node (lf 99516339658901) (lf 14027399367) (lf 3309929) (lf 99516339658901)) (node (lf 18144022437905) (lf 7852499029) (lf 126457662455886) (lf 18144022437905)) (node (lf 15906218155) (lf 127008828350631) (lf 15906218155) (lf 15906218155)) (node (lf 3825655831) (lf 208914994790460) (lf 3825655831) (lf 3825655831)))) (node (node (node (lf 1269903) (lf 12416524441) (lf 3227941) (lf 1269903)) (node (lf 101715094462601) (lf 15772278987) (lf 3383707) (lf 101715094462601)) (node (lf 1368103) (lf 118761685827734) (lf 1368103) (lf 1368103)) (node (lf 1450033) (lf 129758144315562) (lf 1450033) (lf 1450033))) (node (node (lf 25840603750407) (lf 499771) (lf 3473723) (lf 25840603750407)) (node (lf 14698143899) (lf 1504246261309063182) (lf 86871887822876) (lf 14698143899)) (node (lf 12416524455) (lf 121510733439131) (lf 12416524455) (lf 12416524455)) (node (lf 32439284441139) (lf 134706483716275) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 114910844559497) (lf 1745101) (lf 3490127) (lf 114910844559497)) (node (lf 1302559) (lf 114912791199888) (lf 1425454) (lf 1302559)) (node (lf 15772000427) (lf 121510263619740) (lf 15772000427) (lf 15772000427)) (node (lf 12416622771) (lf 942135) (lf 12416622771) (lf 12416622771))) (node (node (lf 1237015) (lf 14564335817) (lf 3457387) (lf 1237015)) (node (lf 2214830097) (lf 16443416787) (lf 126458199326806) (lf 2214830097)) (node (lf 15906349229) (lf 127558852591782) (lf 15906349229) (lf 15906349229)) (node (lf 11437233557518980268054) (lf 3187075) (lf 11437233557518980268054) (lf 11437233557518980268054)))) (node (node (node (lf 1663131) (lf 1414163272303001626) (lf 3162411) (lf 1663131)) (node (lf 1269787) (lf 6241787981) (lf 100065222246416) (lf 1269787)) (node (lf 127005338443943) (lf 14564384969) (lf 127005338443943) (lf 127005338443943)) (node (lf 401455) (lf 15906717900) (lf 401455) (lf 401455))) (node (node (lf 11745239183) (lf 499741) (lf 3375425) (lf 11745239183)) (node (lf 85837127663781805736280084) (lf 936862535504150670) (lf 117658213859356) (lf 85837127663781805736280084)) (node (lf 11879653513) (lf 120960977551514) (lf 11879653513) (lf 11879653513)) (node (lf 102816619602099) (lf 134156727894194) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 7674638247921714299016) (lf 127007486189767) (lf 3391835) (lf 7674638247921714299016)) (node (lf 1288046537603203086) (lf 12470512451469814947858) (lf 1490998) (lf 1288046537603203086)) (node (lf 15772115115) (lf 16242229475) (lf 15772115115) (lf 15772115115)) (node (lf 12685090997) (lf 2007273) (lf 12685090997) (lf 12685090997))) (node (node (lf 47830836387863) (lf 14564270217) (lf 3457393) (lf 47830836387863)) (node (lf 88521357598865) (lf 16443482325) (lf 126458467762266) (lf 88521357598865)) (node (lf 1360113478899417126) (lf 15638257865) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 101167352135846) (lf 3482023) (lf 101167352135846) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135a286c2e50625 0x962287c4a70342 0x9bc160451184ee 0x125c2054513858a) (w 0x36428bc43f0a2b 0x146e24b843e8a33 0x36228ec5170499 0x64160451f8152)) (q (w 0x148e16882c08a43 0x1112223c403088d 0x1496208824f0802 0xdc2293c0a909cd) (w 0x641cb452986b6 0xc8619082588a57 0x10ca296c4970845 0x4dc1004433892e))) (q (q (w 0x14c628d84228a5f 0x1442299c2090401 0x14de16185358542 0xb0a29cc49708f5) (w 0xb4c12c453b8036 0xac412c453d85a2 0xb1428982688a7f 0x104e20184128a83)) (q (w 0x93a2a1c52d08f5 0x12042074545833e 0x1dc1004547884e 0x152e08b82068a93) (w 0xb122a6c0a901b5 0x5240c045378a6e 0x154607984a68a9f 0x6ec20a848b0859)))) (q (q (q (w 0x21c074442d821a 0x155611b82488aa7 0x155e1378277062d 0x15660c8801b072d) (w 0x10fa2adc1d7038d 0x109c0c1455d8866 0x157e06e840f07fe 0x112a29ac2f30a69)) (q (w 0xd2c12884670912 0x112e09183728697 0x119e126851701b9 0x11522b0c04f01c9) (w 0x108c0c144558902 0x934211c43f080a 0x10a423584568ac7 0x124424984408853))) (q (q (w 0x159624b845c88af 0x10d22b3c4010871 0x15ae20685698926 0x123a2b3c56708c5) (w 0xf7426e456d8aca 0x98c15e44f389e6 0xc8618e83208adf 0x10c2213c3ff084d)) (q (w 0x6d410f4431892e 0x102e29c840a8ae3 0x15ce26483dd0999 0x81a215c4030855) (w 0x124c24845758246 0x100620084108923 0x802208c04f01d1 0x12c07245778426))))) (q (q (q (q (w 0x15ee02781908af3 0xff608683fd0835 0x8aa20dc04901c9 0x3a22bec22d003a) (w 0xf7426f457f8092 0x160e1ad83948b03 0x117a2c2c49708a1 0x97416145878926)) (q (w 0x162e22a840e8b13 0x78c18080c700e9 0xb0c00d82bc83c7 0x163e09181948b1b) (w 0xb0413485918042 0x3722c9c04d0586 0x28c27e45258a4a 0x5640c845958986))) (q (q (w 0xf641e984fa8b2f 0x16661ff847e89f7 0x166e261834909f9 0x16760b68177072d) (w 0xb6a2cfc2a90745 0x11ca2d0c25504ae 0x5241104497892e 0x6402d45a38472)) (q (w 0x3ec07145a58026 0x146c23945a78106 0x146e24b848e88e7 0x16a60eb81df0459) (w 0x16ae125855d043d 0x420a848b07e9 0x14c412645ad821a 0xfd400045af8302)))) (q (q (q (w 0x124423e43f587ee 0x10d4249842487ef 0x11f62ae8220886b 0x123a201c4030875) (w 0x7c1cc443b8866 0xa4c162455d803a 0x6400d83988b63 0x114629c84508b67)) (q (w 0xffe23f83ff0885 0x11de21b848108ed 0x11fe0b681710321 0x65229cc1350321) (w 0x5241c745b5803a 0xe3c23b82208b6f 0x11d6249847488ef 0xfca2a1c5430301))) (q (q (w 0x9c413345b9873a 0xd022ddc319062a 0xe741d445bd85ca 0x14be29781268b7f) (w 0x9622e0c2630589 0x44c0d945c385f6 0x14d629a83168b8b 0x6ba2e3c2f504b1)) (q (w 0xea20d7c1b1021e 0x13c16241b18a86 0x172609b81268a87 0xfca297c52f040d) (w 0x16b2202c405091e 0x3922e5c1b70372 0x71410345cd807a 0x17460e282308b9f)))))) (q (q (q (q (q (w 0xd522e9c27104c9 0xb121a9c35304ae 0xb9418a4355803e 0x175e17f83bc8bab) (w 0xcf22ecc2930579 0x3622edc3410546 0x7141e145dd80fe 0x124e249840c8bbf)) (q (w 0x178613c826f06ed 0xce22b5c56b0441 0x92a2f1c33d003e 0x2e411645e5847e) (w 0xcb4202845c8bcf 0xc441878304880b 0xe2e1ce838a860b 0x117a22ec2750019))) (q (q (w 0x794115445f8926 0x28406c449383ba 0x17ae13183188bd3 0xb0229cc5390329) (w 0xefa2f6c01f002e 0x9401145ef838a 0x17ce0af85d08be3 0xfca227c44f04a1)) (q (w 0x12c16245f588ae 0x17e611c821e8bef 0xc4a2fdc3cd0779 0x49c0ff45fd84ce) (w 0xe0409083728bff 0xf3c0e083be8c03 0x181614283968c07 0x802295c52b0581)))) (q (q (q (w 0x4ec1c243e587ca 0xf3c0e083c08c0f 0xfb61e283ec8c13 0x942305c0a90661) (w 0x11ac231444d889a 0x11ae05d834088c7 0x7fa306c0210725 0x98c189460f822e)) (q (w 0x184e21d83f08c23 0x18362c1835b0c19 0x93a30ac03301b5 0xfe400046178416) (w 0x61fd800087f3 0x4321fdc4150219 0x10640864415882e 0x9462248250821b))) (q (q (w 0x107a203c481080d 0x123412844178916 0x1056244841484a3 0x11321fcc46907f1) (w 0x10f4000441988d2 0x107e05285f88003 0xfba21ec1f90ab5 0x92a224c21f0876)) (q (w 0x5b4123444d846a 0x9341ff83a888d3 0x122617a85d68903 0x122e1df82f70785) (w 0x392246c58b01b5 0x117c199455b813e 0x17e611e83fc8baf 0x2941f9856d0661))))) (q (q (q (q (w 0x93230cc2390692 0x163230dc23707fe 0xd641c5461d84c6 0x18861ac83c28c3f) (w 0xf02311c1c50af9 0x189e0da862585ba 0x1236019848d056d 0x18860da82dd0c41)) (q (w 0xcba299c1b50a65 0xa1c20246298ada 0x18a41f84405873a 0xaea314c239014a) (w 0x145c125462b88aa 0x5bc1d1462d81b2 0x1522318c3990c5f 0xd243144549836a))) (q (q (w 0x18ce24883ee8c53 0x107a1d2c39d0749 0xd241d983af0c26 0x28c1a4832e875f) (w 0x184e17583128767 0xc5a31ac26106e1 0xd6c1c9463784c2 0x18ee04283168c73)) (q (w 0x11c231ec0b1067d 0x2c42de463f87fa 0x2ec14c833e8c83 0xde413983728c87) (w 0x8bc0ec81c88c8b 0x2bc11741c98462 0x192611983f08c8f 0x272325c1c503fd)))) (q (q (q (w 0xff4243407580ea 0xd3c1a68258890f 0xe64156862e8c9b 0x10840a5462f8726) (w 0x4941b9414b882a 0x8140eb81ca882b 0xc7c18b4421840e 0xc6c12c464f84c2)) (q (w 0xdfc31a4651863e 0xc9c19282588c6b 0xbec15385108ca7 0x195611b824a8a23) (w 0x143c32bc2370499 0x196e0f283d08cb3 0xcba32ec0070135 0x186c1d5465f8ace))) (q (q (w 0xf961f283be8c37 0x8b2330c2a704b1 0x70c1e04663838a 0xb9c1de4665879e) (w 0x19a60e285fe8ccf 0xdc2335c4590571 0x114072466d84c6 0x19c602082c48cdf)) (q (w 0x104339c2970589 0x14ee29d856e8ceb 0xcfa33bc1e50459 0x2a406f46798c9a) (w 0x95412e86128cf7 0xa5c29083988cfb 0x1a0603b80dc8cff 0xff60d181a507f9))))))) (q (q (q (q (q (q (w 0x3a2341c1cf0859 0x12141e546858096 0xa8c2e144198832 0xf2e24383ca890b) (w 0xb021f6c39d07d9 0x1a1e0208487852e 0x148a344c2e10bf5 0xa2c15e45238516)) (q (w 0x1a3612e858c8d17 0x171a347c1d9038d 0xbcc17545c78546 0x1a4e2b382208d23) (w 0x39a19ac3350625 0x29419746958102 0x1a661bd83aa8d2f 0x1a6e01e80ab01c9))) (q (q (w 0x138234ec159045d 0x56c118469f87a6 0x1a8e1ad83988d43 0x8c22fac5f50cad) (w 0xffc2df46a582be 0x1aa612081148d4f 0x7541f846ab8486 0x195a356c23b0496)) (q (w 0x1abe11b847d88fa 0x432358c0a707f1 0x8c2086c1990336 0xef20ccc22f03b2) (w 0x8ba0cdc2fd05e6 0xd6c0cd415b82b6 0xbf602682c48337 0x652359c2f305cd)))) (q (q (q (w 0x10b235ac5390252 0x4fc22e406d80da 0x18c2216c05d00c2 0xefa22ec63906b6) (w 0x36a318c1c3079e 0x97c12c46b78146 0x82c19184b28d73 0x1af60ec82468d77)) (q (w 0xbd433046bf82e2 0x71a330c341067e 0x1b061e183bd03ba 0xf0a29ac5350585) (w 0x7741e146c385ca 0x16b2362c2e5077a 0x71c1e145ad82ca 0x722363c2e50d8a))) (q (q (w 0x1a9c32b41c982b2 0x48c10246a7834e 0x4a413185428d93 0x64c0c881370042) (w 0x4ec0924543809e 0x932365c37106f2 0x137a366c23501ee 0xab41d146bb8d76)) (q (w 0x10d621a821c8d9f 0x1982368c26306f1 0x1b4e16282c104de 0x1b2a36ac26104b1) (w 0x72c10046d784c6 0x10840938111026e 0x1b6e15382da8db3 0x17aa30bc19f0c2d))))) (q (q (q (q (w 0x14d613185c10a6a 0xdda298c53102fd 0xd40c146dd84c6 0x1b861c283ea8dbf) (w 0x1a32371c1770745 0xbd419f45578aae 0x140a174c46b05d2 0xa941cc41198232)) (q (w 0xec24e42a5872a 0xc4251468d806a 0x140a251c68d0996 0x1b9626f868d87b6) (w 0x129c373c2cd0755 0x46426f46e989da 0xf641ed84da8233 0x13dc1ee84e089b7))) (q (q (w 0x1f429244db89b6 0x13241ed84d289c3 0xe54371822e8993 0x9e41f546e3854a) (w 0x2e411846eb84ee 0x1bbe00b81908ddb 0x992228c451056d 0xd6c1b946458c8a)) (q (w 0x4f409b818c8de3 0x1bd617a82e68de7 0x1bde0a7847f045d 0x3a237cc0b509cd) (w 0xa1c15a46fb8b6a 0x96c3158460856b 0x64117462b865a 0x16f237ec0b501ca)))) (q (q (q (w 0xdec1b946ff8036 0x18961e286248e03 0xb62381c0890629 0x64a16bc2d704a6) (w 0x4f409b86f30032 0x197e052865e85b3 0xcc2382c3d309a5 0x42c0dd4331850e)) (q (w 0xfe420e842f0236 0x874110800300d6 0x14b4219817f0302 0xe0a48249087e) (w 0x14a208dc1490719 0xdca0ddc27d04e2 0xfa4102427d8702 0x7741dc81ca883b))) (q (q (w 0xe1613c83848a53 0x632383c0490aa5 0x72c0ff47098032 0x15660ae85588397) (w 0x64a384c7090325 0x165a09dc1410276 0x94423645978092 0x2a128c12f06fa)) (q (w 0x1544268446d84ea 0x1c2e037809c8aa3 0x196a386c30d0d65 0xc7c33e465b85fe) (w 0xebe11c83ae8cfb 0x802387c2930da5 0x99c18b471183b2 0x1c5601085408e27)))))) (q (q (q (q (q (w 0xd7a38bc01d0ddd 0x20407147198776 0x18fe31f837c8e37 0x1c7625382cd09d9) (w 0xe8a38fc1c106c1 0xde2390c395054a 0xa5c2a043798c8a 0x1c8e14383328c8b)) (q (w 0x802392c2810019 0x4d43254727810a 0x6fc08a47298cd2 0x1cb617b83d08e57) (w 0x2397c2e50779 0xfdc2df407b80f6 0x90c39543f78b72 0x8aa395c231045e))) (q (q (w 0x9c42e14731838a 0xf42138c3150632 0x11fa1e8c1c5037e 0x8ae1158231002e) (w 0x170e39081730729 0x7fa399c1a10939 0x18941f847358246 0x84408a4625865e)) (q (w 0x19dc2f74737841a 0x7401085bc8cef 0x1cee05084c08e73 0x13f223bc14908ed) (w 0x1cea39ec4ed050e 0x2a425b473b8152 0x28c25d473f814a 0x6042a3854c8e83)))) (q (q (q (w 0x60421482b68e87 0x1d0e01887428853 0xb942ed82710679 0x9bc13b850c8e8b) (w 0x1d2601d82ba8e8f 0x57c1cc87190461 0x17ba235c46b0176 0x67c126471987c6)) (q (w 0x82c078824a8e97 0xd94097837c8e9b 0x85410680888e9f 0x1d4e01d84ec8ea3) (w 0x19ea3aac03b0abd 0xc4292467b8076 0x4fc0d64757833a 0x18209fc06100ba))) (q (q (w 0x3420bcc17902e6 0x5243a147598686 0x1d6e01e80e68e87 0x5fa11dc23b0bf1) (w 0xeb40e54435886a 0x17e609187088397 0x1b8a115c1590455 0x1dc06c475d803e)) (q (w 0x1d8602180e48ebf 0x1d8e2d9815d0321 0x11aa3b2c04d0321 0x18cc220446b8532) (w 0x9f608f827c8c67 0x122e1e1848b05cd 0x189624885870c49 0x36a0c7c145031d))))) (q (q (q (q (w 0x28410f47678a2a 0x92c0f5821e8ed3 0x144c36d82c08ed7 0x5fc0f8821c8db7) (w 0x10d20f8c52d0866 0x10fc2aa81eb03da 0xfe20f8c23703e2 0x151c0c043f9806e)) (q (w 0x1db61ad8378886b 0xe642d9801d0da5 0x5ac0b983968edf 0x1dce0a4821c8ee3) (w 0x88410e806b0d05 0x147c2a4821e80d7 0x93421f85150866 0x77c0ff421d8152))) (q (q (w 0xec2a641d983b2 0x1dd61a486248a93 0x16da036c1cf00d9 0xd940c145b7850e) (w 0x67401a81808eef 0x1dee0ac86468ef3 0x11a611684690461 0x151e06e85470309)) (q (w 0x6743bec0310abd 0x1e0628b80da8eff 0x14e23c1c19309ad 0xc42334785809a) (w 0x12f611f84bc8f0f 0x1e1a37bc6f709ad 0xa040054787833a 0xa061c083768017)))) (q (q (q (w 0xf4201bc0370d61 0x6a40c846b185fe 0x3723c5c14f0f13 0x4740c9478d8076) (w 0xffc1d3478f8356 0x1e4e14c83968f23 0x140a26ac70509a9 0x7d40c1470587a6)) (q (w 0x12a20fac43f0a5a 0x1d9a24fc49f07b6 0x8123b3c43f013e 0x93c3cac1170412) (w 0x7c15847978306 0xd3403880cc8f33 0x7b40f787548f37 0x93c0fa852483db))) (q (q (w 0x83c32e41ed83da 0x15a421f876a83eb 0x17232ec40d0a2a 0x1e640684755804a) (w 0x13dc1ea850a8ed7 0x1c404c44f789f6 0x243aa44fb864a 0x49e09c81268a17)) (q (w 0x1e6612281750199 0x1a7a3cec16b0229 0xf4c284469f87ae 0x5141cd81b08f3f) (w 0x12bc1ed84b48363 0x1a8c0b78638895f 0x36c22f8330896b 0x344180807288bf)))))))) (q (q (q (q (q (q (q (w 0xeec31743018196 0x8a317c33f0682 0x2a425046398546 0x37406c8031094a) (w 0xcee058833a8f43 0x13c23d1c0590561 0xe5a277c4ef07a6 0x98c18b44f18b3e)) (q (w 0x1e9e0af83988f4b 0x174a29bc2630a6d 0xd9c15c47a9861e 0x11ec21585850306) (w 0xd9e0d086e70906 0x11ee2f4851f0981 0x12fa2bcc0ab0af1 0x5e225fc4c507b2))) (q (q (w 0x5e61d0839f0552 0x131601e808701cd 0x322f4c0b70e89 0x9ee02d806104f6) (w 0x1eae071801701cd 0x50c39247ad810e 0x1a6e07e869a8e4b 0x1c4233bc1bf0ced)) (q (w 0x3cc3c3471183be 0x1d5e07987568f0f 0x4523d7c35b0779 0xe74282416f82de) (w 0x129407784b08f63 0x5dc39040ef899e 0x1c8602686448963 0x159410f86270d2d)))) (q (q (q (w 0xb9419c46278866 0x8e611c87688673 0x45234bc0ab01c5 0x13c4243414f829e) (w 0x47438444f1852e 0x64437786fe8ed3 0x67c0bf46ff8e72 0xb040b9859e82ff)) (q (w 0xa5c0268191072e 0x8cc11447b382ba 0x1ed602086448453 0x12da3dbc0b10cf1) (w 0x9323dcc0b5015e 0x40406545318a62 0x1ef6004805c8f77 0x1c6a0edc1db01a5))) (q (q (w 0xbcc38947bf81f6 0xbce2dd82eb04aa 0x1d8a290c0210a41 0x15022e1c15d0b86) (w 0x39a3b1c01f002e 0x12241a847c1808a 0x92c299821e8f87 0x1dca222c4450872)) (q (w 0x2dc3424533836a 0x1f160ac82308d0b 0xba23e3c07301a5 0x67c21142e98176) (w 0x12c24344238a8a 0x1f260cf83a6890f 0xba23e5c6a709c9 0x69c1fb42e9852a))))) (q (q (q (q (w 0x1b5636a850c87ef 0x92235ac1590d69 0x27c10f43ff87fe 0x1f3e2c784d68f9b) (w 0xcbc3e8c5b90a01 0x11043e9c4910b0e 0x1f5e054832e8fab 0x1c4a228c4510b7d)) (q (w 0xf6c27f4713810e 0x5240f847d989ba 0x138c1ed850883e3 0x129c38e86a689c7) (w 0x8dc38e83f68a13 0x16e21fbc505094e 0x8dc305856d8ada 0x13f4282873d09a2))) (q (q (w 0x1a9e07884aa8c17 0x1f4234bc0830d2d 0xd421447db846e 0x1d3403e85188fbb) (w 0x15c62b886248a33 0x1896129825506a1 0x1dcc1c886210659 0x159421982870292)) (q (w 0x3e42534391892e 0x3ac34b86218966 0x1c6a3a6c69b0d2f 0x1f0a3efc0fb0156) (w 0x1836306835b055a 0x10fc22084330ae1 0x10fc28a85488ae3 0x1a4c3eb47c389ae)))) (q (q (q (w 0xe4424746938152 0x15b419847d78b72 0x21c1ac86c08663 0xb7424b83150716) (w 0xa1c2dc8405091e 0x8dc27685050436 0x15b61a1860d0c16 0x15b431287130dc9)) (q (w 0x1c9e10987268fc3 0xe5c0a2869309a1 0xbd41a882ad0546 0xd0c30585fd05ba) (w 0x8dc3f086250ada 0x3b4353456d89fa 0x8dc3eb85048d27 0x3f4021855a8d4f))) (q (q (w 0x135c1fb85050662 0x13f411b86a70087 0xd0c30684ed0c16 0x159c3b943f786a6) (w 0xefc16e81b5065a 0x123c1f883c5077a 0x141411b82870722 0xe4411b80428723)) (q (w 0xfdc1ae84ed06a6 0xd0c30584fd0686 0x158c1dd854a8087 0x27c074802f0b76) (w 0x195c26f8571010e 0x8dc281819f07b6 0x152e0ae83968723 0x152c26b83910725)))))) (q (q (q (q (q (w 0xf6c26284de8723 0x140c1c880eb0c42 0xfdc02183430646 0xbec1a882ad0546) (w 0x67c26b43918ada 0xe461c884fc87ef 0x65c0cf855909ad 0x2a407885710cae)) (q (w 0x13f426884b3046e 0xbec1a882ad0686 0x15b402183910646 0xe461ce85b68087) (w 0x13421c5c2870715 0x13422a4c4fd0a92 0x135a2a5c4c301da 0x57426b45598bf2))) (q (q (w 0x9260cf82488ab7 0x12da2b3c0a50c4d 0x15b634984ad01ea 0x53a22bc4570e95) (w 0x53e117822d0386 0xc5418b82dd0c55 0x71404383e48ae3 0x192433145b78e26)) (q (w 0x117c2b2809f091e 0x1344143803b065a 0xf9222fc4ed0a0a 0x2b42d343e58e1a) (w 0xe2c28d85b88b4f 0x1c04e451b8a0a 0x8cc28d460b842e 0x189e1ac83430ef6)))) (q (q (q (w 0x13b2315c0c30f89 0xa02313c4e70c4e 0x9f408a411f823e 0x189c318877b0486) (w 0xa061a9804309ce 0x129a313c1550c8d 0x10fc2968181006a 0x1a6c075819f049e)) (q (w 0x82410b87030602 0x15f400983b707d6 0x135c3328115015e 0x188c3238155028a) (w 0x139c189836909da 0x191e02183530502 0x1aec1c584730a89 0x2bc18080eb0a0a))) (q (q (w 0x188c26b84ed06b2 0x194415783230cca 0xd4c14084e70c8e 0x2bc116438b8086) (w 0xd4c273838b0776 0xd6428d422d8086 0x8b411984ed0686 0xe2e22b85b8845b)) (q (w 0x129c143871d0fb9 0x67c0a284578a0a 0x2b437e80fd045e 0x40409f451b89ae) (w 0x51400c815508ae 0x67c057822f0112 0xa1c01d857109ae 0x146c26b850509a2))))) (q (q (q (q (w 0x139c27682af054e 0x4fe27386230686 0x1a6c28286970715 0x182c381445789ae) (w 0x10141c582dd0aa2 0x18c426b8505022a 0x115e121823308ae 0x18c422b86010229)) (q (w 0x4fc06380c50486 0x31e1a184e709da 0x12cc0cf803b09c1 0x4fe26f86bb09a2) (w 0x18c4057830101d6 0xc8c31184d709da 0x4fa180c4ed0a36 0x4fe26884b301e2))) (q (q (w 0xfc2180c2af0601 0x60c21284578922 0xe041e28375022e 0x1c3408a83bd033e) (w 0x394071802f061e 0x135c09f84d70c62 0x177a071c4ed0646 0x31407181c507ca)) (q (w 0xc0411980c30486 0x12241a884e7018e 0x10c1a18281045a 0x1b94061c4fd06a6) (w 0x7143158622818f 0x18c2a8845e81c7 0x1ca43118127018a 0xf141a187190c96)))) (q (q (q (w 0x135c2ef82dd0bde 0x31c2db835d01c6 0x1894021835309ce 0x12241a882af054e) (w 0x30e27e80c306ba 0x31e17a82fb0bf9 0xe5c0af804309cd 0x31c1a882ad0546)) (q (w 0x10e061860d0c4a 0xbaa061c5170e95 0x31e02185fd018e 0x81c10481b50b55) (w 0x135a071c1230d92 0x147c3a041278322 0xc406e413f81b2 0xa06144856e845b))) (q (q (w 0x7b2151c0410b81 0xfc2157c03b033e 0x9406642fb847e 0x6a40d581148603) (w 0xcc0d38466861f 0xdd604187aa8067 0x9343a581970ab1 0xfc628b86b687cb)) (q (w 0x1b3222fc1170a61 0xb0a28dc0a10f02 0x1c2426b45718082 0xae601d82b88b6f) (w 0x80418a81dd0e59 0x28406d41dd87d6 0x10d621a80dc8143 0x4b42d645ef8062))))))) (q (q (q (q (q (q (w 0x60c0c08065000a 0x104c21580dd01b6 0x4cc31f400583a6 0x93c002824c80cb) (w 0x10ac3cb4005888e 0x144404e4133888e 0x2d435245ad819a 0x183615483968c17)) (q (w 0x1d2a315c0410ea9 0x2e419f463f847e 0x192602c82da8c8f 0x18a34bc6bf0321) (w 0x13420bac17102ea 0x1a9625385050e86 0x1a9e0b0804d0e29 0x17b4290804d0045))) (q (q (w 0xf4c28346bb852a 0x13a237ec5030d9b 0x4fc272471387a6 0x165428c413f88f6) (w 0x146223dc4df0966 0x69c1d4451981e2 0x54e0a987888b2b 0x1142184c30901b1)) (q (w 0xec0f64451850e 0x44408981ac83db 0xb0c14486b8835b 0xb0a38ac53d0582) (w 0xf5427a4045808a 0x1d061ee84f48e53 0x1d0e16582c9089d 0x6ca3c0c0210589)))) (q (q (q (w 0x1e263848195007e 0x8fc261479782b2 0x60406e87328f57 0xb6a0c0c42b0826) (w 0xa4c3b7427784ee 0x138610584e08e67 0x1852116c0f30459 0x12a230ac1a70a3a)) (q (w 0xce36684ef0066 0x13523b7c5fd09ed 0x71434e82330066 0x1544026801700ee) (w 0xe8a019c049007e 0xfac1cb83d104ae 0x47c1c083610f52 0x714087803304fa))) (q (q (w 0x13400d815903f2 0x1c240b887968067 0x5c01981fd0d3a 0x1356373849c8067) (w 0x1a7625980f109a1 0x16fa373c3d50a0d 0x1b9c27a4797833e 0x135626a84ca8faf)) (q (w 0x22a306c2a10c19 0x1caa3f0c6510ca6 0x1ec43e447e3815e 0x21c0e287d68fcb) (w 0x1fa60ca84d68fcf 0x119a3f5c2f705d5 0x1e3225ec4cb097a 0x134427680c38186))))) (q (q (q (q (w 0xaec22b84528997 0x5d40cf84a3097a 0x16740068103050a 0x96c1328361010a) (w 0x43c3b7837706e6 0x1dc0e2859b0d7a 0x1d220bac23303fa 0x1814132c78d0b16)) (q (w 0xc4c300825b06c2 0x13b437384f50bfa 0x90c39583a309a2 0x1f9c03b822302ea) (w 0xb541ef83e1078a 0xf4412b85e304aa 0x71435881bf0e5a 0x10b438e82b882eb))) (q (q (w 0x214189810304b6 0x103c373845509ea 0x1344276807701b2 0x27c00b8011015e) (w 0x88c0ba822e8447 0xf4412a825705aa 0x1f9c1f081bf0e5a 0x18043b74175838a)) (q (w 0x57c0aa8361022a 0xf4412a83e102ea 0x5d60e281bf0e5a 0x152c2a880af0601) (w 0xcc0ca422381d6 0x132a019c1fd02b2 0x8cc26542b980ee 0x30c27742bb845e)))) (q (q (q (w 0x16643f240c389a2 0xcc15c84d68747 0x5c11782330fce 0x24c1e883ea8573) (w 0xfaa1efc1f900e2 0x22c03983030636 0x1f9c0fc81bf07be 0x95c30984f687bf)) (q (w 0x99c031842d85aa 0xe0c1c081430282 0x88c1ef83e70e56 0x5c00d81c5067e) (w 0x3ac0198051001e 0x1463f382b90a96 0x19e404e80c70115 0x1cac1c183810286))) (q (q (w 0xf7e11781e307ce 0xddc27b80850d39 0x196c1ef83eb0f52 0xae4075854b00a2) (w 0x71400d8017045e 0x1463f381fd03f2 0x88c06484850045 0x8bc11980c30a96)) (q (w 0x152c3d580c28193 0xc6c03980c9015e 0x13dc03b8085063e 0x30e26b87a906ee) (w 0xf440ba83030445 0x1f9c01984d70d62 0x50c0a0805a8193 0x1544057872b004a)))))) (q (q (q (q (q (w 0x135a0bac0eb0a96 0xcc03b81750576 0xeaa15cc7e700a2 0x16c02e8197058e) (w 0xaec0cf86e88577 0x13d404287250206 0x36420786e70b32 0x27c00880af09a2)) (q (w 0x7141bd81750572 0x1f9c01984d700ee 0x30c1f5417580a2 0x6fc0e2805102ea) (w 0xcc3f381fd03f2 0xdcc37e40518192 0x16c2a840c386c2 0x198421640c981d6))) (q (q (w 0x84009801900be 0x120c26a417584ce 0x67c2518181086a 0x50c0a080c902ea) (w 0xf9c08a83830702 0x57c00980c306f6 0x51400c822702aa 0x71401984d700a2)) (q (w 0x1f9c0fe8077037e 0x4541c086fc8067 0x1460df81c502aa 0x1b9c37e86d109e9) (w 0xe2c28240c986c2 0x2ec057859a82eb 0x5c0bb822e8303 0xda41c082c5022a)))) (q (q (q (w 0xa5c1cb87a706be 0x6fc0e280510192 0x1f5a028c03303fa 0x1e9c1af837704c6) (w 0xcc0fe81c5052e 0x144061403380a2 0xce0e281fd0066 0x1b442e0829706c1)) (q (w 0x30e2ae86e280a3 0xeaa064c02704f5 0xc241d941bf833e 0x89e2b285150146) (w 0x12ea13dc43f09a2 0x1d2c32b82330c46 0x43422f42b9833e 0x8cc0ec81cd028a))) (q (q (w 0x198c23485d107f2 0x37404f80a7038a 0x10fc28a85dd027e 0x12ac25b807f0572) (w 0x1b9c1ee856d0972 0xf942b9407f8652 0xbc41e5410d860e 0xbec35683f302d2)) (q (w 0x102424780c1017e 0x43405fc0a3044e 0x934098834907aa 0x134a060c5e5047e) (w 0x93409880c1017e 0xf641ea823f0bca 0x188a05fc27b0692 0x1d7a060c6e70486))))) (q (q (q (q (w 0x84c21f82010a2a 0x8ac26b807f0572 0x30425b8469013e 0x1b9c0e28113017e) (w 0x3060d484d680ff 0x1fe1ee807f09bd 0x4361d3826d00c9 0x48c0b4c7370c95)) (q (w 0x71424541cd86ba 0x1a8405784be844f 0x71418381cd06b6 0x2bc2f941cd8dce) (w 0x1b9c183835b097e 0xae60cf853084f7 0xaee0a28233022e 0x764045820f0229))) (q (q (w 0x174415d864b0b9e 0x7142be84d7060e 0x1c341f5420f8dce 0x77c24987110c12) (w 0x5a4090836b022a 0x15f41ae820f044a 0x1b9c0e281cd04f6 0x5a618386e7044e)) (q (w 0x73609b85a90229 0xca403f81690b01 0x1c34101407f817e 0x2fe1da83bb07d6) (w 0x140a03fc07f09cd 0x5742c7416987b2 0x13c04387210407 0x742c78762841f)))) (q (q (q (w 0x1c5c02c85ec844b 0xaee3b4811484f7 0xbc616282a10585 0x81217dc36d0c0d) (w 0x5b439b40338066 0x133a181c6230c96 0x145406c87b90eea 0x2ec2a2843f0882)) (q (w 0x1dc04f86230466 0x5c0ca84d7016a 0x192c10481c50462 0x8c405780b50a96) (w 0xfda181c1c50606 0xc2612681970e2e 0x1dd4220431f887e 0xece38b84d68707))) (q (q (w 0x1ee426783830611 0x152c18f851501b2 0x27c3118233038a 0x1dc05d80b5015e) (w 0xd7418885de8613 0x45218fc2c50a82 0xc7c090836f0cee 0x5b400c8021058a)) (q (w 0xc0c18485d10be6 0x5b40e643038c46 0x8ac2e441cd8ba2 0xb1438c836f022a) (w 0x77c0e6801f002e 0xc0c1038201026e 0x4de27681c50c46 0x80410381cd0cc5))))))))) (q (q (q (q (q (q (q (q (w 0xcc0ff41cd838a 0x81e07884e08067 0x146a064c10f0191 0x5c11240ed81da) (w 0xd41668366844b 0x67428e80da8457 0x15ec26b43038062 0xc261278545032e)) (q (w 0x130a18fc0bb0f89 0x27c3ac40a5814a 0xbea1b3c333065a 0x143c36f427384e6) (w 0xa8414d42fb894e 0x32600b80c88537 0x1982150c16909e9 0xf021c1c0170036))) (q (q (w 0x4406a43cb887a 0x1e640674011817a 0xf463c584d6817b 0x14fa1efc0a90e45) (w 0x8dc3ea43f78506 0x3442a543f9849e 0x41c06a440981d6 0x1c7424640d580e6)) (q (w 0xa1c26884ed094e 0x10b627e84ed0a0a 0x134221ec2370a31 0x8fc25d44558ea6) (w 0x44067423f846e 0x33e02681948023 0x33a22bc2370be9 0xe6222fc12302ba)))) (q (q (q (w 0x1eda0b7c39302de 0x3dc2534469852a 0xa6432040f78986 0x6a60d48550890b) (w 0x882246c15d0f11 0x13fa1f9c3f30876 0x1cfc25d443b8d9a 0x28e39d84e50146)) (q (w 0xac2249c78f09ad 0x3cc30a44ab8036 0xffe1ff83a8896f 0xea225cc2cd0b29) (w 0x16f402144bd833e 0x134407684e6897f 0xd9403240ed8986 0xb8418e831480cb))) (q (q (w 0xe4c0d88398863b 0x2e0a1800a8363 0x98c0a1c29705f9 0xdc61f383708733) (w 0x66e0cd81bb04b1 0xca0ddc3e90065 0x145c28f43e78412 0xa5c29544cb8caa)) (q (w 0x135602686b489a7 0xa3401485210045 0x135a014c0410bda 0x19bc07b44e18092) (w 0x49a277c0eb0a96 0x1712093c197033e 0x12c41ca45178222 0x38601e80e0872b))))) (q (q (q (q (w 0x12c636583110d81 0x1eba28cc55d01d1 0x8dc32e451b87c2 0x7cc0f785aa8a3b) (w 0x7be11b851d0a3e 0x17f20f9c2f104b1 0x147612a831b05c2 0x14da295c2a70bd9)) (q (w 0x2dc2ed45378096 0x1a3c0ed453f85ca 0xc2c1b841c7838e 0x1a6c28441db8a36) (w 0xc6c29b85088617 0xf7427a868d0a0a 0xe7430c84c30d36 0x141418d85370e7a))) (q (q (w 0x1a34328853f09fa 0xf7427a83d70a0e 0xdc41ad81da86e3 0xf5c28383dd09ea) (w 0xd6c2e141db8d1a 0x1014185859a86e3 0xc2e11b84fd09da 0x964185826305e1)) (q (w 0x98c0f9430b8a0a 0xdc4024830a83e7 0x1a2434686c70c6a 0xf5c28386c105ba) (w 0x86c0f483dd09ea 0x184417081f28a37 0xf2e1e583ea8a7f 0x45415881ab05ad)))) (q (q (q (w 0xf2c1e683cf04b2 0x8400980430742 0x1c240ca873902a2 0x1844130836f06d2) (w 0x1bea2b6c3150626 0x15ce024836f0622 0x11042b384910fb5 0x130c11a844d087e)) (q (w 0x150c25f80d30b36 0x61c00e80210026 0x77c1bb820905ca 0xc5c041821903c2) (w 0xed41f582d90ae6 0x86c1b880490ada 0xf7427a868d0a36 0x76c1eb850703d2))) (q (q (w 0x154141830a830f 0xb9417082dd00b2 0x44c0c381910366 0x15cc18b80830432) (w 0x15b41da83eb05b2 0x146c1b8821b0092 0xf5c283868d03b6 0x1560f483dd09ea)) (q (w 0x1543b0809f07f1 0x65c0d9869b0b36 0x86408981870322 0xb741f5820905b2) (w 0xc5c04183b505ca 0xdc4024856d0ae6 0x76c346851b0436 0xf7427a83d70a0e)))))) (q (q (q (q (q (w 0x1e8c072405583d2 0x8400983a10366 0x6540218151003a 0xdac29f82590e12) (w 0x15cc02a811f06fe 0x1242b682e505c2 0x1a3410d83710a36 0x13d41eb850703b6)) (q (w 0x704245405587ba 0x1bc10a81e6830f 0x75e0eb85748323 0x1cd20edc0810d91) (w 0x97402241e1836a 0x141a022c53d04b2 0x1cf43ee41e78d86 0x141425384ed0a1e))) (q (q (w 0x17ba10ac4d70e3a 0x12ec24d84c70292 0xa0e1e185068433 0x135a16cc1370d99) (w 0x1f2c252430b807e 0x3c424c40ef81de 0x3cc25640f1893a 0x87a078c0f101f2)) (q (w 0x17c2079c0a9046e 0x193419d40f9807e 0x160c283433b852a 0xb96172850686e3) (w 0x141a0e0c1c10a0d 0xf3c28341c38386 0xefe1df850686ef 0x141a1dec3bd0a0d)))) (q (q (q (w 0xd6c28343c18782 0xd861d6836086b7 0x141a1dbc3b70a0d 0xed428343bb8776) (w 0xbae1d682ea876b 0x141a170c2e10a0d 0xeb417642e385c6 0xee61dc850685db)) (q (w 0x141a0e2c1c50a0d 0x16f428343c3879a 0xd7e1d6835e879b 0x141a1e7c5df0a0d) (w 0x182428343f98be6 0x12661d68612889b 0x141a244c4890a0d 0x1434283449b8d12))) (q (q (w 0x12b63338506893b 0x19f225dc6690a0d 0x1b1c28344c7875a 0x146e1d686d88a1b) (w 0x10822a1c6c50a0d 0x11742834421875a 0x159e318850688bb 0x141a0e4c3ad0391)) (q (w 0x1cc4283456d8e5e 0x15d632585068ae7 0x141a2c1c6650a0d 0x1754283458b8d82) (w 0x16763a385068b2b 0x141a2d4c7450a0d 0x122c28345ab8c06 0x16f635185068917))))) (q (q (q (q (w 0x141a27bc3ad09ed 0x18bc28344b5896a 0x17262f485068b8b 0x141a179c3ad05e5) (w 0xeb417445cf8dfe 0x10e021850685d3 0x141a19cc3390a0d 0x53c28345d58c46)) (q (w 0x177636a8506829f 0x7722e8c5d10a0d 0x1bc428341dd875a 0x4de09b85068bbf) (w 0x141a05fc0bf0a0d 0x73428345e58eea 0x17a61d68690839b 0x1faa028c3ad00a1))) (q (q (w 0x17ec28345ef875a 0x12fe25f85068be3 0x141a1d6c3ad0875 0x61c283443b890a) (w 0x66e0cd8506830f 0x141a242c4b10a0d 0x14fc28343cb8796 0xc7618e85068963)) (q (w 0x141a28ec51d0a0d 0x1db42834227844e 0x14040a4817e8a0f 0x8dc1ff453f89ca) (w 0x14e40d945f38f62 0x8bc121869b0b2e 0x1a5c0ac8049016a 0x56411782310092)))) (q (q (q (w 0x197c20f4049816a 0x107e055857e8367 0x3d625980f50985 0x45c091853f09ad) (w 0x43608683a88a7f 0x37a1d4c3d709bd 0x5c412240df8072 0x165e1cd8456848b)) (q (w 0x1d922fac2090a49 0x29427e45fb82a2 0x1d2c0cf8790814b 0x180e36b869e8bfb) (w 0x77209dc13b0229 0x181604282130646 0xbb2304c0410aa1 0x184e159813705d2))) (q (q (w 0xafa2b8c53d0ae1 0x53215fc0410a7a 0xd9420b83a7073a 0x59432b84e907f6) (w 0x157c21a81d3025a 0x16640cf85450e96 0x37428a843f081e 0x21403b869d005e)) (q (w 0x4b626b82b3026e 0x45c2cc86990db9 0xb1c06e855f081e 0x1dc096861d0d3a) (w 0x135c0cf802f010a 0x1982096c4d1009a 0x1e7a0a6c61d0bc2 0xf4c27487330292))))))) (q (q (q (q (q (q (w 0x14941f3816586be 0x157c21a8117029a 0x4b400b84990aa2 0x1dc02684d7033e) (w 0xbc2688671061a 0xb1415e86710b42 0x53605485d6825b 0xd9625284a10f42)) (q (w 0xacc254829505b2 0x153c27442d9850a 0xeaa1f3c79f07a6 0xb8412c826b00ca) (w 0xcc14b82c707ce 0x74c104877d022e 0x59c21385990eae 0x8b4207840700a6))) (q (q (w 0x1e1c0ce82c70062 0x12c2018c2dd05b2 0xd92028c0510bc2 0x45c0fe877f0462) (w 0xa54010801f00a2 0x3c414282dd0062 0x21409682f10586 0xc603b84d1061a)) (q (w 0x352029c14d0a3d 0xf4c17085ab06a2 0x3c42328413027e 0x28c083836680cb) (w 0x13a206ac2dd0666 0xb7402980d500ca 0x4dc077406581e2 0xacc28084ff07a6)))) (q (q (q (w 0x45206ac2c7010a 0xf4c23f80ef8b56 0x3c4029806509d2 0x17bc1f5406585ba) (w 0xbc406a8065026e 0xb0c3c28385002a 0x163c0ca81fb06ba 0xc3414a82970042)) (q (w 0xa14042803109ae 0xacc03b84d1025a 0xeb2018c12d0036 0x1dc118871300a6) (w 0x144170869d03f2 0x134416e82c30a7a 0x7ec1428085061a 0x7c14a80310082))) (q (q (w 0x1960968021025a 0xcc27f805309d1 0xb7403b805107a6 0xfaa028c2e1061a) (w 0x14c27340d58c0e 0x6fc241842b0a7e 0x19b426b837b0462 0x1440fe80d50b1e)) (q (w 0xb1c18682dd00ee 0x1a74170836105ee 0x1344161853d05a6 0x1040328285010a) (w 0x8414b82950062 0xb12018c12d003e 0x332028c2950c12 0x18242a8802506aa))))) (q (q (q (q (w 0x332032c54b01d6 0x19206ac015003e 0x14437a82e705f2 0x1960fe848a80a3) (w 0x1e141c281fb07d5 0x1acc2c9858f032a 0xc417382f704aa 0x1302078c01b0042)) (q (w 0xccc28084e50b46 0x28c20685690b0e 0x1e1c1b2412d827e 0x35406981010466) (w 0x7c07884d7025a 0x1dc1428297002a 0x1344045805105ba 0x184c17382f90dea))) (q (q (w 0x16842c640f18062 0x3c4338803105ce 0xbc07684a681e3 0xbf426b819f058a) (w 0xaf2076c295057e 0x157a096c2130dd6 0xee4162802f0c1e 0x84c17e84d7025a)) (q (w 0xb8c0cf80ed08d2 0x1344045805100ee 0xbf426b80310c26 0x13d41ea80f1052a) (w 0x18fc10c40318062 0x97c0cf864d00a3 0x3c632c84e881db 0x10fc07885bd01d9)))) (q (q (q (w 0x37426b851507b2 0xbc020804d0032 0xa5436984f5052a 0x18ac2a840ed866e) (w 0x152c234826f04ea 0x142076c0ed01d6 0x140c38a85bd033e 0x36428a843f07b2)) (q (w 0x7405884d70a96 0xcfc04f8225002e 0x13d414a82e301da 0x1dc30984f507aa) (w 0x146018831109a2 0x4fa076c1010601 0x36404f80ed026e 0xacc09b40f18566))) (q (q (w 0xfac1bd81be8203 0x17b426b82c70426 0x8fc10f412d844a 0xcbc24584e5036a) (w 0x84c1f5859b06d2 0x40409680ed0146 0x139a096c0f10816 0xda424581b5043e)) (q (w 0x84c1f58233013e 0x3ac2a5801101da 0xbdc17c82dd025a 0xb9c12a82690202) (w 0x4b635986f505da 0x163c09fc7e509ad 0xfac00e845d06f6 0x152c06a80ed0426)))))) (q (q (q (q (q (w 0x104c2cc80f101d6 0xbdc096846508c2 0x9a402082f90d66 0xbb4173825704aa) (w 0xdec09f412d8dea 0x84c1f5822508ba 0x3ac2a580d501da 0x10e42cc840101e2)) (q (w 0x1bd4359812d086e 0xbb417b82f904ae 0x3c6173825504d2 0x8cc21f850f0499) (w 0x1e84015817b0a2a 0x6bc0828115073e 0x2740c3867f09ae 0xda41c085930a42))) (q (q (w 0x84c1f585a10016 0x9a407885510202 0x95412b82f905ee 0x14435982e705da) (w 0xc4404584d100ee 0xae047800b8062 0xac17083110ae1 0xe641ad86ca8063)) (q (w 0x67c29284c880a3 0x96437582090aa2 0x16cc1cb83b50552 0x135c2c68019052e) (w 0x134017805105c2 0xc4188800b00ee 0xac18886730056 0x168430e869e8063)))) (q (q (q (w 0xc44018800b0932 0xc4433a802b061a 0x43c2cf40318056 0xd7c1cb85e1024a) (w 0x1ccc0a180190706 0xb942ec85b10526 0xac188800b0062 0x146368869e8063)) (q (w 0xc4400582fd0c05 0xc401582e506c2 0x14c26c408f852a 0x4aa078c3d709ba) (w 0x3c2080c1c90dae 0x7c07681010a96 0x168402082c5050a 0xb7403b80890b1a))) (q (q (w 0xc41b084d10016 0xc4424c82f505f2 0x3c6047802b061a 0x40607580d50a95) (w 0x2c1b080f100a1 0x1df2028c0310056 0x135426b81a10232 0xeec11840f1893e)) (q (w 0x12c401082790cda 0x8a208cc53b058a 0x1b5c28784670776 0x464017804d0032) (w 0x46400b83548233 0xc3403b857101e2 0xc4402882e109a2 0x13f2078c00b0056))))) (q (q (q (q (w 0x143c352408f811e 0x14c14282fd09ae 0x46414282be8233 0xb7404784e700a6) (w 0x134402880f105c2 0x1dc01583110062 0x543de82588063 0x14f402082bf051a)) (q (w 0xc40758551011f 0xb84188800b0112 0x13d2015c02b00a2 0x1a9a018c02b010e) (w 0x15ec0c985fb0246 0xa543694051809e 0x164a08cc2e701e3 0x46412a82570c92))) (q (q (w 0x184c11280e500a2 0xac043804f041e 0x7f41b783be80a3 0x1d2c1d18442824b) (w 0x8fc07a837306f6 0x139c0cf85f28257 0x4ac1b480bf0412 0x135c1628541024a)) (q (w 0xbdc0438613058e 0x14f417180510102 0x13f205fc02b0d36 0x1d2c21f8565065a) (w 0xa1407a823f0b36 0x184c26b82dd017e 0xac040869b010e 0xf5429e82e300a2)))) (q (q (q (w 0xbb422e40318062 0xc438782970c8a 0xc601582d1010e 0x14140cf814908f9) (w 0xbb42de823f0df2 0x2dc3b1801f003a 0x1a6c07a8031013e 0x184c02884d70102)) (q (w 0x462018c02b010e 0xc42d082e7016e 0xac025802b010e 0xe3c23986568063) (w 0x39414280eb0f62 0x67c02585ed0582 0x21c30984e70292 0x121c282805109ae))) (q (q (w 0x1604018c02b0062 0x96430f863480a3 0xf5c1ed82e10a06 0x1414184843f092e) (w 0x13d414b828d0042 0x137c259820b00a2 0x14614280310056 0xc405fc58109e9)) (q (w 0x14601580510106 0x17dc0188311017d 0x352028c02b00a2 0xb4c02285c705f2) (w 0xb0c178862101ea 0xc40468311058a 0xac025805101d6 0x1140418740808b)))))))) (q (q (q (q (q (q (q (w 0xae01884df0056 0x342018c2eb0085 0x32a016c02d0c72 0xac3d2404580de) (w 0x23632880518c22 0x17c208cc23508f9 0xa640b7412585c6 0x4ae1ad86010b56)) (q (w 0x5ba096c0870b91 0xd6c2d58601052e 0x50e3c0858e827f 0x53632782990cf1) (w 0x59e02885110add 0x5ee02885e90bd5 0x1ea0cec3570bc5 0x1aa40a7407980f2))) (q (q (w 0x6be1ed84de80f7 0x9c207ec0fd0989 0x3620dfc35105ea 0xe042ef41c98ad6) (w 0x8cc3bd87aa83f3 0x9640cd863683f7 0x8661708314841f 0x6c20cdc19b041e)) (q (w 0x6c638e819f0946 0x3be1ad860101dd 0x4e4074805f0361 0x157408a81f9026a) (w 0x17f209ac35b0b66 0x3a40e3854b047e 0xddc20a83bf06f6 0xaa407781350222)))) (q (q (q (w 0x12fc1c984d70736 0x5740ab815f0a6a 0x15742d980130522 0x3be1ad819b054a) (w 0xde06e803701b1 0x9da06ec53d0d0d 0xb1415e83130082 0x4e61918050826b)) (q (w 0x57c2de835b0eb9 0x30e0af80c28337 0x1aa0d8c17d0a5d 0x100c126824b0262) (w 0x1cd426b406b888e 0x7e605785d0838f 0x152a051c0d70145 0xc437a420f81ae))) (q (q (w 0x8a6349847a8063 0x2dc342802b0681 0x1ec4240422d852a 0xb04163819f047e) (w 0xa541ec85030b7a 0x152c00b801d09ea 0xacc09b822d0162 0x8d6172822509ae)) (q (w 0x1a74304853d0a15 0x3ac2a584690aa2 0x17c0b5816084ab 0x9413a80230d76) (w 0x10429e80dd057e 0x115c27340dd852a 0x143c15981370f62 0x11742e2852e82c3))))) (q (q (q (q (w 0x374078804d02c2 0xd0c00582b3026e 0xcfc1a082e304aa 0xd5c129822d052a) (w 0xcfc1a082e304a6 0xd0c0ba400b852a 0x134c26b8295067e 0x9642c9823f055a)) (q (w 0x4dc005866108d2 0xb8c12a83cd0566 0x8b414a833f0682 0x5c14a85128017) (w 0xe2c27540dd8016 0x8d429585e282c3 0x1dc4064416b8016 0x21408184f10db6))) (q (q (w 0x12241ae864504e2 0x5c00e816b04b2 0x2c42f180dd052a 0x326116800b046a) (w 0x87c219843f07c9 0xd0c2a5809f02c2 0x163c26b85bd047e 0xbfc1e081b5003a)) (q (w 0x32416082a704b2 0x178c06e8295002e 0x8b415981370162 0x1342005c00b046a) (w 0x1c12064c4a70606 0x5c00e800b0b1e 0x13a40cf86ae81bb 0xf4c27a85c102ca)))) (q (q (q (w 0x5c04f829507aa 0x152c06e84d70016 0x59c19f40dd816e 0xf540b284f50207) (w 0x67c00582950b5e 0x13bc017804d09ae 0x374078823f01ba 0x3c602686d281bb)) (q (w 0x58606e80b1052a 0xcec129825d0269 0xac28d4135852a 0x2c27b800b026a) (w 0x40c394800a826b 0x3740588161026a 0xe2c26b40dd852a 0x182411782330f3e))) (q (q (w 0xd0c11686d30032 0x2c174816708d6 0x37405d8295067e 0xa5406e80bb01e2) (w 0xcfc0b3869e8017 0x3760058295079a 0x374078c00b017d 0x2e00586e481bb)) (q (w 0x5c00585c101e1 0x13d2005c29501ba 0xb9419e40dd87b2 0x2d4055823e81e3) (w 0x4c40b186828157 0x4c61ad858a8207 0x27610b86530139 0x1b2209ac15d0f25)))))) (q (q (q (q (q (w 0x1be42e6415d83ae 0xa443b841618436 0xc5c2f4831882c7 0x65409e879c82cb) (w 0x18f42a5416b8326 0x137c042864e82eb 0x12fc1e983d70a06 0x1a74326800b0162)) (q (w 0x9120bac1750a96 0x9407680d100de 0x16c137833503af 0xc8412c800900ba) (w 0x9400d828f0f36 0x15442a5869d01d6 0x5d62a581750162 0x20c3df83a90b51))) (q (q (w 0x177413f805c842f 0xd3c326835d0b3a 0x3c4286843b069a 0xf401284df07ae) (w 0x3ac10b8621098a 0x20c070421782ea 0x3ac10b80f501ee 0x3860ba80b702ea)) (q (w 0x3d4041875b01ed 0x7c20bac74d01d6 0xf7c26841f1833e 0x85e15a84530b0e) (w 0x3bc175825705a9 0xb1c10b8505045b 0x13b407084fd09ce 0x214137826704b6)))) (q (q (q (w 0x8d616e81750d3a 0x21411a83230629 0x1a7211ac1750d3a 0xf5c09842558646) (w 0x99c11a84df0622 0x8b418a413184de 0x95413782670262 0x172a098c17501c2)) (q (w 0x51c06f83ff034a 0x88426887b103d6 0x16e2116c237043e 0xc5403b822d0656) (w 0xb7420984030922 0xad410b845908a6 0x8dc12a81310a0a 0x38427e84e7058e))) (q (q (w 0x137c12d817509da 0x5d412a4131846a 0x8b61708312842f 0x1d44385423587ae) (w 0x141202bc30f00ae 0x62c143812906e2 0xaa404f801d0666 0x2404882d5019a)) (q (w 0xfc02b805b000e 0x94276869d01d6 0x3ca0c5c5510a96 0x15a421f855503d6) (w 0x19ec2068515033e 0x51c0d283fa84bf 0x6e428285f307ea 0x742de81eb036e))))) (q (q (q (q (w 0x35406f80f30442 0x2442098403019a 0x15c0c5805b08ca 0x2a412f84d7007e) (w 0xc4346823709a2 0x13f416380eb0932 0x18ec26f84ed01c2 0x15442a580250d3a)) (q (w 0xb7418b807709ce 0x4c40ba82170626 0x85c31d84df046a 0xc60ba869d0262) (w 0x14f418e80850dc9 0x1a74168832100a2 0xf4c01881750aa2 0xb4419080510a06))) (q (q (w 0x5d4018869d0aa2 0x15e02384d68063 0x3b4122801700c1 0x6ba06ac0250022) (w 0x5c0eb40df810a 0x3b6012806300ba 0x182413380df062d 0x3b400483230a06)) (q (w 0xc42a8869d0a96 0x35206fc17501d6 0x4a40488195035a 0x74133863b062e) (w 0x37c03081d70bda 0x38407680070012 0x152c012869d0646 0x5d407580310aa2)))) (q (q (q (w 0xbfc04b86e081ab 0x18ac12c81bf000e 0x35431280c70052 0xc8c2a8854b01c2) (w 0x5d407580310d3a 0x7741398420812f 0x137c042863b0426 0x14402180c787ae)) (q (w 0x8b206ac09701c2 0x5e415840df860a 0x77c04c80df04b2 0x240b8811503ca) (w 0x17403085bd000e 0x4040088017003a 0x38401880eb019a 0x15442a58025012e))) (q (q (w 0x4606380d502ea 0xc4075809101d9 0x152c00880d50aa2 0x4f404d409182ea) (w 0x18204cc00700c6 0x45412281770956 0xc5c13082590132 0x25c01880eb0122)) (q (w 0x1bc06a8551004a 0x5d42a5801100e2 0x9640b9876a8123 0x1840038009022a) (w 0x244204801700ba 0x354008806f00e2 0x3ac2a58551004a 0x46191803102ea))))))) (q (q (q (q (q (q (w 0x1a72018c1770741 0x1d52008c1750022 0x1934004859d0036 0x3ac05980f1079a) (w 0x442a8854b0d3a 0x137c0cd868c8013 0x442a580af07f2 0xfdc130850280c3)) (q (w 0x504190825907b6 0x137c07580630562 0x1c111807103f2 0x10241218241022a) (w 0x2401186090086 0x442a58025015e 0x1142031c5510d3a 0xe8403182c7033e))) (q (q (w 0x135c030850509fa 0x90c276802f01f2 0x8c30480430812 0x154401280af0012) (w 0x32a011c54b0022 0x1342031c06f0482 0x13b414384290076 0xb1c2d680710a7a)) (q (w 0x169402e8197027a 0x6426b8115000e 0x13f40a2815502b2 0x18c03085050012) (w 0x152c0578551004a 0x1be07580110d3a 0x4f429e80710b59 0x1c02e805b0536)))) (q (q (q (w 0x23c12e8258800f 0x32c016804300e2 0x1c08a824301a2 0x18c03780230036) (w 0x24057802500c2 0x152c34e801101d6 0x90c31340078aa2 0x7d2004c54b0022)) (q (w 0x154412a83a9010a 0x2bc0318115000e 0x3ac008869d0a96 0x152c2a880250012) (w 0x3ac0b080f6800f 0x1882004c011000e 0x242d380238d36 0x135a003c011000e))) (q (q (w 0x90c0a74009823e 0x149c27e401180f6 0x1b22021c6af005b 0x84c0ed405b82d6) (w 0x48c0ae805a80bb 0x18603b80e280b7 0x132c079820903c1 0x18428f840d0ad2)) (q (w 0x452030c0a9046e 0xd6c14b8187096a 0x98c026814280c7 0x1ee01f820280df) (w 0x112047c05b09ad 0x74012808b03b2 0x64c2c7805b061e 0x1082022c0470246))))) (q (q (q (q (w 0x44c24640478246 0x246319824a80b7 0x25e29e858904b1 0x616f800108b5) (w 0x73c0d181a50295 0x10fc07986570e96 0x72420685150ad2 0x2a411b84cb0a3e)) (q (w 0x195c03381028133 0x10fc07982210caa 0x8dc20685150ad2 0x47408a40678152) (w 0x26e10082050382 0xb42538237096d 0x72a059c4e709da 0x65c28b802f0bea))) (q (q (w 0x11c03b87090406 0xd8422540478246 0x1f0c1f24047808e 0x13b427e823700c2) (w 0x7bc26f406189ce 0x18427384fd005a 0x27c05e80a280c3 0x454106809a8147)) (q (w 0x135c01781530f1e 0x1dc03385490a9a 0xe1c1e980b30132 0x140c27381e901ae) (w 0x26627e84ed00c2 0x87407981a500d9 0x103410481470ad2 0x147c26581c900a6)))) (q (q (q (w 0x2029c23703d2 0x118c01c83df00d2 0x1dc03384450a9a 0x8dc198834500a6) (w 0x13f4276830703d2 0x141438280dd0e7a 0x139c281802d0132 0x603086e500c2)) (q (w 0xe041f4805b0395 0x11e03d80468073 0x6d41e2809f0891 0x14e14183bd067a) (w 0x1f84132825b0939 0x16a42ed828500ee 0x16e17280d70682 0xe60918039008d))) (q (q (w 0xe941d383fd0e85 0xfbc1bd83c70792 0x14141b087b10896 0x110424884ed0072) (w 0x8dc1f284430b32 0x534282403989ce 0x153c03b809f0986 0x67c3c680db0142)) (q (w 0x14b401c84d708aa 0x8dc1f2843f0a2a 0x13b4273800101ae 0x8e201cc7050e52) (w 0xb2420c834b03a2 0x135a023c2ef0596 0x16fc0cb85f90f2e 0x16642dc83ef008e)))))) (q (q (q (q (q (w 0x110422184330922 0x1ec411b83e5087e 0x139c194812b0a0a 0x58c367404789da) (w 0x173c09a85e306ae 0x63a030c2e50876 0x129c03581fd007e 0x65c0d381a30b76)) (q (w 0xd0c1f78457092a 0x15b40f38053078a 0x7a4030835d0f62 0x139c11b851d05ca) (w 0x16c3b3874a807f 0x8dc01f84d708aa 0x11c27684e701ae 0xe4023850301ba))) (q (q (w 0x100c3e640398002 0x177424a81eb0bb6 0xf141e183ef0122 0x165424e83690796) (w 0x6ca01fc23705ca 0x11e31483490762 0x14e028831b03e5 0xa0414482a70671)) (q (w 0x68401a877680b7 0x131c02940618456 0x19e08e84d680a7 0x135a034c18d09ad) (w 0x48c26b406b82b2 0x1ee0c484d680db 0x135a026c04d09ad 0x6ac26b404f809e)))) (q (q (q (w 0x26e0a884d68133 0x12ea050c53909ad 0x1bbc26b40b382fa 0x31e37984d6817b) (w 0x135a065c41109ad 0x5f42ff40cd8896 0x35e17e84d681ab 0x135a06ec7b309ad)) (q (w 0x1c1c26b40df8836 0x38e39084d681c3 0x135a076c5c309ad 0x9f426b40f38ef6) (w 0x4060ad84d681f3 0x135a081c6a109ad 0x5f40d641138ac2 0x47e18f84d6823b))) (q (q (w 0x135a091c27b09ad 0xaec26b4129844a 0x4d60be82fa8263 0x135a09ec45f09ad) (w 0x123426b40cf819e 0x50e0be84848283 0x135a02ac05509ad 0x5f410a40498092)) (q (w 0x52e2bf84d6828f 0x135a09dc13b09ad 0x17ec26b414d861e 0x54620f84d6829f) (w 0x135a0a9c5b509ad 0x7ec26b40118022 0x17602e84d682ab 0x135a0acc16b09ad))))) (q (q (q (q (w 0x164426b415b8352 0x1be03784d682bb 0x13d2022c04509ad 0xebc0234161800e) (w 0x58e1ee8160808f 0x1d041ad814301dd 0x3b61ad80ec8287 0xf5c0a1868d07ae)) (q (w 0x4320a1c1e90d1a 0x232086c39d047a 0x14da0b5c26305e2 0x146046805104ae) (w 0xd41668389056d 0x1d020b8c7790972 0xb421e405180a2 0x4e404684b300b6))) (q (q (w 0x10f202dc4e707ae 0x194425985db013e 0x1434172803f0646 0x1a34268805b0002) (w 0x1ec42c084f500aa 0x50c27383d703d2 0x40f885048003 0x60b184e70286)) (q (w 0x11c261403f89be 0x1560a78130808f 0xc54303852907d5 0x84c0428323040a) (w 0x1e4259405b8e4e 0xa7c1a2844f0c5a 0x115c16782090426 0x129c11b821d0902)))) (q (w 0x139c27e87b1005a 0x1540cb814d09a2 0x3741ae800b0b56 0x42203cc03f0e0a) (w 0x5442ab812300b6 0x13c043855301ce 0xb7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1523767),(1,2312459644814519774913872125100079),(2,15975096566455256473614),(3,1761313),(4,127006881947694),(5,1794255),(8,6899838974626769027118),(17,87421711745057),(20,114363102503057),(21,14161666199),(22,119859249930267),(24,15906717885),(25,102816686727334),(27,122414291183444772564230166),(28,927843790100889631),(31,1523894),(33,65893319623531479087448095),(34,4685766519349013404740321694326830),(35,85769625231419),(36,12550660142),(38,13892706350),(39,113810124955694),(40,127007485845559),(41,8523377664983972298867),(42,932345740260671534),(43,113809185431598),(45,69521167660140262382100526),(46,1040432129908088878),(48,1360143717616705553),(49,581901641973955774306785230962),(50,68312352552513622515048562),(51,100616656707630),(52,96768433111086),(53,12550758446),(54,127005875298350),(55,1040449725315604526),(58,534854176828936409132123234440),(60,8486434621294444396576),(61,94019452526638),(63,711618774742548512),(70,127008023109836),(71,1040432129304018990),(72,522476934429868064),(75,7933054828629254611086),(76,97318121644078),(77,11611234350),(78,7527032778381721763976),(80,93469830922286),(81,544759510605735849569378623515),(82,119857236893723),(85,10671579197),(89,69520134538887692943245359),(94,96768433020974),(95,1753270),(96,97318390079534),(97,15772434619),(99,101716235460654),(100,5829819678627062874138),(101,932332544376094766),(102,1044962122311065646),(103,113810863341614),(106,8486331036855090610223),(107,113813011087406),(110,15772278830),(111,87971601793070),(112,968374535870169134),(113,1058472370632253486),(118,129208119345198),(119,1058472920454709362),(120,990912328974418034),(121,103366643654702),(122,10470228001),(123,10470162465),(124,127008760995886),(126,968374535870193809),(128,1058449279075696686),(129,1058448728715903022),(134,111225123467178358839083056),(137,932333094467485742),(140,2176931996571732779034),(141,13355929156955920621615),(142,12148154415),(143,120409074057262),(146,124259512524914),(147,11409670193),(148,963884131992952878),(149,1058472920723415154),(150,986406528176349298),(153,130872972157180921396854798),(154,1360166257605074982),(155,102816619053134),(156,127008023109785),(157,1049437680767713326),(158,1058472919918108718),(159,1058472919918108786),(160,1058440481707704366),(163,8634058124474198646826),(165,87421510402094),(166,98967925956654),(167,113811266052142),(168,87421711728686),(169,91269868142638),(170,12549857326),(172,833264898251276334),(173,797232252403957793),(174,1040443126634889262),(176,704545),(178,981902929555538035),(179,1040453024387555530),(180,1884247),(181,127008023109774),(183,1058470170803470504),(184,111233499189733038693408785),(189,8523377664983972364403),(191,166029410254886),(192,12550627421),(200,9002857884217955819673),(204,102816485294234),(205,129208119943282),(206,986404880721215644),(216,1035928531555762223),(221,128105655492774),(224,100617462112370),(225,102816485367922),(226,102816619585650),(227,1040432681274720302),(228,18136064199188913963876374),(230,842273745968218226),(241,14832607381),(246,2914833288017047978015),(252,842273747042017394),(259,247724369865023502),(263,10469253151),(268,972895731307430002),(275,8338910223695779127410),(276,8043600157041653940255),(278,972895731307823218),(285,27448025128),(287,12483526717),(290,103916332548273),(292,175925887434799),(296,3874275668825586860071),(336,1884374),(337,1040449725315760273),(343,355814610286411807),(348,270241818984366112),(363,14027440272),(368,118211795902578),(369,120410819158130),(370,120410953375858),(377,8486484176836486152307),(389,9731956782),(398,968391028141899890),(425,14832844956),(429,129208120270962),(431,15436898419),(432,15705333875),(442,118208238706841),(443,16443154546),(444,1040455773099507878),(453,481935741690437664),(456,13355924644558925160495),(458,129207784415402),(468,1491059),(473,11812429870),(475,134705409581170),(477,124808731189362),(478,134155586912370),(480,134154512908402),(481,16443416690),(485,73753035258635561605455986),(487,1017928977057505394),(488,842268247806033966),(502,208923651825756),(504,11843219540481889509390),(505,3984911084076289835034),(513,3547451),(514,3948017612972844769340),(516,8117414156033902870561),(521,3547423),(524,4317051569790144544820),(526,128105386918038),(528,837770147146154099),(529,252227420206399502),(531,3481903),(534,70730204155700338405670938),(536,3383607),(537,3383611),(550,115461003321458),(554,113260301246479),(555,486439341250707488),(563,2213825479221526577166),(565,129208053096635),(566,109412682432649),(569,2974017),(570,3416427),(571,32644945066126123295170586),(576,486432744248049696),(584,3416445),(585,824251650273296430),(589,124259244089458),(590,986407080079966322),(598,9003029041347177382002),(599,126456052252696),(606,202317387923503),(607,8154429267762761384050),(612,126456052301854),(621,15436791990),(624,10671480878),(625,128658296979562),(633,119861130215514),(637,7859141725703172726934),(643,8671010163818981802098),(644,927820695256653856),(649,113813011112078),(650,3383583),(651,12148154512),(652,1058470167917543566),(656,13960339627),(657,1058459725644046478),(662,3383599),(664,2213825487468602114080),(665,11585361481450796834863),(670,116562259992721),(672,1035945575932575886),(673,1017933926738862194),(674,175925618925600),(675,14206428078128464511811598),(677,10604478497),(678,10551947470165694996494),(680,10604380193),(681,968374535870169230),(684,127005875372078),(685,15771983918),(686,15772434587),(687,14508844000472858901004302),(689,2213825487468333629454),(691,124257364779122),(697,846779546565165170),(698,842274297670320242),(699,100617260572822),(700,113810192195741),(702,12617998514),(704,1491031),(705,115461271756914),(706,3383631),(710,13960339654),(715,1067403693181501472),(716,3481969),(717,14631010397),(720,14295900304),(724,986406526230118514),(725,124257096343666),(731,11812519982),(733,1035946125889749142),(735,202317320814640),(740,986406526565662834),(744,842273747041992818),(745,119311374598343),(746,103366643867762),(749,120410617782426),(751,1058473471284396146),(754,126037084249175721389563930),(755,986391685037965471),(758,13960339611),(766,486445938387574816),(768,127008761110697),(770,1044953323332116595),(773,129205167079583),(774,129206643695786),(779,1441182120482701337),(780,486438792501616669),(781,468418345671458848),(784,10201727009),(794,127008761372873),(799,175925014822941),(801,129207382007995),(803,990912328102273183),(807,127008023060630),(808,14564384972),(811,175925820260384),(821,1945599024791339022),(832,1288112508703596558),(837,1058460275534569670),(842,824246703410585742),(845,10671595665),(846,10604445729),(847,15436529779),(853,103916399558813),(857,119861331804371),(859,10551947455322220896270),(860,1040448076048335047),(863,103915862761628),(871,15906611372),(872,1040455773166624934),(877,995409330659524750),(882,1884342),(886,986391134678106271),(891,842268248410013742),(896,127008760971369),(897,7969961829223346978968),(898,1884275),(909,824246703410593945),(910,13825605713),(911,1053967119656853683),(915,118209782366361),(916,1753203),(917,6899906535768945041562),(923,12416639148),(926,119860592730187),(933,175925887361056),(935,197919140020263),(939,252227419736555537),(945,126458200187035),(953,11585037196439035723823),(961,96768164479022),(966,10551893420373096783894),(970,100615380738087),(971,202317320814639),(981,1278013),(982,118209782218911),(984,1917037),(986,1058472370632253585),(987,120410080870557),(989,56825306493165181198278796),(992,932333094467453073),(995,544757697290793402271590973580),(996,202317388120111),(999,1040432130646196270),(1000,14020579458185006104636),(1001,126039150752886889338339354),(1004,126458468417626),(1007,100615985537177),(1009,842273747042107549),(1010,202325843836975),(1012,93469629595694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x4241e183510f8d 0xac04081fd0782 0x32c122814d0fd2 0x1540108015051a) (w 0x16c2a0876301be 0x2c06e835d0b56 0x1c1403c804f007e 0xd843688728802b)) (q (w 0x5409e803e80ab 0x5401f806d00aa 0x16e03f84e480ab 0x28c069823f0391) (w 0xedc1e58093012a 0x4ec07c84d10db6 0x70408a814d048a 0x4c0458213038e))) (q (q (w 0xac0a2809b0252 0x1f3c3c1815d00ee 0x1bc27a805b011e 0x5401f806d0016) (w 0x34a02ac04d00aa 0x1b6c0848073048a 0x4c02c85a10a2e 0x1e0c0ae81130a42)) (q (w 0x13c02e81530fd2 0x5401f806d00aa 0x5400380e2802b 0x1563b180de809f) (w 0x15202cc3d502c1 0x53a02ac00701d6 0x1642d5811502b6 0xd742a880570926)))) (q (q (q (w 0x5426f804f00aa 0x1142a5404f8002 0x137c00380eb0aa2 0x54c08940458002) (w 0x13c036804509c2 0x400a80eb09be 0x21c005817a802b 0x3d404087c0808b)) (q (w 0x3ac2bc80eb01ee 0x1561bd83ca809f 0x1543288219012d 0xb6c1e182e10c36) (w 0x144c1608259058e 0x15600a819f0ca2 0x8dc02a80410191 0x541508297005a))) (q (q (w 0x134438284e70016 0x324017852280ab 0x134427e802d0a9a 0x8dc32b843f0a2a) (w 0x139c0058015033e 0x34411f402d80aa 0x5ec03b84670466 0x59c1558107002e)) (q (w 0x234145868b0546 0x4e40298263005e 0x540cf83d509ea 0x4fc268800b005a) (w 0x1ed2016c03f005a 0xb2029c551000e 0x1804031405580b2 0x14c005805506b6))))) (q (q (q (q (w 0xb60168007007e 0x67c28281490085 0xb400584e7002a 0x74c086404389a2) (w 0xb0c01486b880a7 0x16402140298a7a 0x16e0b4816080ab 0xef400f83690589)) (q (w 0x1c41f5802b0f76 0xa41e1832509f6 0x15440758041004a 0xfc021869d0426) (w 0x7541368418804b 0x1f9412483ef0f2e 0xfcc23b8345053a 0x10fc21b8599073a))) (q (q (w 0x5241108433091e 0x13f405480250466 0x141402a805b0016 0x83c016801509ce) (w 0x1d2a012c4d10086 0x6d410f8433087e 0x154c0d8809f0156 0x139c012804b010e)) (q (w 0xa61508015007e 0xa41ea804509e9 0xfc09f803f004a 0x9b4128402b8052) (w 0x12042fe8347068a 0x52411b853108ae 0x1ec428284fd033e 0xa41b1800b09ce)))) (q (q (q (w 0x137a00ac0150056 0x9400a8001009e 0x5401c84d0802b 0x2dc0a54025807e) (w 0x108403682f3010e 0xfc3948015010e 0x45c2104029804a 0xb6099866a8057)) (q (w 0xbc11b802b0ac5 0x21c27380b70aa6 0xb2015c00109be 0x13b438e84a7006a) (w 0x11c27e402d833e 0x59412d802c806b 0x21c015803501fa 0x426f801509ce))) (q (q (w 0x1ca4014819f004a 0xae270808e8053 0x165a016c2e50b75 0x742cd8397024e) (w 0x13840708151003e 0x21c016401d810e 0xd601e8518805b 0xd6c09580650a0d)) (q (w 0x130c07e85088073 0x14143d8873d0c32 0xa8401684fd003a 0x137c012801509ce) (w 0x6c200ec0290002 0x154c04f821f036a 0x10cc03084a7007a 0x8dc32b843f0a5a)))))) (q (q (q (q (q (w 0x9400a84ed09ce 0x67c281800109be 0xf6427a8087003a 0x426f80250a06) (w 0x195c239838c803b 0x1f3c0cb81450f62 0x13842db850506b2 0xac043850706f2)) (q (w 0x9400a84e700da 0x74014800109be 0x130c05281188057 0x14140a4814701fa) (w 0x67c043812d01de 0xc3ca8530805b 0x4ac2828149046e 0x4d201fc36309be))) (q (q (w 0x177a01ac4ed006a 0x14b401a8117083a 0x67c1ad8657087e 0x195c2398390806b) (w 0x13f401a8505033e 0x13b42738029007e 0x9400084df002a 0xd6015819f003a)) (q (w 0x45c219853303fd 0xc298843f0412 0x8dc0a4819f0e96 0xb401a80390a0a) (w 0x139c00e83630056 0x4012802909be 0x5c34a4003802a 0x9602c8002803b)))) (q (q (q (w 0x1a6c07a801d0e35 0x16c001401d81d6 0xae2a880028053 0x26408a81410e3d) (w 0x15640e3837902b6 0xa4003801500da 0x137c34e82130056 0x1022016c0010006)) (q (w 0xa4427d839506a2 0xe42ae802702ae 0x4842d5811502de 0x54283812b06b6) (w 0x94109800701d6 0xac014869d0a96 0x96000800309be 0x11e420182370ee5))) (q (q (w 0x139c28283590236 0x1c0ff8379036a 0xe740168213002a 0x1a7401480250a0a) (w 0x9e001800109be 0xc9c1a183ed07d5 0x2c43db833f06fe 0xe441c784fd050a)) (q (w 0x5fc21284750922 0x5241ce8027022e 0x13b427380250a0a 0x152c0168213002a) (w 0x426f869d0052 0x1f7c31040158006 0x426f801d01ee 0x86c000c003002a))))) (q (q (q (q (w 0x5623580008007 0x200ec1c30001 0x57c00040258482 0xa605d8000804f) (w 0x2015c0b90001 0x2bc000402d816a 0xe60568000806b 0x201fc22f0001)) (q (w 0xc0de40418462 0x1160e280008087 0x2023c06b0001 0xf3c000404b8486) (w 0x1562be8000809f 0x202ec6430001 0x159c00040618166 0x19637b800080c7))) (q (q (w 0x2035c72b0001 0x15d4000406f8ae6 0x1ce2c1800080e3 0x203cc3d10001) (w 0x1754000408b81e6 0x24e2e88000811f 0x204ac1010001 0x40c00040998c16)) (q (w 0x29632380008147 0x1fa054c6ab0001 0x1f8c00040038006 0x2ae09b800080ff) (w 0x2056c11f0001 0x73400040338066 0x2c60c08000815f 0x2059c5e70001)))) (q (q (q (w 0x6ec00040498092 0x2de1138000816b 0x205cc1990001 0x4400040bb8dda) (w 0x3260fc80008023 0x2065c1550001 0x30c00040d18336 0x28605081148003)) (q (w 0x9d404e406580ca 0x12c062849d022a 0x78c0ce865104b2 0x16a407885db0112) (w 0x49401482e5007e 0x1a7c00a835d0a86 0xca00ac4db008e 0x2b2033c21100ce))) (q (q (w 0x5600a8705008a 0xca03cc05700f1 0x26c03d8115041a 0xbc093407b80ce) (w 0x1104206824d0d6e 0x130c04f82330bca 0x156c051806f0192 0x2c4202406f808a)) (q (w 0xb7404d80cb0126 0x1414031804f022a 0x134427e806f06ba 0x1c140558067002a) (w 0xd400840158dca 0x19c38280150a96 0x8c07a40118dca 0x460248010802b))))))) (q (q (q (q (q (q (w 0x282011c0b900c9 0x13ca01ac07900ae 0x12fc158404f8006 0xedc1f585d30ca2) (w 0x3e40048381018e 0xfc02580a90742 0xc2c16b800f0036 0x440118041009a)) (q (w 0x9641dd86348013 0x1944008822d0626 0x98424d825880af 0x12fc158805706de) (w 0x5dc03480bf0022 0xb5c00482470d7e 0x134185801b001e 0x8c01f804101da))) (q (q (w 0x261d48011008e 0x22a011c0170141 0x5c0b5404b8096 0x1d40658228809b) (w 0x11b425683e107c6 0x134406b85a106de 0x33c014801f0bda 0x43c0258105009a)) (q (w 0x441d480350046 0x10b200fc0470012 0x2f404f80c10052 0x2400880ed0046) (w 0x261d4801f008e 0x2400fc58102c1 0x8e02784f48013 0xd600480470171)))) (q (q (q (w 0x8cc3e984410499 0xecc02a80b1032e 0x27c16e801d0052 0x3b4004803500e6) (w 0x64201ac0110752 0xd42a5869d004a 0xea4004801d06ee 0x25403586be8013)) (q (w 0x2d4066401d8146 0x19c034801d06c2 0x8340ac807b0126 0x24008806d0066) (w 0xcc1068159002e 0x124008800900da 0xa6401383968013 0xfc0bb86ce8023))) (q (q (w 0x17401480270022 0x84409080328023 0x13f41f8863e802f 0x130c008800908aa) (w 0xea4013801700fe 0xd7c000401189a2 0x108a008c0110003 0x760cf856300a6)) (q (w 0x11c4104823b0121 0x1d3c0978033078e 0xb2400e811704a2 0x120c25e87c90596) (w 0x67c3d88505000a 0xea4276803b06c6 0x1638280110012 0x1814042836d062d))))) (q (q (q (q (w 0x1a0409940118646 0x1426840258826 0xd040108040800b 0x163400c860c806b) (w 0x14131816b011a 0x61ea84f50002 0x45c0bd80770abd 0x106004800b0da2)) (q (w 0xe7408b87010f91 0x120c02084f9003a 0xf54004819f004a 0x13d200ec36107a6) (w 0xf5400e802f02d6 0x1c141d480050002 0x84c019400189a2 0x602c8000800b))) (q (q (w 0x422008c0110009 0xf400c801100d6 0x13d400b85530f5a 0x140c1d4800107aa) (w 0x6000802d07a6 0x46075871b0029 0x36c03b809f015d 0x405580090f1a)) (q (w 0x405580090076 0x23c0138394802b 0x32200ec00106b6 0x45c1238185028a) (w 0x1c40478111021e 0x96004800100c2 0x13b400482af09bd 0x1c2019c4d10d3a)))) (q (q (q (w 0x15140c18209022e 0x10fc0008009033e 0x5420784270a2a 0x1a7400080ab0076) (w 0xce26880090066 0x1b9401ec00101a1 0x166c01580f08083 0x1a6c3d5838b0686)) (q (w 0x16142cc8171094e 0x185c21f84430a5a 0x2425984df0a0a 0xcc0208001000e) (w 0x17a003c0bf09da 0xa9c088811d001a 0x4241ab824704a6 0x29407282e3018a))) (q (q (w 0x8400c8013006a 0xac05d80b302da 0x1c02280330012 0x1eac2f2400d8002) (w 0x93c22084c309fa 0x67c04f80390412 0x2404380af0402 0xfaa009c001008a)) (q (w 0xdac1bb844d0d66 0x1cdc00b8071022a 0x24c1ae816d016e 0x2dc047802d0132) (w 0x1c02280330026 0x42006c00d0002 0xcc00680f50072 0x81c2594007800e)))))) (q (q (q (q (q (w 0x2ac26f816b005e 0x67c26880010566 0x1a006c0070012 0x34011800b8016) (w 0x400382b30156 0x25c1708702801b 0xbc25485230ca2 0xf6c10582070eae)) (q (w 0xacc05584af0012 0xacc05584df0002 0x46004819f0002 0x44257807d09bd) (w 0x400382b30156 0x10a008c4d1001a 0x1d3c1be81f70216 0x29c217846f04da))) (q (q (w 0x36401b85bf0f92 0x110c28a84310b32 0xf6c1058617087e 0x240cf800100fa) (w 0x12bc3ec84df073a 0x1c15980ab09c6 0x136c00884c90002 0x400382b30156)) (q (w 0x2e34e800b001a 0x2c006c05109bd 0x400382b30156 0xacc05586e48017) (w 0x1e000800b000e 0x44408780c9048d 0x84c04780d5004e 0x402280070012)))) (q (q (q (w 0x13b2005c041003a 0x16040f684f50272 0x1b940038009033e 0x24a008c4d109be) (w 0x45c2a381450052 0x1c2bb800500ee 0x2ac004803b008a 0xc27a40138002)) (q (w 0x8cc054859b0fa2 0x1c9c04780250242 0x1140038213000a 0x109c20684910076) (w 0x240558015081e 0x2c00880010026 0x240a282b88017 0x133a004c233022e))) (q (q (w 0x2404980290006 0x14393808f099a 0x2c0008045000e 0x1600f80038022) (w 0xc002801700b5 0x152c054808e8013 0x2400080050006 0x404185c88007)) (q (w 0x1600180bf000e 0x2fc0018375000d 0xac4018803e8013 0x3a400d800f0032) (w 0x193c18e802d04b2 0xc00380010106 0xd4c07f82d7017e 0xf4003800901f6))))) (q (w 0xc00680050006 0xb405740058dca 0x400180050102 0xe) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h32 h48 h56 h59 h69 h96 h97 h124 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R Z1390 u95 95) u123 123),Z3337,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z544,(R u98 Z1841 98),Z3830,Z544⟩,⟨Z814,(R u98 Z2161 98),Z4128,Z814⟩,⟨(R (R Z1153 u31 31) u55 55),(R u124 Z2682 124),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1471 u31 31) u61 61),Z3521,(R u69 (R u65 Z239 65) 69)⟩,⟨Z621,(R u98 Z1932 98),Z3902,Z621⟩,⟨Z952,Z2258,Z952,Z952⟩,⟨(R u56 Z1192 56),(R (R (R Z2801 u114 114) u120 120) u126 126),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨(R u69 Z330 69),Z1532,Z3615,(R u69 Z330 69)⟩,⟨Z695,(R (R Z2008 u111 111) u119 119),Z3951,Z695⟩,⟨(R u82 Z1009 82),(R (R Z2328 u111 111) u125 125),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1265,(R (R Z2961 u123 123) u125 125),Z1265,Z1265⟩⟩,⟨⟨Z403,Z1780,Z3738,Z403⟩,⟨(R Z772 u111 111),Z2093,Z4044,(R Z772 u111 111)⟩,⟨(R Z1071 u81 81),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u82 Z1328 82),(R u128 (R u124 Z3109 124) 128),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨Z185,Z1394,Z3451,Z185⟩,⟨(R (R Z559 u67 67) u73 73),Z1880,Z3854,(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z829 u96 96) u112 112),(R u59 Z2186 59),Z4153,(R (R Z829 u96 96) u112 112)⟩,⟨Z1167,Z2710,Z1167,Z1167⟩⟩,⟨⟨(R u69 Z277 69),(R Z1494 u95 95),Z3542,(R u69 Z277 69)⟩,⟨Z634,(R u98 Z1943 98),Z3912,Z634⟩,⟨(R (R Z967 u67 67) u81 81),Z2276,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1211,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z1211,Z1211⟩⟩,⟨⟨(R u69 Z340 69),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3633,(R u69 Z340 69)⟩,⟨Z717,(R u56 Z2014 56),Z3964,Z717⟩,⟨Z1038,(R u62 Z2339 62),Z1038,Z1038⟩,⟨(R (R Z1285 u73 73) u81 81),(R u62 Z2972 62),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1796 u67 67) u97 97),Z3756,(R u1 Z421 1)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2114 u73 73) u97 97),Z4059,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1095 18),Z2623,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1341,(R u128 (R u124 Z3115 124) 128),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u124 Z1429 124),Z3465,(R u69 (R u65 Z225 65) 69)⟩,⟨Z593,(R u69 Z1888 69),Z3874,Z593⟩,⟨(R u82 Z907 82),Z2211,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2726 u55 55) u61 61),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z308,(R (R Z1499 u95 95) u125 125),Z3572,Z308⟩,⟨(R u69 Z653 69),Z1955,Z3930,(R u69 Z653 69)⟩,⟨(R u18 Z981 18),(R (R Z2300 u47 47) u61 61),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R Z1233 u96 96) u120 120),(R u59 Z2916 59),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R Z351 u67 67),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3680,(R Z351 u67 67)⟩,⟨Z721,Z2041,(R (R Z3972 u48 48) u112 112),Z721⟩,⟨(R u69 Z1052 69),(R (R Z2376 u112 112) u126 126),(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨(R u18 Z1297 18),(R (R Z3016 u114 114) u126 126),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z498,(R u98 Z1827 98),Z3800,Z498⟩,⟨(R u32 Z783 32),(R u34 Z2137 34),Z4111,(R u32 Z783 32)⟩,⟨(R u82 Z1113 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u59 Z1356 59),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R Z1441 u96 96),Z3495,(R u69 (R u65 Z232 65) 69)⟩,⟨Z614,(R u69 Z1898 69),Z3895,Z614⟩,⟨Z935,(R (R Z2222 u111 111) u123 123),Z935,Z935⟩,⟨(R u32 Z1184 32),(R (R Z2752 u119 119) u125 125),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨Z318,(R u62 Z1510 62),Z3595,Z318⟩,⟨Z660,(R (R Z1983 u47 47) u55 55),Z3944,Z660⟩,⟨(R u82 Z999 82),(R (R Z2323 u111 111) u125 125),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1247,Z2948,Z1247,Z1247⟩⟩,⟨⟨Z399,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3688,Z399⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2062 u112 112) u120 120),Z4034,(R (R Z747 u31 31) u47 47)⟩,⟨(R u69 Z1063 69),Z2488,(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨(R u82 Z1319 82),(R u63 (R u59 Z3035 59) 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z513,(R u98 Z1837 98),Z3809,Z513⟩,⟨(R u32 Z794 32),(R u98 Z2152 98),Z4119,(R u32 Z794 32)⟩,⟨(R u82 Z1121 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1370,Z3325,Z1370,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z1391 u123 123),Z3339,(R u1 Z100 1)⟩,⟨Z545,Z1850,Z3832,Z545⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z2163 98),(R (R Z4135 u48 48) u112 112),(R (R Z826 u96 96) u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u124 Z2693 124),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u69 Z244 69),Z1479,Z3536,(R u69 Z244 69)⟩,⟨Z622,(R u98 Z1936 98),Z3906,Z622⟩,⟨Z961,(R u124 Z2259 124),Z961,Z961⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z334,Z1534,Z3617,Z334⟩,⟨Z707,(R (R Z2009 u111 111) u119 119),(R (R Z3952 u48 48) u112 112),Z707⟩,⟨(R u82 Z1012 82),Z2329,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1268,(R (R Z2964 u123 123) u125 125),Z1268,Z1268⟩⟩,⟨⟨Z405,Z1789,Z3739,Z405⟩,⟨(R (R Z773 u95 95) u111 111),Z2096,Z4045,(R (R Z773 u95 95) u111 111)⟩,⟨(R u18 Z1077 18),Z2594,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u82 Z1331 82),(R u128 (R u124 Z3110 124) 128),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u32 Z1400 32),Z3460,(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z560 u67 67) u73 73),Z1881,Z3866,(R (R Z560 u67 67) u73 73)⟩,⟨(R u18 Z891 18),Z2198,Z4155,(R u18 Z891 18)⟩,⟨(R Z1176 u95 95),(R (R Z2721 u55 55) u61 61),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u69 Z281 69),(R (R Z1495 u95 95) u125 125),Z3543,(R u69 Z281 69)⟩,⟨(R u69 Z646 69),(R u98 Z1944 98),Z3918,(R u69 Z646 69)⟩,⟨(R (R Z969 u67 67) u81 81),Z2283,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z1214,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z1214,Z1214⟩⟩,⟨⟨(R u69 Z341 69),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3635,(R u69 Z341 69)⟩,⟨Z718,(R u56 Z2017 56),Z3969,Z718⟩,⟨(R (R Z1046 u5 5) u17 17),(R Z2351 u48 48),(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2989 u50 50) u60 60),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z423 1),Z1799,Z3763,(R u1 Z423 1)⟩,⟨Z777,(R (R Z2115 u73 73) u97 97),Z4060,Z777⟩,⟨(R u82 Z1103 82),Z2624,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u59 Z1345 59),(R u124 (R Z3121 u123 123) 124),(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u124 Z1430 124),Z3467,(R u69 (R u65 Z226 65) 69)⟩,⟨Z595,Z1892,Z3875,Z595⟩,⟨(R u82 Z910 82),(R (R Z2217 u111 111) u123 123),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2747 u119 119) u125 125),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z309,Z1500,Z3589,Z309⟩,⟨Z654,Z1958,(R (R Z3931 u48 48) u112 112),Z654⟩,⟨(R u18 Z985 18),(R (R Z2302 u47 47) u61 61),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u59 Z2928 59),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨Z377,(R u98 Z1735 98),Z3682,Z377⟩,⟨Z722,Z2044,Z3975,Z722⟩,⟨Z1053,(R (R Z2378 u112 112) u126 126),Z1053,Z1053⟩,⟨(R u18 Z1299 18),(R u63 (R u59 Z3029 59) 63),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1828 98),Z3801,(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z785 32),(R u98 Z2145 98),Z4114,(R u32 Z785 32)⟩,⟨(R u82 Z1115 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u59 Z1357 59),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u59 Z1357 59),(R u59 Z1357 59)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z1447,Z3496,(R u69 (R u65 Z233 65) 69)⟩,⟨Z616,(R Z1899 u97 97),Z3896,Z616⟩,⟨(R Z941 u17 17),(R u124 Z2252 124),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u32 Z1187 32),Z2753,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨Z320,(R u62 (R u32 Z1513 32) 62),Z3596,Z320⟩,⟨(R u69 Z664 69),(R (R Z1984 u47 47) u55 55),Z3945,(R u69 Z664 69)⟩,⟨(R u82 Z1000 82),(R Z2324 u111 111),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1259 u17 17),Z2958,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z400,Z1746,Z3706,Z400⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2063 u112 112) u120 120),Z4039,(R (R Z748 u31 31) u47 47)⟩,⟨Z1064,Z2525,Z1064,Z1064⟩,⟨(R u82 Z1322 82),(R u63 (R u59 Z3036 59) 63),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z517,(R u98 Z1838 98),Z3826,Z517⟩,⟨Z804,(R u98 Z2154 98),Z4121,Z804⟩,⟨Z1126,Z2647,Z1126,Z1126⟩,⟨Z1375,Z3327,Z1375,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z1392 u95 95) u123 123),Z3341,(R u1 Z102 1)⟩,⟨Z548,Z1852,Z3848,Z548⟩,⟨(R (R Z827 u96 96) u112 112),Z2166,(R (R Z4136 u48 48) u112 112),(R (R Z827 u96 96) u112 112)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2696 u114 114) u120 120),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u69 Z275 69),Z1481,Z3538,(R u69 Z275 69)⟩,⟨Z628,(R u98 Z1937 98),Z3908,Z628⟩,⟨(R (R Z964 u67 67) u81 81),(R u124 Z2265 124),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z335,(R (R Z1548 u96 96) u126 126),Z3618,Z335⟩,⟨Z713,(R (R Z2010 u111 111) u119 119),Z3955,Z713⟩,⟨Z1023,(R u62 Z2335 62),Z1023,Z1023⟩,⟨Z1274,Z2965,Z1274,Z1274⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1794 u67 67) u97 97),Z3741,(R u1 Z417 1)⟩,⟨(R (R Z774 u95 95) u111 111),Z2102,Z4055,(R (R Z774 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),(R u59 Z2603 59),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u82 Z1332 82),(R u124 Z3113 124),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u124 Z1424 124),Z3462,(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z562 u67 67) u73 73),(R u69 Z1882 69),Z3868,(R (R Z562 u67 67) u73 73)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2200,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2722 u55 55) u61 61),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1496 u95 95) u125 125),Z3553,(R u69 Z282 69)⟩,⟨Z647,(R u98 Z1948 98),Z3919,Z647⟩,⟨(R u18 Z972 18),(R (R Z2297 u47 47) u61 61),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2912,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u69 Z342 69),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3639,(R u69 Z342 69)⟩,⟨Z719,(R u56 Z2021 56),Z3970,Z719⟩,⟨(R (R Z1048 u5 5) u17 17),Z2362,(R (R Z1048 u5 5) u17 17),(R (R Z1048 u5 5) u17 17)⟩,⟨Z1288,(R u124 Z2994 124),Z1288,Z1288⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1811 34),Z3794,(R u1 Z426 1)⟩,⟨(R u32 Z780 32),(R (R Z2116 u73 73) u97 97),(R (R Z4105 u48 48) u112 112),(R u32 Z780 32)⟩,⟨(R u82 Z1107 82),Z2630,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u59 Z1350 59),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u124 Z1436 124),Z3488,(R u69 (R u65 Z227 65) 69)⟩,⟨Z598,(R u69 Z1893 69),Z3879,Z598⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2219 u111 111) u123 123),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z310,(R u32 Z1503 32),Z3591,Z310⟩,⟨(R u69 Z658 69),(R (R Z1979 u47 47) u55 55),Z3934,(R u69 Z658 69)⟩,⟨(R u82 Z997 82),Z2307,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1235,Z2946,Z1235,Z1235⟩⟩,⟨⟨Z396,(R u98 Z1736 98),Z3684,Z396⟩,⟨Z723,(R (R Z2058 u112 112) u120 120),Z3978,Z723⟩,⟨(R u69 Z1057 69),(R (R Z2379 u112 112) u126 126),(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨(R u18 Z1303 18),(R u63 (R u59 Z3030 59) 63),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1829 98),Z3803,(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z789 32),(R u98 Z2148 98),(R (R Z4115 u48 48) u112 112),(R u32 Z789 32)⟩,⟨(R u82 Z1119 82),(R Z2644 u123 123),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u59 Z1361 59),Z3317,(R u59 Z1361 59),(R u59 Z1361 59)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1469 u31 31) u61 61),Z3505,(R u69 (R u65 Z237 65) 69)⟩,⟨Z617,(R u34 Z1910 34),Z3897,Z617⟩,⟨Z948,Z2253,Z948,Z948⟩,⟨(R u32 Z1190 32),(R u62 (R u56 Z2755 56) 62),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u69 Z328 69),(R u62 (R u32 Z1515 32) 62),Z3613,(R u69 Z328 69)⟩,⟨(R Z667 u73 73),(R (R Z2005 u111 111) u119 119),Z3949,(R Z667 u73 73)⟩,⟨(R u82 Z1007 82),(R (R Z2325 u111 111) u125 125),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R Z1260 u17 17),(R (R Z2959 u123 123) u125 125),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z401,Z1777,Z3733,Z401⟩,⟨(R (R Z749 u31 31) u47 47),Z2064,Z4040,(R (R Z749 u31 31) u47 47)⟩,⟨(R u69 Z1065 69),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨(R u82 Z1323 82),(R u63 (R u59 Z3037 59) 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z518,(R u98 Z1839 98),Z3827,Z518⟩,⟨Z805,(R u98 Z2157 98),(R (R Z4124 u48 48) u112 112),Z805⟩,⟨Z1129,(R (R Z2671 u50 50) u60 60),Z1129,Z1129⟩,⟨Z1381,Z3328,Z1381,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z1393 u95 95) u123 123),Z3395,Z184⟩,⟨Z557,Z1866,Z3849,Z557⟩,⟨(R (R Z828 u96 96) u112 112),Z2170,(R (R Z4138 u48 48) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1156,Z2700,Z1156,Z1156⟩⟩,⟨⟨(R u69 Z276 69),Z1490,Z3540,(R u69 Z276 69)⟩,⟨Z631,(R u98 Z1942 98),(R (R Z3909 u48 48) u112 112),Z631⟩,⟨(R (R Z966 u67 67) u81 81),(R u124 Z2269 124),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z336,(R (R Z1552 u96 96) u126 126),Z3619,Z336⟩,⟨Z716,Z2011,Z3956,Z716⟩,⟨Z1032,(R u62 Z2337 62),Z1032,Z1032⟩,⟨(R (R Z1282 u73 73) u81 81),(R u62 Z2971 62),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1795 u67 67) u97 97),Z3745,(R u1 Z420 1)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2112 u73 73) u97 97),(R (R Z4056 u48 48) u112 112),(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1093 18),(R u59 Z2614 59),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1337,(R u128 (R u124 Z3114 124) 128),Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1428,Z3464,(R u69 (R u65 Z221 65) 69)⟩,⟨(R (R Z564 u67 67) u73 73),(R u69 Z1887 69),Z3873,(R (R Z564 u67 67) u73 73)⟩,⟨(R u82 Z906 82),Z2205,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1178 u119 119),(R (R Z2724 u55 55) u61 61),(R Z1178 u119 119),(R Z1178 u119 119)⟩⟩,⟨⟨Z300,(R (R Z1497 u95 95) u125 125),Z3560,Z300⟩,⟨(R u69 Z652 69),(R u98 Z1949 98),Z3923,(R u69 Z652 69)⟩,⟨(R u18 Z974 18),(R (R Z2299 u47 47) u61 61),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R Z1232 u96 96) u120 120),(R u59 Z2915 59),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨Z346,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3641,Z346⟩,⟨Z720,(R u56 Z2030 56),Z3971,Z720⟩,⟨Z1051,Z2364,Z1051,Z1051⟩,⟨(R u18 Z1290 18),(R u124 Z2995 124),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z497,(R u98 Z1826 98),Z3799,Z497⟩,⟨Z782,(R u34 Z2134 34),Z4108,Z782⟩,⟨(R u82 Z1109 82),Z2636,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u59 Z1351 59),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u59 Z1351 59),(R u59 Z1351 59)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u124 Z1440 124),Z3491,(R u69 (R u65 Z231 65) 69)⟩,⟨Z599,(R u69 Z1894 69),Z3881,Z599⟩,⟨Z917,(R (R Z2221 u111 111) u123 123),Z917,Z917⟩,⟨Z1182,(R (R Z2750 u119 119) u125 125),Z1182,Z1182⟩⟩,⟨⟨Z317,(R u62 (R u32 Z1504 32) 62),Z3594,Z317⟩,⟨(R u69 Z659 69),(R (R Z1982 u47 47) u55 55),Z3940,(R u69 Z659 69)⟩,⟨(R u82 Z998 82),Z2309,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1236,Z2947,Z1236,Z1236⟩⟩,⟨⟨Z398,(R u98 Z1739 98),Z3686,Z398⟩,⟨Z724,(R (R Z2061 u112 112) u120 120),(R (R Z4025 u48 48) u112 112),Z724⟩,⟨(R u69 Z1059 69),(R (R Z2381 u112 112) u126 126),(R u69 Z1059 69),(R u69 Z1059 69)⟩,⟨(R u82 Z1316 82),(R u63 (R u59 Z3031 59) 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z512,(R u98 Z1836 98),Z3806,Z512⟩,⟨(R u32 Z791 32),(R u98 Z2151 98),Z4118,(R u32 Z791 32)⟩,⟨(R u82 Z1120 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z1362 u31 31),Z3318,(R Z1362 u31 31),(R Z1362 u31 31)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1470 u31 31) u61 61),Z3517,(R u69 (R u65 Z238 65) 69)⟩,⟨Z618,(R u34 Z1916 34),Z3901,Z618⟩,⟨Z950,(R u124 Z2257 124),Z950,Z950⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R (R Z2800 u114 114) u120 120) u126 126),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u69 Z329 69),(R u62 (R u32 Z1516 32) 62),Z3614,(R u69 Z329 69)⟩,⟨Z694,(R Z2006 u111 111),Z3950,Z694⟩,⟨(R u82 Z1008 82),(R (R Z2326 u111 111) u125 125),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1262,(R (R Z2960 u123 123) u125 125),Z1262,Z1262⟩⟩,⟨⟨Z402,Z1778,Z3735,Z402⟩,⟨(R (R Z750 u31 31) u47 47),(R Z2088 u33 33),(R (R Z4041 u48 48) u112 112),(R (R Z750 u31 31) u47 47)⟩,⟨(R u69 Z1069 69),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨(R u82 Z1325 82),(R u128 (R u124 Z3108 124) 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z519,(R u98 Z1840 98),Z3829,Z519⟩,⟨Z808,(R u98 Z2160 98),Z4127,Z808⟩,⟨(R (R Z1151 u31 31) u55 55),(R u124 Z2681 124),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3335,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
