import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 32439015923739) (lf 127558852821158) (lf 113259898847256)) (node (lf 50031738707979) (lf 127008023060679) (lf 64329148555315) (lf 105564793733166)) (node (lf 11745435815) (lf 1744981) (lf 3162371) (lf 16643981379)) (node (lf 63225878454323) (lf 120410617757850) (lf 3211591) (lf 136355683172466))) (node (node (lf 13892837519) (lf 35738222026797) (lf 1925227) (lf 105563585773596)) (node (lf 121506572230797) (lf 129207314800843) (lf 68727597867123) (lf 12214362166)) (node (lf 15637815465) (lf 16443416725) (lf 3391773) (lf 15369683030)) (node (lf 12416622771) (lf 139103053766869) (lf 3318163) (lf 12416622771))) (node (node (lf 30238247673875) (lf 139100906021021) (lf 68727060930637) (lf 100066161770526)) (node (lf 87421510402190) (lf 1062970472097464460) (lf 1693419988130267192) (lf 117660227125306)) (node (lf 4094009387) (lf 1777753) (lf 3309867) (lf 15033213024)) (node (lf 101717107957911) (lf 6510321753) (lf 3342701) (lf 101717107957911))) (node (node (lf 14429905047) (lf 614467) (lf 876647) (lf 11677319203)) (node (lf 811043) (lf 794701) (lf 1711436585126035516) (lf 12885729344)) (node (lf 96218744414351) (lf 123709622493337) (lf 3506491) (lf 16643981413)) (node (lf 35737953443865) (lf 958565) (lf 3506553) (lf 35737953443865)))) (node (node (node (lf 1368215) (lf 11584825526706189451290) (lf 1908841) (lf 15369175064)) (node (lf 120409073901723) (lf 14430101703) (lf 1666395641519685682) (lf 119858445107246)) (node (lf 15503532199) (lf 7852466261) (lf 3293443) (lf 123159127523406)) (node (lf 133602945179827) (lf 68725987057755) (lf 3162451) (lf 133602945179827))) (node (node (lf 1812127763) (lf 68723570860077) (lf 59930564976683) (lf 119857237147676)) (node (lf 8117414157133615939724) (lf 128657491869899) (lf 112434528969722038816768052) (lf 123157516910646)) (node (lf 58827831894059) (lf 48934106488855) (lf 3408159) (lf 133055269191766)) (node (lf 12685090997) (lf 139103322218709) (lf 3490145) (lf 12685090997))) (node (node (lf 30238650327059) (lf 1581121) (lf 139104396091627) (lf 113260301500446)) (node (lf 106113677910169) (lf 5302214727) (lf 16712114361) (lf 15369453626)) (node (lf 12684992683) (lf 66526426882073) (lf 3195187) (lf 131956428636256)) (node (lf 101167352135830) (lf 15101272225) (lf 3359091) (lf 101167352135830))) (node (node (lf 7969822190145161576596) (lf 1679561) (lf 843823) (lf 13825064995)) (node (lf 1417385) (lf 63228026216531) (lf 1139544861982818492) (lf 131954281152576)) (node (lf 96218677297294) (lf 9150593986187708924056) (lf 3408193) (lf 128658296356966)) (node (lf 101717107974297) (lf 2007269) (lf 3375485) (lf 101717107974297)))) (node (node (node (lf 335897) (lf 103916399583387) (lf 136905372803303) (lf 133051108442136)) (node (lf 119859250970779) (lf 15638143177) (lf 134706483585203) (lf 126455514972206)) (node (lf 15503646887) (lf 14832804051) (lf 3514795) (lf 128656685744206)) (node (lf 133053122248883) (lf 68725718605853) (lf 3490135) (lf 133053122248883))) (node (node (lf 5570256915) (lf 68723839311901) (lf 129207851638955) (lf 126454307012636)) (node (lf 157232243359766) (lf 7315497035) (lf 139104664576213) (lf 128655075131446)) (node (lf 129204361732267) (lf 1540278906820018198) (lf 3178789) (lf 14630559834)) (node (lf 9002857885867424759956) (lf 139103053717661) (lf 3309923) (lf 9002857885867424759956))) (node (node (lf 100615985504407) (lf 21475369020) (lf 139104127639725) (lf 10604027934)) (node (lf 123708011454621) (lf 13893189774) (lf 16711884985) (lf 133053390143546)) (node (lf 15906349229) (lf 123709622509781) (lf 3359031) (lf 15435874405)) (node (lf 35737953558581) (lf 106994141370980030466244642) (lf 3539315) (lf 35737953558581))) (node (node (lf 50029859676187) (lf 1876173) (lf 7584194665) (lf 15435874339)) (node (lf 1876141) (lf 102158438020455122562727954) (lf 2072769) (lf 13825065027)) (node (lf 132503030849705) (lf 1558296054712647706) (lf 3547567) (lf 138553901154406)) (node (lf 136902151184567) (lf 7047274567) (lf 3383707) (lf 136902151184567)))) (node (node (node (lf 5033517067) (lf 103366643761306) (lf 136904835915945) (lf 10469269532)) (node (lf 88521223397525) (lf 99740291179273090748661770) (lf 134156727763122) (lf 136351119769646)) (node (lf 11879653543) (lf 16443449557) (lf 3178773) (lf 138552290541646)) (node (lf 7852171315) (lf 105180088500219139439820828) (lf 3440987) (lf 7852171315))) (node (node (lf 99516339658901) (lf 103916399665309) (lf 129758144315562) (lf 136349911810076)) (node (lf 88521357615247) (lf 14832738507) (lf 9298276040562678857908) (lf 138550679928886)) (node (lf 1053944579064430763) (lf 118761685926086) (lf 3309861) (lf 131956025983066)) (node (lf 1396146674501828630) (lf 9298167940976811344028) (lf 3342697) (lf 1396146674501828630))) (node (node (lf 118209782161559) (lf 12953526449) (lf 925803) (lf 131951999451166)) (node (lf 1008911880453062808) (lf 7584096335) (lf 68726792364093) (lf 113262583201856)) (node (lf 166029410254886) (lf 123709622509721) (lf 3522871) (lf 16107044965)) (node (lf 66524816023607) (lf 133056612303075) (lf 3375481) (lf 66524816023607))) (node (node (lf 32437673615371) (lf 1468229558850871362) (lf 16175177905) (lf 16643981347)) (node (lf 30239724216359) (lf 133605361377491) (lf 1974497) (lf 15435874371)) (node (lf 1080969475564880040) (lf 120410684874907) (lf 3260741) (lf 138554169589866)) (node (lf 9150449853405433594024) (lf 6913024039) (lf 100065759117336) (lf 9150449853405433594024))))) (node (node (node (node (lf 1237135) (lf 1414163272303001642) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 102815008792731) (lf 14430052551) (lf 64329148424243) (lf 11677491246)) (node (lf 127005338443943) (lf 5973385299) (lf 3187075) (lf 16912449603)) (node (lf 63225878470707) (lf 1810525) (lf 3342663) (lf 138554706460786))) (node (node (lf 13892968591) (lf 35738222026781) (lf 7315742819) (lf 10469531676)) (node (lf 121508719730843) (lf 119860593524939) (lf 66528306159701) (lf 113261912113206)) (node (lf 15637881001) (lf 9003002018649834406036) (lf 3490077) (lf 126458199326806)) (node (lf 12685058227) (lf 121510733455517) (lf 3375457) (lf 12685058227))) (node (node (lf 30238650343447) (lf 7084401006900703232156) (lf 68727060930605) (lf 102265185058846)) (node (lf 88521357631641) (lf 1695823) (lf 1693419988130136120) (lf 119859250413626)) (node (lf 7315234859) (lf 53332287348821) (lf 3326251) (lf 15369764960)) (node (lf 100617327796375) (lf 193520556802136) (lf 3211631) (lf 100617327796375))) (node (node (lf 1253401) (lf 680003) (lf 876623) (lf 12214255651)) (node (lf 368681) (lf 925793) (lf 16980549869) (lf 15369502784)) (node (lf 96768768688294) (lf 123709622395033) (lf 3522875) (lf 16644874360)) (node (lf 66524816023593) (lf 1876195) (lf 3539321) (lf 66524816023593)))) (node (node (node (lf 1630359) (lf 1414162721943142426) (lf 66528037642343) (lf 126454038577176)) (node (lf 102265185861787) (lf 15503843527) (lf 1666395090623021106) (lf 123156980039726)) (node (lf 12282355879) (lf 7852499029) (lf 3326211) (lf 13825253454)) (node (lf 133603213615283) (lf 53332555816989) (lf 3359063) (lf 133603213615283))) (node (node (lf 3422740499) (lf 68723570860061) (lf 13355929156955920744490) (lf 123155772080156)) (node (lf 1302559) (lf 1679437) (lf 112434676543674628493180980) (lf 12214640694)) (node (lf 90068884478223274941366282) (lf 1540279456911474758) (lf 3440927) (lf 136353804124246)) (node (lf 16443187381) (lf 123709890928797) (lf 3514795) (lf 16443187381))) (node (node (lf 47832446984211) (lf 175926223011896) (lf 132507057873101) (lf 117658348077086)) (node (lf 123705863954585) (lf 113813078204559) (lf 136905641238745) (lf 126456320278586)) (node (lf 15906218155) (lf 66526963769429) (lf 3277107) (lf 133055940280416)) (node (lf 101167352037526) (lf 123709823844512) (lf 3391859) (lf 101167352037526))) (node (node (lf 972878684850667668) (lf 1745097) (lf 647215) (lf 14362001443)) (node (lf 1482921) (lf 50033618214931) (lf 2072825) (lf 133053792796736)) (node (lf 106114751783085) (lf 1794139) (lf 3440961) (lf 131956831289446)) (node (lf 136901614297269) (lf 1892455) (lf 3391869) (lf 136901614297269)))) (node (node (node (lf 17717067800) (lf 102816351084699) (lf 132506789404873) (lf 136349643374616)) (node (lf 1286173) (lf 127557845983430) (lf 133605898215603) (lf 128654538260526)) (node (lf 1384489) (lf 16443416787) (lf 3547567) (lf 131955220676686)) (node (lf 133053390684339) (lf 68725987057749) (lf 3539287) (lf 133053390684339))) (node (node (lf 5570453523) (lf 106115557187765) (lf 129758144512202) (lf 128653330300956)) (node (lf 19193389082) (lf 761933) (lf 139104664576181) (lf 131953610063926)) (node (lf 129205167038635) (lf 119311441748167) (lf 3195173) (lf 15369715802)) (node (lf 1499191) (lf 139103053652125) (lf 3342691) (lf 1499191))) (node (node (lf 118208171548823) (lf 21475369016) (lf 130307900154029) (lf 15369224222)) (node (lf 864779649745649816) (lf 13893157006) (lf 2072701) (lf 136351925076026)) (node (lf 8707709976289488486540) (lf 136903762043093) (lf 3408183) (lf 15436914790)) (node (lf 66524279136309) (lf 133606435250403) (lf 3277173) (lf 66524279136309))) (node (node (lf 50031738724379) (lf 125358554317000) (lf 925805) (lf 15704342563)) (node (lf 1876149) (lf 120410953392339) (lf 2040049) (lf 14362001475)) (node (lf 132504104607919) (lf 1558296054712582170) (lf 3178821) (lf 131957099724906)) (node (lf 101717107875993) (lf 7047274535) (lf 85772107743256) (lf 101717107875993)))) (node (node (node (lf 11544002701) (lf 102816283967642) (lf 128108608430249) (lf 95667980976156)) (node (lf 103914654638235) (lf 120410416455883) (lf 1099011914909499570) (lf 138550143057966)) (node (lf 12416524455) (lf 14564368533) (lf 3277077) (lf 119861129461846)) (node (lf 7852204085) (lf 123709890978005) (lf 3490139) (lf 7852204085))) (node (node (lf 117108525703317) (lf 139100906021045) (lf 129207784521898) (lf 138548935098396)) (node (lf 87971601793174) (lf 15906480331) (lf 2039929) (lf 105565599039546)) (node (lf 128654538801323) (lf 118761685926038) (lf 3326245) (lf 133055537627226)) (node (lf 1396146674501730326) (lf 9298167940976811278492) (lf 3359083) (lf 1396146674501730326))) (node (node (lf 12282224791) (lf 12953526433) (lf 925799) (lf 133051511095326)) (node (lf 319523) (lf 794703) (lf 1711436585663037532) (lf 117660629778496)) (node (lf 97318524510375) (lf 136903762043081) (lf 3359035) (lf 16108003440)) (node (lf 66524279136297) (lf 827491) (lf 3408249) (lf 66524279136297))) (node (node (lf 50029859659787) (lf 118211393167559) (lf 16175145137) (lf 16912449571)) (node (lf 56628540153895) (lf 119861130461395) (lf 1974465) (lf 15704342595)) (node (lf 1080969475564863656) (lf 120960977617098) (lf 3293509) (lf 133057014022256)) (node (lf 9150449853405299277976) (lf 6912794663) (lf 102264782405656) (lf 9150449853405299277976))))) (node (node (node (node (lf 1368207) (lf 1414163272303001626) (lf 127558852591782) (lf 119856968712216)) (node (lf 120407194837147) (lf 15503794375) (lf 1666395641519816786) (lf 113261375242286)) (node (lf 12282306727) (lf 6241820755) (lf 3195139) (lf 117661569302606)) (node (lf 92487031319405306755432466) (lf 53332555817045) (lf 3162443) (lf 138555109113976))) (node (node (lf 113811198828687) (lf 68723839311931) (lf 7315742795) (lf 113260167282716)) (node (lf 121508719763613) (lf 128656686547147) (lf 68727597867093) (lf 117659958689846)) (node (lf 1400875) (lf 1761367) (lf 3522845) (lf 128657222615126)) (node (lf 12148170901) (lf 139103053766861) (lf 3408225) (lf 12148170901))) (node (node (lf 47830836387863) (lf 9298023808194401697964) (lf 68726792233005) (lf 105563719991326)) (node (lf 106113677910173) (lf 647243) (lf 1693419987324829752) (lf 123157785346106)) (node (lf 7315365933) (lf 66526963769431) (lf 3359023) (lf 126458870415456)) (node (lf 828762948696850582) (lf 15101305049) (lf 3285391) (lf 828762948696850582))) (node (node (lf 10330573028832560988180) (lf 811075) (lf 876591) (lf 12482723875)) (node (lf 434217) (lf 1728595) (lf 16980549821) (lf 126456722931776)) (node (lf 96768768688270) (lf 9150593986187843240136) (lf 3350935) (lf 16912449637)) (node (lf 66524816023577) (lf 1908965) (lf 3187075) (lf 66524816023577)))) (node (node (node (lf 1630375) (lf 103916399648939) (lf 66527500754985) (lf 128653061865496)) (node (lf 119857371906203) (lf 15503909063) (lf 134706483716307) (lf 11677769774)) (node (lf 127005875364007) (lf 7852433429) (lf 3350935) (lf 15369617486)) (node (lf 133603213631667) (lf 68725718605909) (lf 3408215) (lf 133603213631667))) (node (node (lf 5570224147) (lf 68723839311925) (lf 130307900334283) (lf 10469810204)) (node (lf 157232243359766) (lf 630859) (lf 136905641320661) (lf 15369420854)) (node (lf 90068884532266470469812234) (lf 1540279456911474710) (lf 3490079) (lf 138552827412566)) (node (lf 12685058197) (lf 123709890863261) (lf 3539297) (lf 12685058197))) (node (node (lf 47832447049751) (lf 175926223011896) (lf 132507057873069) (lf 119857371365406)) (node (lf 123708011454623) (lf 13893189830) (lf 16712016089) (lf 128655343566906)) (node (lf 12685025453) (lf 66526426865689) (lf 3309875) (lf 136354475212896)) (node (lf 100617260679318) (lf 1859683) (lf 3424627) (lf 100617260679318))) (node (node (lf 1269787) (lf 1876169) (lf 13503521123394619293742) (lf 14630469667)) (node (lf 1876137) (lf 102157552558725185994768402) (lf 2072817) (lf 136352327729216)) (node (lf 132503030849709) (lf 51133398278171) (lf 3506497) (lf 133056342933606)) (node (lf 106115288719529) (lf 7047274595) (lf 3416479) (lf 106115288719529)))) (node (node (node (lf 2885902347) (lf 103366643826858) (lf 132506789404841) (lf 138548666662936)) (node (lf 10478164998020038606868) (lf 1663051) (lf 134156727894226) (lf 131953073193006)) (node (lf 3825541159) (lf 14295916693) (lf 3383707) (lf 133054732320846)) (node (lf 1482805) (lf 68725987057741) (lf 3359067) (lf 1482805))) (node (node (lf 1220629) (lf 106115557187757) (lf 129758144512170) (lf 131951865233436)) (node (lf 19193389078) (lf 893005) (lf 134706483601589) (lf 133053121708086)) (node (lf 129205167055019) (lf 119311441748119) (lf 3227941) (lf 126458467762266)) (node (lf 30239992635415) (lf 9298167940976811344076) (lf 3211625) (lf 30239992635415))) (node (node (lf 12282175639) (lf 175926223011896) (lf 132507057627309) (lf 126454441230366)) (node (lf 1008911880453079196) (lf 113813011087502) (lf 68727329366109) (lf 138550948364346)) (node (lf 1433647) (lf 119311441764505) (lf 3424567) (lf 15704342629)) (node (lf 35737953558569) (lf 128658297356515) (lf 3309941) (lf 35737953558569))) (node (node (lf 32437673615379) (lf 1630279) (lf 925801) (lf 16107044899)) (node (lf 125356406571176) (lf 133605092925651) (lf 2040033) (lf 14630469699)) (node (lf 1080961229026328744) (lf 1558295504352788506) (lf 3195205) (lf 133056611369066)) (node (lf 136901614297257) (lf 57731273252903) (lf 86871619387416) (lf 136901614297257)))) (node (node (node (lf 13691617421) (lf 1548349) (lf 9150634525732254580904) (lf 100066027552796)) (node (lf 121506840682651) (lf 129206509478091) (lf 133605831098546) (lf 102266795671606)) (node (lf 15637749927) (lf 16443482325) (lf 3375385) (lf 123159664394326)) (node (lf 7852236853) (lf 123709890977997) (lf 3539291) (lf 7852236853))) (node (node (lf 116560313385109) (lf 103916399599773) (lf 1941613) (lf 10603487262)) (node (lf 87971601793166) (lf 13758980237) (lf 66528305946681) (lf 12482797626)) (node (lf 128655344107691) (lf 118761685827734) (lf 3309863) (lf 136354072559706)) (node (lf 1396146124410372118) (lf 9298154428528259072156) (lf 3244397) (lf 1396146124410372118))) (node (node (lf 14429708439) (lf 869298094524989600) (lf 925775) (lf 136350046027806)) (node (lf 352291) (lf 925775) (lf 1711436585663037500) (lf 119859653066816)) (node (lf 97318524510351) (lf 119311441666201) (lf 3391803) (lf 16241279077)) (node (lf 66524279136281) (lf 860261) (lf 3424633) (lf 66524279136281))) (node (node (lf 50031738740763) (lf 127007486189767) (lf 132506990739632) (lf 100067235512366)) (node (lf 10847144907794660253730) (lf 133055269994707) (lf 1843393) (lf 16107044931)) (node (lf 1466419) (lf 120960977617050) (lf 3342661) (lf 136355548954736)) (node (lf 1531963) (lf 127008828350631) (lf 105563317338136) (lf 1531963))))) (node (node (node (node (lf 1630351) (lf 1414163272302936090) (lf 127008761233574) (lf 123155503644696)) (node (lf 120409073885339) (lf 127008023109831) (lf 1666395641519816754) (lf 117659421818926)) (node (lf 127005875314855) (lf 6241853525) (lf 3285391) (lf 119860592590926)) (node (lf 102816619602099) (lf 53332555817037) (lf 3342667) (lf 102816619602099))) (node (node (lf 3422724115) (lf 68723570860085) (lf 7315742763) (lf 117658213859356)) (node (lf 6936696433977169445004) (lf 128657491853515) (lf 68727597867061) (lf 119858981978166)) (node (lf 32438747504683) (lf 48934106587159) (lf 3359007) (lf 131955757547606)) (node (lf 16443154611) (lf 121510733389981) (lf 3440993) (lf 16443154611))) (node (node (lf 47832447000599) (lf 9298023808193998979228) (lf 110016382146554406048989228) (lf 10603749406)) (node (lf 123705863954589) (lf 647239) (lf 16712114409) (lf 12483076154)) (node (lf 11879686315) (lf 53332287348761) (lf 3162419) (lf 128657893703776)) (node (lf 101167352135846) (lf 15101304993) (lf 3309935) (lf 101167352135846))) (node (node (lf 828750302635278484) (lf 1459221260487196738) (lf 843855) (lf 12885426211)) (node (lf 10773348927599370633250) (lf 63227757764691) (lf 16980484317) (lf 128655746220096)) (node (lf 96768768655502) (lf 9150593986187843141784) (lf 3375425) (lf 16913309820)) (node (lf 106115288719541) (lf 1941733) (lf 3219847) (lf 106115288719541)))) (node (node (node (lf 108862792450190) (lf 103916399648923) (lf 13282160193960349040680) (lf 131951596797976)) (node (lf 119859250954395) (lf 14564270279) (lf 134706483716275) (lf 15369355310)) (node (lf 15503581351) (lf 14564368595) (lf 3449251) (lf 126457662455886)) (node (lf 102266796671155) (lf 68725718605901) (lf 3424599) (lf 102266796671155))) (node (node (lf 3422773267) (lf 68723839311917) (lf 130307900137643) (lf 15369207836)) (node (lf 157232243359766) (lf 6241755211) (lf 136905641320629) (lf 126456051843126)) (node (lf 102816082665643) (lf 1540279456911376406) (lf 3522847) (lf 123159932829786)) (node (lf 16443220149) (lf 139103322218653) (lf 3162467) (lf 16443220149))) (node (node (lf 10671562903) (lf 175926223011896) (lf 139104127639757) (lf 123155906297886)) (node (lf 123705863938201) (lf 113813011087502) (lf 16712016057) (lf 131953878499386)) (node (lf 15906250925) (lf 66526963769369) (lf 3326259) (lf 138553498501216)) (node (lf 1515577) (lf 106993846205060452603936802) (lf 3506547) (lf 1515577))) (node (node (lf 32437673631771) (lf 1745101) (lf 1974385) (lf 15033172003)) (node (lf 1482925) (lf 102158438002440724053245970) (lf 2072801) (lf 138551351017536)) (node (lf 106114751783081) (lf 1558296054712647754) (lf 3522881) (lf 136354877866086)) (node (lf 106115288719513) (lf 57731273482279) (lf 3539325) (lf 106115288719513)))) (node (node (node (lf 5033385995) (lf 103366643826842) (lf 136904835915977) (lf 86871887822876)) (node (lf 1279072875734867994) (lf 58829979639883) (lf 134156727894194) (lf 133052584837166)) (node (lf 7046897705) (lf 14832836821) (lf 3211529) (lf 136353267253326)) (node (lf 4094074931) (lf 68725987057693) (lf 3391835) (lf 4094074931))) (node (node (lf 10182981059645553156114) (lf 106115557187741) (lf 1062978719843958954) (lf 133051376877596)) (node (lf 88521357615255) (lf 7315628109) (lf 9150688575524852891828) (lf 136351656640566)) (node (lf 102266259734699) (lf 118211661586583) (lf 3260709) (lf 128657491050586)) (node (lf 1396146674501828646) (lf 8265136760400524181660) (lf 3309929) (lf 1396146674501828646))) (node (node (lf 14429659287) (lf 12953559225) (lf 9298240007367613317292) (lf 128653464518686)) (node (lf 1008911880453079192) (lf 6510207053) (lf 68727329235005) (lf 12885450816)) (node (lf 3154468903) (lf 123709622509769) (lf 3506487) (lf 15705350250)) (node (lf 35737953558553) (lf 133056343867619) (lf 3252619) (lf 35737953558553))) (node (node (lf 50029859659795) (lf 56630687948871) (lf 16175177961) (lf 16241279011)) (node (lf 1368103) (lf 133605361361107) (lf 2040001) (lf 15033172035)) (node (lf 1080969475564880044) (lf 121510733439179) (lf 3227973) (lf 136355146301546)) (node (lf 136901614297241) (lf 6913024071) (lf 95667712540696) (lf 136901614297241)))) (node (node (node (lf 11745353871) (lf 35738222026805) (lf 9150666052578913616040) (lf 102265050841116)) (node (lf 121506572230805) (lf 129207314784459) (lf 2007157) (lf 105565330604086)) (node (lf 12416589993) (lf 14832803989) (lf 3522841) (lf 14362124374)) (node (lf 7852171285) (lf 123709890977949) (lf 3244381) (lf 7852171285))) (node (node (lf 1237015) (lf 139100906021037) (lf 68727060930667) (lf 95668115193886)) (node (lf 87971601760398) (lf 15906611405) (lf 1693419988130267224) (lf 113262180548666)) (node (lf 1417261) (lf 118211594469526) (lf 3244331) (lf 138553095848026)) (node (lf 101717107957927) (lf 1843297) (lf 3309933) (lf 101717107957927))) (node (node (lf 118209782210711) (lf 581699) (lf 925743) (lf 138549069316126)) (node (lf 417827) (lf 7584096333) (lf 1711436585662906428) (lf 123158187999296)) (node (lf 97318524477583) (lf 136903762043033) (lf 3440955) (lf 16242221170)) (node (lf 66524816023605) (lf 893029) (lf 3449251) (lf 66524816023605))) (node (node (lf 50031738707987) (lf 13893181639) (lf 1990771) (lf 102266258800686)) (node (lf 100617059377319) (lf 133055538430163) (lf 1135043461647171776) (lf 16241279043)) (node (lf 63225610018867) (lf 120960977551514) (lf 3162439) (lf 138554572243056)) (node (lf 33539064422427) (lf 127558852821190) (lf 10201096216) (lf 33539064422427))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c5a3c3c2f90671 0x1e263be874d05b2 0x1e2e22d845d0e1d 0x1a423c6c0570679) (w 0x1a523c7c76b08be 0x1e3e3c7845b08d2 0x159c293c5f10a4d 0x182a3c9c0b10f23)) (q (w 0x17c42b34795869e 0x1d241a7860e8f2f 0x1f405847998efa 0x15be289856e8f37) (w 0x1e543a2479d84a6 0x14442b647958ede 0x17723cfc52d04a6 0x1e8e2b587a18bbe))) (q (q (w 0xcf43d2c00305a5 0xd043d4c2890f4f 0x1eb603e86c48f57 0x1e9a3d7c3d307fd) (w 0x116c3a247a78522 0x1ece1ae82728f63 0x17622a2c5f10a89 0x1e3a3dac0b50a4e)) (q (w 0x169a3dbc2d30046 0x1eee2ee87b98bbe 0x1b2a3dec40b097d 0x1eda3dfc73500fa) (w 0x9cc3d383ff09da 0xb341f484b1053a 0x1f063d2833e8f4f 0x2d43e1c5270b45)))) (q (q (q (w 0x1f1e2f885d88f8b 0x1e9e3d3848d0f81 0x156a3e0c5f10b45 0x1f262d1855b8be2) (w 0x19623e5c2e30ed5 0x15ac12947cd85c6 0x130c3e7c5dd0a1e 0x1f4e2ef856a8fa3)) (q (w 0x1e9a3d8c7b10e91 0x1416947a78512 0x9f43ebc4070fab 0x1f6e22f86868fb3) (w 0xffc08e80f50262 0x1f761f4827d080e 0x1f743efc45b0e45 0x10d427687270966))) (q (q (w 0xfa4258829d04e6 0x138e27187a70866 0xdea3e3c7c70aa1 0xf4c3ef47dd8542) (w 0x13b43d3872709c6 0x1e9e13a82cc89c7 0x107a3efc2870599 0xb8c3a347e1823a)) (q (w 0x13b4271877309de 0x1f8e171877289c7 0x1f96277874709da 0x9cc3f3c29d05a1) (w 0x12c41f4827f000e 0x14be289852e8fd3 0x1fb603e87eb8166 0x5a23f7c1250869))))) (q (q (q (q (w 0x1fce08587f1826a 0x1df43fac2e30e99 0x1fde27784ed09d6 0x73c0ec81cb0d65) (w 0xb4c00180050fa2 0xd14276849f05c6 0x1fee17187388ff3 0x1fe23f9c0230fe5)) (q (w 0x13bc27687b10fd2 0x138e3f284e30fee 0x101c08e87d9083d 0x1fa427183d307fe) (w 0x1f9427684eb07d2 0x1f66276878e89c7 0x18d23f2c04d0f35 0x9d416947e98446))) (q (q (w 0x1fe622d87488fef 0x1b143fec2e30d9d 0x722400c4ed0fff 0x1f40594803807e) (w 0x201e17186e8900b 0x13c427186df09da 0x11843b544e389de 0x48c0e3480988b2)) (q (w 0x1012405c107080a 0x17942a3480d821e 0x203e02f80c08a8f 0x932408c1d9036d) (w 0x6ac25c4813844a 0x205e02180b4902b 0x159a40cc1a1031d 0x2076101881b8ab6)))) (q (q (q (w 0x2fa40fc225049e 0x33405f482184b6 0x167c2eb85769047 0x1002412c39904ce) (w 0x1e4405a4827821a 0x17b42d2482984a2 0x14c05f482b8bd6 0x20be01280bc905b)) (q (w 0x20c633e80250d45 0x15b4419c5ab0b51 0x143e2878554906b 0x15562f585ed0ad1) (w 0x17c42ca483784a2 0x158241dc5a31073 0x17b42ae483d8a22 0x166a41fc5290abb))) (q (q (w 0x20e42f4483d907a 0x99c286857c9083 0xd543d948438a76 0x1c24012868a8f67) (w 0x211e2f88550908b 0x159a424c7a30985 0x21360dd884b908e 0x155a427c17d0409)) (q (w 0x14b40dd88518a22 0x21562ef858e90a7 0x216619788578a56 0x176442dc5f10b15) (w 0x217e287852a90bb 0x1b6c35281d90e55 0x218e08681cc90c3 0x1ada1d2c3a504e5)))))) (q (q (q (q (q (w 0x219635486a5068a 0x17aa433c85b0b45 0x144429648698bda 0x14b63cb858a8a23) (w 0x1aa436f81d90e99 0x21b6012816490d7 0x14dc0c285070a95 0x14de39080f48a0f)) (q (w 0x3d22a5c57304cd 0x1174324486f8ece 0x11a420748718cb2 0x117436c487388be) (w 0x14ea43bc6e910eb 0xcba286c0e70a1a 0xfa424b453b8b16 0x94243dc3e310f3))) (q (q (w 0x224060487d906a 0x220609a843890ff 0x10d2441c0250181 0x17b42cb488587a6) (w 0x1272444c58d110f 0x217c056488b87a6 0x223e14382d2911b 0x1012448c52f0159)) (q (w 0x2d2449c103082a 0x116432b489590b2 0x43420248978cb2 0x226e08681689133) (w 0x227632a84670c91 0x227e32484630cad 0x228611282230c75 0x228e36582230c61)))) (q (q (q (w 0x229631b82230da1 0x229e30d82310d35 0x22a631982310ef1 0x1a04455c46b0db1) (w 0x22be3cf80b4915b 0x22c638284670e45 0x22ce1f183e90929 0xa740988453086d)) (q (w 0x115622a847c886f 0x22d6230845b0ee5 0x22de3b984650d29 0x22dc22f84590d25) (w 0x1a1c1a28698916f 0x22ee23287469173 0xe4439748bd8d16 0xa4a45fc62b0e9e))) (q (q (w 0x17c42dd42938826 0x23060a3817a8b77 0x94a461c28b05a5 0x231e28a88c58ace) (w 0x157c2e6c5df0b99 0x17262f885c89193 0xa2416948cb8ace 0x233e01182d2919b)) (q (w 0x30c05d48d18512 0x3a407781f891a7 0x2356144800e83f3 0x137c46bc555049d) (w 0xb4a46dc23111b3 0x6a410b48dd8016 0x21a42ed48df8342 0x238e40d820491c3))))) (q (q (q (q (w 0x179428048e5849e 0x23a620484c091cf 0x1972475c34f0985 0x17b42e548ed8942) (w 0x2b628880ac8b97 0x23be3bb81d90dcd 0x2476c8ed0cbd 0xb4a280c5030a02)) (q (w 0x12842444503801a 0x23ce46e80c091e3 0x23d60dd87c70989 0x94209ec1470279) (w 0x20dc26f48f7844a 0x23e62818168906f 0x184a463c8c70aa1 0x81a47dc1d703b2))) (q (q (w 0x4a434c48fd9036 0x76434041298da6 0x8c09b48ff8cfa 0x144c2b14901810e) (w 0x158e0ee88ea8a27 0xf5a475c03f0181 0x156c2f443d787c6 0x241601080be9207)) (q (w 0x1d22483c2a105a9 0x764129490985ba 0x243617187129217 0x10d2487c7bb0989) (w 0x4940b449118892 0x235248ac0f71227 0xb8c30748d58232 0x24660ec8644922f)))) (q (q (q (w 0xe9248dc1830915 0x243438443a18742 0x247613d82cc874b 0x10c446c88d0371) (w 0x5340b2491f83ba 0x4640b249218292 0x24960c182049247 0x1dea3e9c7d3049d)) (q (w 0x17942c4492785c6 0xbb4494c5730b13 0x17942c242ed84ce 0x24ae25087188b0b) (w 0x1312496c2a10701 0x1024201492f8812 0x24c60be81c88807 0xcf2499c1dd0dd9))) (q (q (w 0xb74374493584f6 0x24e617c8380926f 0xdea49dc39d04e5 0x8ac310493d873a) (w 0x24006833e927f 0x250e18b82729283 0xcea4a2c02505a1 0xa6c1394947851e)) (q (w 0x252e077817a9293 0x25361a8835704e5 0x9ca4a7c289067d 0x13e449b49518622) (w 0x254e1a484c2926f 0x5de0bc80e902ed 0xb3a0bcc49f0981 0x17a427049558006))))))) (q (q (q (q (q (q (w 0x239c2b945158a2a 0x7322b9c2670002 0x63410d48e7831a 0x210e42180e692af) (w 0x256638d80730c4d 0xf0a1eac3e307a9 0x9bc1dd487d90fa 0xbe419d43b98772)) (q (w 0x257616e869492b7 0x1ecc3c6495f8d0a 0x258618e84948f1b 0xb324b1c2f706fa) (w 0xe7c1be49658542 0x251e4a3833e92cf 0xf0a283c50701cd 0x25ae05889698f86))) (q (q (w 0x25b61c082b906f9 0x12724b7c0450161 0x17b42944971831a 0x6e442f80b492e7) (w 0x25de118824e92eb 0x12460d38491096d 0x85a424c849049d 0x14542ca49798112)) (q (w 0x127c25f451586de 0x25ee1ff84950812 0x13ac34f82250d71 0x25cc2cb497d89ee) (w 0x1f41b9879b12e7 0xd8c1b0827292ff 0x260e0f282529303 0xa5e14b807106e5)))) (q (q (q (w 0xa8a4c2c06f0161 0xcfa4c3c27305e6 0xe241b94989850e 0x248e49181689317) (w 0xdc441dc83b0785 0x12142d585ce931b 0x63433f498f8b36 0x264e0c684969323)) (q (w 0x107a4cac0850179 0x12d425680f5089a 0x21464288590932f 0x19fc4ccc21d0431) (w 0x217e42f81b89337 0xf0a4cec3890d35 0xcbc3dcc58f0f72 0x155c1fd81bc933f))) (q (q (w 0x268602685a90b56 0x268e19688570169 0x216602688590161 0x41c4d2c4150801) (w 0x15f62be8266934f 0x168c224899d0785 0x162c16c85f10d2a 0x267616d86848b17)) (q (w 0x17b44d4c5a50785 0xe2426d85eb8bd6 0x26842f8853a9357 0x26ac34d453b8b46) (w 0x72a4d0c49f0962 0xf0a4d6c10503e6 0x269229dc04d0a76 0x42607a84570212))))) (q (q (q (q (w 0xffc4d2c00d0801 0x4240748997135f 0xf4c24a84b50962 0x13e43c7410984de) (w 0x26c602c85f6932f 0x15424d9c9970d15 0x15460dc83c30f82 0x93c3e0c55509c1)) (q (w 0x119c34849b5844a 0x26e61718694936f 0x16424ddc4f50d15 0x119c34245918b56) (w 0x26fe45c89b2937b 0x25de2d6856f12ed 0x15624e0c2d90d09 0x2c19d45598ae2))) (q (q (w 0x1c16649c38672 0x13cc4dc49c585a2 0x253c1448954938f 0x2726112868092ab) (w 0x1a4423389c50d09 0x26fc4d089b29397 0x125418c84ad1386 0x10f434489cb085a)) (q (w 0x26ce11582049343 0x26844e582a11379 0xfcc40849a18d22 0x1f4c2ee49bf898a) (w 0xcba4e5c4c50fa7 0x84c09b49cd87e2 0x267e023899e939f 0x42634781091341)))) (q (q (q (w 0x1e3a4d0c9c51381 0x42434782730896 0x274e00481c893a3 0xb7434249d5838e) (w 0x276620c89ae93af 0x12740d380f50972 0x114c4e883d3092a 0x1a3c0848273089e)) (q (w 0x2746171868a8213 0x162c19549db8d2a 0x22e44e2868504ee 0x9cc17a868709e6) (w 0xb9434789db0896 0x9de34586910212 0x168c27988b90785 0xe241b785950be2))) (q (q (w 0xbd44dc84490d36 0x9dc14a82bb04e6 0x1a2c08482e50d1e 0x162e02680b084ef) (w 0xaec22589a10d29 0x9dc34482f704e6 0x265c345868f0212 0x15ec2d085d484ef)) (q (w 0x72a4d0c2670956 0x215419649dd823e 0x1f7c4e049df8b4e 0x2c0e649e18576) (w 0x9cc22980f493c7 0x10ea4f2c313095e 0x41c20049e7826e 0x12bc0c4849693d3)))))) (q (q (q (q (q (w 0x27664ec89e493d7 0x278613989e105f5 0x114c21d89cf06fd 0xbdc13982bb057e) (w 0x15dc13349cf87a6 0xdac4f082768aef 0x99a4f0c1090d1e 0x174c2e2857905be)) (q (w 0x17a426d819d0952 0xdbc28a85950be2 0x115c0a5843b052a 0xe244f0826f0602) (w 0x10f423f868d0d06 0x1a5413b83d305ca 0x424275869b0976 0x125a2e9c9bb0d1e))) (q (q (w 0x174c34489cf13b2 0x9dc1e981090d1e 0x17c62d183c28ba7 0x26ba41dc83b06dd) (w 0x101a4ddc0e9083e 0x1f8420349d98516 0xa1c4eb47e187fe 0xdac17d810893c3)) (q (w 0x1a3c1e987e113c2 0x27862e982770d2a 0x9bc4dd84ef08ad 0xf4c4dc868b13c2) (w 0x26e62e982770d1e 0x12e4075841f1349 0x9cc4e7844f092e 0x1f844dc868905ee)))) (q (q (q (w 0xf4c084868f0ba6 0xa2c3eb444f84ee 0x279a4dcc3d30ba7 0x105407a818b0546) (w 0x125c4dc83d3135e 0x112c13982f70626 0x424347844f089a 0x1a52084c27707a6)) (q (w 0xa744e242779382 0xa7c49e444f84e6 0x26e603e8372927b 0xce419f805906d1) (w 0x15ee2bd82669383 0x125424e81a70971 0x2786279878e939f 0x1a444de868f089d))) (q (q (w 0x24a64948266889f 0x16522cdc5ab0b35 0x1340dc45958f2e 0x6e419484c48f2f) (w 0x2f2194c67d11fe 0x20c4dec0bb0006 0x279e4cb89da93cb 0x8644f6c4311389)) (q (w 0x18fc04189e5014a 0x1a440c6867d0a76 0x296342817d0d0e 0x1f41e187c90409) (w 0x27be02789048f93 0x27ce2fb89f18186 0x3024fac67d133e 0x16c01080bf013a))))) (q (q (q (q (w 0x1f2431f89f513ef 0xeec052867f044a 0x134c0be868706d6 0x29634583890d0a) (w 0x63433f82250f91 0xe240be853b0cfa 0x1f264bb83c28a77 0x267c2fb803b0c36)) (q (w 0x1a04343867d11fe 0x30404c808e92ef 0x63402d8021017e 0x9bc052832312ee) (w 0x18fc1c4836b089e 0x279c27d86810a76 0x1a144cb868b1172 0x278434c8495136e))) (q (q (w 0x26634886870932 0x23fc4f980470aa1 0x1a1c1dd89f70cfa 0x1a2c34284d302fa) (w 0x634039867e814b 0x155c2928329012a 0x16b42d585710bc2 0x229c1e183f10b52)) (q (w 0xe24269817d0c36 0xfc448740958d02 0xec2fb81e50786 0x2941918035012a) (w 0x1a0429d863f0132 0xe2445c89e709f6 0x9bc4db89970d16 0x1a444f08699089e)))) (q (q (q (w 0xd624c868706d6 0x13b434a84ef13a1 0xd601a80958d36 0xf0a04cc2a30865) (w 0x23a052c3890b4e 0x16c03480c10186 0x25c431f85f70042 0x1a0447f853b03ca)) (q (w 0x130c34a81cf09f6 0x2942ef85dd0f7a 0xc8e24f836b091e 0x23fc0e4803f1399) (w 0x130c34a81cf09f6 0x163c2ee87bd097e 0x267419180a50bbe 0x1a6c4cb868b1172))) (q (q (w 0xd424f84b10642 0x1a444f08699089e 0x23fc4df40358d0e 0x302190c6810cfa) (w 0x81403683238042 0x634028867f044a 0x17842ab85610642 0x18fc1e185a90b56)) (q (w 0x279c27d86810a76 0x265c34583670712 0x1a4434c89b70d0a 0x2540be83410d0e) (w 0x113c01a83190932 0x8944c8403593c2 0x17842ab824f0642 0xf0c2d485ab0ada)))))))) (q (q (q (q (q (q (q (w 0x1e3c27d868103ca 0x270c1a087b30bee 0x9bc347849902fa 0x1a444f08699089e) (w 0xd44cb868b0712 0x23fc0f289b0812b 0x177c05243218d02 0x270a194c4c30bba)) (q (w 0xd422780950632 0xd43ec869a806b 0x25615089c4806b 0x1a2434884670d0a) (w 0xc5c4e14035806a 0xeee01082d286cf 0xdf410989bb026d 0x12b43f0828b0546))) (q (q (w 0x127424a826f063a 0x273a18ec68f09f2 0x1a3c18e84ef09ea 0xd444283d30866) (w 0x102425f431d8212 0x113e34c89af1172 0x1a3c3f0828b04ed 0x82427d89c88a77)) (q (w 0x113c2ee85df0abe 0x1b4109867f1386 0x5f424f812512c6 0x1a6c2568319093a) (w 0x14ec15184950962 0x1254345826f095a 0x1774145897a8413 0x1a6445c80a50bbe)))) (q (q (q (w 0x113e1438338814b 0x8241508689014a 0xc6425884ad0d36 0xf4c2198495110a) (w 0xc7434580350212 0x82648184de814b 0x9dc27684f3139d 0x1a2c0528273053a)) (q (w 0xf4c219868f063a 0x212201ac109006a 0x14a405940a583ca 0xc762cb85ed04ef) (w 0x2052256c3e9096d 0xfa425c44b787d2 0x107e1f2841e8973 0x107222bc3e708ad))) (q (q (w 0xfa4248441d87ca 0x4ae06e812a8923 0x12aa207c3dd081d 0x98414c44ab87c2) (w 0x4b606e812c8533 0x612254c3e10951 0xf7c223418581be 0xbc613182f0888f)) (q (w 0x3f2177c26305dd 0x97c13c40fd81b6 0xf3e07083ce84f3 0x21ca070c0e107a1) (w 0x9f414943d187ba 0x14ee02a89ac8527 0x2284c5090001 0x1414000450b8a16))))) (q (q (q (q (w 0x141629880e68003 0x39a298c53301cd 0x14e407345338a6a 0x14d62ba826681cf) (w 0x11b2133c57904cd 0x171c23645398b86 0x14862f6852088db 0x147a291c5ab0a45)) (q (w 0x15c4292451f8ae2 0x15462f285ae8a4b 0x15222afc5e50afd 0x179c00045498bce) (w 0x14c62f385308003 0x14ca29ac5e70a69 0x175c2bb45338bae 0x99e2e282668ae3))) (q (q (w 0x15ea284c5a10a11 0x15942a145758b42 0x153e2b2854e8a87 0xf3a285c5650a15) (w 0x99407043cf84ca 0xf3e1ed83ce81c3 0xf62070c3db01c1 0xc4c24843d987c6)) (q (w 0x15962b782508923 0x13e414584f50fc1 0x15de13982f70546 0xbea2bcc111031d) (w 0x13d43f0857b851a 0x15dc137829f09f2 0xf4c21980350d1e 0x26ca2bbc9970212)))) (q (q (q (w 0x70440c457f80e6 0x165e48184dc8b1f 0x18fc2d0c07d12dd 0x16a606780c70bee) (w 0x25d22d5c223049d 0x149404b45af8086 0x171620688428b87 0xcb22a6c5090a99)) (q (w 0x27122e3c4c310ba 0x118434845d78536 0x177e18889608bbb 0x179624b83130939) (w 0x18fa2f3c04d12e9 0xa9c16645ed8166 0x1f664b983748f7b 0xb4240ac22f0a19))) (q (q (w 0x229c1284873852a 0x13e42bb88b692c3 0x138442083728aef 0x8ac1c880731083) (w 0xa5e1c8829692ef 0x33c34089830bed 0xb944c4497b81a2 0x26763ea84049323)) (q (w 0x16ca4cfc2870812 0x159c12849ad8a16 0x94c3d184c49363 0x26ce17284988f47) (w 0x26de20480f70809 0xcfa18ec31d06e5 0x15bc12749bb851a 0x272623884c0937f)))))) (q (q (q (q (q (w 0x2ec13a803f0661 0x1c41e6863f0fc2 0xba41b8848500da 0x113c4eb49cd8d1e) (w 0x20e42e489cd0d0e 0x229c26f85e910b6 0xe0c27e83c70d02 0x1a5c34c84a10c36)) (q (w 0xc5c34a869b0aee 0xe6c34483ab0622 0x265c34782730752 0xeae02385c68753) (w 0xea627a84f90751 0xcb41e3c52d04a5 0x18fc1a481e5008a 0x33c06386810bee))) (q (q (w 0x10f421940d181a2 0x121426d8295079a 0x20e42e4886906de 0xf2a227c5670ad2) (w 0x113c128452d8752 0x34430d88a70722 0x1a0434d84a10a5a 0x1a6417484fd09de)) (q (w 0x20da227c5770d2e 0x171e25083910462 0x10ec41bc14b08ad 0x1a024e6c433132f) (w 0x267c26049d18b8e 0x94c2b587a10f1e 0x186c06785f703ca 0x1284296895f13a2)))) (q (q (q (w 0x13f427786810d36 0x1a5c34c844f0d0e 0xcb2227c8b70aee 0x5f4401452d808e) (w 0x73400280be9007 0x11c0be863f0cfa 0xcb4244803f008a 0x130c2ec885b0b92)) (q (w 0x1a0434d81e50942 0xd0434c84fd09de 0x1a1c17483610bee 0x1a3c139844f06a2) (w 0xeaa1a8c5770d2e 0xf241a8436183ba 0x15d42db4351889e 0xd2402289a28757))) (q (q (w 0x111c2ba85be889f 0x103a2dfc1450b6f 0x26b41e7495f8b6a 0xfde1fb8484933f) (w 0x13e41a849ad8656 0x275e150837e86a3 0x27124f0c7dd116d 0xa8445b49e786f2)) (q (w 0x27864f089e706fe 0x1a241d4895d0d0a 0x260a1a8c4f906a2 0x2fa1d4c5270ace) (w 0x110442149f380b6 0x5f424344418886 0x27d643484dc9087 0x160e285858304f1))))) (q (q (q (q (w 0x27324fbc06d06fd 0xb9419d49cd8542 0xd4627a835093f3 0xdba4fdc5cd0b31) (w 0x1c19f498f931e 0x16c41c6857493fb 0xbbe49482ee93ff 0xcea08bc117081d)) (q (w 0xecc139492980a6 0xb941b743b18762 0x10cc14a836e8767 0x280601a83d305ca) (w 0x111a19cc2ff0671 0x104c1ff45bd8b7a 0x28161e98a038502 0xf4c4e74a078212))) (q (q (w 0x282e1e984329413 0x12ae262819b0955 0x12c625882f50929 0x125a255c4ab097d) (w 0xb41784a0d8966 0x130a016c32b065e 0x14d42da84bf022e 0xa7c21941178bb2)) (q (w 0x1844dd42f18896 0x28462f584de941f 0x284e12788350785 0x1a3c504826b0069) (w 0x285e01f80b4942b 0x12fc20481110809 0x12b60d384ac9433 0x115a50dc53d01f9)))) (q (q (q (w 0x10ec084814b04d2 0x101a084c3d31416 0x287e0888a1d850a 0x2d2510c92f0809) (w 0x277c1e14a23809a 0x2896111887c93bf 0xf0a513c1af0971 0xae404c4a29872e)) (q (w 0xcf2515c3d31416 0x68c0c84a2d851a 0x6e2517c21b0432 0x5f40c6867d03ba) (w 0x1264036884e9463 0xa541d94a3386fa 0xcaa1d9c109142a 0x13e43454a3585ca))) (q (q (w 0x1a024aec95d05b6 0x87426f496192c2 0x11040f1824c946f 0x138426f84a7094a) (w 0x25864bd89608883 0x1a3c08483771411 0xdde152837e8213 0x9ca51cc18d038d)) (q (w 0x20da1d1c3a70746 0xe9e219843b057e 0x14fe299853f0255 0xcf241bc05d1459) (w 0x6840c94a3b80ba 0x44451ec1cd0396 0x73c1294a3f80b6 0x290e22584329483))))))) (q (q (q (q (q (q (w 0xd4e1ad835304e5 0x10cc21d8453026d 0x114e20b83fe86b7 0xdea522c0611459) (w 0x64410a4a4785fa 0x9ac13783508323 0x292e112887c9493 0x16b2526c2e51075)) (q (w 0xe0c4fb4a4f8f3a 0x29460c6821693ef 0x1412529c22d049d 0xb3252ac0e10aa2) (w 0x29661438a57853a 0xcac1b782950f4d 0x17c43d3c85b1072 0xe9c1378a4694b7))) (q (q (w 0xa1c1ff4a47939a 0x297e18787dc94bb 0x17b2530c29b0fbd 0x296445b45ed8042) (w 0x5c014858294c7 0xcb4195836f06e2 0x29960a581368b07 0xa62533c527102d)) (q (w 0x14b2534c54b0b0a 0x4440e3452d868e 0x271e4e3868a94d7 0xdfa523c2a1148d) (w 0xc19f4a6d8746 0x20e4537c36f05ca 0xb4c14a83c30b46 0x257434282870fbe)))) (q (q (q (w 0x9e41954a718682 0x29d61748a5a94e7 0x128425f847109b5 0x160e174858294ef) (w 0x25743428a710f51 0x9ac13d833894e3 0x216c2e489ac8673 0x297e18b8a5e935b)) (q (w 0x1f7a53cc27d0599 0x29c43454a7b8542 0x121a53ec78f0d12 0x73c19088ff1262) (w 0x1e8425f84c307da 0xf0c2d185a70b92 0x24c614e8a428643 0x29c434887ab0641))) (q (q (w 0x13b427d869b0942 0x2574342868914fa 0x271c34c86970d16 0xc864ae8685012a) (w 0x290e4ae8a750d09 0xa843ee89e706fd 0x20ae41584de94e3 0x13ec34088a71421)) (q (w 0x1a6c25082e30d2a 0x9f453883a10746 0x290c34482a1059a 0x257434286970d1e) (w 0x26b42f843a18d0e 0x1e3c276869b0942 0x1a222f8c69105d2 0x22e41d085f1012a))))) (q (q (q (q (w 0x257434283210d0e 0x271c34c86970d16 0xe8625084de8643 0xf0a2f8c2870fad) (w 0x102425f87bb8f76 0x1a6c250828b07fe 0x257434288b709da 0x257434285f11172)) (q (w 0xf644e386990d16 0x1a4c2ee86970642 0x238425f43218642 0x1284239847509b6) (w 0x238603680b28faf 0x12a62ba85d50951 0x255617c82a112a9 0x26b624f88ff0985))) (q (q (w 0x23fc40889b70989 0x1a040be818d0cfa 0x130c50c88fe936f 0x94a508c499093e) (w 0xc242544a1991fe 0x67627084db033a 0xa7401a83330599 0x28de24f8a368953)) (q (w 0x1a4a4b4c9691009 0x296c3434a4388c2 0x271c34c4a5b8d12 0x29d615387de938f) (w 0x15c3448a4d1311 0xd043ef82950536 0x12a41b486930bba 0xc84345826904de)))) (q (q (q (w 0x271c25d895d0d0a 0x281450086888953 0x2622500c955140e 0x280453a82f90006) (w 0xd2500c28705a6 0x2816347827305ea 0xb4c166829514dd 0x25543448a05051e)) (q (w 0x20e450086911486 0x1a2c25483c30b46 0x257434289db0642 0x9bc1b244a98682) (w 0x239c50c495584d2 0x2816340803f1403 0x1a0450288f70cfd 0x9d41fe832f09f6))) (q (q (w 0x2574342836b0f7a 0x230a503c69b10b6 0x1a241be806d0bda 0xc3c24a8a15140e) (w 0x25743428319062e 0x2672503c3410976 0x281c1b28413051e 0x257434289db0642)) (q (w 0x12ec25489550d0e 0x16b4297856f138e 0xd0434583c30b46 0x23dc4cd825092ab) (w 0x273c21884fb0d02 0xb94036803504d6 0xa8434487a706e6 0x1a6c4ae86850d1e)))))) (q (q (q (q (q (w 0x290c14a88390682 0x15bc4aa8691138a 0x1a2c1e185ad0b46 0x257434289db0642) (w 0x12ec25486870682 0x109c10144a9938e 0x1a124aac22509c2 0x296a4cdc95d0f52)) (q (w 0xb9445c89c50542 0x12ec4ae8685006a 0x281e0d1818e806b 0x26dc50ac9550cfd) (w 0x13ec3408a1102fa 0x144c2ac869b0d26 0x1e842d288690b5a 0x26b24dbc3c30b4e))) (q (q (w 0x28524d6c499039a 0xfc4d6817d140a 0x25c433e49ad8d02 0x5f44aa88110cfe) (w 0x26b407b83fd093a 0x9d419784fb0d02 0x15bc34d8693136e 0x216c2d685130ab2)) (q (w 0x1e842d288690b46 0x27124aac3c30b4e 0x1e9c34482f71292 0xf0c2d1895505ca) (w 0x1a1c4ae86850d1e 0x177401a84bb1172 0x19f201ac0350d26 0x2014026867f12ae)))) (q (q (q (w 0x8431f4949816a 0x1b44e784311292 0x1a243d3837305ca 0xb4c16682950542) (w 0x12ec4ae86850d1e 0x1a14135827f1072 0xa4c34847a792ba 0x14bc3d3869308c2)) (q (w 0x1a1c1e185ad0b46 0x266c01a84bb1172 0x1a2c254895d0d0a 0x13b44e389db0642) (w 0xae44a8403593b6 0x216c41c85828527 0x1262190c3c30b46 0x1e3a254c217146e))) (q (q (w 0x17521d9c8390766 0x5f424b45838aea 0x28c43cd867e8bab 0xe0c53847a7808a) (w 0xd41c486891173 0x25264ae86850d16 0xd24a8c28b05a9 0x22e64ae86851172)) (q (w 0xf644ae85d30d09 0x1a4c2ee869b1292 0x27622eec69b1292 0xa2c20249498222) (w 0x26724b8c11112ab 0xbdc139828b0826 0x1a3c1bf837d0536 0x127c26b8a329337))))) (q (q (q (q (w 0x15742088699022e 0x142948527080a 0x1a3416989e70bda 0x1b423783eb0d06) (w 0x266c14580870cfe 0xe4c1ca88b9116e 0x1a241cb861b0bba 0xe0c345869b0712)) (q (w 0x45e4ae8685006a 0x45c34888b91485 0x1a2c34d83890d12 0xd434583c1006a) (w 0x45e18782fe806b 0xd601a84ed13b5 0x10461ff82910fc1 0x114a2eec55f14e5))) (q (q (w 0x9fc169445384fa 0x17b6174832c84ff 0x2122345c2e90655 0xba44d146918942) (w 0x298c4a648b9808a 0x13e4347895d0d0a 0xa741ec499b806a 0x267613487e1059a)) (q (w 0x94c0e78a6b11fd 0x27fc1e748ff8d02 0x1764242845914ee 0x163442d85cb10d2) (w 0xaac4ce82750d16 0xba41f584a108fe 0x17dc0f287d0933b 0x266c343899d1302)))) (q (q (q (w 0x1a0c34683410f1e 0x1a04347895d0d0a 0x128427c869509fa 0x1a3e01a84f50d32) (w 0x12243c7817d11fd 0x16742cc856f0b9a 0x1a14166829506de 0x9f4250868912ba)) (q (w 0xce434382e90f1e 0xf2c1c183ad06a2 0x2574342847f0d1e 0x13d434c84fd09f2) (w 0x1e3a19cc689006a 0xa4414787bd0f5e 0x15dc134895d0d0a 0xc5004599806a))) (q (q (w 0x1104112867f0faa 0xb4c1d985670bd2 0x1984341868d0f7a 0xe0c13486990d2a) (w 0x1a0434485990796 0x1a5c2bb84f909fa 0x2574342869b0672 0x1e3a220c03509ea)) (q (w 0x1a5c2bb844104fa 0x13e44ae86850672 0x1a1a19cc69b006a 0x128426183490f52) (w 0x1a640f2895d0d0a 0xd427e868109ea 0x1b41b684a88883 0x25bc3d382e50cfe))))))))) (q (q (q (q (q (q (q (q (w 0x1ea434380d10b52 0x21a43d084410d2e 0x15a42b58527108e 0x25ec31f85f70ace) (w 0xce41e480c7019e 0x1a6c4ae86850d12 0x33e01a84f50d32 0x13e4067839f13c1)) (q (w 0x33e4ae8685006a 0x1a22068c83d040d 0x33c27e861b13a2 0x1a6c01a84f50d32) (w 0xd4413e83d68673 0xa841ce82cd074e 0x13e419c88b714e2 0x2574342803508fe))) (q (q (w 0x426084878e8673 0xa3c3c787af116d 0xce434b85770522 0x1a4a1a8c03509f2) (w 0x21a4270843f0766 0xf2c4b085670ad2 0x292434483bd0722 0x15dc134861b0d36)) (q (w 0x13e434a83390d2e 0x1a0445384f50d32 0xd44067803509fa 0x29240848a70819f) (w 0xd406784f509f2 0x257434283390d2e 0x33e01a84f9116e 0x33a084c17d038d)))) (q (q (q (w 0x5d201ac03509de 0x107a067c0eb01de 0x720bac2910242 0x1cc1b8401d857a) (w 0xce61e987e0857b 0x4d40b3810f07a9 0x1abc150895086a3 0xe7e22e845b0d46)) (q (w 0x1aa41d9c2db0d45 0x1106144833c8797 0xe7e22c839f0d61 0x21f2254c2e30d51) (w 0xe5c169828910ca 0x1acc27684f30d72 0x32c35483cb0952 0x87410c869c8aef))) (q (q (w 0x16a617186b28b33 0x198635c85f789da 0x19fe35884630d45 0x292a342c46b0d45) (w 0xe2443e468d8712 0x1a3e275897d0d72 0x10f421f84390d61 0x94447b85988d27)) (q (w 0x1a5616e86b28b33 0xb6c354869989f2 0xcf23d3c6a30d37 0xb7435147bd86b2) (w 0xe241bf86a68fc3 0x843d348a78706 0x1f261cb87c891ff 0x2576118839710f9))))) (q (q (q (q (w 0x16a24b0c4a90d65 0x117c418497b89f6 0x79435b483188ba 0x266e09a821a92fb) (w 0x1a8a4cec3d30875 0x13bc35c49ad85a6 0x26de1c583910d52 0x1ada4e3c22b09c1)) (q (w 0x94c35c81e509d6 0x13cc466886493a3 0xb8c16d86b30d46 0x27424f0c8ff077e) (w 0x30c34e85f91496 0xf0c2d6856f0106 0x170c2d649d193c2 0x17dc35c82310786))) (q (q (w 0x278403689d10c3a 0x17de1c486608b87 0x88c2bb45c38b86 0x21434e861d01b2) (w 0x23fc2e186a70112 0x1a722bbc249077e 0x2654044861d144a 0xb541d945c391fe)) (q (w 0x170c3538373052a 0x1b41e185a31072 0x17435283470016 0x15dc05f804f0bf2) (w 0x17de2fb85c391fe 0x265430e83970cc1 0x15dc2e185f70d4e 0x25ec34f457791fe)))) (q (q (q (w 0x23fc1cf45778aee 0x15dc35484f90d66 0x1a4c1098498873f 0x138414a82e5093e) (w 0x21a41b9837109be 0x159c2b486b51072 0x26dc03682510b8e 0x1adc049808f0462)) (q (w 0x1acc27786b909ea 0x1aa427e869f09f2 0xe7e1cf86a70aee 0x117c10389130cf9) (w 0x23dc11285670ab6 0x20c05f869d0012 0x23fc1cf861d018e 0x1acc27786b900da))) (q (q (w 0x1aa427e869f09f2 0x1f0447b439f8aee 0x2c16d89ac8aef 0x170e47f839f0182) (w 0x13e435982d30fc1 0x30400585c30d52 0x1aca1cfc8ff073e 0xa8435345c388b2)) (q (w 0xd3c0f28a128b8f 0x1d403c850a8bef 0x77e0ef8a528d27 0x8b4127819b09bd) (w 0x89447e88f68337 0xe242e388a68f83 0x1dc18185728b8f 0x166c1b9836f00f6)))))) (q (q (q (q (q (w 0x190435586630d42 0x19f2181c2df073e 0x1a743f0c13508be 0xc0c2b688f70b32) (w 0x229e3f082188607 0x21f4347821d0d3a 0x134c1df846f09fe 0x1412181c3030492)) (q (w 0x78c03d80770a02 0x94c0cd8373045e 0x15bc41c886904a2 0x66e2d685a30b4a) (w 0xefc1a087a910c9 0x198c350819a8d1f 0xf0c1cf86410d56 0x1acc27986b70d1e))) (q (q (w 0x1a9c14a85c70606 0xa544c5806d0542 0xa8435385a31072 0x8dc45386b28337) (w 0x1a740cd869f09f6 0x1b4038807d0c3a 0xa541cf86411316 0x168c41c82a10d4e)) (q (w 0x13b43f086b28337 0x86410e82508607 0x1a7c2d6856f0606 0x66c35c88e109e2) (w 0x26e434e85ad0a5e 0xa8435385a31072 0x66e1cf8641052a 0x5a2181c68f0785)))) (q (q (q (w 0x43c20385c78862 0x1dc03d85088d1f 0x1f860d1821a8d57 0x128424248a78432) (w 0x23fe27c86b291c3 0x244e23280230cf9 0xb4c16682a10d62 0x1a8c14783890d4e)) (q (w 0x1012330c6610d36 0x1a8c16986af000a 0x25ee14782910d36 0xd04166819b0785) (w 0x198434d86a3051e 0x19864bd84610d62 0x19043d788b90d69 0x1acc22d88310d5e))) (q (q (w 0xb3415086a709f2 0x116447f48318d46 0x1a9416988310d62 0x1aa41b183570bf2) (w 0xa3c34d86a30cc2 0xb4a1b1c3410522 0x1ac423186a31226 0xc6418784948cc3)) (q (w 0x1a6c52b82728d37 0x22e42fc483187a6 0x1ab44a689810d4a 0x20c435a84a90682) (w 0xd8c356845b0d5e 0x2594353839f0c82 0x66c18144a98cc2 0x13e435c86a90712))))) (q (q (q (q (w 0x12a435984f309da 0x198416689650d4e 0xeca0cdc26f0f4e 0x1984356827314ae) (w 0x1aa2181c19b06c6 0x1acc18184a989f2 0x9cc52b86a308ba 0xd8c35686610336)) (q (w 0xc0e09a82188337 0x592330c3d30d35 0xc3c17d483182da 0x1b409a85989173) (w 0x190440280b30d3a 0x16b4297856f073e 0xe2427d869f0786 0x1ad22ccc4ed0d72))) (q (q (w 0x1a941b2868b0cc2 0x19f423486af050e 0xf0c2d1885b0b32 0x13cc27686b90712) (w 0x66c13a83630682 0x1aba2ccc5a9077e 0x1acc22d85a98516 0xa241b284f311ff)) (q (w 0xefc2cc86a714be 0x23fa1b1c19b06c6 0x66c1b186a909f2 0xd9621384dc86c7) (w 0x5a2213c3171275 0x20aa09ec167027a 0x11842d445998942 0x66e0cd83630d62)))) (q (q (q (w 0xeca1b1c0451129 0x40c20045a98336 0x1acc2d484a89057 0x66e0cd86a308ba) (w 0x12a604180c70179 0xcaa2d4c02505a5 0x85244ac3751112 0xaec15148ff8316)) (q (w 0x24ee21d8913886a 0x3d2255c5830955 0x102c3d145838d5a 0x282c1e989968817) (w 0x62c257849692f7 0x265e0818162932b 0xcf24d6c0710165 0x1d22268c1cb09a2))) (q (q (w 0x2b42b049b789f6 0x27462768658815b 0x19644f0c2e30c9d 0x27fe004833c93cf) (w 0x101c20480f711e9 0xc5c1be4a0187fe 0x23f41284a0584e6 0x68c12348fd8446)) (q (w 0x213642682529423 0x63a509c1170679 0x285624e8495034e 0x1c22426c1d71099) (w 0x127250cc74905ba 0x69c24e4a2585f2 0x1272518c2f9092a 0x28c617c8a31031e))))))) (q (q (q (q (q (q (w 0x72a502c96d1409 0x944664a37821a 0x29260b980d89487 0xa244a7830f0679) (w 0x1a618a8068949b 0x230a18ac02113e5 0x299421949f38042 0xa442024a538876)) (q (w 0x298e143840694b7 0x10ea532c28104e5 0x148c04b4a6b8542 0x29be10285238ac2) (w 0x1222464c8c90911 0x60c0db4a718306 0xf9452e875294ef 0xccc1694a7d87c6))) (q (q (w 0x29fe14384048667 0x2a062b38847036d 0x101a0a8c15108ad 0x2812541c005000e) (w 0x281619f833b0502 0x2732542c00b080d 0x16c0e5435b86b6 0x2a2618882fc950f)) (q (w 0x1cfa545c27d14b5 0x84c0e64a8d8942 0xaec21d4a8f82d2 0xb7435f4a91886a) (w 0x1b7c16c86d89527 0x2a5e16c86e8952b 0x1aa254cc04d0659 0x2a6e35186b305b2)))) (q (q (q (w 0x1b3c32c806f0c69 0x2a7e2268434953b 0x1b7a54aca950dd1 0x2a8e3748aa185c6) (w 0x862552c7cb0e89 0x546548843502a2 0x3d2553c75f01e9 0x3d2554c16f02d6)) (q (w 0x7c05f4aab8d92 0x58a557c04f155b 0x1afa558c165000a 0x4bc5584ab385b6) (w 0x2ade32980f5156b 0x3d255cc65301e9 0x179425b4abb8dc6 0x13e436f4abd892e))) (q (q (w 0x5b400f8166957f 0x1b7c16d86d89583 0x1eee3dd84c29587 0x1002562c3d3080d) (w 0x6a410a4ac787a6 0x47c08d81629593 0x2b3611f81909597 0x4f2567cab30d89)) (q (w 0x1d6a568c1690262 0xb6c38c4ad385c6 0x2b5e16d871495ab 0x10d256cc2dd0ef9) (w 0xb6c3624adb88a2 0x2b7e00f80c095bb 0x248609789210431 0x2432564c1a11591))))) (q (q (q (q (w 0xb8c31a490d85b6 0xe241c5863a95c3 0x2b9606580be95c7 0x17ca573c2d90e71) (w 0x1812574c639069e 0x1b3a575c73d069e 0x13ec4864a939526 0x2bbe27e86c495db)) (q (w 0x2bc64a0800d1425 0xa961c0896d0549 0x1eea579c05d15bd 0x2b543a74af58942) (w 0x2be608581cc95ef 0xe961d2890d1211 0x27f257dc3891319 0x224509c0071426))) (q (q (w 0x2bfe16d870695fb 0x1cfa580c2db0e2d 0x2b8e5718629072e 0x1df2581c92b0e29) (w 0x1ee42f64b0585c6 0x24ee09a893a8f73 0x1fc4583c009017d 0x2c2e09a843a9613)) (q (w 0x1c124d9c49f1365 0x2bfc3974b0d85b6 0x1ce416e8706961f 0x22fe57188be9623) (w 0x1ae2589c4fd0d51 0x43c0b34b1589e2 0x93258cca83162f 0x240b34a819502)))) (q (q (q (w 0x3bc55b4b1b8006 0x2a7a55bc14f01d2 0xb6c3244b1d8262 0x2c862908096963f) (w 0xe243264b238ad2 0x11ac52b8648964b 0xa4414787ae964f 0x2cae20c84009653)) (q (w 0x2782596c45f0cb1 0x13e432749e189de 0xb7416d8659165f 0x2cce1458b318c92) (w 0x72a1b0c34906c1 0x104c1394b35899e 0x9a44bd4b378896 0x2cde2598b37083e))) (q (q (w 0x265459cc10f026d 0x125c0c58b389677 0x2ce425a8b369673 0x52c2178ab91676) (w 0xf4c203811d0ca6 0x18fa59bcb330f5e 0x2cf60878b3b88be 0x194c2098b2704e5)) (q (w 0x2cf659e8658964f 0x12d43d7863f164e 0x2ccc20380ef1672 0xf4c203810f07a6) (w 0xc4c17d463f9666 0x132c139829f13fe 0x125c2f284b9082e 0x2cdc50586530af2)))))) (q (q (q (q (q (w 0x18fc55c84d30266 0x1ebc1e98407023a 0x15e420343139666 0x13b44f086588997) (w 0x1274189865f0af3 0x18fc55c81330996 0x1ebc1e98407023a 0x112459e43139666)) (q (w 0xc4c21a8b33080e 0x2adc0c7444987a6 0x132e59d80ef021a 0x107c13584b9092e) (w 0x2ccc3d78407023a 0x2a4422b80ef0cb2 0xf4c18984350892 0x9cc26585e48c7f))) (q (q (w 0x196422b863f082e 0x2ccc20387af0ca6 0xf4c1898a91086a 0x2ccc3d784770892) (w 0xc4e1e98313086a 0x105e1a283490c0d 0x105c30983470e99 0x1c741a786028893)) (q (w 0x18fe224872b0997 0x1d2a4f0cb010e99 0x71a55bc611068e 0xc4c32d41938326) (w 0x48408e81669573 0xe0c1be88be964f 0x161e2a185869667 0xe618d803906d1)))) (q (q (q (w 0x22e218dc357084d 0x105c2654335866a 0x105e0308af886af 0xbba213c8b3139d) (w 0x98453442ef84c6 0x17161ee85c48997 0x273e2f284b9092d 0x28f2534c00313f9)) (q (w 0xe0c1be4af98216 0x1ebc1e989a4966f 0x2ce615082d0934b 0x26259dc2db0c49) (w 0x287420f4b3d87ce 0x4dc21a4b3f8802 0x2d0e0858a869683 0x115a5a2c02311b9))) (q (q (w 0x3d25a3c4351522 0x13d436f4b498ec6 0x1ca4250872c9697 0x2d3e27686ee969b) (w 0x58a5a8c4fd0e91 0x2c7c3274b538262 0x2d560c68abc963f 0x25325abc2e90909)) (q (w 0x12843b34b59875a 0x3d45adc7630ebe 0x2d7e16e871496bb 0x3d25b0c3e301e9) (w 0x12843bd4b63830e 0xe4439d4b658efe 0x23410c4b678c6e 0x2546011895096d3))))) (q (q (q (q (w 0x23e25b5c1351561 0xbe424a4b6d8046 0x2dc617c89c296df 0x86c10c823d16c5) (w 0x2dd60c6821496e7 0x28e25bbc00b0395 0x7224e9c18d13a6 0x28e6004810516c6)) (q (w 0x250a5bcc2db0c9d 0x250e19d833f051e 0x10125bdc3490bd9 0x9d42014b7d851a) (w 0x1400181ca8807 0x2d1c0a7843496ff 0x2e0e08681c69703 0x2d8a59bc2e5166d))) (q (q (w 0x2e160e481cb020e 0x26ce1b889b309bd 0x19522ccc5990785 0xc4c32b4b8788b6) (w 0x11c47a4b898cb6 0x6e247ac1dd0692 0x2b2c5b04b8b8306 0x7d45b04b8d9592)) (q (w 0x13e43074b8f83d6 0x9442aa83a09723 0x2e5630480f49727 0x1b417288c90415) (w 0x3d2464c37f06f6 0x2d844e74b978eae 0x3d25ccc1f103da 0x11943b44b9b8e1a)))) (q (q (q (w 0x1bc3144b9d88d2 0x17362e6852a973f 0x180a5cfc07d173d 0x185a5d0c04d0086) (w 0x187a5d1c07300fa 0x1143524ba580e2 0x3d25d3cba10bf2 0x1d4c07a4ba98e86)) (q (w 0x25b44a1837c9757 0x1340dd494385f2 0x28360c58a0c92db 0x2b6a205c1e50815) (w 0x13244c94adb8266 0x4cc5ba44c996aa 0x95c0f38b99175b 0x29a44a087f084af))) (q (q (w 0x11e45c04baf85f2 0x144104bb1886a 0x208602d81c9039a 0x137251cca390395) (w 0x16cc24f850d0886 0x2ece1e680e1092e 0x80c10280150255 0x29c61748a70976b)) (q (w 0x814244836d09bd 0xdb62ae85cb10d2 0x2ede23584650e21 0xdca5dcc18d0931) (w 0x4040b340d181a2 0x2ef647b86da9777 0x1c725dfc0c3155d 0x1c9c27a8bc185c6)))))))) (q (q (q (q (q (q (q (w 0x129c52a4bc389e6 0x2dac3604a558942 0x1b6c276872d044a 0xe4c2ba4bc589f6) (w 0x62454086a4978f 0x127c5a6849702fa 0x15ac3d083f90982 0x10340f180f5049a)) (q (w 0x1cac1e687210226 0xe5422284e08227 0x295407085b10aea 0x1c6a070c34b0942) (w 0x10f41c484330542 0x295626e84df081b 0x9442b4886901c2 0x1cac335871f0de6))) (q (q (w 0x1b6c39684f90e3a 0x1c942768bc509f6 0x2f1408988b1079a 0x13ec36d84ed07d6) (w 0x1c941e68727163a 0x26e45df864a8227 0x2ce438d89590712 0x1f042b388b11072)) (q (w 0x10cc360829511ee 0x11e4092815d026a 0xf3431f81131762 0x13e438e872507d6) (w 0x13ec36d84ed0e5a 0x240459c41138e4e 0x1c6c150843b06fe 0x2c7443e83830712)))) (q (q (q (w 0x13ec36d895d0c4e 0x13b439684f90e3a 0x22c2480c8b1178a 0x1b04346871b0542) (w 0x2ec423c81350866 0xfac1e681131202 0x1cb427c871d0e4a 0x1c9c27d86db09da)) (q (w 0x211c01581ba8227 0x9345408567030a 0x205611688148057 0x44c480c4690d0d) (w 0x2ec4558411388b6 0x1b04540c13512b3 0x2f025e2c4d3044a 0x13f45e04bc989de))) (q (q (w 0x127c4c98b4c9797 0x2f0c2308112979b 0xe541c9857c8227 0x14340f184c09787) (w 0x13740c084710886 0x15ac434836d0f42 0x60625082250ad2 0x4340c980eb167d)) (q (w 0x60440981cf10c2 0x1c7c23f8a470e36 0x92439183cd0cd6 0xf3c2d9872509a6) (w 0x1b0427a872b0226 0x13e4393845d0e0a 0x2ed424f85d48303 0x156c23884430982))))) (q (q (q (q (w 0xdb62b587a10ace 0x4fc221c125168d 0xdb209fcbb50406 0x65426e8bb303c6) (w 0x5f424b89cf093e 0x15a42ad8869027e 0x89426983cd0ace 0x28dc02a860286db)) (q (w 0x204c0e7886103ca 0x1cac08982490e46 0xdb439445d589ea 0x1c94335871f0302) (w 0x44c1e785b30a86 0x13d439584f90e4e 0x1f6c36085d502aa 0x1f6a0c0c4f90e4e))) (q (q (w 0x134c1e681811502 0x60627c87270e4a 0x1c6a1b6cb5513a5 0x120452384df0712) (w 0x120626983cd08fe 0x100421b81030a6d 0x179426384af04e6 0x5f42408729092e)) (q (w 0x1c14343813f08a6 0x13cc393845d08be 0x134c39183cd0e42 0xf3c2d985430e4a) (w 0xe545e3413f8226 0xad42528574886f 0x1bcc21b84e109be 0x114e112871d0e3e)))) (q (q (q (w 0x12841d0840d09b9 0x4fc229872a881b 0x159c2b4855b10d2 0x1c7408983cf0b62) (w 0x1b040c088f7044a 0x134c1e68a80827f 0x272a229c13f0e4a 0x3e420080e10812)) (q (w 0x1a94430802b01ee 0x1c7c37984a7179a 0x92439183cd0cd6 0xf3c2d9854f09a6) (w 0x7f40c0871d0226 0x1cac2298687027e 0x13cc395840d14aa 0x117c23587270e0a))) (q (q (w 0x60438e8725079a 0x15a443484530d0e 0x15d415a84da8057 0x1bcc261834b086e) (w 0x386395871d0e3e 0x1a940be80f91021 0x127c5a68bcd092e 0x13cc39581e301c2)) (q (w 0x16c4269845f0e4e 0x21a42b388470302 0x1a1c2b587a10ad2 0x1c9409f83cd178a) (w 0x16cc38f822f0a1a 0x8b43358113079e 0x1540e5402b8056 0x180c09fc11101c3)))))) (q (q (q (q (q (w 0x14340ea81e10d4a 0x73c128822d045e 0x606335871f04a6 0xf3c2d987230056) (w 0x11fc0c9402b8226 0x103608789d883c3 0x118c23287050d0e 0xac0898723079a)) (q (w 0x114e58d8a368057 0x1a1a240c86104a5 0x105441544af88ca 0x4840918452898f) (w 0x153e413810d167e 0x11742eac40d0e09 0x13b43938723079a 0x1f6c089802b0e5a))) (q (q (w 0xac39684ed0e4e 0x10045938b3e8057 0x13ec5e087268227 0xae01586db09fa) (w 0x116c22e85d50e45 0x180e04389d68bab 0x2c22eac5d50fb5 0x21451e864b007e)) (q (w 0x189c150837f00da 0xe0c1c483970e36 0x15a4434847309c2 0x149c360822511ee) (w 0x1fc2335c45d0e0a 0x43433547db8046 0x1372335c45b0e46 0x15ac43487a11392)))) (q (q (q (w 0x73c4e4c24d0ad2 0x2d34243817d038e 0x19ac38e84f50e56 0x1724015872d044a) (w 0x1ca422d8723021a 0x4343ed8bc90d82 0x1174391870507a6 0x19ae343872508b6)) (q (w 0xe0c1c487dd0e35 0x23dc2b4886909c2 0x1cac27a871d08e6 0x122c24382e5169a) (w 0x1c1401582250306 0x273e396872908ba 0xe5c38d86030c4d 0x2722301c3830712))) (q (q (w 0x121c0be8215043a 0x13d43958861169a 0x1b0409a82e30e3a 0x1b6c015872d139e) (w 0xf4c39486a50b92 0x2f242ea845b0e46 0x175433586870e4a 0x175622c845f0db6)) (q (w 0x2ef2335c8d709b9 0x1a9639685d50ace 0x12043edc10d0fb5 0x1c14171871d09ea) (w 0x117c22e87230d0e 0x17542b386db08b6 0x2f2439286a50d82 0xb52240cbcb08b2))))) (q (q (q (q (w 0x142c5e145d58d1e 0xe541c982ec8d4b 0x121c26f80330712 0x1bcc3948b4d090a) (w 0x13e438e802b0e3e 0x13cc39584ed0e5a 0x1a3c142827285db 0xe2438d82f11506)) (q (w 0x179424b849f09be 0x10cc092820302fa 0x13e438e8721110a 0x1cb427d86db044a) (w 0xa16240872709da 0xa1423b810f0801 0xdba142c4810e4e 0x1fc15a834b05de))) (q (q (w 0x1c6c3e0868d0712 0x10d414a82a1024a 0x1c7438f843d0866 0x20e4279872b09f2) (w 0x13b439688f70ace 0x120439384fb0db6 0x1a3e13f827285df 0x125438d82f70046)) (q (w 0x1374270849f0712 0xa14458893105de 0x159c2ad82250e42 0x1cb447b856910d2) (w 0x1b6c27c871d09da 0x11fc240872709f6 0x235e0118166850b 0x171e01185c71389)))) (q (q (q (w 0x22c42e3800d119d 0xbb414285c787a6 0x159c2e4856910d2 0x13b4396822511ee) (w 0x120439384fb0db6 0x13b42e38958850b 0x1b0409a84810e4e 0x210c10a45c7850a)) (q (w 0x23642b3821d0b92 0x180c3ed886104a6 0x1b6c27c871d0056 0xa14360813509f6) (w 0x1ca4279872b169a 0x120439384ed0e5a 0x1c7458685c707ae 0x1f6e240872709f2))) (q (q (w 0x94421e89f50ad1 0x2d343ed8bc5086a 0xa1436081350b8e 0x13ec36d84ed0e5a) (w 0x120439384f30e56 0x1c8a2e3c901050b 0x1a1c1e987db88d2 0x2a0c3474843850a)) (q (w 0xe2424a871b05ee 0x21a426e84e1093e 0x1c8447b82ef0ad2 0x89423f84f90e3a) (w 0x13b439684fb0db6 0xbbe24087271262 0xbbc347c46b0e09 0x210c14286870fb6))))))) (q (q (q (q (q (q (w 0x171e2e3872285df 0x4944ec80f702b1 0x10d423b89ae8e43 0x151414286870e42) (w 0xdb443082530ace 0x13cc42182ef0d82 0x1c9c27684fb0db6 0x1a1c34785c70902)) (q (w 0x21a417642ef850a 0x23dc2b385690b92 0x1cb427d86db044a 0x120439382ef09da) (w 0x170415a844685db 0x15bc2f4818109b6 0x13b439685d10b92 0x1c9c27d86db0842))) (q (q (w 0x27b410a41818902 0x8bc0c0848702fa 0xac3018b93043a 0x1ca4279872b169a) (w 0x1b04276872d05de 0x1c7427d86db05da 0x171c240872709f2 0x171c23587050ba6)) (q (w 0x1c8a015c2850d0e 0xac0c0c72508c2 0xbb6011813c850b 0xff416942ef821e) (w 0xac17743fd82d2 0x118c3438705050a 0xbbe015872508ca 0xa2c1a8847b0809)))) (q (q (q (w 0xff22e3c10f0046 0x1c1420685c70046 0x1c9c015872508c6 0x12bc14282ef0902) (w 0x422015c02b0e4a 0x59a084c10d039e 0xbbe01182858216 0x1402142cb7f0509)) (q (w 0x40c59543fd80f2 0x14cc2de448187a6 0x14ce2b78812895f 0x16f6225829d0871) (w 0x171e225829f0871 0x8944d885271009 0x158428888048bd3 0x180e03688828ac3))) (q (q (w 0xbea343c0251671 0xdca347c49d0bca 0x26ca214c4e10852 0x81a390c869110e) (w 0x144c2bf40ad815a 0x1cae07b88108e4b 0x8ac037839714dd 0x92e3c9824a8fb7)) (q (w 0x14a23c9c38b0579 0x156c49248439642 0xa8452948618ace 0x76c07c81b69163) (w 0xff603a83fc9203 0xf3a4acc0490a01 0x272628289b38aa2 0x1c824e7cba70c95))))) (q (q (q (q (w 0x1f4427838900fa 0x51c0a7843893af 0x1e6c401820493b3 0x9442b385270ab6) (w 0x48c4f4480380fa 0x27b62b788f693d3 0x18ea4b4c38912d1 0x1da24fac6370942)) (q (w 0x1c5245ac809116a 0x1b62523c77508c6 0x76430e4a55952e 0x2a061a28b0094df) (w 0x1cf22a6c54d0309 0x130a586c7850712 0x135e2ec824f09ae 0xba42444b2b8ace))) (q (q (w 0x2e4e2978a22969b 0x288a540ca810785 0xcc25d9c5670a4e 0x15325dec25f04c6) (w 0x2c5a017c0df005e 0x75412940df8046 0x19641898b868a9b 0xd040354897912e)) (q (w 0x13442f858a9783 0x2f161c484de90bf 0x22725e3c2310c49 0x18c2189c89f0626) (w 0x8c0b44bc9880e 0x2f3623587089797 0x16b25e7c4590e71 0x14bc4d64b939726)))) (q (q (q (w 0x118c22c8712935b 0x2cec1cb8ad497a3 0x13ec3e64a819502 0x11ac234870e97a7) (w 0x25ae038896a97ab 0xf0c17183450ef9 0x2f6620c840497af 0x2bfe1e1838915fd)) (q (w 0x17e25edc3890f71 0x17f22fcc8fb12fa 0x17d2499c8fb1266 0xc961928ba7008e) (w 0x59a4bec4630c19 0x160413c4bdd81fe 0x2f8613a868a97bf 0x1d7a4b5c38b12d5))) (q (q (w 0x215c51148b39166 0x2f9622f871297c7 0xb643be4be788d6 0x2fae276890c97d3) (w 0x2fb63bf83890e71 0x1dfa592cb250cbd 0x1aa5f7c6350462 0x55c105403b8076)) (q (w 0x2e2432a4bf1837a 0x64e083819297e7 0x2fd61f083dd097d 0x1c6e38d804d0d4d) (w 0x136c26f82b50b7d 0x2fde40a8bc28b7f 0x22da0d3c1a701e9 0x1a725fcc78f07a6)))))) (q (q (q (q (q (w 0x4a43bb4bfb80fa 0x2ff611f8bac8253 0x2ffe0ec83450989 0x10fe388843f0e25) (w 0x1c5a537ca6f0c71 0x2d22600c6a303b2 0x122a2c1c58303b2 0x1cda601c18305d2)) (q (w 0x1422602c7790712 0x3d203fc07f0102 0x26b42ce4c07828e 0x1b54402865e935b) (w 0xa5e4d682969813 0x1c644d6c2dd0efd 0x15742878bf09817 0x3d25f8c5290a56))) (q (q (w 0xd3c38b4c0d8eb6 0x304616d8c0f8c02 0x1b4a609c73301e9 0x30441e14c15869e) (w 0x18541a787849823 0x305660a85fa982f 0x18e260cc0451309 0xe5c38c4c1b872e)) (q (w 0xe2456a4c1d8c4a 0xe5c31a4c1f8786 0xb8c5f64c218efe 0x30441c48c1697db) (w 0x306e60d87849823 0x2cfa608cc11183d 0x10fc27041bf837e 0xc7c01e443f8e32)))) (q (q (q (w 0x2f9a01ec0a70152 0x117c31a40a789f6 0xc7e04a88b68153 0x29e053815509f6) (w 0x230a611c45f0efd 0x25a43674c258006 0x117c27d877f0e72 0x309e2788347014e)) (q (w 0x30a62f688570f35 0x2752615c00311cd 0x13ec45b818d04ae 0x1dea12bcc2702aa) (w 0x117c3bf873917b6 0xd1c12b80a709f6 0x109a053c4f1008a 0x2bac57f42578d36))) (q (q (w 0x1cfa34dcc110e7e 0x2fb41e149d59812 0x1b5403e873e95ff 0x3026208833c97db) (w 0xaa613c155116d 0x2e62616c0a700c2 0x29f46044b9983ce 0x2459f4a7d850e)) (q (w 0x30be0aa878e9813 0x2a2a1adc2a106b5 0xcf418783690faa 0xefc5768989050e) (w 0x13dc053802b00c6 0xfac53e4063985a 0x13ec031878e814f 0x3ac0c9406382aa))))) (q (q (q (q (w 0xc3e1f283fe8327 0x2af253ec2870679 0x18c5e941bf837e 0x2eb41ea8b5480c7) (w 0x18c27d89169517 0x245e1718c0c80c7 0x1b0a576c4fb184d 0x8ac2cc4bd380e2)) (q (w 0x13ec3c74c0d872e 0x30c63ed8630985b 0x30ce4c2879b0c51 0x30d608381210801) (w 0x30b403181ef027d 0xd1c393406382aa 0xb4c4864c2d8c1e 0x16c5bf80be986f))) (q (q (w 0x72a61cc063018a 0x1c9261dc05f0222 0x1a3c39c85ad02fa 0x18d41ad839717ae) (w 0x117c5f3877f0d9e 0xf4c61d802b02aa 0x30e427b806309f6 0x2bb40aa84fb0f1e)) (q (w 0x15fc41e82bc86b7 0x1c9651f8062857b 0x13ec0aa878f06b6 0x2bb60888a8686b7) (w 0x7c40aa8bf9037d 0x6fe27d835b03da 0x30ba1adc2f914d1 0x1c940df8bd789f6)))) (q (q (q (w 0x6cc19241bf97ae 0x16de1ef85b6864b 0x12aa257c3df095d 0xf4c24a44ab97ea) (w 0x2ec57e80be8e4b 0xc44137837695fb 0x1e3a17ec2a505fa 0x55403184fb15da)) (q (w 0x254a5ebc25b06ef 0x183c3be872716ca 0x30ee04489bc9873 0x169c3d082e31871) (w 0xefc31f81cf15fe 0xddc0f781f109f6 0x18c0df8bd71876 0x7bc0c6882083df))) (q (q (w 0x203a0f7c1bf00c6 0x224578437796fe 0x17c0e5837700be 0x7bc0df806304b6) (w 0x7bc02f81bf15fa 0x444545425b80c6 0x7245cc81f1046a 0x17c12d818d11ce)) (q (w 0x18e03181bf03de 0x18a0a5c14b01e9 0x117c3a4406389e2 0x7be0a18202837f) (w 0x13f4031845f136d 0x7c6039863a80c7 0x185436a85a10e7d 0x2ef437942358cbe)))))))))) (q (w 0x18c4039873484b7 0x1686493874a86ef 0x2cfa410c00b186d 0xd1436249b7821a) (w 0x119c38946c18d82 0x182a3c5c78b0ed6 0x578c7230692 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950939722170378),(14,13624508557),(21,1753174),(22,846853145309220565352855535686),(23,34456821090472030252523530),(26,1425454),(28,74961665934843113161072789),(29,7969952807728763314326),(30,56826155070416369027842188),(49,12953509935),(52,65289853522526062886723734),(63,14942272563558670942235),(74,15772377295),(76,8707921672962785788108),(82,4464634531777360658457),(83,74962256293718162583183510),(84,131951864700956),(86,2213875024314985824278),(103,131953543487662),(104,27808651491857247890653210),(111,127007485984943),(112,101167352037529),(115,14905419600110310195234),(126,1324114368627277863),(132,1040432130981044275),(137,74962256293718159898493070),(139,133055538471123),(148,9150639005139001606187),(149,10994736874783114616842),(150,10994736881380184383498),(158,1053944579131490446),(159,127005942538393),(165,1067478468093370536),(168,76171182131347188388020378),(186,1117024664621359281),(187,131954281685166),(188,1693488158186733624),(192,128658297241686),(194,11289920815357093109778),(200,8929070911221921120426),(201,8929264565456276480169),(205,14564114486),(206,63140865398124028221031242144504447042),(211,1103507265045233832),(223,131956428505135),(239,1441220608355999797),(240,6863017558368784269427),(247,11585046203638290464813),(248,9297861642867312123931),(252,1116998273120780461),(260,1418702609883824188),(282,708177872841491411419981119575),(293,2398346976348290105366),(299,9298276039463033053394),(301,188030850195478),(307,1805998431794724930),(315,27917541402),(316,179227241070663),(319,13893181582),(322,101167352119471),(329,1026942225236975816),(331,4612167953620597465117),(332,12175328513094859710474),(338,1053962723422486682),(350,37782326473739374294351901),(374,1053956124741853350),(375,113811735838895),(376,1085496717980950733),(382,8929278094399113904282),(385,1058449279075868826),(391,127008962789574),(393,133604488495134),(394,113811735707807),(397,8412728729038447386839),(398,414381198463459354),(399,131956093870254),(400,19109721485375914416294164928947306530),(401,113810125045910),(402,711652309847171095),(404,37783396497493888617611320),(409,977399330801049742),(410,119861331779735),(412,614091710584585833374241325254),(424,8375664079363223412878),(425,1121521666105204940),(427,1008923974476701785),(429,133605361377423),(432,4464634531228745654297),(433,396364600662286361),(434,14020088509751536091179),(435,121510465020114),(438,9298276039463032807607),(443,8486484144393913065499),(463,12215115830),(464,14020088512500852293692),(465,1026942225773822109),(466,16107962574),(467,9298240006267967611082),(468,157788039290905),(469,1625854446699905090),(472,1139536064882999453),(473,113261912268854),(476,1135030266232520860),(477,13893157023),(483,23018872888),(485,123159128227894),(487,194620672491619),(488,197919139815464),(490,15705358563),(491,16242229475),(492,16242262243),(507,13651113095330674655303),(510,14351864159359312584731),(513,1040455769877454919),(517,4464621029226359300121),(518,127008761307311),(519,1621357445551800360),(520,74962256293719262833090758),(523,118209782366383),(526,1117020816129196200),(527,1117024664621220008),(531,9298276039463033012434),(532,7708172341677700124820318760296474),(539,14942425704640249831490),(543,940910601039015841510602686524),(544,118761685901462),(545,9298240006267967209515),(547,13429734148749316948012),(548,1117015863091470423),(551,544983389170819097),(553,1040432681274704047),(554,1085495067303870637),(555,1135039063399170220),(566,14905473672996545216558),(576,9187573052624927580329),(584,136355885244595),(596,1013412731167154318),(597,7626493056676983223126425174900802),(598,1117027414004367539),(599,277331515939561726010775109666),(600,1139544311555875029),(603,1135043461982617785),(604,1135043461982617780),(611,1085494518957334697),(612,9298253512116429856951),(613,32040223946947669793529866),(616,9187446931491174793366),(619,1020159311048953521966351392824),(625,1139545412208287850),(640,1751936541212688394),(641,13892903054),(642,14315123789751604543522),(643,2312442300355490579888528234397714),(644,1823994135250616330),(645,1842008533760098314),(646,15089887040847405711394),(647,3449143),(648,3514655),(649,3547451),(650,37782916774058281973399612),(655,3547417),(656,3416349),(657,1418684464183353370),(658,3547421),(659,3383583),(662,12618009843415447429145),(663,3547423),(664,14499591230488700059682),(665,1950127362490720312),(666,1769969634775760962),(667,963869287847886934),(668,14462751815227515977774),(669,12282306713),(671,2150183021712667094620374800023562),(673,3350827),(674,3383599),(675,3186995),(676,3219763),(677,1747451636638908482),(678,175926222970921),(679,9150666051479267631279),(680,3187043),(682,3121473),(684,3547447),(685,3383611),(686,3416379),(687,3187015),(688,173179188764703),(689,13872496542762679066649),(690,29058670652),(695,3547457),(696,1787984033285242946),(697,30226244885679970418049034),(698,1824012830304206914),(699,4612172457769041363003),(700,16979836958),(701,1040451374918820039),(702,1837523629186318402),(703,11585118278274758623261),(705,74960116241692341310070841),(706,3187019),(707,2711851),(708,3187027),(709,1288077325875011610),(711,102266997989527),(712,3514711),(714,2842945),(715,1418702609883955260),(716,37783396492990289057349692),(717,3514715),(720,133057014923378),(724,113812742463647),(725,1441187618846343197),(727,252231819058208793),(731,33853944816845430664478764),(733,3383659),(734,1085496716705767594),(735,7707625169460437423101979533148226),(737,131953610022966),(738,2454431560583041301546289728946210),(739,1085496717511073962),(740,3383667),(741,3416435),(742,3039519),(745,15503999183),(746,8671010159970154307726),(747,14698537165),(750,117580653989884650916036686),(751,133605831188693),(754,133605831123122),(755,391843957598208031),(756,562999985562935327),(757,209463475404888),(758,12618090910408166268950),(760,127008761372879),(763,4464548965583463874585),(764,1116992773347090489),(769,932341340804661275),(799,1117015867252736089),(816,1094503917571219669),(821,4612208495362153349176),(831,128656686366774),(834,113261911916591),(835,1058466322848276639),(837,12618090910408166268998),(838,4612122917624928018491),(839,1094498968896454834),(840,37783396492985339442855992),(841,15089733922307694649371),(842,131953609793590),(844,123707272585270),(845,106394770402113085169139809),(850,309515236545922655805312745482),(853,14942272563556993196059),(864,8265105217604838694970),(909,8043744286519219970071),(912,1032515441575152628765896966170),(914,1099011915513651410),(917,11437733493362508881970),(963,1094495120471548102),(964,1117024664017289336),(965,16108011726),(966,1026938926232289433),(967,16108011694),(968,2629919),(969,12765583798204147130397),(970,9150621011629736509529),(971,11437373169657520209951),(972,9150666047626010296409),(973,1288079525166702614),(974,29058670648),(975,19260776504),(976,3449209),(977,544992735422586936),(978,13893157015),(979,13825916982),(980,14497276111),(981,14430101593),(982,8264979067335235330075),(983,1094503917638443206),(984,131956832206944),(985,1026940026482163865),(986,25300295702),(987,131956832067782),(988,34760196396652087829258262),(989,4464634536726975152184),(990,1013428126947156118),(991,8486484160886587252763),(992,562985691508981786),(993,2892063),(994,23689682966),(995,3088695),(996,4612122915974116999197),(997,131956831207521),(998,131951999328286),(999,25300574264),(1000,544999332492353592),(1001,207262304403512),(1002,13893157031),(1003,4612231017211802386520),(1004,1292583126337929242),(1005,4612122900030191558685),(1006,1058466873409683663),(1007,127008023109834),(1008,851283146058317978),(1009,131957099675745),(1010,10551947485560669921311),(1011,129206509478030),(1012,8855139778499468304443),(1013,29058392090),(1014,238050374803487),(1015,129758144512043),(1016,1058448728514674830),(1017,1058459724436398255),(1018,136354475212913),(1019,13892698183),(1020,131956428562528),(1021,131956025860186),(1022,131953878376506),(1023,131956429242426),(1024,139103254822970),(1025,55617339620467223978008607),(1026,157236270161951),(1027,131954281029696),(1028,16108011627),(1029,1040440377856114857),(1030,127558852591791),(1031,968374535870169230),(1032,11437526296992653131814),(1033,1441220604597854264),(1034,123617277192009961460531234),(1035,157233854013465),(1036,102266998014131),(1037,2629947),(1038,1445688469694595114),(1039,4611978784842518511658),(1040,131951529934945),(1041,1013416029701980302),(1042,247617025508246573941046919196),(1043,1044962122311065775),(1044,35738154688534),(1045,1044962122311000233),(1046,968361891486441614),(1047,932341340871843994),(1048,1085463729074946190),(1049,3514721),(1050,2892097),(1051,127008090284191),(1052,3383643),(1053,3579082731499056414794),(1054,2842939),(1055,2580767),(1056,37782916774058281436413978),(1057,1292583674616979482),(1058,8264857495984155508782),(1059,3383607),(1060,4464634531777360658488),(1061,2629943),(1062,292764214899187734),(1063,1414228693312036890),(1064,2810167),(1065,1292563883072208918),(1066,3449175),(1067,2810143),(1068,3247018808627060531226),(1069,3383639),(1070,3088727),(1071,3209985700644520189978),(1072,11843327642267988451354),(1073,1040432131183337622),(1074,9150593984536427307062),(1075,2892119),(1076,3416445),(1077,9150593972441799458873),(1078,932341891634380959),(1079,1135006073687965820),(1080,131955221053470),(1081,13892698187),(1082,113262583488576),(1083,131955221332032),(1084,133606032556210),(1085,16309330098),(1086,436899747295928380),(1087,986391133402873998),(1088,1062978718233223343),(1089,932341340804694166),(1090,1094504467595583658),(1091,3416411),(1092,2842967),(1093,1094503917571162290),(1094,2066283061724846440470),(1095,127008023109774),(1096,238046348001302),(1097,1085494517078286505),(1098,27506309415048039130251290),(1099,133606770196510),(1100,1044962120432017583),(1101,1040432130981970062),(1102,126457662914590),(1103,128656686170142),(1104,1134992872366907451),(1105,8486340029205837258813),(1106,8929061886975671803965),(1107,102816485294234),(1108,9298212941231439749181),(1109,113262583087151),(1110,113262583988288),(1111,35737886253078),(1112,8670987648569691291822),(1113,15369650290),(1114,16108044518),(1115,16108044462),(1116,119861331804371),(1117,128657893621807),(1118,128657894260832),(1119,1135030266030686301),(1120,1080969475564855464),(1121,15503843470),(1122,27649384504),(1123,20871389240),(1124,544759813427198308464242081834),(1125,3039553),(1126,14430101646),(1127,13893157039),(1128,14430101679),(1129,716158662750707862),(1130,7933032294136094572686),(1131,113811266068646),(1132,4612208486566060326968),(1133,4612208486566060294173),(1134,13892771982),(1135,102816753819802),(1136,13651153631026661310546),(1137,1445688469694595098),(1138,2398346977999235465242),(1139,1094477526070509718),(1140,1693481561117065272),(1141,87421510336535),(1142,9298275992726473170974),(1143,9150639008432972570679),(1144,13651153631026661179442),(1145,113810125045902),(1146,4464580488031405129753),(1147,175930249584699),(1148,113811198918798),(1149,1116976274834137143),(1150,292766414190911514),(1151,1094478076094881962),(1152,11437526291494759424041),(1153,3121467),(1154,113810192195734),(1155,1058466322848465038),(1156,131956428505167),(1157,175929981149239),(1158,16107815009),(1159,1589837195895308344),(1160,1139543212648317098),(1161,8670987648019868508330),(1162,96216797241383),(1163,1080962878159519841),(1164,7084261359569871495198),(1165,13651108582383788974135),(1166,118211393175753),(1167,4464359791307088150553),(1168,842269349196808334),(1169,96218677321870),(1170,11585073225236054728730),(1171,133057014022241),(1172,972895731106177177),(1173,9298086821201158496334),(1174,1058466323049865370),(1175,1693481561116835896),(1176,1085496717980852429),(1177,1116998270905163831),(1178,972895730905194646),(1179,123707943673920),(1180,1094495120404332698),(1181,8670987648019868377263),(1182,1058469622188753101),(1183,7084252354570109820987),(1184,14430126247),(1185,8966144560948835467414),(1186,113813010899103),(1187,118211594494102),(1188,127008761307319),(1189,1080969475833340072),(1190,1026944424662982860),(1191,118211594543254),(1192,127007486197935),(1193,13872496542762007986201),(1194,127558852665510),(1195,1094477526070542490),(1196,117570471175457090184601610),(1197,1094495120471548054),(1198,563003285641371677),(1199,1765472633627656232),(1200,131956429209654),(1201,1094498968963555482),(1202,129207314800838),(1203,1013430326775750810),(1204,4612122917624927969311),(1205,3579078226246335963158),(1206,11437373169657520111647),(1207,1288077324264357913),(1208,127558852665527),(1209,2842911),(1210,252231819058208790),(1211,4612172457219889520669),(1212,986391685037965471),(1213,76171292834334579537576138),(1214,128653061644312),(1215,3394610777814538117142),(1216,1026944424662892697),(1217,175929981149209),(1218,1288061931101593622),(1219,68916704768358342830153928),(1220,1040449725517127830),(1221,12765709902292852490266),(1222,3579082731499056414746),(1223,35063091961364546388115530),(1224,1040449725315334227),(1225,1099011914909311159),(1226,1121529913046163637),(1227,1040428282691272873),(1228,102815746965565),(1229,1058448728716075162),(1230,1094503917571096746),(1231,32040297801471359153487882),(1232,307044495029306091031446962228),(1233,396364601467592726),(1234,133606435258599),(1235,1085494518957400233),(1236,228704928890968),(1237,4612208495364301086808),(1238,138554572243023),(1239,15571149026),(1240,27649384508),(1241,213862125977699),(1242,4612172457769041354808),(1243,74962256293718160435437736),(1244,12765561280205473407007),(1245,127008023134358),(1246,10738720922),(1247,238048629981240),(1248,614085967264501865862003212471),(1249,14497276114),(1250,1695946),(1251,14020088505352482938909),(1252,262474119626695491017844785186),(1253,4464580488581832212536),(1254,76171182131347190535807180),(1255,7896026205551489368087),(1256,139098825031710),(1257,133603213639863),(1258,10552672637127211860092),(1259,8458542304514273450104985848602655),(1260,129206173704365),(1261,131956429144110),(1262,824256049930616982),(1263,3579082729849721864214),(1264,136354475917432),(1265,109413689344166),(1266,102815075917981),(1267,131956429013022),(1268,1040455771153162409),(1269,1121529913046130869),(1270,238052656554043),(1271,113810192195737),(1272,113810125070489),(1273,15503843487),(1274,9298248970029465772060),(1275,120410079993883),(1276,118761685434451),(1277,3039579),(1278,118211594076303),(1279,118761685827751),(1280,571996609764109550677930729494),(1281,1085494518957662409),(1282,69823878784448976383066262),(1283,103916332564659),(1284,623996742166823858302160109778),(1285,1094504467595583690),(1286,1139544311555645621),(1287,127008023134391),(1288,9298023808193931870364),(1289,1089990971020722319),(1290,1094498968359354550),(1291,19194372127),(1292,131956429406304),(1293,1819510327638032423),(1294,127008761258150),(1295,127008761258167),(1296,113647550331341190040584248),(1297,157236001693727),(1298,1094498968963571890),(1299,1135043461982617789),(1300,1585335794821431325),(1301,73450951463264434129682638),(1302,127008090284182),(1303,1089973926376063130),(1304,8966135553749580988598),(1305,777500098112323837167787278395),(1306,1540347076943732806),(1307,1040432681274695830),(1308,8412557571909225906326),(1309,118761685827743),(1310,1089973376687325334),(1311,1089998115900416159),(1312,21476352065),(1313,118211392954527),(1314,127008090284215),(1315,133056612122738),(1316,72846045570359781772984472),(1317,4612122918174683832379),(1318,118211795869846),(1319,23689961528),(1320,1094478076094898330),(1321,1058470170803519662),(1322,1080977173152276544),(1323,129206509478086),(1324,1058472920455176397),(1325,1040450824424702118),(1326,1044962122311327951),(1327,1058466323519676623),(1328,1040451924875927757),(1329,1040455773166624934),(1330,8523422700980582056135),(1331,227052842377241),(1332,14430126223),(1333,1058470171944542378),(1334,8412701696994047139994),(1335,9150404801458388541468),(1336,111829918476942290041921591),(1337,103375185313602399407587406),(1338,8634116677871190270156),(1339,11437499272096421175334),(1340,127007486197961),(1341,1058472920723677391),(1342,1040450275608486038),(1343,1044962121573064870),(1344,106394770402106484743479383),(1345,15503999119),(1346,127008760971415),(1347,101167352037535),(1348,133055739773139),(1349,5111781311830436386093232746324141),(1350,9298140864396686942298),(1351,56524034363536096271450254),(1352,129207784546474),(1353,131955221282874),(1354,1080987069697228864),(1355,1080969470195392576),(1356,12617969311018801094687),(1357,1080987069697146934),(1358,8855274911783164182555),(1359,1085496717980573866),(1360,123158188138560),(1361,131956429291584),(1362,131956832206950),(1363,1089970077414260850),(1364,1026926829993599151),(1365,837768498281513018),(1366,96218006151318),(1367,96218006151321),(1368,11812593834),(1369,113262180704314),(1370,102816149790893),(1371,8929233021562488823895),(1372,1058472916629209118),(1373,864790096045736000),(1374,9298276039463032791218),(1375,132504036835392),(1376,1085463729074913439),(1377,123159128309824),(1378,1094503917571063974),(1379,1094503917638443174),(1380,102816753819818),(1381,101716571013289),(1382,76473487157030168680571050),(1383,123159128260666),(1384,837765749569536142),(1385,16108003425),(1386,138552290541665),(1387,133054732320865),(1388,136355548954703),(1389,1139539913509134509),(1390,123157785206842),(1391,96217939001494),(1392,131951865110556),(1393,1135026963334570077),(1394,1013397337601654926),(1395,1080983763846643791),(1396,9150287705671201398812),(1397,9150566928848098377817),(1398,127005942538399),(1399,106115355115578),(1400,8486466127797655748697),(1401,118209245339802),(1402,37783396492990289057349688),(1403,138553499172988),(1404,1089973376687399062),(1405,4612122917624928157722),(1408,136353267253345),(1409,9298248997517256466510),(1410,136355548954721),(1411,91819959640206),(1412,8670811983991813693582),(1413,1058470170803527855),(1414,9298276025712023183453),(1415,123159933730906),(1416,131956026753114),(1417,106115086680118),(1418,106115086909494),(1419,127005405601934),(1420,127008761053359),(1421,11812593815),(1422,1085496717980590253),(1423,123159128031262),(1424,1878051626175143962),(1425,1445706061947576346),(1426,9298140884736309698590),(1427,128104850071694),(1428,1094503917571219657),(1429,124523971651311920491274296),(1430,131951998918686),(1431,132501755133982),(1432,13825720350),(1433,9298167934925336166493),(1434,1121524412602171542),(1435,120406858768467),(1436,129207314800782),(1437,113260167438364),(1438,8671001163217602461900),(1439,9150666051479267508390),(1440,8707921672960638042284),(1441,101167352111263),(1442,13892968599),(1443,9298240006267967209642),(1444,1116991675178483832),(1445,136902083346496),(1446,13651113095329869389874),(1447,132504037064768),(1448,131954348261472),(1449,1058442681200779430),(1450,76171477315281164759933111),(1451,13651113095330339184727),(1452,8412728729038313152669),(1453,1135043461781430389),(1454,76171477310752275358351477),(1455,133054732320881),(1456,124806650757288),(1457,8412557571359201657000),(1458,9298249016208954138736),(1459,8929206002164486258781),(1460,8043627195683057156252),(1461,129205167063215),(1462,13892968618),(1463,1099011914909573335),(1464,133605361385687),(1465,68915671624569631903293594),(1466,1094478076094898346),(1467,109413756493990),(1468,123155906158622),(1469,103367622207080622914215958),(1470,127558852731046),(1471,12349530255),(1472,9298240006267967250602),(1473,1040432681274720431),(1474,69823878640316744065187990),(1475,126454441320478),(1476,1040418382992457758),(1477,11437499272096421175318),(1478,8375664084311025746090),(1479,1121521114201645228),(1480,123705259589656),(1481,194069641224223),(1482,810742502202212376),(1483,1053941280395296874),(1485,927840490828922958),(1486,15705358383),(1487,981870484633411611),(1488,963853886832238615),(1489,711654509138894875),(1490,6862891406993494630427),(1491,963870386016215063),(1492,1008905284121591904),(1493,1035926881885814886),(1494,8966176069101918019757),(1495,8966176086146227331247),(1496,1135036313881682090),(1497,176477455179807),(1498,777516413555760094553181634604),(1499,15705161775),(1500,1099011913835569335),(1501,96768768680078),(1502,188022327369750),(1503,96217939026073),(1504,828746454143238233),(1505,15053106169082507141186),(1506,14020088509750865256508),(1507,7600761188634916823101),(1508,8338820125312871612444),(1509,113811198918822),(1510,123159127523375),(1511,131956025942106),(1512,16107815019),(1513,8043618117555973234715),(1514,15436726319),(1516,1121523314097201318),(1517,37783175050993312446734358),(1518,824255500577480846),(1519,215511124787271),(1520,12618469225971206258775),(1521,188572083085343),(1522,131955220398127),(1523,16107814959),(1524,1117024657037074511),(1525,16980230241),(1526,9298140900131283918875),(1527,9298239962829606625341),(1528,86742604520875811462660118),(1529,711631420401696798),(1530,206716307021912),(1531,2535548817784198396374167327146018),(1532,133606770761902),(1533,6863008500583537827867),(1534,9335147005211651268781),(1535,113643491624268673533354039),(1536,9150512902143969075257),(1537,111829881506892948957519927),(1538,9298212975316300472413),(1539,1026919682966642856),(1540,9150666051479267508375),(1541,138554572914812),(1542,37783396492990288788676637),(1543,9150512885652569923662),(1544,106394770402106484475043931),(1545,981883686357368922),(1546,9150422813660022513722),(1547,9298275989428407902297),(1548,10551929455767118389273),(1549,9298275991627162722397),(1550,9298086840441269624910),(1551,12987642848253829668952),(1552,9298239962829606887517),(1553,138554572242991),(1554,15503843479),(1555,16108044335),(1556,34759975017706603835285526),(1557,1094477526070509711),(1558,8855401009271242760281),(1559,16108011567),(1560,569499570790385335911064158239),(1561,10552519480646496935958),(1562,1040455771018895529),(1564,7626810007715158032282968411471928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bf63bc84610ee1 0x2bfe3ba84610ed9 0x2e663a284670e11 0x1cb25ebc4670e31) (w 0xf0a396c74f068a 0x11843654c378712 0x11843194c3b8d9a 0x118439b4c3d8c62)) (q (w 0xe2439a4c3f8e6a 0x29c08e8c089883 0xdea053ca5d14c6 0x1bc1024c0985f2) (w 0x117c01a4c438456 0x27e61a089f8988b 0x1dc2623c4630e1d 0x2e1c32c4bd797ae))) (q (q (w 0x1b3c22d86ca970f 0x2d241a28ba89893 0x116c5524c4b8a6e 0x1c9c1a28748954b) (w 0x1b043694c4d8efa 0x113e172844e989f 0x13f427d806313b5 0x276e09780f480c7)) (q (w 0x2082628c4fb1169 0x13ec6288bb102ba 0x2ec61eb84f100c6 0x72c0ad8b471169) (w 0x13c4031816b09f6 0x245a5d8cbb107ae 0x245e0b7816b0312 0x2ec448b810b038d)))) (q (q (q (w 0x1dba48bc06309f6 0x31463be8bb188b6 0x245e03189170509 0x1fe63a284fb0ff1) (w 0x208248bc4fd122e 0x13ec0318a3716fe 0x2c2ea4821922e 0x1d2422e870916fe)) (q (w 0x2aa40c483d91042 0x71c2a7845307c6 0x13ec48b810d146e 0x24322eac06309fa) (w 0x96408581670046 0x20862ea84fb00c6 0x1df448bc4590eed 0x13f441087f898a7))) (q (q (w 0x315622c87468ff3 0x1fe408681630262 0x7b441087491752 0x18c2ea81e704b2) (w 0x2f12031c4fb09fa 0x277a0f3c3890bd6 0xe041bf82e50706 0xd1419d802a83db)) (q (w 0xefc55242598682 0xa543fb88948bab 0x11d43d147f985a2 0x2086439897e8f47) (w 0x1cda439c38310f9 0x195a344c68908ca 0x1184373489588c2 0x13b43c1497f8dca))))) (q (q (q (q (w 0x315e5ea803493bf 0x2bd262cc4690e69 0x11a43b84af58712 0xe2427686d498b7) (w 0x317e23486ca98bb 0x1802630c68d0ee1 0x1f644024c6388ce 0x5c407f816298cb)) (q (w 0x31a6234803498cf 0xd4635c4690dc9 0x1b2c23386be98db 0x311e623876898df) (w 0x311c23084670e21 0x225644a8654988f 0x1dba638c5df0769 0x11843bb4c7388d2))) (q (q (w 0x157411289d698eb 0x31e60d481c498ef 0x241c529828b07ad 0x42c1764c7b8542) (w 0x5a408f89da98fb 0xbfc4a74c7f82ce 0x232c47842ff949a 0xc3e1878410949b)) (q (w 0x12120c9c9e90325 0x1b449244119196 0xa6e14d894c93d3 0x26ea640c29d1299) (w 0xc944e74c83807e 0x109c14983a6864b 0xd2430042938bbe 0x23ce01088f2939f)))) (q (q (q (w 0x1e1a4dac43d1369 0xa2451d478794ca 0x267e132899e9477 0x1cfa499c9330d3d) (w 0x11743b941f183e2 0xc19e4a6597a2 0x1f41b84c85800e 0x25ce3cd8973190f)) (q (w 0x1834644c2250bed 0x322e3a386e70eee 0x1cf436e8c890c09 0x17ac21f4c8d8e5e) (w 0x2a5a21fc6d9044a 0xb6436245eb8d1a 0x32460ee8a00991f 0xf4c15f85df0779))) (q (q (w 0xf8c59e43bd9456 0x1c864278720967b 0x213e134826b0769 0x30c0298c85017d) (w 0x13cc38b85f70c02 0xe0c38486d9044a 0xee2649c4f90772 0x118c6454c95977e)) (q (w 0x324c27c8383192a 0x2edc01a4c8b89e6 0x1b9a645cc8b1927 0x124c20b4c9788c6) (w 0xed415f82b90866 0x326602f833b0622 0x20cc5158c111731 0x204c1da856d057e)))))) (q (q (q (q (q (w 0x32644e185f90622 0x315c1c18c95191a 0xc441da82bf1456 0x322c27c84f31386) (w 0x304627d84f91586 0x3044645c4f915ed 0x323664b86d89823 0x325639b84630e0d)) (q (w 0x118c3a38c7704ed 0x15a447b427780fa 0x1c2464ccc77192f 0x9de1898c8d04ee) (w 0x28ac1e982bf18e1 0x15a42ad872098e3 0x2c7c03e88f70ace 0x13e460882250706))) (q (q (w 0x1c8427c8ac28e43 0x1c8427c8b0e8e43 0x1b6423386e48e43 0x1c1c23387349823) (w 0x1c8627d87209937 0x1d3a5bcc4f916f1 0x1c846454c9d85b6 0x2f4453287108e43)) (q (w 0x1452645c72117a3 0x109c1d382e5052a 0x28ac1e9843d0bbe 0x8941d3c3830f16) (w 0x76440944278db2 0x117411286e88bbf 0x322c3908427074e 0x109e638878a874f)))) (q (q (q (w 0x6ea1d3c4fd074d 0x109a64fc1db01f6 0xe9e3908c8b074e 0xe9e1d387211621) (w 0x1c84213c4f50749 0x15744eb43a7874e 0x1c841d38c0a93af 0xd21e2c3c5074f)) (q (w 0x9de13b8721977e 0x26a2645c71108ca 0x11ac13b49a998ee 0xda463883b91916) (w 0xe9c1e2884f062e 0x1b741a0887284ef 0x9dc36e872f044a 0x1c2213bc3c5074e))) (q (q (w 0x2b9c397443f887e 0x21cc2f58a1890e7 0x31c413b84f3087e 0xf141d383410706) (w 0x19c0e681f884ef 0x124c00f8005026e 0x2ec05f809f13fa 0x14c06184330872)) (q (w 0x19e18b836903fa 0x30445cc89a91139 0xafc1a0838300ce 0xee46238c9b0572) (w 0xe9c18b83b5109e 0x292a033c277078a 0x1b6204fc3410706 0x2a5a0fcc7091496))))) (q (q (q (q (w 0x7e45cc809f09e6 0x9dc03383830682 0x2f42033c3a7078a 0x1e2a04fc06709f6) (w 0xf1404f8c7109f6 0xf1457b406780ce 0xa0c3c6406780ce 0x7e62778066813f)) (q (w 0x26ba13bc5f904a5 0x19a141c3e307ca 0x1d1a18bcbd109da 0x2c21b4c70908c6) (w 0x139c51543a790a6 0xf140fc8b98878b 0xeda0fcc067062e 0x28ac1e982bf0962))) (q (q (w 0xf16276878a862f 0x19e0338beb03f1 0xa040fcc9ff1439 0x2e8c102443f87a6) (w 0x1c3423187568963 0x1e363f486e88bd7 0x1b3a3f4c4f90771 0x1c62427c6cd08b2)) (q (w 0x1fa45e84853978e 0x21ce27c878a8fd3 0xee61dc87e9077a 0x1b321dec23104a1) (w 0x276a3f4c6bf08c6 0x15c51649a98316 0x27f658d8a2c93b7 0x2b72007c28d001d)))) (q (q (q (w 0x292e03386bf09f2 0x26a610c89a9042d 0x30044ed8a4f0d35 0xd045278c1e952f) (w 0xda416d8c01152e 0x105a54bc4f9191a 0x13cc5258a97031a 0x292e64984f9161e)) (q (w 0x2a5e088806111cd 0x1d12525ca4b188d 0x3144f24ae788d2 0x2f4427d8a4a93cb) (w 0x1afc64786ce9497 0x2f1e146880c961f 0x101a5ecc10317b1 0x2bca5f5c28d021e))) (q (q (w 0x31c46374c1f8106 0x2a4c0338a4b09f2 0x11ac01a4c7780ce 0xc4618883669917) (w 0x8544e184931275 0x124c4e14367826a 0xd9c05181510436 0xeb427c8b3d129a)) (q (w 0x28e52581350772 0x54615f82b91101 0x28c0a883110769 0x10fa051cc771496) (w 0xf4c141829316b2 0xee452584f90f16 0x31c40518c568507 0x13d452582830147))))))) (q (q (q (q (q (q (w 0x5460a88c568507 0x28e14180a31495 0x1afc56e828389de 0x10c457406780ce) (w 0x2f4427680a28527 0x28c2778316857f 0xc440a883b6862f 0x19c15f83170506)) (q (w 0xb64231877280cf 0xa0e2b7890a82a3 0x23040b442bf8b5a 0xa4420d8c8513fa) (w 0x2f92148c10f178e 0xa4401a81bf02a2 0x28ac1d785eb0762 0x19c05184ed09ce))) (q (q (w 0x13c405184ed0f16 0x22bc32440678146 0x1c5a0a8c6d90147 0x118c3bb42919606) (w 0x118c3bc43118e2e 0x240c1d043178e32 0xb1418e4367840a 0x73c0be88e4863b)) (q (w 0xeb60868a37039a 0xebe0e1800302d1 0x19021d8c8910b39 0x2dda192cba7064a) (w 0x2dfc16983b5801a 0xee629780b4876f 0xcc220dc07301a1 0x1e6c5d2443f90ae)))) (q (q (q (w 0x4d44ce44e78162 0x215e0018a128bd7 0x220640287911025 0x2ca448c4f90ef5) (w 0xb8c3a548c18f22 0x1106030844091cb 0x22ba481c2ad06dd 0x13ec3bd4a13839e)) (q (w 0x292e03780b29457 0x15ca581c08716e5 0x1e02018c3050062 0x7a4553430589e6) (w 0x13a427584ac8ae7 0x178c2978816895b 0x13ec3754b3d8986 0xb8c277874a96b3))) (q (q (w 0x14ac287896c96e7 0x2e96147896496ef 0xd241a38b4b0dd9 0x2e9e1c4836e9697) (w 0xcba5f2c5ed0db9 0x42c0e547f78fee 0x217642e895298af 0x1284638cb4f0dd1)) (q (w 0x2dec250885c98ef 0x1634443836e90bb 0x323e08684068b1b 0xcc2649c4a112a5) (w 0x5c401a4ca197c6 0xae615c82a29947 0x20c607a81311061 0x1b3a652c1830bcd))))) (q (q (q (q (w 0x11c34f4ca78306 0x50c1034ca98bfa 0x17e44994cab828a 0x319603e8c649267) (w 0x1b0a656c2e906e1 0x1d1a273cc3309ce 0x300436c4c3388c2 0xd24022832c995f)) (q (w 0xa642c3812a9963 0xdd40a08019055e 0x166c1058205190e 0x122c2e885cf0a26) (w 0xf4c3c5414180fa 0xc94457458797a2 0x65e0cb85069967 0x2f2a283c38b06e5))) (q (q (w 0x3ac4a54cb5821e 0x32de0be872a9297 0x32e6270842506e5 0x1b9265dc90f1451) (w 0x49421c4cbd88b6 0x8ac4e38207087a 0x32fe5a28882938f 0x152a283c0730a0d)) (q (w 0x13dc0314cc185c2 0x330e541889a80c7 0x1632068c22501a1 0x18ca2c6c68b05d2) (w 0x1aea662c7790722 0x196a663c6d303b2 0x1b3a664c6b51446 0x80a665c73900fa)))) (q (q (q (w 0xd962ae886906ca 0x2e2a666c171132d 0x333e197885190a2 0x212c4094cd1808e) (w 0xa7c5364cd39716 0x335e1618ad699ab 0x1dea460c8c104a1 0xf5c57f845b1222)) (q (w 0x946644cd98eda 0x102e1a4840a99b7 0x4d40b281190fe1 0x7cc0f48c1299bb) (w 0xfa41f384e899bf 0x32860268ca099c3 0x58c671c16d01e9 0x2f12672c18718ce))) (q (q (w 0x2f422aac2510aaa 0x2f9a673c7f105a6 0x339c01a878f1186 0x7045bf81c309e6) (w 0x2f9436d41c18016 0x2f9661687488387 0x30b637288290ca9 0x193a5f7cbef04a1)) (q (w 0x13cc1d24ce7964a 0x10d2675c4f519d3 0x20fc2584ced826a 0x18ac327872f1832) (w 0x12c636286070e3a 0x3d238ec4f30d6d 0xcba60cc11b11be 0x33c61a38cef808e)))))) (q (q (q (q (q (w 0x1b52679cb45017d 0x343ea4bdb97b6 0x321c2418bc48fab 0x15744438869040a) (w 0xe24402807d0a52 0x7060e081ca990f 0x444312823d1515 0x7a40e687c916c2)) (q (w 0x14ec4e98055039e 0x18c36c818d06da 0x1c141a284ed0e32 0x13cc38b84f90e12) (w 0x33d623280349517 0x2f5251ac2751469 0x2c6c0058035080a 0x41408f812311ce))) (q (q (w 0x2bec3834cf793a6 0x2ee4036808705ca 0x33dc0fd81ab11be 0x7943e4862513a6) (w 0x1c141a28a8b0c02 0x18c36c84f90e12 0x13cc38b84ed0e32 0x105c634870e83f7)) (q (w 0x7ee0fd818d152e 0x2a2e006800b11cd 0x1f540e647a58f4a 0x7ec3d2c18d0f4a) (w 0x1f560028c2a83f7 0x7d4387840b0e2d 0x237c0a48b9b1016 0x25bc036895714a2)))) (q (q (q (w 0x192412985670a4e 0x18402d86010e0a 0x2a2c0c688e700aa 0x1b6438989d3039e) (w 0x4443c5440b80c6 0x7ee0fd87a50816 0x3064205cb6110f1 0x46c0c689570292)) (q (w 0x7240e68a510352 0x844558411b831a 0x1e962978cc88293 0x1e02405c0ef1599) (w 0x13bc2d0487989d6 0x2a5e11f8aa694a3 0xf0a566c04d1051 0x7040e34afb868a))) (q (q (w 0x7c02d80c08383 0x7cc0e24c198112 0x702615c055020a 0x22ba67bc10503ea) (w 0xf9c0a54cf9809a 0x102e20580f48297 0x299267dca4f0785 0x4cc54f4a658586)) (q (w 0x27e134809e953f 0xeba29fc0dd0a7d 0x98c01843af8426 0x33f609a81648063) (w 0x1d1a04fc26d013d 0x764457426d89fa 0x340613a833099ff 0x2b7a5ddc0231775))))) (q (q (q (q (w 0x2144694adf809e 0x340e04289bc91a7 0x2d82682c3450f75 0x233a11fc23f0476) (w 0x24643204d078516 0x34265278afa9233 0x93c685c83515f5 0x26ea686c6450c9e)) (q (w 0xd0451049bb85f2 0x343e0ee87ba9443 0x2f4a688c0730c55 0x243c61b4bd3973e) (w 0x344e5c08164921f 0x345630280430d4d 0x1e1430a85630d71 0x7943694d178e9e))) (q (q (w 0x4844cb4d198bf6 0x144440b482b9056 0x1c1c03e86be932f 0x4c45584d1b8c92) (w 0x277608c89dc9a3b 0x1a7268fc9190cb9 0x7643be4cc7998e 0x12e2690c6b30dd2)) (q (w 0xe2438c44b98632 0x187c11886d49a47 0x348c3834d259142 0x338e0b88ce29a47) (w 0x349e38b84670edd 0xe061bf8a890701 0x132a2bbc2250aed 0x51425742ad855a)))) (q (q (q (w 0x10cc0a5843a9513 0x94281813c8297 0x9459c8cbf0112 0xdd441e820a997f) (w 0x33ca694c2e90306 0x32f43744cf3804a 0x34ae00687f0997b 0x1dfc696c45b0ee1)) (q (w 0x2d9e5b387829a5f 0x34c6357804d0ca9 0x1972699c0231671 0x2dd269ac5f503ca) (w 0x2dc4015413b8276 0x34e61a083451a6f 0x15fa412c2b71049 0x20f449245238a46))) (q (q (w 0x20f627c86588aff 0x1b0c0388ba30c3d 0xec41b84071973e 0x2e7e45282508763) (w 0x88e31282230db1 0x1a9a5cbc463172d 0x116c3184ba397f6 0x1ae4c0806a97f7)) (q (w 0x79430e80630c41 0xb1c197498183ba 0x17ca69dc52b10aa 0xd5419d49819302) (w 0x2ca40fc435585ea 0x30da0fcc3d30502 0x217c3274d3d906a 0x11e421c4d3f8d52)))))))) (q (q (q (q (q (q (q (w 0x9447c4d418542 0x297c5d2827291f3 0x1bbc2508b3c94bf 0x1bb4403834f09da) (w 0x2cf62fe89330d3e 0xd2104c209040d 0x11a46088ba58046 0x1c5628d438dca)) (q (w 0x8cc47f4d45800a 0x3860fb80e091ff 0xc3a6a3c4a114e1 0x9ca187c3ff099a) (w 0x25c2594c6611652 0x30966128111166a 0x1b9a6a4c07d06e9 0x35360318d4b88ca))) (q (q (w 0x35346a7cc7d0069 0x191402d83229a9b 0x3546031806d00fa 0x1bbc37584e309d1) (w 0x138e1ba898b05d2 0x168c61b82e318e1 0x1b7c1a384e31072 0x26c063809d0bfa)) (q (w 0xc54441808f0186 0x10bc14a842100b6 0x1b746a8810b1796 0x27603186bb0542) (w 0x30ac0e281e9180d 0x82c2fe817d00aa 0x1b8c297851312de 0x32f2271c12500c6)))) (q (q (q (w 0x62407a8ce3186a 0xb9417486eb093a 0x1914271859d06ea 0x10c436e8d51013a) (w 0x1aec37182950542 0x2f2c098802302ce 0x27146a680630216 0x138e22f86e8813b)) (q (w 0x30ae461806318d9 0xc0028d451479 0x18c6a6809d1856 0x30ae0318d42813b) (w 0x1764260845f18ed 0x5f4376848b0b92 0x10241e68b35039e 0x25c45418b7f039a))) (q (q (w 0xba400180051856 0x27401a81fb0dd6 0x31aa59ac0630586 0x1b6c01a8b351186) (w 0x1fcc04a80630dba 0x2cd603186db013a 0x18c1ec894912fd 0x27459a82c303f6)) (q (w 0x182a04ec0630db6 0x149c4b7860d08c2 0x1b412988950ace 0x73c63f88df03d2) (w 0x4bc5a28a3892df 0x30644b7810b1796 0xf644a480230216 0x25be16181fb0fe6))))) (q (q (q (q (w 0x25243a984610ead 0xb0c0fd87f307b2 0x28e44b781809473 0x7ec3f983d91292) (w 0x25245ce496f8586 0xd40fd83d91473 0x254161809d12de 0x1dc4118863092df)) (q (w 0x54c05084ac9833 0x8fc1358b690432 0x7340918b63083e 0x27140018b7f0862) (w 0xf9408888c313e6 0xf6427584ed12e2 0x10b416181fb1292 0x18c2768177138a))) (q (q (w 0x7ec4a483d90fe6 0x133c0e040a18586 0x94c1748a4c82a7 0x1dfc3bd87390efa) (w 0x10b63ce85d082ef 0x122c24382e91519 0x16541b744ad885a 0x1d3458682e904a6)) (q (w 0x34f2256c4ad0e7a 0x1d2c3c18253068a 0x12b6256873b0f02 0x12b427c845f02ed) (w 0xa540e681cf02fa 0x230c4e2800316fe 0xd401580a102a6 0x25241e683d90fe6)))) (q (q (q (w 0x7ec04e811112e2 0x1c7a050c96f0586 0xf6c398875d16ae 0xd14195415387c2) (w 0x2d6c1c48d0482ef 0x1ccc3a187670ec6 0xb4c0c389e2895b 0x61e011810b18fe)) (q (w 0xe242348d090edd 0xd45738c5b18b2 0x13b427984ad030e 0x73c16181fb09f2) (w 0x4bc076817a895b 0x42c5e5818702ce 0x12b43c780630046 0x25bc04e802b076e))) (q (q (w 0xc46e40a18142 0x7340918b62830f 0x304a1dbc3e50396 0x13ac4e6886f0d1a) (w 0x2d84138834709e6 0x3d45d48b951556 0x4f4568802b013a 0x12b6011810b0142)) (q (w 0x22fc692887d0961 0x12c41718be4899f 0xb3a258cd25099e 0x244258803d003a) (w 0x35c0be8907048a 0x2d0c0e383b509d6 0x18c256811f02e2 0x28409e8ad1013a)))))) (q (q (q (q (q (w 0x76011810b02ce 0x8c0b3806302f5 0x2b44279810b01d6 0x28400e80230216) (w 0x763c7810b01c2 0xf640987910f35 0x24632a85e90e69 0x134206bc2890775)) (q (w 0x18414488cd000a 0x309427984f5003a 0x76030894e800b 0x58a052c3570149) (w 0x386085812f02da 0x18d427a82e30c55 0x2b84315424589e6 0x266c5088302859f))) (q (q (w 0x12b609a8cb48777 0x116401a86250c66 0x12c6318845f08ba 0x133e1c1837f15c5) (w 0x134657182f91665 0xb3a258c45b0961 0x118c312471f89fa 0x1e464e1802a8ecf)) (q (w 0xf0c57d82e50682 0x15b441c883306e2 0x18e4315824f0ace 0x18d23f9c06d048a) (w 0x23c3f984f90962 0x11a431847f38c52 0x1894162836e91bb 0x270c4e282e5139b)))) (q (q (q (w 0xf0c57d83410056 0x159c2b688391066 0x18d427c862b049e 0x278e12286390962) (w 0x185c02783231675 0x17cc127856913ae 0x91431c862b0bee 0x189468386309423)) (q (w 0x117c22e845b0c36 0x2844526c4f90c6a 0x18c44da8a0a9423 0x18d422c845b0c66) (w 0xf4c52949b58c76 0x11a423286310c66 0x284430f4a8d806a 0x18a431d87f313c6))) (q (q (w 0x18e44fa88d88fe7 0x34da4f1c63b048a 0x20cc1e18afb0682 0x18e4315824f0ada) (w 0x17ac3184a11848a 0x116c30f861b0c66 0x18d44da845f08b2 0x278c3f98a1109f2)) (q (w 0x1fce23d84008bd7 0x26d60878a8302ce 0x13b41b68a6f0fa1 0x18ac1a284fb0c42) (w 0x278e122863909f2 0x72c318810b18d1 0x29bc508c055027e 0x349442481cf1302))))) (q (q (q (q (w 0x13ec31084ed13c6 0x18e427c862b068a 0x28444c049e3848a 0x28461228639039e) (w 0x2bec00a80290d49 0x20cc1028203065a 0x159c2b6855b10b6 0x284453746a5868a)) (q (w 0x349435288131423 0x188c30c862d0c3e 0x188431584ed0c76 0x91431c84f909f6) (w 0x1254172849702fa 0x2f2230cc9e3093e 0x2ffc07b83f504ea 0x216c3d088110656))) (q (q (w 0x18842b3856b108e 0x13e4315834509f6 0x29bc12982450c72 0xb9430c836d0c3a) (w 0x127c24b849502fa 0x1884276824513c6 0x95c4e143f589f6 0x12565278c3684af)) (q (w 0x18a427c862b0c76 0xfd4015825705f2 0x13b4692836d14de 0x186627d8621048a) (w 0x159c46688391399 0x18641a08253190a 0x1884692836d14de 0x13e445f82e509f6)))) (q (q (q (w 0x91412b82f90c52 0x186627683f50056 0x20e41b782950bd5 0x1864172824f0ace) (w 0x95c17c8629117e 0x13ec31083f50056 0x284412284f909da 0x95e12284fb0c42)) (q (w 0x2604537813f17f5 0x18d41228639039e 0x95c16743f584ae 0xa340048406859f) (w 0x2454245eb945a 0xa2c22e86248c33 0x1872352c635080e 0x1a9407b811112da))) (q (q (w 0xd242f98ae50c2e 0x18e41a085eb0c4e 0x18645418257048a 0xffa2f5c567108e) (w 0x91431c800d125e 0x1a9449784008d4b 0x18e42b587a10bd6 0xb3c1fa824d048a)) (q (w 0x95c22d863487eb 0x44a1fac3f50c62 0x3492089ca83021e 0x18d416784ef0962) (w 0x2cfa167c3f504ae 0x1c7a1fac4010246 0x95e167862104ae 0x116431983d317f5))))))) (q (q (q (q (q (q (w 0xbb431242cf84ae 0x239c23284630c36 0x95c1e981110c66 0x186c67188d685db) (w 0x62423384690c4a 0xb3c31a862f039a 0x186a258c2ed0c62 0x18c4258810b08d2)) (q (w 0x22bc30b42ed85da 0xfc02a805b1302 0x1884122863905da 0xbb6167863509f6) (w 0x494215c42b0c65 0xdec10a82950862 0x22fc26c821d0b76 0x1eec42485d90706))) (q (q (w 0x95c1e686390986 0x13b431d84f90c56 0x188412282ed14de 0x127c167863509f6) (w 0xd143c844b18932 0x12c469244d98682 0x126424f84d91092 0x13e431584ed0c72)) (q (w 0x188412282ed14de 0x1366167863509f6 0x9d416382d50c49 0x2a3442d832b003e) (w 0xbe41bc85670c4e 0x22c04788131a72 0x13e431586390c3e 0xbb453784ed0c76)))) (q (q (q (w 0x18d427d8621048a 0x2a6216ac2e5059e 0x26322f5c79d0b26 0x18a63158629117e) (w 0xbe430b85eb0c4d 0x13b427c86290112 0x9141768a6f0c3a 0xb3c31a84fb0c42)) (q (w 0x1892314c2e500da 0x18c414486a588ce 0xac3c8ca2d067a 0x18a4497c341068a) (w 0x18ac31c84d905aa 0x914167863509f2 0x18ac497863885ab 0xb3c31a824509f2))) (q (q (w 0xa54218842a925f 0x20cc1e184d5099e 0x21242b3856d0b76 0x85c092821d049e) (w 0x95c1e686390436 0x13b431d84f90c56 0x188412282ed14de 0x10ae167863509f6)) (q (w 0xcac16383f104f1 0x134429a86270b02 0x20cc26283c3072a 0x15b4252885b0f42) (w 0x204c42485670ad6 0x24bc215861f1a4a 0x18e4311862d05ca 0x13b431d84f90c56))))) (q (q (q (q (w 0x188412282ed14de 0xb54167863509f6 0x2ccc67d427989b2 0x18841768a6f09da) (w 0x9e4249825909f6 0x18d427c862b04ae 0xb561228639059e 0x187c69288e31025)) (q (w 0x185c67d88bf0112 0x18ec16a806d10be 0xbb4537861d09da 0x9640be84fb0c42) (w 0x18ac12b82790926 0x18e4167863509f2 0x253c59d42d5848a 0xb3c31a84f90c56))) (q (q (w 0x9e424982d50056 0x2cac67d425784ae 0x18e40be81b9108e 0x13b431d84f90c56) (w 0x9141768a6f0c3a 0xb3c31a84fb0c42 0x135a13cc257007e 0xb562c9885b0ade)) (q (w 0x349410b86290961 0x13ec31084ed043a 0x10ae13c82cf0c6a 0xb5417c832d0c4d) (w 0x13b431d84f9117e 0x12641728257007e 0x18e42158849093e 0x188412282ed14de)))) (q (q (q (w 0x9e4167863509f6 0x93c2b688330786 0x29bc27c862b0856 0x13ec310824505da) (w 0xaa127c2cf0c6a 0x93c1a28ae900ae 0x18d427c862b04ae 0x93e1228639059e)) (q (w 0x1e4212bc6a50c61 0xd14574802b00ae 0x9e61a082450c72 0x159c19385c911e1) (w 0x293431542cf99a6 0x2a3c060427984f2 0x2a2176c01f0216 0x13b4054432789f2))) (q (q (w 0x9143d186388153 0x2ce4312442b84f2 0x13b44fa87d08927 0x18e4127842b0c6a) (w 0x10ae3108279048a 0x2be2258c05518ad 0x12c453744cf80aa 0x18e421581cf1302)) (q (w 0x2372258c621048a 0x26040e7861b027e 0x18841228a6f0c72 0x124c31944d18962) (w 0x1eec232846b117e 0xc9c31580a913ea 0x93c258861b09a2 0x2a613c82450c72)))))) (q (q (q (q (q (w 0x10ac0e78b7f14dd 0x2a631082450152 0x2a605484fb0e3d 0x223a122c8351025) (w 0x94447424f8042 0x2c1768a3e84f3 0x6846034327991e 0x56c5a181cd13ba)) (q (w 0x304062808e8857 0xf5a249c05d017e 0x5cc5548d1311fe 0x243a258c13519fa) (w 0x21b418844d1869e 0x2c0226ac129024a 0x1d34094812510da 0x5cc58244d7819a))) (q (q (w 0x4a4066874d09ae 0x1c5c0b98ad8819b 0x33426a806d105e 0x6f2066c65d0252) (w 0x3dc01f82511096 0x135618881691106 0x1dba26bc0250621 0x135423086b71136)) (q (w 0x334376877709ae 0x1b409481250cba 0x33636981ff0402 0x2daa094c24116e9) (w 0x2d7a0ffc1351702 0xbb2100c135196a 0xd1451444d580b6 0x13f427d85a089af)))) (q (q (q (w 0x1606232877489b3 0x1ca2249c0210925 0xefc1a08ab70f52 0x1bac0f283048b43) (w 0xeac1e845bb89b2 0x1e0426184c50616 0x1e8441983c309e6 0x16ec129856b0ada)) (q (w 0x1d7437f82e10b42 0x1dec26c86eb0c22 0x4438a869705c6 0x1d2a008c61105b6) (w 0x4600883ab89f2 0x1a5c008845f0ef5 0xf4653e87288023 0x168634b845f1121))) (q (q (w 0x1cea2ddc00b120d 0x1d2c1a28c37012a 0x160434b46178b42 0x1d2c04a8ad68b03) (w 0x1c522d0c5810b42 0x186e34b846b138a 0x185c2d680a10f49 0x1b443c080ab0e52)) (q (w 0x13cc27687830bd2 0x160439d845f0ef6 0x1bac2d0846b0e2a 0x1ea226cc69709b2) (w 0x186c14e84d90f66 0x1c542c080110ebe 0x2ea008c69708d6 0x27cc38a44d9809e))))) (q (q (q (q (w 0x196c234846b0eda 0x2c22008c6970022 0x422c0c011003e 0x29240b345a1977e) (w 0x186e41486ea8c2f 0x291a313c2510dd5 0xc3f84629830e 0x44314862d8012)) (q (w 0x18ce0ee81ba8c53 0x2d7c22d8d070ed9 0x119c38a46978022 0x445f5876c8d4b) (w 0x4469986a48e3f 0x2a9a352c7290e3e 0x11643bd84c702da 0x1c7e00883d90eea))) (q (q (w 0x1e46621883f1495 0x1dd404b809516cd 0x17023d2c63708b2 0x4ae09584470a86) (w 0x25c223c3970755 0x14a429087a50ef6 0x18dc525822b00de 0x117451545218f06)) (q (w 0x189c32d85210e2a 0x196c52585270ace 0x1e0c36886370456 0x18dc22387828a43) (w 0x8ac5918250888f 0x7641a287c88a87 0x13cc02987810e52 0x92431b874b01b2)))) (q (q (q (w 0x32c42686108b83 0x2bfc08686b50b82 0x220c39d803f1672 0x111c2a1806d00e6) (w 0x1e0c368863701ee 0x1dec0088521004a 0x1cec59c813c8a87 0x5a409288fd00e6)) (q (w 0x9431b86d10a86 0x1dec5ac85210022 0x17060b986268a87 0x2ce439d847312ed) (w 0x4401282d1052a 0x1e0c31b84590eea 0x1cc59c873a85a3 0x1b4416885428c4f))) (q (q (w 0xd2467742d18a42 0x2e4460865a8a43 0x3ac074824319ba 0x26c10e806d0022) (w 0x8ec54b42438dd6 0x1cec5b388408477 0x1e0c23387150542 0xa54676843d0eda)) (q (w 0x1b400883d71616 0x90c11d809b043a 0x6a40d6806a8a87 0x2a9c2e380d501a6) (w 0x18b4100814d0ef6 0x4d404d875f1562 0x1ae2a182430022 0x1ac5b388430165))))))))) (q (q (q (q (q (q (q (q (w 0x18dc10e806d0cb6 0x1ae121823b0136 0x43c1eb82d31275 0x2e40448169001a) (w 0x1ae008813500d6 0x196a04dc7c10dd5 0x2e600880250166 0x249a069c4fd0135)) (q (w 0x34c47240d582e6 0x4204dc09b1456 0x26c4ef40d38b82 0x8060238728835b) (w 0x1dec04d8b730f05 0x7dc0e4409b835a 0x150e0f985728487 0x35600880d50dd5))) (q (q (w 0x28da2b9cd3b0169 0x13430886b50a86 0x150e008803f008a 0x218a2e0c3450609) (w 0xd3c43c47a58342 0xa1435a48358c22 0x1bac12981cf03b2 0x1ad2142c01109f6)) (q (w 0x73c00881d518ae 0x336c00848418c52 0x212e06f80109087 0x16742b78b9f01a9) (w 0xa54150873b0a0e 0x24c0fe8011128a 0x13b422340d595ae 0x1ca445285c110fa)))) (q (q (q (w 0x1dec0b985f10dd6 0x1dd45238aff08b2 0x4404980d507b2 0x80442640d583fa) (w 0x3dc35a85f10dd6 0x1dec0b4889b02e6 0x291c57f8459004a 0x80600883d90eea)) (q (w 0x111e47b85951315 0x1dec3c085f90f45 0x20d444d84ed09d6 0x94223878319b2) (w 0x1a5c3bd44478022 0x1cec22386eb02e6 0x444a282950542 0x18dc2d086110402))) (q (q (w 0x2b5c04d812501aa 0x8e4041830281ab 0x3645e0895c8403 0x13b42c081a50f06) (w 0x1bac31483bf042a 0x80431b81351592 0x1ac55641a58022 0x8040d2823b0776)) (q (w 0x5cc0b8816d154e 0x1db2035c6290022 0x117422d8715196a 0x4409a806b0ef6) (w 0x2bfc01288c280d7 0x1ae008806b148e 0x30466b8b450e29 0x35403681a5803e))))) (q (q (q (q (w 0x1ae008806b0da2 0xfc02d884d0d69 0x940b380f70c22 0x26a06ac01100d6) (w 0x4d4368812500da 0x1baa100c01110da 0x220c41780c501aa 0x35603580110402)) (q (w 0x35431b86270135 0x21b409281350da2 0x3560358011004a 0x35406fc0df15fd) (w 0x35656b806b0022 0x42100c1d90f91 0xb4c52341a5834a 0x7c09a8167001a))) (q (q (w 0x8ee03580111562 0x2fc0d68a5105a1 0x16844368025024a 0x1ac027823b0da2) (w 0x2b5c03680d50022 0x37c523406b834a 0x1ac66440d58022 0x1ca44fe801081bf)) (q (w 0x2dac00841a581be 0x335439d41ad81aa 0x1b44037807d0c6e 0x18443d9835d035a) (w 0x196c3af80b3102e 0x1ca435a80d500d6 0x1e0206fc1a501be 0x249c0d2c4f3050a)))) (q (q (q (w 0x37e06f85270ace 0x4d4457803f1479 0x114c3758163039e 0x4406f8063021a) (w 0x37e06a806b0cb6 0x1db423382ef0e29 0x1a920d6c01101be 0x2204293873b1086)) (q (w 0x196c48581d90ace 0x1b4435a878300d6 0x8ee3bd84ed060a 0x49439d807d0135) (w 0x196c00881651672 0x119c38a80d500d6 0x2d62142c0df0eda 0xf5c36882850476))) (q (q (w 0x116c3bd84670e2a 0x6b406a80df0eda 0x37c09a8a2e81bf 0x35606a8011035a) (w 0x37e29385670349 0x1c5406a806d0172 0x1db422d877b08ce 0x49404d86d08173)) (q (w 0x2e4008816519fa 0x212c06a806d15fe 0x2e616388588137 0x1ac32d80df0165) (w 0x11743bd80d500da 0x1b4204dc09b0e2a 0x1e0c47b8bf71082 0x1d7437f867709da)))))) (q (q (q (q (q (w 0x34c0b986eb04a6 0xc1206ac09b0022 0x5cc375825303c6 0x136a06fc09b0022) (w 0x1d7437f819d097a 0xf0c06f8a8913be 0x34c12982e101aa 0x149c43485670b46)) (q (w 0x196c33b80b30a52 0x1bac237842100d6 0x5c4553819502e6 0x249c04d801102da) (w 0x1cec15089d881a7 0x53418186d100fa 0x26c035865b0022 0x5d206ac0d300da))) (q (q (w 0x57c20280df899a 0x1ca44478a7d050e 0x11bc22d876d0a86 0x26c035865b0022) (w 0x35020b2c03f01aa 0x1f439d8b3902ba 0x1dec069806b0cb6 0x5d604d801102ca)) (q (w 0x1b4409a87e10605 0x1dec0b88aa702ea 0x1b404d801102ca 0x186a0b2c0d501a6) (w 0x8740d18aa702de 0x4409a83030436 0x1b404d806b0cb6 0x3560b280d501a6)))) (q (q (q (w 0x57421d8a7907ad 0x1cec1508b3914da 0x1b44037807d0c6e 0x196c008875f01aa) (w 0x34c036809b00d6 0x57446140d395ae 0x1c7c5238011114e 0x356069809b15fe)) (q (w 0x291c1a085c107a1 0x1dd422c877b15fe 0x57c531416581a6 0x8c523416f911e) (w 0x1fda0bac0d30022 0x3520cac52b10aa 0x5d40ca80b100da 0x5940b787290a86))) (q (q (w 0x1ac32d80110c52 0x1c7c0778a4707b2 0x356069809b15fe 0x89443e83931981) (w 0x20a411289de82cb 0x3bc035865b0a86 0x5cc3758aff0e3e 0x34c3ba84590ef6)) (q (w 0x354368809b0022 0x1ac0b7872880d7 0x34c1ec8a4715fe 0xeac035c0110136) (w 0x48408c84048137 0x1c54683801081a7 0x1d2c27c877b08ba 0xac4095401180d6))))) (q (q (q (q (w 0x15dc1b981430032 0x1ae47b85671072 0x1db404d845b0ef5 0x2b2455d40118022) (w 0x3394666816d1706 0x4340b180630dc6 0x4345e588748137 0x18c09a809b0dd2)) (q (w 0xd243da84c48137 0x1b6c2048b8f0dda 0x101420386450bfa 0xc02a841715a2) (w 0xfc0e7800b00b6 0x43403188631706 0xb1c1b140d58136 0x18c36d8b350db2))) (q (q (w 0x46451f86448233 0x1b6c5a580630136 0xba40a0411980c6 0x46426785fc8257) (w 0x46603186810136 0x301c55d814f1109 0xf4c0c48b190242 0x43403186e3158e)) (q (w 0x18451e40d581aa 0x46406a809b021a 0x26e031868101aa 0x4f404d83d91505) (w 0x18c340809b021a 0xedc61a8b1a81ab 0x1b8c06a812f16c6 0x26c1ec8827021a)))) (q (q (q (w 0x218a06ac0630d02 0xf6464780d50016 0x35603186810136 0x35404d83d91985) (w 0x1ba206ac0630d02 0x1164373411988b2 0x18c011868082df 0x5d404d8c8c82eb)) (q (w 0x624671417580c6 0x22620cecb8308a6 0x5ec090811f076a 0x5d40b3889b028e) (w 0x4860318681021a 0x2ee4322844f0db5 0x17f409e805b082e 0x6ac0f488630dda))) (q (q (w 0x5c455d818909e6 0x59c0a38121033a 0x43437181751136 0x18c06a809b0d02) (w 0x48603986208137 0x11bc22f809b1979 0x180422e860e828f 0x183422c8b9082eb)) (q (w 0x13e422d860e834b 0x69414e87df0c16 0xb74304894d0c02 0xbe451941a59722) (w 0x420d6c49f0357 0x6b400841ab8356 0x8ee234860a835b 0x182c3008c851185))))))) (q (q (q (q (q (q (w 0x183c0d2845b08ba 0x2b1400841a589f2 0x342158c275050b 0xe1c2a540d18712) (w 0x289400842d1870a 0xdce5948b70860b 0x421d5cc630c15 0x11c35943b593ae)) (q (w 0x10c0d243bb8c1e 0x69e1f481a687a3 0x42223ca230055 0x134015444f893a) (w 0xf461e88ba0893b 0x1d3226dc4fb0ef9 0xb7416d877d09f2 0xf0a283c0230e2e))) (q (q (w 0x21a465c425984b2 0x266c01a4543910e 0x1c1c2f486be8b03 0xcba2cac46b0e32) (w 0x26c60845a197c6 0x1f411282048b83 0x184611c8b608bf3 0x186e50484b50e49)) (q (w 0x2c2c54880870545 0x62c27683d71832 0x2dac10a830319c6 0xa8e09a8753043a) (w 0x1da4151856d04a1 0x11ac01a878b08c6 0x15ca151c2c308ce 0x2d4a022c045068e)))) (q (q (q (w 0xb6c5cc430382da 0x89464346278586 0x18de44280108c53 0x196e1488d230f75) (w 0x4217cc2f90021 0x62c00841898312 0x12d625a80108317 0x42259c4b30021)) (q (w 0x12640084497892e 0x126e24d80108933 0xf621e9c3d30021 0x123c00843d988fe) (w 0x12362468010891f 0x4217ac2f50021 0x63400842f785ee 0x19de49c8010831b))) (q (q (w 0x421ebc47f07ad 0x239c008468192c6 0x1a9650480108d2f 0x4235ac7af0021) (w 0x282c00845e58bca 0x1b6e23f8a3e8da3 0x42371ca330021 0x198400843398672)) (q (w 0x1bae51880108cc3 0x4237fc47f1479 0x2654008471592f6 0x1ca655e80108e3f) (w 0x4239dcb550021 0x2dc4008474b934a 0x1d7e5b780108ebb 0x423b6c47f16c9))))) (q (q (q (q (w 0x11fc5ae477593a6 0x1e064c980108ef7 0x423c1cb750021 0x285400847af9772) (w 0x1f865d780108f6b 0x423fbcbad0021 0x250c008481792b6 0x21065068010906b)) (q (w 0x42264c4c90021 0x1a3c008484393d6 0x212e4ce80108d1f 0x42240c4810021) (w 0x225c00843138626 0x22165fc801090f3 0x42448c47f1871 0x11fc42b47258e4a))) (q (q (w 0xbfe23f82fe90af 0x4244bc47f18f5 0x11fc0c9436d86da 0x19e03380108327) (w 0x4244dcc090021 0x2ff400848a59352 0x1e1e3c380109187 0x42148c47f0521)) (q (w 0x11fc17e48dd92ae 0x64623f819085fb 0x42471cac70021 0x102c00841fb83f6) (w 0x46e08d80108817 0x45a472c47f145d 0x1f54008411788fe 0x21ee43d80108fab)))) (q (q (q (w 0x202a473ca8b0021 0x11fc1c0480b88fe 0x4ee09d80108703 0x4247ecd390021) (w 0x4a400848ff9932 0x7e60fc80108253 0x42487c9bb0021 0x351400849279652)) (q (w 0x54e23f8152925f 0xc9a49cc47f15f1 0x11fc267432788fe 0xd561aa8010899f) (w 0x3521adc35b0021 0x67400840d588fe 0x222e4458010833b 0x421b9c3730021))) (q (q (w 0x186c00845878b0e 0x11fe23f865a8023 0x2e6230dc78d0d9d 0x174176465b9486) (w 0x5ec46a8bd085db 0x5a40b387f1025e 0x235600f84f300ba 0x344ff835f01b1)) (q (w 0x2fc60f84f511aa 0x102a06cc01f00ba 0xf5409782131082 0x125a205ccfd1562) (w 0x139610a823f09ca 0x16b436e82830e79 0x1b432d83c3131a 0x43c176839f01b2)))))) (q (q (q (q (q (w 0x17405f83c90682 0x2244a082e5003e 0xa0e00689ff15e6 0x338407a814f09d1) (w 0x1394107818b0922 0xe0c45f840b02b6 0x25041e481170506 0x43c006810113fe)) (q (w 0x2fc5798089183e 0x36606c801f00ba 0x2f44623847b178d 0x3640b387f11486) (w 0xe9427d80d9803e 0x17406c88231486 0xbe415240d9803e 0x8ac2148206829f))) (q (q (w 0x3a0adc0730722 0x3e02e801f021e 0x83e2b388471715 0xa0e30782d90c0d) (w 0xbb639783450e79 0x1cda1e4c5970405 0x170c358440b979e 0xe8441284dc8853)) (q (w 0x1ec05944918942 0xa9e15389c489cb 0x165e357845b0d65 0x1a6435145c389f2) (w 0x196c68385c28cb7 0x13e4359845f0cfa 0x196e14a87148b87 0xc4233ec3d303fd)))) (q (q (q (w 0x1b7234cc5e3098a 0x344439741218242 0x2096039873c9047 0x1b6446ac7d30981) (w 0x23524a1ccaf0e2e 0x209431c48d583b2 0x3f607e81b6904b 0x1d72147c28f14b5)) (q (w 0x119c357494f8336 0x256e1cf864092af 0x1b3a4b1cb2701e9 0x331c35f84f308ba) (w 0x25de0de81bb0306 0xd863a684a106c1 0x2b024bdc13507b1 0xf624c0c0f5021e))) (q (q (w 0xd1418849938fe2 0x43c0b4499586d2 0x15fc3c9499d803e 0x1e4e174852c8aff) (w 0x26724d2cb0d0e99 0xf6408949a9826a 0xd427584ed1352 0x5c45cb8b9a9377)) (q (w 0x76412649c597a2 0x32d44bd840c849b 0x5cc27e83a492f7 0x273600f8b1712f6) (w 0x1d9a474c4a111d1 0x1d9e18b8cc50722 0x26724e9c9a91919 0xbf464a49d78422))))) (q (q (q (q (w 0x15a443483a10ece 0x266c188831704a2 0x87411c81a313a6 0x18220d1c97b13ae) (w 0x1dec5a480f5014a 0x27140b342fd9576 0x30c17e8cdd0206 0x2f40d182470952)) (q (w 0x68e4bd821d13ae 0x5f417489791929 0x174217ec487090a 0x323421182fd137e) (w 0x32bc18883170942 0x118c657866b08c6 0xc4418b84a1191a 0x130c27c899485fb))) (q (q (w 0x1f4c18884a117a2 0x323417e86b111de 0x26a4015897b062e 0x100c26041a38346) (w 0x15ac42d87a10662 0x24ca17ec2530ace 0xa9464a4423809e 0x2dc17e82e505d2)) (q (w 0x118c42940b787b2 0xfc05b42fd9152 0x20c06080bd0846 0xc5c64684a105fa) (w 0x26a4015810f0622 0x273400f897b0346 0x25ec67540b79376 0x264c19340bd816e)))) (q (q (q (w 0xd400f80bd021a 0x349449f86ee817b 0xbf61c88cac8347 0x1d6a211cd0b0499) (w 0x33b401a44a989f2 0x118423487570eb7 0x2eac3b3c3e707c6 0x12a622d84a88fa7)) (q (w 0xd2454c84714ed 0x26bc3a9493f97ce 0x12a61f283e30952 0xf9c1f182a10865) (w 0x26bc2348baa92f3 0x3b41f283e3006a 0x1d4a4bdc0f101e6 0xcac3b3827507fe))) (q (q (w 0xf941f185570b22 0x194c469860887ff 0x6e43cb803f008e 0x312c3e4862f07fe) (w 0x1d0c55d84f30b06 0xb9443d817d0952 0x3c43af85371166 0x1e0435680ed01e6)) (q (w 0x1d5a1f4c3e307d2 0x25e438643ff99ea 0xd467a846b0eae 0x14dc41387d28a6f) (w 0x3c407683e507c6 0x312c3e8475f81e6 0x118c3a9870d14ba 0xf8c67687570ece)))))))) (q (q (q (q (q (q (q (w 0x1d8c25483e707ca 0x160c43783e90ef6 0x1d7c07680f31576 0xfa6279853701e2) (w 0x1d5c23182a70e19 0xf8c1f4897b19da 0x20ba138c3e704e2 0x18bc30486530186)) (q (w 0x106c2fb806d00fa 0xa84399838901a2 0x10d40a58125052a 0x118423387570e1a) (w 0x12a43a183e707c6 0x3cc0768abb044a 0x21bc13886c901e2 0x1d8c07980f101da))) (q (q (w 0xffa068cc6909e6 0x3c413883e71682 0x63c43d42a787c6 0x1fbc10143e981e6) (w 0x154c1b2855d0eae 0xfa43bd818314ee 0xa9c41386ad0b06 0x3443a9840101ee)) (q (w 0xf9c1f283e309e6 0x2aec13886c9044a 0x3cc07880ed10de 0xd143d140d189da) (w 0x18449c40ed83b2 0x3ce03082fe81e3 0x12a43a180d115a5 0x34427d8ad281a3)))) (q (q (q (w 0x9c427e874284e3 0x11a432a40d181a2 0xa9e22f883c84e3 0xf8e3cd807d0fb1) (w 0x1e121f2cc330e89 0x349435d43e78e5a 0x116c39a41a38346 0x75c45743e98e72)) (q (w 0x106e276865e87ff 0x1eca139c0d104e5 0x3444a644a981a2 0x154e06889868a6f) (w 0x3d22c1c0d10d49 0x3441a940f581a2 0xe8e06883a286a7 0x281219cc0d10671))) (q (q (w 0x34455445f781a2 0x18be0688b628c13 0x20d2329c0d11709 0x34453646a581a2) (w 0xa6e068829a8d5b 0x2292364c0d11901 0x3443c3470d81a2 0x1d0e06888308e67)) (q (w 0x301a3a9c0d11605 0x344672475781a2 0x1d8e0688ce28ebf 0x10aa3b3c0d1124d) (w 0x344258442b81a2 0x1dee0688a5e8963 0x421b9c0d106e5 0x3440ce401181a2))))) (q (q (q (q (w 0xc6e068831a833b 0x26023c0c0d112c5 0x11c31940d181a2 0x1d1c22c87488c67) (w 0x24060478789f6 0x1f4e27d83a48f67 0x2fca3eccbb30499 0x1fbe01a8cf508d2)) (q (w 0x2382418cca10de5 0x2ef241ac26304ca 0x1c02437c04d17c6 0x13b4381487b89e6) (w 0x22ce23186f0914b 0x33d2470c3530f51 0x22ce45989279a0e 0x1bc2426c0f71099))) (q (q (w 0x131c0d3494d85b6 0xf4c392888b163a 0x2e9c37a41a785f2 0x20e42e48835034e) (w 0x1c0c0ec82530ace 0x13cc27686d70e02 0x1bec131826109f6 0x20c427c86f71166)) (q (w 0x1d9a0d3c26304be 0x20d2263c3d31262 0x246a216c1d9085a 0x352241ac26304ca) (w 0x20c2445c26304c2 0x98c12f82a10fbe 0xdca418c8b30df6 0x1bc21b9c3d305e2)))) (q (q (q (w 0x69c341846b1062 0x246e1c4883a9063 0x13b429b87030dee 0x295c1a0826304c2) (w 0x21bc37982870f52 0x20c437a88b30df6 0x21be23586f09063 0x69e0d386831062)) (q (w 0xf1e1a283c70655 0x127c4718cb7092d 0x17645ff84c30812 0xcac2c9885b0ab2) (w 0x1c0437b81d9068a 0x13ec27984f90dae 0x1bec1e9826304be 0x1ea2418c6f31166))) (q (q (w 0x1a0c23586f1098e 0x69c323883101b2 0x177a0d3c8b30df6 0xe241b7859d0ade) (w 0x1b5c38086f70e06 0x13ec27984f909da 0x1bac37a826304c2 0x6cc45986fb07a6)) (q (w 0x69e41881a70d7a 0x1b5c380842d0e05 0x69c27d84f309da 0x98c1308ba6834f) (w 0x20c43ae86f49063 0x1b5c12985671072 0x1c0c27c86f709f6 0xe8a459c34109da)))))) (q (q (q (q (q (w 0xbe415087dd123a 0x247448d86f4923b 0x1f2431184670de2 0x1b5c13182611166) (w 0x1c0c27c86f709f6 0x118437d48b389da 0x22ce37c88b312c7 0x10b445983c70de5)) (q (w 0x1c0437b870303b2 0x13cc27c84ed0dae 0x69c131825f09f6 0xdd43018646834f) (w 0xf1e13182611116 0x1bc20bcc40902f1 0xf4c2f8442d85ba 0x98c12f81768c07))) (q (q (w 0x1bf422f868282ef 0x1be2459c1a71117 0x69c37e897988b6 0x2b6c41580f492f7) (w 0xf4c33e81351082 0x20ae1e9840c8cfb 0x117437888419166 0x1bf422c86fb12f6)) (q (w 0x20d62e78835034e 0x1bc441a84ad0d79 0x1bf422c845d0df6 0x20d6459897b034e) (w 0x12b44c0c4590df5 0x22cc4bd81a70dfa 0xfc02e825a895b 0x1bd40a083c70c8e)))) (q (q (q (w 0x994011828b120e 0x1bec161815504c6 0x12b435e818308b2 0x25ec45981a70dfa) (w 0x10b441a859b0b22 0x25ec42081a70dfa 0x26040d386fd085a 0x1bea0d3c1a70dfa)) (q (w 0x1f7443743c799ea 0x9cc14f8a52885b 0x4441428a1d11ce 0x12b60d386a107a6) (w 0x10b6341842d05ee 0xf1c216839b0959 0x153c1e98980885b 0x10b427c86fd09ea))) (q (q (w 0x1bf2216c1a70d42 0x10b437c84f908b6 0x1a0c41586fa885b 0x1bc44bc845f08b2) (w 0x1bf421686f705b2 0x1a8400e894c895b 0xbe421686f7034e 0x5dc4338afa803b)) (q (w 0x12b241ac87b0fbb 0xb54452484189e6 0x69c35080630dae 0x1f760bb87dd068a) (w 0x119c433c0950de1 0x67437c89630df2 0x1bcc25687dd039e 0x1a8421686f7003a))))) (q (q (q (q (w 0x11ac433401d834e 0x7600e8683078e 0x7600e88410e01 0x3d2216c17102cd) (w 0x269c27687290312 0x1a0c1e9819d163a 0x1a84231846b0df6 0x13e437b44ad834e)) (q (w 0x13cc25686f09083 0x20c44448176895b 0x1bd4381884110cf 0x1bcc2798701003a) (w 0x12b627684ad0f52 0x160c2bd81110509 0x69c350866109e6 0x194a330c4ad003a))) (q (q (w 0x218c09c813b0352 0x4e20d4c18901de 0x12dc513819d0276 0x6a419a84990632) (w 0x1a8209cc0ef0312 0x1eba09dc1a718fa 0x43409d8697066a 0x12e42318cf50de2)) (q (w 0x740d386a10272 0x4e633086fb095a 0x210209dcb8d0e75 0x204c2b388391062) (w 0x73c0b6813b0d7a 0x1b5c086819d02c6 0x1bd40d386a100c6 0x4e467a8703003a)))) (q (q (q (w 0x13b427986610df6 0x1bdc433887a8273 0x1bd4276870309f2 0x1a0a00ec6f3003a) (w 0x119c23486f111a2 0x7600e81390df2 0x69c350845d03f5 0x153a09cc01d0dfa)) (q (w 0x1a0c37d81a987a6 0x116c22f84590df2 0x7437e81a70d42 0xb2c56843198976) (w 0x323c421814b01ea 0x1bec1e98481021a 0x117c22c86f90d06 0x1bf40d386a108b6))) (q (q (w 0xc643808139003a 0x98463241398de2 0xb7409c414b84c6 0xcf200ec01d0dfa) (w 0x1bfc4a0800d022e 0x17c00e80850106 0x246a09cc1a70d42 0x1ea437a87030682)) (q (w 0x1bf437c8a7b09da 0x33d422f84690df6 0x98c13080250d06 0x4e4407894d0597) (w 0x1c0209cc1a70d42 0x2a1c5c781cf0fba 0x1a0c08683270606 0x11ac37e86f90df6))))))) (q (q (q (q (q (w 0x7422e846708c6 0xb7637981a70d42 0xc560d383150d41 0x1a8403189830dad) (w 0x143804319834e 0xcac2c9856f0632 0xc5406185ff068e 0x98c12f82dd0de2)) (q (w 0x4e437981a70d42 0x13b437e41398dee 0xb2e165888e85bb 0x218c341846b0de2) (w 0xc560d386a100be 0x13b438183971069 0xc66341845f0dfa 0x1bcc18c805b10c5))) (q (q (w 0x1a8409c8623062a 0x185a18ac6f7034e 0x4e408581c503d2 0x9405f845b0dfa) (w 0x1a84234868300b6 0x4e623386f1034e 0x4e43a1817117b9 0x1bec3788683004a)) (q (w 0x118423384690dfa 0x4e60d386a108b6 0x4e609c83150df1 0x7dc51b84f31115) (w 0xfc1a387010bfe 0x1bcc12d832b02ee 0x69c350826304be 0x1a0c5208a3682e3)))) (q (q (q (w 0x17c16586f108d6 0x1a8403186d702e2 0x2ce437a405f834e 0x94441806d06ea) (w 0x1bec378868300b6 0x1be4230846708d2 0x15bc2c8859b00be 0x5f424585d10b9e)) (q (w 0x98c13282610272 0x1bdc00e81a70d42 0x263c250887a80bf 0x98427687030712) (w 0x1bdc00e826304ca 0xa8458589388273 0x741eb81390dea 0x118437d845b0dfa))) (q (q (w 0x11a434184670de2 0x61c0d386a10df2 0x4e637c84670de2 0x52e02f814b0c8d) (w 0x1b40bbca790d59 0x14bc52580b30c46 0xa8453d81710b26 0x17c323814b0dea)) (q (w 0x21bc35e81390dee 0x1a843ef896e8297 0x2820b8c2a1034e 0x5c437841f794f6) (w 0x5c60a5813908d6 0x1a8212dc2ff0039 0x1bc412d81a70142 0x5c60a5817108d6))))) (q (q (q (w 0x191c41883b90b39 0x5c401f86f700be 0x1c0c22f82dc82e3 0x7dc37a417182e2) (w 0x52c23586f102e2 0xf1c09c81a70d42 0x285c51b414b82aa 0x69c350805f0c8e)) (q (w 0x18c36b8a410272 0x52c34181a70d42 0x122c2e8856f0a5e 0x74131826502fa) (w 0x2e0c01f8a12803b 0x17c323801d10c6 0x69c35080630dae 0x7609c814b0d06))) (q (q (w 0x1b243ef405f89f2 0x117c02f86fc8273 0x341c37c405f8d06 0x1bf422e845b0de2) (w 0x7602f801d09f2 0x17e3a784f10dbd 0x160a0a5ccf701e9 0xce44ff826b05f6)) (q (w 0xf4c27c84f5061e 0x2cfa0b8c4ef050a 0xf4c22b80e9001a 0x2a4431b84f9001b) (w 0x13bc27a83d302e2 0x9f414e8272834f 0x3ef 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950939722170378),(2,16711803063),(6,5111781310924000487492665816440946),(7,127008022847647),(8,76171477279255118063509618),(14,67),(21,1753174),(22,846853145309220565352855535686),(23,34456821090472030252523530),(24,30226576958603992139784202),(26,1425454),(28,74961665934843113161072789),(29,7969952807728763314326),(30,37782289463144991978414102),(34,436896997912600601),(47,123153624596544),(49,1581239),(51,995415378846400626),(52,65289853522526062886723734),(53,20771459326486016481161409988254851098),(56,8043618172539943247899),(63,14942272563558670942235),(72,69521278119894782357020731),(74,15772377295),(76,8707921672962785788108),(77,127005874454574),(78,117661637206080),(79,14430052505),(80,117661637238967),(81,7600770169994775822358),(82,554661820739554943554306932761),(83,9150666051479267893455),(84,1277980),(86,2213875024314985824278),(91,41210753635845696407498759588218298414),(92,3247018813574862856218),(94,69823362131476081516896302),(102,74962034730069009176444955),(103,131953543487662),(104,8892371074009718390943),(105,127006882013353),(106,1040432126954569774),(107,14430101663),(108,118210050777247),(111,131957033476273),(112,1085470326815842477),(115,14905419600110310195234),(118,4464621025927757307959),(120,968376186748395635),(121,981902930159788147),(122,12081004712),(126,767611684168065468537604784168),(132,1040432130981044275),(137,1117024664487215279),(139,119861331779699),(140,131954281111616),(141,842273745968218226),(144,8043645193032022056987),(148,9334894775044075135090),(149,19109802617489906722472713629464903711),(150,10994736881380184383498),(156,8671010169867034353871),(157,5111781294903814681997194361651314),(158,1053944579131490446),(159,127005942538393),(160,19109802617489906538005272892369387551),(163,105565398114368),(164,851283145722814619),(165,1121499123834847404),(167,8634062633025789968498),(168,7600923336363443945494),(169,1666451723256750181),(173,940939013525403961419945697309),(178,960679253107103762772136566843),(183,128655746277440),(184,8671010169867101323378),(186,131955221004312),(187,8523382164185217736858),(188,1693488165703065656),(192,128658297241686),(194,11289920815357093109778),(195,1695895),(196,100617462112370),(197,102816485367922),(198,102816619585650),(200,6936818044912748806259),(201,8523413677836462268531),(202,10589363421503380185110),(203,2312442301262406305528384630046738),(205,14564114486),(206,8892371076209278574706),(209,1135012671697158205),(210,123709487775768),(211,8671010169867101094002),(212,74962256311735307723989106),(213,777500097263769103972054827067),(214,777492843671939859775008243771),(223,131956428505135),(224,1121499123901980838),(225,846816881224440323224990384150),(239,1441220608355999797),(240,6863017558368784269427),(243,4612208489316584456252),(246,66196141802114400809312278),(247,11585046203638290464813),(248,9298140883638609731611),(251,8671010162719537586375),(252,1058472920455127154),(253,102816619053134),(255,9298240006267967332527),(256,37783396411920546150146077),(260,37783211921946417352228890),(263,11843327641718031310870),(273,7600923335263932358715),(282,708177872841491411419981119575),(285,126454038126616),(287,1139535512979595432),(289,1121496924475826326),(290,1589839392301080632),(293,2398346976348290105366),(294,1441218405574606903),(295,127008023109791),(299,126457662898204),(300,12987453666284765192284),(307,1805998431794724930),(310,128655813328992),(312,126454440779806),(313,14228750536),(315,1441288232415461441),(316,1040449725315539103),(319,13893181582),(321,1080987066072424472),(322,1058472919313989746),(327,127008157278374),(328,9298276019114752237646),(329,292764765795901465),(331,4612167953620597465117),(332,12175328513094859710474),(333,8302021240799134081227),(337,1927667096901771329),(338,1053962723422486682),(339,123705661710366),(342,3911160149773885464586),(344,1058472917166080071),(348,121510666289355),(350,37782326473739374294351901),(351,194071923007543),(359,436943330768375441550184389349291197915186),(360,14315123814493904920642),(362,103670001262959567227592760),(374,9150593986729276547159),(375,113811735838895),(376,1085496717980950733),(378,118211795902578),(379,120410819158130),(380,120410953375858),(382,104576695600647841765367834),(383,981902930159517811),(385,1085496714558021798),(386,1017933926738837618),(392,136355147006072),(393,113260301795358),(395,138554170261628),(397,1013431426891849943),(398,414381198799003674),(399,131956093870254),(400,19109721485375914416294164928947306530),(401,113810125045910),(402,963870386419859479),(404,37783396497493888617611320),(409,977399330801049742),(412,74962256311735308865028210),(424,8375664079363223412878),(425,136903762043084),(426,968391028141899890),(427,1008923974476701785),(429,120410952818802),(432,5030592216626389161989586519777305),(433,396364600662286361),(434,126035128903319903525101618),(435,309521584070553912365539541018),(436,128657894522976),(438,9298276030114566692978),(441,8892389116448727556210),(443,8486484144393913065499),(448,986405979695562867),(463,12215115830),(464,14020088512500852293692),(465,121510733349021),(466,16107962574),(467,2066283055127776673814),(468,157788039290905),(469,126457662865432),(470,571983612963129057768741756954),(471,6899906540717217112215),(472,3394610782210705539094),(473,113261912268854),(474,1032479775902164654429017956383),(475,8597025012095827361942),(477,8855256894083166822423),(478,175930249584669),(482,16980426958),(484,37783211994004011390222378),(485,123159128227894),(487,194620672491619),(488,1013393482733314071),(489,129208120270962),(490,15705358563),(491,15436898419),(492,15705333875),(497,3357676757270472679446),(498,128658297323616),(499,9298276029016866521177),(500,131956832157786),(506,9150666051479267647654),(507,13651113095330674655303),(510,14351864159359312584731),(511,292764214429425686),(513,1040455769877454919),(517,131957100593242),(518,127008761307311),(519,1621357445551800360),(520,1445719259778662482),(523,118209782366383),(525,132501755363358),(526,1117020816129196200),(527,1117024664621220008),(529,36573585126071831024336951),(531,16712073422),(532,131957100298294),(533,6752305564330484818070),(534,1085463728806477966),(539,14942425704640249831490),(543,1292580927314640918),(544,118761685901495),(545,9298240006267967209515),(547,157244524519455),(548,1117015863091470423),(551,124258908258418),(553,1040432681274704047),(554,1085495067303870637),(555,1135039063399170220),(566,14905473672996545216558),(575,41875712444610676883501047702744580152),(582,134705409843314),(583,134705409581170),(584,517249969361716922252418954640480748929052),(585,8043748803869656170655),(586,4612122917624928018488),(587,134155586650226),(588,134154512908402),(589,1099002567986659442),(590,117651435413527),(596,119311441690777),(597,7626493056676983223126425174900802),(599,277331515939561726010775109666),(600,76170997641370311213834382),(601,139104664068210),(602,134704470073458),(611,8892389116448593272946),(612,9298176929482153582706),(613,32040223946947669793529866),(615,837770147750158451),(616,37783396443450693088903193),(618,102816619552927),(619,12987070844371909402653),(620,87971601793177),(621,136352394838128),(625,131954280759343),(626,157236269932555),(627,10552519497145680912406),(640,1751936541212688394),(641,13892903054),(642,14315123789751604543522),(643,136351187067000),(644,1823994135250616330),(645,1842008533760098314),(646,15089887040847405711394),(647,3449143),(648,3514655),(649,3547451),(650,37782916774058281973399612),(655,3547417),(656,12618117929805699014681),(657,309512818472773875027528622106),(658,3547421),(659,3383583),(662,12618009843415447429145),(663,3547423),(664,14499591230488700059682),(665,1950127362490720312),(666,1769969634775760962),(667,123709622509772),(668,14462751815227515977774),(669,12282306713),(671,262473513392659557448776220682),(673,126035128862779262621941786),(674,3383599),(675,3186995),(676,3219763),(677,1747451636638908482),(678,175926222970921),(680,3187043),(681,7933050324479871901896),(682,4612208489316584267836),(684,3547447),(685,3383611),(686,3416379),(687,3187015),(688,173179188764703),(689,13872496542762679066649),(690,29058670652),(695,3547457),(696,1787984033285242946),(697,396364601266266134),(698,1824012830304206914),(699,563009333223759931),(700,16979836958),(701,1040451374918820039),(702,1837523629186318402),(703,2332717292293651395036583345496090),(704,1058448728715903022),(705,76171477279255118197964914),(706,3187019),(707,131956630732914),(708,3187027),(709,1288077325875011610),(710,34760011924706101771714630),(711,102266997989527),(714,76170370343981557553160223),(715,131956831862838),(716,37783396492990289057349692),(717,3514715),(720,3247018808627060531222),(724,113812742463647),(725,1441187618846343197),(727,252231819058208793),(731,33853944816845430664478764),(733,1058466322848080014),(734,1085496716705767594),(735,7707625169460437423101979533148226),(736,927847088636035118),(737,15100985398),(738,2454431560583041301546289728946210),(739,1085496717511073962),(740,3383667),(741,3416435),(742,3039519),(745,15503999183),(746,131956831297633),(747,14698537165),(750,117580653989884650916036686),(751,11806479223652350386231),(754,124259109585010),(755,391843957598208031),(756,562999985562935327),(757,26599578134321574636347423),(758,12618090910408166268950),(760,127008761372879),(763,8523382168583801094294),(764,94905288935630121780789279),(769,1058472920455176306),(772,106114953126063),(776,8375673092609590755485),(780,15503999127),(781,8855301948774091194429),(787,15436873807),(788,37783175050993310903001119),(790,129205167054999),(791,842273747646120104),(793,11437526309087280939033),(799,1117015867252736089),(813,76171182131349938307481675),(821,4612208495362153349176),(827,986406529451376754),(830,8855495628299160641650),(831,128656686366774),(832,1017933926604423282),(834,113261911916591),(835,1058466322848276639),(836,128657491607642),(837,12618090910408166268998),(838,4612122917624928018491),(839,1017933376915914866),(840,37783396492985339442855992),(841,15089733922307694649371),(842,131953609793590),(843,842273746773524594),(844,130573139157396080288268344),(845,106394770402113085169139809),(850,986406526230118514),(853,14942272563556993196059),(854,986399382491603098),(858,1058473471284658290),(864,8265105217604838694970),(872,1062978720179503218),(877,1040433780786192499),(881,777500097263769101223275757627),(885,8338914727845095194738),(895,837770147146154099),(902,6936818041063652671602),(906,76171182131349938308202610),(909,8043744286519219970071),(910,132503365943350),(911,1121520564580032626),(912,87421711753262),(914,1099007517198532722),(916,9298276030114432434290),(917,11437733493362508881970),(918,9298167937122211668057),(921,69823546729544850863652978),(925,76171477238698530483658866),(933,129208187412594),(937,8080516178031825715357),(939,98967926169768),(941,1062978719843835950),(942,120411020517490),(943,72844680538322124993282214),(945,132503232192687),(947,1058472920589369458),(950,9298239943588489093232),(954,102816686727282),(957,1058466323519627468),(960,1049437680969285774),(961,846779546565165170),(963,128657894416480),(964,1117024664017289336),(965,16108011726),(966,8855301932278463569979),(967,16108011694),(968,562982392370028573),(969,103367400765086945107173401),(970,9150621011629736509529),(971,11437373169657520209951),(972,9150666047626010296409),(973,1288079525166702614),(974,29058670648),(975,19260776504),(976,3449209),(977,544997683224911928),(978,8523229028602338467990),(979,13825916982),(980,14497276111),(981,14430101593),(982,8264979067335235330075),(983,1098993770350174322),(984,131956832206944),(985,91819892490382),(986,1017928976990388338),(987,131956832067782),(988,34760196396652087829258262),(989,4464634536726975152184),(990,1013428126947156118),(991,8486484160886587252763),(992,562985691508981786),(993,2892063),(994,23689682966),(995,3088695),(996,4612122915974116999197),(997,131956831207521),(998,131951999328286),(999,25300574264),(1000,544999332492353592),(1001,15034073281),(1002,102816619290738),(1003,4612231017211802386520),(1004,4464503914743447609375),(1005,4612122900030191558685),(1007,127008023109834),(1008,8670956121171934175346),(1009,131957099675745),(1010,10551947485560669921311),(1011,129206509478030),(1012,128656686399546),(1013,29058392090),(1014,238050374803487),(1015,95668115750942),(1016,1058448728514674830),(1017,1085494518957351078),(1018,136354475212913),(1019,8670816494190054449266),(1020,62567150450249943745183770),(1021,131956025860186),(1022,131953878376506),(1023,131956429242426),(1024,139103254822970),(1025,55617339620467223978008607),(1026,157236270161951),(1027,131954281029696),(1028,16108011627),(1029,9334894774494520754291),(1030,127558852591791),(1031,968374535870169230),(1032,11437526296992653131814),(1033,1441220604597854264),(1034,123617277192009961460531234),(1035,986407080079573106),(1036,102266998014131),(1037,2629947),(1038,1445688469694595114),(1039,4611978784842518511658),(1040,62567150454755190760529942),(1041,8265123215508995792923),(1042,9150566931048664883227),(1043,1044962122311065775),(1044,35738154688534),(1045,1058472919918043250),(1046,968361891486441614),(1047,932341340871843994),(1049,3514721),(1051,127008090284191),(1052,3383643),(1053,3579082731499056414794),(1054,123705662242846),(1055,2580767),(1058,8264857495984155508782),(1059,3383607),(1060,4464634531777360658488),(1061,1058472919582457970),(1062,752136875589967894),(1063,131957100331066),(1064,12654984380961251581974),(1065,9298086840439994327101),(1066,3449175),(1067,119861197004915),(1068,3247018808627060531226),(1069,3383639),(1070,309521584070549423609117614102),(1071,3209985700644520189978),(1072,11843327642267988451354),(1074,9150593984536427307062),(1076,3416445),(1077,9150593972441799458873),(1078,932341891634380959),(1080,131955221053470),(1081,15436882126),(1082,113262583488576),(1083,131955221332032),(1084,131951999467550),(1086,436899747295928380),(1087,986391133402873998),(1088,4612095881731566403615),(1089,932341340804694166),(1090,131956630470770),(1091,3416411),(1094,2066283061724846440470),(1095,127008023109774),(1096,7626810007715084128178995918143544),(1097,1085494517078286505),(1098,128658296782878),(1099,71032472508611137922777203),(1100,1044962120432017583),(1101,990912328974811250),(1102,126457662914590),(1103,128656686170142),(1104,1134992872366907451),(1105,8486340029205837258813),(1107,102816485294234),(1108,15237528551280588808230),(1109,113262583087151),(1110,113262583988288),(1111,35737886253078),(1112,8670987648569691291822),(1114,16108044518),(1115,16108044462),(1116,119861331804371),(1117,128657893621807),(1118,128657894260832),(1119,1135030266030686301),(1120,35738154688538),(1121,9335110950026084720754),(1122,27649384504),(1123,20871389240),(1124,544759813427198308464242081834),(1125,3039553),(1126,14430101646),(1127,13893157039),(1128,14430101679),(1129,986375740105891990),(1130,4464634540573453680695),(1131,113811266068646),(1132,4612208486566060326968),(1133,4612208486566060294173),(1134,842273747041992818),(1135,102816753819802),(1136,136903627759820),(1137,1058473471284396146),(1138,842273197286178931),(1139,109413957820530),(1140,13873000950870357991480),(1141,87421510336535),(1142,9298275992726473170974),(1143,9150639008432972570679),(1144,13651153631026661179442),(1145,13892837530),(1146,4464580488031405129753),(1147,175930249584699),(1148,113811198918815),(1149,1116976274834137143),(1150,986354846498824281),(1151,37783138157505163483897887),(1152,11437526291494759424041),(1153,1558296054712647757),(1154,113810192195734),(1156,131956428505167),(1157,175929981149239),(1158,16107815009),(1159,1040451924875460722),(1160,1139543212648317098),(1161,8670987648019868508330),(1162,96216797241383),(1163,136355146301553),(1164,7084369466306188484638),(1166,8670956121173276205170),(1167,4464359791307088150553),(1168,842269349196808334),(1169,96218677321870),(1170,11585073225236054728730),(1171,15503843435),(1172,972895731106177177),(1173,9298086821201158496334),(1174,1058466323049865370),(1175,1058451475145834560),(1176,1085496717980852429),(1177,1116998272919207993),(1178,972895730905194646),(1179,123707943673920),(1180,837770147750133875),(1181,8670987648019868377263),(1182,1058469622188753101),(1183,16107815086),(1185,614080526249628212967766605884),(1186,113813010899103),(1187,118211594494102),(1188,127008761307319),(1189,131954281717937),(1191,986406528108871734),(1192,127007486197935),(1193,13872496542762007986201),(1194,127558852665510),(1195,126456051654710),(1196,117570471175457090184601610),(1197,12214255646),(1198,563003285641371677),(1199,1765472633627656232),(1200,131956429209654),(1202,129207314800838),(1203,1013430326775750810),(1204,4612122917624927969311),(1205,3579078226246335963158),(1206,11437373169657520111647),(1208,127558852665527),(1209,3394610782212584628246),(1210,252231819058208790),(1211,6288057066463505758112884468269078),(1214,128653061644312),(1215,128658297061440),(1218,1288061931101593622),(1220,1040449725517127830),(1221,12765709902292852490266),(1222,3579082731499056414746),(1224,1040449725315334227),(1226,9150639026031869763671),(1227,235848935399449),(1228,102815746965565),(1230,127005338452127),(1231,3911169165216524156938),(1232,307044495029306091031446962228),(1233,396364601467592726),(1234,9298276029017134923869),(1237,4612208495364301086808),(1238,138554572243023),(1239,15571149026),(1240,27649384508),(1241,213862125977699),(1242,132506655146159),(1243,74962256293718160435437736),(1244,12765561280205473407007),(1246,10738720922),(1248,614085967264501865862003212471),(1249,14497276114),(1251,7708093146764150929878369727389722),(1252,262474119626695491017844785186),(1253,4464580488581832212536),(1255,7600743172038122463310),(1256,139098825031710),(1258,10552672637127211860092),(1260,129206173704365),(1261,127008090284185),(1264,136354475917432),(1266,106115422740637),(1267,131956429013022),(1268,11585253399457786454071),(1270,238052656554043),(1271,113810192195737),(1272,113810125070489),(1273,15503843487),(1275,120410079993883),(1276,118207567044691),(1277,3039579),(1278,1040450275608232111),(1280,571996609764109550677930729494),(1281,1085494518957662409),(1283,103916332564659),(1287,127008023134391),(1292,131956429406304),(1293,1819510327638032423),(1294,127008761258150),(1295,127008761258167),(1296,113647550416927178166837304),(1297,157236001693727),(1299,1135043461982617789),(1300,1585335794821431325),(1302,127008090284182),(1306,1540347084392824919),(1307,1040432681274695830),(1308,1053966571511668783),(1309,118761685901471),(1313,118211392954527),(1314,127008090284215),(1321,1058470170803519662),(1322,1080977173152276544),(1323,129206509478086),(1324,1058472920455176397),(1326,1044962122311327951),(1328,1040451924875927757),(1329,1040455773166624934),(1330,16108044367),(1331,227052842377241),(1332,14430126223),(1333,1058470171944542378),(1335,9150404801458388541468),(1336,111829918476942290041921591),(1337,103375185313602399407587406),(1338,8634116677871190270156),(1339,11437499272096421175334),(1341,1058472920723677391),(1342,1040450275608486038),(1343,1044962121573064870),(1344,106394770402106484743479383),(1345,15503999119),(1353,131955221282874),(1354,1080987069697228864),(1356,12617969311018801094687),(1357,1080987069697146934),(1358,8855274911783164182555),(1359,1085496717980688557),(1360,123158188138560),(1361,131956429291584),(1362,131956832206961),(1366,96218006151318),(1367,96218006151321),(1368,11812593834),(1369,113262180704314),(1370,102816149790893),(1372,1058472916629209118),(1375,132504036835392),(1377,123159128309824),(1380,102816753819818),(1381,101716571013289),(1382,391848905736118303),(1383,123159128260666),(1384,837765749569536142),(1386,138552290541665),(1388,136355548954703),(1390,123157785206842),(1391,96217939001497),(1393,1135026963334570077),(1395,126458870366255),(1397,9150566928848098377817),(1398,127005942538399),(1399,106115355115578),(1400,8486466127797655748697),(1401,118209245339802),(1402,37783396492990288990240824),(1403,138553499172988),(1405,1585333595798208599),(1406,138554170458236),(1411,91819959640206),(1415,1080987069697179706),(1416,131956026753114),(1417,106115086680118),(1418,106115086909494),(1421,11812593815),(1423,123159128031262),(1424,1878051626175143962),(1426,9298140884736309698590),(1430,131951998918686),(1431,132501755133982),(1432,13825720350),(1435,120406858768467),(1436,129207314800782),(1438,614076294640189571752417296415),(1439,9150666051479267508390),(1440,8707921672960638042284),(1442,13892968599),(1443,9298240006267967209642),(1446,13651113095329869389874),(1447,132504037064768),(1448,131954348261472),(1456,124806650757288),(1462,13892968618),(1467,10588822942266880737311),(1468,132501754994718),(1469,103367622207080622914215958),(1470,127558852731046),(1471,12349530255),(1473,1040432681274720431),(1475,131956831666206),(1476,1040418382992457758),(1477,11437499272096421175318),(1478,8375664084311025746090),(1481,194069641224223),(1484,126458871267424),(1486,15705358383),(1489,8043618185727237677083),(1490,13892706350),(1496,136354877866097),(1498,777516413555760094553181634604),(1499,15705161775),(1501,113811266068649),(1503,96217939026073),(1505,15053106169082507141186),(1506,14020088509750865256508),(1507,127558852731055),(1509,113811198918822),(1510,123159127523375),(1512,16108044494),(1513,8043618171432042995739),(1514,15436726319),(1515,138553901826172),(1516,1121523314097250473),(1517,5111627768575031500443808665387030),(1519,215511124787271),(1520,12618469225971206258775),(1522,8855446079355061403737),(1523,16107814959),(1524,1117024657037074511),(1525,127008761372847),(1526,9298140900131283918875),(1527,11807051246232075632705),(1528,86742604520875811462660118),(1530,206716307021912),(1535,113643491624268673533354039),(1536,9150512902143969075257),(1537,111829881506892948957519927),(1538,9298212975316300472413),(1541,138554572914812),(1542,37783396492990288788676637),(1543,9150512885652569923662),(1544,126457663193152),(1546,9150422813660022513722),(1547,9298275989428407902297),(1548,9298194926832661831741),(1549,9298275991627162722397),(1550,9298086840441269624910),(1552,9298239962829606887517),(1553,138554572242991),(1555,16108044335),(1556,34759975017706603835285526),(1558,8486367051903113068566),(1559,16108011567),(1560,569499570790385335911064158239),(1562,1040455771018895529),(1563,1585335794821455960),(1565,128658297012282),(1566,128658296766492),(1567,128658297274458),(1568,8486484127351483146333),(1570,1425521),(1571,15705358542),(1572,131956831895610),(1574,9150666047630171045977),(1575,9150593984536695742522),(1576,136355549855864),(1577,136355549888632),(1578,128657893761120),(1579,101167352111254),(1581,138553901154351),(1582,8892168366391250608186),(1583,126456319918127),(1584,623991296798032189960992858171),(1586,409872651033993247),(1587,1085468127255675049),(1589,126456722620463),(1591,126457663143994),(1593,136354877866031),(1594,136355146301543),(1596,6973693518111768363158),(1598,1053956124741918895),(1601,127008023134231),(1602,14497276047),(1603,37783175050993310567456799),(1604,37783396411922745173434393),(1605,1425487),(1606,128656686448704),(1607,1040455772025577647),(1608,571996609764109550677863374870),(1609,113643639274792352479641625),(1610,128657491869786),(1611,228706807717947),(1613,126458468614234),(1614,138553498501199),(1615,11437526317883373985814),(1616,391858252256043039),(1617,132503030800430),(1618,4243142982560129671199),(1619,8855274888140710928435),(1620,7084369463005371957271),(1621,1414190210337841178),(1622,12765664863547799822362),(1623,9150512907648506642489),(1624,12618117929806504124441),(1625,64684246675877799494352927),(1626,127007485976746),(1629,37783396443450692887576605),(1630,131956831944768),(1631,120410416210079),(1632,1747451637511389250),(1635,9150449853955188408377),(1637,8855419042361449373723),(1639,284752808613717738307371589654),(1640,284752808613717738307371589657),(1641,37783174906860530037088278),(1646,1058448728514699406),(1647,8043613682685285965914),(1651,9298167939323516395550),(1652,16711942350),(1653,2040014),(1656,12618009843414642122777),(1657,113811198836895),(1658,1425515),(1660,391848905467682847),(1663,544971292730974230),(1664,1540340479806816278),(1665,120407261962397),(1666,4464634536726975143992),(1667,15503843503),(1670,4543735167950094162212434165039134),(1671,36574286124867380446683161),(1674,8043600154838469697559),(1675,931007081019835655304376189044),(1676,9150422813657874776121),(1677,8043708259925788049435),(1678,129204428857517),(1679,9150449851754554531870),(1680,9150666030035837517881),(1681,9298140911124588765262),(1682,1135009371148263485),(1683,136354878570616),(1684,284753715308100463677694885914),(1685,1058455326389821582),(1686,138553901154417),(1687,138554573111420),(1688,8486322015906839584791),(1689,129207314800815),(1690,9150296712868308394014),(1694,1445724206372970584),(1695,554652149554246349471216975898),(1697,126456723267648),(1699,916113412467674390415538610231),(1701,128655745876015),(1703,1053956124741918766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c427a857b0b05 0xa2c04c425b89de 0x5c41e9825b04de 0x9bc27c87148133) (w 0x69c04c842f09de 0x40c216409984b6 0x69e3e18c3682e3 0x30b212dc6110e19)) (q (w 0xf4c34b803f08d2 0x4ec39d8105006a 0x18c3ba814b01ea 0x2eda082c783043a) (w 0x48c01a83d512e2 0x3d4082813b0e76 0x8e411e87750296 0x41604187830252))) (q (q (w 0x2662091c79f0165 0x71c0e58251075e 0x48c29381cf0ace 0x55404d81350166) (w 0x31e410a4129821a 0x154c20984048277 0x270c1468a2d0012 0x1ab414f82728297)) (q (w 0x283c088828f05e6 0x229c07a41c7948a 0x97e09a8cdd1242 0x19da04fc09f04e5) (w 0x17419142618542 0x2b603e80ac84c7 0x741c383851341 0x1d7449e853684cb)))) (q (q (q (w 0x67c132427d85f2 0x5e60bc8496833f 0x11ac691883b0e0d 0x112c3688295179a) (w 0x13b401a80990672 0xb9417c84cd0672 0x1d9c44786b5067e 0x2a0c5f581f90682)) (q (w 0x7e61e98a2d051a 0x1acc3be85df0d9d 0x12a2147c77f0dd2 0xb7614382cb94ae) (w 0x134307802b14fa 0x22bc359803f0086 0x9246908155116e 0x12cc392430f985e))) (q (q (w 0x30c432a40118022 0xa1218ac7450ee2 0x260fc8009051a 0x8c67a431994ca) (w 0x1dcc18c8713111e 0x23443c543198012 0xcd624f84de864f 0x103a19cc7c315f5)) (q (w 0x11430743758b72 0x20a2022c7490e4e 0xee602683af844a 0x334a1e3c76d0ef9) (w 0x1dfa216c1d70086 0xb1c2d0442f89de 0x83c2d5444b809a 0x22dc04c878e841f))))) (q (q (q (q (w 0x1e2c04c8bd08903 0xffe1ff860e895b 0x29c2259c5e90cb1 0x60c44644b78b96) (w 0x14a225cc6cf1996 0x13412544bb8a86 0x133637486b31a42 0xf0c61b819904c9)) (q (w 0x149c3d085a30986 0x162c42f85378a56 0x1acc3ac8d210a9f 0x14dc44645538efa) (w 0x7428440b18162 0x142e00e850a8a13 0x99a29bc01d0ae1 0x742ba4267803a))) (q (q (w 0x152e00e854a8ae3 0x14d22bac01d0af9 0x742804535803a 0x600e80008a03) (w 0xc822bdc01d0d55 0x743494321803a 0x12ae00e84aa8afb 0x16da2c8c01d0b89)) (q (w 0x7421b45a1803a 0x16ae00e8bc2886f 0xff22dbc01d12b1 0x742df43fd803a) (w 0xbe00e802e8b73 0x330203fc01d00fd 0x740b245bf803a 0xb4600e82d082cb)))) (q (q (q (w 0x237200ec01d0921 0xa243db4105820a 0x17160be81b88923 0x12422e7c8d10069) (w 0x19f45e843198632 0x322c18c84918f16 0x51a18cc3190e26 0x24c5e9414780c6)) (q (w 0x1c605580708bff 0x1b9a05bc0d9016d 0x1152308c6571182 0x10fc2c54455883a) (w 0xe5c46c443f809a 0x347c686865c8c2f 0x18de23286b08c47 0x195a323c4f30cb9))) (q (q (w 0xbe41be465388ca 0x19861728c648caf 0x13cc07489d908a9 0x9a42de87df026e) (w 0xfc4144137853a 0x130c24181b888ab 0x2fb405945bd83b2 0x42c14288728cef)) (q (w 0x42c37f8023000e 0x4ec07a467d8006 0x42c0708c670ebe 0x1b4094887081c3) (w 0x5340ff821907ae 0x7c56580f509de 0x3844a587d50046 0x4d40b180630006)))))) (q (q (q (q (q (w 0xe5bf810b0cfa 0x59c0e5811f01e9 0x59c031894a81c3 0xc3f88ad101c2) (w 0x324a070c4f90216 0x3464369879d0bc6 0xac2fd86d509ea 0x349c21884068253)) (q (w 0x1b439e81870702 0x259a09dc03f015e 0x32c411a863b05ca 0x101c57842359926) (w 0x1804218869108ce 0x18540c38381044a 0x1b409d82350c0a 0xfc3cd80af130a))) (q (q (w 0x324c32f42358056 0xac11a85f50cba 0x149c42d87a109ea 0x2c12985670ad6) (w 0x16c03080550252 0xc3f8816901c2 0x207447b42358216 0x61c1d54407844a)) (q (w 0x80c0f2817d1706 0x159c293855b0276 0x49411288f7015a 0x1e12056c1cf007e) (w 0x34d4056861503ca 0x5a4094823509ea 0x16c03080550016 0x42c00187f101c2)))) (q (q (q (w 0x2b404e85c0815b 0x384030815500c6 0xb4c43940ad89de 0x2c05682850006) (w 0x183a001c0e10216 0x140432c8041177e 0x186c10f85050b6e 0x92433a87590d9e)) (q (w 0x80c00a82048083 0x3864308250815b 0x4a60eb80430971 0x4ee66580e10d9d) (w 0x1d6429885170025 0x87c09481d50cea 0x4e367813b0442 0x4a61148cab09c1))) (q (q (w 0x20cc1968b370785 0x8d62b3856d10b6 0x1ec1c384831319 0x151c2808267030a) (w 0xc3401b85190a36 0x9e0cc8065004e 0x158c0138a670a39 0x10c2d789970bc2)) (q (w 0xf4c3da4027869e 0x66601f81bc806f 0x10242508a5d062d 0x211c2ec84c50986) (w 0x11741e3426787b2 0x329c359430d8522 0x120e51b8034878f 0x1b621f7c3ef090d))))) (q (q (q (q (w 0x12e6112807d063a 0x348c5eb84671881 0xe244d68d228a03 0x1e9451b45179622) (w 0x204448a820a8a33 0x14760ec86b88a37 0x247a298cd210245 0x206c12645478306)) (q (w 0x16dc16845af924a 0x19ec3b2851109ca 0x343c2fd45c18712 0x2d22f0c6d3182a) (w 0x144416b854b0b6e 0x186e2b682528beb 0x152a28ec51d0245 0x114c01a455f8abe))) (q (q (w 0x1b7403e86ba8cfb 0x1a4e68380348d07 0x220d2c1a50c0d 0xcdc14246a190ae) (w 0x1aae27d8878866f 0x1af648089c9090d 0x23c2364c28104e5 0xcfa368c37113f6)) (q (w 0xd208bc33d022e 0x47c3ab46d7827a 0xcfa08fc16702d2 0x1f8a199c33d0666) (w 0x9d4667433f89f6 0x12621e0c3c105a6 0x15640dc45c58b8a 0x6f60c181bc8de3)))) (q (q (q (w 0xd2379c16d0069 0x337401a412f825e 0xf8c164843e8deb 0x1cf438b82e900fa) (w 0x1f942e68d468593 0x17365ec8034887f 0x1cf237bc5710b61 0x2cf432246f98bda)) (q (w 0x89434846fb8dbe 0x14046448bd68dfb 0x1c0e1638cd08e03 0x31ba122c245186d) (w 0x44c01a47018e02 0x2c43d08bf48e2b 0x1c9e3cd807d0a56 0x1cee1f883fb11e9))) (q (q (w 0x30dc5fa819f12a5 0x168c2ec80650786 0x33c42c9885b0a3e 0x3dc1584065808e) (w 0x97e12f8034833f 0x8f612d823d0e19 0x1a2a12dc5110169 0xba4250832107ee)) (q (w 0x168c2e4885b0712 0x16f419642b1986e 0xcb63d0850f10aa 0x25ca1fbcbdb0d85) (w 0x22b228fc2e90712 0x268a2cac0350b2a 0x16242a545bd85ca 0x18c1d9468b805a))))))) (q (q (q (q (q (q (w 0xfde1fb86c48767 0x1cba0b5c16b1a39 0x159c48547438f5a 0x1d7643588ae8eaf) (w 0x313c1fb47838dbe 0x215419686f887ef 0x245a0e1c8550386 0x26da37ccc4d068a)) (q (w 0xb441d841938326 0xba403e876105a3 0x21941768345009a 0x1f1c53b47a58056) (w 0x6f23d6c409098a 0x89433341bd809a 0xd1425082b103ce 0xd145d88c4c8f6f))) (q (q (w 0x1f1e0268c288f87 0x1ac23eacc750edd 0x34c402687dd88c2 0x5b455a47e3912a) (w 0x60008bde82db 0xb2602682c90da5 0x206e11285af0b85 0xac2418c8cb11ed)) (q (w 0x47c51b4835868a 0x313c4d586d49083 0x1f92421c6c50d86 0x215e1c483398672) (w 0x2a622a7c1d90a9d 0xb541ca80790062 0x76411284230496 0x1d5e293875690c3)))) (q (q (q (w 0x218e3bf84590ef1 0x15cc385866910c1 0xc4433f87e9009a 0x15ce1898995191a) (w 0x2182433c04d0f4d 0xb942274861868a 0xa8e1518c1090df 0x1d82439cb771445)) (q (w 0x1464420487b97ea 0x163c3944519821a 0x26d22c7c3d303f2 0x894492472987a6) (w 0x210637686b70f0a 0x139c1d6c03f0759 0xfc37f407180e2 0x22264d2831c89cf))) (q (q (w 0x17e2445c0590dfd 0x14a42ae803d0212 0x35464e81098f36 0x11ac01a8add09da) (w 0x11ac01a810d09ce 0xda4602831c89cf 0x13941a585f4914b 0x317429388330786)) (q (w 0x1b1c48585670ada 0x1aec369869d0cca 0x170430d44e58d8a 0x1ae40c181d9111a) (w 0x170603e831d0712 0x1aa42fac2250b5d 0x170603e85c10e9e 0x1bbc30dc3890639))))) (q (q (q (q (w 0x22242e088ad8dbe 0x139c272807d09da 0x8941d6810889cb 0x13e4272410980fa) (w 0x1f42b08840875b 0x1fa4084831689cb 0xd404d84ed0e52 0x1aa430d86b889cf)) (q (w 0x7e419b87b48ac3 0x2c41d3872d01ee 0x2c63b2874f07a6 0xfc02681f90055) (w 0xcdc01e80b0866f 0x2292058c1d900fa 0x22b22e0c4630586 0x22242b085c10162))) (q (q (w 0x139c56e807d09da 0x13e4161846b075a 0x2bac0f28690875b 0x28da273c73d0c0a) (w 0x1c222accdf08aa 0x149c434801d0126 0x21242b38569069a 0x181427381e51026)) (q (w 0x1cfc250822508aa 0x1cc408684ed0606 0x72038c73d0d86 0x21a42ff857d0b56) (w 0x23642b485af060e 0x12842ef82251092 0x1a9c0ec84ed0e7e 0x1b0c398866d00e2)))) (q (q (q (w 0x1b7464a87290e7a 0xb0c2358035075a 0x4e609c87a88127 0x1c621a6c7ab0055) (w 0x1afc38b86a30bbe 0x222c60743ad8db2 0x17062b285d088ab 0xa5442a8be10599)) (q (w 0xba44028c650a56 0x34fa30dc3450bff 0x21941a2818303b2 0x1cb603e80ab0bfe) (w 0x1a8a3dac3450f8d 0x165411281090b5e 0x1afc68d87170e32 0x12ba420c0ab0db2))) (q (q (w 0x34640f184a90556 0x79c0a287bb045a 0xd0436289ab0712 0x199423787a90272) (w 0xc820f1c4210da6 0x19943628c4f0712 0xfac0f184f90056 0x16320f1c6d30942)) (q (w 0x9d40158389084a 0x298c3628c4f1086 0x33d408684f9191e 0x12840f183d90d9a) (w 0x210435d86d30daa 0x1e120f1c09309da 0x2752116c6ed0bd2 0x295c25486150752)))))) (q (q (q (q (q (w 0x1ea414380ab0bd2 0x1b7c4b486ee8557 0x4e43d483410556 0x17a427c874e8557) (w 0xaac015861b157e 0x1b9c2f487788557 0xf9c2ff802a8753 0x43427c810914c6)) (q (w 0xea42328cf501aa 0x78c11682ab07b2 0x78e04984ed1082 0xd0427c83290d89) (w 0xfda116c6d30f52 0x8b4015804d09f2 0x1a7466386d50942 0x24c27688410da6))) (q (q (w 0xb2c30a422d83c6 0x17d416585fc8557 0xa1c0cd85470556 0x76442f43298f52) (w 0x1cb440d86b90306 0x10fc37743f780fa 0xfde01583f70d3e 0x99e0ec82671021)) (q (w 0x128425f87ed0bc5 0x3dc20482670dde 0xf640c18a6314ba 0x1ea419483410336) (w 0x8b403e84e507ee 0x24c276884103c6 0x1d1c1a2885883c7 0x1c62116c7770d62)))) (q (q (q (w 0x24c35f86d90bd2 0xf4c4a4426789da 0xfde27c86c48653 0x1b3421fcc7d19e9) (w 0x78c1338329095f 0x1b146278c368b1b 0x186e3ce85ad09f2 0x9bc14a86611381)) (q (w 0xa1c53a87df04d2 0x78c133832909f2 0x3944af46618b1a 0xe141c382650a6a) (w 0x1d3c26184c50786 0x13e43b2878507ce 0x4243ce85ad0bc6 0x5540ce809b039e))) (q (q (w 0xea2072c46f07d6 0x1984072803508ca 0x13b413383290b1a 0xd0424a40e583c6) (w 0x1aec36a8cc707ee 0x99614388ce8213 0x1aec36a8cc70c35 0x1ae21d4c0e509da)) (q (w 0x1ae2058c7850162 0x1d941f3874f0a9e 0x22044c5886a8a9f 0x221c4dc89a50a9e) (w 0xb3414a88050a52 0x153c3c2458d80fa 0x269425d87e48a9f 0x169225dc07d0d6e))))) (q (q (q (q (w 0x1aa41c48c370a86 0xf22a1c07d10ca 0x150c0ec803d809a 0x8b42a782250976) (w 0x8b603e858d04ea 0x1bbc37688570dbd 0x13e411684bb8d3e 0x31941728a68845b)) (q (w 0xa1c3ef82d3052a 0x99c27687a90212 0x17a4058410981ca 0xea411680990976) (w 0x13b40f181090056 0x1a42058c0e504ce 0x11ec1768453039e 0x298c41384f90056))) (q (q (w 0x894086807107b2 0x1c639e86c30e7e 0x4e439782cb09cd 0x12fa072c7a9050e) (w 0x73c09f41098f42 0x1cbc27382250d22 0x1cf4072802b05da 0x1a2427c86c3044a)) (q (w 0x31f2038c73f00e2 0x39638380710652 0x1c407283290d11 0x1b74049870709da) (w 0x3dc3d640718162 0x1ea45318a5d0682 0x1a443d5871a81cb 0x13b439f822519a6)))) (q (q (q (w 0x76436180930e0e 0x1b7439e80710d4e 0x57c23e41e38162 0x29d43ef82d30576) (w 0x1cdc2048cf514fe 0xa1c1a084c7098a 0x1f64015415f8f52 0x15ac3d0815f045b)) (q (w 0x13b439f82250bbe 0x1c435381d903c6 0x1c1c36186dd0e7a 0xe94038c0930162) (w 0x2c60388a928127 0x57e2f4845d085d 0x57c2f484ef0e31 0x2c4404980710162))) (q (q (w 0x1ea462740b180e2 0x252c0f0415f8682 0xc01a41e188a6 0x1ffc22f884f03c7) (w 0x48a133c0710d9e 0x31342ff42bb80fa 0x1a8444743a98056 0xea668388b70752)) (q (w 0xaa229c1950f35 0x12ee1a083450f52 0x73c0f044c78f46 0x117c01a810d0576) (w 0x99c05880710752 0x7de18081f683c3 0x78439780710ff5 0xaee2f4842e83c3)))))))) (q (q (q (q (q (q (q (w 0xd40c9800307b1 0x78413382bb08be 0x73c26042bb80e2 0x13740be84711706) (w 0x172443487a1090e 0x23dc2b385690ad6 0xf3439f82250942 0x117c01a819309de)) (q (w 0x78415d873d0e72 0x14c20c9c07104ce 0x7860c980711996 0x57c3698cc70f45) (w 0x5044d987a484cf 0x1d3401582e90f8e 0x21aa15dc6b70306 0xd343d1430185c6))) (q (q (w 0x1f41808122869b 0x64c05881e104ce 0x3b40ec834c83c3 0x1cf439c872f0d4e) (w 0x64c058807103c2 0xd361e8888c83c3 0xea636984ef09c9 0x1ec03b80010661)) (q (w 0xac174858b009a 0x159c293885b0272 0xb0c1f58253109e 0x1c434e8cc70cca) (w 0x6058819303c2 0xea61d481d90b85 0x66c1ac81830699 0x60c42f434d8f52)))) (q (q (q (w 0xea41a6802b0b86 0x64c058800100fa 0x1c6c5c5400183c2 0x102c2b38139108e) (w 0x1a9c0ec86a704a6 0x78400086c30e7a 0x603880b10326 0x1ed401582dd0f51)) (q (w 0x151c2fe84590dce 0x1b7436f81470d3e 0x2c643a86bb0d06 0x217c29484bd096d) (w 0x64e01587c70fca 0x60c22c86e70272 0x21d405881470d3e 0x1ba435d86830dba))) (q (q (w 0x603880010dda 0x404980710959 0x2c627787848127 0x51e194843f0ee5) (w 0x22da0f0c1a91889 0x51c0f082dd98fa 0x51e049800100e2 0x24c03882670d9d)) (q (w 0x7860008099028e 0x61c39381f91899 0x1d243598d21066e 0x51c04980710efa) (w 0x7e60f080010132 0x40fc80990fe9 0x51c04c830084cf 0x1e8a180c00103f2))))) (q (q (q (q (w 0x1e840bc432990ca 0x3dc295817d11c6 0xcdc1d387e510be 0xac03e83d30652) (w 0x7e413380a70602 0x1c404c83d303c2 0x5e60a380930002 0x7860bc8071109d)) (q (w 0x7e618782650069 0x7e40158c4d0aa5 0x24c00080710e92 0x7e60f0807d028e) (w 0x1e8c132c1d90851 0x3152133c7a90682 0xac132832901da 0x1c40fc891704ce))) (q (q (w 0x7e60bc81470126 0xac2668225085d 0xc3c01a8023111e 0x1f40a3809300e2) (w 0x48a0fcc1f903c2 0x7e448b807d04ca 0x51c038817903c2 0x29c076802a82f3)) (q (w 0x1ce404c83d30e5e 0x5e4353840b0e7a 0x40388093028e 0x404c8aa08127) (w 0x5bc04980710dd2 0x603880930dd2 0x2bda038c10d0dfd 0x13b4038803f075e)))) (q (q (q (w 0xb944cf848480e3 0xe841c1809386fa 0x1e403a85c910d2 0x23042b3856900da) (w 0xa4438c822511ee 0x11ac334871709da 0x10841f58071006a 0x24a038cacf0002)) (q (w 0x2cc036807900ea 0x159c2e485270842 0x21a426f838304a2 0x24e11282510ad2) (w 0x156c05680750a11 0x60c2fa822508da 0xeb435187190ace 0xfac16d86690e2e))) (q (q (w 0x5be2848540828f 0x1c42378421028d 0x720a3c4ed159e 0x23642b4830710d2) (w 0x60c2ef87910d22 0x1aa443582250942 0x763a0874d0e9e 0x19a414880930e31)) (q (w 0x13b400e814708d6 0x41b583eb159e 0x10dc2d8401d80e2 0xdf4172848b079e) (w 0x1682038c4210706 0x137c2bb83090286 0x80c16b807110fa 0x1b42ad85c910d2)))))) (q (q (q (q (q (w 0x23dc07085670ad2 0x1c611281830842 0xf74049c50b0b55 0x236403c807501ba) (w 0x12842fa881f11aa 0x7458740dd844a 0x114267893e8287 0x2ac0368a9d038e)) (q (w 0x183a022c01d0002 0x94c0e781e5027e 0xfc05785270ace 0x11ac01a810d0dfe) (w 0x2fa416c801d008a 0xa345104045803a 0x1e5c01f802b145a 0x211c3d0810f1716))) (q (q (w 0x2f9c2b3856b006a 0x1acc690814784a6 0x11416c8ad9078e 0x1802022c143003a) (w 0xaa0bcc1e5099e 0x71e38b834508aa 0x4340e381790f45 0x28b20f0c7170e26)) (q (w 0x23144238b8b007e 0x3b43d1802b0682 0xd40f086a3195e 0x114389871708be) (w 0x7450c8143003a 0x743948c8a803b 0x740d48c8a808b 0xb942f54143808a)))) (q (q (q (w 0xd143598d21006e 0x41e986eb0056 0x1140a18be905b2 0x1ca401a4143803a) (w 0x50c022890883c3 0x287401d8272808b 0x1d9c4ae86250222 0x1804414803f07a6)) (q (w 0xd1411281cf03ca 0x29ca01dc7170e32 0x2bec17282b30abe 0x129442d88330e4a) (w 0x21242b3856d093e 0xd1411283eb1026 0x50c01d8cae8287 0x13b41b987190056))) (q (q (w 0x1c2c1e9800105e2 0x1c241d287170d7e 0x200ec01d008a 0x1b3a00ec01d012a) (w 0x108c35c403b88be 0x334a022c3450b32 0x22c20fcc74f009a 0x25da132c3d3081a)) (q (w 0xfc07b85d10ab2 0xf3419e8405090e 0x104c1ae8a030502 0x12843ed86210746) (w 0x1a7c0c184ed0dde 0x171c04f42678d76 0x1bbc25088c9024a 0x99c1bd82f309da))))) (q (q (q (q (w 0x1a7c0c186ed0002 0x1b405c409f8d76 0xac1a2804d03da 0x35434f86fb013e) (w 0x1bb400080ab1156 0x27e00e86d90dbe 0x112a05cc4a90295 0x1bec05c802b068a)) (q (w 0xa7c45580d50d3e 0x1bb400080ab013e 0x27e00e86d90dbe 0xb1c2a583fd10b1) (w 0x2e4c57d82d70726 0xd14455809b0d3e 0x13b41b986ef0056 0x1b843338001013e))) (q (q (w 0x1b6436f86ed0d76 0x7436f8a55003a 0x13e400ec001012a 0x2e656c8716813f) (w 0x7404f8003127d 0x52e04f8a9281ab 0x26b20f6c6950d45 0xa343de426799a6)) (q (w 0x764133803f07a2 0x1372133c01d0b86 0x89443488d508e2 0xeb414887190ad2) (w 0x13bc13387130d46 0x27c05c801d0296 0x331c67c414b81aa 0x60c0a342678d3a)))) (q (q (q (w 0xac133869503b2 0x35404f80b90296 0x1344638b8a828f 0x99c0a386a3195e) (w 0x35606a814b0056 0x2cfc00680e91681 0x294c14f8111050a 0x27c27781a907a6)) (q (w 0x3606a8001003a 0x340204fc2f7006d 0x43c2b3828510b6 0x2f9c22e8035051e) (w 0x13e4277858305ca 0x1bac0158867013e 0x406a800d07a6 0x67c1984147803a))) (q (q (w 0x159c423885b12da 0x51c3518caf075a 0x27c277858305ca 0x34375802b10ce) (w 0x400e80d507a6 0x72006c001012a 0x25400686d9126e 0x323c01a400d8002)) (q (w 0x3564f685e2803b 0x28dc30680590055 0x12fc0e781e5068a 0x102423180d50982) (w 0x35625083d9104e 0x176c5c1817d06c9 0x71c37e84bf039e 0x89425080d50e22))))))) (q (q (q (q (q (q (w 0x4342768409062e 0x1fa418883d9104e 0x3565db803517a2 0x24e3aa86730125) (w 0x76427680dd062d 0x1fa406a867f0306 0x345e8831106d2 0x3540068c8c81ab)) (q (w 0x66c0ec80e481ab 0xf644a440dd8f52 0x89456686b681cb 0x51e01584ed0f0a) (w 0x1b4c3bb8cf517d6 0x3406a80e507b2 0x67e25087d08297 0x57c66384ed0daa))) (q (q (w 0x52c00680d501ca 0x71e2068cf48353 0x52c07281d90d62 0x99e00683d901aa) (w 0xd1437e8ca50d71 0xa040fc86a88503 0x37401584ed04ce 0x3941ec814b0352)) (q (w 0x22da072c00d01aa 0x341ec80e5081a 0x298425440e581aa 0x3541ec81c68297) (w 0x356072800d0dce 0x39617c80611311 0x2784006843f0eed 0x71e00683108353)))) (q (q (q (w 0xbe44c48b4519e9 0x51c000800d0eee 0x6a40e38c530da6 0x283a0a3c0d5001a) (w 0x35400081a985f2 0x226451a86e2838f 0x1a6457d84090706 0x127c2ad885b1066)) (q (w 0x21242b3856d0ade 0x73c18b82251026 0x2edc01a819d09da 0x3540068001068a) (w 0x51c0e3802b159e 0x345e8800d06d2 0x1b4641824a838f 0x13b418b8225029e))) (q (q (w 0x7e64a782f903b2 0xac2768573062d 0x40558ab303f2 0x71c0a380d5001a) (w 0x345e8800d06d2 0x18441fe8164838f 0x1d543398779044a 0x12bc2768c7d19ea)) (q (w 0x394015800d068a 0x22f2072c0010156 0x35400680e518fa 0xb72072c1c7028e) (w 0x3940e38165801a 0x7e649386b081cb 0x99e17c81871311 0x7641338cf90055))))) (q (q (q (q (w 0x3940e3800d03f2 0x39600080d5028e 0x130c01f849f0b89 0x1ea417c83411312) (w 0x1b9c232809a828f 0x2b0a0e3c0e5001a 0x35413381f981ca 0x1f1457d40d58002)) (q (w 0x8c0ca42818706 0xa041be806d0b16 0xac1a2804d0b7a 0x1b9c3768cf501aa) (w 0x71c34f86df001a 0x35600081f901ca 0x13e45e840e589f2 0x7e627780d4838f))) (q (q (w 0xe6c1ce831b0e65 0x35400681c68503 0x5960728165038f 0x10a2147c29b1135) (w 0xa6e0728165001a 0xb5e00680e5109d 0xb6669081d9122d 0xb5c16c8cd310c5)) (q (w 0x29c015829b009a 0x71c0b283d901ca 0xa3a072c00d03f2 0x1f620b2c7a90502) (w 0x213c6298863044a 0x13e414d81650056 0x3400081f901ca 0x462000c1c701aa)))) (q (q (q (w 0x3437380d509f2 0x24e401a40018002 0x1f40ec812281ab 0x4663ee86ae81cb) (w 0xd14614803f1271 0xfa20b2c0f10056 0x156c28d41c781ca 0x71c2cb41f9908e)) (q (w 0x1ec41f4878f02ca 0x13b4000880118a2 0x1e2c699878e82cb 0x13b40008165038f) (w 0x59600084ed116a 0xeb2140c34b0b71 0x15bc01580f112ae 0x16642f781d9068a))) (q (q (w 0x2f5401a83a111b2 0x2f5c1128d270942 0x5e4348428f98de 0x3c40158627068a) (w 0x8945ea80351732 0x1aba0bccc6f17ae 0x1c6233875100e2 0x60c1f988471021)) (q (w 0x1c3c35189430ace 0x14040bc8071075a 0x2e642508225051e 0x46378bd71a4e) (w 0x1cf2038c46f02ca 0x1b4c3c28225190e 0x81c4fb84e082f3 0x159c2b4855b10d2)))))) (q (q (q (q (q (w 0x10ec21e812511ee 0x5e4103c2a10866 0xf5c3698785044a 0x313c15841798002) (w 0x16e214dc6650056 0xd2c129856910d2 0xa6c0788cc70f76 0x1284363846f0712)) (q (w 0xb5e3658469006a 0xb5c16cc0950d85 0xb0c21080010daa 0xb760b2807102f2) (w 0xf9c180c2e90ff1 0x1cfc07880230056 0x11a401a851d17da 0x5e4000877117da))) (q (q (w 0x352184c16500e2 0x1cd4273846900aa 0xb0c079802b0f6e 0xfcc454431b844a) (w 0x7642ef88d50ace 0x89425087350d4e 0x4184831b0c52 0xb740b2807102f2)) (q (w 0x8220bcc071012a 0x1ae11284a100d6 0x1aa40e782251005 0x1d3c39787430bea) (w 0x5940bc86c50e9a 0x137465585a08413 0x159c2b4855b10d2 0xe3c1c682091026)))) (q (q (q (w 0x1084397874300d6 0x8943a684a108de 0x11a436281650e9e 0x81c00081790e8a) (w 0x5e4362874f044a 0x59400083d700e2 0x431483e880d7 0x46248d2f038e)) (q (w 0x1ac3d8806b02ca 0x59457e806b8002 0x1ac3ea40718002 0x2e746a741658002) (w 0xd940494179988e 0x23642b4807900ea 0x60c0ec85df0bea 0x59425081790232))) (q (q (w 0x1ac61d8071044a 0x403583e50002 0x34ba038c4f900d7 0x1ac000807109de) (w 0x764001859680eb 0x1e645a878f18a2 0x167c03e806f0731 0x11c42d085371956)) (q (w 0xadc2ad87a10982 0xc1c2b3856b07be 0x1bf440988d90cd6 0x3124112880900f2) (w 0x1d40388c510942 0x1ae000806b077e 0x40358cbd169e 0x1a0c6a18b3880df))))) (q (q (q (q (w 0x1ac000897f1822 0x1d63f585d080e3 0x6600c81db0a7d 0x1e84105898b0982) (w 0x14a4295855d110e 0x82c00c898a80f3 0x1564289883914ee 0x8a411385ad0b46)) (q (w 0x661c4818306ce 0x121c1f680790165 0xd9c113822900ea 0xac078869f0306) (w 0x1aec37083890f6e 0xd423384610942 0x1b7203cc6e508d2 0x1bc0388079012a))) (q (q (w 0x1ac4bf8c110dda 0x465e8abf0002 0x3ec408406b80d6 0x1c627c874480df) (w 0x79462b80550c01 0x62408f4079839e 0x18408584170396 0x315c085811e8127)) (q (w 0x5940c481cc82cb 0xd6c04941658216 0x72e3f382728313 0x6e2103c2ef0069) (w 0x14120cbcc9f032e 0x65c2db802f00de 0x1372017c07b00ee 0xf52037c3e107be)))) (q (q (q (w 0x8140be830504fa 0x13b462440778aba 0x2d140b242098002 0x8bc017427d8046) (w 0x15b42ab825503be 0x152c1728902805f 0xd2c01f85b70676 0xe2461b825b0682)) (q (w 0x199436384f90d8a 0x11a401a827d0d3a 0x1b4c6248c6f0d96 0x144422388330b36) (w 0x1b1c361807b005e 0xd413e869d0cca 0x1b4c63786cb08d2 0xd461d8c6f1a66))) (q (q (w 0x65a017c6cb08d2 0x14ac11780330a1e 0x2bc125888d0762 0xdc44fc8c368067) (w 0x14a429388870b46 0xcc01f80b30712 0x1b4c33286c70712 0xbc34e861b07ee)) (q (w 0x11a401a827d198e 0x1b546248c6f0d96 0xb64000806b0412 0xbe0008c6f1876) (w 0xce3c284ed18a1 0x114a030c06118ad 0x594015803f068a 0xfa43d88023119a))))))))) (q (q (q (q (q (q (q (q (w 0x13bc1e284ed0f1e 0x7644ab8cae8047 0x1e3422d88a2832f 0xcc072859683bf) (w 0x13b41f4802f0002 0x1ac01780330046 0x1d5c33b40238002 0x11a401a827d0d72)) (q (w 0x8c0198bd70ee2 0x8d2011c00100d6 0x25445a403380da 0x8c00084ed0f16) (w 0x2f5c04a8afc81cb 0x8e000802301ca 0x3d444081f30c09 0x105c18181cf0342))) (q (q (w 0xeb2030c10b00c2 0x89403083b50ad2 0x1c040358c470b2a 0x326c03e831d1a4e) (w 0x134c0008501005e 0x1e412240618046 0xac21183450d46 0x894280831d00c2)) (q (w 0x8c26985951a4e 0xbc0008c9b00fa 0x18427c8b9880c3 0x23fc39e40618002) (w 0xbc011806b0e9a 0x246234809081cb 0x686254893504e5 0x7ce05580910b9d)))) (q (q (q (w 0x72e1aa827b0395 0x401781f30045 0x1a3435341f380c2 0x2182104c34503b2) (w 0x19b439886a70e36 0x8261a28209048a 0x1cbc354886b0079 0x1ac072827d0412)) (q (w 0xbc0118091006a 0xac03080ab0002 0xfa201ec4f903e6 0xbc000803d0bd2) (w 0x34cc01a403d8046 0x1f54693846900c3 0x16242df40918ede 0x159c252885b005a))) (q (q (w 0x272c409884907e2 0x189c387870b00f2 0x89447e81890056 0xcd203ccb9906d6) (w 0x5f432b84990706 0xbe412581b900da 0xe8c0d6884881cb 0x205c4a3808b0682)) (q (w 0x253c072803f0d4a 0x211c11280ab05f2 0x15a443485670ab6 0xcc125408b9026) (w 0xac43383450067 0x1e40cb88130116 0xf404882251732 0x4035802f0046))))) (q (q (q (q (w 0x2f5203cc03d012a 0xf403c8035012a 0x1f8c01940798002 0x177c0ec802b068a) (w 0xf940bc81190dd6 0x2ac048807907aa 0xbc01182250002 0x13e4019c06b007a)) (q (w 0x984036807680f3 0x165c2ef8569045a 0x22d462880330006 0xf403c878b0f1e) (w 0x40178023044a 0x8e5a7800380d6 0x17f2017c3891041 0xfc02183330396))) (q (q (w 0xaa017c92f005e 0x9f434f802f0672 0xe246088469006a 0x2afc36e86e50d76) (w 0xc00086ed0046 0xc0008cbd00d6 0x8e000800312fe 0x1ac608892f1671)) (q (w 0x25fc01180010006 0x13cc000c0010006 0x15d2011c3a50007 0x4445be402f8afa) (w 0xcf417986c88067 0x13f4397403d8676 0x18c27d842880d7 0x15c450d4077812a)))) (q (q (q (w 0x21ec1e182e70566 0x13ec37c40799346 0xac19f846500f2 0xb94496408b877e) (w 0xf34105848b00da 0x24601a88b102ae 0x6f408a80950115 0x149c3d0850f0b46)) (q (w 0xfac51185e70a56 0x1dc0c1802b009a 0x22e0318b1280ef 0x39603b84fd0f0d) (w 0x143c0de89510121 0x14a4295855d0b96 0x39415081831446 0x1de01580770116))) (q (q (w 0x994493833f04d9 0x254366407780ee 0x17c203bc077124e 0xa1c4b2807707b2) (w 0x1de03b826700ee 0x55c159802f0415 0x143c2d181bd15f6 0x14ac29382e70aba)) (q (w 0x13451189a30a52 0x1a8c38b83450306 0x18c235870b0cd2 0x6f408a80788123) (w 0x149c3d0850f0b46 0x13451189750a56 0x2441f580798306 0x117426d409180ee)))))) (q (q (q (q (q (w 0xecc04883450e2e 0x112a048c02b00ee 0x24435f869d189e 0xac03b8063077e) (w 0x39627e8a188123 0x39208ac9cf0e2d 0x1dc048817989f6 0x6262c387148123)) (q (w 0xba0cbc4fb17ce 0x14aa017c6690e16 0xbc05984750212 0x1c643eb83950726) (w 0x65c278830d0e26 0xb6c03b83bf0f12 0xd044ed8c0e805f 0x11744ed87988213))) (q (q (w 0xefc01783410212 0x2a4c03b81970122 0x12a401e402f80ee 0x5e427d802e807b) (w 0xac458a402f80ee 0x198c35b88650d4e 0x1df203bc3bf00c6 0xaea048c7390f6a)) (q (w 0x117c03c82ed068a 0xac03b809108b2 0x1de16183bf00c6 0x1df42a382cb0c1d) (w 0xf6414387a91996 0x128439e4079814e 0x1e2048c4870e7e 0x1dc3d4819b05c6)))) (q (q (q (w 0x1ff401783eb00c6 0x262c137865a80ef 0x168c17288390b06 0x1ae41c48c37131a) (w 0x21943538ba309e2 0xefc01780630852 0x162c541819480f3 0x221422f8ccb189a)) (q (w 0xac02683bf006a 0x1be40d387e48213 0x5e61df840b10c6 0x6561b182751921) (w 0x424278882b02f1 0x1dc017802b00f2 0x29c467888480f3 0x1e603b8079050e))) (q (q (w 0x117c084c40d0069 0x213c367817987a6 0x1de27d807700f2 0x346c35f8bf10169) (w 0x158203cc0ab08d6 0x7b43538ba309da 0x65e1df80630d46 0xc7438987d70e31)) (q (w 0xefc3c484f10a2e 0xbc03b8b1100fa 0x6f61a282c8835b 0x1c6436882e51385) (w 0x13c428b831d0e2e 0x6b41a081bd0056 0x2c440cb807d0306 0x1dc549802f00ee))))) (q (q (q (q (w 0x21bc1d8419789f6 0x13b403c8d2302fa 0x1c1c68d83d3066e 0x11ac5f38bb70d46) (w 0x65c27d81890156 0x1de017806300ee 0x13ec01a845f16a2 0x117c240874880f3)) (q (w 0x60c0c940ab806a 0x213c629807d014e 0x1bda0c4c40b07b2 0xf6c1e782af060e) (w 0x1f1c0a083e312e6 0xb0c026806b05d2 0x15c4c4406b8306 0x5042a382e50c0e))) (q (q (w 0x4e439787430e9a 0x1ac01580a7079a 0x55416183eb0306 0x22c0c4842100f2) (w 0x1dc577802f00ee 0xf4c089402f89f6 0x1dc01780790f0e 0x392017c4fb09fa)) (q (w 0x13dc27d802f00ee 0x1ae1c882bc805f 0x22d203bc33f0e8d 0x34cc1f44079805e) (w 0x1e4017807d0f16 0x29e01781c68117 0xb941fc801904b1 0xe2403a8489090e)))) (q (q (q (w 0x60c210877f0eda 0x554278803f0eb2 0x13dc628876b07d2 0x110a00cc0630b2e) (w 0x14a42ae820b09e2 0x5ac5528019015e 0x165c0c183d70f62 0x1e404580a700c6)) (q (w 0xfc43e54019805e 0xe141c487a10956 0xce442c852b070e 0xc9c01587c30b16) (w 0xfa400c84f718a2 0x22c3d88597014e 0x1e3c03c802f00c6 0xbc62484fb005e))) (q (q (w 0x61c0d0401989f6 0x18cc1fd8520805f 0x18ca03ac45b0c1e 0x13f400c407981ee) (w 0x22e4cf8c028033 0x4f2053c6330c09 0x16ea057c025160e 0x279a072c9050042)) (q (w 0x33d403b41138032 0x1a4c32a413d815e 0x13ec32c845b08be 0x39409e41418032) (w 0x12ec3eb40e58282 0x197432c865f19ce 0x13dc27d84f10d56 0x50607280190c9e))))))) (q (q (q (q (q (q (w 0xc820b5ccf30f1d 0xb0c249802b189a 0x1d243bf83890cea 0x13ec0b541898e72) (w 0x281c067825c82d7 0xf4c3478819031e 0xd422f81890926 0x18c0b583eb1a0e)) (q (w 0x13ec27b814101ca 0xe940a0813d09e2 0x39602e8aac819f 0x303209ec8330d35) (w 0x300c0484141868a 0x13ec06740918306 0x186454180be819f 0x1c5c6918afa817f))) (q (q (w 0x6264a288b082d7 0x44c6998021112d 0x62615081888327 0x1ce411580730a45) (w 0x1b3c1e386350efe 0x64c2788ae305c6 0x33c08980c500c6 0x1d243438c448327)) (q (w 0xac422888e832f 0xaf417487b108be 0x1cbc278874f117e 0x1d243158183032e) (w 0x44c06281930d8a 0xd2089c2c3019e 0x10344044193928a 0x44c03b83d9116e)))) (q (q (q (w 0x65e0ee87028227 0x23aa089c1130749 0x15640dd809700da 0x32ec2d683f30a4a) (w 0x1dac0ee822b1452 0x18d43bf8c210f32 0x1e3c0128c510c1e 0x68662485d50f16)) (q (w 0x3140d089f30749 0x33c00c88790192 0x31627b84f10226 0x2862067c82b0069) (w 0x3143a487b102f2 0x3143c341138226 0xfcc53b40c58226 0x1dc43c281dd098a))) (q (q (w 0x1e842d685590c2a 0x1e4c39f41138b4e 0x65c38c41798c2a 0x18fa0cbc6150f0a) (w 0xfbc26041a18f56 0x6b60c184a114ee 0x20ba062c4fb0189 0x3fc01a41bd811e)) (q (w 0x4c6098803481ff 0xd209ac1350069 0x43c01a410b8216 0x4060808034821f) (w 0xd20e5c80d0069 0x58c01a401f803e 0x59e0b3803482c7 0xd20b9c1730069))))) (q (q (q (q (w 0x43401a416982d2 0x5860b08034821b 0xd2012c0250069 0x40c01a415d82ba) (w 0x7ce49180348207 0xd2104c8930069 0x554529420b86a2 0x8b652180348457)) (q (w 0xd211ac5a90069 0x2abc01a424b8c12 0x976558803484b7 0xd2132c93b0069) (w 0x220c01a42678fe2 0x9be58d803484db 0xd2157c7e10069 0x2f2c01a42bb971a))) (q (q (w 0xb264db8034857b 0xd2165c1551161 0x55444b42dd98ce 0xb9e386803485c7) (w 0xd2177c9fd0069 0x21b401a42f3978e 0xc1665a80348607 0xd20a4c1490069)) (q (w 0x1d7c01a43099706 0xc7656f80348637 0xd2193cbbb0069 0x33cc01a4329997e) (w 0xcce3b180348663 0xd219acd2b0069 0x10ac01a433791f2 0x7fe0ff80348673)))) (q (q (q (w 0xd219fc4b10069 0x26d401a434d89aa 0xd7646b803486a3 0xd21b1c62d0069) (w 0x141c01a436595e6 0xdce5b6803486cf 0xd20cec19d0069 0x9e401a437b8f02)) (q (w 0x5b60b6803484f3 0xd2007c00f0069 0x267401a40d181a2 0x36606c803486fb) (w 0x1fba05bc0b70069 0x5c401a438582aa 0x8f611e803482e3 0xd21c3c1550901))) (q (q (w 0x55409b438d8922 0x47e08f8034826f 0xd2020c0410069 0x1a1c01a40e581ca) (w 0x2ae0aa80aa871f 0xd20aac155063d 0x146401a416582ca 0x2be0578034863f)) (q (w 0xd21ccc9510069 0x3c401a427d84fa 0x24e049803481e3 0xd20fcc1f90069) (w 0x23b45384035837a 0xf3460183d2837b 0x18c00c895a8737 0x2e1a00cc4fd018a)))))) (q (q (q (q (q (w 0x39a062c0190002 0x13b4062407f80fe 0x49421e83c8873b 0xe86150843b0866) (w 0x188c1a087a90c95 0x8943268d1f048a 0x25467386450c9e 0x6400086430cbe)) (q (w 0x40d9839d113a 0xf5c0c4439d8032 0xe9e00c8aa28747 0x211c42d80750055) (w 0x1b42b38263063a 0xea60ec85af04aa 0x2e2c04080fb0081 0x231442381f91022))) (q (q (w 0x76422d83a90442 0x10661780250306 0x30c03681df0b5d 0x1e54029882d04da) (w 0x1dac07687a30056 0x1ec41f480250082 0xe7400c8c49185e 0xe741d183a703b2)) (q (w 0x9b2020c78b18a2 0x7e4040c03f00da 0x13b402040fb9716 0xd0451d802a8083) (w 0x3b60ec87a301da 0x156442d89f100e9 0x272c2f185d903be 0x77e0ec801917fe)))) (q (q (q (w 0xc764f8808f0639 0xfc403283a38c1e 0x313459c873903be 0x3b43b5822d0056) (w 0x7643ff80410f62 0x30bc1ce8025074e 0x10627683a518a2 0x3b6020801909fd)) (q (w 0x2c82017c355005d 0x27c431081210346 0x13141f986330bfa 0x6423483290d76) (w 0x4840d1809683bf 0x77c49989f10c42 0x169c29285590f42 0xd1457d85ad0b4a))) (q (q (w 0x1b741c4822d0056 0xe740d984690652 0x10437786df0dca 0x6460880190d76) (w 0x13141708590812f 0x27c468b8c170946 0x68c110821f0bb2 0x9b403685af03f2)) (q (w 0x7640d9801900ba 0x1b540c1867b004a 0x83c04085ae8243 0x2060ec863b1142) (w 0x44c02383c115f5 0xf9c04089f10c2a 0x940ec81210056 0x22fa089c7710daa))))) (q (q (q (q (w 0x4864508423012a 0xe3c39f873b00c9 0xf9c09089f10c2a 0x1dc4089822d0056) (w 0x25c0ec80410daa 0x2ce43614113873a 0xb0c210801905ae 0xfc403241df804a)) (q (w 0xe3c2fd86c309a2 0x1b043e4861f13e2 0x1b2c0ef822d0056 0xe7404b81d901da) (w 0x2f1439a40658226 0x60c25081ad0742 0xfcc05341df87ae 0x91445f873513e2))) (q (q (w 0xd142118bff012a 0x211c3d0822d0056 0x177c11285670ad6 0x1041ce811300ca) (w 0x271a032c09703b2 0x226c318806d0706 0x29e150891d04c2 0x30dc3ca8053005d)) (q (w 0xac09b80a70e6a 0x2541228734814f 0x11a40ef80a7068a 0x172443487a11066) (w 0x15ac2b688470ab6 0x177c11285670ad2 0xe740328c5b18be 0x25c0ec80ed0082)))) (q (q (q (w 0x29e0208bd700cb 0x23c41ca86710061 0xa3c2fa81ad015a 0x211c0ec80190306) (w 0x1e842b385c90ab6 0x15a4434806f0ad6 0x962089c2250bbe 0xd940428c1d00ba)) (q (w 0x1b41b2413785f2 0xad41a585a11956 0x1c1c6918c3709c2 0x8942378421026e) (w 0xb1c387413785b6 0x152c2c4802d07e2 0x2ffc12283950726 0x4dc015834515f6))) (q (q (w 0x1e84419806f0226 0x15b42ad885b10d2 0x8942b385690ad6 0x76407680a70bbe) (w 0x10404b806518de 0xb60328bd5073a 0x159c185885b0d15 0x76412684231092)) (q (w 0x22fc4118b2080cb 0x29e36289f10c56 0xd5c31983f31395 0xac59c80a70c0e) (w 0x11a42338845045a 0x159c2b488471732 0x1d143a785df044a 0x25c0ec802d0d8a)))))))) (q (q (q (q (q (q (w 0x349a016c041073a 0xb41ce802b045a 0x16844128128812f 0xd0c22482b513e2) (w 0x1cf44d28c3709c2 0x21a441980251672 0x15a42b68d270ab6 0x1d3421082550ace)) (q (w 0x325a053c785044a 0x306c59c88251642 0x349c01289f10c72 0x23ec3c282250e9a) (w 0x11bc1ce8097014e 0x1bb402086d301da 0x1dbc2348019005a 0x116c41e402d805a))) (q (q (w 0x640008655005a 0x25e277802c8083 0xcc2053c4f90059 0x3b6617878b018e) (w 0x18c41bb83911641 0x233401541138ee2 0xd4065811300ea 0x211c42d8b3907d2)) (q (w 0x349412685670ad2 0x32f43c5802501da 0x13e400c8c2f1892 0x3144020802d012e) (w 0xd6275802d814e 0xfa403682a10d59 0xcf42fc892504f6 0x159c01f835f0ab6)))) (q (q (q (w 0x204c669802b0c16 0x1dc42f38225085a 0x60c01a802d062a 0x2e1c3c58019197a) (w 0x4ec0928a6a8083 0x116c3bf8225103e 0x60c1eb80350082 0x1e2c00c8cbd0ffe)) (q (w 0x1efc0704041970e 0x6465e822508b6 0x10404a80131a5a 0x6465e878b170e) (w 0x15da009c7ff006a 0x116c3b8838908e6 0x156c4f4826c8083 0x204c6698567007e))) (q (q (w 0x75c1d14075844a 0xfa4020877f00ea 0x1ec465e878b0312 0xd400c87ff0026) (w 0xb427a8c2f07ae 0x25e00c8cbc8027 0x34bc0e388ff07d1 0x1ffc04b87b110f2)) (q (w 0x1ce2009c013006a 0x4a04bc45f0bd2 0x912009c02d09ea 0x29e5f2860f03ae) (w 0xfa4020822d063a 0x32f43c58d2f071e 0xd400c87b11892 0xb427a8c2f0026))))) (q (q (q (q (w 0xd603d82ac8027 0x1062d0855b03dd 0x3b636f851f0db9 0x44e3f2883f0bf1) (w 0x10d414a843d0a29 0x13407641298876 0x11c37840ed8c8a 0x5e430a859303ae)) (q (w 0x18ec0f8857e826f 0xba409b89f10346 0x64377874f0e7e 0xd1c3dc413b8306) (w 0x18844f885fd1952 0x80c2ad89b082f3 0x5e41128129024a 0x4a6174806b0712))) (q (q (w 0x4a09dc13b0da9 0x334a009c02d09e6 0x1912016c1d7008e 0x1a4c00941898652) (w 0xbcc06f8166835b 0x37e41b810f003e 0x16ba0b3c1ad0749 0x34438407380e6)) (q (w 0x37c00981390032 0xe6206fc1670026 0x232c2ef41ad8542 0x1934277865f037a) (w 0x21c432e802b035a 0x4c00686430c8a 0x6f606f81670032 0x71e00986931525)))) (q (q (q (w 0x1ba422e86930db1 0x7be0638d0283bf 0x11c05d80cb0c01 0x16bc107806d007e) (w 0x2ee0ec82230c4a 0xdf412681251039 0x2e405d845d0f1a 0x60c015869303de)) (q (w 0x1bf42778c0a83df 0x2dea0f8c0b9022a 0x117430783bb10a2 0x2e4588825b03e2) (w 0x7c60d980c70d26 0x2c403a84ef0101 0x1cc31a40b180ea 0x2c4405d845d0f1a))) (q (q (w 0x1ce0f880b10172 0x13bc537806b0f09 0x1cf405c82e913e2 0x7bc03988fb03b2) (w 0x6f40e3818303be 0xac0b380190026 0x106a039c1b301be 0x197448c84bb0dfa)) (q (w 0x3432286430366 0x102058c0190026 0x23642b38307056e 0x177c11286fd0cd6) (w 0x1084276865f11da 0x1060c1865d08de 0x150407e80e31769 0x191205cc5090a7a)))))) (q (q (q (q (q (w 0x197448c86430082 0x64009800d0366 0x25435f404180e6 0x17841c482db0d86) (w 0x187a05dc6c50e42 0x128405d81a30c2e 0x1aec66384ed0daa 0x640d986c50da6)) (q (w 0x1c8465440bb80e6 0x130c2f185591716 0x1bbc01584a1068a 0x37e0d984ed001e) (w 0x6cc06f87211265 0x50401540df8dda 0x1884276800f0dde 0x4c37686df01be))) (q (q (w 0x10405d80730032 0x39606180e481bf 0x2b5207ec08506c9 0x4f42b641bd84f2) (w 0x3f40de85df00ea 0x23c2072c0e503b2 0x172415b80ad0062 0x159c33588d90ab6)) (q (w 0x177c25082250bea 0x39433787410e9e 0x4da018c1d90306 0x1bf43908197071e) (w 0x3960ec8183068a 0x3f62ef82cf0df9 0xc401580e50e9e 0xc60ec818309da)))) (q (q (q (w 0x2b406d80290171 0x211c2ad8a771716 0x68c12685af0ace 0x10840ec803109da) (w 0x1cc00c801307d6 0x37c02080bb0306 0x8d40fb85348053 0xb6c38b85390326)) (q (w 0xa43b0874d05c2 0x11bc00983eb0842 0x1cc27c804100e6 0xc64f98be68053) (w 0x64009800d165a 0x3dc20140418052 0x2044195839b17fe 0x211c42d85c90f42))) (q (q (w 0xba412985670ad6 0xe02039c1d90306 0x172435e40b98542 0x8a42d685a30ab2) (w 0x12840f38c37044e 0x13b453d86ef0dba 0x1b8433383eb0842 0x2140bb40bb8306)) (q (w 0x1b7431080db8542 0x13b437787b7181a 0x22ac25d80bb0056 0x10401486df08d6) (w 0x3432286ed0d76 0x10205dc0190026 0xb6205dc0bb09f2 0x1b5425087bb0712))))) (q (w 0x1b1435f815f09da 0x37e00c86d3198e 0x1922072c4ed0081 0x4c006864f0162) (w 0x55c40840b18032 0x894423855b0406 0x641d687190ace 0x9bc46b0366))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(1,132504037572639),(2,16711803063),(4,129208120172658),(6,9150643533478849101855),(7,127008022716462),(8,9150643533480057020530),(9,129208052826167),(12,1581242),(14,1040455772025577518),(15,10671480878),(17,1008919579115077663),(18,113810124955694),(19,164713282907300581937537245383196120678425),(20,9150643508734669021230),(21,1753174),(22,37783175005943020575449113),(23,7933032308978427805810),(24,131956898783279),(25,127558852731063),(26,262473514831676750677806407707),(27,8671010161618616500338),(28,74961665934843113161072789),(29,131953878057007),(30,8523382168583398432918),(32,9150666053675605975095),(34,5111617866868770056634003565846588),(47,123153624596544),(48,129207314800686),(49,1581239),(50,1349350269887736211901059527120678102392864823),(51,995415378846400626),(52,65289853522526062886723734),(53,4612095891077415190557),(55,208915598712892),(56,132506587021408),(57,319903808818516762672098816616344869888055),(58,4198852490671563435545028974796846),(59,128657894416490),(60,11437733493363985276953),(63,247615513096422299863840210971),(64,343039022855986307623330664421325955063854),(69,503637012845616319352831089184252593586186),(72,7505115550092362003010017387044919),(73,968374534728990766),(74,15772377295),(75,72543592520279579355897887),(76,1058472921126355058),(77,127005874454574),(78,117661637206080),(79,71032915284526946693070962),(80,117661637238967),(81,7600770169994775822358),(82,554661820739554943554306932761),(83,326708294968794929305745526589335087308855),(84,1277980),(85,1080983764987543599),(86,1414163272303001611),(87,8634008573884255952942),(88,5030634339837206699892305417584695),(91,614088081851533394453029871662),(92,8670956120623520366707),(93,9150643508734669094967),(94,69823362131476081516896302),(95,127008760922271),(98,1117024664419778718),(102,74962034730069009176444955),(103,1058472919917543470),(104,8892371074009248555054),(105,127006882013353),(106,837770146072125486),(107,14430101663),(108,118210050646062),(109,8671010166567827923101),(110,4685796232328693435870563699007547),(111,5030634339837206699905499557118010),(112,4243043903918284660762),(114,9335169523209720455223),(115,14905419600110310195234),(118,37222805922687972773123801819881365559),(120,968376186747904046),(121,981902930159788147),(122,12081004712),(125,37728467910889924920074605698529372680103653687342),(126,2535600816705793205175761364246578),(127,100616656707630),(128,11342766126),(129,127004935774254),(130,842273747042017394),(132,127008761307182),(133,12282290222),(134,127005875298350),(135,15503515694),(137,309512516093767536779031101471),(138,9150512885652033036366),(139,981902929555538035),(140,128658296979510),(141,842273745968218226),(143,833264898251276334),(144,343043676472454458621657989954983116103735),(145,35737886253082),(148,21468325564290775545759750825580901518127527321650),(149,19109802617489906722472713629464903711),(150,10994736881380184383498),(151,102815948431406),(152,129204227498030),(154,129205167022126),(155,41875712414894071311328647084987793455),(156,1058472921126330575),(157,41875225666780493873140679437072392247),(159,127005942538393),(160,37783396492990288721567773),(161,2620652002506025054252595103034007123984343096),(163,62480003920862672815812206777862651959),(164,851283145722650670),(165,8523382169683648700569),(167,8634062633025789968498),(168,7600923336363443945494),(169,1666451723256750181),(170,131956093870127),(173,940939013525403961419945697309),(174,97318255845422),(175,9150593980688405045306),(176,94019452526638),(177,96768433111086),(178,824241204711276590),(179,8855495624450801852462),(180,93469629595694),(181,871585959134110393701902245966),(182,132503701921838),(183,164379270201354),(184,1085494515131858990),(185,132504104607790),(186,131955221004312),(188,281785704974228133285917031060856224874524),(192,128658297241686),(194,11289920815357093109778),(195,1695895),(196,8080606254965060911134),(197,102816485367922),(198,102816619585650),(200,6936818044912748806259),(201,113813010767918),(202,4685796203914545921958981098741782),(204,1396198901304148006),(205,14564114486),(206,8892371076209278074926),(207,4612231017210124443704),(208,1117015866782974041),(209,1135012671697158205),(210,118207701319704),(211,1292601819042373720),(212,1040451924875731058),(213,777500097263769103972054827067),(214,1058472920723611694),(223,131956428505135),(224,1121499123901980838),(225,69955653855569445169670854628402978838),(229,127558852591662),(240,1085496718315634734),(241,129207717257262),(243,4612208489316584456252),(246,131955221250102),(249,93469830922286),(253,102816619053134),(255,9298240006267967332398),(256,37783396411920546150146077),(259,113811735838766),(260,1085494517078237230),(261,8375664079362954739758),(277,1058470170803519535),(278,118211392823342),(282,113812742332462),(285,126454038126616),(286,68613440102104832433602606),(287,1139535512979595432),(289,1121496924475826326),(290,37782510941183410327478328),(293,106114953125934),(294,1441218405574606903),(295,127008023109791),(299,126457662898204),(302,11812552750),(303,1058448727105191982),(305,118211392823450),(306,8670987648019868377134),(307,1058448727910498350),(310,932332544376094766),(311,11812397102),(312,126454440779806),(313,14228750536),(315,1441288232415461441),(316,1040449725315407918),(318,113811735330862),(319,13893181582),(320,63140865400600512910112788594914197593),(321,1080987066072424472),(322,1058472919313989746),(327,41875712474321240446107598236831940673),(328,9298276019114752237646),(329,292764765795901465),(331,4612167953620597465117),(332,12175328513094859710474),(333,337597330710349140059577042347265154990138),(337,15791448868272255492175),(338,1053962723422486682),(339,123705661710366),(341,623992812198589333735744700440),(343,8670956121171933675566),(344,2535600816706162257166770866077730),(348,121510666289355),(349,8375664084310824402990),(350,113810863341614),(351,194071923007543),(356,74962256293718160435380270),(357,8670987648569691291695),(360,960671697210023681998889107478),(362,103670001262959567227592760),(366,1085468126920122414),(369,71032472508611135775072303),(371,6936818037214422122542),(374,9150593986729276547159),(375,1040450275608231982),(376,1085496717980950733),(377,127558852730926),(378,118211795902578),(379,120410819158130),(382,104576695600647841765367834),(383,981902930159517811),(384,62567150558337984136667162),(385,932341891298746414),(386,127007485935662),(388,1040432681274720302),(390,9298276037812422615155),(391,614090802672497257325397401631),(392,136355147006072),(393,113260301795358),(395,138554170261628),(396,1080982120619196528),(397,72844680538322124657705006),(399,1040432129304018990),(400,2332729673507802052770283804803106),(401,113810125045910),(402,963870386419859479),(403,113811266019374),(404,120410416078894),(406,1042382087327481035551121268758),(409,132503232192558),(410,1058455326389551150),(411,113810863284270),(412,6752305562130656182318),(415,76170997641370311213563950),(422,102816619421742),(424,132506655146030),(425,136903762043084),(429,120410952818802),(430,113811265994798),(432,5030592216626389161989586519777305),(433,129205166858286),(435,136349039394862),(436,128657894522976),(438,9298276030114566692978),(441,13892927534),(442,1837530227665584168),(445,1049437680767713326),(446,127005002817582),(450,86869069389854),(451,1080987620257710127),(454,1080977172816871470),(455,1058466322848145454),(461,916146661986501892092209881143),(463,12215115830),(466,16107962574),(469,126457662865432),(472,3394610782210705539094),(475,8597025012095827361942),(476,4612077867333056913439),(478,175930249584669),(480,34396654777853945666835569495631126550),(485,123159128227894),(487,194620672491619),(489,129208120270962),(490,15705358563),(491,15436898419),(492,15705333875),(498,128658297323616),(499,9298276029016866521177),(506,9150666051479267647654),(511,72541157491515054270701590),(515,562985691509047338),(519,1621357445551800360),(520,1445719259778662482),(526,1117020816129196200),(527,1117024664621220008),(529,36573585126071831024336951),(531,16712073422),(544,118761685901495),(551,124258908258418),(555,1135039063399170220),(575,41875712444610676883501047702744580152),(577,1040432681274490926),(582,134705409843314),(583,134705409581170),(586,4612122917624928018488),(587,134155586650226),(588,134154512908402),(589,1099002567986659442),(590,117651435413527),(596,119311441690777),(601,72541378911016574880587835),(602,134704470073458),(604,510089329237018575083804254239),(605,113807574442073),(611,7637497044199583260728),(612,9298176929482153582706),(613,32040223946947669793529866),(619,12987070844371909402653),(620,87971601793177),(625,131954280759343),(641,13892903054),(642,14315123789751604543522),(646,15089887040847405711394),(648,3514655),(649,3547451),(651,9298239996920775581789),(659,3383583),(662,12618009843415447429145),(663,3547423),(665,1950127362490720312),(669,12282306713),(674,3383599),(676,3219763),(677,213311967363148),(678,175926222970921),(680,3187043),(682,4612208489316584267836),(684,3547447),(685,3383611),(689,13872496542762679066649),(690,29058670652),(695,3547457),(696,222657816199244),(698,224307083640908),(699,563009333223759931),(700,16979836958),(701,1824007879146070043),(704,1058448728715903022),(705,76171477279255118197964914),(706,3187019),(709,1288077325875011610),(711,623996741871657929925385986162),(716,37783396492990289057349692),(731,14351814606019314769930),(732,940872213068901052624753360980),(734,950307905725521942),(736,24897921084),(737,15100985398),(740,3383667),(741,3416435),(742,1121523314097201198),(743,14430101550),(745,15503999183),(747,14698537165),(750,117580653989884650916036686),(751,11806479223652350386231),(754,124259109585010),(758,12618090910408166268950),(760,127008761372879),(763,8523382168583801094294),(769,1058472920455176306),(780,15503999127),(791,842273747646120104),(793,11437526309087280939033),(795,128655074705455),(799,1117015867252736089),(803,132501755330590),(809,128653464035358),(830,1040432681274703918),(831,128656686366774),(832,1017933926604423282),(834,113261911916591),(838,4612122917624928018491),(839,1017933376915914866),(840,37783396492985339442855992),(841,15503843374),(843,842273746773524594),(844,130573139157396080288268344),(848,1058472920656568463),(854,986399382491603098),(858,1058473471284658290),(875,1053944578527313966),(877,1040433780786192499),(881,777500097263769101223275757627),(885,8338914727845095194738),(889,132503030833198),(890,1058448728111824942),(893,614085966415816501892018495552),(894,37783396492985339442847800),(906,1117024664487215150),(910,132503365943350),(911,1121520564580032626),(912,87421711753262),(914,1099007517198532722),(917,11437733493362508881970),(933,129208187412594),(937,8080516178031825715357),(941,1062978719843835950),(942,614085966415816467801318875158),(950,9298239943588489093232),(954,102816686727282),(957,1058466323519627468),(961,74961665822243221166874646),(964,1117024664017289336),(965,16108011726),(974,29058670648),(975,19260776504),(976,3449209),(979,13825916982),(980,14497276111),(983,1098993770350174322),(984,131956832206944),(985,91819892490382),(989,4464634536726975152184),(992,562985691508981786),(996,4612122915974116999197),(998,131951999328286),(999,25300574264),(1000,544999332492353592),(1001,15034073281),(1002,136355147202680),(1004,4464503914743447609375),(1007,127008023109834),(1012,128656686399546),(1017,1085494518957351078),(1019,8670816494190054449266),(1022,131953878376506),(1023,131956429242426),(1027,131954281029696),(1029,9334894774494520754291),(1031,968374535870169230),(1033,1441220604597854264),(1034,123617277192009961460531234),(1036,102266998014131),(1048,203967796092987),(1049,3514721),(1050,309521584070576447407985901602),(1051,127008090284191),(1052,3383643),(1053,3579082731499056414794),(1059,3383607),(1060,4464634531777360658488),(1061,1058472919582457970),(1062,752136875589967894),(1065,9298086840439994327101),(1066,3449175),(1069,3383639),(1070,309521584070549423609117614102),(1076,3416445),(1077,9150593972441799458873),(1080,131955221053470),(1081,391843957598109727),(1083,131955221332032),(1084,131951999467550),(1087,986391133402873998),(1091,3416411),(1096,7626810007715084128178995918143544),(1098,128658296782878),(1102,126457662914590),(1103,128656686170142),(1107,102816485294234),(1109,113262583087151),(1111,35737886253078),(1114,16108044518),(1116,119861331804371),(1117,128657893621807),(1119,1135030266030686301),(1121,9335110950026084720754),(1126,14430101646),(1129,986375740105891990),(1132,4612208486566060326968),(1133,4612208486566060294173),(1134,842273747041992818),(1135,102816753819802),(1136,136903627759820),(1137,1058473471284396146),(1138,842273197286178931),(1139,109413957820530),(1140,13873000950870357991480),(1142,9298275992726473170974),(1143,9150639008432972570679),(1144,13651153631026661179442),(1145,13892837530),(1147,175930249584699),(1149,1116976274834137143),(1157,175929981149239),(1158,16107815009),(1159,1040451924875460722),(1160,1139543212648317098),(1161,8670987648019868508330),(1170,11585073225236054728730),(1172,972895731106177177),(1173,9298086821201158496334),(1174,1058466323049865370),(1176,1085496717980852429),(1177,1116998272919207993),(1189,131954281717937),(1194,127558852665510),(1197,12214255646),(1198,563003285641371677),(1200,131956429209654),(1205,3579078226246335963158),(1214,128653061644312),(1215,128658297061440),(1220,1040449725517127830),(1224,1040449725315334227),(1226,9150639026031869763671),(1234,9298276029017134923869),(1237,4612208495364301086808),(1239,15571149026),(1240,27649384508),(1246,10738720922),(1256,139098825031710),(1260,129206173704365),(1266,106115422740637),(1267,131956429013022),(1271,113810192195737),(1272,113810125070489),(1273,15503843487),(1280,571996609764109550677930729494),(1292,131956429406304),(1294,127008761258150),(1295,127008761258167),(1297,157236001693727),(1299,1135043461982617789),(1308,1053966571511668783),(1314,127008090284215),(1323,129206509478086),(1324,1058472920455176397),(1330,16108044367),(1332,14430126223),(1339,11437499272096421175334),(1341,1058472920723677391),(1344,106394770402106484743479383),(1345,15503999119),(1354,1080987069697228864),(1357,1080987069697146934),(1359,1085496717980688557),(1372,1058472916629209118),(1375,132504036835392),(1380,102816753819818),(1382,391848905736118303),(1395,126458870366255),(1398,127005942538399),(1402,37783396492990288990240824),(1405,1585333595798208599),(1406,138554170458236),(1415,1080987069697179706),(1416,131956026753114),(1423,123159128031262),(1426,9298140884736309698590),(1431,132501755133982),(1432,13825720350),(1436,129207314800782),(1443,9298240006267967209642),(1446,13651113095329869389874),(1448,131954348261472),(1456,124806650757288),(1468,132501754994718),(1476,1040418382992457758),(1484,126458871267424),(1486,15705358383),(1490,13892706350),(1499,15705161775),(1512,16108044494),(1514,15436726319),(1515,138553901826172),(1523,16107814959),(1526,9298140900131283918875),(1527,11807051246232075632705),(1535,113643491624268673533354039),(1536,9150512902143969075257),(1538,9298212975316300472413),(1541,138554572914812),(1542,37783396492990288788676637),(1543,9150512885652569923662),(1544,126457663193152),(1548,9298194926832661831741),(1553,138554572242991),(1555,16108044335),(1559,16108011567),(1562,1040455771018895529),(1563,1585335794821455960),(1565,128658297012282),(1566,128658296766492),(1567,128658297274458),(1571,15705358542),(1583,126456319918127),(1584,623991296798032189960992858171),(1589,126456722620463),(1591,126457663143994),(1593,136354877866031),(1602,14497276047),(1606,128656686448704),(1608,571996609764109550677863374870),(1609,113643639274792352479641625),(1610,128657491869786),(1613,126458468614234),(1616,391858252256043039),(1617,132503030800430),(1620,7084369463005371957271),(1622,12765664863547799822362),(1625,64684246675877799494352927),(1629,37783396443450692887576605),(1635,9150449853955188408377),(1641,37783174906860530037088278),(1651,9298167939323516395550),(1652,16711942350),(1653,2040014),(1656,12618009843414642122777),(1660,391848905467682847),(1663,544971292730974230),(1666,4464634536726975143992),(1674,8043600154838469697559),(1679,9150449851754554531870),(1680,9150666030035837517881),(1683,136354878570616),(1684,284753715308100463677694885914),(1690,9150296712868308394014),(1694,1445724206372970584),(1701,128655745876015),(1703,1053956124741918766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1724245805d1321 0x3741e6890b0ace 0x1cfa06ec1830366 0xf9c090807301b6) (w 0xac07e802b0e9e 0x4c0ec813701ba 0xa423580b10306 0xd04346873c80e7)) (q (w 0x11ac38b87a914f6 0x37601082e281b7 0x17442ad80ad0115 0x334c29985670096) (w 0x12e11281831026 0x15c428684450aed 0x242045c5b10b66 0x74404583cf1062))) (q (q (w 0xc841a1804b03aa 0xac06e873d134a 0x1d3438b878501b6 0x2c403986790ec2) (w 0x10840d980df01ca 0x2ec020801307d6 0x10427c802908d6 0x1061c188d88053)) (q (w 0x4c1e984ed0e29 0x107c3a540738052 0xbec0c7826b01d6 0x2f9c16580370d1e) (w 0x1cc276800907a6 0x1ce0d980130052 0x1c52045c9131095 0x26ba048c3d303c2)))) (q (q (q (w 0x27cc45540ad8812 0x640068ab90122 0xac0568bfe8163 0xa400983d30012) (w 0x1c22056c1d90f9e 0x11ac05880ad13e6 0x640068ab90122 0x1fa056c0130052)) (q (w 0x156c1018205024e 0x1fe0ea81d11362 0x2b423589f30e2d 0x640068ab90122) (w 0x2872056c0130052 0xa7c54182730f66 0x27c2c1822b06f2 0x1cc04880ad0132))) (q (q (w 0xf4c00c800d1572 0x3601481b30026 0xa607b840911c5 0x179401b881900d1) (w 0xba4650406987a6 0x266275800c80e7 0x3427980950749 0x2b60d68012813f)) (q (w 0xb7c2ba881504a1 0xe242a683210686 0xba41b7859d0ade 0x1b1436a86c30712) (w 0x199436386bb0d9e 0x26400983eb0032 0x2ee07686ee8163 0x197c39f8bed1a51))))) (q (q (q (q (w 0x26400c80bb080e 0x36e01580b10306 0x101c36f81290db9 0x2d1c09280db0276) (w 0x2c40c180990032 0x27c16181b30056 0x197c095873e81b7 0xac566864c81bb)) (q (w 0x17041cd40df844a 0x374112802b01be 0x60c01584210176 0x7cc0bd40e5879a) (w 0x10c407280250606 0x4c04c801901b6 0xb0c01582950162 0xb7c26540db813e))) (q (q (w 0xb0c02683b100f6 0x3b40c9864281db 0xfac21083210686 0x1b3c36386650586) (w 0x26436a86c50712 0x238401586c305d2 0xb0c058800d0026 0x2c600688e10056)) (q (w 0x10cc058819301c9 0x3400c88e101b6 0x26422b809f0026 0x1f407040b18586) (w 0x21dc43885170972 0x645888a191816 0x20da06dc099161e 0x1c8405440e586a6)))) (q (q (q (w 0xba4016806b02ea 0x2c440c180e50056 0x2c3c06d8c0b10ee 0x27c009800d0032) (w 0x1932016c0b10132 0x1ca058c73f0772 0x2ec52b80b104ea 0x4c00c8a590056)) (q (w 0x27c01689e70ffe 0x1f7c00940738132 0x36e06f873e8163 0xb4039829d0325) (w 0x12cc39c402d874a 0xec22f86e90efe 0x12a039c0990032 0x12e112818300fe))) (q (q (w 0x1ce4025824f0055 0x19d43ac86e90efe 0x6fc03987fd08be 0x4c1f584210032) (w 0xb45f3804b8132 0xb600684f3013e 0x34470829d0161 0xba4035817880e7)) (q (w 0xe24039802b0176 0x1b7c37786dd0306 0x2640d980190d76 0x295c470407f815a) (w 0x1544168409f850e 0xba41e7807d009a 0x1d9439f80dd0cbe 0x44c06d407d8306)))))) (q (q (q (q (q (w 0x1f34058c02b0306 0x1fc01583eb00fa 0x1cc16187ff0842 0x1f60098099015a) (w 0x1f43a780b10c9d 0x1ffc03f80ad0132 0x664136407d80e6 0x3842b3806d108e)) (q (w 0x5a411280f711ee 0xac03e80250276 0x1fc3ff818300e6 0xb404c8131015a) (w 0x1ce00c84e2805b 0x13cc01681550095 0x3427983a5001a 0x33a016c00d09ea))) (q (q (w 0x12e009802d00e6 0x33c02580971845 0x3427580950ffe 0x4c01684211712) (w 0x12c00c80228097 0x4c01684211712 0x1a406186348047 0xbec45c817d00d6)) (q (w 0xdc34782e5030e 0x117c3bf8739014e 0x240df803b100e 0x13ac00c8095019e) (w 0x6cc009800d07a6 0x59a009c023005a 0x3427a801317ce 0x2006c00d09e6)))) (q (q (q (w 0x3445a401389ea 0xb61ec81088047 0x309c006869317a1 0xb2011c023001a) (w 0x213436b4037801a 0x211c07d403b801a 0x12e01281d90306 0x1d2034c4ed0045)) (q (w 0x43ea889503b2 0x644bf806915fa 0x346238c3b173a 0x8a035c02309e6) (w 0xfc4032407389e6 0x108c5ff8345072a 0xf541b586eb0056 0x8c27c83e500d6))) (q (q (w 0x21a4037856b0f42 0x1f540d985df0ad2 0x644bf8c3b044a 0x1d6006806915fa) (w 0x301457d822d0055 0x13e41f2876900ea 0x177c2b688330046 0x311c5ce8001112a)) (q (w 0x644bf806915fa 0x1d600687d51876 0xe5403282750469 0x1bac0158423068a) (w 0xf9403583d506d6 0x21a4037802309f2 0x444a85df0ad2 0x1f540d98c47173a))))) (q (q (q (q (w 0x644bf8c3b044a 0x1ae006806915fa 0x56c0d080c31879 0x1d40358c3f186e) (w 0x156c41c88691066 0x177c2b385690ada 0x225405784f907ca 0x2bf401180010faa)) (q (w 0x2e7400c897f00d2 0x1cc0068c471876 0x1ce40a837480d7 0x1b74015838902f1) (w 0x12ec0c4800f181a 0x1bb432286df08ca 0x1aec3738c8d0dde 0x1ac034800d0366))) (q (q (w 0xda03ac0190002 0x1ac36687e908ca 0x11c1e04037801a 0x27c42d18afb0c2a) (w 0x940ec804b0056 0x1e1432f82790102 0x1002025c74f062e 0x80c07b80cd11d2)) (q (w 0x156c3d08a77124a 0x204c2b3856b108e 0xf6400c800100d6 0x1f61128183001a) (w 0x1f40ec802d0621 0x1ac00680690096 0xdc03a80190002 0x23bc25d86fc805b)))) (q (q (q (w 0x2edc45d87790eee 0x1d401b802d08ca 0xb6034800d0032 0x27c42fe80790dad) (w 0x20e4434815b0c42 0x168c2d285590a26 0x1b740158c370b5a 0x12ec0c48025001e)) (q (w 0x1bbc37686450dbe 0x3435d86e7191a 0x64000806b00d2 0x1fa413c806a801f) (w 0x11c01d4037801a 0x27c42fd80370056 0x57c01287c90c3e 0x1b5466386c50c86))) (q (q (w 0x1a400681b30fd2 0xde00780190002 0xc5c01dc69300d5 0xb4a025c00d00d2) (w 0xacc0328275174a 0x19340a383c30056 0x91442387a11066 0x12ec2b3856b0ada)) (q (w 0x1944327889f1026 0x340d98d1f0cba 0xb400c800100d6 0x3c01b804b044a) (w 0x1094162829880cb 0x16141b8836f002e 0xad4494854b05ca 0x30dc27083410696))))))) (q (q (q (q (q (q (w 0x14c4878c950712 0x303a00bc22500de 0x14e188834f12fa 0x325424f83830355) (w 0x14c12288490786 0x20e44348833002e 0x159c2b4856d0ab6 0xda418881d90bbe)) (q (w 0x177200bc22504f2 0xb94195854b058e 0xf8424f855b0dc6 0xb541c98395192a) (w 0x91442485670706 0x26540ec85df0846 0xac01d83690622 0x12c1128065002e))) (q (q (w 0xfac006800f006e 0xe12007c06b005a 0x340078bb713e6 0x1ac01680190002) (w 0x2552006c02309f2 0x13cc006400f821e 0x16c06a400d8046 0x5e00680c5073e)) (q (w 0x40068d4f0c81 0x344b040238032 0x640008878805b 0xce415e4017802e) (w 0xe7c02d810b040e 0xe7a00bc00d002e 0x1542414037801a 0x193c26381cf1a6a)))) (q (q (q (w 0x190432c865d0c8a 0x5c00c8001001a 0xdc02d831e8077 0x5e00b803b004a) (w 0x5e00b80050059 0x256c00b80190025 0x15942ce4013801a 0x5c0f18012805b)) (q (w 0x1902009c693116a 0x3400980190006 0x1932001c00d073e 0x13b432f82b11672) (w 0x173c0158ba5068a 0x18f432e80130586 0x459780190002 0x4c27980130032))) (q (q (w 0x5e00984f30046 0x1b52011c4ed0025 0x1b4c36286c30536 0x1f04180873e8077) (w 0x5a44f881250c7e 0xec085808f013a 0x1b401282c30056 0x16c1368023071e)) (q (w 0xe3c0798003002e 0x4c27c8003002e 0x4c27980031a9e 0x30bc001c00304fa) (w 0x413880028027 0x8e01b80178032 0x1cd201dcc5f0005 0xd1404a84ed18c2))))) (q (q (q (q (w 0xec234876f0e8a 0x35c04e802b0006 0x4c00b802309f2 0x2742009c003173a) (w 0x64000800308be 0x41538002802f 0x25459240238032 0x12ec32f82250b32)) (q (w 0x2ae4011864f002e 0x1914321865d0026 0xc32980190002 0xa00bc0190002) (w 0xe00686b308be 0x4e00b89f30025 0x4a00bc45f0d65 0x4c002800309e6))) (q (q (w 0x24a002c3a50007 0x7c18f4013803e 0x16c00f81648047 0x400188708077) (w 0xc3c5404b8032 0x19602d802280a7 0x13d4029804b006e 0xc5f34005800a)) (q (w 0x19245bc8005800a 0x600c80010006 0x201bc4f90009 0x12000c00509e6) (w 0x13b4002404b89e6 0x30441478b9880a7 0xc00683ca80d3 0x2f5c0a08256801b)))) (q (q (q (w 0xac6378d271732 0x14400180f111a6 0x22fc034406b801a 0xc00c806b0e42) (w 0x89425080a480d3 0x31bc6938bd70756 0x3c400180191822 0x40298069001a)) (q (w 0x14c0018bd480a7 0x3436d800080a7 0x12c00284f900a6 0xde01b800c8097) (w 0x12c01b8bd50075 0x4a01bc0030002 0x1b5a009c0010096 0x1408681e1003e))) (q (q (w 0x40258037001a 0x1a0450f82728077 0x21400283d305e2 0x40258037001a) (w 0xee01d8003176e 0x22aa029c0650001 0x1c22032c0030032 0x15b423588331502)) (q (w 0xc57681cf04aa 0x14c03280190346 0x13b40d4802b0076 0x3400280370096) (w 0x9143f440198002 0x18fc64a8369062e 0x78401181cf00a2 0xc0ce80130136)))))) (q (q (q (q (q (w 0xdc000800509da 0x4e00680190096 0x2bb4000401980ca 0x163c0a1802a8003) (w 0x1c643848001039e 0x2edc35f87170e16 0xc009801908d6 0x1401b804b09da)) (q (w 0x13cc00284f9001a 0xe0fe8001800a 0xe92002c90b0edd 0x2006c8b500c2) (w 0x62c000401391ca 0x8e11980008033 0x201bc2390001 0x4d4000403b8266))) (q (q (w 0x14604380008097 0x2029c0890001 0x20c00040658426 0x1ae11b800080d3) (w 0x2037c2150001 0x85c00040758432 0x1f6120800080f3 0x4b203fc21b0001)) (q (w 0xc0c240818006 0x2160c680008107 0x2043c12f0001 0x8440004089841a) (w 0x24e34b8000811f 0x204bc20b0001 0x99400040998e3e 0x27613380008137)))) (q (q (q (w 0x2052c8df0001 0x18bc00040a79592 0x2be3d78000815b 0x2058c2af0001) (w 0x132400040bb8fee 0x31615d80008187 0x2066c36d0001 0x279400040cf85ce)) (q (w 0x36e46e800081ab 0x206ec1910001 0x1d4c00040df8b02 0x3963ad800081c3) (w 0x2076c6f50001 0x8fc00040f183f6 0x3ee0a4800081ef 0x207ec1c10001))) (q (q (w 0x46c00041138636 0x48654f80008237 0x2092c8e70001 0xcd400041279016) (w 0x4ae1db80008253 0x2096c1ff0001 0xd34000412f867e 0x28605080008263)) (q (w 0x2099c3630001 0x230c0004135914e 0x4ee3ba8000826f 0x209ec16d0001) (w 0x2dc00040d981b2 0x2f605e8000816f 0x20a0c23d0001 0x21fc0004105820a))))) (q (q (q (q (w 0x51e12f80008287 0x20a4c3190001 0xc0134155871a 0x615180008007) (w 0x3f2013c5cf0141 0xc9a07fc1f501fe 0xe5c02241579946 0x2a43ea8afd12fe)) (q (w 0x13ec0ab80f5006e 0x2e9427688cd0056 0x874025800d027a 0x12c1f28c4700f2) (w 0xe5c0ec88da808b 0x2bf461e897f0942 0x3427d81190faa 0x14400684ed07ca))) (q (q (w 0x116022804b02b7 0x2e9413f85d704e5 0x113c17b8c4702bf 0x11602583d5008a) (w 0x3d417b84b50935 0x67a0afc15702be 0x1f5457e81d9068a 0x25fc466802b0232)) (q (w 0x2e9402584ed09f6 0x12c1f28c47001a 0x33c0ab8c4682cb 0x114032808902ca) (w 0x972022c00d0096 0x341eb80e508f2 0x3dc48840e5808a 0x1a7c2c5864482af)))) (q (q (q (w 0x5962b7852f04a2 0x193c4358cf90dbd 0x5942d68a810d52 0x328c0ab80b10056) (w 0x1b402880fb02e6 0x2c6037807f043a 0x2c400c833304b9 0x114006806101ca)) (q (w 0x1140ad801280c3 0x311a072c0610163 0x3ee1ea813d02be 0xccc07a810102c5) (w 0x18407280fb0032 0x116006813d008a 0x11602284f30019 0x29c099810b0389))) (q (q (w 0x2b40378157048e 0xb74070825d0de6 0x112030c0630096 0x18462340a7804e) (w 0x36022800d014e 0x1165d2850306b9 0x372030c04b1169 0x1841b940a79296)) (q (w 0x2b63d8890d00c3 0x38664281290679 0xdca072c04b0025 0xf5c04d40fb8096) (w 0xfc1a080e08203 0x149c41980b5186e 0x76412985670ada 0x38664d8d271822)))))))) (q (q (q (q (q (q (q (w 0x14442d1800102d5 0x3840158a230a4e 0x1a8a000c4ed17ae 0x13ec00086af08ce) (w 0x3405680fb113a 0x2b407d84f31732 0x38627680ac8003 0x3ee022815d1199)) (q (w 0x5f415e88470e55 0x764129806f0ace 0x23640c0821d01f6 0xe244bf81d91a0a) (w 0x30fc57e84fb0942 0x173c0c040fb8faa 0x30fa099c7d5068a 0x25fc09981d9092a))) (q (q (w 0x343ea8afd09f6 0x4640708001015a 0xf9405684f30002 0x60008c470002) (w 0xf5c04d80ad804e 0x4140464119801a 0x34025811901b6 0x2b462340018002)) (q (w 0x7ac07e40018002 0x3fc043816101ea 0x2c402980e4801b 0x4a411a40ad8002) (w 0x2c60808025804a 0xe7c45a84ed01f5 0xf9400080ad0162 0x311c00080ad0162)))) (q (q (q (w 0x2b600080ad0162 0x9b2058c01f028d 0xca400040db830e 0x402980b1188e) (w 0x3ee012800081cb 0x11444ec82b909d1 0x1bc00c848f16c2 0xd144ae40f781ee)) (q (w 0x2f5c6088d2704ae 0x3b407b812f1732 0x97407d809b003e 0xac02580b100d2) (w 0x394056800101b2 0xf54032868e8137 0x8d406c800b04da 0x2b4072809b066e))) (q (q (w 0x26e04d8c470002 0x7c085809d188d 0x33a404d8001004e 0x26e00080db004f) (w 0x25fc2ce82310ac9 0x2bf461e817305fa 0x36401588b5187e 0x11403280e10d1e)) (q (w 0x36401283d5066e 0x26c034806d01ca 0x972000c0270002 0x289c24b4025829a) (w 0x252c12340278112 0x427c8060808b 0x600084f90f16 0x26e5e880618d26))))) (q (q (q (q (w 0x12c04d409d81be 0x1d2056c0130137 0x552012c09b004a 0x9407a8103057a) (w 0x26c056809d0032 0x168c26b40258002 0x149c37786210dbe 0x187204eca230fb2)) (q (w 0x1ae435186a7052e 0xd42056c6410d62 0x401280b187b2 0x21ca009c0130096) (w 0x13ec04e40df83b2 0x50433f84ed09f2 0x12c03c821d113e 0x1c104409d8056))) (q (q (w 0x27418840e182e2 0x53c17b802701c2 0x9400084ed054a 0x4c03c804b00c2) (w 0x6c1608272804f 0xbd4179841308ee 0x401b81af0932 0x38407a401b810e)) (q (w 0x4033801b013b 0x4c03c8087004a 0xda200dc04b0552 0x323405683110846) (w 0xdc04e4067917e 0x9c00d802b00ce 0x13e427d8079043a 0x12c012800109da)))) (q (q (q (w 0x33a00dc061010e 0x6c000808901c2 0x58a009c0250026 0x4c09a8333021e) (w 0x2c2009c001004a 0x6e000809b0096 0xd6c179847b012d 0x2654100402586a2)) (q (w 0xc44646831706d2 0x9401580278cfe 0x12c00980510152 0x13b427c84fb00c2) (w 0x96000801b0136 0x1a6429780b30625 0x29a424681b1039e 0xbbc04b83410072))) (q (q (w 0x3d4204841308f6 0x1b41a880e105e6 0x4c032808f010e 0x26c27c80610096) (w 0x4c04680010036 0x26540d3401b804a 0x2cc64a831706d2 0x12c009806d163e)) (q (w 0x26c27684f900c2 0x6e00d802b004a 0x34c0bd402586e6 0x1c12e84f1024e) (w 0x400d810f02d2 0x114011824a8073 0xc342434023829a 0x21c405985290b96)))))) (q (q (q (q (q (w 0xf34011806f02fa 0x14412e8039025a 0x9400d801300da 0x13c403e80a68047) (w 0x21c43ec88768073 0x11610e806b03da 0x2c4418685cb1699 0x5f443880b30a52)) (q (w 0xac01c804500de 0x9740b483670d42 0x94011810f011a 0x6c009806d0002) (w 0x41828bd08027 0x72a009c0130036 0x5a4003802388f6 0x4c01cc25d021e))) (q (q (w 0x552009c0010036 0x2009c013004a 0x4e00d80130072 0xb241fa8c350cf9) (w 0x78c1d2401b821a 0x4341ec804b057a 0x9600080130036 0x941e98a6501e1)) (q (w 0x6e00080130036 0x100400e800b0255 0x434025808707b2 0x1fca005c0010026) (w 0x44c3798309018a 0x6c086800b02c6 0x9ba005c0010026 0x2c04981250046)))) (q (q (q (w 0x4009810d0036 0x40848bd08017 0x372009c04b07b2 0x13dc0bd894b029a) (w 0x5a40b180070b9a 0x40058013021e 0x4e3498154800f 0x2c27980070002)) (q (w 0x3415e8426800f 0x2c07e81eb023e 0x6e0038001021a 0x58c00d86f301e9) (w 0x3f40f5811f001a 0x2c003810d01fe 0x36c0aa40078002 0x4043837c8017))) (q (q (w 0x2dc009400d800e 0x4e0038001001a 0x1c06c800d0179 0x1c005801b8002) (w 0xdec00783a48017 0x400984f5001a 0x25c4a58007003e 0x13dc032868f003e)) (q (w 0x2c00d805301b2 0x41be8013000e 0x3a4068400b800e 0x36400080bd01de) (w 0x272006c00b000e 0xdf40058001010e 0x9a007c001000e 0xdc05484f901b6))))) (q (q (q (q (w 0x36401580eb019e 0x13cc27d8091001e 0x1c000800d09da 0x1a4c013400f8016) (w 0x3c03480a909f2 0x13b427984fb0122 0x4015800b001a 0x1c098800701b2)) (q (w 0x2003cc2f0003 0x7440db400b98d6 0x13b4003400d82fe 0x4e27d8006801f) (w 0x1cd200dc0730981 0xf3c49685b10af6 0x1724478848705ca 0x22bc0918567036a))) (q (q (w 0x19c45ea842104a6 0x760ec84a108d2 0x7e59c877b1909 0x159c2ec801b0499) (w 0x8bc46c401b83b2 0x1c42db83890a0a 0x2cc05a800d00f6 0x37c015801f0e6a)) (q (w 0xf5c5ea8931003a 0x6c423852703b2 0x19c43a887710942 0x36237800108d2) (w 0x1a00dc4690d5d 0x740ac401f89e6 0x76412985670a8a 0x540b78080803b)))) (q (q (q (w 0x48c00e80e30092 0x159c293800d016a 0x1084003800104a6 0x1dbc0ec86550ce2) (w 0x1dc400986e5003e 0x4234800709da 0x1abc2348000801b 0x2e74000400d801a)) (q (w 0xa0461b400d801a 0x168c29488690712 0x13cc00240158a4e 0x1b9405985270ace) (w 0x11a4006806d0026 0x9c400040058002 0x30bc000801b000a 0x309c00040058002))) (q (q (w 0x7622f8000801b 0x2f9c000401f8cb2 0xc3a012c4ed0047 0x13c4271402788be) (w 0x201bc4ed0002 0x15e42758025004e 0x22aa012c4ed006e 0x9e011800109f6)) (q (w 0x1ab41bf88530081 0x1c6401e8269053e 0xb942088252806f 0x1c2423f83410676) (w 0x15ec2d884f9079e 0x10841f580370e0e 0x1b438b82910cd2 0x18043cf849d0166))))))) (q (q (q (q (q (q (w 0x3004051803f0086 0x4279802708d6 0x9e0118025000a 0x4013846b0c91) (w 0xde5db8000804f 0x308c0004027804e 0x2e40288bee8073 0xec401a836e807b)) (q (w 0x1d2201ac3890686 0xba42f6803509ea 0x21542b3803d0e72 0x14a42958527110e) (w 0x27c015804d1446 0x117c3ac86e9061e 0xe416180010842 0x940138001184e))) (q (q (w 0x15ec073403d800a 0x51405981db03a6 0x26ac0f380150f76 0xd0453d87390712) (w 0x108409c87a90e92 0x1063be86750eb2 0x25439c801516a1 0x1db4020802b1446)) (q (w 0x13dc22f87590efa 0x309c01c80010842 0x9c012803d0002 0x25ac0014039800a) (w 0x1d3c3c281d70086 0x1d9415586ef0e7e 0x184a001c3410cf6 0x10c68a81a515ea)))) (q (q (q (w 0x12a437d88fb115e 0x13cc1a0800314ae 0x29ec09c82870f52 0x1401280270072) (w 0xf9c19687848007 0xd43c1403d8dde 0x221c01e82ed05d2 0x70c29485cb02a6)) (q (w 0xac511852b009a 0xc279809509f2 0x9c01c84210586 0x13ec01c4003804a) (w 0x23bc45740038006 0x13cc01ec4650dce 0x17c4015804d0072 0x14013800307b2))) (q (q (w 0x119403b40418002 0x400184f9008b 0x7c001c0390082 0xe604a8026803f) (w 0x23b432e8d1f0f75 0x13ec3278ce70682 0x1409c87a909e6 0x7c0018027004a)) (q (w 0x20d432340058072 0x18f401382c30c9e 0x192c00f80250cbe 0xc01c864d000a) (w 0xc329801f09f2 0x163d380038002 0x7e00180170001 0x25435388350e39))))) (q (q (q (q (w 0xb0c35c86630d52 0x13e40cd87a90056 0xc002801f0c6e 0x1802001c001004a) (w 0x1b640e781e5027e 0xec07a400580c6 0x73403f80a5020e 0xb942fb401f8392)) (q (w 0x7e00f817d11e2 0x542012c46b0001 0x303a013c063000a 0x1e8400f84c300b2) (w 0x94c2b3856b0b92 0x1438b80630db2 0x13b438c87171256 0x33ac0138716803f))) (q (q (w 0x1f42013c003004a 0xe63828345000a 0x24ac03186d9003e 0x10603684ed0e2e) (w 0xec088812b0065 0x1554015821d00ea 0x1b40208707106a 0x24ac03186d90cd2)) (q (w 0xfc27687190e2e 0x214c1a086908067 0x7c0288a45000a 0x1c6438b80630db2) (w 0x1b6401c801f89da 0x13b438b892b00c6 0x1c1c00a80b28073 0x108401380330072)))) (q (q (q (w 0x1c5c495870b08de 0x13b4012871919d6 0x45db80030046 0x5427c8708802b) (w 0x200ac023004a 0x2cc400a802597aa 0x11043bd80f2802b 0xce53d80f2804f)) (q (w 0x30bc0018c27002a 0xc00a80a10002 0x5401980028073 0xf5c49880268067) (w 0xe400a80030066 0x9c1ec8a38804f 0x28400080150006 0x45a001c003002a))) (q (q (w 0xef42f94015851a 0x9e12981d70c2a 0x282019c05d05fd 0x27cc001403981e6) (w 0x1060008be7185e 0x14c00a404989da 0xd043e8401580ba 0xa4438b8c01106e)) (q (w 0x203c00f86a08097 0xc27684f30096 0x1f4200ac003002a 0x3004276801f8522) (w 0x7a025c4f30e2e 0xd1402584ed000a 0x1c5c45580150e0a 0x2f540208bb709e6)))))) (q (q (q (q (q (w 0x16000846b0e12 0x562d6856f04ed 0x1400fc8f30005 0xc4f980048097) (w 0x16606b800280a3 0x13b46568c190059 0x18c41c580590e46 0x14439a86e50e8a)) (q (w 0x12c034805300da 0xc002800108d2 0xb63e980058082 0xb2020c00301ae) (w 0x3244f7401f803e 0x1cf40ee8c928097 0x32b4353873f0c0a 0x168c2d388390f42))) (q (q (w 0x13dc015863f0786 0xd82028c06309e2 0x1cbc30384f705d2 0x924028805f0d52) (w 0x13c445f80630056 0x1b402980690096 0xc0168041003e 0x13e45f34005800a)) (q (w 0xb60028001003f 0x32a436e885d0dd9 0x10649985fd0dde 0x170a025c4f50009) (w 0x98c00f4027804e 0x14600280030002 0x45414888531091 0x12423588ab0e2e)))) (q (q (q (w 0x1400089bd018e 0x12c49980510056 0x14600188f30006 0x14402d8323003d) (w 0x7e0008003000a 0xc00280cb09b1 0x13f4002401f803e 0x1e84448401f803e)) (q (w 0x104013845f0ad6 0x14c49980330056 0x14000803900d2 0xb4001801f00a6) (w 0x1427c804b0092 0x27ba00fc00509fa 0xb4002801f0196 0x32cc54a40038006))) (q (q (w 0x7e4558000800b 0x9e07a84150e95 0x16f41e981210022 0x24cc31f80050023) (w 0xc940158ab919d6 0x7a002c0030012 0x7e0018ab9115e 0xc9400284f51266)) (q (w 0x522002c0030012 0xce001802d803a 0x4ea002c0050049 0xe600183d30186) (w 0xc020c46b01e1 0x2edc00280498002 0xc00440058002 0x6ec01484c48097))))) (q (q (q (q (w 0x164c42d85590bb2 0xf4c648827519e2 0x10643a54029868e 0xf4c04c803b01ea) (w 0x22a028c3d30116 0x50c060868f00ca 0xc1e98a830c32 0x40048bd480b3)) (q (w 0x16e0008bb70006 0xbc413984130e95 0xc1e980530d02 0x1a3c00c802680bb) (w 0xc1e9812100ba 0x14011805b17aa 0x2002c0370002 0x352c000402789c6))) (q (q (w 0x43018c2680b7 0xffa02ec003000a 0x2ae4013801708be 0x3c402e83250002) (w 0x309c00180050586 0x13cc00384f30002 0xc301805a80bb 0xa455f405f800a)) (q (w 0x119422f86e70dd2 0x24cc000805f0056 0x1a7c021805d0dda 0xc00282c301e2) (w 0x463586450bfa 0x6408e80f48053 0xa2c34786b5050a 0x183414986b08033)))) (q (q (q (w 0xc16180f10c06 0x24cc659800108ca 0x1416180f100ba 0x41c280030052) (w 0xa4c30540438006 0x24cc00084690d5e 0x3c402e80430052 0xa600180050586)) (q (w 0x10e00183850001 0x144f980298052 0x13cc02fc00700bb 0x402e8c6a80c3) (w 0x3e02e800e80cb 0x2010c0211671 0x35c014406798e6 0x5461b4069800a))) (q (q (w 0x1c41a487710e6a 0xac02f800108d2 0x19c01480690042 0x1740308065001e) (w 0xc00282c301e2 0x2e7402e80010476 0x1802002c05d0002 0x65455c400f8506)) (q (w 0x3c54d800307a6 0xac192863f0f12 0x13dc27d800909fa 0x2600280630006) (w 0xc00284fb0059 0x260048024801f 0x1200ac4fd0009 0x245db402989ee))))))))) (q (q (q (q (q (w 0xf4c2e940098002 0x13ec016cc270006 0x4c00480050002 0x13ec0184009800a) (w 0x4e00280090002 0xc600480210049 0x103c04185490b69 0xbac0dc80f9094e)) (q (w 0x77431985631976 0x216c3d080470a5a 0x18c43b887350ab2 0x168c2d3860b0ede) (w 0xf0c234845f0b5a 0x4c5738031117e 0x3c278802b0c7e 0x2406a80010052))) (q (q (w 0x402280050006 0x241cf8015000a 0x1dba002c00500c6 0x254011400999fe) (w 0x1bb41a28010801f 0xac0018ab90dbe 0x5623587168027 0x1e7413a8593065d)) (q (w 0x1340ec83451402 0xf4c2798001002a 0x134009875d0006 0x12c01580031572) (w 0x2ae2007c00f09e6 0x4601580030022 0x254012800f0795 0x1402a8242801f)))) (q (q (q (w 0x3d2009c003010a 0x4dc09d853b03d2 0x14001801309fe 0x9ac20e847c8027) (w 0x5341bc80af144e 0xec22680bb0872 0x3340f4811b16c2 0xe409d80550a76)) (q (w 0x3c00984ed09e6 0x1c92007c0050006 0xd42dc82e5093e 0x21a42d18c370686) (w 0x10842948527110e 0x1dfc3ac8a230712 0x4026845f0e72 0x144161802b1572))) (q (q (w 0x5c00184eb0096 0xc00080ab0002 0x4e0008c2f001e 0x3484026830f003d) (w 0xcc015801d0d66 0x2ae40098001004e 0x1240008c2f0006 0x4200ac4f30027)) (q (w 0x11ac3848717068a 0x4025802b009a 0x434280150026 0x442f880188023) (w 0x3c00183d30242 0x46012800f8026 0x2600084690011 0xfc017828914ad))))) (q (q (q (q (w 0x6c00180050012 0x5400780010016 0x13400440118022 0x44015800b0036) (w 0x10c00a8001001e 0x2600180010082 0x427c809517cd 0xe1c000400f8012)) (q (w 0x2400784f90006 0x24279800c8013 0x13b4004800c801f 0x46026803c801b) (w 0x245db40138056 0x52c3d440158002 0x40098005002a 0x431b800f0012))) (q (q (w 0x301441d40178012 0xb9445d84650e6e 0xb3414a80571312 0x543d482870682) (w 0x3400b80050002 0x3c00080130012 0x2400086370012 0x10c0048001173a)) (q (w 0x3600080030082 0xac23280110d61 0xd643d480148023 0x3c008800d000a) (w 0x10402180090002 0x2fa004c0010006 0xc8a006c00307a6 0x12c02c400f809e)))) (q (q (q (w 0x309c008c00913e6 0x4402d40138002 0x5e1278036802b 0x3e0028053001d) (w 0x1ddc60282bf15f5 0xdc00784651176 0x4400a80170056 0x4c276839f09e6)) (q (w 0x1c007c0090002 0x92008c4ed000f 0x3c0054013801e 0xd1469e890a8017) (w 0x1dbc3a287710e6a 0xac01084690d5e 0x4279800b01ae 0x4c003800f0012))) (q (q (w 0x3c0008b9d0022 0x14065800c800f 0x13e400480070f16 0x32c4f78037000e) (w 0x1040028009000e 0x1f4c001c0030002 0x140168000800b 0xc27d8001185e)) (w 0x309fa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h67 h69 h95 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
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
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1464,(R (R Z2642 u119 119) u123 123),Z3928⟩,⟨Z638,Z1780,Z2921,Z4019⟩,⟨(R u67 Z949 67),Z2117,Z3317,Z4099⟩,⟨Z1242,(R (R Z2328 u111 111) u125 125),Z3644,Z4165⟩⟩,⟨⟨(R u67 Z344 67),Z1502,Z2700,Z3946⟩,⟨Z706,Z1892,Z2966,Z4036⟩,⟨(R u82 Z1009 82),(R u98 Z2163 98),Z3452,Z4117⟩,⟨(R u82 Z1316 82),Z2361,Z3756,(R u82 Z1316 82)⟩⟩,⟨⟨Z515,Z1536,Z2767,Z3964⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1955 u104 104),(R (R Z3093 u59 59) u64 64),Z4054⟩,⟨(R u18 Z1081 18),Z2223,Z3524,Z4133⟩,⟨Z1370,(R u40 Z2446 40),Z3817,Z1370⟩⟩,⟨⟨(R u67 Z558 67),(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2817 55) 63),Z3981⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u8 Z2026 8) 40),(R (R Z3201 u61 61) u64 64),Z4071⟩,⟨Z1167,Z2262,Z3595,Z4149⟩,⟨Z1411,(R u34 (R u18 Z2561 18) 34),Z3863,Z1411⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z1472 u61 61),Z2647,Z3933⟩,⟨Z660,(R u67 Z1790 67),(R (R Z2935 u59 59) u61 61),Z4024⟩,⟨(R u67 Z953 67),(R u34 Z2131 34),Z3325,Z4105⟩,⟨Z1265,Z2332,Z3697,Z1265⟩⟩,⟨⟨(R u1 Z417 1),Z1509,Z2710,Z3951⟩,⟨Z721,(R (R Z1904 u69 69) u97 97),Z2989,Z4041⟩,⟨Z1038,Z2179,Z3462,Z4121⟩,⟨(R u82 Z1325 82),Z2367,Z3762,(R u82 Z1325 82)⟩⟩,⟨⟨Z524,Z1606,Z2781,Z3969⟩,⟨Z809,(R u55 Z1970 55),(R u128 Z3110 128),Z4058⟩,⟨(R u82 Z1107 82),Z2233,Z3555,Z4137⟩,⟨(R (R Z1390 u95 95) u123 123),(R u128 Z2480 128),Z3833,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z614,(R u98 Z1735 98),(R u63 (R u55 Z2824 55) 63),Z3993⟩,⟨(R u82 Z906 82),Z2076,(R Z3228 u125 125),Z4075⟩,⟨(R (R Z1181 u95 95) u119 119),Z2275,Z3615,Z4153⟩,⟨Z1423,(R u98 (R u82 Z2587 82) 98),Z3873,Z1423⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z1481,Z2678,Z3937⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 Z1839 98),Z2948,Z4028⟩,⟨(R u67 Z963 67),(R u98 Z2148 98),Z3337,Z4109⟩,⟨(R (R Z1285 u73 73) u81 81),Z2339,Z3722,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z424 1),Z1516,Z2745,Z3955⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1911 34),Z2997,Z4045⟩,⟨Z1053,(R (R Z2196 u47 47) u59 59),Z3488,Z4125⟩,⟨Z1337,Z2374,Z3773,Z1337⟩⟩,⟨⟨Z544,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2788,Z3973⟩,⟨Z819,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u128 Z3116 128),Z4062⟩,⟨(R u82 Z1120 82),Z2250,Z3572,Z4141⟩,⟨Z1395,Z2513,Z3841,Z1395⟩⟩,⟨⟨Z622,(R u98 Z1740 98),(R u55 Z2860 55),Z4005⟩,⟨(R u82 Z912 82),Z2089,(R u128 (R u127 Z3294 127) 128),Z4079⟩,⟨Z1215,(R (R Z2299 u47 47) u61 61),Z3620,Z4157⟩,⟨Z1427,(R u55 Z2600 55),Z3881,Z1427⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z1497 u95 95) u125 125),Z2682,Z3941⟩,⟨Z698,Z1875,(R (R Z2961 u123 123) u125 125),Z4032⟩,⟨(R u82 Z997 82),(R u98 Z2157 98),Z3412,Z4113⟩,⟨(R u18 Z1297 18),Z2351,Z3737,(R u18 Z1297 18)⟩⟩,⟨⟨Z497,Z1532,(R (R Z2750 u119 119) u125 125),Z3959⟩,⟨Z752,(R u98 Z1936 98),Z3017,Z4049⟩,⟨(R Z1071 u81 81),(R (R Z2217 u111 111) u123 123),Z3495,Z4129⟩,⟨(R (R Z1364 u31 31) u59 59),Z2378,Z3800,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z548,(R u128 Z1650 128),(R u63 (R u55 Z2808 55) 63),Z3977⟩,⟨(R Z829 u72 72),(R u40 Z2019 40),Z3197,Z4067⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2256,Z3579,Z4145⟩,⟨Z1401,(R (R Z2539 u81 81) u97 97),Z3858,Z1401⟩⟩,⟨⟨Z632,(R (R Z1769 u3 3) u36 36),(R u128 Z2900 128),Z4013⟩,⟨Z922,Z2102,(R u128 (R u127 Z3298 127) 128),Z4091⟩,⟨(R Z1233 u72 72),Z2320,Z3637,Z4161⟩,⟨Z1442,(R u55 Z2607 55),Z3923,Z1442⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z1469 u31 31) u61 61),(R Z2643 u119 119),Z3929⟩,⟨Z647,(R u67 Z1781 67),Z2922,Z4020⟩,⟨Z950,(R u34 Z2119 34),Z3318,Z4101⟩,⟨Z1248,Z2329,Z3651,Z4166⟩⟩,⟨⟨(R u67 Z345 67),Z1503,(R u55 Z2701 55),Z3947⟩,⟨Z707,(R (R Z1900 u69 69) u97 97),Z2968,Z4038⟩,⟨(R u82 Z1011 82),Z2166,Z3456,Z4118⟩,⟨(R u82 Z1319 82),Z2362,Z3758,(R u82 Z1319 82)⟩⟩,⟨⟨Z518,Z1547,Z2768,Z3965⟩,⟨Z804,Z1958,(R (R Z3094 u59 59) u64 64),Z4055⟩,⟨(R u18 Z1083 18),Z2224,Z3525,Z4134⟩,⟨Z1381,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3820,Z1381⟩⟩,⟨⟨Z565,(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2820 55) 63),Z3983⟩,⟨(R u18 Z890 18),(R u40 (R u8 Z2031 8) 40),(R u128 Z3214 128),Z4072⟩,⟨(R (R Z1177 u95 95) u119 119),Z2267,Z3596,Z4150⟩,⟨Z1412,(R u98 (R u82 Z2577 82) 98),Z3864,Z1412⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1473 u31 31) u61 61),Z2652,Z3934⟩,⟨(R (R Z665 u69 69) u73 73),(R u67 Z1791 67),(R (R Z2938 u59 59) u61 61),Z4025⟩,⟨(R u67 Z960 67),(R u34 Z2134 34),Z3327,Z4106⟩,⟨Z1268,Z2333,Z3716,Z1268⟩⟩,⟨⟨(R u1 Z420 1),Z1510,(R Z2725 u61 61),Z3952⟩,⟨Z724,Z1905,Z2990,Z4042⟩,⟨Z1046,(R (R Z2191 u47 47) u59 59),Z3463,Z4122⟩,⟨(R u82 Z1329 82),Z2368,Z3763,(R u82 Z1329 82)⟩⟩,⟨⟨Z528,(R (R (R Z1627 u16 16) u24 24) u31 31),Z2782,Z3970⟩,⟨Z810,Z1997,Z3111,Z4059⟩,⟨(R u82 Z1109 82),Z2235,Z3559,Z4138⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2483 u104 104) u111 111),Z3835,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z615 u68 68),(R u98 Z1736 98),(R u63 (R u55 Z2826 55) 63),Z3995⟩,⟨(R u82 Z907 82),Z2077,(R u128 (R u127 Z3291 127) 128),Z4076⟩,⟨Z1210,Z2276,Z3616,Z4154⟩,⟨Z1424,Z2594,Z3874,Z1424⟩⟩⟩,⟨⟨⟨(R (R u4 (R (R Z165 u2 2) u3 3) 4) u36 36),Z1490,Z2679,Z3938⟩,⟨Z671,(R (R Z1850 u68 68) u104 104),Z2958,Z4029⟩,⟨Z970,(R u98 Z2151 98),Z3339,Z4110⟩,⟨(R (R Z1286 u73 73) u81 81),Z2341,Z3724,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z426 1),Z1527,(R (R Z2747 u119 119) u125 125),Z3956⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u40 (R u34 Z1916 34) 40),Z2998,Z4046⟩,⟨Z1058,Z2198,Z3489,Z4126⟩,⟨Z1341,Z2375,Z3774,Z1341⟩⟩,⟨⟨Z545,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2789,Z3974⟩,⟨(R Z824 u72 72),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3177,Z4063⟩,⟨Z1126,Z2252,Z3574,Z4142⟩,⟨Z1398,Z2525,Z3847,Z1398⟩⟩,⟨⟨Z628,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 (R u40 Z2862 40) 55),Z4007⟩,⟨(R u82 Z914 82),Z2091,(R u128 (R u127 Z3295 127) 128),Z4081⟩,⟨Z1217,(R (R Z2300 u47 47) u61 61),Z3632,Z4158⟩,⟨Z1428,(R u55 Z2601 55),Z3918,Z1428⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R (R Z1499 u95 95) u125 125),Z2683,Z3943⟩,⟨Z700,Z1880,(R Z2963 u125 125),Z4033⟩,⟨(R u82 Z998 82),(R u98 Z2158 98),Z3417,Z4114⟩,⟨(R u18 Z1303 18),Z2356,Z3739,(R u18 Z1303 18)⟩⟩,⟨⟨Z498,Z1533,(R (R Z2752 u119 119) u125 125),Z3960⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1937 98),Z3071,Z4050⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2219 u111 111) u123 123),Z3496,Z4130⟩,⟨(R (R Z1366 u31 31) u59 59),Z2379,Z3801,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u67 Z555 67),(R u128 Z1651 128),(R u63 (R u55 Z2811 55) 63),Z3978⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u8 Z2020 8) 40),(R (R Z3198 u61 61) u64 64),Z4068⟩,⟨Z1156,Z2257,Z3589,Z4146⟩,⟨Z1403,(R u34 (R u18 Z2551 18) 34),Z3859,Z1403⟩⟩,⟨⟨Z633,Z1777,(R u128 Z2903 128),Z4015⟩,⟨Z926,(R (R Z2112 u73 73) u97 97),(R u128 (R u127 Z3299 127) 128),Z4093⟩,⟨(R Z1234 u72 72),(R (R Z2323 u111 111) u125 125),Z3639,Z4162⟩,⟨Z1446,(R u55 Z2613 55),Z3924,Z1446⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z1470 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3930⟩,⟨Z648,(R u67 Z1782 67),(R (R Z2933 u59 59) u61 61),Z4022⟩,⟨(R u67 Z951 67),(R u34 Z2122 34),Z3319,Z4103⟩,⟨Z1260,Z2330,Z3661,Z4167⟩⟩,⟨⟨Z346,Z1504,(R u55 Z2703 55),Z3949⟩,⟨Z713,(R (R Z1901 u69 69) u97 97),Z2977,Z4039⟩,⟨Z1023,Z2170,Z3458,Z4119⟩,⟨(R u82 Z1322 82),Z2363,Z3759,(R u82 Z1322 82)⟩⟩,⟨⟨Z519,Z1548,Z2773,Z3966⟩,⟨Z806,(R u55 (R u40 Z1961 40) 55),(R (R Z3096 u59 59) u64 64),Z4056⟩,⟨(R u18 Z1094 18),Z2229,Z3536,Z4135⟩,⟨(R Z1388 u95 95),(R u128 Z2473 128),Z3823,(R Z1388 u95 95)⟩⟩,⟨⟨(R Z588 u16 16),(R u34 (R u1 Z1669 1) 34),(R u63 (R u55 Z2821 55) 63),Z3985⟩,⟨(R u18 Z891 18),Z2064,(R u128 Z3216 128),Z4073⟩,⟨(R (R Z1179 u95 95) u119 119),Z2270,Z3613,Z4151⟩,⟨Z1413,(R u98 (R u82 Z2583 82) 98),Z3866,Z1413⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1478,Z2656,Z3935⟩,⟨(R (R Z666 u69 69) u73 73),(R u67 Z1792 67),Z2946,Z4026⟩,⟨Z961,(R u34 Z2137 34),Z3328,Z4107⟩,⟨Z1274,Z2335,Z3718,Z1274⟩⟩,⟨⟨(R u1 Z421 1),Z1513,Z2732,Z3953⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u40 (R u34 Z1906 34) 40),Z2994,Z4043⟩,⟨Z1048,(R (R Z2193 u47 47) u59 59),Z3465,Z4123⟩,⟨(R u82 Z1331 82),Z2370,Z3764,(R u82 Z1331 82)⟩⟩,⟨⟨Z531,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2783,Z3971⟩,⟨Z813,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u128 Z3114 128),Z4060⟩,⟨(R u82 Z1113 82),Z2239,Z3560,Z4139⟩,⟨(R (R Z1393 u95 95) u123 123),Z2488,Z3837,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z618,(R u98 Z1737 98),(R u55 Z2829 55),Z3997⟩,⟨(R u82 Z909 82),Z2086,(R u128 (R u127 Z3292 127) 128),Z4077⟩,⟨Z1212,Z2283,Z3618,Z4155⟩,⟨Z1425,(R u55 Z2595 55),Z3875,Z1425⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1495 u95 95) u125 125),Z2680,Z3939⟩,⟨(R Z694 u16 16),Z1852,(R (R Z2959 u123 123) u125 125),Z4030⟩,⟨(R u18 Z972 18),(R u98 Z2152 98),Z3341,Z4111⟩,⟨Z1288,Z2343,Z3733,Z1288⟩⟩,⟨⟨Z459,Z1528,(R (R Z2748 u119 119) u125 125),Z3957⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u40 (R u34 Z1917 34) 40),Z3001,Z4047⟩,⟨Z1064,Z2200,Z3491,Z4127⟩,⟨Z1355,Z2376,Z3794,Z1355⟩⟩,⟨⟨(R u67 Z546 67),(R (R (R Z1632 u16 16) u24 24) u64 64),Z2795,Z3975⟩,⟨(R Z827 u72 72),(R (R Z2010 u111 111) u119 119),Z3194,Z4064⟩,⟨Z1129,Z2253,Z3575,Z4143⟩,⟨Z1399,(R (R Z2537 u81 81) u97 97),Z3848,Z1399⟩⟩,⟨⟨Z630,Z1746,(R u55 (R u40 Z2865 40) 55),Z4009⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2093,(R u128 (R u127 Z3296 127) 128),Z4083⟩,⟨(R Z1231 u72 72),(R (R Z2302 u47 47) u61 61),Z3633,Z4159⟩,⟨Z1429,Z2604,Z3919,Z1429⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z1500,Z2697,Z3944⟩,⟨Z701,Z1881,(R (R Z2964 u123 123) u125 125),Z4034⟩,⟨(R u82 Z1000 82),(R u98 Z2160 98),Z3432,Z4115⟩,⟨(R u18 Z1306 18),Z2357,Z3741,(R u18 Z1306 18)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1534,Z2753,Z3961⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1938 98),Z3087,Z4051⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2221 u111 111) u123 123),Z3505,Z4131⟩,⟨(R (R Z1367 u31 31) u59 59),Z2380,Z3813,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u67 Z556 67),(R Z1653 u95 95),(R u63 (R u55 Z2814 55) 63),Z3979⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 (R u8 Z2021 8) 40),(R (R Z3199 u61 61) u64 64),Z4069⟩,⟨Z1158,Z2258,Z3591,Z4147⟩,⟨Z1404,(R u34 (R u18 Z2557 18) 34),Z3860,Z1404⟩⟩,⟨⟨Z634,Z1778,(R (R Z2908 u104 104) u119 119),Z4017⟩,⟨(R Z940 u3 3),(R (R Z2114 u73 73) u97 97),(R u128 (R u127 Z3300 127) 128),Z4095⟩,⟨Z1235,(R (R Z2325 u111 111) u125 125),Z3641,Z4163⟩,⟨Z1447,Z2636,Z3925,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z1471 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3931⟩,⟨Z654,Z1789,(R (R Z2934 u59 59) u61 61),Z4023⟩,⟨Z952,(R u34 Z2128 34),Z3324,Z4104⟩,⟨Z1262,Z2331,Z3670,Z1262⟩⟩,⟨⟨(R u1 Z414 1),Z1507,(R u55 Z2704 55),Z3950⟩,⟨Z718,(R (R Z1903 u69 69) u97 97),Z2978,Z4040⟩,⟨Z1025,Z2174,Z3460,Z4120⟩,⟨(R u82 Z1323 82),Z2364,Z3760,(R u82 Z1323 82)⟩⟩,⟨⟨Z522,Z1552,Z2776,Z3967⟩,⟨Z807,(R u55 (R u40 Z1964 40) 55),(R u128 Z3108 128),Z4057⟩,⟨(R u82 Z1103 82),Z2230,Z3553,Z4136⟩,⟨(R (R Z1389 u95 95) u123 123),(R u128 Z2477 128),Z3824,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z612 u68 68),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u63 (R u55 Z2823 55) 63),Z3987⟩,⟨(R u18 (R Z900 u2 2) 18),Z2067,(R u128 Z3217 128),Z4074⟩,⟨(R (R Z1180 u95 95) u119 119),Z2274,Z3614,Z4152⟩,⟨Z1421,(R u98 (R u82 Z2586 82) 98),Z3868,Z1421⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u68 68),Z1479,(R Z2670 u36 36),Z3936⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1827 98),Z2947,Z4027⟩,⟨(R u67 Z962 67),(R u98 Z2145 98),Z3333,Z4108⟩,⟨(R (R Z1282 u73 73) u81 81),Z2337,Z3719,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z423 1),Z1515,Z2736,Z3954⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u34 Z1910 34),Z2995,Z4044⟩,⟨Z1051,(R (R Z2195 u47 47) u59 59),Z3467,Z4124⟩,⟨(R u82 Z1332 82),Z2371,Z3765,(R u82 Z1332 82)⟩⟩,⟨⟨(R u67 Z543 67),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2787,Z3972⟩,⟨Z816,(R (R Z2006 u104 104) u111 111),(R u128 Z3115 128),Z4061⟩,⟨(R u82 Z1115 82),Z2242,Z3561,Z4140⟩,⟨Z1394,Z2511,Z3840,Z1394⟩⟩,⟨⟨Z621,(R u98 Z1739 98),Z2859,Z3999⟩,⟨(R u82 Z910 82),Z2088,(R u128 (R u127 Z3293 127) 128),Z4078⟩,⟨Z1213,(R (R Z2297 u47 47) u61 61),Z3619,Z4156⟩,⟨Z1426,Z2598,Z3879,Z1426⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1496 u95 95) u125 125),Z2681,Z3940⟩,⟨(R (R Z695 u6 6) u16 16),Z1866,(R (R Z2960 u123 123) u125 125),Z4031⟩,⟨(R u18 Z985 18),(R u98 Z2154 98),Z3352,Z4112⟩,⟨(R u18 Z1293 18),Z2345,Z3735,(R u18 Z1293 18)⟩⟩,⟨⟨(R Z484 u2 2),Z1529,(R Z2749 u119 119),Z3958⟩,⟨Z751,(R u34 Z1922 34),Z3015,Z4048⟩,⟨(R (R Z1070 u69 69) u81 81),Z2211,Z3493,Z4128⟩,⟨(R (R Z1363 u31 31) u59 59),Z2377,Z3799,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u67 Z547 67),(R u128 Z1645 128),Z2805,Z3976⟩,⟨(R Z828 u72 72),(R u40 Z2013 40),Z3196,Z4065⟩,⟨(R u55 Z1142 55),Z2254,Z3578,Z4144⟩,⟨Z1400,(R (R Z2538 u81 81) u97 97),Z3854,Z1400⟩⟩,⟨⟨Z631,Z1763,(R u128 Z2896 128),Z4011⟩,⟨Z917,Z2096,(R u128 (R u127 Z3297 127) 128),Z4085⟩,⟨(R Z1232 u72 72),Z2307,Z3635,Z4160⟩,⟨Z1430,(R u55 Z2606 55),Z3922,Z1430⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z1501,Z2699,Z3945⟩,⟨Z704,Z1886,Z2965,Z4035⟩,⟨(R u82 Z1007 82),(R u98 Z2161 98),Z3439,Z4116⟩,⟨(R u18 Z1308 18),Z2359,Z3745,(R u18 Z1308 18)⟩⟩,⟨⟨Z512,Z1535,Z2755,Z3963⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64),Z4053⟩,⟨Z1076,(R (R Z2222 u111 111) u123 123),Z3521,Z4132⟩,⟨Z1369,Z2435,Z3816,Z1369⟩⟩,⟨⟨Z557,(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2815 55) 63),Z3980⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2025 40),(R (R Z3200 u61 61) u64 64),Z4070⟩,⟨Z1161,Z2259,Z3593,Z4148⟩,⟨Z1407,(R u34 (R u18 Z2560 18) 34),Z3861,Z1407⟩⟩,⟨⟨Z637,(R u67 Z1779 67),Z2912,Z4018⟩,⟨Z948,(R (R Z2115 u73 73) u97 97),(R u128 Z3316 128),Z4097⟩,⟨Z1239,(R (R Z2326 u111 111) u125 125),Z3642,Z4164⟩,⟨Z1455,(R (R Z2641 u119 119) u123 123),Z3926,Z1455⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
