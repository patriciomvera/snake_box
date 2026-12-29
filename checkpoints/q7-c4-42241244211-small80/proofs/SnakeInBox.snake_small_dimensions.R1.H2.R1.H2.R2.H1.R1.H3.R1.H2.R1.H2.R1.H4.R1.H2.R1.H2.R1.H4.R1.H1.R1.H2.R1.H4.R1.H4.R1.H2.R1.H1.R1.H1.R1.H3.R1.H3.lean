import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2577069 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12886237248) (lf 155655) (lf 155655)) (lf 30239724199943) (lf 14027432139) (lf 139104664330421)) (node (node (lf 97317584773257) (lf 15369453626) (lf 97317584773257) (lf 97317584773257)) (lf 1450033) (lf 5704933397) (lf 3244303)) (node (node (lf 118208171532423) (lf 827482) (lf 118208171532423) (lf 118208171532423)) (lf 1396146674501730326) (lf 68725718605853) (lf 3211609)) (node (lf 18144022470673) (lf 12953518240) (lf 136905372803241) (lf 10939990040))) (node (node (node (lf 581639) (lf 16107462768) (lf 581639) (lf 581639)) (lf 1384489) (lf 13893189830) (lf 66527500640313)) (node (node (lf 5570453523) (lf 128655746220096) (lf 5570453523) (lf 5570453523)) (lf 132504104607919) (lf 48934106587159) (lf 3211559)) (node (node (lf 7969714099905612644488) (lf 15704342629) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136281) (lf 12986944727638820388896) (lf 3457383)) (node (lf 53328528744465) (lf 1745091) (lf 1941613) (lf 133051108442136))) (node (node (node (lf 110512261243017) (lf 11677769774) (lf 110512261243017) (lf 110512261243017)) (lf 90068884532266470469812234) (lf 123709085573325) (lf 942139)) (node (node (lf 117108525703317) (lf 15704342595) (lf 117108525703317) (lf 117108525703317)) (lf 63225610018867) (lf 66526426882121) (lf 3473719)) (node (node (lf 87421711769739) (lf 133056611369066) (lf 87421711769739) (lf 87421711769739)) (lf 136902151184553) (lf 8929260084949279064226) (lf 3375481)) (node (lf 106113677893777) (lf 118211393151111) (lf 1657386792527724592) (lf 126454307012636))) (node (node (node (lf 3154255883) (lf 12214640694) (lf 3154255883) (lf 3154255883)) (lf 7315267629) (lf 8855446076609906966728) (lf 3162371)) (node (node (lf 30238650327047) (lf 128656685744206) (lf 30238650327047) (lf 30238650327047)) (lf 4094107701) (lf 136903761928345) (lf 3162439)) (node (lf 720662262378037388) (lf 102816283967642) (lf 15638257891) (lf 102264245534736)) (node (lf 1466531) (lf 14027399305) (lf 16443662547) (lf 10603937822)))) (node (node (node (node (lf 1335431) (lf 13825761358) (lf 1335431) (lf 1335431)) (lf 88859811120682653817520134) (lf 14832771277) (lf 2040039)) (node (node (lf 936845489248239752) (lf 133053390143546) (lf 936845489248239752) (lf 936845489248239752)) (lf 62125695688721) (lf 7852433429) (lf 3244315)) (node (node (lf 7896026205551422750854) (lf 16107044954) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639155) (lf 139103322218709) (lf 3318163)) (node (lf 35736342749209) (lf 581699) (lf 9150634525732254580904) (lf 105563317338136))) (node (node (node (lf 11208302727) (lf 16644333688) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 53331750412361) (lf 1693419987324829752)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (lf 132503030833297) (lf 1540279456911376406) (lf 3309867)) (node (node (lf 7969822190145161560200) (lf 16241279077) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279021593) (lf 123709890961617) (lf 3342701)) (node (lf 88521357631633) (lf 1745101) (lf 132507057873069) (lf 10940022812))) (node (node (node (lf 614411) (lf 131953073193006) (lf 614411) (lf 614411)) (lf 129205167038635) (lf 132505178595529) (lf 2072701)) (node (node (lf 1237015) (lf 16241279043) (lf 1237015) (lf 1237015)) (lf 102816485367955) (lf 66526963769417) (lf 3350935)) (node (node (lf 102815008776339) (lf 136355548954736) (lf 102815008776339) (lf 102815008776339)) (lf 9150449853405433594008) (lf 893029) (lf 3506553)) (node (lf 123705863905425) (lf 1646665) (lf 132507057660081) (lf 136349911810076))) (node (node (node (lf 5301985297) (lf 131953610063926) (lf 5301985297) (lf 5301985297)) (lf 15906218155) (lf 1728595) (lf 3260675)) (node (node (lf 87421443301523) (lf 138552290541646) (lf 87421443301523) (lf 87421443301523)) (lf 7852171285) (lf 6241869907) (lf 3359055)) (node (lf 1302559) (lf 35738221977629) (lf 15503777959) (lf 113259361976336)) (node (lf 1384611) (lf 1663051) (lf 16309313715) (lf 128653464518686)))) (node (node (node (node (lf 1597579) (lf 1335386) (lf 1597579) (lf 1597579)) (lf 100616656707719) (lf 14832738445) (lf 1990871)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 62126769446929) (lf 14295916693) (lf 3490079)) (node (node (lf 84628054252200188107210760) (lf 15033213024) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 828762948696850582) (lf 139103322218653) (lf 3490145)) (node (lf 53330676293663) (lf 1630403) (lf 130307900334251) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 102266258800686) (lf 13356032135) (lf 13356032135)) (lf 12416589993) (lf 62127843434513) (lf 136905641107641)) (node (node (lf 14161240211) (lf 14362894422) (lf 14161240211) (lf 14161240211)) (lf 132504104607889) (lf 14430036119) (lf 3506479)) (node (node (lf 50031738724379) (lf 16912449637) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719529) (lf 123709823844512) (lf 3457393)) (node (lf 106113677910169) (lf 56630687899719) (lf 139104396091565) (lf 105563585773596))) (node (node (node (lf 13624369291) (lf 102266795671606) (lf 13624369291) (lf 13624369291)) (lf 129205167022219) (lf 132505178595473) (lf 68727329366077)) (node (node (lf 30238650343447) (lf 16912449603) (lf 30238650343447) (lf 30238650343447)) (lf 133603213598867) (lf 123709622509781) (lf 3506497)) (node (node (lf 837756402512576650) (lf 138555109113976) (lf 837756402512576650) (lf 837756402512576650)) (lf 4094124083) (lf 1941733) (lf 3416479)) (node (lf 8264866511433774596240) (lf 7047094345) (lf 132506990543024) (lf 95668115193886))) (node (node (node (lf 3154370567) (lf 105565599039546) (lf 3154370567) (lf 3154370567)) (lf 1062946280693907596) (lf 50033618214931) (lf 3350935)) (node (node (lf 100615985504407) (lf 15369683030) (lf 100615985504407) (lf 100615985504407)) (lf 12416622741) (lf 6107586587) (lf 3244369)) (node (lf 87971601793174) (lf 1581121) (lf 62129454243913) (lf 126453501706256)) (node (lf 1482921) (lf 99740291233316286277107722) (lf 68727597867093) (lf 138549069316126)))) (node (node (node (node (lf 73735) (lf 15436374118) (lf 73735) (lf 73735)) (lf 6715398561535624495238) (lf 114363102478534) (lf 1761463)) (node (node (lf 3422740499) (lf 123158187999296) (lf 3422740499) (lf 3422740499)) (lf 106114751783081) (lf 16443482325) (lf 3260709)) (node (node (lf 119307817394327) (lf 131956428636256) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558569) (lf 1135028616360984732) (lf 3309923)) (node (lf 35736342732817) (lf 696397) (lf 129758144512170) (lf 15369175064))) (node (node (node (lf 84122371432583) (lf 113261375242286) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034123400) (lf 53331750363153) (lf 1024091)) (node (node (lf 86321931657363) (lf 15033983072) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497320592) (lf 66526426882133) (lf 3309875)) (node (node (lf 50029859659787) (lf 133056342933606) (lf 50029859659787) (lf 50029859659787)) (lf 106115288703129) (lf 1859683) (lf 3178869)) (node (lf 123708011454623) (lf 118211393167559) (lf 9298240007367613317292) (lf 117658213859356))) (node (node (node (lf 112710479126669) (lf 113261912113206) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 132506252353737) (lf 16980541660)) (node (node (lf 47832447000599) (lf 123159127523406) (lf 47832447000599) (lf 47832447000599)) (lf 3825639475) (lf 136903762026649) (lf 3195205)) (node (lf 121506572230805) (lf 102816351084699) (lf 1612345848116297798) (lf 86871082516496)) (node (lf 417827) (lf 15638012103) (lf 7852679251) (lf 10603749406))) (node (node (node (lf 1187857) (lf 117660227125306) (lf 1187857) (lf 1187857)) (lf 96768768688294) (lf 963886882651390098) (lf 3547567)) (node (node (lf 118209782161559) (lf 133055269191766) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 53332555817037) (lf 3424599)) (node (lf 10738720918) (lf 1441187618644951072) (lf 132506789404873) (lf 136349106503696)) (node (lf 1876149) (lf 1053954476615417994) (lf 139104664576181) (lf 12215148598))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335363) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628540203047) (lf 14832738507) (lf 9298276040563618513076)) (node (node (lf 114910844690577) (lf 126456320278586) (lf 114910844690577) (lf 114910844690577)) (lf 62125695688749) (lf 6241853525) (lf 3424537)) (node (node (lf 7896026205551489900690) (lf 1876058) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1396146124410372118) (lf 53332555767837) (lf 3359067)) (node (lf 35736342749213) (lf 12953452704) (lf 132506789159081) (lf 95667712540696))) (node (node (node (lf 2617434119) (lf 16241279011) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 1712209) (lf 1693419988130267224)) (node (node (lf 10134659219) (lf 131954281152576) (lf 10134659219) (lf 10134659219)) (lf 132503030849681) (lf 47834326425623) (lf 3326247)) (node (node (lf 7969822190145161576596) (lf 15705350250) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023605) (lf 1585320401323098144) (lf 3506535)) (node (lf 53330676293657) (lf 1679561) (lf 110016824868412175078228012) (lf 136349643374616))) (node (node (node (lf 900812294115631238) (lf 15369355310) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082665643) (lf 132505178595533) (lf 876635)) (node (node (lf 117110136316053) (lf 15705071722) (lf 117110136316053) (lf 117110136316053)) (lf 32439284424723) (lf 66526426882073) (lf 3506487)) (node (node (lf 102815008792731) (lf 136355146301546) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184537) (lf 8929278099347788546210) (lf 3424633)) (node (lf 123705863938193) (lf 127007486173319) (lf 1657386792259289136) (lf 128653330300956))) (node (node (node (lf 3154255879) (lf 15369420854) (lf 3154255879) (lf 3154255879)) (lf 7315365933) (lf 8265082710607389065360) (lf 3187075)) (node (node (lf 47830836371463) (lf 131955220676686) (lf 47830836371463) (lf 47830836371463)) (lf 7852204085) (lf 9150593986187843240136) (lf 3293511)) (node (lf 990879889489084564) (lf 102816283967642) (lf 128108608643239) (lf 105562780467216)) (node (lf 1859747) (lf 15638143177) (lf 16443662515) (lf 123155906297886)))) (node (node (node (node (lf 1597575) (lf 14362001443) (lf 1597575) (lf 1597575)) (lf 100617059377319) (lf 15906513101) (lf 2040023)) (node (node (lf 936845490254913676) (lf 136351925076026) (lf 936845490254913676) (lf 936845490254913676)) (lf 62126769446957) (lf 14564368595) (lf 3359007)) (node (node (lf 1253401) (lf 16241279066) (lf 1253401) (lf 1253401)) (lf 12416639127) (lf 123709890928797) (lf 3375457)) (node (lf 53328528793625) (lf 614467) (lf 1925227) (lf 10201096216))) (node (node (node (lf 13355786375) (lf 16912449571) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 62127843434569) (lf 16712114409)) (node (node (lf 12013723795) (lf 13825065027) (lf 12013723795) (lf 12013723795)) (lf 106114751733905) (lf 1540278906820018198) (lf 3359023)) (node (node (lf 1269787) (lf 16242221170) (lf 1269787) (lf 1269787)) (lf 106115288719541) (lf 123709890896033) (lf 3285391)) (node (lf 106113677910173) (lf 1876173) (lf 139104127639757) (lf 95667980976156))) (node (node (node (lf 10403029131) (lf 133052584837166) (lf 10403029131) (lf 10403029131)) (lf 102816082649227) (lf 114912858284177) (lf 8389566557)) (node (node (lf 17044108140563) (lf 16241942642) (lf 17044108140563) (lf 17044108140563)) (lf 133603213615283) (lf 53332287234073) (lf 3375425)) (node (node (lf 102815008776331) (lf 138554572243056) (lf 102815008776331) (lf 102815008776331)) (lf 9150418326558640242840) (lf 958565) (lf 3539321)) (node (lf 123708011454617) (lf 5436416071) (lf 132506789224625) (lf 138548935098396))) (node (node (node (lf 3154370571) (lf 133053121708086) (lf 3154370571) (lf 3154370571)) (lf 11879686285) (lf 50033618231379) (lf 3285391)) (node (node (lf 100615582834835) (lf 14362034262) (lf 100615582834835) (lf 100615582834835)) (lf 12416622771) (lf 6241869899) (lf 3440975)) (node (lf 2080595991) (lf 35738221912093) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 1417379) (lf 50033081294923) (lf 16309182643) (lf 131951999451166)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 15906480269) (lf 1990839)) (node (node (lf 1812111379) (lf 113262583201856) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 14832836821) (lf 3522847)) (node (node (lf 101715094462613) (lf 15369764960) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 139103053717661) (lf 3514795)) (node (lf 18143888220177) (lf 1663171) (lf 130307900137643) (lf 10201284632))) (node (node (node (lf 891803995751907463) (lf 105564793733166) (lf 891803995751907463) (lf 891803995751907463)) (lf 11879653513) (lf 62128917192781) (lf 1121530463204868280)) (node (node (lf 15944596496403) (lf 737347) (lf 15944596496403) (lf 15944596496403)) (lf 7084346957107568115856) (lf 972895731106496662) (lf 3522863)) (node (node (lf 32437673615379) (lf 16913309820) (lf 32437673615379) (lf 32437673615379)) (lf 106115288719513) (lf 123709823778976) (lf 3482023)) (node (lf 123705863954585) (lf 56630687948871) (lf 139104127393965) (lf 10469531676))) (node (node (node (lf 13624500363) (lf 105565330604086) (lf 13624500363) (lf 13624500363)) (lf 6862972516324592599178) (lf 132506252353741) (lf 139104664527069)) (node (node (lf 47830836387863) (lf 16913031292) (lf 47830836387863) (lf 47830836387863)) (lf 6863008549520194945170) (lf 123709622509769) (lf 3522881)) (node (lf 1286173) (lf 4094124059) (lf 2007269) (lf 3383707)) (node (lf 8265006124671490523280) (lf 7047159881) (lf 132506722107568) (lf 100066161770526))) (node (node (node (lf 5301985287) (lf 12482797626) (lf 5301985287) (lf 5301985287)) (lf 1433647) (lf 102158438020455122562727954) (lf 3449251)) (node (node (lf 118208171548823) (lf 126458199326806) (lf 118208171548823) (lf 118208171548823)) (lf 16443187381) (lf 12765561280206010400794) (lf 3342675)) (node (lf 87971601793174) (lf 1441187618913452080) (lf 66527500755017) (lf 128652524994576)) (node (lf 1876137) (lf 129206509478091) (lf 112434676543674628493180980) (lf 11677319203)))) (node (node (node (node (lf 4764803079) (lf 15704342563) (lf 4764803079) (lf 4764803079)) (lf 8486285992611741450374) (lf 114363102478534) (lf 1117025763931635894)) (node (node (lf 5570224147) (lf 12885729344) (lf 5570224147) (lf 5570224147)) (lf 97318524493969) (lf 14832803989) (lf 3309861)) (node (node (lf 101715094446217) (lf 133055940280416) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558553) (lf 1843297) (lf 3342691)) (node (lf 53328528777233) (lf 11953940565911115726914) (lf 129758144315562) (lf 126454038577176))) (node (node (node (lf 92919001325703) (lf 117659421818926) (lf 92919001325703) (lf 92919001325703)) (lf 1400875) (lf 62127843385361) (lf 1024059)) (node (node (lf 117108257235091) (lf 1876163) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827497287824) (lf 53332287348809) (lf 3326259)) (node (node (lf 50031738740763) (lf 136354877866086) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184565) (lf 106994141370980030466244642) (lf 3309941)) (node (lf 88521223381137) (lf 127007486189767) (lf 1974385) (lf 10469720092))) (node (node (node (lf 918828891648401546) (lf 117659958689846) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094009387) (lf 123709085524113) (lf 16980476124)) (node (node (lf 30238650327059) (lf 13825253454) (lf 30238650327059) (lf 30238650327059)) (lf 4094074931) (lf 136904298930377) (lf 3227973)) (node (lf 121506572230797) (lf 12550815914) (lf 1612345848116297766) (lf 10939924496)) (node (lf 811043) (lf 13490512009) (lf 7852679219) (lf 13087522846))) (node (node (node (lf 3288473609) (lf 12482986042) (lf 3288473609) (lf 3288473609)) (lf 11812593834) (lf 1089987672217763986) (lf 3211529)) (node (node (lf 100615985488019) (lf 136353804124246) (lf 100615985488019) (lf 100615985488019)) (lf 30239992635415) (lf 68725987057755) (lf 3473751)) (node (lf 10671571094) (lf 106115288670369) (lf 132506789404841) (lf 138548129792016)) (node (lf 1026919682631073954) (lf 7315497035) (lf 134706483601589) (lf 12482723875))))) (node (node (node (node (node (lf 1138823) (lf 1597603) (lf 1138823) (lf 1138823)) (lf 88858040197222780681601030) (lf 15906480331) (lf 9150688575524852891828)) (node (node (lf 792721505079361672) (lf 128655343566906) (lf 792721505079361672) (lf 792721505079361672)) (lf 35737416622097) (lf 7852466261) (lf 3490073)) (node (node (lf 7896026202252887867526) (lf 15435874394) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107957927) (lf 53332555702301) (lf 3391835)) (node (lf 53328528793629) (lf 106115221553312) (lf 136904835670185) (lf 100065759117336))) (node (node (node (lf 4765048839) (lf 16241680498) (lf 4765048839) (lf 4765048839)) (lf 3825606697) (lf 53331750412365) (lf 1693419988130267192)) (node (node (lf 10403094675) (lf 133053792796736) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 1540279456911474758) (lf 3162411)) (node (node (lf 7969822186296669536392) (lf 16107044965) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023593) (lf 1585320401323032608) (lf 3539303)) (node (lf 53330676293649) (lf 1745097) (lf 139104396091627) (lf 138548666662936))) (node (node (node (lf 221195) (lf 126455514972206) (lf 221195) (lf 221195)) (lf 129204361732267) (lf 114912858316945) (lf 876603)) (node (node (lf 954862087250813074) (lf 16107044931) (lf 954862087250813074) (lf 954862087250813074)) (lf 92487031319405306755432466) (lf 66526963769429) (lf 3522871)) (node (node (lf 102814874558611) (lf 138554169589866) (lf 102814874558611) (lf 102814874558611)) (lf 136901614182553) (lf 827491) (lf 3449251)) (node (lf 123708011454621) (lf 7896134315035445444742) (lf 132507057856721) (lf 131951865233436))) (node (node (node (lf 3154370577) (lf 126456051843126) (lf 3154370577) (lf 3154370577)) (lf 11879686315) (lf 8855378520966094717072) (lf 3195139)) (node (node (lf 47832447049751) (lf 133054732320846) (lf 47832447049751) (lf 47832447049751)) (lf 4094074901) (lf 8265118743802991411352) (lf 3244363)) (node (lf 990879889489084556) (lf 35738222026781) (lf 15504007367) (lf 9664225296)) (node (lf 434221) (lf 14564270217) (lf 134706483716275) (lf 15369224222)))) (node (node (node (node (lf 1204363) (lf 14362632278) (lf 1204363) (lf 1204363)) (lf 96218610196615) (lf 14027432077) (lf 2039991)) (node (node (lf 936845490254913672) (lf 138550948364346) (lf 936845490254913672) (lf 936845490254913672)) (lf 35737416572945) (lf 14832804051) (lf 3440927)) (node (node (lf 48932092846103) (lf 16643981402) (lf 48932092846103) (lf 48932092846103)) (lf 100617327796375) (lf 139103322218701) (lf 3440993)) (node (lf 35736342749201) (lf 680003) (lf 7315742819) (lf 13087473688))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 62128917192783) (lf 16712114393)) (node (node (lf 14161207443) (lf 13826023502) (lf 14161207443) (lf 14161207443)) (lf 132504104607913) (lf 118211661586583) (lf 3440943)) (node (node (lf 32437673631771) (lf 16643981413) (lf 32437673631771) (lf 32437673631771)) (lf 101717107974297) (lf 123709622460577) (lf 3375473)) (node (lf 123705863954589) (lf 1026937276964864194) (lf 139104127639725) (lf 100066027552796))) (node (node (node (lf 13624254603) (lf 136351119769646) (lf 13624254603) (lf 13624254603)) (lf 129205167055019) (lf 132506252353743) (lf 8389566525)) (node (node (lf 30238247673875) (lf 16643981379) (lf 30238247673875) (lf 30238247673875)) (lf 102816619585683) (lf 66526963769369) (lf 3440961)) (node (node (lf 711654513434574986) (lf 136355683172466) (lf 711654513434574986) (lf 711654513434574986)) (lf 9150449853405433495704) (lf 1876195) (lf 3187075)) (node (lf 123708011454609) (lf 4899528713) (lf 132506990739664) (lf 10603487262))) (node (node (node (lf 5301854219) (lf 136351656640566) (lf 5301854219) (lf 5301854219)) (lf 15906250925) (lf 47834460741651) (lf 3293443)) (node (node (lf 118207768879251) (lf 123159664394326) (lf 118207768879251) (lf 118207768879251)) (lf 12148170901) (lf 6241869851) (lf 3457359)) (node (lf 1288047087694594070) (lf 68723839311901) (lf 1908841) (lf 9664413712)) (node (lf 1482915) (lf 58829979639883) (lf 1099011914909499570) (lf 133051511095326)))) (node (node (node (node (lf 1597587) (lf 15033720928) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 1695823) (lf 1892567)) (node (node (lf 3422724115) (lf 117660629778496) (lf 3422724115) (lf 3422724115)) (lf 97318524526737) (lf 16443449557) (lf 3178789)) (node (node (lf 119307280507029) (lf 126458870415456) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558581) (lf 139103053652125) (lf 3539297)) (node (lf 35736342732825) (lf 1728707) (lf 129207851638955) (lf 123155503644696))) (node (node (node (lf 22541666230281) (lf 11677491246) (lf 22541666230281) (lf 22541666230281)) (lf 15637815465) (lf 62127843418129) (lf 1024115)) (node (node (lf 29139004497941) (lf 1597530) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827497320616) (lf 1777753) (lf 3162419)) (node (node (lf 50029859659795) (lf 128658296356966) (lf 50029859659795) (lf 50029859659795)) (lf 136902151184567) (lf 123709555343520) (lf 3506545)) (node (lf 106113677910161) (lf 98530627489893313900199942) (lf 8855504637150434525356) (lf 13087506460))) (node (node (node (lf 86321394720907) (lf 12214362166) (lf 86321394720907) (lf 86321394720907)) (lf 8633859947400709554314) (lf 123709085556881) (lf 139104597410012)) (node (node (lf 30238247673863) (lf 117661569302606) (lf 30238247673863) (lf 30238247673863)) (lf 8929043885775664726162) (lf 136904298930389) (lf 3547567)) (node (lf 121506840682651) (lf 3959840811) (lf 1892455) (lf 83572547584016)) (node (lf 319523) (lf 14027399367) (lf 1990771) (lf 102265185058846))) (node (node (node (lf 5301985311) (lf 13087752250) (lf 5301985311) (lf 5301985311)) (lf 1360113478899417126) (lf 133605092925651) (lf 3482023)) (node (node (lf 100615582834823) (lf 128657222615126) (lf 100615582834823) (lf 100615582834823)) (lf 16443154581) (lf 1810525) (lf 3359063)) (node (lf 87971601793174) (lf 1441187618913452064) (lf 66528037642313) (lf 131951059927056)) (node (lf 1482925) (lf 129206509461643) (lf 139104933028083) (lf 11678277678)))) (node (node (node (node (lf 188423) (lf 15704809578) (lf 188423) (lf 188423)) (lf 8486322021408760414342) (lf 13960339658) (lf 2039929)) (node (node (lf 3422773267) (lf 15369502784) (lf 3422773267) (lf 3422773267)) (lf 132503030849705) (lf 16443416725) (lf 3326245)) (node (node (lf 119309428007061) (lf 136354475212896) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023607) (lf 53332555800657) (lf 3359079)) (node (lf 53330676293661) (lf 1646787) (lf 1062978719843958954) (lf 128653061865496))) (node (node (node (lf 92919001391241) (lf 11677679662) (lf 92919001391241) (lf 92919001391241)) (lf 58827026571307) (lf 62128917192721) (lf 942187)) (node (node (lf 99516339626131) (lf 15435874371) (lf 99516339626131) (lf 99516339626131)) (lf 8855301943827363070096) (lf 66526963769431) (lf 3359031)) (node (node (lf 85232590957988797898440714) (lf 138553901154406) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 136901614280857) (lf 133606435250403) (lf 3342709)) (node (lf 106113677893785) (lf 113812943986823) (lf 1657386792527921232) (lf 123155772080156))) (node (node (node (lf 918828892453707914) (lf 12214550582) (lf 918828892453707914) (lf 918828892453707914)) (lf 7315234859) (lf 132505178546321) (lf 139104597410012)) (node (node (lf 47830836371475) (lf 15369617486) (lf 47830836371475) (lf 47830836371475)) (lf 3557187605) (lf 123709622395033) (lf 3293509)) (node (lf 121506840682637) (lf 12550815898) (lf 1612345848116068390) (lf 95667175669776)) (node (lf 1368227) (lf 14564335817) (lf 7718199347) (lf 113260301500446))) (node (node (node (lf 97316510998665) (lf 123157785346106) (lf 97316510998665) (lf 97316510998665)) (lf 11812593830) (lf 1744981) (lf 3260681)) (node (node (lf 118208171532435) (lf 138552827412566) (lf 118208171532435) (lf 118208171532435)) (lf 1396146674501828646) (lf 53332555816989) (lf 3490135)) (node (lf 1318945) (lf 106115221553312) (lf 128108608430249) (lf 85772107743256)) (node (lf 1368103) (lf 7315529805) (lf 139104933028053) (lf 12483584058))))) (node (node (node (node (node (lf 1204359) (lf 13825064995) (lf 1204359) (lf 1204359)) (lf 88859811084653856798556166) (lf 13758980237) (lf 2040051)) (node (node (lf 936836693155217544) (lf 131953878499386) (lf 936836693155217544) (lf 936836693155217544)) (lf 62126769446959) (lf 7852499029) (lf 3522841)) (node (node (lf 7896026205551489900678) (lf 15704342618) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107957911) (lf 68725987057693) (lf 3539291)) (node (lf 18144022437905) (lf 1597507) (lf 8855486620552901755048) (lf 102264782405656))) (node (node (node (lf 10134560903) (lf 16643981347) (lf 10134560903) (lf 10134560903)) (lf 3288670217) (lf 62127843434573) (lf 1693419988130136120)) (node (node (lf 12013707411) (lf 136352327729216) (lf 12013707411) (lf 12013707411)) (lf 132504104607917) (lf 1540279456911474710) (lf 3244331)) (node (node (lf 7969822190145161576584) (lf 16108003440) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023577) (lf 1585320401054597152) (lf 3244397)) (node (lf 88521357631641) (lf 1876169) (lf 132507057873101) (lf 86871887822876))) (node (node (node (lf 352267) (lf 128654538260526) (lf 352267) (lf 352267)) (lf 102815948431499) (lf 123709085573321) (lf 745531)) (node (node (lf 954862087519248530) (lf 16107724912) (lf 954862087519248530) (lf 954862087519248530)) (lf 102816619602099) (lf 53332287332377) (lf 3277117)) (node (node (lf 102814874558603) (lf 133057014022256) (lf 102814874558603) (lf 102814874558603)) (lf 9150449853405433594024) (lf 860261) (lf 3473785)) (node (lf 106113677861009) (lf 8486466154191170060422) (lf 132507057856689) (lf 133051376877596))) (node (node (node (lf 5301854225) (lf 128655075131446) (lf 5301854225) (lf 5301854225)) (lf 11611234445) (lf 8855446076609772716176) (lf 3227907)) (node (node (lf 47832446984199) (lf 136353267253326) (lf 47832446984199) (lf 47832446984199)) (lf 7852236853) (lf 9150562459341049888920) (lf 3342667)) (node (lf 990879889489035404) (lf 68723839311931) (lf 15504007335) (lf 13087408144)) (node (lf 10773348927599370633250) (lf 8560262142083443769480) (lf 16309313747) (lf 126454441230366)))) (node (node (node (node (lf 1335435) (lf 737315) (lf 1335435) (lf 1335435)) (lf 127005338443943) (lf 15906611405) (lf 1990887)) (node (node (lf 7674638256168252833928) (lf 12885450816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446953) (lf 16443416787) (lf 3473695)) (node (node (lf 84628054252200188107210772) (lf 16912449626) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12282388631) (lf 123709890863261) (lf 3473761)) (node (lf 53328528793617) (lf 811075) (lf 130307900334283) (lf 113259898847256))) (node (node (node (lf 13355901063) (lf 100067235512366) (lf 13355901063) (lf 13355901063)) (lf 11342766217) (lf 53331750412305) (lf 16712114361)) (node (node (lf 12013756563) (lf 14362001475) (lf 12013756563) (lf 12013756563)) (lf 132503030800529) (lf 14430134423) (lf 3457327)) (node (node (lf 50029859676187) (lf 16644874360) (lf 50029859676187) (lf 50029859676187)) (lf 136901614297269) (lf 123709823844560) (lf 3441009)) (node (lf 88521357598865) (lf 1630279) (lf 139104396091597) (lf 102265050841116))) (node (node (node (lf 11476885643) (lf 138550143057966) (lf 11476885643) (lf 11476885643)) (lf 129204361715851) (lf 123709085573265) (lf 8389369917)) (node (node (lf 17044108140551) (lf 16644595832) (lf 17044108140551) (lf 17044108140551)) (lf 133603213631667) (lf 103972048106303450790821912) (lf 3473729)) (node (node (lf 837755303000948874) (lf 138554706460786) (lf 837755303000948874) (lf 837755303000948874)) (lf 1531963) (lf 1908965) (lf 3219847)) (node (lf 7084274890716363292816) (lf 5973352521) (lf 132506990739632) (lf 10940039198))) (node (node (node (lf 5301985291) (lf 138550679928886) (lf 5301985291) (lf 5301985291)) (lf 15906218125) (lf 63228026216531) (lf 3326211)) (node (node (lf 87421443301511) (lf 14362124374) (lf 87421443301511) (lf 87421443301511)) (lf 16443154611) (lf 6107586635) (lf 3490127)) (node (lf 88521357615255) (lf 95509714816837451367415836) (lf 66528037642343) (lf 123154966773776)) (node (lf 1417385) (lf 50033081278475) (lf 2007157) (lf 136350046027806)))) (node (node (node (node (lf 873787397950750854) (lf 15435874339) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005338427527) (lf 1504246261309063238) (lf 1892535)) (node (node (lf 5570207763) (lf 12885639232) (lf 5570207763) (lf 5570207763)) (lf 132503030849709) (lf 14564368533) (lf 3195173)) (node (node (lf 101715631349911) (lf 128657893703776) (lf 101715631349911) (lf 101715631349911)) (lf 66524279136309) (lf 1008927826794610844) (lf 3162467)) (node (lf 53328528777241) (lf 1859779) (lf 129758144512202) (lf 10201374744))) (node (node (node (lf 9740205152083120300038) (lf 13087653934) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637881001) (lf 62128917192777) (lf 1024107)) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (lf 8855234388183685070992) (lf 53332287348821) (lf 3277107)) (node (node (lf 32437673615371) (lf 131956831289446) (lf 32437673615371) (lf 32437673615371)) (lf 101717107875993) (lf 1013430876934635680) (lf 3539313)) (node (lf 123705863954577) (lf 98531217785703672605851654) (lf 9298226494919463764140) (lf 113260167282716))) (node (node (node (lf 95118293082253) (lf 13087719478) (lf 95118293082253) (lf 95118293082253)) (lf 8633913991695749628042) (lf 132505178579089) (lf 16980541676)) (node (node (lf 47830433718279) (lf 13825163342) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 123709622493337) (lf 3178821)) (node (lf 86322065875085) (lf 3959840795) (lf 57731273252903) (lf 85771570872336)) (node (lf 352291) (lf 14564270279) (lf 7852679267) (lf 105563719991326))) (node (node (node (lf 9961593097067841011718) (lf 113262180548666) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 97318524510375) (lf 133604958691475) (lf 3514795)) (node (node (lf 118207768879239) (lf 131955757547606) (lf 118207768879239) (lf 118207768879239)) (lf 1098979476296319124) (lf 53332555817045) (lf 3408215)) (node (lf 10738720922) (lf 1441187618913386528) (lf 136905372803303) (lf 133050571571216)) (node (lf 1876141) (lf 927853687049044106) (lf 139104664576213) (lf 12214255651)))) (node (node (node (node (lf 319495) (lf 16107044899) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 13960339654) (lf 66528306077753)) (node (node (lf 5570256915) (lf 126456722931776) (lf 5570256915) (lf 5570256915)) (lf 106114751783057) (lf 1761367) (lf 3162407)) (node (node (lf 6789122479188201341064) (lf 138553498501216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136297) (lf 1585320401323098192) (lf 3424615)) (node (lf 35736342700049) (lf 1679555) (lf 129207784521898) (lf 131951596797976))) (node (node (node (lf 110511187435657) (lf 123156980039726) (lf 110511187435657) (lf 110511187435657)) (lf 58827026554891) (lf 101553310987325458780586000) (lf 942171)) (node (node (lf 99516339658901) (lf 15436636262) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 53332287348761) (lf 3424567)) (node (node (lf 87421711769747) (lf 131957099724906) (lf 87421711769747) (lf 87421711769747)) (lf 106115288604825) (lf 8634112179769926238370) (lf 3252619)) (node (lf 123705863938201) (lf 127008023109831) (lf 1657386792527921200) (lf 15369207836))) (node (node (node (lf 2080514059) (lf 123157516910646) (lf 2080514059) (lf 2080514059)) (lf 4094042157) (lf 132506252353681) (lf 139104597410012)) (node (node (lf 47832446984211) (lf 126457662455886) (lf 47832446984211) (lf 47832446984211)) (lf 7852171315) (lf 136904298930329) (lf 3342661)) (node (lf 121506572181645) (lf 12550750362) (lf 1612345298024710182) (lf 100065222246416)) (node (lf 1400995) (lf 15638077641) (lf 16443662563) (lf 117658348077086))) (node (node (node (lf 114910844559501) (lf 12483076154) (lf 114910844559501) (lf 114910844559501)) (lf 11745444006) (lf 7852433491) (lf 3211535)) (node (node (lf 100615985488007) (lf 15033172058) (lf 100615985488007) (lf 100615985488007)) (lf 1396146674501828630) (lf 51133398229021) (lf 3539287)) (node (lf 18144022470681) (lf 12953518256) (lf 136905372803273) (lf 86871619387416)) (node (lf 30239724216359) (lf 7315628109) (lf 139104933028021) (lf 12885426211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ca4a9c5490b45 0x1d8a4aac2890522 0x25564aa875d050e 0xeb24abc42d082d) (w 0x108c20e495987ba 0x10841ea841c92b7 0x257e4aa85c292bb 0x1c724b0c0650ee1)) (q (w 0x259636589638ea6 0x1b2c345c7530d15 0x1ab24b4c16d12cf 0x15bc48e496b8e8a) (w 0x13343cd496d922a 0x1b2a4b8c56f12df 0x13343cf49738ea6 0x5b24bac9491232))) (q (q (w 0x111420e49778276 0x189433a874692f3 0x19e4369497b8e42 0x24524bec3790da7) (w 0xd724b7c93b12de 0x1d143a1497f8256 0x18944c1c6cd1303 0x1cba4c3c379130b)) (q (w 0x262e3a189898e8a 0x21f24c6c29106f1 0x1d4c355498f8276 0x264e34587409323) (w 0x26563a187450e19 0x266631389978a4e 0x188a4cdc1910a4d 0x1a2c385499d8ade)))) (q (q (q (w 0x26863a98740933f 0x268e33987430c4d 0x1d024d2c7530e15 0x10f43b849a792c6) (w 0x10f43ac49a9926e 0x1c2434d49ab8fd6 0x26b61cd81e70dba 0x1aaa4d7c6750e41)) (q (w 0x268435e46ab92e6 0x25ee4bd855a92e7 0x26861c983970b2d 0x107c4d8c40112b1) (w 0x26d6200841e9367 0xeb24dbc7530e59 0x189a4dcc4450896 0x19e434949bb932a))) (q (q (w 0x1b6c39f8726937b 0x9fa2d1c39b0b46 0x80c13a4727849a 0x2706211841e937f) (w 0x1f124e1c28706f1 0x107a4e2c90909fa 0x2a40bb49c7875e 0xd943dd49c982f2)) (q (w 0x1f4412687d49397 0x273e0778178939b 0x2746321864510f5 0x257a4d9c9b30841) (w 0x6343b7495f8ade 0x69c3dc49d38322 0x1334475879109fa 0x5f42938525097a))))) (q (q (q (q (w 0x149c31085c293ab 0x1b2c385872d06f2 0x78416880168c43 0x23ac1df890493af) (w 0x276e227841e93b3 0x1ad24eec1b702f1 0xc7417e46b58e9a 0x26de4db871c93bf)) (q (w 0x262c2df49e18b7a 0xa5c13d49e38c52 0xb4a4f3c24513cb 0x9a432b42d385d6) (w 0x27ae0dc817893d3 0x1b6a4f6c5a50b99 0x16942cb46db8e7e 0x27c619c81fa93df))) (q (q (w 0x14d24f9c4dd0a69 0x3cc0bc49f5889a 0x22c4406801693ef 0x27ee189812893f3) (w 0x1c424fec337023d 0x280636889ff8e26 0x1ccc3764a038a4a 0x281615683848ddb)) (q (w 0x1bba503c4590a69 0x19cc35f46ef8e26 0x282e4cf85249413 0x1c2c381c7530e05) (w 0x21ec31c888c941b 0x22d44088016941f 0x21ec0a281471023 0x20b446980169423)))) (q (q (q (w 0x224440080169427 0x205445c80169003 0x21d43fe8016902b 0x142422383ac8ffb) (w 0x285629885350a1a 0xeb428684410a65 0x285e50a84dd09ae 0x286628685090759)) (q (w 0x286e32d826d0705 0x235a4f8c33f13e1 0x287645a8903142e 0xeb2357c6750d5d) (w 0x1d4c35e4a1f8882 0x288e4c186269443 0xc04512ca210d95 0x28a633b86c2944f))) (q (q (w 0x1be2515c6910602 0x28be3468a2d8e8a 0x1d4c37a4a318952 0x1a3251ac7411467) (w 0x2a40844a379412 0x215c3fc80169473 0x19e633c86b28ff3 0x23ea359c2930705)) (q (w 0x28ee44a885b063a 0x217c42d84bd10d9 0x28fe519870a947b 0x2472348c6770d21) (w 0x290642f8899063a 0x19de33b87110a49 0x1ada521c14b02ed 0x19ae34c82c50cd6)))))) (q (q (q (q (q (w 0x2036478880d03f5 0xd6a522c6d70735 0x195a523c1df03c2 0x27c4524c5510aa6) (w 0x20b40fd49f1948e 0xcfc4f8882d9266 0x19c434e4a478672 0x3a40ba467183ce)) (q (w 0x9941ad469d8292 0x28041bb4a4b86fe 0x52c0a48810949b 0x29461268278949f) (w 0x166a529c14b02f5 0xa841bf4a55849a 0x296629e859894af 0x1c2c52dc7530dd1))) (q (q (w 0x1c163a8870494bb 0x15723a8c3b9083d 0x1bea339c6730e3e 0x25ac35f4a5f935e) (w 0x25ae15383828d7f 0x241a530c391078d 0x22164e888850c8e 0x15724e8c21504fd)) (q (w 0x5640634a638ade 0x5a532c0a50936 0x31a404c8ad1012 0x77410d4a6785da) (w 0x173c1ef85888437 0xb1c1ad4a698ba2 0xf741f185d294d7 0xf74200846694db)))) (q (q (q (w 0x1cc2537c41f0842 0x166c2a14a718cea 0x2132539c01100a2 0x23fa53ac83b097a) (w 0x14063de891f0a02 0x29de1d283a908cd 0xd2c53cc2310705 0x29ee179862f0692)) (q (w 0x262e2de898b0c51 0xd261a681f10691 0xd360f781f50695 0xd1a53ec28506f1) (w 0xaca53fc1ef03ea 0x80c4824a818462 0xd6a542c85d1507 0x2a2611d8a87857e))) (q (q (w 0x24e22dbc5510b6d 0x23e2545c6150c22 0x2a2e54588f30c1e 0x9ea546c2eb06b9) (w 0x1d343304a8f8486 0x79c00186951523 0x8f611e823f1527 0x23ea11fc4cd0c4d)) (q (w 0x23ca54ac93b0c2a 0x2a5654a86090c16 0x2a5e303860b11f1 0x2a5c4a6861111f5) (w 0x216c30988f89533 0x1864308886a9537 0x19840014a9b9536 0xf5453046618cc6))))) (q (q (q (q (w 0x2a760d581768cc7 0x18a254fc02f083d 0x1072550c30112e6 0x9fa331c4210cc6) (w 0x1e8a551c1dd03be 0x20ca552c31b063a 0xeb2553c82f063a 0xc843134aa98892)) (q (w 0x8fe190823e9557 0x157a556c0fd02f5 0x15342a04aaf8406 0x19d43604ab183c6) (w 0x13c028859e9567 0x2ade2d08598956b 0x18a255cc31d06f1 0x16942cc4abb8ade))) (q (q (w 0x19d633a86ce957b 0x145a55fc5ef0ca9 0x93413d4ac18932 0x19d633a87309587) (w 0x17bc32c4ac586f2 0x2b262d28654958f 0x216a565c31d0fad 0x5da566c60d0c16)) (q (w 0x181c2a04acf809e 0x185c2a04ad18c12 0x12543024ad38c26 0x2b5e51282fe95ab) (w 0x168455f4ad986ea 0x2b6e032876e957f 0x8ac13d4add8fc6 0x8ac016821c95bf)))) (q (q (q (w 0x1c82570c27b04fe 0x112420f47219566 0x2b8e2e485b49567 0x1732572c5a10cb5) (w 0x126432d4ae78af2 0x2bae2f7862695d3 0x14ba576c1b902e9 0x293c0bb4aef889a)) (q (w 0x2bce2fe865895e3 0x2bd642482850ee9 0x2bd257bc273050e 0x28cc3964af592aa) (w 0x2bee19088a695f3 0x1c7a1ddc3bb083d 0x124c1d64afd8e8a 0x2c06034889295ff))) (q (q (w 0x17342e882350b11 0x2c1624a83ac9607 0x2c1e26884d30759 0x9d2584c1ad0a65) (w 0x136c1d64b0b8d7e 0x2c3e1eb83ac961b 0x189a575c74115d5 0x7bc15c4b118986)) (q (w 0xafc1b142b98576 0x2c4e028841c8577 0x1c862ae87210601 0x9fa58ac5ef0c49) (w 0xf5c20f4b17849e 0x111e2238a1e9633 0x1e063c68781002d 0xe0a50fca0905fd))))))) (q (q (q (q (q (q (w 0x2c6e0f881f5056e 0xe6c0018a910dad 0x2c7616983809523 0x5a58fc48d0a61) (w 0x8c41a541e983d2 0xeb2590c3830702 0xf7c1d64b2388b2 0x14d42048530964b)) (q (w 0x2c9e1d183a909ce 0x2ca60bb80a913d5 0x2cae29983dd0a61 0xc0a596c4950ca9) (w 0x6dc0bb4b0b9616 0x14fe2a6853e965f 0x149a526ca4d0a45 0x1c4c39a4b31887a))) (q (q (w 0x2cd60d9869c9667 0xde259bc4bf0a45 0x1943af4b39944a 0x213a59ec82f1677) (w 0x19ac0f34b3f8cb2 0x2d0616f85db0cd7 0x24225a1c6471211 0x28bc2534b458c86)) (q (w 0x267c2914a2f82da 0x5b25a4c16d168f 0x11542994b4b81a6 0xca40884b4d839a) (w 0x18542a04035806a 0xfbc54843298c22 0x288c1ba454187d6 0x14c40e18464969f)))) (q (q (q (w 0x2d461d483a50a5e 0x149a5a9c5770ba5 0x2d5e2548b55947e 0x1bc25acc1bd0701) (w 0x10fe21f839b0db6 0x1b6e238846b1521 0x1bc626e84d70759 0x18a4140856d0ba5)) (q (w 0x2c32548c32706f2 0x114c59144d589aa 0x2c8e177835a961b 0x5b24cfc99f0a4d) (w 0x265c3144b5b825a 0x9fa4cbc56f099a 0x6bc0bc4adf95be 0x2cce599871096bb))) (q (q (w 0x20f25afc14302ed 0x18e44274b618c72 0x5c25b2c5f716c7 0x297420b4b67835e) (w 0x1bf25b4c52714bb 0x12a4514c2ff1452 0x724033875c96d7 0x2dbe15f82fe96db)) (q (w 0x5b45b8ca3705fd 0x21242d2884e96e7 0x5b427884a696eb 0x1b543a986930dea) (w 0x5b2349c7150e16 0x10b42de499f933e 0x28c40b64b778ade 0x2dd25bcc0e51463))))) (q (q (q (q (w 0x1c8c2ac86390ade 0x2dee2848b6296eb 0xe12214c4290a4d 0x14ec2ac4b7d8556) (w 0x16945b14b7f8e32 0x2e0e5b0884e9703 0x13ec59f4b858bee 0x1b7c1cd4b3f89ea)) (q (w 0x2e1e19388328dbf 0x15bc2ac89a70c51 0x1af25c4c8451092 0x72c50b46bd934a) (w 0x2e2e226841c934b 0x10824f0c9e10ab1 0xf1e41b8611078e 0x262e2b7842d1315))) (q (q (w 0x2e362b7842d13c1 0x2dd45c7c7130df9 0x17ca5bac0e50952 0x16e439c899d0c92) (w 0x1ccc134874d0e8e 0x14ec398859f0e2e 0x2e342de83170a72 0x21242b7842d1316)) (q (w 0x210c42087f3106a 0x11f41d485a10b16 0x29d4309882f1702 0x213441d83b30baa) (w 0x2e360e485349317 0x16e45c8ca190cb1 0xe025c9c59f04d2 0xc4c5538b958372)))) (q (q (q (w 0x14e45ba8b890fa2 0xea441b88431726 0x2d945c0882f108a 0x262c41f884d0766) (w 0x20e4308883b0c0e 0x184c422883d078e 0x2e4e03387d096cb 0x2e5e0e481b30eba)) (q (w 0x2dec5ccc8390a62 0x2d9425a84c30f06 0x181c426898b107e 0xf1c41c86111076) (w 0x5da1e3c845107a 0x2ad41af498b82fa 0x20dc323883113ae 0x2e142f6883d0b26))) (q (q (w 0x1b121e3c3c70b1e 0x2e4442746c58daa 0x20fc5cc878296cb 0x2dee25a8a750986) (w 0x147a5c8c41d1071 0x2e425ccc5bd1666 0x2cfc5cc8423085a 0x21142d088490ade)) (q (w 0x2e144268b81107e 0x181c41f8a75107a 0x6d40bc4b918c22 0x2dd455387d11737) (w 0xbc38c853b1712 0x1b7420f8709075e 0x10f4219875d0736 0x1fcc41a8423086e)))))) (q (q (q (q (q (w 0x20bc422858b1082 0x15bc5cc47199092 0x21142d088490e32 0xfdc59f8b810e33) (w 0x20dc41f8a751722 0x1423e83a90baa 0x181c426883b0c26 0x184441e83c7170a)) (q (w 0x2cfe0e58380878f 0x20dc4218b6116c9 0x2d960d989ce96c3 0xf1e5c28b61078d) (w 0xf1a5b0c2ad06fd 0x10b42e043c78c1e 0xeb42d58b6296eb 0x20f44218837078e))) (q (q (w 0x16f457c84a4878f 0x20e257cc42d0766 0x21242b78af90e32 0x5b238cc5a1108a) (w 0x1d3436b4b6381ca 0x17c429d839b0e2e 0x16f44ce85590856 0x1c4c39687410e46)) (q (w 0x129437a86fd0ea6 0x1cea215c3b30ade 0xe6c2f986dd0e12 0x1b5e2b785588be3) (w 0x109c37c89890b79 0x15bc1d9842b094a 0x1be62d28b828857 0x10aa37ec3f50839)))) (q (q (q (w 0x1074427883916f6 0x10142d5840f0816 0x162c42087f3106a 0x213441d88450b42) (w 0x1c6400b442b9092 0x167c42783f509f6 0x20dc3fa82690b5a 0x1c6432c85b88e33)) (q (w 0x210c53a8af91072 0x21242b7883b0b42 0x1e0a38cc845109a 0x20bc55383210396) (w 0xde40e489548feb 0x130c3c181cb1066 0x1b3c3a387f50c52 0x108c2de87310e66))) (q (q (w 0x20fc298852f02fa 0x122c246883d0e32 0x10ac1d6847d08ee 0x20dc42188490ade) (w 0x178423485a10baa 0x183c42283c70bce 0x2134308883b0c26 0x10721e3c6f90c0e)) (q (w 0xeb4223842b87e6 0x15c43848b7e88ef 0x7400186db0cda 0x129425483ef08e2) (w 0x1c8c37486f512ae 0x1c4438587130ea6 0xfbe21683b30a3e 0x15c625480d30f05))))) (q (q (q (q (w 0x17862548a3f0a3d 0x20f22f3c6dd0735 0x13ac4ab46dd89f6 0x1d1438586eb0a3e) (w 0x10b438e871f0ea6 0x1c6613085a28df3 0x147c38ec9950c45 0x196c32b84f50bde)) (q (w 0xfcc221841c8e3f 0x11ac2a04731875a 0x12942b9802308e2 0x1bd42ac855f082e) (w 0x1c4c3a987230dd2 0x147c2f087110e16 0x39417f40238766 0x165c02983f68a83))) (q (q (w 0x3c40bc45738b32 0x18a44c183748dd3 0x1c4628486548deb 0x39441747338bee) (w 0x262621185c28ea7 0x2dee29984930a69 0xf1c31c8657109d 0x286432a4b7f907a)) (q (w 0x14bc5cb84e69703 0x100c20088390a66 0x210c5c283ad08ee 0x177c2cb8607106e) (w 0x2e461e3861116fe 0xeb25cbc3b312ad 0x20e41f98b85970a 0x1d0c3a286eb172e)))) (q (q (q (w 0x17bc41b8843133a 0x10045c2474387d2 0x29d43a188491606 0x177c2cb8b91107e) (w 0xf1c41b884316fe 0x181c426883b108a 0x17323a1c60f0c22 0x28d42524b7f8aee)) (q (w 0x2e4618d8378970b 0x299a558c3971561 0x78c29f4a67814e 0x8660ee82188a7f) (w 0x11e210fc1dd043d 0x154c3024479872a 0x150e0f185428c0b 0xb521e2c3910789))) (q (q (w 0xe5423d42d583c2 0x94e0ef825288f7 0xfda12ac1df04a9 0x77410e43f78726) (w 0x180e2a98602843b 0xfe212bc1df04ad 0x15442da43f98726 0x26c61c989b08b6b)) (q (w 0x16e22c3c54f0b0d 0x153c2c445b98aa2 0xb4e0f082d28b13 0x2b5257ac37115e9) (w 0x78c5684ad58aa6 0x2b4e0f18ad295a3 0x17ca194c1e30651 0xe2c1f845f38a96)))))))) (q (q (q (q (q (q (q (w 0x9060eb824087e3 0x812162c1d90589 0xe34239420583aa 0x8260ea820888e7) (w 0xeda103c1d5040d 0xe241da43b78712 0x14ee0ed853a876b 0x2b82571c55115c5)) (q (w 0x78458e4aa39546 0x2c762858b5095c3 0x29ca5a0c54b1681 0x75c11e4a7383c6) (w 0x1b6e1c686da847b 0xa011c4bd0045 0x19bc001466d8cda 0x199633280028cdf))) (q (q (w 0xa333c6670005 0x1a540f340038cd2 0x1a5634b81e68cd3 0x79a34bc69903cd) (w 0x1b641cd41e78d36 0x1a0e3a286828737 0x1a1a342c7130d09 0x1d3438b46878daa)) (q (w 0x1a6e3a686e08d33 0x1a9234fc74d0d3d 0x1d3c33246a58e9a 0x1a563a786948ccb) (w 0x199a1cdc74f0735 0x1cac33e46678e7e 0xe39580028cfb 0x1b8a34bc72b0d2d)))) (q (q (q (w 0x1c2433646d58e12 0x179e38485e68cdb 0x1aea351c6c90d45 0x1b2433746bb8d92) (w 0x7760ee80168cdf 0x5a0f6c1ed002d 0x77c00b41e383c6 0x7860f0801683bf)) (q (w 0x5a0f5c1eb002d 0x1f3c00b46c99006 0x1b8640c80168db3 0x5a371c825002d) (w 0x1ea400b47099042 0x1c5e41480168e27 0x5a395c81d002d 0x240fd40178eb6))) (q (q (w 0x3e00781fa8013 0x7ea009c01303f5 0xe3c29d41fb900a 0xe5c29f453b8a8a) (w 0x150e2a685428a8b 0x2b4a39fc39715a1 0xe5c1944745872e 0x78e1cb81e28653)) (q (w 0x7ea1c3c3870d91 0x102c57141fb9176 0x1b663ed86d88d93 0x1b8a370c8bf0dc1) (w 0x231c38446e39196 0x1c4e3da87128e13 0x1caa38bc8cf0e2d 0x1d9c00b472b9186))))) (q (q (q (q (w 0x1d360ec8b40802f 0x179a3a7c04f14e5 0x26723adc4c10972 0x190c41e4767970a) (w 0x1f3e3a187a9908e 0x174a401c643108d 0x16dc13681ef0b12 0xc1e18382d2900b)) (q (w 0x2066007800903c1 0x174240ec36506e9 0x13c12a4821881e 0x20a6027814c904b) (w 0x170245dc14d06b9 0x19b435c48bf8cea 0x189c51a84a694e7 0x2b4e0a1816295a3))) (q (q (w 0x2d8a571c6c505fd 0x16bc5814b41825e 0x174c13685b696a3 0x50c1ae45b78b9a) (w 0x2e760178178970b 0x10725cfc14102ed 0x70c2994ba18806 0x5e25d1c50f08aa)) (q (w 0x260c3144ba58202 0x15b45d3c3791307 0x2ea62e885cd0502 0x2d2a5d5c007029d) (w 0x1b4c1ba4bad825e 0x2b4606c8ad0975f 0x2ec6425863f1079 0x298420f4bb38f9e)))) (q (q (q (w 0x2ed620e83f9000a 0x2ede140831306fd 0x5e25dcc0d9094d 0xc845684bbb8192) (w 0x1d04563862695a3 0x170a5dfca33177b 0xc4c30f83850502 0x188c39687410c52)) (q (w 0x4ac5b1461f8e82 0x2f0e2d485ce9783 0x19d61bc86750b85 0xe025e2c331056d) (w 0x62c41987830666 0x100c2cb4bc78322 0x2f2e27a865a9793 0xeb25e6ca3f0949))) (q (q (w 0x2cb25e7c5130a2a 0xac41c14b2d8926 0x2f1e0be8bc697a3 0x2f4e1ec83d50b99) (w 0x2f562e883df0b9d 0x188c31482e30be5 0x12400e866e97af 0x26c2394bd9882e)) (q (w 0x1bca5edc4a50952 0x12a404d847317b2 0x7041c1409b894a 0x2f76158838488e7) (w 0xfc620b804907e1 0x16f42e183ff0e31 0x280429147198ade 0x26725f0c37517bf)))))) (q (q (q (q (q (w 0x1b9a5f1c4a50bb2 0x1812373c3f117b2 0x26ec28f4bd985de 0x2f962ef85989377) (w 0x21245f3c5a50cb5 0x8c4224be9885a 0x2fa42b9860f0a72 0x210441b85a51796)) (q (w 0x20f420a87f3106a 0x26545eb4be98746 0x18fc274846b0a3e 0x2afc57c446b8c72) (w 0x1a6439c846b0ece 0x15bc37c85590a76 0x10b430788450766 0x212c3a18be91092))) (q (q (w 0x211c31c884f0c7e 0x20ec426883d0c86 0x177c32b446b94ea 0x105441b85a50ae6) (w 0xfbc1f58b968df3 0x1c2c52d860f108a 0x1be4424842d0a3e 0x20d442087430746)) (q (w 0x212c53a883b0fe6 0x211c31c884f0c7e 0x11ac27a883d0c86 0x11ae307884487df) (w 0xe645eb46f98766 0x19c4394873d12a6 0x18a4130822505c6 0x29c44c085c3133a)))) (q (q (q (w 0x147c5cc870f0e1a 0x282c0b642258ade 0xf741f189ec84c3 0x1ca6190899685c7) (w 0x1cbc39d898117ad 0x13e427b87190bce 0x212a112c56f044a 0xfbc41e863f0c22)) (q (w 0x1c660a3835e87df 0x2c34299473984a2 0x12d426e85708ecf 0x254e11186708ae3) (w 0x12a2505c3b30949 0x183c06c88450766 0x17b257cc613105e 0x9241af4be98b22))) (q (q (w 0x1d9c268853097d7 0x2fbe1718a0697db 0x15cc2bcc5791561 0x200a2b9c5a513da) (w 0x2ec43e7883d17de 0x2fc65c183ef107e 0x1b4c1bc8613154d 0x257c4aa81990e6e)) (q (w 0x195a4afc75d1066 0x1cbc2d68981162a 0xc4c11885c3056e 0x1cbe1c183810502) (w 0x257a58ac6111075 0x183c422856f0e5e 0x14443d5842308b6 0x1cbe42487cf1656))))) (q (q (q (q (w 0xa3c06c80d70409 0xde4254855d0d46 0x1b4c51989630e36 0x2e243a587410a76) (w 0x15bc0ca83270c52 0x20ba06bc849108a 0x28cc25480d90c26 0xe0418986290e82)) (q (w 0x15bc1d980d71066 0x20ec3c1860f108a 0x14d425a84d309ba 0x213432188470e5e) (w 0x20f428887ab0baa 0x20fc5d887cf1656 0x2fc44248b8307de 0x4a405180c6840b))) (q (q (w 0x130c06b40a3824e 0x190c5f3884681af 0x20ca351cb83107a 0x6e43d5878301ae) (w 0xecc5c981ad0366 0x21342c5860f108a 0x1d7435182050baa 0x20fc5d887cf08b6)) (q (w 0x190c423852f07de 0x2c541f7883f107a 0x2afc2e040d79762 0x1b3c4c08a710c4e) (w 0x10c419383790d9a 0x6e43ae883312aa 0x2e1a397c17d036e 0x1d043ae8629039a)))) (q (q (q (w 0xecc2b88a3300ce 0x12d439787d10ade 0x2e0c10286a31092 0x1e0c269883b109a) (w 0x2ec43e780d709ba 0x2ec423583ef107e 0x11ae2d28ba881af 0xde43658a3315f1)) (q (w 0x2ec4261846b15ea 0x190c423852b02fa 0x6dc5c180d7107a 0x21340dc8833064e) (w 0x20fc10281b30f06 0x11ae5d88b1507de 0x11ac3e88b6d0409 0x12a22b8c3ef107e))) (q (q (w 0x2d2c3468a2d0df2 0x15c43c184c301a6 0x8140be8bb1109a 0x1eac23587d1025e) (w 0x20fc06b883d0a22 0x2ec458a8b8307de 0x8160d4817681af 0xfbe27084d90759)) (q (w 0x11ae249840912b1 0x196a2b8c5a70b99 0x17fc32c46a38b5a 0xd7c05782d48df3) (w 0x994159472f86b6 0x257e1d28bb2908f 0x293255fcb0d13d9 0x2c342b8436786ce))))))) (q (q (q (q (q (q (w 0x2be650085268ae3 0x21258ac0d102d9 0x16c432b4b6d80ae 0x35c3038bb0970f) (w 0x2e4e1f983ac81af 0x195a5d9c26904a5 0x12fc5dc4bf18b5a 0xbc01581249773)) (q (w 0x2ccc2e04bf394c2 0x196a5fbc52517eb 0x2fee1d68bf98b56 0x145a4cac9950a45) (w 0x71c1c04bfd874a 0xa2c147867097ff 0xc4c5ff8aa69803 0x300e1ec841e954f))) (q (q (w 0xe02602c1c10701 0x100c57f4c07866a 0x1f445e387529813 0x1d4e0be80c902f2) (w 0xed24bcc3f312f1 0x1732012c55b004a 0x110c55443b5880a 0x19a404e86608887)) (q (w 0xb8c59683ac9553 0x25f438a4bc78b4a 0x108402881769817 0x20162028804981b) (w 0x2c0a1dac3b50b6d 0xb441b14805900a 0x107c1ec85b6981f 0xc8455387828b6f)))) (q (q (q (w 0xebc2544aa7905e 0x27fc291841f0ea6 0x18a43a087491466 0x108c21e875d154e) (w 0x20ec30980d71072 0x21242b7861114ea 0x181c426860f108a 0x2e642d0871e8ea7)) (q (w 0x2114424856f0ea6 0x21343088a750c1e 0x2f4c559471f8c0e 0x9523a9c5a50e86) (w 0xd741af85e313d2 0x1c7c3a987a89733 0x2ec45c180d71072 0x179c39d471f907e))) (q (q (w 0x1ea659985268ea7 0x2702608c4bd0a4d 0x304e2548527075e 0x213a1e1c3c3083d) (w 0x1b7638f883f0dba 0x149a427c5a51795 0x16bc32d471d8e3a 0x305e20583ac982b)) (q (w 0x2e22012c0250ab1 0x1d7429d8aa7138e 0x2914211843d0d32 0x211442683c9044a) (w 0x184c30786070e86 0x21042c5884f1092 0x35c41c87f3106a 0x1b745d885d50c92))))) (q (q (q (q (w 0x1c7c41e84f709f2 0x89641e8803107e 0x894308860714e9 0x16d2112cbb1107e) (w 0xef420f46dd8752 0x1d0e59985c28e3f 0x12923aec43d1662 0x15bc2e147f388de)) (q (w 0x21064eb835c907f 0x2c62427c0fb02e9 0x35c41c895f088e 0x271e3e788371086) (w 0x2fea53ac0d90601 0x300c55f4aa79432 0x8944e38bb09713 0x5340588be8938f))) (q (q (w 0xd6c1ae865704a2 0xbfc31282bf0bde 0x3943468a091302 0x1eac41e87d11682) (w 0x130c5d347ab905e 0x6dc3c1883312aa 0x15bc3d581b30372 0x21343fa860f108a)) (q (w 0x191c41886130c0e 0x1f3c41e87511076 0x14d40be88491762 0x111c4e3852f0a22) (w 0x20e441b884312be 0x200c5c1822501ae 0x2ec43e78b89107a 0x20dc421895f088e)))) (q (q (q (w 0x2e0c11280d71072 0x286206bc83d1006 0x89629a853309b6 0x195a3a8c5f90cb1) (w 0x103c2e647838bf2 0x110426a47ab875a 0x1fd613686568f9f 0x200e21e8bf51661)) (q (w 0x772418c5e50b39 0x5ea41cc02d015a 0x190c433483d8202 0xd9e27d83669087) (w 0x2932422c13f0ff1 0x21b2424c36d0a0e 0x9341b1484d864e 0x271e02781de92bf))) (q (q (w 0xd8a422c1411089 0x1d442c4b8384a2 0x13341938be09713 0x2fa631b88669763) (w 0x19b25fdc0710cc1 0x13ca09cc1350272 0xeb2506c525141a 0x1fe260cc50f0a16)) (q (w 0x306e4318013001e 0x306a60ec5090cb5 0x19c42c4c1b8012 0x3086151827a983f) (w 0x5ea611c24d06bd 0x122c23c4c2581d2 0x2b7c10e827e984f 0x30ae51f899a9853)))))) (q (q (q (q (q (w 0x30b60a181ad02ed 0x30be29f85ed0c35 0xd6a618c40107f1 0x5243fc4c338596) (w 0x10141fb4c358296 0x2f5a61bc59f0b32 0x218c60d47538ea6 0x306e227853297af)) (q (w 0x30e6155833f0709 0xe0a61dc3390701 0x191c4284c3d854a 0xb441ae4c3f90ba) (w 0x107c2018b0e9883 0x5140b14b0f883a 0x12fc566886c9887 0x15bc5d34acd899a))) (q (q (w 0x15a410e4ba7850e 0x18a44d3855c8ad3 0x412622c56f134f 0xe12258c02f0962) (w 0x1a442c4c47836a 0x83e10782789893 0x312e1af80af06b5 0x313619c833f17ad)) (q (w 0x1cec162863b0be5 0x16f2627c2df0d72 0x1bbc213841707f6 0xfee4b1872d0e46) (w 0xb52213c19b0f4d 0xa5c5344c5185de 0x289c1bc4c5383de 0x315605581e0944f)))) (q (q (q (w 0x30c62108c31083d 0x9fa62bc24b06bd 0x108262cc1df03ba 0x289a62dc3910726) (w 0x3f44084a278636 0x5040b94c5d8202 0x31860d1879298bf 0xa1448c84510edd)) (q (w 0xabc0464c63850e 0xadc118838098cb 0x167c5d9859698cf 0x31a607e81749767) (w 0x196432b840f0a2d 0xc0c11d82ba98d7 0x108c37e42bb84ea 0x1a96352866898db))) (q (q (w 0x119a637c287144d 0xa1c5c84c718812 0x31ce35582749723 0xbf263ac2a706fd) (w 0x1dba63bc6cb1442 0x340824c7980d2 0x80c48a4c7b800a 0x2ace1de8ab298fb)) (q (w 0x20422dbc4490b6d 0x196a63fc0e901de 0x1f3c1124c818b66 0x11ac2498b0e9907) (w 0x32162bf85cc961f 0x321e2cc84050b3d 0x322647180690ee9 0x322e03480750eb1))))) (q (q (q (q (w 0x322c3ee80650ed1 0x323e31c88d6991b 0x10c42e14c9191d2 0x252c31c89089927) (w 0x31f663e885e992b 0x1d8a64bc0e5094d 0x326644c87d7031e 0x326e48f863911fd)) (q (w 0x21ba64ec63911d1 0x328642e8c9f8c72 0x328e48286391279 0x32964548639112d) (w 0x1baa653cc8d01ad 0x19ce1d98b970ce6 0x1bae44980750fad 0x24ac00780090dc5))) (q (q (w 0x2f2e2d08bca9953 0x32ae14c82930011 0x32b614c82931951 0x32be14c82931031) (w 0x220400780090ff9 0x77c0ee82789963 0x32ce0fd800f0012 0xd7a658c0131961)) (q (w 0x4c6594cb58296 0x2400786d89967 0x32de3f280130fca 0x32e632b84990c09) (w 0x2400780131001 0x5240bd4cbb913a 0x26543134cbd81d2 0x5240a58800997f)))) (q (q (q (w 0xbac18283469983 0xecc44a4305845a 0x8b413c4cc3913e 0x32e43514cc58462) (w 0x258c2ad4cb98b5a 0x33262468478998f 0x314a574cae90c09 0x16b42cc4c538b62)) (q (w 0x9f2666c2451997 0xbac1ad4ccf845a 0x180e574860299a3 0x2ba6217843d11c5) (w 0x334e27d84fd0f95 0x21f40a581491029 0x335e0d9817899ab 0x16a60fb85a914d1))) (q (q (w 0x336648684cd0f25 0x21da66dc43d132d 0x68466d4cdd80d2 0x21f427e87ae99bf) (w 0x338e2d285ce99c3 0x59a634c13f18d1 0x33962878533081a 0xd72673c0690ebd)) (q (w 0x31540bd4ce985aa 0x33b65468ce899d7 0x334c3dd8507121d 0x1db403488d699a7) (w 0x33c62fa865699df 0x214046840d00b9 0x33ce20785b4881b 0x33d632c8657049a))))))))) (q (q (q (q (q (q (q (q (w 0x9f267bc2f319a2 0x85c13f4cf9841a 0x58c208805a99f7 0x93461b4cfd82c2) (w 0x3406126859e99ff 0x30ba681c02d0e4d 0xe9428c4d058c1e 0x334c28045198746)) (q (w 0x146628c8b2a8a03 0x14fa669c3410709 0x312c2f6824d0c1e 0x14fe00a8c410162) (w 0x33ce32b8cf30cb1 0x332267bccf70701 0xeb2683c5ed0c22 0x9f222ac45508b6))) (q (q (w 0xa5c65b4d09805a 0x286428b4d0b853a 0x343624c8bcf0812 0x1f82687c42d0a49) (w 0x16fa688c7f10c72 0x34561438d138ade 0x345e15482af196d 0x48268cc5e51561)) (q (w 0x18fc3f04d1b807e 0x110c6464d1d8fda 0x195c686865a9a3f 0x15de2bb85ce9a1b) (w 0x34863ea86470fc1 0x1fa2691c5ff0cad 0x1694692c7e10c86 0x18f43f64d279a46)))) (q (q (q (w 0x8c43194d298c0e 0x16042e685d30ca6 0x34b631e87e89a57 0x1f6c2358d2f93da) (w 0x347a698c5810fca 0x8c43e886330bfa 0x1f943ed8d171a16 0x338c69647d18b02)) (q (w 0x1fb46988d2b0fa2 0x1fa23e8c5810c0e 0x342e2c08ce31a52 0x14ba68fc34106fd) (w 0x34bc3f64d29961a 0x34ac2e4865a9a57 0x181c3e885811a16 0x1fb23e8cd27196e))) (q (q (w 0x169432b4d0b8c82 0x117622e83ac9a4f 0x2b42695c28112f9 0x113c20e4ad18986) (w 0x34be0dc85349a5b 0x1e1a698c29304f5 0x1e12699c88b0986 0x1e5269ac86d0986)) (q (w 0x247269bc4bd0986 0x34de69b87a3097e 0x23ec47684cd0f21 0x12fc46a4d379a6e) (w 0x26bc2ad4d398f1e 0x1e8425f891a9a77 0x14242da865e9a7b 0xf84021465f8752))))) (q (q (q (q (w 0x3506122827a9a7f 0x16a6a1c24f04f5 0x59c32d804b0826 0x1bc45034d4582c6) (w 0xa9c65b4d478746 0x117c6464d49855a 0x183c3f64d4b889a 0x16de1d185b69a9b)) (q (w 0x353e1d183f912b9 0xd7258ac17f1629 0x316c4044d518592 0x6943f141dd83ba) (w 0x2c8a4e9c9d30eb2 0x2b942e04d53849a 0x355e1f280869aab 0x2f5a6accce50de1))) (q (q (w 0x1726adc2ad054e 0xaac5eb4d5d809a 0x2c1c29a4d5f854a 0x358e05f81289ac3) (w 0x149a60fcc1f0ebd 0xcf46b14d65885a 0x3bc3fc4d6787de 0xe5c2a14d6981d2)) (q (w 0x1cfe2a6873e8a87 0xca23a2c54d0e89 0x9b436443298a9a 0x20e61ca88388d93) (w 0x3262626c3331899 0x6f461d49d393a6 0x30e60e38c389933 0x30222b4c0310ad1)))) (q (q (q (w 0x3c46b44c098726 0x2b4e0d58ad29ad3 0x313a40cc0131031 0x11246424c4f8bb6) (w 0x35ae0778b5c990b 0x1d3a629c1f718a5 0x5fc5d6474f8a9a 0x2c661ee8b18975b)) (q (w 0x33da65cc1f51971 0x6744244cf783ea 0x16a60f785a89093 0x15ca6b3c1f91acd) (w 0x1c0834573873a 0x14c1fb41038206 0x2062083c5970b32 0xb4429f481983f6))) (q (q (w 0x15ce1d185728a7f 0x40a5d8c1a31761 0x2ac26b6c1b5038e 0xdfa6b7c5670bd2) (w 0x178c5ec4d71869a 0x35ce02883f897b3 0x33f2440c8811961 0x2f600680bd027e)) (q (w 0x217a5d5c0051755 0x6d40dc875f087a 0x23a4217877a9963 0x35d6195837e99fb) (w 0xfda2aec3b30ab9 0x15442e74d778802 0xecc49e45cf8a9e 0x353c5304d7991d2)))))) (q (q (q (q (q (w 0x14c3314d4f9862 0x35f60cb87b09af7 0x25426bfcc090a65 0x5d26c0c93d0ade) (w 0x14c1294d8381e2 0xe026c2c5990b2e 0xec436d4d878356 0x1dbc21888d88db7)) (q (w 0x166464385b89b13 0x24e42b7894c8b73 0x3c0098c58990f 0xa640fd8cab1b17) (w 0x4c38b4d8d8526 0x363e4978009001e 0x364600283f50cc5 0x27926c9c2a11585))) (q (q (w 0x2a40a649e58486 0x114422681d09b2b 0x3666209805c9b2f 0xd726cdc0a906b9) (w 0x7d45358d9d904a 0x2a410d83109b3f 0x16c432d4da1800e 0x16c43018b869b47)) (q (w 0x3c00981e29b4b 0x20626d3c54d0012 0x10c44724da9858e 0x1a5c3634dab8eee) (w 0x36b62b686328d8f 0x312c1af80510299 0x36c669a885a9b5f 0x2fd26d9c56f0c49)))) (q (q (q (w 0xaac6d44bf5887a 0xb3c1ad4db5854a 0x36e630186569b6f 0x36de1248db71971) (w 0x33cc6dc86dd0c09 0x36ee166835a8dbb 0x36f636e826d1b71 0x36fe2dc826d0b31)) (q (w 0x1b726e0c2890eb1 0x18dc3f44dc3858e 0x371e2b7855a9b8b 0x26a6e4c3b30fb9) (w 0x72c1c2409b8766 0x130c06c8aa09b97 0x4c3c04dcd8642 0x1e640048799001e))) (q (q (w 0x3c004872a8f33 0x77a6e7c9230026 0x20226e8c0130012 0x2374009800f0012) (w 0x237c101885891bb 0x202603488089ba7 0x2c2d286c90832 0xe4c00a80110722)) (q (w 0x5400b8657106e 0x1eea41bc00b0022 0x124c28b412d825a 0x361c20f8ca69bab) (w 0x124c1d683d71baa 0x171c31984d50cb2 0x15442d285af0d92 0xac452b88370cae))))) (q (q (q (q (w 0x18f46e7483786fe 0x2465481df157a 0x369c0fd8013001e 0x20dc2a985f50bfe) (w 0x20de1bf82a716c2 0x1d82653c6411101 0x4ec0964cdd99ba 0xd6c3228880825b)) (q (w 0x246e781fb03be 0x16c400788190026 0xd0419d85510b4a 0x20dc3178657106e) (w 0x1ddc03488e4906f 0x39406887909b9f 0x1c8610187209bab 0x1c4c40a84fd1021))) (q (q (w 0x4c00488149baf 0x65c3aa4dd9801e 0x12c02d4ddb8336 0x1e9a025c16702c6) (w 0x1eba098c1310276 0x34c42d4ddd825e 0x1dba6eacdd50f0a 0x37626efc1870316)) (q (w 0x4c6544dd99226 0x378603287e09953 0x378e43682031275 0x1fb26f0cde10ed9) (w 0x1fba6f2c77700ca 0x21426f3c77900ca 0x1844309887901ca 0x37ae07283009bd3)))) (q (q (q (w 0x34526f6c1b50705 0x2b7a562c287158a 0x175c2ad4def849a 0x92466545d78c4a) (w 0x31e663c88d89997 0x5ea6f8c28706ed 0x3645134df381de 0xc6c0c483749beb)) (q (w 0x37e616183029bef 0x23fa6fdcdbf04f5 0x1aec39e4dfd8c8e 0x2bdc4aa88a28d77) (w 0x37fe11882b495ef 0x22c04382330569 0x380e14f83829c03 0x2b5e18d8ad71721))) (q (q (w 0x23aa4f9c1b313e5 0x8844d64e058c8e 0x381e345816c935b 0x5da704c27b01ad) (w 0x1943ef4e0b8372 0x383e41d8e0d8ed6 0x38460bb814113f1 0x902709c63f11d5)) (q (w 0x300439e4e15808e 0x385670a82749803 0x20ea214c4c90851 0x7c1044e17850e) (w 0x7f4393420984ea 0xc7c18b86709c33 0x38760a182049c37 0xd7270fc14513f1))))))) (q (q (q (q (q (q (w 0x19442df4e21828a 0x1a7c10446518c4a 0x28ec1bc42098cd2 0x388e31c88ea8d3f) (w 0x27e22d1c3ff0b45 0x85c4fc4e2599f2 0x2a760a18a9c9c4f 0x1dac714c06711a9)) (q (w 0x38b62c9841c9c57 0x38be14e82971019 0x166a5e9cbd3083d 0x15c4064e3187e6) (w 0x38d6140827a9c67 0x115271bc44f0a69 0x1bc429a85310a16 0x1dac3dc8e399746))) (q (q (w 0x6440c6818311da 0x1e4445888f102fa 0x14e455b4e3b8312 0x38f60188c30956f) (w 0x38fe13f8c29000a 0x5c2649c2911925 0xc0a0b8c0e9027e 0x6f41c14e4183fa)) (q (w 0xa64149880c9c87 0x361a721ce431932 0x181c51d4e458676 0x39260fe89de9c8f) (w 0x1bc2070c0e10cc1 0xa7c2394e4b8882 0xa4c175880c88e7 0x39361c183810532)))) (q (q (q (w 0x1492727c2eb14ad 0x29c44ff85c11796 0x21e2728c6cf0da2 0x15a420f4e059c0a) (w 0x1a2c1ab816c9ca7 0x1a341a88a1e9cab 0xfc0464a1f82da 0x5c44e78e109caf)) (q (w 0x6b40bc4e59834e 0x397624b81669cb7 0x170272fc4950cb1 0x135c22a4e61887a) (w 0x1962731c5310a66 0x31c420e4e658bea 0xce459f4c7192ba 0x39a621689969ccf))) (q (q (w 0xeb2735c07511a9 0x29b62e88a6d081e 0x382736c0650ed5 0xcec1c040db81b6) (w 0x39be29d855e81c3 0x143c22384d50a69 0x143c26a4e718a16 0x110a287c5330a6a)) (q (w 0x1ac3364e738bfa 0x17dc32c4e7580e2 0x39e66c387b89cef 0x345273dc5a50ba1) (w 0x14ca73ec9910e5a 0x1f7a73fc1b708be 0x73460d4e819baa 0x29b62498a6c9d07))))) (q (q (q (q (w 0x3a162f680b11a0d 0x1ba2743ca190a61 0x1c0426746e982fa 0x9b42cd439b8736) (w 0x115c22e44cf84ca 0xabc154880c88bb 0x3a2617986568e03 0x27e2745c43d1ca1)) (q (w 0x12142f94e8d81d6 0x2bca747c6250c52 0x300c5814af3979e 0x3a4e2c183ac9d23) (w 0x286274ac4d50a61 0x7247314e9788b6 0x3a661968d629cc7 0x59a74dc63511f1))) (q (q (w 0x18dc4a84e9d80ae 0x18dc4834e9f9286 0x18e44864ea18c72 0x18d44854ea392a2) (w 0x18fc4a74ea58c72 0xb12753cea5121e 0x13ec4864a7394e6 0x2fa44374ea992a2)) (q (w 0x3aae3258b4e97d3 0x2f7c55cc2851571 0x3ab603280d697bf 0x1db2757c24b0e31) (w 0x3ace3bd8eb18c72 0x28de5b18a371bd5 0x3a7a75ac295151d 0x1a2409e4eb7849a)))) (q (q (q (w 0x1d4474413d8cce 0x3ae631e89448d13 0x12aa75dc637122d 0x35a75ec389071a) (w 0x9f406b4ebf849a 0x76404e8a729d83 0x29ce032876c83b3 0xa341bc4ec381ae)) (q (w 0x2d8a762c319051b 0xdba763c0e516e2 0x13a4517436f8d8e 0x3b2614a827a8d8f) (w 0x2aba765c07501ad 0xf40924ecd8766 0x39be34c8e6e9d9f 0x1dea768c0650ee9))) (q (q (w 0x10b43ba4ed380ca 0x2d22574cae90ed2 0x1c409c4ed5825e 0x3b5e03a88e68273) (w 0x3b663f686350fe1 0x243a76dc0650ef1 0x251675089450c86 0x1f4a750c0590759)) (q (w 0x21343c24edd9712 0x2bec3c4484d954a 0x3643bf4aa5954a 0x1e9257dc49f1baa) (w 0x4f276fc7930c72 0x12a404f80450042 0x26f45198b4b094e 0x8606987150e16)))))) (q (q (q (q (q (w 0x3742580cb010ec5 0x242a5a5c1fb001e 0x1d8a483c9070c7a 0x16ac7184dd180ca) (w 0x2d0427e8b469c63 0x4c007814c968f 0x18fc32189409dc3 0x165c1c98b929dc7)) (q (w 0x3b9631f88a49727 0x3b9e47f863f1235 0x18fc77187390dc5 0x241e77189069dd3) (w 0xeb2771c63f0dc5 0x23f2775cbcf182a 0x3bbe4758eed8c72 0x1ac778c0db1489))) (q (q (w 0x3bd632188f49de7 0x79a77bc63f11f1 0xddc192832306d6 0x225a77cc2871386) (w 0x200c4a34ee59dca 0x11445d44efb8eee 0x3b5627e8ed49dfb 0x3bfe2f784f5197d)) (q (w 0xd6a780c643122d 0x24ac6544d9d9b3a 0x251c31f89089953 0x235c31f88e49e07) (w 0x235c32188e09e0b 0x225c32188a091c3 0x1de418e875e9e0f 0x3c2e5008ab89e13)))) (q (q (q (w 0xddc1ba82851e11 0x3c3e03a87ea9e1b 0x2dd2788c63d128d 0x18f449f4b75850e) (w 0x2cce5998d0e9e27 0x12740634b7596ea 0x13ec3b64f15814a 0x10242314f178ef6)) (q (w 0x343c50089c288c7 0x2d2c77083629e33 0x141428186de9dc3 0x22cc32188c09e37) (w 0x191c31d890e9e3b 0x191c43e4a0f941e 0x1a43db4f1f91fe 0x3c8e323876c9e43))) (q (q (w 0x2f8625e831d17c1 0x225a792c0a10e99 0x1d5a793c8710c8e 0x191c6774f219e42) (w 0x152c2a386229e53 0x23ac072885c8c47 0x28965128dea9e57 0x1b1a3a1c7430a49)) (q (w 0x16404346c789da 0xde2222c3ef088a 0x3aaa512c191144a 0x1b1c291464f8c9e) (w 0x114473d46938d26 0x3aae123835e8d8f 0x387a796ce1311f1 0x108c0434e1f828e))))) (q (q (q (q (w 0x3cc665c89069e5f 0x1c0a64f339b52 0x3b8c4084f35800a 0x3ce66d4835c9e6f) (w 0x582770c8191dc1 0x1ff2133c35f04ce 0x284a79dc8110c8e 0x4ec4284f3d8c72)) (q (w 0x3d0601f80869e7f 0x5400580111e75 0x3d16323890e9e87 0x38827a3c6471219) (w 0x51440a4e21859a 0x6943ab4f49828e 0x37143f84f4b833a 0x3d3607586d89b8b))) (q (q (w 0x26a7a7ca8913bd 0x157204dca5b1466 0x18dc49f455d8406 0x12f4314494b9296) (w 0x2d1449f4f51863a 0x3d4e421885c968b 0x157a77acef511d5 0xb2c1ae4f558766)) (q (w 0x2d2c40c835a9eaf 0x216418e88e69eb3 0x2f5c18e8d8e9eb7 0x2400987129ebb) (w 0x18e44814f5f801e 0x2d9e0a08b669ec3 0xe5c00883931765 0x3d9613680849ec7)))) (q (q (q (w 0x23fa7b3c639123d 0x16ac5c94f019e02 0xafc1814f69875a 0x1b6c2544f6b86b6) (w 0x6143d846db894e 0x3dbe27e87b09edb 0x2d2a7b8c1471001 0x6143d74f7384ca)) (q (w 0x1b7415688189eeb 0x18f447a4f779492 0x18d475c4f7991f2 0x250431b894e9d73) (w 0x63c3ab49419d72 0x7d46794eb9830a 0x3c3e78788e29ef7 0x250e4a186431219))) (q (q (w 0x3df649a86431209 0xada6e0cdc10fd5 0x2f727bfc1f103ea 0x109c3ac4bdd838e) (w 0x3c8c3b044279d72 0x190431d894e9d73 0x223431a88889e47 0x19c3f84f239e46)) (q (w 0x1ef27c1c77b1f03 0x12f43ae4f858302 0x1fac3ac87df0fde 0x6145a34f879b82) (w 0x3e260328eb2968f 0x22227c5ced10fd5 0x1e22444c63f0c8e 0x1e1a7c6c1910316)))))))) (q (q (q (q (q (q (q (w 0x242a7c7c7930c8e 0x3e46444887b0c82 0x3e4e0c881a30efd 0x1e827cac1431519) (w 0x1a4a7cbc7930c7e 0x1d52069c0d3097e 0x24408469380ca 0x24127ccc013001e)) (q (w 0x1e727cdc8830c8e 0x1df27cec7930c86 0x1e9a7cfc18b030a 0x3e7e7cf877f032e) (w 0xe041bf82b103a1 0x3e8e1d989369f43 0x3e963c784cd11cd 0x3e62685cd0b0fa9))) (q (q (w 0x13344454f999206 0x3ea61528dec9f4f 0x3eae3c881a10ed5 0x3eb67cc86471101) (w 0x376c3be81a10ead 0x1e640cb8f5e9bb7 0x3e9e7d387869ebf 0x3ebe3d284bf11f9)) (q (w 0x235a31ac6351951 0x18e43444fb180ea 0x10b44ba46899f62 0x146c29185251f4a) (w 0x63c0d0877e92eb 0x1d640c587549f63 0xcc45024fb19f62 0x1e7c0cb87c49f67)))) (q (q (q (w 0x3ede0a1835e9f6b 0x3d7c3cc81970f7d 0x59424d80c49ebf 0x7d46d240c582c2) (w 0x36162d28d8482cb 0xf0a6d2c6131f21 0x184c7534fb98846 0xe040aa8fa09f77)) (q (w 0x2d2c1958d9f17ce 0x5946d4835b06ba 0x5327d0ca49106e 0xe046d082b70382) (w 0xd741958d7504a2 0x32e46d48f9906b6 0x241c30b8a490c1a 0x3eec3098fa101a6))) (q (q (w 0x42c28d82731b4a 0x845984d758316 0x1db440788b31212 0xab40e8815301a6) (w 0xd3c1bf83810556 0x12fc6ba83311b4a 0x860c5810b0a36 0x74643a863b11a5)) (q (w 0x30f26bac64711ad 0x107c6464fa18382 0x18d631a882c9f7b 0x367a416ce9b11f9) (w 0x1fd46794d9f858e 0x35d66ba88768feb 0x21e25a1cb43110d 0x329c6544e9b8c82))))) (q (q (q (q (w 0x3386670887a994f 0xbe430c8e9b1535 0x3efe0e081629d37 0x3f0630986191e59) (w 0x184c76c40218042 0x3f0e3098d1c9db3 0x3f0a7e2cda10299 0x9b415b40218042)) (q (w 0x1a4e01086929f87 0x15bc21e82890b85 0x86e018821a9f8f 0x1eea7e4c2890eb9) (w 0x342a5adcb5b12ee 0x18dc3ce4d0b8c26 0x1c6612387188c6f 0x20a2736c4bd1cd9))) (q (q (w 0x36a41ad835d1b42 0x241a414ca4918ea 0x3f0c1328daf0b36 0x184c30b8829056e) (w 0x1a4c5ac837f04e6 0x167a7e5cda51f76 0x39b42934fcd9b5e 0x256c2e0873513fe)) (q (w 0x3f342c98c8d1da2 0x36e46de85a11db6 0x185c55886190c1a 0x3f2c0f882ad0c26) (w 0xdfc140869316b2 0x36947dd838102fa 0x94430b8fc48d27 0x1e641ad835d1b3e)))) (q (q (q (w 0x71c15282ab1b6a 0xdfc1c08693180a 0x3694524802104e6 0x18f43d046939f76) (w 0x1e646db879d0c26 0xcac19983350662 0x36940108fbb0d26 0x2ffa3ccced90d27)) (q (w 0xab44144e6d8666 0x3e1a414c37f0c2e 0x18343f7856f0c32 0x20a43f586170fce) (w 0x39b43cc8b59084e 0x3694349877f0666 0x94a010c2730042 0x6ac5cf4253959e))) (q (q (w 0x1e6602886628d27 0x35ca414c6470f75 0x9bc6cc4acf8806 0xbd617a8f1484df) (w 0x2bea57bc27315ed 0x69c0b84afb85f2 0x36660d48b9e9ae7 0x366a2b8c3ab0ae1)) (q (w 0x7d405e4d9b8156 0x351e1ce8d46817b 0x1962534c5cf14d1 0x2bc6d04e6d8a12) (w 0x168e2a485a29b43 0x222271cc1bb1c71 0x188c3a94ed19dd2 0x1d4e0dc8b288c47)))))) (q (q (q (q (q (w 0x2f22b8c39f0ae1 0xe9c6a340bd8356 0x2ca62fb8e6c874f 0x3b522e7c5cf14d9) (w 0x154440c4a6d830a 0x351e535859906b6 0x3ee07f80fb03bd 0x39b638981970f01)) (q (w 0x841ae830f02f5 0x9547bb835a9dab 0x367e6cf8db904da 0x24144848d131219) (w 0x148c387863f14e2 0x1db427e87569db3 0x3b644e288031db7 0x3dfc6dc85a11df6))) (q (q (w 0x3b6628d8d370502 0x195c20186010a2d 0x2f9c5a585971dd3 0x3b6455e82ad0b4a) (w 0x367c6db86171562 0x146c1398ed50296 0x6d40d5817d1492 0x3eec1bf80210362)) (q (w 0x9a45a54ed58c1a 0x3b64799835a9db3 0xcc419583351b72 0xcd67dd8a491daa) (w 0xcc41958db71eb1 0xe041c18c071b3e 0x9cc52483351486 0x2c0a010cfbb0042)))) (q (q (q (w 0x126428b83a30812 0xcd60fc865b0cae 0x952010c0211f21 0xcac1c04d9f84ca) (w 0x8630980209b6f 0x8266ecf2919b9 0x3b5677380218c32 0x1f9a77dc6130372)) (q (w 0x130c3aa4dc99b92 0x3bec68e4f158ef2 0x18fc3b64efb8c26 0x73477d80650eee) (w 0xd6a76ac6131daa 0x2dec27343098612 0x2c9c2328efb8a6a 0x3cce69988789e53))) (q (q (w 0x14c27bbc63f1f31 0x1f2a72ec50b1cba 0x14d27c3c7f102fe 0xcac31a4fc58de2) (w 0x14c426b87668c6b 0x3f2e76a838089af 0x3b647e7cda906b5 0x29246dc8dbd0b5a)) (q (w 0x3f2c19883831f22 0x36f676a8ea71b6e 0x25ac7bbcf771951 0x3b546de8db71f66) (w 0x3af44574db78c1a 0x36de3098db69b7b 0x3af66db829901ad 0x3b5606b820b04f9))))) (q (q (q (q (w 0x3b52528c20b14a1 0x22ea75ecebd1b6e 0x351a075c31101d6 0x12f443e48bb849a) (w 0x22ec791487990f2 0x351e558837f0526 0x351c1bd8ac31e45 0x25046db80d71d7a)) (q (w 0x130c3cd437b8c2e 0x18d41c0494191e6 0x35c1c182930532 0x1f8a1bdcdb706f6) (w 0x109e213876f1f0a 0x4a231acdb701ad 0xe0a69fc5351a7e 0x179a6a3c0d70542))) (q (q (w 0x12f447e443b8876 0x184c1bd4db7923e 0x3af60bf87bc86f7 0x3b5649b82890ee1) (w 0x350221ac4350875 0x5fc3e3443b8526 0x3aec48f4d418f42 0x22ec14c8a509d77)) (q (w 0x18d455889071972 0x196a1bdc61306f6 0x12f46ec46359432 0x19ba45dc80d1b1e) (w 0x1904443405f80be 0x23dc25e89189e47 0xdec7c84f859292 0x3ece43c888a86f7)))) (q (q (q (w 0xe121bdc61306f5 0x13f44864fcb8532 0x33c065805e9fa3 0xe0c364865a80bf) (w 0xdea067c5110a66 0x63c598437b8c2e 0x3f561218b4a9fa7 0x1f5a7ebc327174d)) (q (w 0x1d8a7eccf8d1f26 0x5244274fdb8342 0x33040d187809fbb 0x3f640be81770296) (w 0x3f760be8fd91fba 0x3f7e43881a30f0d 0x29327f0c1af0d39 0x2002325c64d0c96))) (q (q (w 0x3162710ceaf1c42 0x1ba47ee4fe398b6 0x3f9e3098ee49fcb 0x3ce2767c3371d9d) (w 0x1b7279cc35f048e 0xb3c0f08739048e 0xd7c1ae82cd058e 0x1ec40a28f70858f)) (q (w 0x3dc666087d7030a 0x24e27f3c37b1fcd 0x2e9c7f4c9050c7e 0x35c3098f97064e) (w 0x13347cb4feb9fce 0x1df27f5cfeb0c26 0x6740d18fd916be 0x3f9c1bd8feb02fa))))))) (q (q (q (q (q (q (w 0x9441238dc29fd7 0x3eec309835f06ba 0xd741668f36848f 0xb340ef4dc38c26) (w 0x370a79bc35f06ba 0x167c4834247848e 0x184c0278ab100a2 0x293a7f6c2471b87)) (q (w 0x39f2771c1491dc6 0x7f46dc82750b42 0x3684075823b03e2 0xa1c0a682cd1b76) (w 0x5147688a1081d7 0x35c5d3831301d6 0x3b8c7f48613069e 0x3eec1238fed0c26))) (q (q (w 0x3a32075cfeb1fce 0x12f47e040f981f2 0x1f6c16340eb81d6 0x3fac7dd8d830f4e) (w 0x3ac0c8819d02fa 0x51c3d342479fce 0x3c47a642c78296 0x5240a187129b07)) (q (w 0x1e9c0a286d89b43 0x64412382c71b42 0x3ae7f380eb033a 0x3ae07586131e05) (w 0x170a123cc7306ed 0x31b444242c78f52 0x31b603a8d748f53 0x1e22639c4bd1d35)))) (q (q (q (w 0x6ec08f4dbb9fb6 0x3ac6d24e7d8172 0x34844278f3a81d7 0x1b646c18174909f) (w 0x3db43eb47818f02 0x504078877c9b07 0x3ce2078cd2102f2 0x1c9c2cc820b0aa2)) (q (w 0x2ac4483820b8496 0x3a361258363059e 0x21c432086131149 0x10b43d48d749d37) (w 0x170c1408d428f53 0x1ea4293870f14e2 0x31cc4428f9b0ade 0x1ea66e180eb1d1a))) (q (q (w 0xb3612682cd06c5 0x204431f86130dc5 0x350e309890698e7 0x312a746cf6f112d) (w 0x3b8e3098907049a 0x36924bdc53912f5 0x3ac3d48c731dc6 0x6740c887a68f53)) (q (w 0x6443c04d839b06 0x42c6c18e211d5e 0x1e060be8fdd0dd2 0x388644981910fb9) (w 0x3c0e44f81910fcd 0x3f7437481471b05 0x3ce60c886d88dd3 0x3d366c18f71028a))))) (q (q (q (q (w 0x369279ccf391001 0x6446854f6d9fca 0x1e0600687811d36 0x3cdc42781911d35) (w 0x5f43c08c73002a 0x213e0c88f268f03 0x54c0be86e901e2 0x3c47a68da481e3)) (q (w 0x3f646c1810b0f02 0x3ac1bd87a91eda 0x251c1058f1281e3 0x92c1b182cf1562) (w 0x190430989468417 0x82e10586e9910e 0xb3449f86131e21 0x3ac10586e90e12))) (q (q (w 0x3b8c384420b81e2 0x3ac10586e91b86 0x184c4a640eb81e2 0x3ae075890d0c7e) (w 0x1c5a078cf471115 0x1b7a105c1490296 0xc9414642cd89f2 0x1ba65a883ac851b)) (q (w 0x3cda3c0c44317a5 0x232c49fcabd04a2 0x2ac44448ea7120e 0x2d4607586130c7e) (w 0x3e44753893f120d 0x2d4430988b51562 0xbbc32c493f81d6 0xf5c1ed812496a3)))) (q (q (q (w 0x330e661889298e7 0x2b0a20cc4430831 0xe4c0ef4d0b8502 0x169455e8ab50b2e) (w 0x169419a8db89b4b 0x241c5588da5028a 0x3a9c49f80eb0a36 0x24fe6958714866b)) (q (w 0xcd630983351f21 0x36960d281a30ea9 0x3dc40a5819d1b41 0x360c0a38f4c9b43) (w 0x213e4278d209b87 0x1d8a74dc4510df9 0x3b8e7a587b10336 0x3c463f281911139))) (q (q (w 0x33a572cae51a25 0x8c47ea40cf838a 0xdca789c27d04fe 0x1b4c39687410ca2) (w 0x2b12328c72512c6 0x153c1da4f47864e 0x93415943b5900a 0x153c2a885cc900b)) (q (w 0x3d3614385be8a9f 0x36b27b6c2910ce9 0x134c5534dad8626 0x2bee57d8e809edf) (w 0x2b12594cb29088d 0xa9c5a54e818b42 0x202640480169ee3 0x2d727ddc1990ea9)))))) (q (q (q (q (q (w 0x130c3c74fc181e6 0x6540cf87569fab 0x3eee7dd877c9fb7 0x1727eecc7b02f5) (w 0x994402426b84d6 0x17442cc85cd046a 0x3f960d98530900b 0x1c227f3c1b90a61)) (q (w 0x30a27f4c1490296 0x181c3974feb8496 0x249c46383ac9fdb 0x249e0a58b2e918f) (w 0x2cbe1268dbf1585 0x3eea7f7c5a5020d 0x2a944294fbb9fb6 0x6340c187569fb7))) (q (q (w 0x1e546ef87e29fe3 0x388446c4ddf9f62 0x245c0c888a09c43 0x3fce0c888969f63) (w 0x236444981a50ed1 0x1db40d288969feb 0x3fce7f987e09fef 0x1d8a7d8cfb10fd1)) (q (w 0x6543dd4ff98546 0x60c3dd47938f26 0x5fc3eb4ffb8fc2 0x1df27fec7b10f12) (w 0x318444b4fff8312 0x40060808c5498c3 0x25a2801c1891121 0x1dba6fbcdf701a2)))) (q (q (q (w 0x36966d28795033e 0x23fa802c2ad19a5 0xaa47cc50079fe6 0x10244105009855e) (w 0x14d2410c403099e 0x2ac183500b88b6 0x3ffe0c18ffe860f 0x2422669c29919a5)) (q (w 0x3f2a806c8d7085a 0x116c5c64fcb867e 0x1f740c68768971b 0x60c3f147699126) (w 0x360e6c188990f7a 0x2f52515ca2b02d9 0xe8c5fe500f8b4a 0x1f7421687ea97fb))) (q (q (w 0x225c0ce87ba8fbb 0xdce1438372a023 0x36966d28dbb1131 0x2b8a6ddc1cd2015) (w 0x1c543858ae39caa 0x134e2698a189cab 0x377a805c84d06f1 0x6543d3501397a2)) (q (w 0x3ff67fe8fff0efe 0x22a27ffc4310ce9 0x2c5280ac7cb0306 0x80c3af5017825e) (w 0x90c40c50198ee2 0x3abc420501b8596 0xd7c80d835c9083 0x15402b8254a037))))) (q (q (q (q (w 0x407e14e8cf8a03b 0xd6a6c5c0091b15 0x21044eb814503be 0x6f41a548419d5e) (w 0x408e12581dea043 0x4096207840314a9 0x409e49b820310d1 0x14d2814c6431269)) (q (w 0x3ffa815c45b036e 0x16346894fff8522 0x40b634186cc8b1b 0x190c3e1819d1141) (w 0x1e9c0cc8758a05f 0x38d671a8378a063 0x40ce48e81910fdd 0x40d642f81910fa5))) (q (q (w 0x35c281bccd91331 0x2c8281cccf30fea 0x2a3c4f84b1b9636 0x3dc252bca570542) (w 0x34345814a8f855a 0x20627b8ca490b4a 0xd6c13d82cb0532 0x40c281dca49049a)) (q (w 0xc3413f4ff19fe2 0x40c66e7884a861b 0x40144b580e11951 0x401603a884a81c3) (w 0x1f4a81ecb8f0951 0x2c3257dcdd515f6 0x1f6a2a6c3970a9a 0x37726eac8ad00ea)))) (q (q (q (w 0x32324bbc16d12ee 0x9347e64ddd8cc6 0x40fe12182709f9b 0x131e26384cb0dbd) (w 0x5e408080fd0dc5 0x168a265c1ab173e 0x173c29a504189ee 0x14941ff85c08b9f)) (q (w 0xffe219870b0e5a 0x109621284f90a49 0xde2821c2910eed 0xdac10450459ca2) (w 0x104c20781668413 0x46627283ad0232 0x103e4e1902d021d 0x5d2209caf914f9))) (q (q (w 0x5b2272c1430352 0x24e065810f0126 0x35ac0ba813f0dc5 0x117404340cb96ce) (w 0x1dda5b3c0c102ae 0x6743e381a50196 0x6443f681a30f42 0x11747a040cb82fa)) (q (w 0x1b8a816c513179e 0x32c07480ef1b32 0x1fb43d087c70eee 0x6440d1819d034a) (w 0x3bc07486e28197 0x5dc0a18f90a08f 0x52c444504982fa 0x222682381771216)))))))))) (q (q (q (q (q (q (q (w 0x41243e381970f42 0x44c602504782fa 0x412e0a38f90a093 0x4a4826c3391951) (w 0x59c23582a50556 0x24ac8248087010a 0xce45ff504f9196 0x1f1c02b82ab1952)) (q (w 0x413619f904c97ff 0x413c02b8bff06fa 0x2a482586e3004e 0x1f1c3bb87a1114a) (w 0x413460287c697ff 0x582825c7c700ae 0x2ffc3e3904b2092 0x63c0c287a10eee))) (q (q (w 0x5f482387ed0316 0x32a25ffc0cb114a 0x32a25bec0bf16fa 0x413408f803d1932) (w 0x1f1c7d0904d16fa 0x5f40c781850eee 0x32e5ff80cb114a 0x32c5bec1790fd9)) (q (w 0x2df2065cbff02fa 0x2ffc06587a10316 0x30b47c840cb82fa 0x2df6065891b0fda) (w 0x2ffe2988dbb1831 0x14a46ddc15b010d 0x1fe03f81668a53 0xf9429450478a66)))) (q (q (q (w 0x380c80245299832 0x32c48d8e8311ca 0x246c5ff852902fa 0x24ac465817d0196) (w 0x115424b8fbea00b 0x232c0be8bff0a66 0x3efe065891b1256 0x3efc824c5111d4d)) (q (w 0x32c48d8b7d200a 0x246c824853296fb 0x12a7dfc17d0196 0x1104223804b892e) (w 0x32a2802c6b308d6 0x334e3598e4519a6 0x132c1ee90051e51 0x32c48d817d19a6))) (q (q (w 0x2df43bb81870fda 0x232c7df85bb0f42 0x132c3f64cd39256 0x2df43bb87a1030e) (w 0x125c5698f908997 0x1e840c387ed09ce 0xf7449588cb08d6 0x132c5be87771f7e)) (q (w 0x246c3e78dce892f 0x24ac4658fbf0196 0x125c5be8cd31096 0x1d9c593804a892f) (w 0x25ac465892b17da 0x246c24b894701c2 0x41240be8b7d0196 0x246a025c0cb1236))))) (q (q (q (q (w 0xdea070c0cb2092 0x38429844978c1a 0x32c48d817d0096 0x142472f85308097) (w 0x5f4465892b08aa 0x64c3bb80cb1236 0x38602587a10f8e 0x3e44521805d010d)) (q (w 0x14cc50c850d07ca 0x253c7d480e10a6a 0x5f4465892b1d4a 0x35043f680cb1236) (w 0x12c3e381930eee 0x3bc69f404b8f42 0x299409040e18246 0x3cc475344cb8a62))) (q (q (w 0x5f41c0804b0686 0x1f3e0a58b828ecf 0x12c3b3904d0701 0x111c6e7404b82fa) (w 0x6645c687768ecf 0x144450c87c709ba 0x32c48d88cb1256 0x253e753804b114a)) (q (w 0x246c465892b1cc5 0x1fb24a7c94f0196 0x253c3bb818d1316 0x1b8a569c04b114a) (w 0x2b4c09f8141139e 0x1fb40be81990f8e 0x22944a78777031a 0x40ac60c41418096)))) (q (q (q (w 0x41243e3494f8a62 0x22940a087a1032a 0x2b4e065891b0096 0x2c9e24a86591d4d) (w 0x253c569853308aa 0x6543f687770f8e 0x5043d08189033e 0x32c48d804b114a)) (q (w 0x12e465892b02fa 0x200c4a385a51d4d 0x3a9a065c04b0b42 0x212c14280cb0cb6) (w 0x246c0d4824d0eee 0x50c6168b5f06be 0x35a065ca9d114a 0x12d406541419bde))) (q (q (w 0x10b457c40cb920e 0x32e0658f90929f 0xf5c4d8841f07ed 0x232c4958b27075a) (w 0x26c6753890717f2 0x1a344c08ac71621 0x2f6432c4ac7864e 0x934558835b0c12)) (q (w 0x239403a80d719fe 0x24ac1d683dd083a 0x241c5fc89071196 0x26c406587ed1d4e) (w 0x3e42065cf91164e 0x32c39cc9070e72 0x148c27e890a8197 0xc9c4e186d113fe)))))) (q (q (q (q (q (w 0x6a40d787c70f42 0x17ca472c04b02f2 0x10cc2f849b18e76 0x15d4325848705d2) (w 0x18a431385270a46 0x1b34368898113fe 0xa1c19389c3081e 0x1e840d7888885d3)) (q (w 0x24a447280c905d2 0x2534425804b1192 0x23e47e087a085d3 0x253417484bd099a) (w 0x232c4958f6e85d3 0x1aec162448789a2 0x124c72f44d18be6 0xdb61b68df08c97))) (q (q (w 0x23e235dc4b711f1 0x403c6864889955a 0x2ab62d288e59cf6 0x24ac1408287128e) (w 0x2b4e4838ea71196 0x5740ad815f04cd 0x195c35185fd0a2e 0x185447c415d8b5a)) (q (w 0x57465c4267897a 0x9242cd84070a36 0x241c75385ad1f22 0x196c1dd8a1882bb) (w 0x1664558815d1236 0x9c4026840707ee 0x24ac12485ad0b36 0x3a9c4838f911196)))) (q (q (q (w 0xf7432583ac809b 0x148a0aec8cb1256 0x34f42544271896a 0x315447c8e7d15f6) (w 0xee41ed81df1e6e 0xf6e46583af077a 0x23e4189854110d5 0xef41dc83db1e6e)) (q (w 0x107c15f81691196 0x1c2c51986c506ba 0x1c5403287770896 0x1b8a1edc24d1096) (w 0x112c1ed81450e3e 0x93442580650eee 0xf6c4e0852487b7 0xef402582511236))) (q (q (w 0x24ac2d287808897 0x1aec52247819196 0x1c420f86610772 0x108c219809100d6) (w 0x112c291852503be 0x24a43c0894707b6 0x144c27a88231192 0x2f3c1e485111236)) (q (w 0x212c12888cb1256 0x3f3a1dcc04b049a 0xc3c3e743c99256 0xc3e3a28cff14a6) (w 0x107a1edca351621 0x403c31a444b8a56 0x15ec37446358b4a 0xe8c1d484530ae2))))) (q (q (q (q (w 0x15c67498abe88a7 0x1fba2bdcff91065 0x100c1fb46bb8fa2 0x1f3e4f38d8a8f03) (w 0x18cc1188e891695 0x172c2e484430bfa 0x146bd45cb84ca 0xcf45a5483384aa)) (q (w 0x321439849e7868a 0x2be6668872e8e63 0x171631985c51a19 0x174c2d7857f1769) (w 0x15fe73d85d116a6 0x3412593c27f01ad 0x3f6a5a9c5ed0e8a 0x143460a484d909a))) (q (q (w 0x6dc22a853296fb 0x14440e185309707 0x6dc8158e86976b 0x2fb6063812097b3) (w 0x2fe628881ad0a61 0x3a1a60ac5fd0c65 0x17f43884a07940e 0x32164d088c28e23)) (q (w 0x15ce50c852b0ae5 0x334e0088015002d 0x15fc31585c70cad 0x27b4483457f8c16) (w 0x34322bfc6070afe 0x316c22481f70b62 0x34165248f588c57 0x18ac6828607194d)))) (q (q (q (w 0x112457984428c57 0x18ae315857e95e7 0x338c653c607120d 0x17f42c086330462) (w 0x18ac62d81f30886 0x25dc43d45818afe 0x9840958a8d16b6 0x108c2928715137a)) (q (w 0x2d6e3058afa8c57 0xcbc5ad862b1dcd 0x181c57985c5067a 0x7d40fc85ff0fa2) (w 0x11344e984490b02 0x7e62bf8c5b08a2 0x329a197c5531ce5 0x316c19784f51592))) (q (q (w 0x31ea0fcc57f03f2 0x1e640bd8177022e 0x2af44834117800a 0x34322a9c6071562) (w 0x112462d827b0b92 0x16944d08d0c8b03 0x8b42b48c308c57 0x172c2e2827d022e)) (q (w 0x183462d860b065e 0x20ca08bc4490c56 0x316c1978b870c16 0x11242a9862b022e) (w 0x18242bf81f91492 0x165c2008106822f 0x45c3038f0483f3 0x3440c48a26822f))))))) (w 0xde46d685be865f 0x200c6cb0e5a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(16,106115153797167),(17,1349335297463611990350640413746811213680492578),(18,886463599420017561080559157320),(26,693282995252667918627511648273),(37,16241279009),(38,1089985470845526130),(47,123615100178952994213257233),(63,66498631615052520713519249),(73,708186330525489717430808944659),(77,562165413741641321675455296180960576946210),(81,534854176828936409132123234440),(94,7121258451406152687760),(98,54407565547911714012545164),(101,1089992070666625138),(103,1139539363686260893),(105,3579078225696647274521),(107,1425454),(109,117570471175457090184601610),(112,4564077006535383658611958229401744),(117,9150666050926625734753),(120,16644522104),(124,6752197464743073595478),(125,7158160953350030549130),(129,963870386419859607),(131,1062978719843991756),(139,9335174030109896605774),(140,322625571382726615346034586046527098249364),(150,85765866643483),(152,711654509138894875),(156,122407096840666035289055259),(158,1825580289944514897476308764278790),(160,129205167005742),(174,9335142491717895815282),(178,1139547061408899245),(184,720663362091032723),(232,16913031354),(236,282270278373146871828672757766),(238,752181411381821518),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(243,14905419600110310195234),(244,873791246241448070),(245,873793445264703622),(246,873797843311214726),(252,1062978719844016334),(253,107214464712872),(258,87421711761553),(259,10847144907794660253702),(260,27586980878749665626076606430770404511516331360285),(261,9150427321111833264248),(263,1040428282691272873),(268,819750800968704134),(269,1035937327380496551),(270,1035927981128999046),(271,1035927981531652230),(274,76473745596118426715701408),(286,2170465435547780508135207559380998),(287,13872496542762679066649),(288,10994736881380184383498),(291,19647258394225192691089440),(297,6862972516324592582815),(298,1053937981860438154),(299,1053944579064422538),(304,29319845686869884500394006),(307,8929264529717450252377),(309,918831641232777354),(311,130302598029450),(312,1585386372356341792),(326,11806461178465904492561),(348,1080969475564880016),(349,6288294749438710112992674367979542),(354,11289920815357093109778),(355,34155991763778153507848224),(358,1010189298781447905145468289090),(361,837771247731761298),(362,1089971177462849682),(369,1139543212648243401),(372,5030636797278768260128403947790401),(378,134700644655253),(386,1116998273120755879),(387,102266997989527),(388,102816753836202),(390,824257149844930711),(391,8670897558983347134623),(404,1859799),(407,2398324453952576544793),(410,1117019163707097185),(420,1116998273120780440),(422,1116994424628682904),(435,309514329630174497402702397472),(438,96718677764131256539545629),(439,2515266397298923014271456770277404),(441,11806425149670160793647),(445,16644579511),(451,80273610948675),(461,2434136767347830231678982132613144),(467,1085491218744606873),(474,623996742093032377856596467912),(475,12027736546106405347334),(476,42041744291720667438282244645521866783),(477,127007553347785),(481,127007553347719),(482,963883583378350214),(483,8966185102140568354862),(484,73146911993221933660700786),(493,12655011433897177579545),(503,9187505488733100589209),(504,827043686533867342118183862342),(507,113263389532298),(508,128656552321162),(509,13245271208861257801798),(511,15200626076826045120544),(512,8356969324596496832941525360312352),(518,53199082463666751790989448),(519,2292130182306663800595177550299156),(521,240186966941167111731060932625),(524,72846193301955953345216706),(530,12986944727088460570656),(531,1008893188419747873),(532,12987052816778052313120),(533,129206576603341),(538,122407908650548009959440401),(541,129205569708205),(543,2028478670243140771177216585777168),(545,8892357580805304344770),(546,41376846295523685244065113952146825352),(547,8412728724089973891266),(549,1013431426086387873),(553,5132063720829809794315479663788201),(554,8412728724089973784721),(558,8892357580805304238225),(561,8265136755452319170704),(565,1026942225639678146),(569,106114617417873),(571,71032804631083553853604034),(572,117661972979858),(573,133055135768722),(579,76473487373226592777724018),(587,1581239),(600,896316391606640786),(611,123314123386405014953541657),(613,557138306314228841378277933192),(615,129206173704365),(616,307044495029234019142147137554),(617,76472970819354333613318338),(618,9187505493132019597506),(619,72846193360509894789431449),(626,842260552030011537),(640,138553498763357),(647,75264044999732556069077149),(652,1135030814645682332),(660,4624946529451417572206228924489873),(669,194621209395299),(671,1099011912291967123),(672,11437373169657520209951),(673,16242262243),(674,15705358563),(678,1085492319867273425),(679,16175112400),(686,108202698242195238399959087),(696,5132046387855612801634709605466281),(697,42041744306580179925009874519143760033),(699,1121528814205984944),(700,1090003616613032137),(701,8892195431967533416464),(704,76473450448204451202588842),(707,1080992019110232232),(708,1117020816129196200),(710,111225640025577310462435376),(721,307042076882487431396084695084),(724,9150670557278186635437),(730,1080994218401956012),(731,1135039612953682121),(732,9298240006267967209642),(741,42041886283445289423724593488393019563),(743,72846082662024456953004192),(747,931039112868091513011654033446),(752,29319845722928921377816598),(755,14942313105852063088706),(760,2515308503280075497729613917339700),(761,13724936101522781667380),(769,1117027414004564148),(770,1117027414004367540),(783,1020120928945452853645913292880),(784,1020099166546597742856454406176),(785,62476231120297846563851675032787419202),(789,9335137998015148204232),(794,76473450479740095162761392),(795,128653062021144),(805,16980320469),(807,37783396393906147640672288),(808,888878731603387024313852297264),(815,76473561182725834091962540),(816,14351864145614343323654),(817,1035945575932575878),(818,14499438098204019736582),(819,14647012050793696149510),(820,14315123789751604543522),(821,2312442300355490579888528234397714),(822,14942159955973048975366),(823,15089733908562725388294),(824,15089887040847405711394),(825,279805884750272098667825020966),(826,34155991687204313848217632),(827,1932097572630560800),(828,3547439),(830,3285257),(833,3449113),(834,3514649),(835,3547417),(836,138552289910815),(837,3383583),(840,3514655),(841,106113543676043),(842,14499591230488700059682),(843,14794739135668052885538),(844,3187043),(845,3187015),(846,842261101920067731),(847,6490985156112635803088851235635232),(849,139103993299117),(850,11031603344631304355874),(853,2629935),(855,3481903),(857,106114617548960),(858,3186995),(861,9335137963375833579550),(862,2892087),(863,2548015),(866,3547447),(867,9335137998013738647697),(868,130307833077937),(873,3547457),(874,3318087),(875,13208413754460270772294),(876,711649014735487006),(877,465523393786755840861655188370248951742470),(878,76473708765688922161709228),(879,15052993570294320398402),(880,1035908187906162790),(881,1089951383434608754),(883,454634856302932895936409607748017654521874),(884,5132063720829625326867595944067266),(885,927847086958313519),(886,3481935),(887,3514703),(888,8412728726838417309849),(890,36573843362462369485094944),(892,139104932823221),(894,129206576603275),(896,8892294512816187121750),(897,3383643),(898,3416411),(900,1080944184179867760),(904,1139547610761928917),(905,702641815480746012),(907,1116972981198831736),(908,102815948316811),(910,36574286156395326617550880),(911,114363102470279),(912,31435871654542306642878486),(915,129205167055014),(916,299615645461932312131952443417),(917,1053922586415644778),(919,1089973926376145066),(920,616566986052672832369434681538),(921,1139544312227045589),(924,16241631371),(927,2040035),(929,34155991763780352531103776),(930,1859767),(934,4316799350066922192914),(935,1090000867430719627),(936,139104530170037),(937,123708011438227),(941,122408203798455938494070850),(942,34155991763778151360233489),(947,4908907692751518090169717151907887),(948,7600923336367873310753),(960,121509860958346),(961,139104530301109),(969,702645110793838625),(972,8486466158036507517062),(980,5030631862444457987391903245279264),(981,596757225045801650684908077250),(999,72846451628423431014703272),(1000,9335174030106943537182),(1006,8855364983771751915550),(1017,12618090910408166268998),(1018,1139544862251368625),(1020,819735405792378934),(1022,837749804301860922),(1024,864771402066083904),(1025,34156139337730741036646417),(1026,596758434229898198144056254608),(1028,7600716163088030679087),(1030,963869287847886934),(1032,80273610948698),(1034,1008886590141939808),(1036,1026919683100868776),(1038,11806208973589243494429),(1040,1085496717645291693),(1042,1053937981860438171),(1044,10469466140),(1046,138554707198038),(1048,74055672631994578025996458),(1049,70730646913613844503167147),(1051,139104932995265),(1052,116009685147786),(1054,118208171556999),(1055,13577348635934461657136),(1056,8965991420966634496134),(1057,128655075008566),(1058,6715331001493094449206),(1059,7084346957107501006992),(1060,4612122915974116933661),(1062,1116998272919207993),(1063,864793393640513569),(1084,8265105217604838694970),(1088,837768498281513018),(1090,1917114),(1092,8928940288688436166742),(1117,74961665921321318558793817),(1119,1445717610041311280),(1123,1080980472493310064),(1134,927840490828922958),(1136,15705161806),(1138,76473450484247543282155696),(1155,1982698),(1171,1013412731167056011),(1183,1589867979603378208),(1184,8486466127797655748697),(1185,16644915320),(1186,2064618),(1189,138554573144176),(1191,11843318655411645177888),(1193,123616354638624696635285538),(1194,864786795631353905),(1195,12322934001327489499206),(1196,8412692695292954902722),(1197,13893189713),(1198,13893189833),(1199,1058448728716075162),(1200,1035907085977903135),(1201,3383655),(1202,2941249),(1203,2629919),(1204,1445673074652561430),(1205,132504104575136),(1206,9150621011627119288416),(1207,9150621011629736509529),(1208,69518842983037269615321177),(1209,3088695),(1210,871584749913088801011032358944),(1211,86445058993852977741291542),(1212,129206509478033),(1213,68611004897670781668360230),(1214,1950094376537817120),(1215,12550815771),(1216,3449209),(1217,1445722007819452472),(1218,1445722008624889912),(1219,36574286156377732283760672),(1220,1657439569421598768),(1221,10671570977),(1222,11806425149669892161553),(1223,8264979067335235330075),(1224,3383599),(1225,3088671),(1226,1697910392007360544),(1227,299615645461932312132019552281),(1228,36574286124865180886564896),(1229,12986944725439260139551),(1230,13872496542763753201752),(1231,29319698112917294823981078),(1232,15839617219),(1233,1896081971361808440),(1234,76472970819346635488239769),(1235,36573843430029008950460454),(1236,8855473062466563088465),(1237,8855148803293056737310),(1238,3427974836415235819003942357270562),(1239,3481959),(1240,14905527722240192970804),(1241,8412692695292820635842),(1242,113813212455110),(1243,3023207),(1244,8412670175645416308881),(1245,36574286124867380446887992),(1246,3547423),(1247,11142297321521979711530),(1248,13893156945),(1249,11806425149669892284448),(1250,1080949679992873053),(1251,873792346357121158),(1252,10738720915),(1253,702611024255623227),(1254,8670739917045080899614),(1255,87971601784967),(1256,127005875364010),(1257,1008911880251637793),(1258,106393368057717874364260432),(1259,8965991420966902775942),(1260,932354531118497878),(1261,123708951281809),(1262,123705729663121),(1263,11437526296992653131814),(1264,34156139369264188121284678),(1265,36574175493949131160223792),(1266,132503701938349),(1267,9187505471138766872729),(1268,139104596893867),(1269,123708011438230),(1270,1139543212648366288),(1271,1139543212648317130),(1272,9334921798841869369497),(1273,1013424278857834649),(1274,1085491219751624864),(1275,118208238706841),(1276,963850593868234838),(1277,7969714099905478328377),(1278,55314591967526261657600136),(1279,3514721),(1280,2892097),(1281,1445708812874547232),(1282,1085473625417785504),(1283,76473450448213247899746464),(1284,3449143),(1285,12618036865563303231567),(1286,240188176272891670371462545434),(1287,2064570),(1288,707150362641645626),(1289,1134987379708313724),(1290,76472970819351584162988192),(1291,76472970819346635487969433),(1292,9335079445721964413122),(1293,1139531664957218976),(1294,9335065899184390094926),(1295,151046518514938761147261861910),(1296,3383607),(1297,1445722008624758840),(1298,240186664156269352916145717279),(1299,19647073926779507122053142),(1300,1544765462205054998),(1301,16926990787607296603275286),(1302,3449175),(1303,26599578134303431016529942),(1304,26599578080260235488083990),(1305,3383639),(1306,3088727),(1307,26296202859673312393682970),(1308,7896026205551691227270),(1309,9150548936445525671993),(1310,9150593984536427307062),(1311,2892119),(1312,9150593972441799458873),(1313,102815075917963),(1314,14315123807345938333762),(1315,7121285487298574753916),(1316,2072805),(1317,869297544769192109),(1318,29319845722916825407553568),(1319,842260551895662682),(1320,8670811988390934077609),(1321,102815008735371),(1322,1062978718233223343),(1323,9335137974922652278937),(1324,1094504467595583658),(1325,3383631),(1326,1589814654229102662),(1327,2941271),(1328,1035945575462789254),(1329,13208413754460270542886),(1330,121508115734677),(1331,116560246309013),(1332,9150670557827942449320),(1333,102816619602090),(1334,3579078226246335963158),(1335,8855446081008020537488),(1336,3481969),(1337,79170877382687),(1338,11437373169657520111641),(1339,1080987070167130256),(1340,106115288604832),(1341,1103483625746464920),(1342,11806208971939372072977),(1343,1116998273120780461),(1344,7084382987553988771984),(1345,1035877396009836583),(1346,1035927975893524519),(1347,12550750259),(1348,12549775403),(1349,7651246166),(1350,102816753819802),(1351,8892357570357997478059),(1352,7626978365443625745080110658355225),(1353,2028404384168011861222355525255174),(1354,8053899350),(1355,16711041110),(1356,8053997654),(1357,7651115062),(1358,106115422740637),(1359,114363102060679),(1360,36573843362457421347078166),(1361,1035927981598785687),(1362,1116998270905163831),(1363,76473229087284363116740802),(1364,16616688715106468934918845048620662790),(1365,13872496542762075086873),(1366,9335137998015148081328),(1367,13208332681418425950255),(1368,16242229475),(1369,132505044328583),(1370,129207784136843),(1371,129204025663587),(1372,96718529974000387191210001),(1373,13872496541113814548536),(1374,1139543212648317098),(1375,626470506330048875623198916802),(1376,1103505068840812700),(1377,129205167063215),(1378,299615645646426766220542205984),(1379,86749762600709384632279065),(1380,1139544862318485724),(1381,7084261359569871495198),(1382,819708464468508697),(1383,128657693171867),(1384,4464634531228745654297),(1385,1089933786348920879),(1386,1117027414004408500),(1387,279794095952431733781381193750),(1388,19647258430258388293386262),(1389,1008885487811026975),(1390,1008893187614048303),(1391,11745444009),(1392,7121280982050149761170),(1393,1072180897788982561040507330582),(1394,111230510447905627165220912),(1395,1085497268072218825),(1396,1080977169931051089),(1397,1855617744771940408),(1398,1013416029702013078),(1399,1085491220020134095),(1400,842261101919912026),(1402,1080959577744744497),(1403,1080969473349263407),(1404,1089973926577488042),(1405,963870386419859479),(1406,3449191),(1407,8412710712439907877058),(1408,927847086018789423),(1409,74962293209726508034818248),(1410,9039931536143424225474),(1411,8412728726839155589314),(1412,1013430876397363357),(1413,16624574910307145563291670),(1414,8892357587952331268290),(1415,1026942225639661762),(1416,13872496542762007986201),(1417,114363102093451),(1418,10551785325185745502233),(1419,129204361674891),(1420,14564319433),(1421,614090802155988457352766619792),(1422,8855450584058294812829),(1423,1013428677710078112),(1424,9150454355355659141272),(1425,134702725243050),(1426,8597209675625951494338),(1427,11409866798),(1428,76473524235189542268297410),(1429,123709823721632),(1430,139104060383445),(1431,9298240006267967332527),(1432,12987016787981636993041),(1433,13614206086488030568480),(1434,1013412731167121555),(1435,12986944727638752886809),(1436,1400655221998616608),(1437,819734300642893855),(1438,819750799357165599),(1439,123708011643033),(1440,86441553801710807428620317),(1441,16107651184),(1442,16108044400),(1443,29319808829440772280672285),(1444,29319845722898681519357974),(1445,1026919682631098536),(1446,1013430876196315281),(1447,36574286084320138514333728),(1448,139102986346675),(1449,614092012926716688527108096178),(1450,1544788004408262688),(1451,29319698144468883111936022),(1452,106115221397657),(1454,87421443293329),(1455,102815075917981),(1456,132504104665257),(1457,10551929453568162258970),(1458,123705729687687),(1459,40047618242779321320571760701768605832),(1460,29319698112943136233275424),(1461,26599578080273431238426646),(1462,6494033124652764766344),(1463,1396214294534086678),(1464,1292563883072307222),(1465,16926990841650492131721238),(1466,279807093454708262015361998880),(1467,111225640025577860218232911),(1468,26599578080272879938953242),(1469,123709354016928),(1470,139104395993293),(1471,1121528814205984976),(1472,76473561164708137047490754),(1473,68917073743775511530954897),(1474,102816283877533),(1475,139104597450925),(1476,927841582420713503),(1477,132506252337354),(1478,1013428676904296593),(1479,3514711),(1480,96718234826095207838384153),(1481,71335294353922738880110792),(1482,123708011643039),(1483,100949475365906288218857546),(1484,76473524262190246962348170),(1485,106113543618705),(1486,109412145684615),(1487,87971601817739),(1488,121509995208909),(1489,123708816728209),(1490,118208238706823),(1491,299615645461891771489036132384),(1492,596758433233301074223644999712),(1493,102265051635847),(1494,10551947485558790660121),(1495,1950094376806318112),(1496,4464548965583463874585),(1497,8670987639222433071242),(1498,1139534415279661201),(1499,12952477745),(1500,12618009843415447429145),(1501,10738720791),(1502,15201256648396795215928),(1503,12655605966224877092920),(1504,10552235715936553009183),(1505,1085496718383251629),(1506,594269556353898501132059508880),(1507,76473450479740094625972418),(1508,1062978719844114637),(1509,16979435613),(1510,1589819052812550214),(1511,9335079443521531822237),(1512,132504104468625),(1513,1085497266528706761),(1514,132506990485680),(1515,819754099772031030),(1516,76472970819351583290286225),(1517,846853145309220565352855535686),(1518,1085473625417654417),(1519,2454411750218014255928607238258705),(1520,299610809352780439751368302624),(1521,7627032798534148582955071864234054),(1522,1103515515208163498),(1523,139104396075228),(1524,138554170064950),(1525,129205167038618),(1526,4381525415372983356216728001593480),(1527,9335137998014946812064),(1528,139104597401773),(1529,569517707961641409315949715604),(1530,13023910282176974159889),(1531,34156139337732942207516704),(1532,1139534415279677597),(1533,117570471139428293165596682),(1534,123160135016604),(1535,564568667961353972528924827793),(1536,112736502093620529255030818),(1537,128107064975561),(1538,106115221397649),(1539,136902151168160),(1540,1026942225639629000),(1541,1589806406348177440),(1542,932353985255563403),(1543,1094477525197996179),(1544,12987052816778589241376),(1545,871613158451873708387380494358),(1546,9335174025162094452920),(1547,8744783628215627874498),(1548,8412728729037172129949),(1549,1013430876330262673),(1550,139104060448981),(1551,927841588460568607),(1552,132502896590993),(1553,129205167055002),(1554,87421510426771),(1555,119311374639250),(1556,1035927981598785670),(1557,12654903332112488210463),(1558,123707608785053),(1559,5030641767175432444328564204421298),(1560,128656753606794),(1561,133603213615274),(1562,6899902026121131114550),(1563,1058470171071824010),(1564,106114214731921),(1565,106115020095641),(1566,106114483224721),(1567,12483739702),(1568,133603213394067),(1569,8117409653533988520083),(1570,36574175471422335722389542),(1571,869295894964723857),(1572,927841582420713489),(1573,12550750355),(1574,869296444452053046),(1575,1819518576525467666),(1576,1103514961828012178),(1577,9335169526511208620205),(1578,873796744135131270),(1579,102816082509963),(1580,873794544776331398),(1581,1695939),(1582,968361341193633882),(1583,720663362091008139),(1584,864774697849143329),(1585,67707557569739948162424879),(1586,8892267485169968095368),(1587,72542670417323005469524112),(1588,968361891486474387),(1589,1139544861177446556),(1590,113262180294687),(1591,279794095952418218034696757270),(1592,8855446083207043825808),(1593,7416487435122425118868),(1594,132504104665261),(1595,1445686270402904102),(1596,1008919575893114927),(1597,963870386017198219),(1598,8486511180284925698087),(1599,716156463526002778),(1600,139102986543277),(1601,626472923923402156603700953248),(1602,15839289450),(1603,9150675058121249792105),(1604,1080977169931173935),(1605,86871082917935),(1606,113260302041135),(1607,13825450062),(1608,16913121358),(1609,13577312602188029632529),(1610,16913399920),(1611,12617969311018801094687),(1612,106115020071065),(1613,16913268832),(1614,138552290271310),(1615,138550679658550),(1616,16912924726),(1617,16913317990),(1618,16913006656),(1619,2040042),(1620,1089970077414260850),(1621,8412584591307564245127),(1622,73147133340642768407642226),(1623,564559297937638673671957897362),(1624,58337386136415646721384502),(1625,8412526042313250930856),(1626,102815747006603),(1627,810742502202261534),(1628,1139547061408850093),(1629,864790096045736000),(1630,102815008759955),(1631,36574286124867380446691360),(1632,7084391984856363483200),(1633,8486466157489234174016),(1634,101716571013289),(1635,1860043827621675046),(1636,121510397894802),(1637,1139539913509134509),(1638,1139539913509036205),(1639,101716638163113),(1640,102816753819818),(1641,107212048482320),(1642,8264857502583775559738),(1643,123705729687702),(1644,1116976276981891161),(1645,299615645461932298936269348881),(1646,113262181089327),(1647,36574175471427282584936465),(1648,1008908581582118970),(1649,1139543212648366256),(1650,1013422626838913172),(1651,819734302320672815),(1652,8929066404873380249746),(1653,7158142932354115649670),(1654,8929066406522781909138),(1655,113259362074671),(1656,139104933011692),(1657,1139544862251368620),(1658,76473561182699992212930731),(1659,76473413397078220452782240),(1660,96768768680071),(1661,127005338452103),(1662,9298086833846011830353),(1663,8670987641421523443850),(1664,1058470170803527855),(1665,1058448728514551943),(1666,1139513522142937256),(1667,9003105606939358675090),(1668,96768768532615),(1669,129205167054897),(1670,9335115476167445512386),(1671,12987016787981905813536),(1672,16912728094),(1673,13577348635934797389872),(1674,111225640025577860217970735),(1675,8892141388778314014750),(1676,134705611301043),(1677,65289410570967669760229521),(1678,16241639454),(1679,136902151110825),(1680,12483543070),(1681,139104932954293),(1682,15704768542),(1683,139104597450987),(1684,72846193360509896266252482),(1685,1950155949793017888),(1686,123708951314577),(1687,1013428677374386335),(1688,106114617548970),(1689,9150422813659485626426),(1690,9150404799260976144438),(1691,1117015867252736089),(1692,7896134288640320413774),(1693,1914087023150120998),(1694,8929233021562488823895),(1697,1917111),(1698,76472675432724834878128272),(1699,132504104468526),(1700,8892199937224012447774),(1701,1085491219281461295),(1702,127004197142558),(1703,8634112172072002207878),(1704,102816485163155),(1705,1103511113872875695),(1706,13577943169909817737264),(1707,8006823787224095662220),(1708,564568667998247442534200713364),(1709,8892199938323725557814),(1710,918845935957803149),(1711,7121262966551994310710),(1712,68917073721255315042222240),(1713,65288783476248604570755208),(1714,12987016787981637378080),(1715,616555801939071663091001532552),(1716,716156463526002742),(1717,87421443252359),(1718,7896075758342134489233),(1719,15235178663),(1720,9150454355355390812312),(1721,87421711753363),(1722,13825949774),(1723,114912791191690),(1724,9298194954321929101383),(1726,7084252339176946802713),(1727,68917073730262514229903520),(1728,9298276032309361516649),(1729,1008911880251736097),(1730,76473450479738993033724076),(1731,106115221414045),(1732,8265069165717538734161),(1733,8412589094907057373352),(1734,1026926829993599151),(1735,1116991675178483832),(1736,1058472370632253579),(1737,1085496715766096047),(1738,711654513434615946),(1739,72845492303137862524829848),(1740,87421711687819),(1741,12550594707),(1742,1053945129088696492),(1743,1053939631262097546),(1744,58035339139943329654644769),(1745,139104395952301),(1746,1008911879848984609),(1747,124806650757288),(1748,8412557571359201657000),(1749,8929151952371149840465),(1751,914333540103209116),(1752,9150548930945954291766),(1753,13872496542763753201720),(1754,68915893003520062491336849),(1755,9298167937122211668057),(1756,1139547061408858292),(1757,66800826099905187521110152),(1758,188030850195478),(1759,9298240006267967250602),(1760,8855148803289835233310),(1761,58035339135439730027274273),(1762,138554169868318),(1763,13208413754460270772262),(1764,8486430102296889712670),(1765,1013416031379914905),(1766,4464580488031405129753),(1767,1089984369185931311),(1768,864770297587687455),(1769,8486430115490425069607),(1770,113262785183791),(1771,8264843986837359870045),(1772,1008905284121591904),(1773,702645114417979425),(1774,69521130744118721045905455),(1775,1008893188151312417),(1776,86871083008047),(1777,9150620988537844391975),(1778,1089957980906864687),(1779,1116979578671136815),(1780,1094476967924981783),(1781,11437373169657520111647),(1782,106114684543121),(1783,129205167055017),(1784,11806425149670160719904),(1785,87421510426759),(1786,26296534901072137126412313),(1787,19647258425742143007178777),(1788,11437247068317056942099),(1789,9298240006267967234218),(1790,15033172027),(1791,8855301948225745174700),(1792,594274090083935937877033230476),(1793,106114617442449),(1794,14362820694),(1795,1860004240370647062),(1796,11812552750),(1797,123708011438234),(1798,963857191340261423),(1799,963865988373282902),(1800,64683435023644910116978774),(1801,14362239062),(1802,747805852612901954708832616486),(1803,7895990152011029422129),(1804,129205167054887),(1805,123617129618052973334986786),(1806,102815008792721),(1807,7896048723000072126550),(1808,8265069192108837552161),(1809,14362320982),(1810,64684025391519459930357846),(1811,69823362077430136337154134),(1812,963883575726563345),(1813,963883579619328031),(1814,1067482318263410859),(1815,8892294512816187367510),(1816,1139539912234213546),(1817,64684172933940255078326358),(1818,11806704430571753766944),(1819,1013428677307007121),(1820,8412728714190879137937),(1821,963817603619627039),(1822,1053956123466481799),(1823,8634112168222034092202),(1824,1396207697397170198),(1825,7896075754493575372886),(1827,8966081495708430155833),(1828,11437733493362508881970),(1829,68917073730263064254103705),(1830,7896075756693806645334),(1831,1085473625216540847),(1832,97025631585535377879203872),(1833,936862534161727655),(1834,106689880549023540245159958),(1835,7674750854956036858001),(1836,963857741969039446),(1837,123705729720470),(1838,1013427024885424268),(1839,139102986641621),(1840,13577312604388260708369),(1841,8412728728487013326993),(1842,139104933011676),(1843,123708011618457),(1844,299615645461932311582263738393),(1845,963883575726694431),(1846,47153715432770366409023521),(1847,117581244339748101828427814),(1848,616563056637867653262143127709),(1850,14942159963120948469778),(1851,139104530170069),(1852,7896075759441511366684),(1853,1139543212648169648),(1854,55616380669045303061651592),(1855,1085491220019667089),(1856,586820152796741659992583954464),(1857,1013430876330533009),(1858,9003105606939358675099),(1860,139104060121269),(1861,97025631585535375731589137),(1862,864776896872423488),(1863,931043344219167655751412285492),(1864,614091105974093065720967069903),(1866,75264044999739153810210976),(1867,76472970819354333076275345),(1868,65288746582760457151651976),(1869,1085496716705276043),(1870,8117346603139205333137),(1871,138555110015096),(1872,68916594038347704447410317),(1873,16913465464),(1874,1982589),(1875,2064626),(1876,1135043453593067613),(1877,102815948292235),(1878,11677196305),(1879,102816082534539),(1880,9664700432),(1881,16912613392),(1882,102816082665617),(1883,9298276008673284546680),(1884,12483428368),(1885,138554170409056),(1886,8264843959342521901081),(1887,129205167022126),(1888,11812519982),(1889,95667176030239),(1890,11806208971389213605905),(1891,26296202859679909463449626),(1892,96218878656657),(1893,11677589535),(1894,108202661326189092844003375),(1895,65288746528713412862705809),(1896,1089957431285432411),(1897,1134986279256449055),(1898,8855473062466562695215),(1899,1117005965338992671),(1900,1067478468093370536),(1901,702640713217318928),(1902,927841589400092719),(1903,16912678936),(1904,68915671611059932532818076),(1905,864776900026572833),(1906,16241918016),(1908,76473265962755912398971036),(1909,76473450448206100000424093),(1910,138552827142230),(1911,16913186902),(1912,16617053857906804222961999335368351754),(1913,16617053857906804222962006482395324439),(1914,15705227350),(1915,133055269003350),(1916,67132504457827065467285634022837059613),(1917,74961702814824861019668632),(1918,4888645084745856537483413293563936),(1919,74054860457265503704383520),(1920,15705309280),(1921,8486367051903113371681),(1922,16242032718),(1923,15705047104),(1924,9150404794861318774800),(1925,106692167985821077882535953),(1926,792356585258722879859044245536),(1927,1080977170870698031),(1928,1031429878388105249),(1929,8412557572458780418214),(1930,9150269686874108518416),(1931,1134986277444886544),(1932,279803768724178326555694850080),(1933,123314123386407213708361757),(1934,1916995),(1935,15033909344),(1936,927827294809350172),(1937,131953878524016),(1938,4316911943906366947368),(1939,12886425664),(1940,5030631860934444735308793803636880),(1941,963870381855465495),(1942,16242098262),(1943,720655664368648273),(1945,9150548933144977547322),(1946,86871888846983),(1948,58034269170230913495998497),(1949,102264380407942),(1950,1134987379708313691),(1951,6863008500583537827867),(1952,7674750846159474008204),(1953,1597626),(1954,16912449595),(1955,299615645646426766219938103321),(1956,8264983604474263158880),(1957,702640713217089569),(1958,13577312604388730609711),(1959,93698650647388621143105574),(1960,113643491624268673533354039),(1961,15704965174),(1962,13208332681419566997542),(1963,133603213615258),(1965,9150512902143969075257),(1966,74960116241692341310070841),(1967,54408008319310178454085665),(1968,1876093),(1969,129205704016046),(1970,8744535901644524716168),(1971,138553498271835),(1972,626468692683038006252437831874),(1973,11437823592292419944470),(1974,34155991687204313848086545),(1976,76473708761182573486997698),(1977,1026919682966642856),(1978,6862891410292029530143),(1979,133052987965608),(1980,133056612188246),(1981,1139544862251368629),(1982,15705358438),(1983,1080963428250927248),(1984,1134993975838105617),(1985,1134993977180651599),(1986,9150666047630171045977),(1987,9297870667660967288857),(1988,138548129161247),(1989,1080950781652107311),(1990,864774697848676383),(1991,12483493912),(1992,1982650),(1993,711652310518341665),(1994,842274847291859101),(1995,16241590296),(1996,98967590600794),(1997,15436562534),(1998,15704719384),(1999,711654513232846881),(2000,106114483200145),(2001,8855473044873370263623),(2002,9150512885652569923662),(2003,9150422813660022513722),(2004,106114483216529),(2005,7895891089862395871265),(2006,102266662387880),(2007,9298122867041077305433),(2008,8634085138376321482785),(2009,9150593984536695742522),(2010,8855139800492855271457),(2011,102815747006621),(2012,127007485648977),(2013,702645114417717281),(2014,936857584748593199),(2016,118208171548817),(2017,8855504605810728960144),(2018,68917073689727917956006041),(2019,111225640025575111036100625),(2020,34155991763778151293124625),(2021,869290946692645017),(2022,8670987630975357534364),(2024,1116958684795871261),(2025,12987016787981636984849),(2026,7600743172038122463310),(2027,299615645461891771488432029721),(2028,864778000075071521),(2030,7896026206101379940491),(2031,7084387477404552478753),(2032,842260551761551505),(2033,932341339932147846),(2034,1013430876934234265),(2035,1013430876934512799),(2036,8855279415932480438384),(2037,8486344547104015343750),(2038,1121499123767738538),(2039,9335137998015013961932),(2040,711654512695713825),(2041,864777996384026657),(2042,8265069192107898028065),(2043,864770299802632225),(2045,711654509071835169),(2046,864778000343957537),(2047,34155991682700714220716049),(2048,7932973748439779303562),(2049,878307482668359705),(2051,1008911880251195425),(2052,1085466478122246234),(2053,96723215973969593341706272),(2054,1080977166776877137),(2055,1139543212648112304),(2056,864776896872398881),(2057,72846045642409129272344609),(2058,9298023790048297885727),(2059,10551947467966604615705),(2060,8486322008206566809616),(2061,8966144543353965183130),(2062,8633859946850014077069),(2063,132502896582791),(2064,614076596982460083579682824349),(2065,7158178969948368552070),(2066,1058467422225785007),(2067,8855473083357954695207),(2068,128658296324187),(2069,1013428676904345745),(2070,42041723991979902756879546046445920396),(2071,8633941003392942563361),(2072,1089984371199443058),(2073,9150593953745940783137),(2074,8264961087019841667105),(2075,5030413952051843145608768050888736),(2076,626472622282310626644432699544),(2077,76473524266697145997189292),(2078,1932092624492609558),(2079,8707705472689995358348),(2080,2515288693821484652492157908172844),(2081,8928872712701510950961),(2082,626431815611835206380871352352),(2083,68010194717940428792037521),(2086,8929093428119875035250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577069,get4 s2577069 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577069 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37da2a9c5dd0955 0x1443c045698312 0x17167ad88928aff 0x230a122c2451d91) (w 0x11442e84af38c86 0x34fe56180d696b7 0x20326a0c6131c8d 0x9e410785631786)) (q (w 0x1e42107c24d1c5e 0x64c44a88ed1cce 0x23213cc1990336 0x387c6a845638072) (w 0x30b43ef4bc393f2 0x3f844fc4d518f72 0x27e26bdcd6b1b32 0x1f7c59a8d6b124e))) (q (q (w 0x35ec3ef492791da 0x23b40d181910f22 0x28641378d56966b 0x2f6432c8a4308d6) (w 0xbcc4788eef0cae 0x22c40be8e050702 0x2ffa6abce05185a 0x23c445890470a52)) (q (w 0x1f7c0bf87b9151a 0x1e441c182f11aae 0x5f470283810672 0x1ee47ca87de8a53) (w 0x14a447681970316 0x5f41c083390f22 0xaac1c145299c0a 0x5f461e8529101a)))) (q (q (q (w 0x60c49387908a53 0x22547028195033a 0x30b470249278a52 0x355e49387b917ff) (w 0x1f7a6d6cdff0251 0x14a444a8d571c76 0x225449387b9166a 0x3842294c5291c0a)) (q (w 0x63c3ef817d1ae6 0x3eac3b5819b0f72 0x1f7c4e7852911da 0x5f44768fab031e) (w 0x273a493c5290ed6 0x390c7074b3582fa 0x2cd43ef818d112a 0x1f7a59ac5290ed6))) (q (q (w 0x2cd43dc8181139e 0x2cd6294876b02fa 0x61c3dc8bff0fbd 0x1dac59a87910326) (w 0xdea59ac9270a52 0x1f7a5ffc17d180e 0x64c0c387b91f6e 0xd0c19d87911ee6)) (q (w 0x3814294876b11e2 0x5f41c183810462 0x1a7465a89f8980f 0x355e7028b3502fa) (w 0x6043dc8e1f06bd 0x2c847b98d570fbe 0x2cd4294876b11e2 0xe041188bff1c0a))))) (q (q (q (q (w 0x301e603817d0706 0x1f7c0ba80bd0209 0x1e443dc81871c3e 0xe04603833904f2) (w 0x2cd4294876b02fa 0x27e205ecbff1c0a 0x306426b42799486 0x6346a844d7874e)) (q (w 0x2f470288950332 0x2f6294876b124e 0x14a601d80f513f9 0x1a7a493c4fb0a45) (w 0x23402c828107de 0x13d447e81671a8a 0x267c29189270846 0x4a425a8d5911da))) (q (q (w 0x7bc47588f11162 0x1c2c3658e1f0076 0x1f7c064816d0d16 0x225405e812b1cb2) (w 0x344a34fce0516b2 0x23dc47d88f30522 0x15f62c185850afa 0x1b242e487270571)) (q (w 0x1dac2be823907ce 0x23da2bec5a1112a 0x2d9c14084230b82 0x16842be8085010e) (w 0x387c01d88f11162 0x3bb22bec15716b2 0x23ac2be85838cb6 0x29c470f802f005a)))) (q (q (q (w 0x1f7c064816d0d1e 0x4540ac80bd0256 0x21c20d8e2a822b 0xeb42c1840b080a) (w 0x3040ab8159022a 0x23ac47888b10d3e 0x381470f802f0076 0x35a08ace590fbe)) (q (w 0x18e41b7440599f2 0xde417f825f05b6 0xc4c19f889506ea 0x1a2c50486cb022a) (w 0x23bc064816d0d1a 0x1f7c0a980bd1016 0x23ac095834f1cb2 0x4561108e0510b6))) (q (q (w 0x1dac47b8a3b1319 0x23b471c84d709be 0x23c445884b5124e 0x1c2c3658895017a) (w 0x1dac2208e288837 0x22c471c86f10a66 0x110672c87df11e2 0x138a2bec33f16b1)) (q (w 0x138e1eb8bcf1cbe 0x4822e4ce0d0809 0x38e404284e302ae 0x23c445880330b92) (w 0x381470f803b1cb2 0x4541a2822d0462 0x138a34fce2311fa 0x110411580330c5a)))))) (q (q (q (q (q (w 0x49c47888b10b92 0x1a7c08f81590cb2 0x396470f803b022a 0x11067028e2311fa) (w 0x110404383dd182d 0x3040ab81590cb6 0x23f434f811f024e 0x22c401d81151c46)) (q (w 0x4567028e1f11e2 0x2fc0ab8f651019 0x18c417983468883 0x16cc4ac808e868f) (w 0x2fc0ab880d04da 0x268a2d9c8f11162 0x138434688fb1476 0x47c064811902da))) (q (q (w 0x17bc24a83470b66 0x4ac05e88f11162 0x28ec4be4119896a 0x23c1f787150502) (w 0x11ac0ad85150a46 0x22c408c865909ea 0x387c01c80bd11e2 0x3bb425a889511da)) (q (w 0x45472c88eb0fbe 0x23c44588e391c0a 0x32422081208233 0x138609580bd02da) (w 0x11022d9ce1711ed 0xbcc71945c98072 0x19642e4812902ce 0x158c211852509ea)))) (q (q (q (w 0x172601c80bd0502 0xde418984410251 0x1c2c31c88fd0b92 0x464270868b0d96) (w 0x396447587df017a 0x381470f8039022a 0x23c44588e3911da 0x3cbc1304119912a)) (q (w 0x3cbc29244418192 0xc4c1bc86d113fe 0x23f427d8441024e 0x2f40ab81590cb6) (w 0x387c01c88eb0256 0x3244b4837889c3 0x138409481210626 0x387c01c812b017a))) (q (q (w 0x23f44ff892689c3 0xd1c1bc86570da2 0x12d444a80bd0626 0x23f40ad865a8b93) (w 0x1a2c211841b010e 0x2f4064816d133e 0x3964475812b0fbe 0x23b47028e1f0072)) (q (w 0x46447888b11c72 0x5642c1441b896a 0x13842e4841b023e 0x45472c88eb0fbe) (w 0x23b47028e1f0072 0x225447888b11c72 0x11742d944e18232 0x55c406808f207e))))) (q (q (q (q (w 0x23c445880c1017e 0x55e1408e1f0072 0x47c1a386571dd9 0x387c01c88eb0836) (w 0x225408c84e102ae 0x23f21a3ce05022a 0x9840ad84fb0cb6 0x158c0648423010a)) (q (w 0xa040ab83470242 0x2f444a811909c2 0x3964475812b0fbe 0x381470f8039022a) (w 0x23c44588e3911da 0x3e8464c880c8233 0x38e208ac1150232 0x45208cc8f11162))) (q (q (w 0xf9c75041578376 0x7a405c8c42868f 0x28ec5d388f30786 0x15402c83ef11f6) (w 0x10b427a808711aa 0x22c429385230846 0x23b40dd80bd11e2 0x15f444a803d0232)) (q (w 0x106e14d883b1c0a 0x1d451d844511a9 0x106c38a86d31386 0x6ec05e88f11162) (w 0x1f7c2be8895007a 0x33a220dc29b1076 0x2f44e18a3b0c0e 0x21a222c8951c0a)))) (q (q (q (w 0x27fc2938423068e 0x42401784450da2 0x4a409380c10172 0x8c411a883b0836) (w 0x2f447888b10536 0x7c408c88ed0376 0xd1e0ab857d007a 0xc4c09480b90889)) (q (w 0x106e44a80bd1386 0x83401981130471 0xeb40f483df07aa 0x7621efc0c10172) (w 0x11400f82e70bb6 0x267c4cc82ff0602 0xd14064837511f6 0xf7c09481210626))) (q (q (w 0x22bc458841b01ae 0xd3c42d80bd11e2 0x1c5436286d303e2 0x15f444a84231336) (w 0x3040b142e79c0a 0xb9c23583dd075a 0x234042805500b2 0x6ec47888b1068e)) (q (w 0x55c01e811911da 0x11ac0b142e78fbe 0x35a1a3c8f11162 0x4a411680751e26) (w 0x114406088d5068e 0x23dc380808d08ba 0x6ec47888b105ce 0x55c702803d03e2))))))) (q (q (q (q (q (q (w 0xb6c55442e78fbe 0xbfc180801f008a 0x149413087150d8a 0xdd412f816309ea) (w 0x19bc166426186f2 0x7c022809d027a 0x5b417f83010a4a 0x1b443458a2113fe)) (q (w 0x131421182610d96 0x32447d808d0992 0x48418983450462 0x22bc40588ef0252) (w 0x54c1a7885b017a 0x88408c88ed0376 0x38142be8895007a 0xb9c25a87df02ae))) (q (q (w 0xeb41ea8032813b 0x21402a805903d2 0x6ec0898231045a 0xce05c80c1007a) (w 0x21411c80591649 0x4f64dc8e6a8227 0xb4089829b1076 0x22c401981270212)) (q (w 0x1f7c01e81bb11e2 0x2e406082e7096a 0xbc1f34033813a 0x49c0f483ad0227) (w 0x8c411a805500b2 0x2e4019808d010e 0xb9c25a809d0182 0xf40dd88f11162)))) (q (q (q (w 0x406c7bc40339cb2 0xcc6118e0511e2 0x1660dd81151c0a 0x58405c8eab13f1) (w 0x6ec08a8e0500ae 0x148c49f808c813b 0x55e27a84b508d6 0x2fc0b080551785)) (q (w 0xcc0dd8115101a 0x203204ec09d1c0a 0x4540b08057151a 0x98670280330376) (w 0x2d6444a8a3b02ad 0x20346b382611ac6 0x58c0b0841100ae 0x23b405e88f11162))) (q (q (w 0x6ec08c81150066 0x21a08ac09d0072 0x2fc4068057027a 0x23c445881150182) (w 0x38140198d7b0fbe 0xe40dd80591076 0x126c0634033813a 0xe941ee8bec80b3)) (q (w 0x7c40fa82b4813b 0x4567ee8254818f 0x34c2062d01d0189 0x2c423c41198486) (w 0x4f6143832e8163 0x1da0abc1b50701 0x199c27e86811e32 0x11c3dc88eb00f2))))) (q (q (q (q (w 0x5e413a814303a6 0x354066899102f6 0xc6c51386cb0192 0x22bc40587911722) (w 0xdc40b4851b017a 0x35ac13c40d5850e 0x270a0b1ccbd035e 0x149438a86d31a82)) (q (w 0xdc405e84fd1dee 0x58c3b5843d11d6 0x80c06a8e590f72 0x356702883b10b6) (w 0x74e33c86c50575 0x2f429284fd1cf1 0x181c47d4261887a 0x29c431f8fc711f2))) (q (q (w 0x1daa130c2610e1e 0x2254475826102ae 0x23e206ac83b01aa 0x29b469b863f0c0e) (w 0x7040e387b915f6 0x55e3ef851b0702 0x385417e81e50589 0x270c36589911442)) (q (w 0xff47784261850e 0x13242628a2b0cea 0x28ec5d3856f158a 0x18fc47c860711f6) (w 0x1e4401987b9025e 0x55c44a8287027a 0x2f4457880b11de 0x1ac706885b0406)))) (q (q (q (w 0x23ac41d80d50fbe 0x3560e683808067 0x20ec06a8b951c19 0x55e0d98a1681ab) (w 0x19b435486b904c1 0x289c066863f0c86 0x23ac0ab87910636 0x18403188d51dde)) (q (w 0x202c3b58e0d00d2 0x23c405e88af1162 0x33644a8287069e 0x5e43c880c9144d) (w 0x98605e81b702c6 0x137c47d8a3b174d 0x113c0e48535096a 0x1d409e88d50f22))) (q (q (w 0xa1c06682610fbe 0xcc47680d5112a 0x216c10180bd1c0a 0x183c79640339076) (w 0xce01980cd91e6 0xbf206ac43d0a49 0x33410182751512 0x28844c8828710b6)) (q (w 0xcc18989c30d96 0x33670280bd1076 0x2864130c4dd1719 0x70453c42799cc6) (w 0x2a345f587b91696 0x23c4095812f06be 0x291c0e38c3c8577 0x1ee40e080c4859b)))))) (q (q (q (q (q (w 0xaec1af8a8d1882 0x80c515812b025e 0x216c05e860f11e6 0xb3457d83131076) (w 0xcc32480cd112a 0x383477b81691c0a 0x31647581691076 0x27e215dc2491ef1)) (q (w 0x6c434e8a43139e 0x1f7c70280cd112a 0x336c3b542cd818a 0x2f40dc81b511da) (w 0x5242c88d0685cf 0xbcc54686591ef6 0x2c841758e8919a2 0x16ec30788f305ce))) (q (q (w 0x23ec3c88e050626 0x1f7c16680331e5a 0x3160668895018a 0x9941368cf115f1) (w 0x33c415d8af8859b 0xd0419d880d1c0a 0xaec1348fec8577 0x3141a0833b101a)) (q (w 0xcc70280cd112a 0xb6c33540339dde 0x18943a586d306ea 0x316147828b0e9a) (w 0x258c538858d0ab5 0x3141bc86cb0d9e 0x26430388fb0ade 0x23e405e880b11de)))) (q (q (q (w 0x344a066c8f311ea 0x29c4062855b156e 0x1b2c367856f12c6 0x3341268e351532) (w 0x23cc17e83010132 0x23bc40580bd069e 0x3361268e34818b 0x31451086cb1dea)) (q (w 0x23e43078d41017a 0x2254702803310b6 0x2f2c2e040c59c26 0xd6a145c43d01aa) (w 0x40ec2dc82bb8bd2 0x3bd408c824d0b76 0xb9e70280c50066 0x16e41a3c5670e4d))) (q (q (w 0x2ac408c824d0b76 0xb9c12681190b72 0x38142dd80331dea 0x389c13f43d5818a) (w 0xd1c2cf43dd8296 0x55462583dd1b5e 0x9341ad8e4d1846 0xc4233841e868f)) (q (w 0x1e040dc827f17fa 0x2ad42cf89f91b5e 0x55481283471562 0x393414f83d516a2) (w 0xd6c625827b0e5e 0x3bd412682e71846 0x381401985bb018a 0xb9e2d08656818b))))) (q (q (q (q (w 0x7f470287270065 0x195a019cef5018a 0x93455e40c59646 0xf567448db8868f) (w 0x3de21eec3ef0c65 0xcc47b8e05068e 0x10460df84d687bf 0x3121efc3df1059)) (q (w 0x83c126882d0b4a 0x38141ef85431562 0x261a107c03311ee 0x17442e682810ada) (w 0x16943048db887bf 0x106e2a18ab103e2 0x2092222c6010cad 0x3a246688a8d0b4a))) (q (q (w 0x8dc6718ef489af 0x23dc40682ad06fe 0x183c53444e18066 0x3cb40f785b1054e) (w 0x15f601988f7106e 0x9545a9853f1991 0x195c32c804f0b4a 0xb2c2fc835b06ba)) (q (w 0x22c441b857d09c2 0x3814796803311ee 0xb2c6648b5284ab 0x92c71244e18a7e) (w 0x13844068e2f04f6 0x196432b853f0b4a 0x93477a44e19162 0x13842fc8e2f04f6)))) (q (q (q (w 0xcc47b8e051e5a 0x2ae2270cf2d0c0e 0x2c343b588ed1406 0xf7c27a842308ba) (w 0x23c405e88b10cb6 0x15f62d28ef48a7f 0x17dc47d8a3b0a7e 0x23dc42d85ef0bea)) (q (w 0x95444a8f2d0066 0x195a270c4e11076 0x138401988f70afa 0x23ec51d853e89c3) (w 0x33c42f785f71076 0x13842d88b8713ca 0x3cb401988f710b6 0xce12a88951c0a))) (q (q (w 0x3bba058c48d0161 0x14e466340338066 0x18f443542558d96 0xc640eb86a489c3) (w 0x80c1bc89bf1c2a 0x12dc25d86de8a7f 0x21b455d8864896f 0x1b2c3a08a908977)) (q (w 0x2f6c31c85f28afb 0x1bcc252847f0bb2 0xb462a45838e7a 0x3dca2c6c72712be) (w 0x16ce1c183810462 0x164c5cc86c91a11 0xecc42c841f0842 0x148c3858a330952)))))))) (q (q (q (q (q (q (q (w 0x219432b865909ea 0x16cc0be860f0bc6 0xd7c06488630596 0x382c42f84bf005e) (w 0xd74800803318aa 0x16e66b4878510ae 0x7d408a8e4f0fe9 0x16342d28f7e822b)) (q (w 0x31441bf8657022a 0x16e48008ced05aa 0xd74055835f10ae 0x1084624882e822b) (w 0x12c408a80530496 0x1d7c1af835d0156 0x2ae65081b1036a 0x40407e8c570ff1))) (q (q (w 0x13843078d4e81fb 0x315c2c6886701fa 0x3f642b8c3502f6 0x3d4a08ac4bf0a4d) (w 0x30fc0bd88570b1a 0x93461f44e1800a 0xb413f80051862 0x119c20e45b9805e)) (q (w 0x164c2d2895d0b93 0xd9c437865b0b56 0x217c4298785159a 0x5540d581a9034e) (w 0x1442e814f035a 0x5e40be84e1000e 0x9f4140827f0b72 0x36fa1b3c72710a2)))) (q (q (q (w 0x2c8c6b785170cb2 0xa84655835b14ee 0x6d40a7824d1586 0x1443181ab0372) (w 0x29dc63545d9800e 0xd6c43585810bc6 0x218c31c863f10de 0x13840a1824d10ba)) (q (w 0xc420f8ac30106 0x16062dc817906ce 0x1a8c39782bb165d 0x14ac22682bd03ea) (w 0x93456180830b02 0x10841f985d9041a 0x5e41b38031083e 0x3d4c61f84e10b72))) (q (q (w 0xaec07e8c3e8577 0x12a42f783da81fb 0x21b46d8884d185e 0xaee019878510ae) (w 0x30d40bd858d1085 0x3442b885d187e 0x30fc61a8c5686cf 0x13841b3c3670ff2)) (q (w 0xf6c5d5836687b7 0x1386561884287b7 0x210c67f8d6f06b5 0x217400284e104ee) (w 0x9dc393884284ef 0x3f41b383db10ba 0x9dc6168c3e84ef 0xd9e31f885c84ef))))) (q (q (q (q (w 0xaea1edc84502e9 0x5ec06480ab015a 0xb441268177197a 0x18443038149181e) (w 0x21ac30788650766 0xd9c54d80fd10b2 0x13941d1805c8157 0xa401685890112)) (q (w 0x9f42e987f9041a 0x3ad461082a30496 0x10bc216875f10d2 0x217c07e88590846) (w 0x21ac303860f04ee 0x33fa055c0ab06ce 0x13f443380230a72 0x50c5b487ad07da))) (q (q (w 0x21840bc817b02fa 0x21b442f87f710aa 0x9dc3088607147a 0x21ac30788650766) (w 0xd9c54d80fd10b2 0x1eb2011c85d0156 0x2d5c27e817d16be 0x294c01142bb8bc2)) (q (w 0x217c42e82bb0192 0x9dc3088607147a 0x21ac30788650766 0xd9c54d80fd10b2) (w 0x1b9a011cc3f0156 0x26c252839908da 0x191c3228a5b1466 0x2ae1d985270e16)))) (q (q (q (w 0x6412f82e51525 0xde4049810f044e 0x169452a40198222 0x107c1eb8c0881fb) (w 0x20c45f84277883a 0x641ba42bb8b5a 0xb464b483748033 0x1f82172cffb112d)) (q (w 0xd9e3f984a91e56 0xe66445831d10e1 0xfb626e8c091835 0x38da236c6470f5d) (w 0x221a1f6cd2d07da 0x270a09dc9090276 0x21ac452894d063a 0x13967c6889889c3))) (q (q (w 0x29a22c0c95f01ad 0x9d22c4c1ef0b62 0x133454a458d850e 0x80c3858b370a46) (w 0x3440b68a2b0d16 0x1d5419087788b73 0x89e11380368bb3 0x18961c18cf71efd)) (q (w 0xf5457c82311db1 0x18b61c183810c4a 0x151432b859106b5 0x151630785df0bd2) (w 0x9231ecbc7022d 0x14ec1338939190e 0x291434d8699097a 0xf3c49488c9098a)))))) (q (q (q (q (q (w 0x964a6842d0866 0x2fba133c5a70e61 0x24ac4658a190ae6 0xa9c1568ca8879f) (w 0x8c41798ca88ae7 0x346a2d3c3830702 0x2c7423046458376 0x39ec11a89ec8cdb)) (q (w 0x1a660d68b2a8d03 0x6ac6c38a8d0b65 0x21720d5c14306be 0x33643698b910c1a) (w 0x17040d387371f2e 0x3fdc21e880302ee 0x35c2d0876d1212 0x6ac77285a515ea))) (q (q (w 0x50c4838c230aa2 0x222441e86e28d37 0x200c0d38d3d11f2 0x12c3bb894702ee) (w 0x81457a869b0c7e 0x146c4838c230b4a 0x15440d58ee50b42 0x3142102cf910286)) (q (w 0x1c675469b8c1a 0x81417786030d36 0x180e7c8814306ba 0x2c00a8ed11169) (w 0x1a6c30186568d37 0x846284205840a 0x1d478246038cae 0x34c0688a9a8d37)))) (q (q (q (w 0x15e455e469f8c7e 0x232c50c8509157e 0x2a1c17e45799256 0x1aa67c889390406) (w 0x1aa41e18c4b0dc5 0xeec49c43c39f22 0x1bf41e143bb937e 0xe9422383bb0476)) (q (w 0x21ac483892b1196 0x28844c8831b15a6 0x251c4358b910d96 0x232c1d2892b157e) (w 0x9aa1ddcea7120e 0x2340bb80870296 0x40ac0db8c2d07ca 0xe8c03a8dcf0fda))) (q (q (w 0x18fc135cf051f22 0x1aa63258aa68787 0x241c1e18a190a5e 0x18fc75388cb1256) (w 0x170420f8daa8787 0xa441bc86cf14e2 0x2eb43f68b830eee 0x196c56387c70b42)) (q (w 0x242c465892b0196 0x23e41eb83a50096 0x241c1718947090e 0x13747cb83271d4e) (w 0xf0a35cc4db129a 0x3f5c49c86170776 0xf8c25a804b1216 0x13747cb84db129a))))) (q (q (q (q (w 0x3a9c48382e3128e 0x2cc05b84d08787 0x36417f810f05be 0x1fb420f830f10d6) (w 0x26043418bad0c4e 0x1b2c366868b1442 0x1f1c1e1884b019a 0x23e419386b90a22)) (q (w 0xf5c243894d1f2e 0x3a9425a84db09ba 0x242c7c8834f120e 0x1342059c04b1d4e) (w 0x129c16f80970912 0x2a2c06c82ff021e 0x15b455f89470ade 0x3a9c75286290c4e))) (q (q (w 0x24ac7c8834f120e 0x342c68940b79196 0xd1c2cc89470b42 0x130c1078a8b0652) (w 0x3e44126804b016e 0x2de4358ea7120e 0x2a6406c8e190601 0x26043418a71016e)) (q (w 0x1b343678a211466 0x21ac18d80cd0d96 0x241c7c883a50096 0x321c14089e2816f) (w 0xf244a385a114a2 0xd1c2cc84c3064e 0x1d1454d894d1972 0x2dc17c86170c1a)))) (q (q (q (w 0x3a9c4838f91049a 0x373c62b884a816f 0x3e442cd83f700a2 0x6cc051420f920e) (w 0x19c0f880410fda 0x241c7c88ac3057a 0xe8c49586f1074a 0xc4c81887771196)) (q (w 0x170439b86d306f2 0x3b9410785a10b5a 0x14441d1804b120e 0x9844a38dab1e0a) (w 0x6fc299420f9d4e 0x2cc354430f8a22 0x232c49589071d4e 0x3a9c1358a188653))) (q (q (w 0x2532135c92b1196 0xd1e193886b0c1a 0xf0e02589c31722 0x25341f1c4c31fad) (w 0x185c3068a9b1272 0x39ea243c04b05f2 0x136e2bc8681108e 0x251c2438c030775)) (q (w 0x9cc02581b709b6 0x14bc50c8535120e 0x232c7538ee50652 0x121c1dd44db9256) (w 0x9e420f8f9707b2 0x19403a87771e0a 0x232c50c89470096 0x3a9c194852f1256))))))) (q (q (q (q (q (q (w 0x3e5c26d826a8777 0x28641dd87ed13e6 0x232c49583290a5e 0x1d9a1ddcee51d4e) (w 0x232c495850908aa 0x1fb226dc3bb1d4e 0x115403a864b17b2 0x232c4958f051b9e)) (q (w 0x2c4479646a99d4e 0x253464385ef0c2a 0x17042d087110caa 0xc6c4c08a710cea) (w 0xf0c43586cd0d9e 0x12c0d98f97090e 0x192c50a842315a6 0x3a9c49588cb088e))) (q (q (w 0x192e0328d1c890f 0x1aa42278777090e 0x3b944a383bb09b6 0x113422f8dce8777) (w 0x28645e983ce890f 0x169424383290a5e 0x24ac4838ee50776 0x2f4a194cea71196)) (q (w 0x142450c83cf161a 0x232c4958be70b4a 0x135465c85a68777 0x232c4958d2f0372) (w 0x73461e85a6879f 0x196c28683cf1bca 0xf3e75389070cae 0x28641eb841f04d5)))) (q (q (q (w 0x24ac0e685330a6a 0x9ae75383291196 0xe041128bc50c59 0xf5e465892b0706) (w 0x16b41eb81b90c95 0xca41dd826b0eee 0x3e44753890704e6 0xf52135c329079e)) (q (w 0xe042d38497059a 0x195c32d852b0706 0x9ac7538f910652 0x11546338382879f) (w 0x37921ebc5090a56 0x19642d381cd0372 0x9ac1e785ad07ae 0x241c13983290776))) (q (q (w 0x9ae75388cb1256 0x5345588567162d 0x18940e281b91f9a 0x312c150829f195e) (w 0x24ac1af835b1586 0xaf2194c24d1196 0x1c9c56f8d6f199a 0xd6c7538329049a)) (q (w 0x212c483824d1586 0x196a1ddcf9104d6 0x2ac21e7c5a50af2 0x70c7e687270ace) (w 0x9341e783bb036e 0x241c7c8826b1096 0xc6c1a343bb9d4e 0x3e446f78906868f))))) (q (q (q (q (w 0x121e5a8835a879f 0x93435183cf1eee 0x241c135884b09b7 0x2ca297cf911d4e) (w 0x212c1948ee508d6 0x28647c8890704d6 0x24ac4658ea70a5e 0x116c821820e8167)) (q (w 0x2dc29a8a150f42 0x28642bc89470166 0xca477283bb0a5e 0x3e44135884b049a) (w 0x3a9c465892b120e 0xc7459c89de8167 0x3a9c26d8f90816f 0x121c753420f920e))) (q (q (w 0x3f1c104426b9f22 0x29c41bb8ab9051a 0x35438a870f0da6 0x264410287c709fa) (w 0x1ddc0d2843d0c42 0x8263f689291046 0x9ac11d825105d2 0x2f9c37c8947129a)) (q (w 0x241c7538f9105ae 0x2b4c059891b1216 0x9ae3f6820f01ae 0x83c05982e91235) (w 0x148c33884b6851b 0x27fc1ff836906d6 0x80c3588991048e 0x183454b886b137e)))) (q (q (q (w 0x18243e3893909fa 0x208c753804b040a 0x246c48589291192 0x83c06b8ad30166) (w 0x170482085248653 0x1b442ba8a7113fe 0xc8c4e186750d9e 0x8240d2843d03ca)) (q (w 0xca44a6828d0eee 0x23242c58ea71d4a 0x2b4c059891b1216 0x8ec3f6820f01ae) (w 0x9ac5a5822104a2 0x24ac4838f910492 0x8245f389468413 0x3a9a104c9071d4e))) (q (q (w 0x3a9a194c90717ce 0x183414643bb9aaa 0x1cbc1dd843d0eee 0x2cc48d870f14e2) (w 0x1fb410780d715a6 0xca44a382091f22 0x6bc69e426b84d6 0x17454b85231c02)) (q (w 0x8143e386a309fa 0x1ddc37e8e31051a 0x108c216843d1e0a 0x246c48589071d4e) (w 0x1fb410783710166 0x9ac19489470412 0x13f40ce826b0a4a 0x1fb41048fb70f8e)))))) (q (q (q (q (q (w 0x2cc48d890b1f22 0x9ae2e089468413 0x5342cd8e9b0b42 0x3e441af8c4b1b5e) (w 0x1694135428d920e 0x29c4146426b8b42 0x1494032870f0eee 0x1a6c0a9816915a6)) (q (w 0x242c10780d709fa 0x2cc48d82090322 0x3cd458986e2851b 0xa34211835f1896) (w 0x35c7c881530d36 0xa361048169041e 0x128420f83c111f1 0x1a2c381816d09e6))) (q (q (w 0x49a1ddc41d07d2 0x23e469e84878376 0x1ddc1e0802f0056 0xde41898065083e) (w 0x1f1c56983bb0d96 0x246c48581910d36 0xac24343bb8166 0x1a7c20f87770f42)) (q (w 0x5b403283130192 0x1c5436989bd06f2 0x4ac37183bb0a46 0x3e44569835f1896) (w 0x246c48581910d36 0x108c3e387390166 0x82410780d70196 0x3a9a1ddc28d0f8e)))) (q (q (q (w 0x196c135c90704d6 0x14943878a710783 0x83c06b8ad30776 0x2cc48d82090322) (w 0x2fc7bb43bb9d4e 0x6ec0938123007a 0x149c064810d0f42 0x32c189877702da)) (q (w 0x411403289bd13fe 0x9ac4a387370e6a 0x241c351865b0b4a 0x64410780d715a6) (w 0x1f1c059891b0412 0xf9a086cea7051a 0x1b8c2c2803f077a 0x2e430283ad1952))) (q (q (w 0x232c49580c1017e 0x158c03e8dac87cf 0xf9c62181670dc6 0x1ac5fd407d8376) (w 0x1b3434586830126 0x3e5c1a383c30d96 0x3c143bb8a4500fa 0x10f421b87390196)) (q (w 0x16ac2d2894700ea 0x241c351865b0cb2 0xdc449488c91046 0x8240c8820f01ae) (w 0x3e4475380b31236 0x13dc086851d0846 0x246c48584ed09f2 0xeec14687c70166))))) (q (q (q (q (w 0x3a9c716865a80fb 0x3c14211890700fa 0x2cc48d8947085a 0x1cdc1e040cb8652) (w 0x83c06b8ad31d4e 0x3d407c410d8196 0x25342708ecf097a 0x17f424e85271952)) (q (w 0x5744dc89ff0c02 0xf0c20e87350f42 0x19642d5859304d6 0x1d43bb8f050cb6) (w 0x32c08686d300ca 0x9441248329128e 0x2b4c104819100fa 0x3e441b8820f01ae))) (q (q (w 0x232c49589071d4e 0x131a03ec0b31236 0x3e5c3bb816d00be 0x6ac0de81c11a3a) (w 0x13b427c84fd0f8e 0x1cd44ff85250a4e 0x24a4464882304d6 0x2cc48d890b1256)) (q (w 0x19642d3817d0cb6 0x241c03e8ee50d46 0x2a6a02fcf911d4e 0x34747cb80d3202e) (w 0x7040da81c70f8e 0x242c02f843d0eee 0x2f9c4a380b31236 0x1a8c32c85a702fa)))) (q (q (q (w 0x3a9c483807d1dca 0x23e4305802480bf 0x3e5c27e80d30a46 0x6d40e387c71a3a) (w 0x170421e87770382 0x1a2c57e8a710e16 0x162c02f868d0d1e 0x1684059891b1216)) (q (w 0x5f45f389470cb6 0x3b9435186590b4e 0x17e753890700fa 0x10f43e381c10eed) (w 0x133465f899909fa 0x3e5c6548d1f129a 0xdfc189904d05e6 0x169c0be805f0502))) (q (q (w 0x196435189470bde 0x3a9c03e8ee517ce 0x2cc48d890b120e 0x4bc2dc886a80bf) (w 0x35c7cb87c70042 0xc4c82681c11a3a 0xdfc1c18ded1586 0x17c27a890b1f22)) (q (w 0x251c21e8777009a 0x246c75384231cf6 0x212a03ec9070166 0x1f47728ad31586) (w 0x32e14089071f22 0x37b454580d31a39 0x251c14489970eee 0x347c11b894d19c6))))))))) (q (q (q (q (q (q (q (w 0x3e5c18980cb1216 0x8457c8249209a 0x3b941bf80b31236 0x241c56180d715a6) (w 0x3e67c882811d4e 0x1ddc80b8ded0fd9 0x251c0aa82890f8e 0xe0c1bf84d7151a)) (q (w 0x3e4654410d8502 0x9248268f97021a 0xdfc010886b15f2 0x2b0c06b8ad31dca) (w 0x32c2928715137a 0x241c7538f910502 0x13d4059891b1216 0x29c413540cb80be))) (q (q (w 0x14946dc80f98e1e 0x246c753807d1a3e 0x32c02f84f50166 0x3e4292410d83e2) (w 0x17c27a80b31236 0x3c144ad80f98196 0x16942c9894716ea 0x246c4838ea70b42)) (q (w 0x35c02f84f50166 0x145c6868ba082bb 0x3e4434d83b917fa 0x2cc465892b120e) (w 0x3a9c32b849901ae 0x1cfc5c9416780be 0x241c753820517fa 0x17c059891b1256)))) (q (q (q (w 0x165c3048ab0837b 0x59c3f681bd0f02 0x3e446dc890704a2 0x57432b849903e2) (w 0x3b940dec05f1d4e 0x241c7c88ac3021a 0x185c64385c2821b 0x394438784e114e2)) (q (w 0x2cc48d8ea70a4a 0xdc4065805f09ea 0x59c17487ec8383 0x246c0e0843d0eee) (w 0x7060ae80d70166 0x348c0e088e5128d 0x3a9c56188cb02ba 0x3e44124810d1696))) (q (q (w 0x3a220aec92b120e 0x3b941bf807d01f2 0x3a9c0868b4b02ba 0x241c7c882491256) (w 0x43639f859880fb 0x5767c8860d0e5d 0x258c4ff80250a45 0x222012c6cb0da2)) (q (w 0xd7c01e814d02b6 0x941e187a11896 0x3c1437e815d05d2 0x32a421e842d0eee) (w 0x108c73d804d128e 0x13d4059891b0b16 0x241c02f8ac301ae 0x13603e8f911d4e))))) (q (q (q (q (w 0x170c131822906dd 0x54c80789470b82 0xde428b83ad05c2 0x29c4201849906ee) (w 0x1c3c2cd86570da6 0x13429280f90e2a 0xd3c4838ea71d4a 0x24ac49488231f22)) (q (w 0x13d4059891b1196 0x13603e80cb00be 0x3a9c03e80f90189 0x7c41e440899f22) (w 0x96c29f41c183ea 0x26443048939137e 0x168432983ef0802 0xf0c06284e10f42))) (q (q (w 0x24a42c5834f06ee 0x35c06588cb1256 0x2b0c0e0886b05ae 0x3c147188f9100be) (w 0xdc40268089085a 0x241c75380b31236 0x2be4319420580fa 0x9c42d085bf0ada)) (q (w 0x29c44ff85ff1a46 0x81436786d1004a 0x246c483858b0112 0x32c02f84f50166) (w 0x3a9c03e804d0382 0x403c315404d9f22 0x1344a380899cf6 0x13649589071d4e)))) (q (q (q (w 0x3b941bf802115f1 0x2b0c06b807d009a 0x2cc48d89071f22 0x6d46d7841c809b) (w 0x10f421687771e0a 0x3e40aa89470846 0x2be406283810b4a 0x2cc48d89070e5e)) (q (w 0x3b94753835f00be 0x32b4425407d9f22 0x312c03e802114d6 0x3b9402680b31236) (w 0x182449c407d9f22 0x1c546dc8679137e 0x1ddc21e80d501f2 0x15cc5a589470556))) (q (q (w 0x32c02f84f51256 0x92411d8ea7009a 0x93406b802110d6 0x246c7c8890700fa) (w 0x32fa0e0cee50166 0x8167cb8321099a 0x17bc2d3894d038e 0x17c27a86571a46)) (q (w 0x8443582491d4e 0x241c03e824d01ae 0x3b94059891b1f22 0x107478242098382) (w 0x164c07c8423085a 0x246c2dd82b70412 0x934124804d0166 0x7c47c8890700fa)))))) (q (q (q (q (q (w 0x6c410242098382 0x25341c087ed0bde 0x20dc26b81670cae 0x70410489470b4a) (w 0x92406b802110d6 0x3e44772807d049a 0x2cc48d89071d4e 0x1e8203ec05f09ea)) (q (w 0x52419381df1ad6 0x11741ae894d07be 0x17bc24c82ef0bfe 0x6f432b82b31696) (w 0x13402f88cb1256 0x3a9c2d2807d06e2 0x1fb47c8890704a2 0x3a9c48385a502ce))) (q (q (w 0x31420d8da682cf 0x16947c88167157a 0x18f20b3cea7120e 0x594410877700d2) (w 0x241c75381670552 0x13402f88cb1256 0x59606b807d06e2 0x92465c85ad0219)) (q (w 0x4364838ea71f22 0xad40de80c702b9 0x1341b88165021a 0x9433b415d80fa) (w 0x6ec29440258da2 0x185c17480eb1e6a 0x6f43d0835f14ca 0x941bc84e1064e)))) (q (q (q (w 0x43415a815d129a 0x5944a380c70572 0x241c2c58f9101ae 0x17c27a80b31236) (w 0x1f41b8804d0196 0x1c9c1e48e52804b 0x3147bb405f8536 0x3a9c2d2829d052e)) (q (w 0x1f67c88907049a 0x1d3c5588cfb0dc5 0x3c12065c24d0b32 0x10f4216877700be) (w 0x32c2d680f90846 0x308c625807d128e 0x3a9c7c88025049a 0x134059891b120e))) (q (q (w 0x3edc3dd40258096 0x12e0c681990fc2 0x23fa026cd6b15e1 0x1347f9805f84f2) (w 0x3a9c1b8804b0eda 0x9431f88b51206 0x5f47c88907049a 0xe041998af88097)) (q (w 0x9340be804b1dca 0x352025cf91120e 0x13d42d088ff17ea 0x1db45a880c51cce) (w 0x2424140829f195e 0xd6c52b8ac31896 0x13612688b51206 0xdbc24c81530a2d))))) (q (q (q (q (w 0x168413182290cae 0x1c3c53885c10b86 0xd3c27a902501aa 0x2ce170843d0a36) (w 0x32e3518def0579 0x394482283770166 0x203c4808ea5087a 0x3a9c025804d1dca)) (q (w 0x2b0c03e89090502 0x9431f8f91120e 0x32c56140b380f2 0x314430686048197) (w 0x934625835b1646 0x1cbc186812481d7 0xaf40f88cc50466 0x299c07586570b5a))) (q (q (w 0x144428685090de2 0x1e405988ff0196 0x3a9c025804d1206 0x2b0c03e824d06b6) (w 0x9431f88b5120e 0xfc094404d9f22 0x1f60e48a190de2 0x56c08f84411a39)) (q (w 0x2ff401f8fb70376 0x23fc27a812b1f22 0x3f32059c0250c7e 0x6bc39380cb9ade) (w 0xeb42498bcf0252 0x3344176807d0166 0x4094481804b1846 0xa6c14a8f7716a2)))) (q (q (q (w 0x22d4561804d0eda 0xd6c75380250c7e 0x3ae7c88907049a 0x293c10e86150211) (w 0x20401c87270246 0x2cc1d6849301d6 0x3344176902500fa 0xa547bb8da916a2)) (q (w 0x312c026876d0536 0x240c5618c2306b6 0x18fc025824d116a 0x3e447538907004a) (w 0x3e4468589068097 0x8545588ccc809b 0x6541bc407d9b52 0x28847db86cb0f76))) (q (q (w 0xc6c19782fd0fc2 0x1c9c0fe807d10ba 0x3a9c1e7835b057e 0x934012863f1206) (w 0x12c7cb8f91120e 0x18cc66c407d809a 0x2ff42c388030926 0x6e410b88ff18d6)) (q (w 0x5540be8909149e 0xa7c3b682990196 0x2d440aa8b2319a2 0x16841508cf706be) (w 0x240c6258caf018a 0x93445a8ac306b6 0x13403e8ee504fe 0x3a9c7c8824d0096))))))) (q (q (q (q (q (q (w 0x12e012863f120e 0x842d28f7f05a9 0x291c5ac404d8c06 0x3e441848af880fb) (w 0x2ce67189088103 0x5f40c4811f1f2d 0x48c1f28afe8197 0x285c47f40eb823e)) (q (w 0x23fc61687ba81f3 0x2422086cc61032a 0x56e211843d0d02 0x24320aecc7f02f5) (w 0x94465a41658c12 0x24242d0880282cf 0x3a9c3a28abd0b32 0xa1466b88ff02fa))) (q (q (w 0x31fc0bc81b11dca 0x20446b5876d01ae 0x12c65e890702ce 0x6f67c880250c7e) (w 0x243425e861911d5 0x335c47f81bd0c1a 0x3e44483816718fe 0x2fda0dec0250c7e)) (q (w 0x2d4406284f50b42 0x31446938909087a 0x3a9c1ad81bd05aa 0xa1466b88ff02fa) (w 0x31fc0bc81b11dca 0x20446b5876d01ae 0x3e4465e890702ce 0x6f6012863f0096)))) (q (q (q (w 0x243425984bd11d5 0x18042ff802b08f6 0xae25a82f7024a 0xac17a80c318d5) (w 0x16432c402b91fe 0x3ddc01d812505ea 0x9431f8ea70056 0x3a2c484402b896a)) (q (w 0x279c1ea8a7d0b4a 0x18fc4818ea70626 0x12c06b8285004a 0xee4838f910492) (w 0x149c6778fb91209 0x1b444c889ff137e 0x10e478d40c38d96 0x1ac44ff85230a4e))) (q (q (w 0x19c430489050a7e 0x3b1418a836b121a 0x30c1bc83771572 0x203c45989010b16) (w 0xaa0e0c76d050a 0x1eec1a781c10076 0x335c47f817d0286 0x31fc0bc81b11dca)) (q (w 0x20446b5876d01ae 0xd64124823b197a 0x241c0b3815d037a 0x9431f804b1f22) (w 0xcdc1968f988077 0x149c4e08f048383 0x9d435889ff00d2 0x7f4108821b0056))))) (q (q (q (q (w 0x21740e083110c2e 0x8ec12483590076 0x23fc7728285037a 0x335c3b6817d0362) (w 0x31fc0a18d6b02f2 0x18fc65e815d1022 0x59c02580d7004a 0x35da015cf91120e)) (q (w 0x3dc42cb8ba90892 0x130c7eb89090b4a 0x24347728195064e 0x18341bd87bb11d6) (w 0x3a9c6d48b850c32 0xac7cb804b01ae 0x59c30b89051562 0x3e444838249116a))) (q (q (w 0xee012863f1206 0xd741888211149d 0x5741ac817a82bb 0x18fc45a80fb0076) (w 0x3e444838167004a 0x5f47a38ee48077 0xdec48689090b42 0x183455e859902f2)) (q (w 0x35c30b8ab1120a 0x3fc0158f970096 0x3a9c01d8c4b1022 0x241c0b380250c7e) (w 0x31dc5c8403b9f22 0x3ee1b8810d0636 0xdfc1c081b5056d 0x23ac30a890481ff)))) (q (q (q (w 0x2b5c07d80d90406 0x242407f8ee5021a 0x31440f881f51a4e 0xd6c625872f057e) (w 0x12c06b89071d4e 0x21740158f971f22 0x3ee012863f0076 0x349a026c04d06b9)) (q (w 0x36e20aecbe71dfe 0x24247bf88030b42 0x23fc140876d02ba 0x3a9c4f5837f036a) (w 0xc840be804b120e 0x21740158f97121a 0x576012863f0076 0x6f62ed85dd15a1))) (q (q (w 0x2884102caeb1a4d 0x6f456b82ff1212 0x364261815d1dca 0x243430a832111d6) (w 0x3a9c0bc860902fa 0x3e5c02580d7120e 0x18fc01d885d0056 0x1aac2c6415d804a)) (q (w 0x2acc5c942099722 0x349c2cb84990f02 0x83e0b385a50cb6 0x27ac32b8ac10cb5) (w 0x5f40a182091dca 0x3a9c0bc83f302f6 0x3e4402580d7120e 0xec42e802b1f2e)))))) (q (q (q (q (q (w 0x3ec11d80250c7e 0x8443c0865a8423 0x3e4448381671d4e 0x217402580d70406) (w 0x165c012863f0076 0x241c481820f1212 0x9431f8f911d4e 0x8560be81788423)) (q (w 0x1db44c8872d1cc1 0x23fc14082ab04ea 0x3b944f5837f01fe 0x8442d082150412) (w 0x2414101820f1212 0x240c753815d1562 0xac7cb804b01ae 0x92411d803b10ba))) (q (q (w 0x9431f881101f6 0x5767c8890702ce 0x1b2c2ee8a331771 0x132108cb9115ae) (w 0x3fc1c082ab02de 0x24241088ee506fe 0x3e5c02580d71d4e 0x92401d885d0056)) (q (w 0x317447580c901f6 0x3e44483816702ba 0x27b2026c0250c7e 0x2e145fe85611a1a) (w 0x349c1078c511562 0x23fc02685a50cb6 0xec45a89031d4e 0x59c012863f1022)))) (q (q (q (w 0x2afa026cf91120e 0x83c60e8ab10ac2 0x59448240ff8b4a 0x82456b8203037a) (w 0x2e5477242098c7e 0x13407f89090412 0x35c45a89031d4e 0x21740158f970096)) (q (w 0x204407d823b0076 0x57462e88eb0192 0x18fc7c8890702ce 0x434772403b804a) (w 0x3e5c012863f1f22 0x5f41c0804d8056 0x5246cd817a81f7 0x3e4407d803b01ff))) (q (q (w 0x10546bb84ce8077 0x45c5bf85771f32 0xf543188ab10836 0x1694693820f1d12) (w 0x241207dc1671206 0xf5430b85a11a26 0x26fa086c90d0692 0x183442e8af90476)) (q (w 0x29c40868609120a 0x270c36586cf1322 0x204407d8909050e 0x3a9c772804d01fe) (w 0x12c06b80250c7e 0xac7c8890702ce 0x1962026c03b0626 0xc2c53d8a15161e))))) (q (q (q (q (w 0x108207dc9eb0372 0x12c432b80ff8b26 0x4360bc8a7b1b36 0x195c32c859318e1) (w 0x56c4cc41179a4e 0x18bc1a5890d19b2 0x1db408b85ef05e6 0x65c57c810d036a)) (q (w 0x3c1407d88ff0042 0x12c06b88b5120e 0xec189802b1f2e 0x240c02681ab0f76) (w 0x9431f8ea71f22 0xd0481b890c8043 0xac2f782f31eee 0x10bc0be803b0626))) (q (q (w 0x6e447f81b50eda 0x84012863f009a 0xa2459985c08057 0x196448485a109ea) (w 0x10bc0158d270cae 0x6e40da88ff0eda 0x9431f890702fa 0x3a9c026804b01ae)) (q (w 0x2ff4230402b8042 0x9bc32c808707ae 0xbcc7bf80270b56 0x16cc52784d71d12) (w 0xac0bc81770706 0x59c02588b50492 0x1340d5803b120e 0x3e44012863f1206)))) (q (q (w 0x8601084151d4e 0x8601080810075 0xae0c58cd91691 0xee198832b1f31) (w 0xd9a026c56f0e41 0x185426181bd1452 0xebc026890513b2 0x34402580d70842)) (q (w 0x24340108d1d10ba 0x1a6c012863f1212 0x338c1ea80fb8b26 0x3ddc11b83410462) (w 0x8468e804b01ae 0x3a945238f970626 0x3e44124803b1d4e 0x436012863f120e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,239478555724302879372056982676053456799775627191435274),(16,1982623),(17,100067303481398),(18,1982578),(21,5030413944797402752647818335428630),(25,14362787926),(26,693282995252667918627511648273),(29,869296445190406234),(37,1982639),(38,299615645461810701747874029590),(44,995394484165582994),(47,76472970679705356936675418),(62,7121285480150742540412),(63,66498631615052520713519249),(64,16241860778),(68,1139543212648333488),(73,708186330525489717430808944659),(77,562165413741641321675455296180960576946210),(78,4239521313466557384883049461858440),(81,534854176828936409132123234440),(85,1271282688770091462077457424766480533688680471),(88,121510397894811),(89,9335110974764626083930),(91,36572404367797585294180384),(94,14362001441),(97,436946487968774599637359951486185034301472),(98,1139540460647653546),(99,1080969475833340078),(101,599218595136516155622081962015),(102,96722736381154319414001696),(103,1139539363686260893),(105,3579078225696647274521),(106,12987016787981905428497),(107,1425454),(109,117570471175457090184601610),(112,4564077006535383658611958229401744),(117,4624936620792319960538468557439124),(120,16644522104),(124,626466576287946285776578019418),(125,337600322000808608946952410082150090792985),(126,9335137998013403193519),(127,1067482318196228267),(129,963870386419859607),(131,1062978719843991756),(134,1089977225112354987),(137,70125667467947568205463687),(138,12986944724889504055321),(140,106115422871725),(150,85765866643483),(152,711654509138894875),(156,122407096840666035289055259),(157,1080966172666748955),(158,34154552728566677006180377),(160,129205167005742),(171,76472970819346635487961241),(177,7896048724099449626710),(178,15503130714),(184,720663362091032723),(213,1026926830463213725),(224,833266547921461338),(232,16913031354),(233,1072112596985051201050039861270),(236,282270278373146871828672757766),(238,752181411381821518),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(243,14905419600110310195234),(244,873791246241448070),(245,873793445264703622),(246,873797843311214726),(252,1062978719844016334),(253,107214464712872),(258,124528694558304812961300536),(259,10847144907794660253702),(261,9150427321111833264248),(268,819750800968704134),(270,1035927981128999046),(271,1035927981531652230),(274,76473745596118426715701408),(275,9740205157030922625030),(286,2170465435547780508135207559380998),(287,13872496542762679066649),(288,10994736881380184383498),(290,129204361732241),(291,19647258394225192691089440),(297,6862972516324592582815),(298,1445780281935847462),(299,1053944579064422538),(304,123708548259985),(307,616566986015747810228195401922),(311,130302598029450),(315,1026942225639669967),(316,9335079445720152088721),(325,911230263720727431077590990865),(348,1080969475564880016),(349,76473524266702093262626986),(354,11289920815357093109778),(355,34155991763778153507848224),(358,76473745411448850015985837),(360,19647258430245742634549270),(361,837771247731761298),(362,1089971177462849682),(369,1139543212648243401),(370,864778000343449633),(371,16980541549),(378,134700644655253),(386,1116998273120755879),(387,102266997989527),(391,1139534414742790297),(407,2398324453952576544793),(410,1117019163707097185),(422,1116994424628682904),(438,96718677764131256539545629),(439,2515266397298923014271456770277404),(441,11806425149670160793647),(451,80273610948675),(460,9150449853946866901047),(461,2434136767347830231678982132613144),(467,1085491218744606873),(474,623996742093032377856596467912),(475,12027736546106405347334),(482,963883583378350214),(483,8966185102140568354862),(493,55012028466727876987764790),(494,616567892599432052358900023449),(495,596758433233301089616807788576),(497,299615645461887267888804659225),(502,8412728721337906045073),(503,9187505488733100589209),(504,827043686533867342118183862342),(507,113263389532298),(508,128656552321162),(509,13245271208861257801798),(511,15200626076826045120544),(514,96768365748270),(518,53199082463666751790989448),(519,2292130182306663800595177550299156),(520,8892357587951122882713),(521,240186966941167111731060932625),(524,72846193301955953345216706),(525,1139543762806792361),(530,12986944727088460570656),(531,1008893188419747873),(532,12987052816778052313120),(533,129206576603341),(538,122407908650548009959440401),(541,129205569708205),(543,2028478670243140771177216585777168),(545,8892357580805304344770),(546,139104060350645),(547,8412728724089973891266),(549,1013431426086387873),(553,5132063720829809794315479663788201),(554,8412728724089973784721),(558,8892357580805304238225),(561,8265136755452319170704),(565,1026942225639678146),(566,102265051111452),(569,106114617417873),(571,71032804631083553853604034),(572,117661972979858),(573,133055135768722),(587,1581239),(600,896316391606640786),(605,931005871429744064899861381174),(613,557138306314228841378277933192),(615,129206173704365),(616,307044495029234019142147137554),(617,76472970819354333613318338),(618,9187505493132019597506),(619,76473450263543670596026540),(625,5132063716900395002652669618176157),(626,8265006119717513207839),(640,138553498763357),(647,75264044999732556069077149),(652,1135030814645682332),(669,194621209395299),(672,11437373169657520209951),(673,16242262243),(674,139104530227387),(678,1085492319867273425),(679,16175112400),(681,12618090908207934758934),(686,108202698242195238399959087),(689,7674638256168789745799),(692,2398346975798534291481),(696,5132046387855612801634709605466281),(701,8892195431967533416464),(702,1020135437826175646525613670425),(703,121509860958363),(704,1058448728715903022),(705,123323051700608133906350132),(707,1080992019110232232),(708,9335169526511208628397),(710,11142342363015744405542),(721,307042076882487431396084695084),(724,9150670557278186635437),(729,1026926829993549984),(730,1080994218401956012),(731,1135039612953682121),(738,9150512907648506642489),(740,72543814250580058970849424),(741,42041886283445289423724593488393019563),(743,72846082662024456953004192),(747,931039112868091513011654033446),(748,9150269686871960772624),(752,29319845722928921377816598),(755,14942313105852063088706),(760,2515308503280075497729613917339700),(761,13724936101522781667380),(783,1020120928945452853645913292880),(785,62476231120297846563851675032787419202),(794,76473450479740095162761392),(795,128653062021144),(798,5132066196709888365064483851731022),(802,65289410557456870878118033),(805,133051510546449),(807,37783396393906147640672288),(808,888878731603387024313852297264),(815,76473561182725834091962540),(816,14351864145614343323654),(817,1035945575932575878),(818,14499438098204019736582),(819,14647012050793696149510),(820,14315123789751604543522),(821,2312442300355490579888528234397714),(822,594276508710496062912792690845),(823,15089733908562725388294),(824,15089887040847405711394),(825,279805884750272098667825020966),(826,34155991687204313848217632),(828,3547439),(830,3285257),(832,1139543212648169641),(833,3449113),(834,3514649),(835,3547417),(836,138552289910815),(837,3383583),(840,3514655),(841,106113543676043),(842,14499591230488700059682),(843,14794739135668052885538),(844,1013430875927601309),(845,133054731771935),(846,842261101920067731),(849,139103993299117),(850,11031603344631304355874),(855,3481903),(857,106114617548960),(858,3186995),(861,9335137963375833579550),(862,2892087),(863,2548015),(866,3547447),(867,9335137998013738647697),(873,3547457),(874,3318087),(875,13208413754460270772294),(876,711649014735487006),(877,465523393786755840861655188370248951742470),(878,76473708765688922161709228),(880,1035908187906162790),(884,5132063720829625326867595944067266),(885,927847086958313519),(886,3481935),(887,3514703),(888,8412728726838417309849),(890,36573843362462369485094944),(894,129206576603275),(898,3416411),(900,1080944184179867760),(905,702641815480746012),(907,1116972981198831736),(908,102815948316811),(910,36574286156395326617550880),(911,114363102470279),(912,31435871654542306642878486),(915,129205167055014),(916,299615645461932312131952443417),(917,1053922586415644778),(919,1089973926376145066),(921,1139544312227045589),(927,2040035),(929,34155991763780352531103776),(930,1859767),(936,139104530170037),(937,123708011438227),(941,122408203798455938494070850),(942,34155991763778151360233489),(948,7600923336367873310753),(960,121509860958346),(961,139104530301109),(969,702645110793838625),(972,8486466158036507517062),(980,5030631862444457987391903245279264),(981,596757225045801650684908077250),(999,72846451628423431014703272),(1000,9335174030106943537182),(1006,8855364983771751915550),(1020,819735405792378934),(1022,837749804301860922),(1024,864771402066083904),(1025,34156139337730741036646417),(1026,596758434229898198144056254608),(1028,7600716163088030679087),(1032,80273610948698),(1034,1008886590141939808),(1036,1026919683100868776),(1038,11806208973589243494429),(1040,1085496717645291693),(1044,10469466140),(1049,70730646913613844503167147),(1051,139104932995265),(1052,116009685147786),(1055,13577348635934461657136),(1056,8965991420966634496134),(1058,6715331001493094449206),(1059,7084346957107501006992),(1060,4612122915974116933661),(1062,1116998272919207993),(1063,864793393640513569),(1084,8265105217604838694970),(1088,837768498281513018),(1090,1917114),(1117,74961665921321318558793817),(1119,1445717610041311280),(1123,1080980472493310064),(1134,927840490828922958),(1136,15705161806),(1155,1982698),(1171,12987070831177367224352),(1184,8486466127797655748697),(1185,16644915320),(1186,2064618),(1189,138554573144176),(1191,11843318655411645177888),(1193,123616354638624696635285538),(1194,864786795631353905),(1195,12322934001327489499206),(1200,1035907085977903135),(1201,3383655),(1202,2941249),(1203,2629919),(1205,132504104575136),(1206,9150621011627119288416),(1207,9150621011629736509529),(1208,69518842983037269615321177),(1209,3088695),(1210,871584749913088801011032358944),(1211,86445058993852977741291542),(1212,129206509478033),(1213,68611004897670781668360230),(1214,1950094376537817120),(1215,12550815771),(1216,3449209),(1217,1445722007819452472),(1218,1445722008624889912),(1220,1657439569421598768),(1221,10671570977),(1223,8264979067335235330075),(1224,3383599),(1225,3088671),(1226,1697910392007360544),(1227,299615645461932312132019552281),(1228,36574286124865180886564896),(1230,13872496542763753201752),(1231,29319698112917294823981078),(1232,15839617219),(1234,76472970819346635488239769),(1235,36573843430029008950460454),(1236,8855473062466563088465),(1237,8855148803293056737310),(1238,3427974836415235819003942357270562),(1239,3481959),(1240,14905527722240192970804),(1241,8412692695292820635842),(1242,113813212455110),(1243,3023207),(1244,8412670175645416308881),(1245,36574286124867380446887992),(1246,3547423),(1247,11142297321521979711530),(1249,11806425149669892284448),(1250,1080949679992873053),(1251,873792346357121158),(1252,10738720915),(1253,702611024255623227),(1254,8670739917045080899614),(1255,87971601784967),(1256,127005875364010),(1257,1008911880251637793),(1258,106393368057717874364260432),(1259,8965991420966902775942),(1260,932354531118497878),(1261,123708951281809),(1262,123705729663121),(1263,11437526296992653131814),(1264,34156139369264188121284678),(1266,132503701938349),(1268,139104596893867),(1269,123708011438230),(1270,1139543212648366288),(1271,1139543212648317130),(1272,9334921798841869369497),(1273,1013424278857834649),(1274,1085491219751624864),(1275,118208238706841),(1276,963850593868234838),(1277,7969714099905478328377),(1279,3514721),(1280,2892097),(1281,1445708812874547232),(1282,1085473625417785504),(1283,76473450448213247899746464),(1284,3449143),(1285,12618036865563303231567),(1286,240188176272891670371462545434),(1287,2064570),(1288,707150362641645626),(1289,1134987379708313724),(1290,76472970819351584162988192),(1291,76472970819346635487969433),(1292,9335079445721964413122),(1293,1139531664957218976),(1294,9335065899184390094926),(1295,151046518514938761147261861910),(1296,3383607),(1297,1445722008624758840),(1298,240186664156269352916145717279),(1299,19647073926779507122053142),(1301,16926990787607296603275286),(1302,3449175),(1303,26599578134303431016529942),(1304,26599578080260235488083990),(1305,3383639),(1306,3088727),(1307,26296202859673312393682970),(1308,7896026205551691227270),(1310,9150593984536427307062),(1311,2892119),(1312,9150593972441799458873),(1313,102815075917963),(1314,14315123807345938333762),(1315,7121285487298574753916),(1316,2072805),(1317,869297544769192109),(1318,29319845722916825407553568),(1319,842260551895662682),(1322,1062978718233223343),(1324,1094504467595583658),(1326,1589814654229102662),(1327,2941271),(1328,1035945575462789254),(1329,13208413754460270542886),(1330,121508115734677),(1332,9150670557827942449320),(1334,3579078226246335963158),(1335,8855446081008020537488),(1336,3481969),(1337,79170877382687),(1338,11437373169657520111641),(1339,1080987070167130256),(1341,1103483625746464920),(1342,11806208971939372072977),(1343,1116998273120780461),(1344,7084382987553988771984),(1345,1035877396009836583),(1346,1035927975893524519),(1350,102816753819802),(1351,8892357570357997478059),(1357,7651115062),(1358,106115422740637),(1359,114363102060679),(1360,36573843362457421347078166),(1361,1035927981598785687),(1362,1116998270905163831),(1365,13872496542762075086873),(1366,9335137998015148081328),(1367,13208332681418425950255),(1368,16242229475),(1369,132505044328583),(1370,129207784136843),(1372,96718529974000387191210001),(1374,1139543212648317098),(1377,129205167063215),(1378,299615645646426766220542205984),(1380,1139544862318485724),(1381,7084261359569871495198),(1383,128657693171867),(1386,1117027414004408500),(1387,279794095952431733781381193750),(1388,19647258430258388293386262),(1389,1008885487811026975),(1390,1008893187614048303),(1391,11745444009),(1392,7121280982050149761170),(1393,1072180897788982561040507330582),(1394,111230510447905627165220912),(1395,1085497268072218825),(1396,1080977169931051089),(1398,1013416029702013078),(1399,1085491220020134095),(1401,15705071707),(1403,1080969473349263407),(1404,1089973926577488042),(1405,963870386419859479),(1406,3449191),(1408,927847086018789423),(1409,74962293209726508034818248),(1410,9039931536143424225474),(1411,8412728726839155589314),(1412,1013430876397363357),(1413,16624574910307145563291670),(1414,8892357587952331268290),(1418,10551785325185745502233),(1419,129204361674891),(1420,14564319433),(1421,614090802155988457352766619792),(1423,1013428677710078112),(1424,9150454355355659141272),(1427,11409866798),(1428,76473524235189542268297410),(1429,123709823721632),(1430,139104060383445),(1431,9298240006267967332527),(1432,12987016787981636993041),(1435,12986944727638752886809),(1437,819734300642893855),(1438,819750799357165599),(1439,123708011643033),(1440,86441553801710807428620317),(1441,16107651184),(1442,16108044400),(1443,29319808829440772280672285),(1445,1026919682631098536),(1446,1013430876196315281),(1447,36574286084320138514333728),(1448,139102986346675),(1449,614092012926716688527108096178),(1450,1544788004408262688),(1451,29319698144468883111936022),(1452,106115221397657),(1453,1085497266461343889),(1454,87421443293329),(1455,102815075917981),(1456,132504104665257),(1457,10551929453568162258970),(1458,123705729687687),(1460,29319698112943136233275424),(1461,26599578080273431238426646),(1462,6494033124652764766344),(1463,1396214294534086678),(1464,1292563883072307222),(1465,16926990841650492131721238),(1467,111225640025577860218232911),(1468,26599578080272879938953242),(1469,123709354016928),(1470,139104395993293),(1472,76473561164708137047490754),(1473,68917073743775511530954897),(1474,102816283877533),(1475,139104597450925),(1476,927841582420713503),(1477,132506252337354),(1479,3514711),(1483,100949475365906288218857546),(1485,106113543618705),(1486,109412145684615),(1487,87971601817739),(1489,123708816728209),(1490,118208238706823),(1491,299615645461891771489036132384),(1492,596758433233301074223644999712),(1493,102265051635847),(1495,1950094376806318112),(1496,4464548965583463874585),(1497,8670987639222433071242),(1498,1139534415279661201),(1499,12952477745),(1501,10738720791),(1502,15201256648396795215928),(1503,12655605966224877092920),(1504,10552235715936553009183),(1508,1062978719844114637),(1510,1589819052812550214),(1511,9335079443521531822237),(1512,132504104468625),(1513,1085497266528706761),(1514,132506990485680),(1515,819754099772031030),(1516,76472970819351583290286225),(1518,1085473625417654417),(1519,2454411750218014255928607238258705),(1520,299610809352780439751368302624),(1521,7627032798534148582955071864234054),(1522,1103515515208163498),(1523,139104396075228),(1524,138554170064950),(1527,9335137998014946812064),(1529,569517707961641409315949715604),(1532,1139534415279677597),(1534,123160135016604),(1536,112736502093620529255030818),(1538,106115221397649),(1540,1026942225639629000),(1541,1589806406348177440),(1542,932353985255563403),(1544,12987052816778589241376),(1545,871613158451873708387380494358),(1546,9335174025162094452920),(1548,8412728729037172129949),(1549,1013430876330262673),(1550,139104060448981),(1551,927841588460568607),(1552,132502896590993),(1553,129205167055002),(1554,87421510426771),(1555,119311374639250),(1556,1035927981598785670),(1557,12654903332112488210463),(1558,123707608785053),(1560,128656753606794),(1561,133603213615274),(1563,1058470171071824010),(1564,106114214731921),(1565,106115020095641),(1566,106114483224721),(1567,12483739702),(1568,133603213394067),(1570,36574175471422335722389542),(1571,869295894964723857),(1573,12550750355),(1574,869296444452053046),(1575,1819518576525467666),(1576,1103514961828012178),(1577,9335169526511208620205),(1578,873796744135131270),(1580,873794544776331398),(1581,1695939),(1583,720663362091008139),(1585,67707557569739948162424879),(1586,8892267485169968095368),(1588,968361891486474387),(1589,1139544861177446556),(1590,113262180294687),(1591,279794095952418218034696757270),(1592,8855446083207043825808),(1593,7416487435122425118868),(1594,132504104665261),(1595,1445686270402904102),(1596,1008919575893114927),(1597,963870386017198219),(1598,8486511180284925698087),(1599,716156463526002778),(1600,139102986543277),(1601,626472923923402156603700953248),(1602,15839289450),(1604,1080977169931173935),(1605,86871082917935),(1606,113260302041135),(1607,13825450062),(1608,16913121358),(1609,13577312602188029632529),(1610,16913399920),(1611,12617969311018801094687),(1612,106115020071065),(1613,16913268832),(1614,138552290271310),(1615,138550679658550),(1616,16912924726),(1617,16913317990),(1618,16913006656),(1619,2040042),(1621,8412584591307564245127),(1623,564559297937638673671957897362),(1624,58337386136415646721384502),(1625,8412526042313250930856),(1627,810742502202261534),(1628,1139547061408850093),(1629,864790096045736000),(1631,36574286124867380446691360),(1632,7084391984856363483200),(1633,8486466157489234174016),(1636,121510397894802),(1637,1139539913509134509),(1638,1139539913509036205),(1639,101716638163113),(1640,102816753819818),(1641,107212048482320),(1642,8264857502583775559738),(1643,123705729687702),(1646,113262181089327),(1647,36574175471427282584936465),(1648,1008908581582118970),(1649,1139543212648366256),(1650,1013422626838913172),(1651,819734302320672815),(1655,113259362074671),(1656,139104933011692),(1657,1139544862251368620),(1658,76473561182699992212930731),(1659,76473413397078220452782240),(1661,127005338452103),(1662,9298086833846011830353),(1663,8670987641421523443850),(1664,1058470170803527855),(1665,1058448728514551943),(1666,1139513522142937256),(1668,96768768532615),(1670,9335115476167445512386),(1671,12987016787981905813536),(1672,16912728094),(1673,13577348635934797389872),(1674,111225640025577860217970735),(1675,8892141388778314014750),(1676,134705611301043),(1678,16241639454),(1680,12483543070),(1681,139104932954293),(1682,15704768542),(1683,139104597450987),(1684,72846193360509896266252482),(1685,1950155949793017888),(1686,123708951314577),(1689,9150422813659485626426),(1690,9150404799260976144438),(1691,1117015867252736089),(1692,7896134288640320413774),(1693,1914087023150120998),(1695,129205167063086),(1697,1917111),(1699,132504104468526),(1700,8892199937224012447774),(1701,1085491219281461295),(1702,127004197142558),(1703,8634112172072002207878),(1705,1103511113872875695),(1709,8892199938323725557814),(1710,918845935957803149),(1711,7121262966551994310710),(1712,68917073721255315042222240),(1713,65288783476248604570755208),(1714,12987016787981637378080),(1716,716156463526002742),(1717,87421443252359),(1718,7896075758342134489233),(1719,15235178663),(1720,9150454355355390812312),(1721,87421711753363),(1722,13825949774),(1723,114912791191690),(1724,9298194954321929101383),(1726,7084252339176946802713),(1727,68917073730262514229903520),(1728,9298276032309361516649),(1729,1008911880251736097),(1730,76473450479738993033724076),(1731,106115221414045),(1732,8265069165717538734161),(1733,8412589094907057373352),(1734,1026926829993599151),(1735,1116991675178483832),(1736,1058472370632253579),(1737,1085496715766096047),(1738,711654513434615946),(1739,72845492303137862524829848),(1740,87421711687819),(1741,12550594707),(1742,1053945129088696492),(1743,1053939631262097546),(1744,58035339139943329654644769),(1745,139104395952301),(1746,1008911879848984609),(1747,124806650757288),(1751,914333540103209116),(1752,9150548930945954291766),(1753,13872496542763753201720),(1754,68915893003520062491336849),(1755,9298167937122211668057),(1756,1139547061408858292),(1757,66800826099905187521110152),(1758,188030850195478),(1760,8855148803289835233310),(1761,58035339135439730027274273),(1762,138554169868318),(1763,13208413754460270772262),(1764,8486430102296889712670),(1765,1013416031379914905),(1766,4464580488031405129753),(1768,864770297587687455),(1769,8486430115490425069607),(1770,113262785183791),(1771,8264843986837359870045),(1772,1008905284121591904),(1773,702645114417979425),(1774,69521130744118721045905455),(1775,1008893188151312417),(1776,86871083008047),(1777,9150620988537844391975),(1779,1116979578671136815),(1780,1094476967924981783),(1781,11437373169657520111647),(1782,106114684543121),(1783,129205167055017),(1784,11806425149670160719904),(1785,87421510426759),(1786,26296534901072137126412313),(1788,11437247068317056942099),(1789,9298240006267967234218),(1790,15033172027),(1791,8855301948225745174700),(1793,106114617442449),(1794,14362820694),(1795,1860004240370647062),(1796,11812552750),(1797,123708011438234),(1798,963857191340261423),(1802,747805852612901954708832616486),(1805,123617129618052973334986786),(1806,102815008792721),(1808,8265069192108837552161),(1818,11806704430571753766944),(1819,1013428677307007121),(1820,8412728714190879137937),(1822,1053956123466481799),(1823,8634112168222034092202),(1824,1396207697397170198),(1828,11437733493362508881970),(1829,68917073730263064254103705),(1834,106689880549023540245159958),(1835,7674750854956036858001),(1837,123705729720470),(1838,1013427024885424268),(1841,8412728728487013326993),(1842,139104933011676),(1843,123708011618457),(1844,299615645461932311582263738393),(1846,47153715432770366409023521),(1847,117581244339748101828427814),(1848,616563056637867653262143127709),(1850,14942159963120948469778),(1851,139104530170069),(1853,1139543212648169648),(1854,55616380669045303061651592),(1855,1085491220019667089),(1856,586820152796741659992583954464),(1857,1013430876330533009),(1858,9003105606939358675099),(1860,139104060121269),(1862,864776896872423488),(1863,931043344219167655751412285492),(1864,614091105974093065720967069903),(1866,75264044999739153810210976),(1867,76472970819354333076275345),(1868,65288746582760457151651976),(1870,8117346603139205333137),(1871,138555110015096),(1873,16913465464),(1874,1982589),(1875,2064626),(1876,1135043453593067613),(1878,11677196305),(1879,102816082534539),(1880,9664700432),(1881,16912613392),(1882,102816082665617),(1883,9298276008673284546680),(1884,12483428368),(1885,138554170409056),(1886,8264843959342521901081),(1887,129205167022126),(1888,11812519982),(1889,95667176030239),(1890,11806208971389213605905),(1891,26296202859679909463449626),(1893,11677589535),(1894,108202661326189092844003375),(1897,1134986279256449055),(1898,8855473062466562695215),(1899,1117005965338992671),(1900,1067478468093370536),(1901,702640713217318928),(1902,927841589400092719),(1903,16912678936),(1904,68915671611059932532818076),(1905,864776900026572833),(1906,16241918016),(1908,76473265962755912398971036),(1909,76473450448206100000424093),(1913,16617053857906804222962006482395324439),(1916,67132504457827065467285634022837059613),(1917,74961702814824861019668632),(1918,4888645084745856537483413293563936),(1920,15705309280),(1921,8486367051903113371681),(1922,16242032718),(1923,15705047104),(1924,9150404794861318774800),(1925,106692167985821077882535953),(1926,792356585258722879859044245536),(1927,1080977170870698031),(1928,1031429878388105249),(1930,9150269686874108518416),(1931,1134986277444886544),(1934,1916995),(1935,15033909344),(1936,927827294809350172),(1937,131953878524016),(1938,4316911943906366947368),(1939,12886425664),(1940,5030631860934444735308793803636880),(1941,963870381855465495),(1945,9150548933144977547322),(1946,86871888846983),(1948,58034269170230913495998497),(1949,102264380407942),(1950,1134987379708313691),(1951,6863008500583537827867),(1952,7674750846159474008204),(1953,1597626),(1954,16912449595),(1956,8264983604474263158880),(1957,702640713217089569),(1958,13577312604388730609711),(1959,93698650647388621143105574),(1960,113643491624268673533354039),(1961,15704965174),(1962,13208332681419566997542),(1963,133603213615258),(1966,74960116241692341310070841),(1967,54408008319310178454085665),(1968,1876093),(1969,129205704016046),(1971,138553498271835),(1972,626468692683038006252437831874),(1973,11437823592292419944470),(1974,34155991687204313848086545),(1976,76473708761182573486997698),(1977,1026919682966642856),(1978,6862891410292029530143),(1981,1139544862251368629),(1982,15705358438),(1983,1080963428250927248),(1984,1134993975838105617),(1985,1134993977180651599),(1986,9150666047630171045977),(1987,9297870667660967288857),(1988,138548129161247),(1989,1080950781652107311),(1991,12483493912),(1992,1982650),(1993,711652310518341665),(1995,16241590296),(1996,98967590600794),(1997,15436562534),(1998,15704719384),(1999,711654513232846881),(2000,106114483200145),(2001,8855473044873370263623),(2002,9150512885652569923662),(2003,9150422813660022513722),(2004,106114483216529),(2006,102266662387880),(2007,9298122867041077305433),(2008,8634085138376321482785),(2009,9150593984536695742522),(2010,8855139800492855271457),(2011,102815747006621),(2013,702645114417717281),(2014,936857584748593199),(2016,118208171548817),(2017,8855504605810728960144),(2018,68917073689727917956006041),(2019,111225640025575111036100625),(2020,34155991763778151293124625),(2021,869290946692645017),(2024,1116958684795871261),(2025,12987016787981636984849),(2026,7600743172038122463310),(2027,299615645461891771488432029721),(2028,864778000075071521),(2031,7084387477404552478753),(2032,842260551761551505),(2033,932341339932147846),(2034,1013430876934234265),(2035,1013430876934512799),(2036,8855279415932480438384),(2037,8486344547104015343750),(2038,1121499123767738538),(2039,9335137998015013961932),(2040,711654512695713825),(2041,864777996384026657),(2042,8265069192107898028065),(2045,711654509071835169),(2046,864778000343957537),(2047,34155991682700714220716049),(2049,878307482668359705),(2051,1008911880251195425),(2052,1085466478122246234),(2053,96723215973969593341706272),(2054,1080977166776877137),(2056,864776896872398881),(2057,72846045642409129272344609),(2058,9298023790048297885727),(2060,8486322008206566809616),(2061,8966144543353965183130),(2063,132502896582791),(2064,614076596982460083579682824349),(2065,7158178969948368552070),(2066,1058467422225785007),(2067,8855473083357954695207),(2068,128658296324187),(2069,1013428676904345745),(2070,42041723991979902756879546046445920396),(2071,8633941003392942563361),(2073,9150593953745940783137),(2074,8264961087019841667105),(2076,626472622282310626644432699544),(2078,1932092624492609558),(2082,626431815611835206380871352352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577069 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135c744833b01f5 0x291c7cb803b021a 0x9431f8ea50626 0x8468e804b01ae) (w 0x241c7c882491d4e 0x196c22285168077 0x3e6420e89790b26 0xaac0e680831e0a)) (q (w 0x1943b68075180a 0x12c06b80250c7e 0x241c12480211a3a 0x3e4401d838106fe) (w 0x84325403b9d4e 0x18fc3b6804b01ae 0xec04040fb804a 0x2cdc30588ea8103))) (q (q (w 0x1a2c27a870b0056 0x1cbc0688b1516a2 0x1eec47f8f9710ba 0x30140e681c71b6a) (w 0xdfc1c080fb02fa 0xd6c1af812b0102 0x240c7538f910076 0x8468e80250c7e)) (q (w 0xee69380c68057 0xd6c625872f18a2 0x314401d82d48103 0x3ee0688ad68077) (w 0x47c0e4849318d5 0x3ec7cb81251cfa 0x349c32c89090572 0x9431f89071d4e)))) (q (q (q (w 0x3474065804b01ae 0x4360158ee50042 0x2b541f789790d35 0xae407d8f97024a) (w 0x22d448189071212 0x18fc42e804b01ae 0x8468e80cb004a 0x172a065c02b1dca)) (q (w 0x106c6dc81f908d6 0x32c2d2865b0d02 0x29c7b98233021a 0xafc01d8d9b0592) (w 0x18fc42e88b51206 0x12c0158081004a 0xee7c88ea7120e 0x2434053c31d07bd))) (q (q (w 0x3c1480484511a46 0x18fc03280750eda 0x347402580d7004a 0x16940158ee50042) (w 0x3a9c4838d270bde 0x3fcc28888fe81f7 0x196c07d811785ca 0x18fc4838ea70b4a)) (q (w 0x3ee0158021004a 0x145a0adc1551b75 0x9847cb415d92f2 0x5741b58a190ad2) (w 0x32c73a82c103ce 0x1eec0a68d950122 0x1d478289b902b6 0x195c32d849914ca))))) (q (q (q (q (w 0x22cc48088b51206 0x8468e80d7101e 0xd7409582511dca 0x8cc11082b9018e) (w 0x217401d80fb056a 0x20412480250c7e 0x241c7c88ea70096 0xbec703415d8056)) (q (w 0xdac1bb82470d96 0x59e73a82c103ce 0x5346ca8091021a 0x203c45989010f76) (w 0x12c06b80250c7e 0xac77280211a3a 0x3e44128823b0502 0x56a086c12b120e))) (q (q (w 0x3c1408685131372 0x194c532811700ea 0x18fc45a89031d4e 0x8468e80d7004a) (w 0x88415c80c706ba 0x12c07d82b50466 0xac4838f910492 0x1274041807e821b)) (q (w 0x22d4481841d1372 0x347402580d70d36 0x1964012863f0042 0x59c065407f9d4e) (w 0x5346ca82f50122 0x196403f87bb1ff6 0x8cc0ae8593021a 0x31c15c82b50442)))) (q (q (q (w 0xec1ae812b01f6 0x35c40788b31202 0x217477280211a3a 0x8ec14080250c7e) (w 0xac040824904a2 0x241c7c88ea70096 0x2a0426b90088077 0x9431f803b1bfe)) (q (w 0x12c01580810492 0xee4838f911d4e 0x29ca03fc31d02c9 0xf61a28239007a) (w 0x348c2ff85ab07b9 0x3fcc07c4081867a 0x24645a890302fa 0x25e44dc83ef1829))) (q (q (w 0x2f040e940c7883e 0x1cdc4758f2b137a 0x242414385c30c16 0x107c1f984230c7a) (w 0x80c45a89030842 0x24420a856d10ba 0xc6c18040cb81ae 0x31c1a28f9881f3)) (q (w 0x32c3b68ccb0102 0x3e4403a8f0500ca 0x22d448189071d4e 0x12c06b80250c7e) (w 0xac77280211a3a 0x2872063c5551562 0x1b1c78240cb80ea 0x4f403a80fb9212)))))) (q (q (q (q (q (w 0x1943b680c71f2e 0x8468e89071d4e 0x80c01d802b1dca 0x18fc42e804b01ae) (w 0x270c07d40c7804a 0x1db44838ea700ea 0x347402580d700ca 0x18fc0158ee50042)) (q (w 0x345448440fb804a 0x23fc32d86350b42 0x1b2c07d8ff3022e 0xc043608a2114e2) (w 0x22d448189071d4e 0x35c101803b0042 0xac772831d0096 0x3ee012863f10ba))) (q (q (w 0x6347f9805f0ed9 0x29ca02fc8b51206 0x43645a890304f2 0x2ce2b6856f0165) (w 0x39ec22b8b5b020d 0xff477941078b4a 0x2b1433a84c9098a 0x41c4848287174e)) (q (w 0x22cc480810d11fe 0xc74032876d101e 0x3447cb805f0166 0x2ac4063890d01f6) (w 0x35c4838ea70aaa 0x3b940108d1d0096 0x9431f885d0056 0xa1c82240c78076)))) (q (q (q (w 0x12c06b8ea700fe 0xac0108ff31dca 0x18fc48280250c7e 0x107c78240fb804a) (w 0x31c07d8423085a 0x31e012863f10ba 0x1d43b689db1e09 0x35c0108d1d00ca)) (q (w 0x18fc06388ff0096 0x2ab448440c7804a 0x240c4838ea7018e 0xec012863f116a) (w 0x241c5568ea6818f 0x9431f88b51206 0x126c5f940fb8076 0x17f41a286590c16))) (q (q (w 0x36e418e8e80820f 0x1364083415d921a 0x240c048815d1ed2 0x24145588909116a) (w 0x241c753869b03e2 0x80c09e8f97018e 0x8468e804b01ae 0xac77280fb1212)) (q (w 0x9431f890510ba 0x3e64124872e8123 0x1c9402f897c820f 0xebc753831d14c6) (w 0x4f47cb8287018e 0x347402580d70406 0x3b9407d89090042 0x9431f885d0056))))) (q (q (q (q (w 0x87c01e810680bf 0x3e441ec83bd0102 0x22d448189071d4e 0x4f47cb80c70076) (w 0x1d4782805f121a 0x242442e89050406 0x3b94012863f01f6 0x347402580d70056)) (q (w 0x204083403b8042 0x3a9c7c880910b0e 0x3e5c45a8903120e 0x12c06b8203027a) (w 0x3ec48480211a3a 0x243442e802b1dca 0x9431f890500be 0x154c2a0403b8076))) (q (q (w 0x3c141df89d91e56 0x1b2c5108a3300ea 0x21740108d1d06f2 0x242414380c7075e) (w 0x3b94012863f01f6 0x155402580d70056 0x32c47f403d8076 0x5f40c48ff31f2e)) (q (w 0x347402580d71d4e 0x18fc0158ee50042 0x1fc01e405f804a 0x21740158ee500be) (w 0xee01d80250c7e 0x1d1401d403d8c1a 0x1fe30b803a80bf 0x27d422681c91009)))) (q (q (q (w 0x2062d28b7d1fde 0x3dc432d8ab30f01 0xf445a88ff066a 0x165c012863f0076) (w 0x17c55e82510b4a 0x1fc4838f911d4e 0x2df4378808080ff 0x3a9c7c8805f00fe)) (q (w 0x18fc45a8903120e 0x35a02fc02b004a 0x8468e804b021a 0x1fe75380250c7e) (w 0x20647584bd058d 0x26cc20f84b30846 0xe9445a8903077a 0x186421680808123))) (q (q (w 0xe9423d80911e0a 0x35c77282870076 0xac0108ff30096 0x9431f89050ade) (w 0x1d2c5f14081800e 0x30409240918dfe 0x1b4c77c87bb09c6 0x107c2f383af0122)) (q (w 0x108c21b84330072 0x12f47e482c70eda 0x3da423e861911d6 0x3d404080751e0a) (w 0x185c48287a90ade 0x240c03f88ff1fe6 0x203c4598901116a 0x70448680211a3a))))))) (q (q (q (q (q (q (w 0x241c753803d1972 0x17c48482870076 0xac77280250c7e 0x2ac201ec04b01ae) (w 0xf601d803d0c2e 0x243448283e311d5 0x18fc30686170c32 0xec02580d7004a)) (q (w 0x347401e8f970312 0xae0158ee50042 0x27b469186171d21 0x3c145ad84512012) (w 0x240c03280750eda 0x8468e804b01ae 0xac48485a50076 0x3a9c48380250c7e))) (q (q (w 0x1c943a585d68043 0xae0e3808e804b 0x1e6a01dcbfd0cb5 0xf63f389150316) (w 0x1e543f1818909c9 0x34c3cd404b9fb2 0x24143f388f3122a 0x2e8c0e18e9480bf)) (q (w 0x101c6ae407f9832 0x2466418a148103 0x29ba060c50d1901 0x244a063c41f0a5a) (w 0x362448c40cb9e22 0x2a345a540f595d2 0x36425440fb845a 0x11da086c4bf020f)))) (q (q (q (w 0x1e6209ec4470e3e 0x36ba0aec04f13a2 0xd6c1af8b5102aa 0x59e4da842082cb) (w 0x6f60328f151c19 0x28542998b191431 0x107a0e0c44d0a9e 0x26144e141d39b2e)) (q (w 0x83e0fa872e8413 0x270a108c4bd1339 0x12f4291421598ee 0x174a10dc4f5042f) (w 0xb94168421f8546 0x3b62110c7e1112e 0xecc53142318aa2 0x1f5c0c087628467))) (q (q (w 0x404211ccff10f62 0x190c7d84247a05e 0x91c5c28ff304a3 0x1dca135c8850a36) (w 0x634138c79d04f2 0x22145c287e90312 0x9c2144c8c31246 0xa243e181950332)) (q (w 0x3c0449188c31142 0x9e43b6427184d6 0x1eec0ca81991f3a 0xa2644b8903116a) (w 0x11546ce829b0ac5 0x9a476c8f9d0eda 0x6342fc85f71422 0x19641ae835b0312))))) (q (q (q (q (w 0x2e14288865b0fc2 0x22d448188970512 0x9ac78082710c86 0x22141a7817d120e) (w 0x16cc1508cf684d7 0x29241ae804f1b3e 0x5f4135835b0706 0x2c22135c945110a)) (q (w 0x7241f642718a22 0x58e7e081628513 0x2c0a146c60d1fd9 0x2924686429d8a9e) (w 0xae60f98570856b 0x362a160c3ab08a5 0x7d426b41fb83f6 0x2761f0809c85ab))) (q (q (w 0x6f216bc8370c79 0x62c06941bd82d2 0xb862288bd281a7 0x40b2174c3a50cd9) (w 0x2c09e42f58376 0xf601e805e827b 0xb0202fc61d0669 0x140ae42c1873e)) (q (w 0xba61d482e882bb 0x189a070c1b301c1 0x2217bc4a71e4a 0x134217dc33f0672) (w 0xbfc16f8489012a 0x3641908aab021e 0x1bfc36286870986 0x24d2184ca330e82)))) (q (q (q (w 0x2412185c9070c1e 0xecc18586430c1e 0x12a41d78c3111c2 0x181c4a184c30612) (w 0x2514324826b0baa 0x364483814b069e 0x1caa185cd431ea6 0xc2c7ce430d8c86)) (q (w 0xc34527430b86ba 0x2c432c43118292 0x32fc2f780b196a6 0x241c32187c309fa) (w 0x3d4c18e894504d6 0x241a194c9431a86 0x26b2058c9450162 0xda428185050872))) (q (q (w 0x32fc4cc8b4b06d6 0x2c42f785f9169e 0x22cc48087bb0eda 0xc741948903101e) (w 0x6c47808f07097a 0xc4400589cf19ae 0x127c1358b5d02f6 0x350c7a9830b170a)) (q (w 0x90c12586071286 0xc32058c907128a 0x2c40748c7f01de 0x2c61ad830b0496) (w 0x1db414280c31571 0x127c13584bd0652 0x35c6a18f53170a 0x52c1888d6b0016)))))) (q (q (q (q (q (w 0x250c18580b106ba 0x1bc453280e08187 0x30c78080c10cb6 0x7bc6a1837114fe) (w 0xc446b5800b1b3a 0xc2c058835d0296 0x30e4a2890719e2 0x30c78381b10705)) (q (w 0x25146ce8a4904d2 0x30e11d80b10616 0x38605882651b39 0x30a125c1f51b39) (w 0xd6c058824b01c2 0x2d4c1cb85ec8163 0x3865df84a68187 0x3732058c0b11109))) (q (q (w 0xc2e101824b8ade 0x36742fc82a11ef5 0x29241c182650b66 0x2514483888506b6) (w 0x19642a28e848653 0x12f465f432b86ba 0xcc657988b4865b 0xcce14c8ccf06fd)) (q (w 0x196c13482311b3a 0x251419585f906b6 0xccc5a54231920e 0x17e41ad8a491b3a) (w 0xcce4a289070656 0x1fbc4368de3146d 0x35c0e58f01065a 0x292c121834b0626)))) (q (q (q (w 0x8c427a833303de 0x17bc2fc85f50c1e 0xd6c1ae812b0656 0x2c41358d43120e) (w 0x8c64428329128a 0x1f4a194cca71285 0x155c1db43339596 0xcd405084aa866b)) (q (w 0xcee4c98b62866f 0xda4022801f03b1 0xdd45b18deb0a82 0x7e36989bd0d8a) (w 0x3a3c1628001066d 0x19a436a873d0d6a 0xb6c1b581e70ce2 0x15041ba83790446))) (q (q (w 0x1a2c50486cb1bd6 0xcde18e80e50d1a 0xdac19ec22305ed 0xcdc1ba83790982) (w 0x1a2c37f874b0d96 0x2d0400f8ec71456 0xd06072831d025e 0xb6c12f822306dd)) (q (w 0x1a2c365837506f2 0x3947638a2b16c6 0x17541a0825f92fe 0x2514324826b120e) (w 0x3d4c18e8885069e 0xca41188f071a86 0x248440d80b11a4a 0x97a1a0c6431182))))) (q (q (q (q (w 0xd3c4a2864904d6 0x8c4783831d110a 0x3d4c0588d250652 0x248440d83459a86) (w 0x11c427943478c86 0x1d6c16284ff07d6 0x1a5c0f382f70d6e 0xde41b4836b0446)) (q (w 0x1c1c3a586cb06ea 0x3b1c515868b0dfe 0xd1c0978b41003e 0x206c49088c10682) (w 0x9ac48385d50c86 0x3c1c18e8885069e 0x349407283290462 0xbde6a18f530162))) (q (q (w 0x12ac1d98075040d 0x1a8416280010142 0x88c34b86950d6e 0xdac34586cb06f2) (w 0x3b1c5158b6306d2 0x240440780e50442 0x22cc00f86ff02a6 0xd744424001863a)) (q (w 0x175400082078256 0x22141a7826b120e 0x8c47838d431ea6 0xbdc0588d250652) (w 0x2514324826b04be 0x3c1c18e8885069e 0x2c469283290462 0x24044078d431ea6)))) (q (q (q (w 0x203c1a2400185ee 0xde2111c2f71202 0xcdc36584c1067a 0x28ac5b1836b0d16) (w 0x1d2c10382211d8e 0x88c0a9801f0dfe 0x203c45989010002 0xc7469280e505ee)) (q (w 0xd3c1948f531e0e 0x350c0588231110a 0x192413589070baa 0x190c3b64001928a) (w 0x190c3dd401f8ee6 0x184401940b18f86 0x81e4838d430002 0x298a110c1c50a61))) (q (q (w 0x1fbc3f587e71b92 0x1d471042238fbe 0x97e7ef887c8463 0x9ae7cf8ebd0f29) (w 0x10a17bcb511031 0x10e0928123038e 0x1e92091ceb501ad 0x18e47cc43298c6e)) (q (w 0xcf681988a6866f 0x2142199c3330fdd 0xc744a443418732 0x265a1a2c8691146) (w 0x39a44514347864e 0x224c44f88a70f12 0xc8466f43499132 0x239c7d28fd686cf)))))))) (q (q (q (q (q (q (q (w 0xdd646f88e30f1e 0x2a121bdc3211cd1 0xe666518203193e 0x2a121d5c6110041) (w 0x34921dbc2032052 0x5f4123819116be 0x3d4a123cf07110a 0x8410382cf076e)) (q (w 0x28845de42cf910a 0x38da1dbc9df063a 0x14642278d2d1afe 0x1b0c1d7903c8773) (w 0x13ec56488a88777 0xc40ee43bd89ea 0x238a0eec7270292 0x80c59343bf9f46))) (q (q (w 0x10405143c183fa 0x28e10680d68083 0x836249846b0f55 0x1ef444c81990edd) (w 0x10b444943c39dc6 0x2f3428f43c99146 0xf562168886879f 0x3e3c0d18dfd04bd)) (q (w 0x181c01043d79e4e 0x237c68988e687bb 0x282a1f2c5c1085a 0x3c21f3cd65147e) (w 0x26dc36b40f187ba 0xa6c65b43eb9a26 0x2b0c69243ed852a 0x143c22d807e87df)))) (q (q (q (w 0xfb4165890680ff 0x821f7c20707de 0x10061ad83f38596 0xfbc4e68ac307da) (w 0x30221f6c34f04e6 0x34b471b8e6304c2 0x115422f82e884c3 0x2ed45958b0485d3)) (q (w 0x113c17443ef8a22 0xba65d18d61160e 0x1dfa203c4df1c6d 0xc4c1998321167e) (w 0x286220dc7ef0fa6 0x7cc19f86f10082 0x1434284851103e2 0xecc07287208083))) (q (q (w 0x7ce6d884ba83e3 0x228c44f883f114d 0x10e66788020883b 0x49e09382f10241) (w 0x4c609781310f5d 0x1106448889d1431 0x14443df87b51431 0x114e61180d6888b)) (q (w 0x4b6096813110f5 0x82098c2bf040d 0x130c2be44578baa 0x118624b8b2088b7) (w 0xae62d287330571 0x11de429818d0ebd 0x11ee44b818d0ed9 0x231a23ecf3f10b9))))) (q (q (q (q (w 0x1684211840b0b7a 0x1fbc261877e890f 0x127617986588913 0x1e8c3bc82791239) (w 0x233c0ca8199033a 0xb2c2d9449f925e 0x37e2259c35d06be 0xb2c10344b781be)) (q (w 0xea413344bb920e 0x12fe2898e7684cf 0x1df43ca819d0f11 0x13260ca87bc898f) (w 0x134642f8ec70fc5 0x271a26bc9ed1145 0x5dc61089cf01d2 0x15bc26b44d996ba))) (q (q (w 0x2f247f744d78ada 0x11dc3e944db8b4a 0x1386077817288ef 0x138e22781c316f5) (w 0x2452272c6130041 0x13fe479893b1822 0x1fba282c60f0041 0x35a284c7a30312)) (q (w 0xa1c163450f95be 0x130c4c189c28a3b 0x34ac13e4529864e 0x1fba296c0d70e96) (w 0x24743d1890d01a6 0x147f5452f91f6 0x1f940c187be8a7f 0x18e480a454f913a)))) (q (q (q (w 0x153c6c187b504f2 0x1e9c1b88ff11ffa 0x8722a8c37105ca 0x17e014822f00be) (w 0x270a117c451153d 0x392c2984553929e 0x1acc44045578a66 0x37ec6198ab08ac3)) (q (w 0x93456182a11b1a 0x1e546e6891c8ac7 0x70c174456790be 0x397402b865e85d3) (w 0x14cc5d1845507de 0x93467d45698a22 0x2c541908b708ae3 0x2d3426a40d181a2))) (q (q (w 0x9dc29a45738a62 0xc9c26684128aef 0x173c29944138346 0xecc25e84a8899b) (w 0x1cbc0b28cf68af3 0x15f624b824d1a02 0x41a2c2c3210601 0x72c2ab41078986)) (q (w 0x166e12689068b0f 0x1a2c516870b1825 0x72c7e245a78d1a 0x16ee0dc857c8b73) (w 0x139a2dec5110a61 0x139e2d282e3165a 0x16fe27b84f91489 0xf5a2e5ca5d0a3d)))))) (q (q (q (q (q (w 0x1e547c9817d16be 0xa2a263c371098e 0xcaa145c72d0e16 0x8b41ac8d050bf2) (w 0x9ec13e8a4901f6 0x33d207dc37f0232 0xa4c6828c330bf2 0x3ee07d82a10532)) (q (w 0x8b61cb83931a01 0x105453b81dd083d 0x34042be878118d6 0x308c0aa8ab50b76) (w 0x35bc58b42938cb2 0x7822bec24d06b6 0xa4c558857d0ae2 0x9341ad8c4b045a))) (q (q (w 0x33dc14f80fb19e6 0x78615082991a0a 0x7841778d53040d 0x2be20f0c2991a0a) (w 0x7841bf84970b36 0x90c10741e181f6 0x3ee24b80fb03c2 0x125c1078249120d)) (q (w 0x9942fa8d7083c3 0x2c2107c49713d2 0x3d4c692894301a2 0x40e2068c5f51f3a) (w 0x4ac24b80d10c0e 0xd7c067835b057e 0x2c82068c1e1041e 0x125c1c08383059a)))) (q (q (q (w 0x3f0c6b8429383ea 0x7bc24b865b1cca 0x3446d782ba8533 0xa4c0e6829902aa) (w 0x3ec107835f06b6 0xf8426540d183c2 0x4242dc8a190de2 0x312c0a68f350022)) (q (w 0x12cc50d85b30a22 0x7d452484970396 0x31d215dc0c103c2 0xaec0688837069a) (w 0x3bc04e40d1892e 0xc4204ec9d71432 0x2c1c982bb8b3a 0xaea04ec149013a))) (q (q (w 0x27cc2dc8c090016 0x195c2f2809d0a6a 0x16cc149826d06b6 0x286c1c18a430966) (w 0x30406881b90356 0x2760f081f51492 0x145c1cf89cf13ad 0x9b41ad86570bee)) (q (w 0x286c1c18a430b66 0x7d452481b10356 0x1fba060c09d03c2 0x1344196886d1d8e) (w 0x1de40c7891c81a3 0x25cc2a042bb8fde 0x63c25e875f0c4e 0x12f44dd42cd95b6))))) (q (q (q (q (w 0xaec16687e31356 0x195c15f85ef01a2 0x9b409584f506b6 0x286c2d983130686) (w 0xe0c4b584b3187a 0x7d452480330702 0x125c06b809d03c2 0x2cf215dc0c101f6)) (q (w 0x368c4d582cd9d8e 0x34425e84f51332 0x92410340d189a2 0xcc06882bf06b6) (w 0x5f4060809d01f6 0xd0c18982bb038e 0xcb456e40d1892e 0xd7c134865b09ea))) (q (q (w 0x27401980d10256 0x5f406080fb01ae 0x125c18982bb038e 0x1d6440187ea81a3) (w 0x134425e82cd1b82 0x168415f835f0256 0x195c5c3832b13d2 0x78401980d10bde)) (q (w 0x3ec24b80d7013a 0xaec0e3817d0182 0x35c1a18de70626 0xaec0e380c101f6) (w 0x9b42f186568183 0x7840608a4b06fe 0x3e741908f528183 0x16744a18f01065a)))) (q (q (q (w 0x17dc2f285170806 0x33c427a81550bde 0xa9413682990cae 0x125c019837f18ea) (w 0xa4c0be809d01f6 0x304107835b06be 0x181c1a5409d83c2 0x7bc0f080c1013a)) (q (w 0xdfa04ec49703ea 0x125c3978af91efe 0x34624b8b1a8183 0x1de480c824b0ee1) (w 0x5567c580650eaa 0x1fac3f7830b0fcd 0x5540f0c77f0fa6 0x17bc1734155892e))) (q (q (w 0x7840aa8b3c841f 0xcc06881b901ae 0x34624b83dd01f6 0x92624b80fb1679) (w 0x176420f83bb0601 0x6f46a58c8d00ca 0xcc12489610406 0x3ec06b80d107ba)) (q (w 0x6f624b81b915f6 0x12a41d781d31b91 0x80c18086c3171e 0x1aec3f3841b0986) (w 0x2bec0de877f0fa6 0xcc0e281b901ae 0x125c1ee809d01f6 0xb5459041bd81a2))))))) (q (q (q (q (q (q (w 0x125c06881bd0702 0x186a068c3dd01f6 0x2c8417982eb0656 0x125c06881cd0702) (w 0xcac01040d187ba 0xe0459082f305d6 0x92a0dec3dd092e 0x237c473878f1ba6)) (q (w 0xcaa0e9c8e310b2 0x84124c5f90596 0x24642b7856684d3 0x9b648e8c7d122a) (w 0x2172149c5e30c35 0x129c2788a850606 0x26f43628a3302da 0x9b429187150e16))) (q (q (w 0x189c486429983c2 0x3b1c51084ed0e82 0xaac1bf83130a82 0x55624b81e102aa) (w 0x5543c280d310b9 0xa6427a86590bde 0x6f40be8d37057e 0x9b404e82691a0a)) (q (w 0x35c0f08afb01a2 0x125c01983dd01f6 0x14bc108890882ab 0x13a432c85ef007a) (w 0x2604385852309ea 0x5b4517868d0d16 0x7840aa835d0256 0x6f40be8d3715f6)))) (q (q (q (w 0x34407d80d704da 0xf624b803307ba 0x59c23385930075 0x36741ad841f0842) (w 0x5560da8a490356 0x178c6358a77083d 0x3ec04e81550042 0x6d452481ab01a2)) (q (w 0xc020aac03d037a 0x32c421e82030bb2 0x148a0f0c1b5092e 0x1b1438581e1138a) (w 0x12a44d486ff1466 0x34dc0aa83af16ae 0x3ec06b826d02fa 0x125c01983dd01a2))) (q (q (w 0xf40da8a490356 0x36443441e1837a 0x3f1c3cd42118f3e 0x1d7a134c7a30eaa) (w 0x36443688651f8e 0x13a43b6429984d2 0x27fc25285231662 0xa6439687351466)) (q (w 0x7840aa83af0422 0x35c136817d1a6e 0xcc1ee80d101f6 0x6f401e81b5092e) (w 0x78614c821082ab 0x3b54555820f07c9 0xecc13488651276 0x26040f08b57077e))))) (q (q (q (q (w 0x149c387870d14e2 0x6d40aa81d301ea 0xcc06b826d007a 0x6f40be8d37092e) (w 0xf607d80d107ba 0x92455e8a8f0111 0x29240108f9d0a8a 0x356c0444155807a)) (q (w 0x840e9cf530492 0xf4524815501b2 0x26fa0aac4970066 0x22448b823d00f6) (w 0x186c1248d05055a 0x1ef43b780b5006a 0x27452481ab036a 0x43c45b8911122a))) (q (q (w 0x125c42f83210222 0x26fa01ac17d123a 0x199411d867b044e 0x4ac022806506be) (w 0x6c01a87e31456 0x12a42538097079a 0x1a145c7810f0222 0xc0436086c30d5e)) (q (w 0x22dc42f87950642 0x247463e89151026 0x6f401e80d702fa 0xcc06883dd1a6e) (w 0x6e0aa80fb092e 0xab468282490c35 0x27424b831306fe 0x196427a8520806b)))) (q (q (q (w 0x36742e985e30846 0xab41bf8089046e 0x125c30d82491a0a 0x1ee04e80fb1492) (w 0xd418086c313fe 0xf406b817d0406 0x3ec06883dd1a6e 0xd60de801b02aa)) (q (w 0x8fc15f85ef0655 0x186c362898105fe 0x125c03d87150e1a 0x5f401a893b0642) (w 0xf7469b81bd007a 0xd600d815501a2 0xc04682831316c1 0x1c5430d86c50492))) (q (q (w 0x5540be809d00f6 0xd43cd82030036 0x34dc0de803d01ae 0x3ec24b80d107ba) (w 0xecc2178b568037 0x6c0e9861a806b 0x125c1ee8a49007a 0xbbc679401b8a0a)) (q (w 0x59201ecd9d0dba 0x3ba432d407b8b26 0x16942cb807b80f6 0x8ac79a8218812f) (w 0xdfc24b864900fa 0x2744f883810362 0x10a05ac01b01f6 0x3cd451c8c73041a)))))) (q (q (q (q (q (w 0x3142e3856b0722 0x36741ac8b5105da 0x3414124861b012e 0x292424b8837055a) (w 0x72c1bf864900fa 0x27c41c080b50362 0x25e00d80fb013a 0x16ac2c985c90789)) (q (w 0x186c01e872f0ad6 0x16ac2338fbc807b 0xa4c67940d181ae 0x183c53080d11b3a) (w 0x1084646403d807a 0x312c052859318e6 0xe8c2da8ab503d2 0x28e406b803d073a))) (q (q (w 0x367c2c98ddc807b 0xf4304828d009e 0xadc11a8f7f01ae 0x192403e84971e6a) (w 0x6c40e381cb06fe 0x2744f88381016a 0xf604b801b01f6 0x13e05785e318a1)) (q (w 0x26842018bfd0759 0x12640278d9d0b2e 0x125c01e865b0cae 0x72c324807d1492) (w 0x3ec04e89f10702 0x1064646403d8036 0x36e424c8f7f00f6 0x1f4524865b0cae)))) (q (q (q (w 0x72c1bf80d70c92 0x27c41c081b1038e 0x1ee00d80fb013a 0x1ec2d285910181) (w 0x150c39f8ab10aca 0x71c01e83970a8a 0x3ec04e89f10702 0x4064585403d8036)) (q (w 0x26fc28287e680f7 0x1fac3f1828b1322 0x8ec24b87d30eb2 0x141403d409786be) (w 0x125c032875f01ca 0xafc1af823b01ae 0xa0406b809706ba 0x424249804280f7))) (q (q (w 0x367c002851717fa 0xbb432b8d270b5e 0x2a3c17b82ef0592 0xd7c1ae807b055a) (w 0x72c0e381b1007a 0x27c41bf838102fa 0x3ec04e801b00fa 0x192424b80331492)) (q (w 0x27ac0548104807b 0x10e24b8e0b1756 0x1ee3568a2d0db5 0x2bb204bc3ab15f5) (w 0x125c18382d3015e 0x2960978a2a813b 0x7bc63a902112d5 0x2be41b849703ea))))) (q (q (q (q (w 0x2d62e88bd50569 0x7341128e970ae5 0x1d4c0a78e0a8183 0x3ee1588b5a81a3) (w 0x82087c2b1188d 0x2f9432a41558bbe 0x7367b0893282cb 0x125c42c8d5f19cd)) (q (w 0xafc720827e83a7 0x282424b886d06b6 0x185401e8eb70d1a 0x2474130877883c3) (w 0x5fc0c281810f46 0x1f24467892f02fa 0x1c2728c28841b 0x141449d420f8aaa))) (q (q (w 0xdac335420f841e 0xc6418a846f0142 0x229c18184ab06ee 0x7845048a2d0d96) (w 0x2d8c515868d0d16 0x21b40fe83af01ca 0x24343e4827f0842 0x1440ae88fb041a)) (q (w 0x1c5c30a87ef028e 0x209c4968cfb0416 0x9ec140834f0256 0x1a345048f6a8143) (w 0x21b409580e516c6 0xeac47d81fd09ca 0x164092415d84fe 0x31c68c900b0cba)))) (q (q (q (w 0x33342d688a7060a 0x25446c78caf0f9e 0x1b2c01086390596 0x20c15f83031442) (w 0x50c0bc835b121a 0x574618841f0fde 0xa04272886d125e 0x233c107827b03fa)) (q (w 0xc4014802d000a 0x2846148cfb06be 0x9fc1af820f09ca 0x229c14f877880b3) (w 0x47c3d18509030e 0x3abc38b802d0052 0xbb40ae817d041a 0x9ec56f8d8f05d6))) (q (q (w 0xd7c1ad827f02d2 0x6340ae4029841e 0x46414a88a70ef2 0xa61af827b0052) (w 0xdac7628e6f0cd1 0x2934369896306d2 0x128c25087150e16 0x13f4506852508de)) (q (w 0x335c0d8891d114e 0x1de402c80d90f46 0xfa4211808302fa 0x23ec0bc886d0b16) (w 0x107c48681fd1276 0x84c3e48c310842 0x33ec1d5802d0062 0x82c0a5814304fe))))))))) (q (q (q (q (q (q (q (q (w 0x9ec14080290fde 0x209c496835f0256 0x275c483402995be 0x1660068007040e) (w 0x9e480a863905c9 0x8e47fe854f1122 0x60c2a840839b06 0x9e468840838106)) (q (w 0x8e47fe854f0fb6 0x1e22041c0831b06 0x6243aa40a1898e 0x6343bf40c78eb2) (w 0xca063c0c7033e 0xa9467741198c26 0x184439741259f32 0x57601e84971ee6))) (q (q (w 0x3ac20c1ca590041 0x3ae20f0c2a500d2 0x7bc0f0877b02ba 0xa9403481f503ee) (w 0x57464e812483c3 0x7840fb81ef03ea 0x82092c1e11aea 0x17e4010415d8bf6)) (q (w 0x82e2f6802083c3 0x82106c53d0041 0x1794010420f93ae 0x84e2f480208423) (w 0x8210cc5f70041 0x17ac010422588ea 0x8ae2f18020844f 0x8211ac3c70041)))) (q (q (q (w 0x310401042379d0a 0x8fe6f48020847b 0x82124d01b0041 0x210401040c38186) (w 0x9a615c802084c3 0x8213dc7510041 0x12fc010428b8966 0xa4e7ab8020851b)) (q (w 0x8214acb290041 0x59401042998f06 0x8608c802082cb 0x3c208ccf090ec5) (w 0x26fa152cc3f063a 0x4fc1e142b984ba 0xaee7e8891c827f 0x8f611e902306bd))) (q (q (w 0x93e002824f1851 0xb2647f84bd1219 0xf6a165c42d16d1 0xb366cc8d6b1ad2) (w 0x35a169ce9d1899 0x9e43af42d5819a 0x1eb40cb885e85cb 0x215c4318bcf1432)) (q (w 0x6ae0d58c3e85cf 0x65c3e988530f5a 0xbb6431818b0346 0x40ac269803d187d) (w 0x5fc429875f0fa6 0x14443d681950326 0x1e1417382ed10be 0xe02173c85710c6))))) (q (q (q (q (w 0x20ba176cfa9189a 0x2f5c3598383024a 0x217c0ab80411cce 0x218c176875f0336) (w 0x106173817d10ae 0x664092c2e510bd 0x67642b8863033a 0x218c0c281810249)) (q (w 0x1043e9412590ae 0xb9c0ce8853024a 0x1f4c0d588528083 0x217c431818f034a) (w 0x6ae02087ad0a22 0x317c32280b90ff1 0xb946cc8d6885cb 0xb9642b8863179e))) (q (q (w 0x138407781590c89 0x218c42b8bcf05ca 0x56e0ad84e082b3 0x5cc04380551ad1) (w 0x564235815b108a 0x218c42b8bcf007e 0x31346af8b6c810f 0x40d442983810672)) (q (w 0x6ac3af803f010e 0x1043d68bcf0a22 0x5f442b886305ce 0x357c08d8b6c8083) (w 0xe0419c82d3189a 0x1040be903510a6 0xb3442b886304f2 0xbb43e9408782fa)))) (q (q (q (w 0x1eb40ce812510a6 0x82a043c17d010e 0xe144f0809d0a72 0x21946af83b30ade) (w 0xf42d0850504f6 0x12542458c1d0066 0x21a44368423160e 0x2f645a68b8310b2)) (q (w 0x3a0c73f80c10a66 0x65c42987d310be 0x218c3d6819502fe 0x1e14020817d10ae) (w 0x2d7c61f409d810e 0x46e04e817d0183 0x217c5d183ef0cb1 0x27408d87d30316))) (q (q (w 0x215c43180870f0a 0x3392043c04102fa 0x14c41c086f1023a 0x61c0c7878510be) (w 0x215c43187d308ee 0x21c3af804102fa 0x20ba04ec17d0182 0x2f5c6e58fcb03a6)) (q (w 0x161c7338a1b189a 0x6643c2885f10a6 0x2743d681930336 0x218c02080870ebe) (w 0x3284020c17d10ae 0x196c2d586f0810f 0x71411080cf1642 0x102c32d409d8a22)))))) (q (q (q (q (q (w 0x29c4a140c1861e 0x14142c440a79e0e 0x229c24f87c8819f 0x3c7c0d28eb88237) (w 0x3dcc7db811d9e4e 0x7dc0f781f5054e 0x16c445c80b4824b 0x4940674159848e)) (q (w 0x5f44b583c313a6 0x7dc0448158819f 0x5f44b580cf0552 0x2c0cc8cd2819f) (w 0x117c092c441088a 0xeb20acc459161a 0x3e72092c50d024a 0x2c4783815b832a))) (q (q (w 0xaa40928bef074e 0x33c28881590ba2 0x196c32b821912d6 0x33e0be85b103ee) (w 0x49645a86431909 0x10e20acc3dd019d 0xc7419641738b62 0xeac7808f070066)) (q (w 0x13d40ac819d85f2 0x195c2f7865b0a22 0x6ae0b989430b62 0x149402883611e3d) (w 0x108c2218d7713fe 0xc741bc83df0da2 0x7141ad8f26838b 0x191c18a836e838b)))) (q (q (q (w 0x1b4c7868ec506f2 0x17342b6855b0e4a 0x378c03488e70886 0x229c486893b0ef2) (w 0x8440e2892d104e 0x35c55e81830a72 0xa0415482971ee6 0x162c0448c85099e)) (q (w 0x7d417c86490356 0x56412c81f703de 0x13d4146817302a6 0x195c2f7865b0a22) (w 0x145a057c0af0b62 0x5ce1cf85d10a56 0x72c5fe82b50ba1 0x12640b98c750696))) (q (q (w 0x7bc0fa865b0cae 0x25ac15388370b62 0x21e45a387d482e7 0xcc3d7887b10fa) (w 0xbe40b9418385f2 0x19c2e24173815e 0x71615d87c88357 0x3c1c66584d712f5)) (q (w 0xcca0e9c89f0406 0x9e44f9811900ca 0x16c40924219954a 0x229c0e98f26824b) (w 0x2b9c62980d70bde 0x12640928b0d1432 0x10e40fb865b0cae 0x2af20e9c1730b62))))) (q (q (q (q (w 0x24ec6f1837904aa 0xf7c1408f730ada 0x7bc0fa85a913da 0x74c05385b103ee) (w 0x314c06b85ef02b2 0x4945868a1915ce 0x7dc32d86570932 0x5cc17c85b10872)) (q (w 0x2b9c62980d70432 0xbe40928a19161a 0x126421c817303ee 0x4962d8865b0cae) (w 0x17bc0b98159014d 0x126428b84091042 0x2bc32d81250cae 0x222053c5b10872))) (q (q (w 0xeac01e40af8542 0x566219851e824b 0x2c0088f391171 0xa642d2825082e7) (w 0x15c0474117822e 0x319400940578552 0x117401f811700ae 0x274c065804b179e)) (q (w 0x23e289801502fa 0x3ac19c833f0025 0x2a452480cb802a 0x377c02d80b902c2) (w 0x23c41b80cf17a2 0x23e006817d0a2a 0x244c3f281850f7d 0xeb401f802a8173)))) (q (q (q (w 0x11b2015c2b108ba 0x32a075c0ed007a 0xac3dd80eb0176 0x3ae006801500ba) (w 0xac42d784090ba1 0xf43238182822f 0x247406580ed81da 0xac0c280bb11fe)) (q (w 0x2e400a826b01d6 0x5f4213811700ba 0x10441b80cf001a 0x3ae0478d83092e) (w 0x2ec06580ed0fc1 0x1aec3f18f9f0056 0x2e408b805d01d6 0x125c41b8041019e))) (q (q (w 0x340478d83084e 0x4a2006c17d002a 0x3a015c2fb0072 0xdf4020c339067e) (w 0x126c01586d9011f 0x395c1d6402b8926 0x1f8c7cf802b08ba 0xac405c800d0fb6)) (q (w 0x33c0be8427022e 0x1c4a015cd83106e 0x103205dc815030a 0x9ac04780bb0072) (w 0x20dc15880cf0056 0x5f46c184270172 0x63c00b402b801a 0x28140044017902a))))))) (q (q (q (q (q (q (w 0x58405f801705f6 0x5f40a88bd100b6 0xac03e8515001a 0x1f641b80cf0c92) (w 0x5f403e80410701 0x404a020c837019e 0x106020807d82fa 0x12c01f817d0119)) (q (w 0x2c6411840b993a6 0xbac69382068177 0x2ec09480cb85e6 0xabc06b8cbb017e) (w 0x15c0c880b90546 0xac4e9804b007e 0x3dc40a40b982fa 0xbd40af80550242))) (q (q (w 0x2e40be804b007e 0x5cc1d689d308ba 0xac2898515001a 0x171c08940558082) (w 0x49c6b18e890212 0x341578dd91d32 0x5f4015803f00ae 0xfc0be8055011a)) (q (w 0x274c22e80b90096 0x14540068173075a 0x156020802b0a26 0x2e402a82e31e01) (w 0x274c0b983ad08ba 0x1454289800d0082 0xb8c69240418056 0x144c3ed8515075a)))) (q (q (q (w 0x358a02ac0410056 0x1540468d170196 0x274c025845d007e 0x1043ed83ad02fa) (w 0xfe01585130a2a 0x1b6202acc991a91 0x154047837d05f6 0xfc41b807d019e)) (q (w 0xac006817d0082 0x68c264400d9492 0xac6be88988057 0x64c3de402b8142) (w 0x1ebc0cd8760807f 0x1eec0c288fe8083 0x25546b5880080ab 0x282a02bc273050e))) (q (q (w 0x28cc216809b08fe 0x23e35e821680fb 0x73205ccd3911b1 0x97412040bb9492) (w 0x80c1d98c448197 0x3ae06489dc819f 0x129c076ca350c51 0x113c0e4853681ef)) (q (w 0x45e0c888a28227 0xa2a090cdb712a1 0x196468841278176 0x1d5c55c87b082a3) (w 0x4bc59e80d70f92 0x6fc4bb816d1a06 0x3241ee853102fa 0x114a097c9bd0da6))))) (q (q (q (q (w 0x5b403282a50256 0x225c23d876d06f2 0x1cdc36989bd025e 0x8d2097c0c90b82) (w 0x2d0c5c08d0300ca 0x57e05d8c950eea 0x283c7598d031d59 0x4bc2d08b8102e7)) (q (w 0x3b02097c0bb02be 0xb4097828115ee 0x2ec54f84230b0e 0x10841d483f902a2) (w 0x4240178395000a 0x332423c83a5091e 0x139408180ad184e 0x4bc2338a9e825f))) (q (q (w 0xea41d284e50212 0x1492097c0ad08f2 0x5ca0a8c76f1e2e 0x123c27281091592) (w 0x2b4664812f08f2 0x141fc842082bf 0x57c6884173805e 0x42409781731592)) (q (w 0x123c1d48cc909ca 0x170a097c0ad08f2 0x35c3eb8a71050e 0x129c681803d0df6) (w 0x1fbc25e856f1a42 0x1f8431c87f107ba 0x3243f387eb0fc6 0x30ac253415f8a0a)))) (q (q (q (w 0x243447f8897097a 0x11e4247865882e7 0x4a20c2c0ad1992 0x29b418987cb0376) (w 0x36044a8812101ee 0x27ec07b41298c72 0x5cc25e856f1ada 0x3240948905121a)) (q (w 0xf7464d8c950066 0xfe4282815f030a 0x11a454f84210846 0x9c01780050066) (w 0x8bc23c84910752 0x4bc6138cc90226 0x139405681090206 0x378431c8ed28207))) (q (q (w 0x12bc08141099a22 0x5e00b86d88207 0x44e3ea818b0f0d 0x30c41268659141d) (w 0x31ec016802f04fe 0x2b41128fe5020a 0x1234081848b091e 0x4a605d8395088e)) (q (w 0xe54223848b163d 0xf8c793412f8176 0x3e3c0788b431f36 0x4bc0be81b30a0a) (w 0x122c2468fe7089a 0xcc09480d70206 0x2ec1ca8447044a 0x5bc113835c8253)))))) (q (q (q (q (q (w 0x123429881290206 0x2ec1ca84470916 0x4be2568c0c8253 0x4140d98c270a69) (w 0x12b420f415f815a 0x40c0948a9f02be 0x108c5aa412989ca 0x41469b8a9f094e)) (q (w 0x2b423480c90066 0x289a082c4e50252 0xea423c415f8406 0x5ce19080f682df) (w 0x1e5448c891d12da 0xf740828d3710be 0xcc09484690192 0x41464d418589ca))) (q (q (w 0x123c0c28ac907ba 0x332409484790a0a 0x31ec0b783f9015a 0x41625784e5015a) (w 0x3cec02b8a9d1bad 0x1c2c3848d13042e 0x1bec5198abd14e2 0x22ec31c84a71426)) (q (w 0xf742d086e10e2e 0x78c06b85990a0a 0x77c0f581e903da 0xfd463f88151fc6) (w 0x2b423483950192 0x3cc01980ef0252 0x15e2728103020a 0x14c028835f1109)))) (q (q (q (w 0x414079816f07f2 0x14e02b80ad0206 0xe9402bc50514c1 0x2b4256802f08f2) (w 0x3cea029c0530842 0xe540ef8c5506b6 0x15bc0b94105815a 0x9f20b7c909121a)) (q (w 0xc0410180d7053e 0x50c0e284f282e7 0x5bc0b9832101e2 0x1c1437f86c50256) (w 0x328a0b7c4a70dee 0x3b7a0b9cf9b037a 0x5ca0c2cf8f037a 0x11441ee8d3702de))) (q (q (w 0x68401f416f830a 0x2b245078eb30286 0x5dc0c2816f14ee 0x38741eb403f82fa) (w 0xfc0b7cda50056 0x32423c83f9091e 0x14c043812908d2 0x139401980ef1072)) (q (w 0x40c0808cc907d2 0x10840b38505015a 0xfe082802f153e 0x5f4272812f18f5) (w 0x406081803f00a6 0xe9402b817d1819 0xfc00280ad08f2 0x14c081810101e6))))) (q (q (q (q (w 0xfe05d82e8800b 0x2852029c0bb142d 0x2ec22340578176 0x3ce05d8b0c815b) (w 0x1bc2080c0bb09a9 0x2ec00941038176 0x3e05d800e8027 0x2062004c0bb0011)) (q (w 0x2ec4d241058176 0x4be05d8caa8253 0x34a20b9c0bb08a9 0x2ec22141858176) (w 0x6f605d8cb28377 0x38e20e2c0bb1ce1 0x2ec77041cd8176 0x7be05d8b4a83a7))) (q (q (w 0x9220fac0bb0dd1 0x2ec60c41f78176 0x7ee05d81fa8433 0x281a110c0bb17b1) (w 0x2ec20842258176 0x8c605d8288845f 0x9e20abc0bb02ad 0x2ec4dc42358176)) (q (w 0x94605d82d68493 0x4f2048c0bb0121 0x2ec775413d8176 0x9ae05d83b884ab) (w 0x99a03fc0bb00fd 0x2ec2bb42678176 0x9f605d855684f3 0xa5213fc0bb0ad1)))) (q (q (q (w 0x2ec2b142898176 0x22605d80888517 0x27213bc0bb04ed 0x2ec057409d8176) (w 0x2ee06c8584815f 0xa5645780e51b79 0x22ca14bc0650ec9 0x18e445942a78c8e)) (q (w 0xa0404442b191a2 0xb4e18e8379059b 0x3692153c2a710e5 0x3424228844d0542) (w 0x5e41c389cf153e 0x22da16bc17d1392 0x108c22684c316ae 0x3244e78a9f0f16))) (q (q (w 0xe244e48179070e 0xde444742e385ae 0x15b42e982810542 0x1d0429386290846) (w 0x1bfc51986d30e16 0xe341c484bd094a 0x41c519845a85cb 0x11340dc878b111e)) (q (w 0xb8c17288b70366 0x93c1ee88cd05ae 0xb5e28282f90712 0x37ac0fe8727054d) (w 0x3946de86ff0d8a 0xb5e45782d70fb2 0x108c2b6821f0ec9 0x26bc20b855900ce)))))))) (q (q (q (q (q (w 0x3946de86fb0dda 0x22bc1c7838b0712 0x234210fc505117a 0x1c9c4f688730c76) (w 0x15640fe84230ada 0x26bc180841705c7 0x1bfc37d86c50dda 0xe3c1c583891b7a)) (q (w 0x157a172c505117a 0x1bb44d7841705c6 0xe3c1c583890df6 0xb9e1ee88cc85c7) (w 0x129466b88b7097a 0x1e2c1c4838d05c6 0x1f6417280c901b2 0x22bc16b88ab043e))) (q (q (w 0x87e1d58505117a 0xbf415f835b054d 0xe3c2af87250d8a 0x87c41a82030712) (w 0x9d216bc505117a 0x234416b823b059a 0x1c9433c88b30c72 0x87c41a82030abe)) (q (w 0x141445e838f0712 0x223c18e82e6843f 0x1e2a13acac30542 0xc74190888f17ba) (w 0x2eec6de42cd8626 0x223a16bcfc1035e 0xb5c3c5831b021e 0x1d403487d90eca)))) (q (q (q (w 0x157c3918b8f0626 0xe241c788350406 0xe1a087c505117a 0x1e2c0d8869d139e) (w 0x233418e8321111e 0xb5e45586fd07ba 0xf7446682cd052d 0x20d408782d70fb2)) (q (w 0x2f9c4684297843e 0x66c29284f50a0e 0x223c3c58b590f66 0x22dc466831d0642) (w 0x114422683dd0eca 0x27fc18982970846 0x157c08788ab0e46 0x20d41c4838f0406))) (q (q (w 0x9d410f8505117a 0x43e78e82a7043e 0x19e43628f4f137d 0xe2410186d70e4a) (w 0x43c4628287071e 0x87c28288bc843f 0x20d444783dd119a 0x87c09282b0843f)) (q (w 0x15bc466421f854e 0x108c39685c307ba 0xc42af841f12c6 0x1c9c614828103fa) (w 0x190c460824d1586 0xe24459864710e6 0x231445e82f9071e 0x1f62018c21f021e))))) (q (q (q (q (w 0x3ae14a8dbd01d6 0x1d9210fc727043d 0x105c45b843101d6 0xe243778b8f12ae) (w 0x22ac08788c50716 0xa9a018c3ab0062 0x1c8c2af81fd043e 0x22f41c4838f0062)) (q (w 0x2152018c5051e3a 0x2262018c03109ca 0x1192075c91f007a 0x14c0608533045e) (w 0x14e2888b2b046a 0x2842060c0ad03f1 0x51c0a2834f1e7a 0x1c9c6f7821c821f))) (q (q (w 0x61c3eb41f981ae 0x31e06387890ec6 0x8763ed90030f19 0x18e476f80d3123d) (w 0xe6453a886e843f 0xb2a13ac6391dbe 0x41a14ac3e709de 0x25443d28d790612)) (q (w 0x69460580d4852f 0x13e427b85f081ab 0x9341ad41a58062 0xbfc13a82bf01ae) (w 0x41c06c86ff0d8a 0x25141d588fd1af2 0x42c17c890f141e 0xf74126c9510642)))) (q (q (q (w 0x1f2c0c98eb304d6 0x1414507817d153a 0x1f2c70e8eb284eb 0x9d44548195033e) (w 0x2a74454419f941e 0x247c0cb81a30f96 0x4f20cbca0f033e 0x49c126810f09c6)) (q (w 0x14144548eb300fe 0x3e1c10f8189030e 0xeac47e81970fe2 0x5f44878a0f128a) (w 0x5b2087c10b11a6 0x2f9a093c0310272 0x3d5440b413989b6 0x308a09ec1d503b6))) (q (q (w 0x189a0cbcb630256 0x137410c419f92e6 0x87e7f48b428433 0x148a003c007184a) (w 0x2ea126c9c51f6a 0x29ec10542758406 0x86610c827c854f 0x14d4298850b0159)) (q (w 0x6a10cc1bf0432 0x6e64a8b430756 0x148c49382df0349 0xf2c4c0870b0c4e) (w 0x267c763868d0d16 0x6440728b6316f2 0x21a449288a3068a 0x27d9292))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704932439),(1,14794586003383372562438),(2,14161666199),(3,1080951332012187760),(4,98967590600839),(6,9335137991967364071457),(7,98967590600843),(9,98967590600851),(11,67705675727151245697269793),(12,239478555724302879372056982676053456799775627191435274),(13,131954348589168),(15,15704653840),(16,1753174),(17,100067303481398),(18,130568453148416927244681254),(20,9150517408498885935224),(21,1008911880117485601),(24,67),(25,14362787926),(26,255044967790932804960025493521),(29,1139540463130845340),(30,139102583791803),(31,1013428126678753425),(32,6862891436133170233377),(33,68009973429083432100790424),(37,1008911880251703329),(38,299615645461810701747874029590),(39,134702389682331),(41,9335065917876558078105),(42,1008892084478025759),(43,9335065929974340403360),(44,128655881101459),(47,1035919732711039073),(61,412439344547089440561368749610893110755334),(62,4605263154588083785193258374979610622590205986),(63,9187491965286881665169),(64,111611974221965),(65,105563720744993),(67,12214255649),(68,139104396075184),(71,11474419802734741610528),(72,9335174021313199620256),(73,708186330525489717430808944659),(75,100066162573335),(77,562165413741641321675455296180960576946210),(78,626472621581127163719884112029),(80,1008911879848075288),(81,92919940833326),(82,225322014140726817328243908630),(83,139104395567159),(85,1271282688770091462077457424766480533688680471),(86,1013426478418354370),(87,1139543212648046767),(88,15704752156),(89,76473228853040000707387482),(90,1139543212715163824),(91,36572404367797585294180384),(92,8265105228602035347534),(93,11437526309087280939033),(94,14362001441),(96,71335294344914989869572290),(97,9150684067526239469746),(98,1139540460647653546),(99,864778000075456545),(101,10994750418568285085706),(102,96722736381154319414001696),(103,2454451367623817491130020786528303),(104,8301904130162633703562),(105,436899197472727065),(106,34155733486830477442940945),(107,1425454),(109,117570471175457090184601610),(112,626464155262989654142744985622),(117,8265105218154795892800),(118,1544801199621603384),(120,1523832),(121,1085491219483205826),(122,1080987069696835665),(123,36573843362474465589395478),(124,11437274089914821189654),(125,1085497266461483153),(126,9335137998013403193519),(127,1067482318196228267),(128,1121520016837673154),(129,1013429226861772953),(130,98968060395688),(131,12618117929805699014681),(132,138549069479983),(134,12618009843414642122777),(135,1134975279509544985),(137,6862900447730471485473),(138,12986944724889504055321),(139,8855301908088200896543),(140,9150449851753615007760),(141,9335169499568207233057),(142,1008911882130685985),(144,9298276029016866521177),(145,102815948218414),(146,16980123835),(147,1002817873374779577945752330262),(148,9335065925025665654937),(150,837756402578743323),(151,869293696008708231),(152,1916979),(156,1139543212648317134),(157,1080966172666748955),(158,1612415116274950179),(159,67706930164301101020610593),(160,129205167005742),(168,106394770293986003725320208),(170,2007267),(171,9335065925025665376409),(172,12987016787981905887309),(173,1053925880050753565),(174,16443416757),(175,255035295166715121084143968278),(177,842260551761535062),(178,1139540463869198506),(179,13893214406),(183,1008911880318812193),(184,720663362091032723),(185,1013426478418247825),(193,554661821994100195746759786551),(194,8892344074404938547394),(203,708172733763010338040922243103),(206,579423645315551111523802210336),(207,1400686012351053880),(210,2515308503280075556285756197109812),(213,74961001739456565005770769),(221,1085484072456282306),(222,810744701695393960),(224,9335137992516180656288),(226,75263934301253165546471581),(230,1013416579323601041),(232,16913031354),(233,6899893026069574566044),(236,282270278373146871828672757766),(238,581891969423525057927769571406),(239,873792345753075846),(240,16980549813),(241,124804368777350),(243,14905419600110310195234),(244,873791246241448070),(245,873793445264703622),(246,873797843311214726),(247,98967590625448),(248,257522661221303457866307723295),(249,7626800098753644282063944331755574),(250,626472622171585114112280559810),(251,102816082624666),(252,8671005645374336581678),(253,98967791960232),(258,124528694558304812961300536),(259,1917106),(260,299616552525263421529146122272),(261,134155586912434),(262,15772475619),(263,873801144060690566),(264,16443531443),(265,1859763),(266,279794095989347741577211330592),(267,12987052816778924843040),(268,1013423728632242329),(269,12987503189936136970272),(270,878307491057958945),(271,1080951332146298992),(272,9335065929973467701393),(273,7261716728910819203424703360581662),(274,9335137992516784636064),(275,1728691),(277,2007219),(278,129205704024239),(279,1085491218274820249),(280,123708950913169),(281,108203325476538537428508710),(282,1139534413803233425),(283,1099002568724856987),(284,864778000343892001),(286,873801143792386182),(287,102258473951255),(288,10994736881380184383498),(290,129204361732241),(291,128655746146337),(292,954878033860771985),(293,36574175471421784959795225),(294,106394327265887860229415000),(295,1058472368484507787),(296,76473745654670719161221198),(297,6862972516324592582815),(298,9335137985368885313693),(299,1053944579064422538),(303,8265006138415116664865),(304,873801143792410758),(307,9187564045424062472386),(308,76473450479738444486033577),(309,9298172436875964547217),(310,5030631862445970836595770831593519),(311,130302598029450),(312,1139534414742806685),(314,93696215596118192817561625),(315,121510599196879),(316,1013431426153570464),(317,16980345013),(318,2765619107595204950145381918234197714673066010),(319,626470204061668939925034344593),(324,1139534414810308802),(325,9298217485518836818095),(326,16980287645),(329,12550840474),(330,2292167330180540375683442506514464),(331,343045836589639589642967847835596059238432),(332,16980476085),(334,9150670557827942711496),(338,102266795728953),(339,68312057274003504950935704),(346,1139540462124204226),(348,91277921235013572783104045),(349,1117015860944019485),(352,76473708761182573151494313),(354,11289920815357093109778),(355,34155991763778153507848224),(356,1117015858930720855),(359,128658295873575),(360,19647258430245742634549270),(361,792358098593123057195991621664),(362,96722736381093845670412320),(368,1085497266461548689),(388,6957173539756478022558477596229657),(389,36574175471421784959868953),(390,1053922586415644763),(392,8633918487047965851782),(404,138554169819160),(406,36574286124867380379582496),(407,2398324453952576544793),(408,1917123),(409,9150449851754554531870),(410,98531328466168114862940166),(411,98967590600829),(413,13909236874983300653082),(414,9150593972440189042721),(416,9150449853955188408377),(418,9150666030035837517881),(419,299615645461932312132623532057),(420,41210936217157393979016444960349552672),(435,36574175471427282517827601),(438,96718677764131256539545629),(439,2515266397298923014271456770277404),(441,11806425149670160793647),(442,41210936217151951820151936521968410656),(445,299615645461932311582196629529),(460,1135033562148757543),(461,2434136767347830231678982132613144),(469,215),(474,623996742093032377856596467912),(475,626464155262989642046305091622),(478,604187585622731814663048880192),(479,8855473096552094556231),(480,93465401024551),(481,1008911880117420065),(484,8855365002463449587776),(487,29319845722928921512116294),(490,8855274878243026100282),(491,1008911882130751521),(494,249),(498,911198830801286066893874798640),(501,36574175493948582075613232),(502,842269348190101534),(504,827043686533867342118183862342),(505,12550840499),(507,113263389532298),(509,13245271208861257801798),(511,15200626076826045120544),(512,12550840490),(514,96768365748270),(515,9187491972433707212945),(519,2292130182306663800595177550299156),(521,36573585072016539659739153),(526,911198831170329078187952701488),(530,12986944727088460570656),(531,1008893188419747873),(532,12987052816778052313120),(533,129206576603341),(538,122407908650548009959440401),(541,129205569708205),(543,2028478670243140771177216585777168),(549,1013431426086387873),(553,129205166882862),(555,115),(557,1020135437826175645975857856537),(560,1116998822540869784),(561,8265136755452319170704),(569,106114617417873),(574,837769589873172507),(579,111230030909170938604486760),(580,9150296712869919252510),(587,1581239),(590,139102986379445),(600,896316391606640786),(603,11437373171306787553299),(605,15705006261),(611,1008889883777048600),(614,8892344067806392090784),(615,129206173704365),(620,72844938756699913473695889),(626,183),(627,76473708761182572614697112),(639,871584749544235018415329902624),(640,138553498763357),(642,231),(647,11409891374),(652,1135030814645682332),(654,279805884528870633537433624608),(660,299615645498780756036223762457),(662,13909592664853031796768),(669,194621209395299),(671,1035930730847658123),(672,11437373169657520209951),(678,1085492319867273425),(681,279803768576604373966018437152),(686,108202698242195238399959087),(688,58337533795945429102493754),(700,103367622153040725921095702),(701,8892195431967533416464),(703,121509860958363),(704,1058448728715903022),(705,123323051700608133906350132),(710,11142342363015744405542),(721,307042076882487431396084695084),(723,86748064946293707244830742),(731,1135039612953682121),(734,1139534415279685789),(735,117269494288334069109948482),(738,9150512907648506642489),(741,29319845722925073020043334),(752,29319845722928921377816598),(755,14942313105852063088706),(761,13724936101522781667380),(783,1020120928945452853645913292880),(785,62476231120297846563851675032787419202),(807,37783396393906147640672288),(808,888878731603387024313852297264),(816,14351864145614343323654),(817,1035945575932575878),(818,14499438098204019736582),(819,14647012050793696149510),(823,15089733908562725388294),(825,279805884750272098667825020966),(826,34155991687204313848217632),(828,3547439),(830,3285257),(832,1139543212648169641),(833,3449113),(834,3514649),(836,138552289910815),(837,3383583),(840,3514655),(841,106113543676043),(844,1013430875927601309),(846,842261101920067731),(849,139103993299117),(850,11031603344631304355874),(857,106114617548960),(862,2892087),(863,2548015),(866,3547447),(873,3547457),(874,3318087),(877,465523393786755840861655188370248951742470),(880,1035908187906162790),(885,927847086958313519),(886,3481935),(887,3514703),(890,36573843362462369485094944),(900,1080944184179867760),(907,1116972981198831736),(908,102815948316811),(910,36574286156395326617550880),(912,31435871654542306642878486),(915,129205167055014),(916,299615645461932312131952443417),(929,34155991763780352531103776),(942,34155991763778151360233489),(948,7600923336367873310753),(960,121509860958346),(969,702645110793838625),(1000,9335174030106943537182),(1006,8855364983771751915550),(1020,819735405792378934),(1022,837749804301860922),(1028,7600716163088030679087),(1032,80273610948698),(1034,1008886590141939808),(1038,11806208973589243494429),(1044,10469466140),(1049,70730646913613844503167147),(1059,7084346957107501006992),(1060,4612122915974116933661),(1062,1116998272919207993),(1063,864793393640513569),(1084,8265105217604838694970),(1088,837768498281513018),(1090,1917114),(1119,1445717610041311280),(1134,927840490828922958),(1136,15705161806),(1171,12987070831177367224352),(1184,8486466127797655748697),(1185,16644915320),(1186,2064618),(1189,138554573144176),(1193,123616354638624696635285538),(1201,3383655),(1202,2941249),(1203,2629919),(1206,9150621011627119288416),(1207,9150621011629736509529),(1208,69518842983037269615321177),(1210,871584749913088801011032358944),(1212,129206509478033),(1216,3449209),(1220,1657439569421598768),(1221,10671570977),(1223,8264979067335235330075),(1224,3383599),(1226,1697910392007360544),(1231,29319698112917294823981078),(1235,36573843430029008950460454),(1236,8855473062466563088465),(1240,14905527722240192970804),(1246,3547423),(1247,11142297321521979711530),(1249,11806425149669892284448),(1252,10738720915),(1253,702611024255623227),(1255,87971601784967),(1257,1008911880251637793),(1258,106393368057717874364260432),(1261,123708951281809),(1263,11437526296992653131814),(1266,132503701938349),(1269,123708011438230),(1270,1139543212648366288),(1271,1139543212648317130),(1273,1013424278857834649),(1275,118208238706841),(1276,963850593868234838),(1279,3514721),(1280,2892097),(1281,1445708812874547232),(1284,3449143),(1287,2064570),(1289,1134987379708313724),(1295,151046518514938761147261861910),(1296,3383607),(1297,1445722008624758840),(1298,240186664156269352916145717279),(1299,19647073926779507122053142),(1301,16926990787607296603275286),(1304,26599578080260235488083990),(1305,3383639),(1310,9150593984536427307062),(1312,9150593972441799458873),(1313,102815075917963),(1314,14315123807345938333762),(1318,29319845722916825407553568),(1319,842260551895662682),(1322,1062978718233223343),(1327,2941271),(1328,1035945575462789254),(1329,13208413754460270542886),(1332,9150670557827942449320),(1336,3481969),(1341,1103483625746464920),(1342,11806208971939372072977),(1345,1035877396009836583),(1346,1035927975893524519),(1357,7651115062),(1358,106115422740637),(1359,114363102060679),(1360,36573843362457421347078166),(1361,1035927981598785687),(1367,13208332681418425950255),(1369,132505044328583),(1370,129207784136843),(1372,96718529974000387191210001),(1374,1139543212648317098),(1378,299615645646426766220542205984),(1380,1139544862318485724),(1383,128657693171867),(1387,279794095952431733781381193750),(1388,19647258430258388293386262),(1392,7121280982050149761170),(1393,1072180897788982561040507330582),(1394,111230510447905627165220912),(1399,1085491220020134095),(1403,1080969473349263407),(1405,963870386419859479),(1406,3449191),(1408,927847086018789423),(1427,11409866798),(1429,123709823721632),(1430,139104060383445),(1431,9298240006267967332527),(1435,12986944727638752886809),(1437,819734300642893855),(1441,16107651184),(1442,16108044400),(1451,29319698144468883111936022),(1452,106115221397657),(1453,1085497266461343889),(1454,87421443293329),(1455,102815075917981),(1457,10551929453568162258970),(1458,123705729687687),(1461,26599578080273431238426646),(1463,1396214294534086678),(1465,16926990841650492131721238),(1467,111225640025577860218232911),(1468,26599578080272879938953242),(1476,927841582420713503),(1477,132506252337354),(1479,3514711),(1483,100949475365906288218857546),(1485,106113543618705),(1486,109412145684615),(1487,87971601817739),(1489,123708816728209),(1490,118208238706823),(1491,299615645461891771489036132384),(1492,596758433233301074223644999712),(1493,102265051635847),(1495,1950094376806318112),(1496,4464548965583463874585),(1497,8670987639222433071242),(1499,12952477745),(1501,10738720791),(1502,15201256648396795215928),(1503,12655605966224877092920),(1512,132504104468625),(1515,819754099772031030),(1519,2454411750218014255928607238258705),(1520,299610809352780439751368302624),(1523,139104396075228),(1524,138554170064950),(1527,9335137998014946812064),(1532,1139534415279677597),(1534,123160135016604),(1536,112736502093620529255030818),(1544,12987052816778589241376),(1549,1013430876330262673),(1550,139104060448981),(1551,927841588460568607),(1552,132502896590993),(1553,129205167055002),(1556,1035927981598785670),(1558,123707608785053),(1560,128656753606794),(1563,1058470171071824010),(1564,106114214731921),(1565,106115020095641),(1566,106114483224721),(1567,12483739702),(1573,12550750355),(1575,1819518576525467666),(1580,873794544776331398),(1581,1695939),(1585,67707557569739948162424879),(1588,968361891486474387),(1590,113262180294687),(1591,279794095952418218034696757270),(1592,8855446083207043825808),(1596,1008919575893114927),(1597,963870386017198219),(1598,8486511180284925698087),(1599,716156463526002778),(1604,1080977169931173935),(1605,86871082917935),(1607,13825450062),(1608,16913121358),(1609,13577312602188029632529),(1610,16913399920),(1611,12617969311018801094687),(1612,106115020071065),(1613,16913268832),(1615,138550679658550),(1616,16912924726),(1617,16913317990),(1618,16913006656),(1627,810742502202261534),(1632,7084391984856363483200),(1633,8486466157489234174016),(1637,1139539913509134509),(1640,102816753819818),(1642,8264857502583775559738),(1643,123705729687702),(1646,113262181089327),(1648,1008908581582118970),(1649,1139543212648366256),(1657,1139544862251368620),(1662,9298086833846011830353),(1663,8670987641421523443850),(1665,1058448728514551943),(1668,96768768532615),(1671,12987016787981905813536),(1672,16912728094),(1673,13577348635934797389872),(1674,111225640025577860217970735),(1680,12483543070),(1682,15704768542),(1683,139104597450987),(1689,9150422813659485626426),(1690,9150404799260976144438),(1691,1117015867252736089),(1693,1914087023150120998),(1695,129205167063086),(1697,1917111),(1699,132504104468526),(1701,1085491219281461295),(1702,127004197142558),(1703,8634112172072002207878),(1717,87421443252359),(1719,15235178663),(1721,87421711753363),(1722,13825949774),(1724,9298194954321929101383),(1729,1008911880251736097),(1730,76473450479738993033724076),(1731,106115221414045),(1736,1058472370632253579),(1737,1085496715766096047),(1740,87421711687819),(1744,58035339139943329654644769),(1745,139104395952301),(1747,124806650757288),(1752,9150548930945954291766),(1753,13872496542763753201720),(1761,58035339135439730027274273),(1762,138554169868318),(1763,13208413754460270772262),(1764,8486430102296889712670),(1766,4464580488031405129753),(1768,864770297587687455),(1769,8486430115490425069607),(1770,113262785183791),(1772,1008905284121591904),(1773,702645114417979425),(1775,1008893188151312417),(1777,9150620988537844391975),(1781,11437373169657520111647),(1782,106114684543121),(1784,11806425149670160719904),(1785,87421510426759),(1786,26296534901072137126412313),(1793,106114617442449),(1794,14362820694),(1796,11812552750),(1802,747805852612901954708832616486),(1805,123617129618052973334986786),(1806,102815008792721),(1808,8265069192108837552161),(1818,11806704430571753766944),(1819,1013428677307007121),(1822,1053956123466481799),(1823,8634112168222034092202),(1828,11437733493362508881970),(1834,106689880549023540245159958),(1837,123705729720470),(1843,123708011618457),(1844,299615645461932311582263738393),(1846,47153715432770366409023521),(1850,14942159963120948469778),(1853,1139543212648169648),(1857,1013430876330533009),(1862,864776896872423488),(1863,931043344219167655751412285492),(1871,138555110015096),(1873,16913465464),(1876,1135043453593067613),(1881,16912613392),(1884,12483428368),(1885,138554170409056),(1887,129205167022126),(1888,11812519982),(1889,95667176030239),(1891,26296202859679909463449626),(1893,11677589535),(1894,108202661326189092844003375),(1899,1117005965338992671),(1901,702640713217318928),(1902,927841589400092719),(1903,16912678936),(1917,74961702814824861019668632),(1918,4888645084745856537483413293563936),(1920,15705309280),(1921,8486367051903113371681),(1923,15705047104),(1925,106692167985821077882535953),(1927,1080977170870698031),(1935,15033909344),(1936,927827294809350172),(1937,131953878524016),(1939,12886425664),(1940,5030631860934444735308793803636880),(1941,963870381855465495),(1945,9150548933144977547322),(1949,102264380407942),(1950,1134987379708313691),(1952,7674750846159474008204),(1953,1597626),(1954,16912449595),(1956,8264983604474263158880),(1957,702640713217089569),(1958,13577312604388730609711),(1960,113643491624268673533354039),(1961,15704965174),(1966,74960116241692341310070841),(1967,54408008319310178454085665),(1969,129205704016046),(1971,138553498271835),(1974,34155991687204313848086545),(1976,76473708761182573486997698),(1978,6862891410292029530143),(1982,15705358438),(1984,1134993975838105617),(1985,1134993977180651599),(1986,9150666047630171045977),(1988,138548129161247),(1991,12483493912),(1997,15436562534),(1998,15704719384),(2000,106114483200145),(2003,9150422813660022513722),(2004,106114483216529),(2006,102266662387880),(2007,9298122867041077305433),(2009,9150593984536695742522),(2013,702645114417717281),(2016,118208171548817),(2020,34155991763778151293124625),(2021,869290946692645017),(2025,12987016787981636984849),(2026,7600743172038122463310),(2027,299615645461891771488432029721),(2032,842260551761551505),(2033,932341339932147846),(2042,8265069192107898028065),(2046,864778000343957537),(2047,34155991682700714220716049),(2051,1008911880251195425),(2053,96723215973969593341706272),(2054,1080977166776877137),(2060,8486322008206566809616),(2063,132502896582791),(2065,7158178969948368552070),(2066,1058467422225785007),(2067,8855473083357954695207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577069 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x249c16f83d10349 0x1c2c31386290a46 0x2dcc346868b1302 0x199a0d2c16d133e) (w 0xc400142b18062 0xb2e018866e8007 0x2912166c0310bcd 0xc433042d78062)) (q (w 0xb96018866485c7 0x39d2173c0310c45 0xc406d42e98062 0xbae01885a281b7) (w 0x26a0ecc03103b1 0xc421a409b8062 0x66018801885db 0xe6a177c031087d))) (q (q (w 0xc405542f38062 0xbd601885be8157 0x4b2018c03100f9 0x125c570407d82d2) (w 0xbde6d08dc2825b 0x308a04bc169012d 0xb8c16b41dd83ba 0xbee0d8817885c7)) (q (w 0xd3c3d28193052d 0x172a0c9c4e510de 0x48467e83cf09de 0x3bc66b891f0a02) (w 0x52c0a48a13121e 0x1f2c0c98d7911d2 0x1dec1d588fd07ba 0x247c0908034852f)))) (q (q (q (w 0x5ec0bb80c90366 0x24f4474829711fa 0xeac47e83dd0326 0x3e0c3e5877b0332) (w 0x3bc17d419991d2 0x1a740a58a1301df 0x3e0c0d881770362 0x1f2c0c981991152)) (q (w 0xeac47e83dd11d2 0x3ebc01a41938ef6 0x23f43d280d911fa 0x273c0a58a12806b) (w 0x24f401a869d02ee 0x6647a2888c8333 0x64c50741998aaa 0x1e420a890f0c7e))) (q (q (w 0xd40cc81a70aaa 0x139443740359f02 0x163c6384035806a 0x2e7c02d8161046e) (w 0x45e08b87ea80b7 0x22420b0c22d0661 0x2ecc12b41939bda 0x8b619881de8333)) (q (w 0x117c243856f0e11 0x9bc1ee808b119e 0x37544048c2d036e 0x19e439689bf0502) (w 0xe841ce872512c6 0x1c2411989f88117 0x18e446989ef0756 0x78c1ee8811119e))))) (q (q (q (q (w 0x80c11d808b0726 0x141437084e50ff2 0x8b42cb841501ae 0x77c1c981e30332) (w 0x10546ea80d68117 0x233c5bb87088333 0x18e446983dd13de 0xe4c0f189910e5a)) (q (w 0x1c242c681928467 0x3cf41c981e313de 0x202411989bf0502 0x22c40a81991022) (w 0x105411685970b42 0x13943fc82030476 0x1b840f181df0726 0x22b2045c0d70a0a))) (q (q (w 0x22e0ef808b18b6 0x77c04581611e75 0x58651183788117 0x1b421480db05e9) (w 0x13ec415893113fe 0x66612280d68327 0x1f52116c4c505ad 0x127423042339eea)) (q (w 0x1afc18042379b0e 0x3c00b4245937e 0x3c0c48a400f8012 0x95e4278f1e802f) (w 0x2462137cc2101ad 0x2a8c06b4297822e 0xa8e15180d685af 0x2e946348d991e75)))) (q (q (q (w 0x251217ace1d0352 0xbee44283ab007a 0x140bc4247848e 0x1b145b780c285fb) (w 0x148c19687150bde 0x243c42488fe8187 0x35a182c7bb112e 0x13d45df42438486)) (q (w 0xc3e2118ba8860f 0xcb2055c0ab16ad 0xc9c3278bb10c9a 0x1d2c5718740864f) (w 0x83610681388657 0x35a19cc19701ad 0x364c06b43439c6a 0xa2e14580d68697))) (q (q (w 0x35c0668967032d 0x65e17d8f06819b 0x1a1434886cb0031 0xd364c788fe8033) (w 0x222a007c013001d 0x692009c8510306 0x349a0c1c0e5063a 0xb2c38d41a583c2)) (q (w 0x9ec44041e18a76 0x3b6c3b742cb9b46 0x247c0c1886e86c3 0x4864a889310242) (w 0x21f20c1c1070f11 0x207a1bbc88b042e 0x31a0eac1d50b1a 0xdf60be82191836)))))) (q (q (q (q (q (w 0x1dea06ac29101a9 0x6fc2de4035806a 0x9fe0e1827e86ff 0x3bea134c2c104d1) (w 0xfc0e181731656 0x21420b9c511046a 0x1c5436982d309ca 0x22141d58e05042e)) (q (w 0xb2a0e1c0f1141e 0x70c43e851104d2 0x70e43a8a0f110a 0x28cc2728c9710a1) (w 0x38147d982170e16 0x13c4078851b0756 0x2b92160c87b09da 0xd041bc86cf14e2))) (q (q (w 0xfc3b082910c32 0x14147cd80f110ea 0x34ca01fca0f0a22 0x39407084b506fe) (w 0x381427288510682 0xb0443e8511007e 0x13b427881c30276 0x3c403e8a0f10f6)) (q (w 0x3cac1528ad8807f 0xd4c1d584e508fa 0xfe01f864706ae 0x2e5a070c70b042d) (w 0x8fc0b6413b8dda 0x214416986cb0d16 0xb0621e8f6c8387 0xb6c7478c0106f1)))) (q (q (q (w 0x1a2c16889810d96 0x2d8c76380e50d1a 0x221c2b783ab1c0a 0x139442883410386) (w 0x222c4468883110a 0x115c282887f0ff6 0xf6414e41c3807e 0x3caa165c5a513da)) (q (w 0xcac31442db8756 0xb6c50f82d08657 0x191c2728c3f054a 0x2e2a01fc03f0386) (w 0x70e22685b7076a 0x3c9c01f8649141d 0xfc0b48256807f 0x1e1c11a888c84af))) (q (q (w 0x22d2168c8750ec2 0x19240e682d10c8e 0xb6e5078eb91f1e 0x6340b4808304ae) (w 0xfe793803f0312 0x21da12bc28f06f1 0xc6412b428f87aa 0x3614132808884af)) (q (w 0x3f544734089957a 0x3c14f81bc84cb 0x5f43598c991f96 0x3a0c2278278801f) (w 0x3f2c64c8560837b 0x61c0c087870f5e 0x91c48b418782fa 0x326461c8880848f))))) (q (q (q (q (w 0x44c0c787611f42 0x2edc72a41138466 0x1db41648fd30eba 0xeac2398e051e56) (w 0x2d0c03e80f10ade 0xf7428284971f36 0x125c1a6847d0c8e 0x108c20f900c831f)) (q (w 0xb245bc899f075e 0x125c1d58e051e56 0x63c42e88ff07ba 0x7820c7c4970c8e) (w 0x1b0469d81db83b6 0x2a142b7830300e2 0x5ac7cd8b4301e2 0x162c09b813306ae))) (q (q (w 0x3812099c6470c82 0x5ae07281378756 0x1c403582c303b5 0x2a142b783030ab6) (w 0x2bf47cd8b4301e2 0x5ac0b6868d1412 0xbec2c584970266 0x1904282818f01ae)) (q (w 0x4ce24b8c3f0c8e 0x109a0c7c17d1c05 0x5a40c78ddf001e 0x4cc3238ec3001f) (w 0x7862828904831f 0xebc2548a5f14c5 0xb241468249083e 0x2d0c50780f100aa)))) (q (q (q (w 0x80c03a8d7518b6 0x2f4072818f03c2 0xf7424b80870756 0x4cc323800f01ae) (w 0xbec0578a0e801f 0x125c7954055801e 0xab47d641338756 0x29c2d281a5016a)) (q (w 0x3d8c24b8c3f141e 0x3e00782fb00aa 0x76202ac5a501f5 0x1c4181830105b2) (w 0x2202022c0450406 0x1e1c5ac8c99067e 0xeac702801301a6 0x21f424b816910f6))) (q (q (w 0xbec21d800f07ba 0x2d6007823e8027 0x26f4362804502d9 0x129c274837681f7) (w 0x1c541d58e051f66 0x115c43d80fb0dfe 0x2d444180d707ba 0x3c24b88510026)) (q (w 0x32647d640138a0a 0x4a05acc391f42 0x3c0b4887d0226 0x125c0b58850801f) (w 0x18a4278833a8027 0x1e1c799832101ee 0x381443d8a0f0252 0x15bc24b88510756))))))) (q (q (q (q (q (q (w 0x4c44183dd1116 0x3c43a8505110e 0x3de07681068027 0x222c3c38f330642) (w 0x399c7d641139c0a 0xecc08981cb1f96 0x3c21d83ab1c0a 0x125c42885051106)) (q (w 0x21dc765816987ba 0xf74445856f0026 0x4e2828883110e 0x4da0b5c3210655) (w 0x4a47c7816b0986 0x125c61f8133001e 0x4c32388b5141e 0x14147cd80f10ade))) (q (q (w 0x9ec04e41379686 0x3e3a04ec4970a22 0x19c2618eb9046a 0xecc04e807d1462) (w 0x4dc6ba83ab1c0a 0x3e6c50780f1116a 0x4c1ee86470266 0x18a2009c00f0a0a)) (q (w 0xa647d640678642 0x283c2d280a704d2 0x4c0078497187e 0x27bc0e8407d87ba) (w 0x4c03e83970726 0x1f60c387608027 0x21dc445856f02d1 0x4ce1ee85051106)))) (q (q (q (w 0x3e3c323817f0f75 0x5f40de82350266 0xf74507809d0026 0x6044144133801e) (w 0x4c0998eb900fa 0x3c1ee8a0f013a 0x3e3c0948c6c80fb 0x1f406b82031b9a)) (q (w 0x2d0c50780f10ade 0x2f400785051f36 0x125c00980870756 0xa742a680c080fb) (w 0x1694060cbef183a 0x141403e8a0f0253 0xf74009817d001e 0x19fa007c8851e86))) (q (q (w 0x16a009c07705ca 0x8dc14c82f102ce 0xbc6c380af14f6 0x53c4e78d09025e) (w 0x93c0bc812d18b2 0x125c0bb89c90876 0x3f8a02dc3dd0a0a 0x3e3a03bc9c9049e)) (q (w 0xf040a78dcd016a 0x5dc6c882530152 0x3c47d48e031736 0x14147cd83ab1c0a) (w 0x1f60078d21110a 0x3ae402d8fc901ad 0x14147cd856f00fa 0x22141d58e05097a))))) (q (q (q (q (w 0x3c478f800f1a42 0x2d60aa8d268153 0x2d0c02a805b0112 0x3c4428d210152) (w 0x34240bc4055941e 0x16e24b80770542 0x30fa054c4230229 0x406202ac49700aa)) (q (w 0x3c690411580d2 0x1bfc3628274825f 0xa5440780308267 0x12f41d9861f0e3a) (w 0xdec7c789f71c0a 0x2d0c7cd842d0ade 0x15422b812f1aea 0xc62828f1f01e2))) (q (q (w 0x283c09bc0b50271 0xc644280550062 0xc402ac497187d 0xe4c1cb859e8063) (w 0x5400580110116 0xc617d8031029f 0xc400781b11a41 0x222c1b3888282cf)) (q (w 0x3e3a0b4c7870ec2 0x191c4868f9b0e52 0xc40da801b02d2 0x5a60b3812f0a0a) (w 0x5a400d843d1d71 0xc40b3812f036a 0x222018cf1f07ba 0x19c7c740af815e)))) (q (q (q (w 0x19c445416781e2 0x2d405740678f0e 0xc617d8a0f0062 0x2be03b8bab02ed) (w 0x316c04e8d9101a1 0x3eb2068c3ab025e 0x1a406b86b31f96 0x6e411a8d751d72)) (q (w 0x5a60978e6701a2 0x4400a808b186d 0x5a40b5c3970016 0x59a0bfc03101a2) (w 0x41c2b78a330e82 0x3e3c07883b30986 0x3e6c702801b1aea 0xc41d580d102fe))) (q (q (w 0x316c048401b910a 0x283c1ee801a82cf 0x5fe165841e8037 0x3c1348299196d) (w 0x302007c5a5014e 0x22142d2800f0372 0x283c7a1801b0062 0x9cc159400f87ba)) (q (w 0x30614d80d68037 0x35a0c0c273056d 0x30a406b418794aa 0x6f662c80d6831f) (w 0x35a0e5ccff01ad 0x9cc7b141d18e4e 0x226139808883b3 0x35a0f0c1f701ad)))))) (q (q (q (q (q (w 0x380c06b41f7a04a 0x8de13988468467 0x35a11fc2731065 0x3f2c06b41fb83f6) (w 0x8e01180d684a7 0x35a07ec0fd01ad 0xfb406b4273a03e 0x7760ee80d684f7)) (q (w 0x35a14ace3f01ad 0x14fc06b429b89b2 0xa8659780d6853f 0x35a156cd0301ad) (w 0x98406b40298052 0xace81180d684c3 0x35a15bc9e501ad 0x93c06b423d847a))) (q (q (w 0xb0e21d80d6849f 0x35a03bc07701ad 0x2bc06b405b80b6 0x2f61d580bc815f) (w 0x125c09682a71b0d 0x1084057859502fa 0x273c016802f164e 0x272417e807702f2)) (q (w 0x4bc018817d092e 0x35cc34987fc805b 0x1e1c4e7807d0082 0x221c101856f1b9a) (w 0x2f443e88831116 0x4bc018817d005a 0x7ac0c083828083 0x273c6b9869303d2)))) (q (q (q (w 0x4b6074817881af 0x66c7c780d70f75 0x1f4101876d1b9a 0x3e6c78f86470ade) (w 0x5f402080f11686 0x4bc62d8031017a 0x30ec7d6402d805a 0x3ae40d08f8f04a6)) (q (w 0x5f416182331e3e 0x30e47d640418062 0x3ea4018817d1876 0x92c7c7407d825e) (w 0x80c07880d79686 0x60403e8cdc8303 0x1047cd8031017a 0x2d4044402d805a))) (q (q (w 0xc40be813700b6 0xf74507802d025e 0x125c61f8505110a 0x3e282800e805b) (w 0x342018c2790a65 0x5f401681670a0a 0x3e4428a0f001e 0x27402181690059)) (q (w 0x283c01683ab025e 0x5aa016c3dd0a0a 0x154442802d001e 0x3c01f8d20801f) (w 0x3e9c4ca8066805b 0x21f417a8fc119c2 0x6a402f808c807f 0xa0467084231d82))))) (q (q (q (q (w 0x27fc1bc85231822 0x3d443a587490da6 0x1d8401f803310f2 0xd04438887d0582) (w 0x222c2b7800f05f2 0x1da01fc02d1106 0xfc0be825f139e 0xfe01682f9001e)) (q (w 0x21c45d383ab1f65 0x222c00782f90682 0x29c44c4841e8083 0x10e4d38747075e) (w 0xeac05e88791ea2 0xfc10182870082 0x222c43883410ade 0xbe443e8883110e))) (q (q (w 0x3c793403f801e 0x6a45dd82fe80ab 0x3ae43a587bb0d8a 0xb047a8836506a2) (w 0x191c18e856f0dea 0xcc7cd8909097a 0x15401f86470756 0x16e78f802d05f2)) (q (w 0x5f403b89cf07ad 0xb417c800f00b6 0x15bc021862880bf 0xbe41438a851f36) (w 0x12f43238b43063a 0x17c02d8f1f017a 0xfe0788055007e 0x2d746b580e90379)))) (q (q (q (w 0xd1c16087870ec2 0x10e441828f0ade 0xb0463f8b5d1d71 0x3e6c734856f1f1e) (w 0xc7402186471aea 0xbe4127814f00aa 0x3da021c02d007e 0x16e47687951a6e)) (q (w 0x10e5a180431e3d 0x6f40748b5d0239 0x3c0d184c7139e 0x2d7409f405f82fa) (w 0x273c40a80e902ea 0x23644b683b300b6 0xc7402f89151232 0x5f41d580bd00aa))) (q (q (w 0x93c01f800f0086 0x3c40a7802d05f2 0x26fc1aa82148087 0x264414382030082) (w 0x10c7cd89c30d96 0x10602a831d1686 0xfc425b82b10dc9 0x1c8c1fd86c50dde)) (q (w 0x191c02480730e4a 0x15bc101867314c6 0x228c1e488931986 0x21c43ff889f1132) (w 0xd444ef4049801e 0x1b4c362887706e6 0x3d444d3874b0766 0x12f418e856f0406)))))))) (q (q (q (q (q (q (q (w 0x2f40248f9b1686 0xfc02180410756 0x1304171405b8b16 0x39c03783fb0972) (w 0x1c842ae89a701be 0x31f446c896d0766 0x204c48889151232 0x2f4024831d00b6)) (q (w 0x162c17c80410756 0xfe0788043007e 0x16940bf84490569 0x39ea020c03f029e) (w 0x2ac211842f0af6 0x22644498cc3097a 0x3c43887ff113e 0x12f41878c108087))) (q (q (w 0x27fc02dcf1f0093 0x10c18e82d30da2 0xeac01985a50082 0x10e17c8457007e) (w 0x273c7a581710379 0x5f40d184c70536 0x53c02180551e3e 0xbe4016803f049e)) (q (w 0x16c019404381e2 0xc742d282f90756 0x15416986d113fe 0x5fa02dc0f1007e) (w 0xabc46e405f88a2 0x812033cff5034a 0x29c0338ecd12c6 0x269a033c31d017a)))) (q (q (q (w 0x338c2b68d750766 0x12f47cd820300ce 0x14e405e831d001e 0x10c0208f1f0112) (w 0x3c402a805b007e 0x16f4041403f941e 0x3a466b404182fa 0xb5c07f8b2c8087)) (q (w 0x9c472d80ad005e 0x6b403b814f17f2 0x19e661818280b7 0x41c33a829105b5) (w 0xcc1d9856f177e 0x2d0c7938f9b054a 0x12d421183ab1aea 0x2fe4138851100b6))) (q (q (w 0x3b2037c2f9001e 0x3cca039c1070986 0x1b344c086290756 0x1d842b7829106f2) (w 0x1bd203ec883110e 0x2d0c7c7856f0986 0xcc7cd86471396 0x2bc0db807d0756)) (q (w 0x1bc0a782f902ae 0x15418e803f005a 0x42c7ff82d080fb 0xeac01983b30226) (w 0x220c44388770ade 0x22618e864905f2 0x29c41108c931d71 0x207437a86cf096a))))) (q (q (q (q (w 0x2d0c3dd856f06ca 0xc74037814f1aea 0x15403e80890c8e 0x1be7cd802d007e) (w 0x26444381db1b8d 0xc041aa801d008e 0x264410189bf016e 0xde436589631442)) (q (w 0x1b4c012401d863a 0x96791856f1386 0x9400e82871685 0x15418e858b0406) (w 0xca00ec06f1f36 0x3e3c26180258756 0x3cc0fa8ba913e6 0x53c79382a5183a))) (q (q (w 0xbe4007801d0b4a 0x1ca007c02d007e 0x3c507401d8766 0x16e02d80ae801f) (w 0x3e3c4e7812d1e75 0x3e6c18e856f003a 0x2f402a8b431aea 0x3c0be805b049e)) (q (w 0x4a417c803f005a 0xfc007817d029e 0x80c0ab80d680b7 0x3ae425a822080df) (w 0x15bc1d98069134e 0xc74101806f1aea 0x2f47cd8b4300aa 0xfc016800f00b6)))) (q (q (q (w 0x3cc14e402d829e 0x2fbc0ec8225165a 0xfc02d802d0b4a 0x3e507800f02fa) (w 0x3c2016c44f0061 0x117c266400f801e 0x31c5d18ffc8063 0xfe02084df0202)) (q (w 0xfc02084df0439 0x3e1ee800e807f 0x1060be81c506f9 0x3a02ac1b704d5) (w 0x2804024400f8a0a 0x27fc024405b85a6 0x1be228841e80d3 0x1cea039c1af18f5))) (q (q (w 0x3c442407d859a 0x2260d78176801f 0x3eec79485110d31 0x1f12046c3ab02fa) (w 0x1ba04ec79f032a 0xa8c26640ab875e 0x8bc11c40ad88be 0x3e0078c3e815f)) (q (w 0x2d620a826704a1 0x228a068c55306e9 0x1394007409d813a 0xd601a893c801f) (w 0x3a06bc34f001d 0x49400740ed83f2 0xd1406688f681e3 0xdc443483ab0fd6)))))) (q (q (q (q (q (w 0x114c00740f3801e 0x3fe1f9800e81ef 0x3a080cebf001d 0x52c007410b841e) (w 0x4761ac800e8227 0x3a092c147001d 0x52400741298286 0x4fe0a2800e825f)) (q (w 0x3a0a1c35b001d 0xd8c007414586be 0x52606b8240828f 0x3a0a5c0d70589) (w 0x293c007414f8486 0x59e0c3800e82af 0x3a0b4cc2d001d 0x35c66a416b9896))) (q (q (w 0x5d6660800e82e3 0x3a0bfc1cb001d 0x3344007418183a2 0x61e06b8e148307) (w 0xdba0cdc35d001d 0x48c00741a181ae 0x6a67a4800e8247 0x3a0d6cfe1001d)) (q (w 0x7dc00741bd83c2 0x72e5af800e838b 0x3a0e8ca9d001d 0x160400741d383a6) (w 0x316062800e83b3 0x3a0f0c34b001d 0x34fc007416382c6 0x3f607e800e83eb)))) (q (q (q (w 0x3a0a0c141001d 0x332c00741f785aa 0x81606b830883f3 0x3a107c311001d) (w 0x12ec007421d84f6 0x7760ee800e8467 0x3a120c293001d 0xa7c00742438802)) (q (w 0x946150800e8497 0x3a12fc28b001d 0xf40074267855a 0x16602c800e807b) (w 0x3a014c029001d 0x984007426b85ee 0x9c6159800e84c3 0x3a065c0d70195))) (q (q (w 0x8f40074279856e 0x9ee70e800e847b 0x3a145ca43001d 0xce400740eb81d6) (w 0xa4638c800e851f 0x112007c0cd001d 0x35c07d404581ae 0x35e28781fa819b)) (q (w 0x274a07dc0c10809 0x7860f081fb84de 0xd648f803511d1 0x15bc051852d1ea1) (w 0x9c40f7831d0042 0x3d4c0cb83ab1efa 0x53c02c8233168a 0x8608089430202))))) (q (q (q (q (w 0x274c13080fb0379 0x3c02051c0f11b06 0x51405181010042 0x28e32190068043) (w 0x3cc451426f848e 0x84080894481e7 0x251410982508527 0x8614981470042)) (q (w 0x40408ec11d040d 0x38f459342938042 0x7e214dc1430216 0x50c07f81050426) (w 0x3fc06b41f98282 0xa861098142853f 0xa6c14981f904a2 0x50a0fcc2930496))) (q (q (w 0x97c6524293853e 0xa7e55a817e8537 0x92151cea91a1d 0x7141fb428f851e) (w 0x16840b3865d00a2 0x50c140821107ca 0xa3c3478a7103ea 0x2f5a028c29f0202)) (q (w 0x307c0a081990486 0x7d2028c0510202 0x1f5c2b786750502 0x1443f387dd0666) (w 0xbca028c0f101e6 0x149c07283d309ee 0xafc181855b0a4a 0xffc5048afd0e16)))) (q (q (q (w 0x1a34345832f0286 0xa3c21681fd0502 0x239c486818103ea 0x1fbc49d886d114e) (w 0x3c40798051125a 0x14614f85390202 0x171418e870b0545 0xcc5b1800f0d16)) (q (w 0x328412f8ca50756 0x4ac0288c951a22 0xca028c1f90042 0xeac15f831d1d8e) (w 0x81c0cb8f531a4a 0x4ac02880f39286 0x13ac09d40518042 0x3942bc85e10df6))) (q (q (w 0x12f421683b3043a 0x401c08b8e2113a6 0x45e05e833d002e 0x90c76f82531b4d) (w 0x40414f82c30316 0x45c01e82fb1a22 0x1440be83ab010e 0xca028c02103f2)) (q (w 0xeac5208899001e 0x1f8c42f8f0101e2 0x45e02888ff1ece 0x4041338183023d) (w 0x3ec6ec80bf1e02 0x274c0d481230072 0x5f401e804b1b06 0x8408b8f670756))))))) (q (q (q (q (q (q (w 0x861ee805111fe 0xe60b6812b01ed 0x4042d280c501ad 0xc74007802480a3) (w 0x217412f800f912e 0xca05fc27900a2 0x97c45483ab0242 0x51405f812b0c72)) (q (w 0x8413c805108ae 0x14468881010052 0x7841ee802104f2 0x76205fc1010042) (w 0x3f410981650afe 0x35e0808abd0b4a 0x8b429140fb84be 0x10a4212819301b6))) (q (q (w 0x1a2c4ff803900da 0xc740fb86cb0da2 0x24c447489511152 0xe6437882b121e) (w 0x18e442e800f1219 0x3ec06b8d110072 0x35c64d8021017e 0x7ec01080bf07ba)) (q (w 0x8408080bf01f6 0xa345598254801f 0x9cc0e9403984c2 0x81c11980390216) (w 0x8400782790496 0x2c9c5108e488073 0xd0c0a186cb057e 0xe44a2406d863a)))) (q (q (q (w 0xc1c0614039801e 0x39425e831d0af2 0x23847be8943044e 0xcc10381971ea6) (w 0x3c01c8d250756 0x3c780800f128a 0x351c051403987ba 0x3c01c817d048e)) (q (w 0x353a007c4e50042 0xeac1258c31173a 0xe618e81f68043 0x3c420e827900a1) (w 0x93c0ee841f0846 0x29c401c829b082a 0x275438a870f0da6 0x382414080230756))) (q (q (w 0x63c13381790052 0x77420f84230202 0xe60078415049e 0x3d9c324806d01d5) (w 0xeac014803911fe 0xa6080800f0046 0x16b426787810cb9 0x50c07f82111b4e)) (q (w 0xc7436983428073 0x3a8c10b8ca50e2a 0x140412f8c9b0202 0xa414f81410072) (w 0x93c07b81291c12 0xeac01980230202 0x4740bd4029801e 0x30c414a8d4f005e))))) (q (q (q (q (w 0xa400783ab0496 0x1b6102810680a3 0x254a051cdf30479 0xde44ef8583027a) (w 0x1b4c3628a3312c6 0x1c2c1b583690a96 0x85c5f0819d0e2a 0x65c18e8207057e)) (q (w 0x2fe25e8f7d0766 0x203c04d870b13a9 0x3b6c27e8503085e 0x2c46b589cf017e) (w 0x28c0948113041e 0xecc25e806d1f3a 0x3d4c4708f7d1286 0x14422b83ab0066))) (q (q (w 0x3c07886490052 0xa44a280291e02 0x14613581708053 0x72c0158177139e) (w 0x1da04dc17d01e2 0x3b2010c02104ce 0x5f40bc894504ce 0x3e00780290136)) (q (w 0x3a010c02102f1 0xbc6a7400f89ca 0x92c0bd80f71862 0xf7400740298756) (w 0x17bc3a08db2801f 0xc742a08cf31442 0x2d147a98033057e 0x250c10381971efa)))) (q (q (q (w 0x53c08083ab1a4a 0x9c2017c101128a 0x7bc080805904e6 0x514017814f0482) (w 0x13c2888658805f 0x3c0b58143029a 0x13e080824b005e 0x13c12881010541)) (q (w 0x16413c829280b3 0x47401740598202 0x16414a407780b2 0x304082407780ee) (w 0x6ac759409b8332 0xafc07f809b1d8e 0x344401981010286 0xeac12f81f51942))) (q (q (w 0x1dc017812b009e 0xbe017812b01e6 0x5f405680af018d 0x14c13f80c6809f) (w 0x20c027894502fa 0x164017800f05f6 0x13e0bb802f87ba 0x1a8c1288d6f0285)) (q (w 0x107c225844d057a 0x7740c0814103ea 0x6dc0dc84150202 0x16408e829480b3) (w 0x3c12580210052 0x289c6524029805e 0x7f401c8edf01b2 0x6040a089eb19ae)))))) (q (q (q (q (q (w 0x78c70482670502 0x8c07b817f025e 0xcc0078101049e 0x8e014802f0756) (w 0x3e7201cc1f310d1 0xc742b780a3003a 0x3df44708b451ea6 0xeac0198943032e)) (q (w 0x1660148023005e 0x16411e82730379 0x273c186815680b3 0x4bc089800f0366) (w 0x2d947ce4077805e 0x3d4c18e856f003a 0x3df4470820f168a 0xcc0078943032e))) (q (q (w 0x44c01180290756 0x229a007c02f00b2 0x9cc082402980ce 0x9e4103820f0466) (w 0x8c02c8113001e 0x5f4027400f805e 0x99c0bc4023801e 0x1dc027c17f03c6)) (q (w 0x8c0108113025e 0x166017800f02fa 0x65c033c15b0161 0x4bc010804f00b2) (w 0x5f401181290226 0x13941ee802f001e 0xb24182400f8a0a 0x16940628da68043)))) (q (q (q (w 0x1bac0074023957a 0x96c3528186805f 0x97435280ca809f 0x352c228815080b3) (w 0x37c203bc41f0846 0xa1c12b858d009e 0x13c02c88be809f 0x1ffa02cc2870b1a)) (q (w 0x276a04dc1d703aa 0xc840cf40a3875e 0x1da056c0bb0986 0x1d40074077875e) (w 0x15247a68924815f 0x101c11c40c18a8e 0x1060be80411ffa 0x1ce0bd807302ed))) (q (q (w 0x3166e980f90f1d 0x2f42065c1b502ed 0x39b40b840d7836a 0x36e09781290226) (w 0x3ae60d844f04ed 0x3c3a016c1b70059 0xd2413683750aa6 0x34dc282804b109a)) (q (w 0xf7400783ab0066 0x235c06988d881db 0x432079c0750f1e 0x1f4c6e487ef040a) (w 0x3de324877f0fc6 0xeac019820d01e6 0x115c007804b01da 0x1d413240ed87ba))))) (q (q (q (q (w 0x1d406240f38912 0x270c3658a211dba 0x2e9c3f740f99e1e 0x3cc07c87eb0fce) (w 0x5ca079c84d0dd6 0x3e604180c7051a 0x14446d382a9039d 0x29a411281850532)) (q (w 0x9a409c84e7183a 0x2bec07c80f30b4a 0x3b428283ab0066 0x3b627283dd001e) (w 0x3ce3c7831b10b1 0x344407680af1921 0x4cc01440ed81da 0x2b5a014c789113e))) (q (q (w 0x1ac00c40fb8262 0x2e406286c31442 0x201c3c7885901e6 0xeac57d80af11b6) (w 0xbc025800f0a0a 0x1f4428280f68033 0x3ec6e287eb014e 0x1f4c1d5803315f6)) (q (w 0x12c01780190efe 0x6600780ed08ae 0xbe07680af11c1 0x1fbc2828dc900d9) (w 0x19241d5803307ba 0x37143e9877f08ae 0x1fc07c8dc48173 0x2e40be8083018e)))) (q (q (q (w 0x350c0768019005e 0x4a44c5401981da 0x229c2828028805f 0x3c1d5803307ba) (w 0x5d40bb402990a6 0xa627280288173 0x21b2050c1a30141 0xf4c4b882eb0572)) (q (w 0xf9433a896f0906 0xa1c4ba842d0aa6 0x1b3c53886cb1322 0x3164e186d113fe) (w 0x31e1df806d1291 0xdd406288690f3e 0x316007826d08ae 0x3443cf83271291))) (q (q (w 0x141413680a1018a 0x21341d580331a6e 0x3c014858b07ba 0x31606c80fa8143) (w 0x2162068c79510be 0x3442a9878f018a 0xcc0b78d37168a 0x2841ee884d0756)) (q (w 0x2860148019001e 0x12a46bc83b3191d 0x36418086c3171e 0x4dc1cc8ca31dbe) (w 0x34dc019884d001e 0x2841ee83ab0a0a 0xc9c09b886e818b 0x21c3c2885f10da))))))))) (q (q (q (q (q (q (q (q (w 0x34dc0198029018a 0x28605083dd0756 0x23847ce83b300d9 0x1414062cf7d1286) (w 0x3d4c4a284570c92 0xeac01980a102de 0x37d2050c01907ba 0x32541cc8edf050e)) (q (w 0x1adc33e803681a3 0xb7404a814b0222 0x1e411084b5081e 0x270c366868308ae) (w 0x14a42ba8115001e 0x374c1008de303fe 0x31c1438ad7144e 0x1924007845701b2))) (q (q (w 0x270c4b2855c806f 0x1e8c3cf879b0ade 0x3c06880370f1e 0x29a41108236806f) (w 0x9a427380a70046 0xc2011c00f0b4a 0xa041428eb3036e 0x3640078399144e)) (q (w 0xcc01b80231dbe 0x28401485050756 0xc61ee8019109a 0x1f043db83b30099) (w 0xde05e819501b2 0xdc3c780cf0f35 0x88404e811b096a 0xa400c808d0396)))) (q (q (q (w 0xde00780bd02fa 0x235c486856f0039 0x43c64a8ca30c72 0xdc76f801d817a) (w 0x1e4a01bc84d0142 0xa4087863902d2 0x8c76f80190142 0xc41d58505006e)) (q (w 0xc61ee80a10032 0x3c7eb83ab1b61 0xde4368785010e 0x4e460e854d1751) (w 0x2a6c69a8c9f0b4a 0x219442e803710d2 0xc4043886d0a0a 0xa422b83dd109a))) (q (q (w 0x72c03340318142 0x5f401880290032 0xcc0628f528033 0x141401886490756) (w 0xc44a283dd08ae 0x225a00cc4e50032 0x1f5c3c4889901a6 0xc627280330053)) (q (w 0x148c18084e91505 0x26044ff84a70072 0x1b343688a211466 0x373201bc0330d96) (w 0x24dc81380d30166 0x1fac434879f1292 0xdc80589c30502 0x34dc57d803304da))))) (q (q (q (q (w 0x3c01883dd109a 0xc61d5850509ca 0x228c44f830b114d 0x313a026c78910a6) (w 0x129c23f809305d2 0x25040b087e70f36 0xbfc1808de30406 0x2604341809b0072)) (q (w 0x1a2c4c88a211466 0xa1c4e186cb0d9a 0xcc426804d15f6 0x1b405187748073) (w 0x21a43cf894900ca 0xc41ee80390fd6 0x139400783ab0066 0x64282864908ae))) (q (q (w 0x21b46f1832e8063 0x169473d8ba90502 0x1f8c02d87ee8073 0x1db2033c5a50fa6) (w 0xe4228876f01a6 0x1e8c77e87548073 0xa403380650072 0x213401985a51a6e)) (q (w 0xb8428881ce8073 0x11340e08aef053a 0xeac05a84e70072 0x3c28280310b4a) (w 0x86a018c01909ca 0xafc06683b70e2a 0x3df416789431e02 0xe600784570002)))) (q (q (q (w 0x1e1442e80d310bd 0x34dc0148d250072 0x14140188afb0066 0xa627283dd0756) (w 0x115c7ce806d1285 0xa2420f83af1ea6 0xeac01983dd0052 0x192400c84e50062)) (q (w 0x12c01f80f88053 0x3ec4a540298052 0x3292018c329001e 0xe6419740398052) (w 0x32840078edf050e 0x1f4c0af87e6807f 0x3254143803f0efe 0x76a01fc00f15f6))) (q (q (w 0xebc2558aaf013e 0x1ac37f8725083e 0x334515845100e2 0x139465183991d66) (w 0x3284007806508ae 0x1414014858b007e 0x21341d58afb0066 0xe400c84e507ba)) (q (w 0x27fc054841e807f 0x70c36183af1d76 0x130c15f854116d6 0xc474f83290002) (w 0xcc57d803f17d2 0xe442680290756 0x6427283dd0a0a 0x3b7a000c0291a22)))))) (q (q (q (q (q (w 0xe400080290312 0x92000c0291a22 0xf74272800f009a 0xef459b40298a0a) (w 0x2b436185ef13fe 0x8c01988990176 0x444b80290756 0x80c1ee88a70f12)) (q (w 0x13944298505113e 0xa66528197001e 0x9ec13a86bd0499 0x270c57b89371292) (w 0x213406c80372016 0x9b469b80010052 0xcc00783dd0a0a 0x1e6a018c4e50756))) (q (q (w 0xc43d1879f174e 0x2134282800f1a6e 0xeac01484e507ba 0x378c63789488063) (w 0x80436a8334806f 0x15d404a8481189e 0x103c56b8a2702c2 0x130c06c82870a52)) (q (w 0x289c0168af68073 0x8142538039204e 0x36401b84c300da 0xf744268001001e) (w 0x6420a84e50a0a 0x1f2016c02908ae 0x82416f85f307fa 0x2dc26084b90cea)))) (q (q (q (w 0x80c5628ba70ade 0x1e8c3cf879b050e 0xcc018802d0f2e 0x2134282800f0756) (w 0xa422b84e507ba 0xa14513402d8c92 0x13fa018cde30ef2 0x108c51089ff04ea)) (q (w 0xb4c5d486cb0da2 0xcc2d280d90062 0x1e8c02d87948063 0x16940198d370062) (w 0x3c1d5805f0046 0x14141ee884d0002 0xb400c802909ca 0x1134209885e8047))) (q (q (w 0x16943af8ba90846 0x36c45d3886900be 0x1e14432886d0756 0xf74426800f0046) (w 0xa400c84e50a0a 0x30c5c58c628047 0x2b3c22d84c3144e 0x28844a182cf09ea)) (q (w 0x36417f8659028a 0x29c11f84e50066 0x89c15f83ab001e 0x21347ce82070456) (w 0xa400c84e507ba 0xb601685050046 0x8c01684e51ea5 0x3c06880248047))))) (q (q (q (q (w 0x8c01484e50a0a 0x21b469a8ba6805b 0x3254651802d1536 0x14141ee884d001e) (w 0x8c014845709ca 0x3acc0558106805b 0x289c3618285171e 0xe6475180d904ea)) (q (w 0xeac0198ca31dbe 0x139428283dd001e 0xb401180290032 0x8e01184e51942) (w 0x70404885050099 0x139400781cb0056 0x2f40be80010032 0x3eea014cca50046))) (q (q (w 0x5f40e5805701d6 0x4011816f0052 0x1547dd402b8032 0x5bc014817d0396) (w 0xac00c80010046 0x1a2400cc0f10003 0x8e00c8d11001e 0x3252014c0af11cd)) (q (w 0x15bc254806500ee 0x130c6e686ff0e2a 0x3a8c76f8399019a 0x25c22b800f1946) (w 0x641ee83ab0066 0x424b80230a0a 0x6465080191a22 0x9d200cc001092e)))) (q (q (q (w 0x3b7c2808c9b011e 0xf40198ca31d46 0x125c00785050756 0xf74000801903a2) (w 0x11341d98c908047 0x15bc5c78c950952 0x373477d84c30d86 0x146475180d90176)) (q (w 0xcc6518edf0732 0x14141ee83ab007a 0x6e40e88497001e 0x64011802b8002) (w 0xeac01e8ca08033 0x6600084970032 0xa0411d83130489 0x5f41c182430702))) (q (q (w 0x21c10183ab15f6 0x3c00084970032 0x5f428284611946 0x400c83ab007a) (w 0xc8400e402387ba 0x760438edf1d46 0x90c0ae85950415 0x2141558f5f01fe)) (q (w 0x17401384210492 0x4bc06d84b1153e 0x2e6c065800512f2 0x376c61e801d0516) (w 0x2f40be800f04da 0x8c0e883ab007a 0x141400084970032 0x35c011400587ba))))))) (q (q (q (q (q (q (w 0x326a002c001000a 0xeac01e80051bb6 0x400c802303a2 0x125c00c80870056) (w 0x417d80230002 0x16787800e8003 0x663658315009d 0x1fbc00ec4bd174d)) (q (w 0xccc3f187e70fd6 0x19345d740238fae 0x193c291832d0e2a 0x1145b14027897a) (w 0x3c3458a210057 0xdb2016c0e508ae 0xaa018c5071406 0x1ab43588a090d22))) (q (q (w 0xae0728457001e 0x1b2c015809b009d 0x28940608315005a 0x325406682870e6e) (w 0x115c64d83991946 0x85a01bc0e5001e 0x1bfc38a8c9709d2 0xcc07284bd019a)) (q (w 0x229c44f88970756 0x3c22b88531132 0xc0201cc3dd0a0a 0x1b2c03a8a211ba6) (w 0xf676b831d1386 0x2894016802b0031 0x24ec4138de3123a 0x660078287125a)))) (q (q (q (w 0x2414015c4ed042d 0xb44ff8b63122a 0x270c36586d10d16 0xeac0198019063a) (w 0xe41ee85050b16 0x98c1f54019801e 0xebc52681db007f 0x107c276813503ce)) (q (w 0xc8c211816d024e 0x2e9c28e85a7064a 0x1ac1d58033147a 0xa1c2c5845700e2) (w 0x217c43087f7001e 0xb9a022c86d0ade 0x1c543a5821709ee 0x79c1d7803e8097))) (q (q (w 0x1ac174841f03b6 0x10cc02586d31be2 0xc941918423086e 0x3740718ba70a3a) (w 0x1141d58033147a 0x2194436856f1712 0x1fdc430885f10ba 0x115c01c82870032)) (q (w 0xf74282800f0b16 0x8c01240198c92 0x3c28283dd0032 0x13b401680e08033) (w 0x246449b803304fa 0x21a44a48f851212 0x8e22b87eb0756 0x32941d580370065))))) (q (q (q (q (w 0x8c00c8d111942 0x13942c583dd0a0a 0x8e1ee80288033 0x1d4368806911b1) (w 0x3b742d2831d05a6 0x3c1d580330046 0x19402f87788047 0x37ac0248c7c8053)) (q (w 0x1b2c3688a2113fe 0xb62d2831d05a6 0xc8c7ae82590341 0x2ea43408a4d064a) (w 0xa3432d81bb09ea 0x169432487ad034a 0xde43087f707ba 0xdc0a9803b1ee1))) (q (q (w 0x28f442f85050b4a 0x1d7a01bc3dd0756 0xdc140828516b6 0xeac0198029005a) (w 0x169400780390046 0x8e00c83dd0a0a 0x1f5c19980670049 0x6600c83dd0046)) (q (w 0x9c38a802b121d 0x39418e80cd1456 0x328c6508457001e 0x3c64d83991d46) (w 0x14141d58033194a 0x6468883dd0032 0x6c534401989ca 0x8d400785a504d2)))) (q (q (q (w 0x1200dc5050002 0x16072800f007a 0x374200dc0a70035 0x3294000800f046a) (w 0x6c00240238032 0x6428283ab0066 0x3c344802307ba 0x1d5a002c00f1dba)) (q (w 0x1db480c8119014a 0x6e01980e500ca 0x3c11a82190756 0x38da011c5050002) (w 0x724227842b0206 0x8c0078f890002 0x1600c83dd000a 0x3c00082351675))) (q (q (w 0x1600c80051942 0x1a9c0a581e50291 0x26400182b10d6e 0x26fc180806300c2) (w 0x2dc36589911442 0xf7419987ef14fa 0x411a8759050a 0x1f5c3e680190b16)) (q (w 0x115c6a687e70406 0x344400780050fa6 0x325a001c4e5000a 0x14ec238855b14be) (w 0x386c0f3871b05d2 0x2a8418b831f08ae 0x16072800f0406 0x325c36d84e902b1)))))) (q (q (q (q (q (w 0x1cb439a8a3313fe 0x1ec4df401981ca 0x344c2e1825d07fa 0x1ac00282830032) (w 0x12f4072856f00e2 0x3432d4005801e 0x14803400d8b4a 0x226c44c8505002e)) (q (w 0xcf405e858b0ffe 0xc006829707ba 0x170c1fe82ee800b 0x1b0425c8a711a2a) (w 0xc0455081f10762 0x5c63e896d0e42 0xc7414389110a0a 0x1e407280050322))) (q (q (w 0xcf405e808713a6 0xc006829707ba 0x11c0094005801e 0x37c1d98679137e) (w 0x2a844d3874b01ce 0x12f4101856f1ea2 0x1f8c3f38333050e 0x143e687d71a9a)) (q (w 0xf7419e800d052e 0x274c03c8457001e 0x1600180bd010e 0x1464d400d994a) (w 0x3444001800d0322 0x322c3b44005800a 0x5f4007804100fe 0xc04184e5000a)))) (q (q (q (w 0x1d40e68768801b 0x13940028001001e 0x3aca009c0030106 0x4c00080530462) (w 0x140298ca5031a 0xc041817d09ca 0x86411140138002 0x80c143856f0ca2)) (q (w 0x1fc419987eb0fde 0x4c3eb8d4d0fce 0x141178053001a 0xeac04184e5010e) (w 0x115c007800302fa 0x160cb80038002 0x28844ff821b1779 0xafc2a084bd0d86))) (q (q (w 0x81c780831d0066 0xc00289430756 0x25140018f5307ba 0x350c0018d250006) (w 0xc13740058006 0x6fc0294005800a 0xf7400d400d8002 0x3428283ab1ea6)) (q (w 0xc000800f046a 0x34940018945000a 0xc4a2400d8006 0x140be808300a6) (w 0xc6a1800d0002 0x87c03987088007 0x72a002c0071ad6 0x72c1e14007834e))))) (q (q (q (q (w 0x4e0448000801b 0x44c0ef81e3186d 0x660038000802f 0x15bc18e84bd1541) (w 0x58c00280c90406 0x1b843fc87170172 0x5e40bb828b02e2 0x6bc6b581ad1f82)) (q (w 0x14140018001001e 0x10f47468742800b 0x229c45187630ade 0x3c57b8899113e) (w 0x51c07481de8037 0x8e085800102f6 0x8a418a867900b1 0x3543a180610e2a))) (q (q (w 0x1f243bc82bb0a4a 0x21b449688271bc6 0x219455c8770804b 0xb1c38a856f0da6) (w 0x9601284bd1822 0x10f43bc81190039 0x7657b80251352 0x121416f82ed1361)) (q (w 0x8245d382150cea 0x25b43b7891518fa 0x244442f891d1482 0x162c3248457003a) (w 0x6400d83ab0066 0x3c1ee800515ee 0x2f7a012c0030a0a 0x1dd44a487c509fa)))) (q (q (q (w 0x242443489191f0a 0x1400d83ab004a 0x641ee8505001e 0x44c107401b8006) (w 0x40d78d6b02ee 0xafc05b40258006 0x81c4a182cf1ea6 0x9457b8197004f)) (q (w 0x141400783dd0036 0x5c03980228037 0x40038f20802f 0x31e4644800f0062) (w 0x3d458083ab006a 0x14282801b0006 0x8a014c00f07ba 0x409481a7139e))) (q (q (w 0x326c00e8c948047 0xcc6c88ca50046 0xf7400280290756 0x141400780030b16) (w 0x6c4a240058036 0x1440094005800a 0xc00080051ad6 0xc002817d001a)) (q (w 0x5c7e08000800b 0x9400081ad1ad6 0x2047a0400d8006 0xa2c3318a6103d6) (w 0x3f0413d806f08a2 0x6bc6b581ad001a 0x1428280030002 0x2ff4231829c801b)))))))) (q (q (q (q (w 0x169409c81551592 0x4e00183dd0032 0x3acc14286390041 0xcc01a80071602) (w 0x41ee80130756 0x3c00680050006 0xd8405f40078a0a 0x9c78080b1050a)) (q (w 0x1c4a188e11ea6 0xcc58080030032 0x141400683dd0756 0x2ff47b84007801e) (w 0xc1ee801917ce 0x7a002c505000a 0x140cb8027050a 0x34282800f07ba))) (q (q (w 0x21ba009cca5000b 0x140431c82171e16 0xa1425e8023060a 0x3c7598ea31936) (w 0xcc00983dd001a 0x141400283ab1b22 0x144a28003000e 0x1401783c2800b)) (q (w 0x50a002c003001a 0x273c145810b03be 0xc00281b30086 0x3c4001c4e50002) (w 0x30f461d81d2800b 0x400181c71872 0xc61d8000800f 0x71c61c8c3d0012)))) (q (q (q (w 0x66a004c0010006 0x4941488241020a 0x50c09f81de801b 0x34004810b0336) (w 0x400180071872 0x14084800e800f 0xcdc5094007800e 0xa2c0f581e903da)) (q (w 0x1c0d880ef025a 0x60018001000a 0x2c0004003872e 0x1e0088000800b) (w 0x1404580150001 0x30dc1984005800e 0x1400380030002 0xc62d80008007))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h7 h59 h61 h94 h95 h109 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577069 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3988,(R u1 Z9 1),(R u1 Z9 1)⟩,Z934,(R u98 Z1932 98),Z3010⟩,⟨⟨Z396,Z4058,Z396,Z396⟩,Z1182,(R u34 Z2126 34),Z3385⟩,⟨⟨Z556,(R Z4125 u109 109),Z556,Z556⟩,(R (R Z1366 u31 31) u59 59),Z2339,Z3726⟩,⟨Z779,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2691,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4010,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3091⟩,⟨⟨(R u1 Z426 1),Z4074,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1217,Z2174,Z3500⟩,⟨⟨Z613,Z4143,Z613,Z613⟩,Z1404,(R Z2457 u47 47),Z3789⟩,⟨Z795,(R u98 Z1732 98),Z2753,Z3937⟩⟩,⟨⟨⟨Z187,Z4026,Z187,Z187⟩,Z1048,Z2039,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z498,Z4093,Z498,Z498⟩,Z1239,Z2231,Z3577⟩,⟨⟨Z646,Z4159,Z646,Z646⟩,Z1438,Z2538,Z3858⟩,⟨Z817,Z1790,(R (R Z2883 u55 55) u64 64),Z3955⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4042,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u18 Z1089 18),Z2058,Z3317⟩,⟨⟨Z529,Z4109,Z529,Z529⟩,(R u18 Z1299 18),Z2269,Z3642⟩,⟨(R Z718 u94 94),(R (R Z1498 u94 94) u125 125),(R u123 Z2622 123),Z3902⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1838 98),(R u123 Z2941 123),(R Z3971 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,Z941,(R u98 Z1942 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R Z402 u71 71),Z4062,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1192,(R u34 Z2137 34),Z3445⟩,⟨⟨Z564,(R Z4129 u109 109),Z564,Z564⟩,(R u123 Z1371 123),Z2367,Z3756⟩,⟨Z783,(R u34 (R u1 Z1663 1) 34),Z2697,Z3925⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4014,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),Z2016,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4078,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1224,(R (R Z2195 u47 47) u59 59),Z3524⟩,⟨⟨Z617,Z4147,Z617,Z617⟩,Z1414,Z2472,Z3817⟩,⟨Z805,(R u98 Z1739 98),Z2783,Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4030,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1058,Z2043,Z3177⟩,⟨⟨Z512,Z4097,Z512,Z512⟩,Z1267,Z2240,Z3613⟩,⟨⟨Z656,Z4163,Z656,Z656⟩,Z1443,(R u34 (R u18 Z2560 18) 34),Z3863⟩,⟨Z821,Z1799,Z2901,Z3959⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4046,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u82 Z1109 82),Z2064,Z3323⟩,⟨⟨Z539,Z4113,Z539,Z539⟩,(R u18 Z1308 18),(R u61 Z2282 61),Z3680⟩,⟨Z724,Z1512,(R u123 Z2640 123),Z3906⟩,⟨(R u82 Z901 82),Z1852,(R u123 Z2953 123),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3998 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,Z951,(R u98 Z1949 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z406,Z4066,Z406,Z406⟩,Z1202,(R u98 Z2152 98),Z3465⟩,⟨⟨Z590,Z4133,Z590,Z590⟩,(R Z1388 u95 95),Z2371,Z3762⟩,⟨Z787,(R u98 (R u65 Z1689 65) 98),Z2733,Z3929⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4018,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1007 82),Z2021,Z3113⟩,⟨⟨(R u65 Z450 65),Z4082,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1228,(R u123 Z2216 123),Z3542⟩,⟨⟨Z628,Z4151,Z628,Z628⟩,Z1425,(R (R Z2484 u111 111) u128 128),Z3829⟩,⟨Z809,Z1754,Z2794,Z3946⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4034,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1069,Z2047,Z3195⟩,⟨⟨Z518,Z4101,Z518,Z518⟩,Z1280,Z2250,Z3618⟩,⟨⟨(R Z670 u109 109),Z4167,(R Z670 u109 109),(R Z670 u109 109)⟩,(R u61 Z1454 61),(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z825,(R u34 Z1811 34),(R (R Z2909 u119 119) u128 128),Z3963⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4050,(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1126 u94 94),Z2077,Z3328⟩,⟨⟨Z544,Z4117,Z544,Z544⟩,(R u82 Z1328 82),(R u61 Z2295 61),Z3691⟩,⟨(R (R Z771 u71 71) u95 95),Z1606,Z2653,Z3912⟩,⟨(R u82 Z907 82),Z1877,Z2977,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4006,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z964,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R u1 Z420 1),Z4070,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1213,(R u98 Z2160 98),Z3493⟩,⟨⟨Z598,Z4137,Z598,Z598⟩,Z1399,(R Z2380 u109 109),Z3773⟩,⟨Z791,(R u34 Z1723 34),(R (R Z2748 u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨Z172,Z4022,Z172,Z172⟩,Z1021,Z2029,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z486,Z4086,Z486,Z486⟩,Z1232,Z2226,Z3560⟩,⟨⟨Z633,Z4155,Z633,Z633⟩,Z1432,Z2488,Z3842⟩,⟨Z813,Z1777,Z2805,Z3950⟩⟩,⟨⟨⟨Z288,Z4038,Z288,Z288⟩,Z1076,Z2054,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z522,Z4105,Z522,Z522⟩,(R u18 Z1290 18),Z2265,Z3633⟩,⟨Z704,Z1490,(R (R Z2615 u55 55) u59 59),Z3897⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),(R u61 Z2918 61),Z3967⟩⟩,⟨⟨⟨Z353,Z4054,Z353,Z353⟩,(R (R Z1177 u95 95) u119 119),(R Z2112 u109 109),Z3339⟩,⟨⟨Z548,Z4121,Z548,Z548⟩,Z1341,Z2331,Z3719⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R (R Z1631 u31 31) u64 64),Z2679,Z3916⟩,⟨(R u82 Z914 82),(R Z1903 u109 109),Z2998,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3991,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z935,(R u98 Z1936 98),Z3013⟩,⟨⟨Z399,Z4059,Z399,Z399⟩,Z1186,(R u34 Z2128 34),Z3434⟩,⟨⟨Z561,(R Z4126 u109 109),Z561,Z561⟩,(R (R Z1367 u31 31) u59 59),Z2342,Z3733⟩,⟨Z780,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2692,Z3922⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4011,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),Z2011,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4075,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1218,Z2185,Z3506⟩,⟨⟨Z614,Z4144,Z614,Z614⟩,Z1407,(R (R Z2458 u47 47) u64 64),Z3791⟩,⟨Z796,(R u98 Z1735 98),Z2778,Z3938⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4027,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1051,Z2040,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z501,Z4094,Z501,Z501⟩,Z1247,Z2233,Z3578⟩,⟨⟨Z647,Z4160,Z647,Z647⟩,Z1439,Z2539,Z3860⟩,⟨Z818,Z1791,(R (R Z2884 u55 55) u64 64),Z3956⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4043,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u18 Z1094 18),Z2059,Z3318⟩,⟨⟨Z530,Z4110,Z530,Z530⟩,(R u18 Z1303 18),Z2270,Z3649⟩,⟨(R Z720 u94 94),(R (R Z1499 u95 95) u125 125),Z2624,Z3903⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),(R u123 Z2942 123),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3995,(R u65 Z27 65),(R u65 Z27 65)⟩,Z948,(R u98 Z1943 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R Z403 u71 71),Z4063,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1197,(R u98 Z2145 98),Z3460⟩,⟨⟨Z565,(R Z4130 u109 109),Z565,Z565⟩,(R u123 Z1377 123),Z2368,Z3758⟩,⟨Z784,(R u34 (R u1 Z1666 1) 34),Z2700,Z3926⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4015,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),Z2017,(R u123 Z3099 123)⟩,⟨⟨(R u65 Z446 65),Z4079,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1225,(R (R Z2196 u47 47) u59 59),Z3536⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1421,Z2476,Z3823⟩,⟨Z806,(R u98 Z1740 98),Z2787,Z3943⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4031,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1063,Z2044,(R u61 Z3183 61)⟩,⟨⟨Z513,Z4098,Z513,Z513⟩,Z1268,Z2241,Z3614⟩,⟨⟨Z658,Z4164,Z658,Z658⟩,Z1444,(R u34 (R u18 Z2561 18) 34),Z3864⟩,⟨Z822,(R u34 Z1800 34),Z2904,Z3960⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4047,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u82 Z1114 82),Z2065,Z3324⟩,⟨⟨Z541,(R Z4114 u109 109),Z541,Z541⟩,(R u82 Z1316 82),(R u61 Z2284 61),Z3683⟩,⟨(R u7 Z735 7),Z1514,(R Z2643 u119 119),Z3907⟩,⟨(R u82 Z902 82),Z1854,(R u123 Z2954 123),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,Z960,(R u98 Z1950 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u1 Z411 1),Z4067,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1210,(R u98 Z2154 98),Z3467⟩,⟨⟨Z594,Z4134,Z594,Z594⟩,Z1394,Z2374,Z3763⟩,⟨Z788,(R u98 (R u65 Z1692 65) 98),Z2736,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4019,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1008 82),Z2025,(R Z3123 u128 128)⟩,⟨⟨Z460,(R Z4083 u109 109),Z460,Z460⟩,Z1229,(R Z2218 u111 111),Z3543⟩,⟨⟨Z630,Z4152,Z630,Z630⟩,Z1426,(R (R Z2485 u111 111) u128 128),Z3830⟩,⟨Z810,Z1763,Z2799,Z3947⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4035,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1070,Z2051,Z3220⟩,⟨⟨Z519,Z4102,Z519,Z519⟩,Z1282,Z2254,Z3619⟩,⟨Z671,(R u61 Z1457 61),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨Z829,(R u34 Z1813 34),(R (R Z2910 u119 119) u128 128),Z3964⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4051,(R u7 Z319 7),(R u7 Z319 7)⟩,Z1129,Z2089,Z3333⟩,⟨⟨Z545,Z4118,Z545,Z545⟩,(R u82 Z1329 82),(R Z2298 u47 47),Z3706⟩,⟨(R (R Z772 u71 71) u111 111),(R (R Z1628 u31 31) u64 64),Z2655,Z3913⟩,⟨(R u82 Z909 82),Z1881,Z2990,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4007,(R u1 Z92 1),(R u1 Z92 1)⟩,Z966,(R (R Z2006 u71 71) u111 111),(R u123 Z3068 123)⟩,⟨⟨(R u1 Z421 1),Z4071,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1214,(R u98 Z2161 98),Z3495⟩,⟨⟨Z605,Z4138,Z605,Z605⟩,Z1400,Z2435,Z3774⟩,⟨Z792,(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),Z3934⟩⟩,⟨⟨⟨Z175,Z4023,Z175,Z175⟩,Z1023,Z2030,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z489,Z4090,Z489,Z489⟩,Z1233,Z2228,Z3561⟩,⟨⟨Z634,Z4156,Z634,Z634⟩,Z1433,Z2513,Z3848⟩,⟨Z814,Z1778,Z2859,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4039,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1081 18),Z2055,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z524,Z4106,Z524,Z524⟩,(R u18 Z1293 18),Z2266,Z3635⟩,⟨Z706,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3899⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),(R u61 Z2919 61),Z3968⟩⟩,⟨⟨⟨(R u7 Z359 7),(R Z4055 u109 109),(R u7 Z359 7),(R u7 Z359 7)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z2115 u109 109),Z3352⟩,⟨⟨Z550,Z4122,Z550,Z550⟩,Z1355,Z2332,Z3721⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1649,Z2680,Z3917⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1911 34),Z3001,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3992,(R u65 Z24 65),(R u65 Z24 65)⟩,Z938,(R u98 Z1937 98),Z3015⟩,⟨⟨(R Z400 u71 71),Z4060,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1190,(R u34 Z2131 34),Z3437⟩,⟨⟨Z562,(R Z4127 u109 109),Z562,Z562⟩,Z1369,Z2344,Z3735⟩,⟨Z781,(R (R Z1657 u95 95) u128 128),Z2693,Z3923⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4012,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z981 18),Z2013,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4076,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1222,(R (R Z2191 u47 47) u59 59),Z3517⟩,⟨⟨Z615,Z4145,Z615,Z615⟩,Z1412,(R (R Z2459 u47 47) u64 64),Z3792⟩,⟨Z797,(R u98 Z1736 98),Z2781,Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4028,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1053,Z2041,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R Z509 u66 66),Z4095,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1260,Z2235,Z3579⟩,⟨⟨Z650,Z4161,Z650,Z650⟩,Z1440,(R u34 (R u18 Z2551 18) 34),Z3861⟩,⟨Z819,Z1794,Z2897,Z3957⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4044,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u82 Z1103 82),Z2060,Z3319⟩,⟨⟨Z531,Z4111,Z531,Z531⟩,(R u18 Z1305 18),Z2271,Z3665⟩,⟨(R Z721 u94 94),Z1503,(R u123 Z2634 123),Z3904⟩,⟨(R u18 Z894 18),(R u98 Z1840 98),Z2947,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3996,(R u65 Z28 65),(R u65 Z28 65)⟩,Z949,(R u98 Z1944 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R Z404 u71 71),Z4064,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1199,(R u98 Z2148 98),Z3463⟩,⟨⟨Z575,(R Z4131 u109 109),Z575,Z575⟩,Z1381,Z2369,Z3760⟩,⟨Z785,(R u34 (R u1 Z1668 1) 34),(R u61 Z2705 61),Z3927⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4016,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),Z2019,(R u123 Z3100 123)⟩,⟨⟨(R u65 Z447 65),Z4080,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1226,Z2211,Z3539⟩,⟨⟨Z621,Z4149,Z621,Z621⟩,Z1423,Z2479,Z3826⟩,⟨Z807,(R u98 (R Z1745 u66 66) 98),Z2788,Z3944⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4032,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1064,Z2045,(R u61 Z3184 61)⟩,⟨⟨Z515,Z4099,Z515,Z515⟩,Z1273,Z2242,Z3616⟩,⟨⟨(R Z666 u109 109),Z4165,(R Z666 u109 109),(R Z666 u109 109)⟩,Z1445,(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨Z823,(R u34 Z1803 34),(R (R Z2906 u119 119) u128 128),Z3961⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4048,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u82 Z1115 82),Z2068,Z3325⟩,⟨⟨Z542,Z4115,Z542,Z542⟩,(R u82 Z1322 82),(R u61 Z2286 61),Z3684⟩,⟨(R (R Z747 u31 31) u47 47),Z1516,Z2647,(R Z3908 u109 109)⟩,⟨(R u82 Z903 82),Z1866,(R Z2963 u125 125),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4000,(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,Z1958,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u1 Z414 1),Z4068,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1211,(R u98 Z2157 98),Z3488⟩,⟨⟨Z595,Z4135,Z595,Z595⟩,Z1395,Z2375,Z3764⟩,⟨Z789,(R u98 (R u65 Z1694 65) 98),Z2745,Z3931⟩⟩,⟨⟨⟨Z158,Z4020,Z158,Z158⟩,(R u82 Z1009 82),Z2027,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z471,(R Z4084 u109 109),Z471,Z471⟩,Z1230,Z2223,Z3553⟩,⟨⟨Z631,Z4153,Z631,Z631⟩,Z1427,(R (R Z2486 u111 111) u128 128),Z3831⟩,⟨Z811,Z1768,Z2802,Z3948⟩⟩,⟨⟨⟨Z275,Z4036,Z275,Z275⟩,Z1072,Z2052,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z520,Z4103,Z520,Z520⟩,Z1285,Z2261,Z3620⟩,⟨Z701,(R u61 Z1465 61),Z2594,Z3895⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),Z2912,Z3965⟩⟩,⟨⟨⟨(R u7 Z320 7),Z4052,(R u7 Z320 7),(R u7 Z320 7)⟩,(R (R Z1151 u31 31) u55 55),Z2093,Z3335⟩,⟨⟨Z546,Z4119,Z546,Z546⟩,(R u82 Z1334 82),Z2329,Z3716⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1629 u31 31) u64 64),Z2664,Z3914⟩,⟨(R u82 Z910 82),Z1894,Z2992,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4008,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z967,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3071⟩,⟨⟨(R u1 Z423 1),Z4072,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1215,(R u98 Z2163 98),Z3496⟩,⟨⟨Z607,Z4139,Z607,Z607⟩,Z1401,Z2446,Z3784⟩,⟨Z793,(R u98 Z1730 98),(R Z2751 u125 125),Z3935⟩⟩,⟨⟨⟨Z184,(R Z4024 u109 109),Z184,Z184⟩,Z1027,Z2031,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z491,Z4091,Z491,Z491⟩,Z1234,Z2229,Z3572⟩,⟨⟨Z643,Z4157,Z643,Z643⟩,Z1436,Z2525,Z3849⟩,⟨Z815,Z1779,(R (R Z2880 u55 55) u64 64),Z3952⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4040 u109 109),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1083 18),Z2056,(R (R Z3228 u94 94) u125 125)⟩,⟨⟨Z525,Z4107,Z525,Z525⟩,(R u18 Z1296 18),Z2267,Z3639⟩,⟨Z712,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3900⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1836 98),(R u61 Z2931 61),Z3969⟩⟩,⟨⟨⟨Z391,Z4056,Z391,Z391⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2117,Z3355⟩,⟨⟨Z551,Z4123,Z551,Z551⟩,(R (R Z1363 u31 31) u59 59),Z2333,Z3722⟩,⟨Z777,(R (R Z1653 u94 94) u95 95),Z2683,Z3918⟩,⟨Z917,(R u34 Z1917 34),Z3003,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,Z940,(R u98 Z1938 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R Z401 u71 71),Z4061,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1191,(R u34 Z2134 34),Z3439⟩,⟨⟨Z563,(R Z4128 u109 109),Z563,Z563⟩,Z1370,Z2345,Z3741⟩,⟨Z782,Z1659,Z2696,Z3924⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4013,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z982 18),Z2014,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4077,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1223,(R (R Z2193 u47 47) u59 59),Z3521⟩,⟨⟨Z616,Z4146,Z616,Z616⟩,Z1413,(R (R Z2460 u47 47) u64 64),Z3813⟩,⟨Z804,(R u98 Z1737 98),Z2782,Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4029,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1057,Z2042,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨(R Z510 u66 66),Z4096,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1262,Z2236,Z3602⟩,⟨⟨Z652,Z4162,Z652,Z652⟩,Z1442,(R u34 (R u18 Z2557 18) 34),Z3862⟩,⟨Z820,Z1796,Z2898,Z3958⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4045,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u82 Z1108 82),Z2063,Z3321⟩,⟨⟨Z532,Z4112,Z532,Z532⟩,(R u18 Z1306 18),Z2273,Z3670⟩,⟨(R Z723 u94 94),Z1504,(R u123 Z2635 123),Z3905⟩,⟨(R u18 (R Z900 u2 2) 18),Z1850,(R u123 Z2952 123),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3997 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,Z950,(R u98 Z1948 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z405,Z4065,Z405,Z405⟩,Z1200,(R u98 Z2151 98),Z3464⟩,⟨⟨Z588,(R Z4132 u109 109),Z588,Z588⟩,(R u123 Z1383 123),Z2370,Z3761⟩,⟨Z786,(R u34 (R u1 Z1669 1) 34),Z2732,Z3928⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4017,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z999 82),Z2020,(R u123 Z3101 123)⟩,⟨⟨(R u65 Z449 65),Z4081,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1227,(R u123 Z2212 123),Z3540⟩,⟨⟨Z622,Z4150,Z622,Z622⟩,Z1424,(R (R Z2482 u111 111) u128 128),Z3828⟩,⟨Z808,Z1746,Z2793,Z3945⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4033,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1065,Z2046,(R u61 Z3187 61)⟩,⟨⟨Z517,Z4100,Z517,Z517⟩,Z1274,Z2247,Z3617⟩,⟨⟨(R Z669 u109 109),Z4166,(R Z669 u109 109),(R Z669 u109 109)⟩,Z1447,(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨Z824,(R u34 Z1810 34),(R (R Z2907 u119 119) u128 128),Z3962⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4049,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u82 Z1121 82),Z2076,Z3327⟩,⟨⟨Z543,Z4116,Z543,Z543⟩,(R u82 Z1323 82),(R u61 Z2293 61),Z3686⟩,⟨Z751,Z1525,Z2652,Z3909⟩,⟨(R u82 Z906 82),Z1867,Z2965,Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4005,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z962,(R (R Z1979 u47 47) u55 55),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u1 Z415 1),(R Z4069 u109 109),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1212,(R u98 Z2158 98),Z3489⟩,⟨⟨Z597,Z4136,Z597,Z597⟩,Z1398,(R Z2377 u109 109),Z3765⟩,⟨Z790,(R u98 (R u65 Z1695 65) 98),(R (R Z2747 u119 119) u125 125),Z3932⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4021,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1011 82),Z2028,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z472,Z4085,Z472,Z472⟩,Z1231,Z2224,Z3559⟩,⟨⟨Z632,Z4154,Z632,Z632⟩,Z1428,(R Z2487 u128 128),Z3832⟩,⟨Z812,Z1769,Z2804,Z3949⟩⟩,⟨⟨⟨Z287,Z4037,Z287,Z287⟩,Z1075,Z2053,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z521,(R Z4104 u109 109),Z521,Z521⟩,Z1288,Z2262,Z3632⟩,⟨Z702,(R u61 Z1466 61),Z2604,Z3896⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R u61 Z2917 61),Z3966⟩⟩,⟨⟨⟨(R u7 Z322 7),Z4053,(R u7 Z322 7),(R u7 Z322 7)⟩,Z1156,Z2100,Z3337⟩,⟨⟨Z547,Z4120,Z547,Z547⟩,(R Z1337 u94 94),Z2330,Z3718⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R (R Z1630 u31 31) u64 64),Z2678,Z3915⟩,⟨(R u82 Z912 82),(R Z1900 u109 109),Z2997,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4009,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z969,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3086⟩,⟨⟨(R u1 Z424 1),Z4073,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1216,Z2170,Z3498⟩,⟨⟨Z612,Z4140,Z612,Z612⟩,Z1403,(R (R Z2456 u47 47) u64 64),Z3787⟩,⟨Z794,(R u98 Z1731 98),(R (R Z2752 u119 119) u125 125),Z3936⟩⟩,⟨⟨⟨Z185,Z4025,Z185,Z185⟩,Z1039,Z2033,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z497,Z4092,Z497,Z497⟩,Z1235,Z2230,Z3575⟩,⟨⟨Z645,Z4158,Z645,Z645⟩,Z1437,Z2537,Z3854⟩,⟨Z816,Z1789,(R (R Z2881 u55 55) u64 64),Z3954⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4041,(R u7 Z302 7),(R u7 Z302 7)⟩,(R u18 Z1087 18),Z2057,(R (R Z3229 u94 94) u128 128)⟩,⟨⟨Z528,Z4108,Z528,Z528⟩,(R u18 Z1297 18),Z2268,Z3641⟩,⟨Z715,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3901⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),(R u123 Z2940 123),Z3970⟩⟩,⟨⟨⟨Z395,Z4057,Z395,Z395⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u34 Z2125 34),Z3384⟩,⟨⟨Z555,(R Z4124 u109 109),Z555,Z555⟩,(R (R Z1364 u31 31) u59 59),Z2338,Z3724⟩,⟨Z778,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2690,Z3919⟩,⟨Z922,(R u34 Z1922 34),Z3004,Z3987⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
