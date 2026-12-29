import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12416589993) (lf 13960339658) (lf 3342675)) (node (lf 114910844559501) (lf 797232803100295312) (lf 118211594469526) (lf 100065759117336)) (node (lf 84626873552489231146975240) (lf 101717107974297) (lf 860263) (lf 84626873552489231146975240)) (node (lf 8117288054694580748428) (lf 12027736546106405347334) (lf 25636356158) (lf 8117288054694580748428))) (node (node (lf 84122371432583) (lf 129204361732267) (lf 63227757764691) (lf 3408231)) (node (lf 12013707411) (lf 133603213615283) (lf 12765570287955624935450) (lf 102265185058846)) (node (lf 7969822190145161560200) (lf 103916399648939) (lf 129758144512170) (lf 7969822190145161560200)) (node (lf 18144022470681) (lf 14564270279) (lf 3473689) (lf 18144022470681))) (node (node (lf 13624369291) (lf 12684992683) (lf 1089988771796639890) (lf 3359091)) (node (lf 30238650343447) (lf 12148170901) (lf 121510666338508) (lf 128655075131446)) (node (lf 102814874558611) (lf 12685107373) (lf 202317387923504) (lf 102814874558611)) (node (lf 1482921) (lf 129206509478091) (lf 3391789) (lf 1482921))) (node (node (lf 5301739531) (lf 96768768688294) (lf 1761367) (lf 3359103)) (node (lf 118207768879239) (lf 101717107859607) (lf 15705358563) (lf 1917034)) (node (lf 8043618171440365453450) (lf 1548449) (lf 958579) (lf 8043618171440365453450)) (node (lf 100617059360903) (lf 14027432139) (lf 3440955) (lf 100617059360903)))) (node (node (node (lf 9799024774) (lf 15637881001) (lf 5436465229) (lf 3473751)) (node (lf 936836693155217544) (lf 63225878454323) (lf 5973401625) (lf 1245208)) (node (lf 119307280507029) (lf 12416622745) (lf 860201) (lf 119307280507029)) (node (lf 8117414157133615890572) (lf 118210990497927) (lf 3227907) (lf 8117414157133615890572))) (node (node (lf 110511187435657) (lf 129205167055019) (lf 12470404365078758055954) (lf 3359083)) (node (lf 14161207443) (lf 133602945163411) (lf 990912328639266970) (lf 1294366)) (node (lf 32437539397643) (lf 103366643826858) (lf 893035) (lf 32437539397643)) (node (lf 88521357631641) (lf 15638077641) (lf 3490079) (lf 88521357631641))) (node (node (lf 86321394720907) (lf 11879686285) (lf 6241820755) (lf 3252619)) (node (lf 47832447000599) (lf 16443187381) (lf 6376087639) (lf 126456320278586)) (node (lf 120409073885339) (lf 12685058205) (lf 64329148424243) (lf 120409073885339)) (node (lf 30239724216359) (lf 129206375243915) (lf 3522863) (lf 30239724216359))) (node (node (lf 3154370577) (lf 11745444006) (lf 52232641372183) (lf 3473791)) (node (lf 118209782145171) (lf 101167352037526) (lf 57731273482279) (lf 118209782145171)) (node (lf 51129505521691) (lf 1450145) (lf 16443654356) (lf 51129505521691)) (node (lf 819750800968704134) (lf 14832771277) (lf 3350935) (lf 819750800968704134)))) (node (node (node (lf 581639) (lf 32438747504683) (lf 114912858316945) (lf 3473755)) (node (lf 7674638256168252833928) (lf 63225878437907) (lf 119311441666201) (lf 100066027552796)) (node (lf 101715094446217) (lf 33539064487979) (lf 59930565173291) (lf 101715094446217)) (node (lf 2080595991) (lf 127008023044231) (lf 3350935) (lf 2080595991))) (node (node (lf 1138699) (lf 1053944579064430763) (lf 118211795902611) (lf 3539307)) (node (lf 86321931657363) (lf 1089973376486105234) (lf 1810525) (lf 119858445107246)) (node (lf 50029859659795) (lf 102816283967642) (lf 893005) (lf 50029859659795)) (node (lf 10805829785) (lf 15638012041) (lf 3195173) (lf 10805829785))) (node (node (lf 112710479093899) (lf 15906218125) (lf 14832804051) (lf 3473785)) (node (lf 47832447049751) (lf 31339772796951) (lf 6376054815) (lf 126457662455886)) (node (lf 120407194820747) (lf 4228341807) (lf 1666395090623021106) (lf 120407194820747)) (node (lf 56628540203047) (lf 129207314768011) (lf 3359031) (lf 56628540203047))) (node (node (lf 5301854219) (lf 3288719377) (lf 12617996332616565440534) (lf 100065222246416)) (node (lf 118209782145159) (lf 3825655861) (lf 1612345298024710182) (lf 118209782145159)) (node (lf 121506840682651) (lf 1745097) (lf 206715971502136) (lf 121506840682651)) (node (lf 1384489) (lf 14832738445) (lf 3342661) (lf 1384489)))) (node (node (node (lf 11208417415) (lf 10994520702001000833034) (lf 114912791167120) (lf 3162467)) (node (lf 5570256915) (lf 102816619602099) (lf 51133398278171) (lf 1277980)) (node (lf 6789122479188201341064) (lf 11584834534455804051498) (lf 1630362445917274154) (lf 6789122479188201341064)) (node (lf 10738720922) (lf 5973286983) (lf 3514795) (lf 10738720922))) (node (node (lf 10403029131) (lf 4094009387) (lf 120410953375891) (lf 3441009)) (node (lf 954862087250813074) (lf 4094074931) (lf 6241820701) (lf 117659958689846)) (node (lf 87421711769747) (lf 4094124061) (lf 15906717868) (lf 87421711769747)) (node (lf 10805813393) (lf 50033081278475) (lf 3211559) (lf 10805813393))) (node (node (lf 112711552966797) (lf 3288719403) (lf 16443449557) (lf 3391869)) (node (lf 87421443301511) (lf 11437260579666835849238) (lf 194620672491619) (lf 1785946)) (node (lf 6862900449933387776138) (lf 4228243487) (lf 134156727763122) (lf 6862900449933387776138)) (node (lf 96218610196615) (lf 6241755211) (lf 3522871) (lf 96218610196615))) (node (node (lf 1187857) (lf 11879702697) (lf 118211661586583) (lf 1179664)) (node (lf 7896026205551422750854) (lf 3825639449) (lf 1044962122311188646) (lf 7896026205551422750854)) (node (lf 103914386137229) (lf 56630687899719) (lf 208914994790460) (lf 103914386137229)) (node (lf 11879653543) (lf 5436465227) (lf 3162443) (lf 11879653543))))) (node (node (node (node (lf 1138823) (lf 11879653513) (lf 13960339654) (lf 3359063)) (node (lf 114910844559497) (lf 1466419) (lf 1777753) (lf 113259898847256)) (node (lf 84628054252200188107210772) (lf 12416639145) (lf 7047274569) (lf 84628054252200188107210772)) (node (lf 8117414157133615939732) (lf 118211393167559) (lf 3162371) (lf 8117414157133615939732))) (node (node (lf 92919001325703) (lf 102815948431499) (lf 63228026216531) (lf 3424615)) (node (lf 14161191059) (lf 133602810945683) (lf 12765570287405265141786) (lf 113260301500446)) (node (lf 1269787) (lf 103916399648923) (lf 129758144315562) (lf 1269787)) (node (lf 18144022470673) (lf 15638012103) (lf 3522841) (lf 18144022470673))) (node (node (lf 13624500363) (lf 11611234445) (lf 1089990970819895442) (lf 3391859)) (node (lf 47830836387863) (lf 16443154611) (lf 121510666338460) (lf 113262180548666)) (node (lf 120407060603027) (lf 12685107357) (lf 202317119488048) (lf 120407060603027)) (node (lf 1482925) (lf 113813212455051) (lf 3408175) (lf 1482925))) (node (node (lf 2080514055) (lf 96768768688294) (lf 52232775721043) (lf 3383707)) (node (lf 118209782161559) (lf 100617327796375) (lf 16242229475) (lf 1982578)) (node (lf 8043618172539877081226) (lf 12416589985) (lf 958549) (lf 8043618172539877081226)) (node (lf 127005875364007) (lf 14832738507) (lf 3473723) (lf 127005875364007)))) (node (node (node (lf 1105927) (lf 15637749897) (lf 5436465169) (lf 3490135)) (node (lf 936845489248239752) (lf 32439284424723) (lf 5973385241) (lf 126454038577176)) (node (lf 101715094462601) (lf 12416524441) (lf 15638249672) (lf 101715094462601)) (node (lf 1302559) (lf 127008023109831) (lf 3260675) (lf 1302559))) (node (node (lf 110512261177481) (lf 129204361715851) (lf 12470512453668838203410) (lf 3391851)) (node (lf 12013756563) (lf 133603213598867) (lf 120960977617050) (lf 126454441230366)) (node (lf 50029725442059) (lf 103366643826842) (lf 7315742797) (lf 50029725442059)) (node (lf 88521357631633) (lf 14027399305) (lf 3522847) (lf 88521357631633))) (node (node (lf 95117487743115) (lf 15906250925) (lf 7852433491) (lf 3375481)) (node (lf 30238650327059) (lf 16443220149) (lf 6376087631) (lf 128655343566906)) (node (lf 102815008776339) (lf 12684992669) (lf 1666395641519816786) (lf 102815008776339)) (node (lf 56628003282983) (lf 129207314800843) (lf 3162419) (lf 56628003282983))) (node (node (lf 5301854225) (lf 1450033) (lf 12617996333166656897094) (lf 3506559)) (node (lf 100615985488007) (lf 100617260679318) (lf 1612345848116297798) (lf 100615985488007)) (node (lf 33537051025429) (lf 103366442483872) (lf 16443408564) (lf 33537051025429)) (node (lf 1035923583082487942) (lf 15906513101) (lf 3547567) (lf 1035923583082487942)))) (node (node (node (lf 10134560903) (lf 58827831877675) (lf 114912858284177) (lf 3490139)) (node (lf 1204243) (lf 11289668611578937106450) (lf 119311374647496) (lf 102265050841116)) (node (lf 119309428007061) (lf 33539064487963) (lf 59930564976683) (lf 119309428007061)) (node (lf 86441664369572614550798358) (lf 963883583378350214) (lf 3416479) (lf 86441664369572614550798358))) (node (node (lf 221195) (lf 1053937981860438154) (lf 133605361361107) (lf 3285391)) (node (lf 99516339658901) (lf 1089973376620322962) (lf 6241869909) (lf 1425454)) (node (lf 32437673615371) (lf 1548349) (lf 892973) (lf 32437673615371)) (node (lf 10805829777) (lf 8560262142083443769480) (lf 3260709) (lf 10805829777))) (node (node (lf 95118293082253) (lf 8707709976289488486540) (lf 16443416787) (lf 3187075)) (node (lf 87421443301523) (lf 30239992635415) (lf 6375989279) (lf 128656685744206)) (node (lf 120409073901723) (lf 4228341791) (lf 133605898215603) (lf 120409073901723)) (node (lf 56628540137479) (lf 981897982156300426) (lf 3408183) (lf 56628540137479))) (node (node (lf 3154370567) (lf 3288670225) (lf 119311441748167) (lf 102264245534736)) (node (lf 6715326495144419672198) (lf 31339772715033) (lf 127008828350631) (lf 6715326495144419672198)) (node (lf 103914386186389) (lf 1745101) (lf 206715971371064) (lf 103914386186389)) (node (lf 3825541159) (lf 15906480269) (lf 3211591) (lf 3825541159)))) (node (node (node (lf 13355901063) (lf 10994736874783114616842) (lf 114912656949392) (lf 3309923)) (node (lf 5570453523) (lf 100617462112403) (lf 51133398212635) (lf 128653330300956)) (node (lf 7969714099905612644488) (lf 11584834534455804051482) (lf 1630361895557480490) (lf 7969714099905612644488)) (node (lf 10738720918) (lf 5973352521) (lf 3547567) (lf 10738720918))) (node (node (lf 11476770955) (lf 4094042157) (lf 133605092909203) (lf 3457393)) (node (lf 954862087519248530) (lf 4094107701) (lf 6241755165) (lf 119858981978166)) (node (lf 87421711769739) (lf 4094074909) (lf 15906472108) (lf 87421711769739)) (node (lf 10805780625) (lf 12175256455500821782538) (lf 3244331) (lf 10805780625))) (node (node (lf 918828891648401546) (lf 3154468903) (lf 14564368533) (lf 3416479)) (node (lf 100615985504407) (lf 11437260579116744491030) (lf 194621209362531) (lf 126458467762266)) (node (lf 8043492070650799079562) (lf 1548473) (lf 1099011914909499570) (lf 8043492070650799079562)) (node (lf 127005338443943) (lf 7315497035) (lf 3211577) (lf 127005338443943))) (node (node (lf 5435957261) (lf 11879702673) (lf 118761685926086) (lf 126453501706256)) (node (lf 1253401) (lf 3825541145) (lf 127558852591782) (lf 1253401)) (node (lf 121506572181645) (lf 56630687948871) (lf 208914994659388) (lf 121506572181645)) (node (lf 12416524455) (lf 12322848423588720623686) (lf 3342667) (lf 12416524455))))) (node (node (node (node (lf 1204359) (lf 15637815465) (lf 13893189830) (lf 3408215)) (node (lf 114910844690577) (lf 32439284441139) (lf 5973401685) (lf 117657945423896)) (node (lf 84122774184073) (lf 12416639129) (lf 7047274537) (lf 84122774184073)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 3187075) (lf 8117414157133615939724))) (node (node (lf 110511187370119) (lf 129205167038635) (lf 50033618214931) (lf 3457383)) (node (lf 10403111059) (lf 102816619585683) (lf 120410684874907) (lf 117658348077086)) (node (lf 32437673631771) (lf 103916399583387) (lf 129207784521898) (lf 32437673631771)) (node (lf 18144022437905) (lf 13490512009) (lf 3408159) (lf 18144022437905))) (node (node (lf 909820593553113227) (lf 15906218155) (lf 1744981) (lf 3424627)) (node (lf 30238247673863) (lf 12685090997) (lf 121510666272924) (lf 119859250413626)) (node (lf 102814874558603) (lf 103916399665309) (lf 1990771) (lf 102814874558603)) (node (lf 12081004712) (lf 129207314784459) (lf 3440943) (lf 12081004712))) (node (node (lf 3154255879) (lf 11812593834) (lf 52232775720983) (lf 3408255)) (node (lf 100615985488019) (lf 101167352135846) (lf 16242262243) (lf 100615985488019)) (node (lf 1286173) (lf 1515697) (lf 958517) (lf 1286173)) (node (lf 127005338427527) (lf 15906480331) (lf 3506491) (lf 127005338427527)))) (node (node (node (lf 188423) (lf 8560118009301034123400) (lf 5436448785) (lf 3359067)) (node (lf 936845490254913676) (lf 63225878470707) (lf 5973286937) (lf 128653061865496)) (node (lf 119307280507017) (lf 833265998702641304) (lf 15638003880) (lf 119307280507017)) (node (lf 2214846491) (lf 118211393151111) (lf 3293443) (lf 2214846491))) (node (node (lf 900812294115631238) (lf 129205167022219) (lf 120410953392339) (lf 3441003)) (node (lf 14161240211) (lf 837769598330101906) (lf 120960977551514) (lf 128653464518686)) (node (lf 50031738724379) (lf 103366643761306) (lf 7315742765) (lf 50031738724379)) (node (lf 10805829789) (lf 15638143177) (lf 3277089) (lf 10805829789))) (node (node (lf 112709673787531) (lf 12684992653) (lf 6241853525) (lf 3424633)) (node (lf 47830836371475) (lf 9002857885867424759956) (lf 6376087583) (lf 119860592590926)) (node (lf 120407194820755) (lf 851282596235411612) (lf 1666395641519816754) (lf 120407194820755)) (node (lf 56628540153895) (lf 120410416439435) (lf 3277107) (lf 56628540153895))) (node (node (lf 5301985297) (lf 3288719405) (lf 12617996333166656897046) (lf 3539327)) (node (lf 118208171532423) (lf 1515577) (lf 1612345848116297766) (lf 118208171532423)) (node (lf 51129237069845) (lf 178126521466952) (lf 7047159865) (lf 51129237069845)) (node (lf 1035927981128999046) (lf 14027432077) (lf 3178821) (lf 1035927981128999046)))) (node (node (node (lf 11208302727) (lf 32438747488267) (lf 114912791199944) (lf 3318163)) (node (lf 5570224147) (lf 11289920813158069854226) (lf 119311240331416) (lf 113260167282716)) (node (lf 119307817394313) (lf 33539064422427) (lf 1630362445917470794) (lf 119307817394313)) (node (lf 88521357615255) (lf 1035941177416278150) (lf 3449251) (lf 88521357615255))) (node (node (lf 352267) (lf 1053944578930204810) (lf 120410819158163) (lf 3375473)) (node (lf 117108525703317) (lf 1482805) (lf 6241869901) (lf 102266795671606)) (node (lf 50029859659787) (lf 4094124085) (lf 130307900154029) (lf 50029859659787)) (node (lf 88521223381137) (lf 1663051) (lf 3309861) (lf 88521223381137))) (node (node (lf 112710479126669) (lf 1433647) (lf 14295916693) (lf 3219847)) (node (lf 100615582834835) (lf 11437260579666835947558) (lf 1859683) (lf 133054732320846)) (node (lf 120409073868947) (lf 4228309039) (lf 134156727894226) (lf 120409073868947)) (node (lf 10847144907794660253702) (lf 1053955576194228362) (lf 3424567) (lf 10847144907794660253702))) (node (node (lf 5301854215) (lf 11879702701) (lf 119311441748119) (lf 113259361976336)) (node (lf 7895918115861830975622) (lf 3825655849) (lf 127558852821190) (lf 7895918115861830975622)) (node (lf 121506572230805) (lf 14228750536) (lf 206715166064696) (lf 121506572230805)) (node (lf 3825606697) (lf 8707854109071898132620) (lf 3342663) (lf 3825606697)))) (node (node (node (lf 13356032135) (lf 102816082665643) (lf 1728595) (lf 3342691)) (node (lf 10134659219) (lf 133602945179827) (lf 12765570287955625001034) (lf 95668115193886)) (node (lf 7969822190145161576596) (lf 11584834534455803985946) (lf 129207851638955) (lf 7969822190145161576596)) (node (lf 10671571094) (lf 99135754527527676485877768) (lf 3383707) (lf 10671571094))) (node (node (lf 13624254603) (lf 90673421238059478307651596) (lf 133605361344659) (lf 3482023)) (node (lf 1237015) (lf 12416622771) (lf 121510733455517) (lf 1490998)) (node (lf 102815008792731) (lf 4094009373) (lf 202317388120144) (lf 102815008792731)) (node (lf 160532187676712) (lf 12175328513094859710474) (lf 3309867) (lf 160532187676712))) (node (node (lf 918828892453707914) (lf 11142112670088899674150) (lf 16443482325) (lf 3473789)) (node (lf 118208171548823) (lf 101717107957927) (lf 194621209395299) (lf 128657491050586)) (node (lf 8043618172539944263826) (lf 12685025441) (lf 133605831098546) (lf 8043618172539944263826)) (node (lf 100616656707719) (lf 5167996941) (lf 3359035) (lf 100616656707719))) (node (node (lf 5436088337) (lf 11879686289) (lf 118761685926038) (lf 128652524994576)) (node (lf 48930482233367) (lf 11511025036863824265240) (lf 127008761233574) (lf 48930482233367)) (node (lf 121508719730837) (lf 56630687883271) (lf 208914457788476) (lf 121508719730837)) (node (lf 11342766217) (lf 114363102478534) (lf 3490127) (lf 11342766217))))) (node (node (node (node (lf 1204363) (lf 12416524425) (lf 1712209) (lf 3424599)) (node (lf 792721505079361672) (lf 63225610018867) (lf 5973401673) (lf 119856968712216)) (node (lf 101715094462613) (lf 101717107875993) (lf 860233) (lf 101715094462613)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 3195139) (lf 8117414155484147122316))) (node (node (lf 92919001391241) (lf 102816082649227) (lf 63227757748243) (lf 3506535)) (node (lf 12013723795) (lf 133603213631667) (lf 120960977617098) (lf 119857371365406)) (node (lf 50029859676187) (lf 102816351084699) (lf 1941613) (lf 50029859676187)) (node (lf 1297054836503805968) (lf 14564335817) (lf 3473695) (lf 1297054836503805968))) (node (node (lf 9887797112474236461066) (lf 12685025453) (lf 5973385299) (lf 3473779)) (node (lf 47830433718279) (lf 12416622741) (lf 121510263619740) (lf 1523770)) (node (lf 120407060603019) (lf 103916399599773) (lf 64329148555347) (lf 120407060603019)) (node (lf 1368103) (lf 120410282221707) (lf 3457327) (lf 1368103))) (node (node (lf 5301739527) (lf 11812593830) (lf 52232641470487) (lf 3441023)) (node (lf 118208171532435) (lf 101167352135830) (lf 1892455) (lf 118208171532435)) (node (lf 33537319477275) (lf 1515681) (lf 134706483601589) (lf 33537319477275)) (node (lf 127005875298439) (lf 13758980237) (lf 3522875) (lf 127005875298439)))) (node (node (node (lf 319495) (lf 1400875) (lf 5436416017) (lf 3391835)) (node (lf 936845490254913672) (lf 63225610002451) (lf 119311441764505) (lf 86871887822876)) (node (lf 119309428007063) (lf 1531963) (lf 1925227) (lf 119309428007063)) (node (lf 2214846487) (lf 127007486173319) (lf 3326211) (lf 2214846487))) (node (node (lf 900812294652502150) (lf 837765199746654346) (lf 133605092925651) (lf 3457387)) (node (lf 14161436819) (lf 1089971177462849682) (lf 120410617757850) (lf 100067235512366)) (node (lf 32437673615379) (lf 846779546229620890) (lf 7315742765) (lf 32437673615379)) (node (lf 88521357598865) (lf 14564270217) (lf 3178789) (lf 88521357598865))) (node (node (lf 95118293049483) (lf 15906349229) (lf 14564368595) (lf 3449251)) (node (lf 30238650327047) (lf 1499191) (lf 6376054863) (lf 1687630)) (node (lf 102815008776331) (lf 4228341815) (lf 1666395641519685682) (lf 102815008776331)) (node (lf 30239724199943) (lf 129206509461643) (lf 3309875) (lf 30239724199943))) (node (node (lf 3154370571) (lf 3288719401) (lf 12617996333166656798742) (lf 86871082516496)) (node (lf 118209782210711) (lf 31339772813337) (lf 1612345848116068390) (lf 118209782210711)) (node (lf 51131384602653) (lf 1679561) (lf 206715971502168) (lf 51131384602653)) (node (lf 1035927981531652230) (lf 15906611405) (lf 3293509) (lf 1035927981531652230)))) (node (node (node (lf 13355786375) (lf 58827831894059) (lf 114912791199888) (lf 3514795)) (node (lf 3422773267) (lf 11289920815357093109778) (lf 1794139) (lf 119857237147676)) (node (lf 119309428007049) (lf 32439015923739) (lf 1630362445917470762) (lf 119309428007049)) (node (lf 87971601793174) (lf 1035945575462789254) (lf 3482023) (lf 87971601793174))) (node (node (lf 614411) (lf 1417261) (lf 133605361377491) (lf 3408241)) (node (lf 117110136316053) (lf 3825639475) (lf 6241869853) (lf 113261912113206)) (node (lf 50031738740763) (lf 4094124077) (lf 15906717900) (lf 50031738740763)) (node (lf 10805813401) (lf 58829979639883) (lf 3326245) (lf 10805813401))) (node (node (lf 112711552868493) (lf 26941189349415) (lf 14832836821) (lf 3375485)) (node (lf 118207768879251) (lf 11437260579666835947542) (lf 63229100089443) (lf 1753174)) (node (lf 120409073868939) (lf 4228309023) (lf 134156727894194) (lf 120409073868939)) (node (lf 100617059377319) (lf 1053962173263995018) (lf 3473719) (lf 100617059377319))) (node (node (lf 5301985311) (lf 97318524526737) (lf 119311441649815) (lf 119856431841296)) (node (lf 7896026202252887867526) (lf 3825655833) (lf 127558852821158) (lf 7896026202252887867526)) (node (lf 103914386186381) (lf 1630279) (lf 208914994790492) (lf 103914386186381)) (node (lf 7046897705) (lf 1695823) (lf 3490121) (lf 7046897705)))) (node (node (node (lf 13745036271623) (lf 96218878664843) (lf 50033618231379) (lf 3359079)) (node (lf 10403094675) (lf 102816485367955) (lf 12765570287955625000986) (lf 100066161770526)) (node (lf 7969822190145161576584) (lf 11584834533905444192282) (lf 129758144512202) (lf 7969822190145161576584)) (node (lf 1318945) (lf 14027399367) (lf 3293453) (lf 1318945))) (node (node (lf 11476885643) (lf 11879686315) (lf 981902380739747986) (lf 3506545)) (node (lf 47830433718291) (lf 12685058227) (lf 121510733389981) (lf 126456051843126)) (node (lf 120407194837147) (lf 12685107381) (lf 202317388120112) (lf 120407194837147)) (node (lf 1417385) (lf 120410416455883) (lf 3375405) (lf 1417385))) (node (node (lf 3154255883) (lf 97318524510375) (lf 14832803989) (lf 3539325)) (node (lf 100615582834823) (lf 101717107957911) (lf 133606435250403) (lf 1884262)) (node (lf 8043618172539944263818) (lf 1548465) (lf 2007157) (lf 8043618172539944263818)) (node (lf 127005875314855) (lf 6241787981) (lf 3391803) (lf 127005875314855))) (node (node (lf 97316510998665) (lf 11879653521) (lf 118761685827734) (lf 86871619387416)) (node (lf 31337759301641) (lf 12416639157) (lf 1908841) (lf 31337759301641)) (node (lf 6936696433977169445004) (lf 12027664488512367419398) (lf 778303) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 114363102478534) (lf 3162451) (lf 15637749927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aca372c43708f5 0xdd2373c67904e2 0xe7c20046e9874e 0xddc23d46eb880a) (w 0x1bbe034867a8ddb 0x1712378c6630c3d 0x140436f46f38c9e 0x1bde20884008deb)) (q (w 0x1b1a326c64f0c99 0x137c27a46f9826e 0x1bf624883748df7 0x1b2237fc5010add) (w 0x1602380c6db026e 0x192a381c59d0cc2 0x1bc432547058cc6 0x140437f84eb0e0f))) (q (q (w 0x1c2e33185dc8e13 0x6f42f786150b69 0x1c0c325470d86da 0x1892388c5730e1f) (w 0x1c5627887138b2e 0x174238bc70f0dfd 0xf2c25347058e0a 0x1c3e38785708e33)) (q (w 0x143238dc4790809 0xe34202471d83fe 0x1c8621b84a68e3f 0x100c391c3e10dd1) (w 0x1c9e1f084028e4b 0x1984394c6630c69 0x104420983748cc3 0x1cb61fa83748e57)))) (q (q (q (w 0x1cbe06a82a905cd 0x16aa398c0ab0ab9 0x8a413445ab8b36 0x1cd60e8825c8e67) (w 0xba239bc2a705cd 0x100a39cc0df03c2 0xa9c194473b880e 0x1cfe33585808e7b)) (q (w 0x1d0e2d487418b32 0x1d160cd80a50331 0xb9a3a3c4130805 0x3640cd4749817a) (w 0x1d3639583fc8e97 0x1b623a7c0e108fd 0x10123a8c6d70992 0xf3420247258e4a))) (q (q (w 0x1b6426686a88ea7 0x1d5e0f284fa8eab 0x172a3acc2ab0011 0x6f414a85af0ca6) (w 0x172e077819c852b 0x15e23adc2c90ad5 0x14fa3aec565066a 0x11fa3afc26f0a12)) (q (w 0x187a3b0c39f074e 0x1d8e29e861f8e52 0x66a3b2c2bd0559 0x78c27b476786ce) (w 0x1dae06e819a8ed3 0x17f23b6c59d0cad 0x16542ea45fd8c2e 0x1dc61a786a08edf))))) (q (q (q (q (w 0x1792306c6630c19 0x196c2ef45e58b32 0x184a3bac5a50ee7 0xe2c1fe45e58bca) (w 0x199e33385808eef 0x171a37ec48f0df9 0x133c36b45c78b2e 0x1de60d88198899f)) (q (w 0x5760af800702b9 0x181a0afc6630ba1 0x198c30146078c9e 0x1dee05280f88c07) (w 0x17223bec63d0cd1 0x196c32c45c98b36 0x16662cc85a88eff 0xdb22d4c14f0331))) (q (q (w 0x16442db47818bda 0x34c0cb4591837a 0x1e0e26886a88b6f 0x1e16195803f0651) (w 0x223c3c1530339 0x1e2e3598789844e 0x1e360a7814b0011 0x148a3c7c14f0339)) (q (w 0x3bc0cd47918452 0x1e563b985d28f27 0x65a3cbc4df0a41 0x78c1334799829a) (w 0x1e7632d860e8f37 0x100a3cfc4df0ab9 0x1c4c30447a18706 0x1752304c46f09de)))) (q (q (q (w 0xf3425346f38de6 0x1e960f182688f47 0x1b5a3d3c50109dd 0x135c35647a98f06) (w 0x1eb626b86e08f57 0x12fc0c047af8dc6 0x1a6409386d88f63 0x1ed611382648f67)) (q (w 0x10c6247843108f9 0x1ede0eb827904cd 0xca2335c6170cd5 0xb9a3dcc33f0532) (w 0x106a3ddc0d5054a 0x100c20283a707c2 0x18ee2cb863a8f7b 0x1efe34c84b70db1))) (q (q (w 0x1f06120824f0a45 0x106a3e1c3eb0a75 0x18a23e2c37106e6 0x1f2632587c78cc6) (w 0xc723e5c38f0805 0x1a643e6c339042e 0x48c0a9813f0d8e 0x70c18647cf8afe)) (q (w 0x9ac133430d837e 0x191632786448fa3 0x18a23e9c03b010d 0x198c32046298e52) (w 0x1ca61c684028cc7 0x1f5635d81d10db5 0x19023ebc6630c69 0x15d23b6c57b0eda)))))) (q (q (q (q (q (w 0x18a428c47d98c96 0xb1419546298a82 0x54c0cc47db857a 0x1b3c26586d88fbb) (w 0x1f8632985828fbf 0x1f8e0de80010b5e 0xb5a3f2c65b0c85 0x192c2e9857308ca)) (q (w 0x1904321859d0b26 0x1c142b944658afe 0x153c233846305ae 0x1a22231c57f08ca) (w 0x196c310446585ee 0x11a42a884f10c86 0x116c05d446788ce 0x11a61d7802c88b7))) (q (q (w 0x160e2c285830001 0x6622c2c39f072d 0x1dfc31b4641835a 0x190e00d84028c6f) (w 0x153a3f3c55f0af1 0x1e5416d47e98ac2 0x1b8c14683190fd7 0x1fbe0a680088fdb)) (q (w 0x1c1616c87050ae9 0x161620285850801 0x19fa3f8c23f0469 0xa3418f47f385ee) (w 0x166c2f347f58afe 0x179e073819c8b37 0x13c23fbc0bd0339 0x1c2c32b47f983a2)))) (q (q (q (w 0x175a3fdc31b0e17 0xf3c20247fd8b2e 0x200602085248fff 0x1fec2bd4803807e) (w 0x1efc34c83390ff7 0x1b1c14680090272 0x48c3aa857f0f1a 0x201e0d88688900b)) (q (w 0xf2c202480985ee 0x118e2b084629017 0x133c3a883cb0d9d 0x203e2808574901b) (w 0x134e36784d30d51 0x9a2408c7550796 0x20560e38813841e 0x67240bc22904c9))) (q (q (w 0xfc0cc48198152 0x133e26786ce9037 0x20760aa8439095d 0x6f42ff86530b5d) (w 0x20860348678903f 0x55425548238d52 0x18f631e862e904b 0x1fd428d88278bc6)) (q (w 0x20a637186c7042e 0x91e120824704c9 0x1892415c1f904c9 0x13c416a87fd8ffa) (w 0xa3418d482d8afe 0x1464413831c905f 0x18ae32d862a9063 0x209e18e88270a2d))))) (q (q (q (q (w 0xc62419c27f010d 0x52c36348358b36 0x17fe32985fe906f 0x12ba2fcc6530bf1) (w 0x13fc2ba48398796 0x20f60e382d89077 0x67241fc5290af9 0x10dc25748418032)) (q (w 0x211629485409087 0x1012311c64f0c45 0x206c132464f8716 0x6400e84809037) (w 0x212622b8374908f 0x672425c03f04c9 0x144429f484d829a 0x1202288c25d09da))) (q (q (w 0x1bcc12e484f871a 0x203c38384ec90a3 0x2156228837490a7 0x14fc12e84e90a2d) (w 0x165c31a85c30c5e 0x177c2f1859d0b26 0xce4294831d0bba 0x15ca274c2170afe)) (q (w 0x1f442a145938912 0x18be2bf88268bbb 0xa3419c876d0a9d 0x1e563ca82d68edb) (w 0xb623e8c0410801 0x14423fec4ef0ffa 0x165c31a85c50c4a 0x17542eb859d0b2a)))) (q (q (q (w 0xbdc28082d90ba2 0x13ba288c1d10afe 0x9a22cac5430c3e 0x18f428c45978456) (w 0xb9c0fd81ea8b3b 0xa343ca45c585d6 0x17b22e8c57f0fea 0x17561b680010fc2)) (q (w 0x17b6142828b0fc5 0x5fa30fc2cb0ad5 0x6623cac04f0696 0x85c31747e182a2) (w 0x209e15382ea8c5f 0xcb242bc2a70661 0x214416d48598682 0xdd2428c1d10afe))) (q (q (w 0xe841c9402b8056 0x130c1b984c490b7 0x131602084048987 0x1d3a42ec43708f9) (w 0x11742aa474f8dfa 0x218621984ab10bf 0x11f2431c3cb07f9 0x19c2432c4810742)) (q (w 0x992433c6af00d2 0xf8c255486984f6 0xc8c0ac486b895e 0x30c0c943238156) (w 0xa9c2ae486d89a2 0x21c627984e290df 0x169214dc29b05cd 0x158438848738cb6))))))) (q (q (q (q (q (q (w 0x21de3ce866490eb 0x13ea43cc581093a 0xc7243dc3a9073e 0x21b6092886d0eea) (w 0x12ac253804107a9 0x21fe294851490fb 0x220600b83a5005d 0x220e09b83530325)) (q (w 0x1752307c8730c1d 0x71220fc425083e 0x7940ed8009043e 0xb0c1658328884b) (w 0xd4c092819290e7 0x221e1c58480910b 0x1602415c82b04d1 0xed420048898cca))) (q (q (w 0x1d063a086129117 0x155a446c1af0335 0x4f40cc488f854e 0x224e09f81989123) (w 0x182a42bc22d10ad 0x19ae23785810cd6 0xba23a1c7431105 0x1992183c1dd060e)) (q (w 0x19662c086590cb6 0x17c41b646658aee 0x225601081188be3 0x1aba44bc6570af1) (w 0x1df431246af86ae 0x19a42c046258b02 0x1d8e3b184ea8cd3 0x19aa305c6170c15)))) (q (q (q (w 0x19b2335c0d106ae 0x1df62c0831f0b36 0xce418d870b0af9 0x17662f585d89133) (w 0x226e2c082d70cda 0x11f244ec0c905ee 0xff244fc47b0036 0xc6a450c377080e)) (q (w 0x6cc0cd48a38672 0x229e2ec82da914b 0x22a644f839508f5 0x15542ae82c30ad5) (w 0x22b600c81ea9157 0x22b2457c2e505ce 0x22b617282e70382 0x64a458c4df1155))) (q (q (w 0x19842c048b381a2 0x22d628084ea8cc3 0xe4a45bc30305c9 0x22e627a84f7003a) (w 0x13f245dc38f09f9 0x222238ec4f50e3a 0xc742efc5df0cb6 0x22fe1e78400917b)) (q (w 0xc7a445c4071115 0x157c2bd431f826e 0x230e09b84a09183 0x129a1b6c5ef06d9) (w 0x13542aa45ef878a 0x184e30b8612918b 0xf4a463c157095d 0x2326290851f0086))))) (q (q (q (q (w 0x672465c0db0335 0x177c18d48cd8246 0x1a76357869c8bbf 0x1abe2c08877093d) (w 0x11ea43bc3430655 0x71c27648cf8716 0x234e22e861e91a3 0x220a218c0d70861)) (q (w 0x37c1834883899a 0x235640484d2860f 0x21b2459c3571165 0x1634000486d86a6) (w 0x163e2c780008b1b 0x22c3c5870001 0x162c00045898b12 0x162e2d781bc8003))) (q (q (w 0x6f22d7c5b10379 0x16d40de45b18b66 0x16ce2e0823c837b 0xe7211ec5bf0479) (w 0x19b42c0439d8bee 0x16ce32d85b28b03 0x168a1cec6170739 0x194c30c45a38bd6)) (q (w 0x161e32a85868b6b 0x16222d7c6550b5d 0x18cc00045898c92 0x16c631985b08003) (w 0x16322cfc6150b3d 0x18541b6458d8c2a 0x163e2f4858e86db 0x1f322dfc4d11165)))) (q (q (q (w 0x68443645c186a2 0x17ae268866a8bd3 0x17de243848506d9 0x1c3230ac12d1145) (w 0xfc119439b8736 0xcac12082328c2f 0x1c05686198662 0x192633085408c67)) (q (w 0x16fa2e7c58d0b9d 0x114442f4653824e 0x155c229855c8cab 0x19ae31e86688cb7) (w 0x2312336c13b0331 0x18ec2a047cd883a 0x21b60f382e890bf 0x66a451c7850465))) (q (q (w 0x163c30048b381da 0x235e20e8558918b 0xc7246cc00502c1 0x39417348db8e16) (w 0x14a432448dd8552 0x48c20e84aa8c93 0x10ec24048df88da 0x238e1c8848091c3)) (q (w 0x239639f85990325 0x1882473c0e70011 0x184c31f46218efe 0x23a6306849e8c7f) (w 0x15ec30a8549093d 0x23b6122853a91d7 0x23c628f88ef8a4a 0x1d22479c0bd0335)))))) (q (q (q (q (q (w 0x1f2443f47498506 0x1f262b084d70dfe 0x23d629985310e19 0x14f23f7c1510fdd) (w 0x17d41c046618cc2 0xf2c47843818b1e 0x23e620e847c91ef 0x23ae25b812d11d5)) (q (w 0x23ee09384b7093d 0x11f243cc3b710f1 0x14a42bb48fd81ba 0x11ec054844291ff) (w 0x13542a6490188fe 0x241626f851e9207 0x163a483c38708fd 0xde1fd8037001a))) (q (q (w 0x240a484c3d10959 0x26c21449038506 0x712214c54d0a96 0x3c4471490b8692) (w 0x24361bb847e91c7 0x23fa3fdc28d0ff5 0x55c48448ff8ac2 0x243e013820c9213)) (q (w 0x13da488c55f0aad 0x22b2489c4fd0746 0x2322456c56b0eb6 0x232626f890507c6) (w 0xaba48ac39108fd 0xcc448bc32d057e 0x246e0a2832c9233 0x2b4220491d845a)))) (q (q (q (w 0x2ac173491f895a 0x18ce05786329243 0x248e1a082250659 0x249620485310a79) (w 0x249e1b883871201 0x12b247cc0bd11f1 0xa9c172492987aa 0x244626a89109257)) (q (w 0x47c090809d0175 0x12fc25e8374925b 0x14941f788ec897f 0x3b448a48ed8a3e) (w 0x24c6076847e925f 0x13dc27a801d03d1 0xba415e82b09267 0x24d607581e705d6))) (q (q (w 0x8ba391c44f0e45 0x147c2928535007e 0x24e60788914926f 0x1ba622b83e90dd1) (w 0x12aa48fc91f094d 0x2ac157493b8286 0x152a49ec329065a 0xca22a5c6670c8a)) (q (w 0x64a49fc2a7044a 0xf9425349418182 0x37c436494387de 0x25161f4837490db) (w 0x21a4a3c2a70655 0xa9c457494980a6 0x23ae19c88ea9297 0x23dc4768373123d))))) (q (q (q (q (w 0x25361e58400923f 0x1c624a7c38b09e9 0x9141174951889e 0x1e042fc83bc92a7) (w 0x17e6029817e877b 0x114e22e84530e31 0x12b248fc3cb123d 0x115c4a84955897e)) (q (w 0x9143e1894c92a3 0x15ea4abc51f0a4a 0x73427649598ac2 0xadc14a495b8a0a) (w 0x25761f18848852b 0x11f24afc4ff09f5 0x12ba4b0c43b01d2 0x1bda4b1c43d02aa))) (q (q (w 0x10ec23e46f78782 0xdbc1b9849292cb 0x101402081988927 0x25a615f82ac92cf) (w 0x2152446c0d91119 0x1734149485587c6 0x17361c784048527 0x110a4b5c43d1275)) (q (w 0x294443496d889e 0xeb438e496f815a 0xfac1ba497189ea 0x25d6211846c92e7) (w 0xcaa4bbc42308d5 0x3940cb49798eb2 0x25f61c1847a92f7 0x13b24bfc28305c9)))) (q (q (q (w 0x814286498189aa 0x158c47a4983875a 0xf9c02d49858aca 0x261e26f871c87cf) (w 0x262600c80a90011 0x17324c5c0ed0339 0x4e400445cd8796 0x263e26f8524931b)) (q (w 0xf5a4c8c27b04cd 0x15f24c9c4050822 0x83c13249958672 0x11fc2278724932f) (w 0x23d24ccc84f071a 0x26324cdc5070a12 0x8b4198498d8276 0x4bc099858e933b))) (q (q (w 0x268628e8268933f 0x268e09881350b19 0x269619682bf0661 0x15524d3c1490659) (w 0x137c4d4c459089e 0x26b6069819c9357 0x26be41581ed04d1 0x151443849b18456)) (q (w 0x99c3f8826890e3 0x12b405684a68fe3 0x26d6326856e9367 0xca24dbc3e107ad) (w 0xf941e949b98542 0xcaa1e9c5250a42 0x80c44049bb8556 0x242a4dec089011a)))))))) (q (q (q (q (q (q (q (w 0x1c1c27749bf8696 0x27c0c447078aea 0x137c47749c1830a 0x1f3443f48ef920a) (w 0x270e0ed82628f9b 0x27161a0833f0389 0x271e19680ab0651 0x7124e4c26b1089)) (q (w 0xdd24e5c3090616 0xf6c29e49cd870a 0x189c2fe840907f6 0x1c221edc6f10c6a) (w 0x15742ac84d50abe 0x1b8c2b087fa87f7 0x26cc258833907f6 0x48c2bf86fd077e))) (q (q (w 0xddc4b786df0156 0x11f424184d30902 0x1a643d48439014a 0x1d540aa86c70286) (w 0x102620084d287f7 0x148c2bd820f11b5 0x1022384c4e10abe 0x11f41df89b30dd2)) (q (w 0x1ea42698439014a 0x71c13444098eaa 0xa34416820f0d66 0x1b8c3d785d11052) (w 0x1b842ac82f7076a 0x115c4a884591366 0x1a24060840906ea 0x48c35486c707f6)))) (q (q (q (w 0x1b7c23e80ab02aa 0x12041c1837712de 0x134c3aa8439014a 0x221fdc6bd0f52) (w 0x17462548409814a 0x20fa317c3390c5d 0x1fee19c85c10e16 0x20b607480f10011)) (q (w 0x188c27648db8f52 0x1ea438f85d0939f 0x1746374875509a6 0x1c924e8c3e90835) (w 0x101426949d388e6 0xdd41f588be93ab 0x1ea41c683830012 0x275e40884d30a3e))) (q (q (w 0x1c6443186e908f5 0x11ec4c4847e93b3 0x13fc0e3870493b7 0x20ea4eec4f509fa) (w 0x211c0af84fb0c96 0xa0c053800905ae 0xbdc4ee84e50ab2 0x15fc24784590d12)) (q (w 0x1af424180bd13b2 0xe2c467875311b6 0x134c3d488870eaa 0x1ea41c588cf0e4a) (w 0x17441fe415f89a6 0x1ea423d87530902 0x1b7a2e8c4d30eaa 0x2764370815f0f92))))) (q (q (q (q (w 0x134c2e883b50906 0x17463d4847b0eaa 0x1b8a3e4c64b101d 0x26a439245d18ba2) (w 0x276423d84e10ba2 0x57c3aa84d30f52 0x156419c87088ba3 0x55405586c70aba)) (q (w 0x12fc3e886990012 0x129c09184b107d2 0x15fc1df886b1286 0x17441c1838d02be) (w 0x1c263aa87a909a6 0x148c36385271131 0xa0c004803f02ae 0x15640918699014a))) (q (q (w 0x210c25884bd08fa 0x204438c895108a6 0xdd43aa838d0afe 0x134c2e883830e12) (w 0x1e8c00444538f52 0x196c32a847d014e 0xdd422984e11352 0xe340af87550e12)) (q (w 0x1ea426985d10706 0x1c2622b84aa88a7 0x203e05380ab08fa 0x49441489af0d65) (w 0x1b7c3d786e10d8e 0x20a619886bd0d52 0x20ee133835f0655 0x20ec36381250fe9)))) (q (q (q (w 0x13c40e381d10d66 0x18c4316859b0c46 0xed4414820f0a36 0x29446d84af0d7a) (w 0x115c25e847d0d32 0x1b8435486e306ee 0x57c36f84530f5e 0x17441c68009101e)) (q (w 0x18b63d4875509a6 0x71c27886f10f91 0x120c17382eb05da 0x2941fd847d0f93) (w 0x1d54407862d0956 0x1b7c22987af06ee 0x17441c6800902be 0x1a621fdc4d30f52))) (q (q (w 0x12f42bd862d8672 0x12f434c480f8962 0x20a609181250952 0x1acc31d89c904c9) (w 0x14a42bc862f0cba 0x141440f462f8672 0x13ac21482130512 0x1bc4331831d0636)) (q (w 0x197c32b83390b36 0x15fc25e880f0d32 0x11143aa84970f06 0x101c31744298ac2) (w 0xfc0a387d10d32 0x20a42b084290952 0xfec1e688c70d8e 0x1b7c3aa86e10f5e)))))) (q (q (q (q (q (w 0x134c2e8837702be 0xfee35484530dc6 0x11f4214c03f0811 0x20444a88525095e) (w 0x17441c6875507f6 0x114c27184d30f52 0xfa4200415f82be 0x57c1ba83bf094e)) (q (w 0x1d5426985d10706 0x1c94269415f8f52 0x1ea42398755085a 0x1bd43b143fb82be) (w 0x1b843d786df0a52 0xe2c36f84e313ae 0x134c20389d506ee 0x57c21684370872))) (q (q (w 0x134c20087550f52 0x191c31e887e88a7 0xed4371841d0aa2 0x21ec36f87af0dc2) (w 0xefc1ba838313b6 0xfec26983cd085a 0x1ea43aa815f086e 0x8ca239c4531022)) (q (w 0xcc419582411076 0x11cc141828d0d8e 0x204425284370dc6 0x11fc46d86bd13b6) (w 0x10b41df83750706 0xf341fd87a902be 0x1ca4269875508a6 0x134c22983cd0012)))) (q (q (q (w 0x1ea43aa815f0872 0xfee384837482bf 0x211a229c0e71099 0x6740a987f1094a) (w 0xf1c1e2800901da 0x57c3ef84cf08a6 0x134e1b4826688e7 0x24076819b108e)) (q (w 0x1f7c22984eb82a2 0xb52282c15f099e 0x1fd42f0876f11aa 0xa341b48265041e) (w 0x134c0e381e10d7a 0x66c28284370dc6 0x544363800901da 0x114c2bf812302a6))) (q (q (w 0x14160af87df099e 0x107425885610ed9 0x6b434c886b095a 0x1f7c42186e30332) (w 0x14140ce80ef0d7a 0x17460af84cf08e6 0x1e2c25683f10089 0x3b400485d10d8e)) (q (w 0x9542398505033a 0x57c3ef84cf08a6 0x17461b4826488e7 0x17422f0c2550f16) (w 0xdd421684af0086 0x3b4004819908e6 0x133c0ce87df08a6 0xdd421684eb02be))))) (q (q (q (q (w 0x1f7c267845308e6 0x265c3fa447382be 0x10c25644eb86d2 0xdbc1b48265098e) (w 0x240cc847306e2 0x6743ef845301da 0x6b40af84cf0a0a 0x11ce0af85050332)) (q (w 0x20dc282c14f0011 0x1b1c0af8999033a 0x191e4b6847e8c5f 0x53c3a880ed0011) (w 0x66c0cc8153106e 0x178232fc6c702be 0x197c36380ed01ce 0x1d44317875102be))) (q (q (w 0x29c004462f88e6 0x99c19588410e13 0x6741b483610f6a 0x1b1c32f862f02a6) (w 0x11444a2462f82be 0xe7c3aac4af095a 0x5441cfc4050802 0x11cc0af8009079a)) (q (w 0x101440687f08ec7 0xc076801b0032 0x2143e2476d82be 0xce43f647838806) (w 0x12fc22e86990ab2 0x1e0c132820f0956 0x29c05e857f06e2 0x1af405281990152)))) (q (q (q (w 0x20343f881c701ca 0x1db43b1800701ce 0x57c239862f061e 0x7b40df82348f07) (w 0x131a3c5c7f1135e 0x1e0c0af84ab035a 0xefc05281990152 0x18bc187876d0ec6)) (q (w 0xb32263c15f08e6 0x1a640e283390fce 0x6b41ae836304ea 0x14a428c820f04ca) (w 0x175c2e9863d0efe 0x2184371828d05b6 0x131c1c284f306ea 0x1fc40e3878b03b6))) (q (q (w 0xed440683bf0dc2 0x39c00380bd0afe 0x39435e809d014e 0x1db43b180a50332) (w 0x57c239862f061e 0x1d8c05280a9095e 0x18bc18784730eda 0x13ac23387ea813b)) (q (w 0x119e2bf828d09ae 0x15742aa82c30559 0x119c275c6e3098f 0x1b8427088470dae) (w 0x1af420283cb094a 0x7940f0801d0dbe 0x53400484d3038e 0x6740cd812302a2))))))) (q (q (q (q (q (q (w 0xc3c239815f013a 0xfc3c5409d8c5e 0xfc2e84467935e 0x57c0ce87638336) (w 0x2421d87308f07 0x57c0ce84e10f06 0x11cc04e87511332 0x25bc02081608e63)) (q (w 0xddc3e4478b8c9e 0x2ac056848108fa 0x1ea43c181608f53 0x119c39886e309ae) (w 0x18bc187878b0dbe 0x2664370815f033a 0x2634239809d0ea2 0x2743a884731332))) (q (q (w 0x100a398c15f033a 0x1fc23c5c405136e 0xb9a3d4c269007e 0x25bc05589af06c6) (w 0x2743a884730012 0x9943c1819b033a 0x1c8c23f47af82be 0x57a3e4c4030e47)) (q (w 0x12523f3c7c50366 0x66c3f3815f0362 0x2b4240838308fa 0x6743c189990012) (w 0x2743a8847302be 0x1fae2b088048fcf 0x1b8c3b382e70d7a 0x1f9c200851d0aba)))) (q (q (q (w 0x243d780ab015a 0x26643c18731033a 0x57c239809d0ea2 0xfc26981988e63) (w 0x1d44073800904d2 0xc3c398876d013a 0x1e0e0af84730c5e 0x1902297c52f0af1)) (q (w 0x1f9e00487af8276 0x2743a8815f01ce 0x18bc18787310eda 0x83c2e847ed88e6) (w 0x4b42bf8773063a 0x18bc36c87ed0d32 0x202416c47f5813a 0x71c2bf87f50ba6))) (q (q (w 0x1d4407786bd0f06 0x57c39880bd013a 0x18bc3f686990672 0x10141c589ae8ba7) (w 0x174c0cc8041007e 0x1db407780e70012 0xc3c04e87510e62 0x2760af84730c5e)) (q (w 0x66407681510011 0x57c239c4530336 0x1e622e9c4cf0fbe 0xe841ca462f81ce) (w 0x15721cac48108fa 0xb0c2ae4731886e 0x1572161c4370aaa 0xb0e21b82c3055a))))) (q (q (q (q (w 0x20fa3b6c2271231 0x21ac1fd46378c6e 0x1e0e1b0832c87f7 0x134a3ccc3cd073d) (w 0x3b44cc47ed8032 0x20163b382e68feb 0x7a2407c0ed11cd 0x204627a84fd03fe)) (q (w 0x207e3a8879302bd 0x65a414c365010d 0x2241dc0e712de 0x259c41d884d9166) (w 0x1d443ef815f0716 0x22663a2815e9077 0x259c17b83770ff9 0x3b406e80090d12))) (q (q (w 0x1bd444c819b017a 0x1b7c40f86bd03a2 0x1f7c0af857f1076 0x1f7e04e86b30ea2) (w 0x1ff629289530a3d 0x66c202801b0fdd 0x1f7c40fc3cb0332 0x174a41dc5d302be)) (q (w 0x6643f7801b080a 0x174e0af819b0fbe 0x1f3c294859d0bc5 0x197c10b85d3076a) (w 0x27435987df0332 0x174e41d86e102be 0x13f232fc0e7032d 0x1d541fe47cf8716)))) (q (q (q (w 0x20421fec36f077e 0x6cc37347558716 0x2742e9815f0fbf 0x1acc09184e89077) (w 0x53c363813b0d32 0x20ec0af809d0012 0x74437a859489d3 0x139c41d809d0d66)) (q (w 0x217c2f14595880e 0xa0c29186150a4e 0x15fc2ca86bd0b8a 0xfc2e98195013a) (w 0x4ec34c86d90082 0x20ec0af814f0d8e 0x243e8840709ce 0x13a4370840506ee))) (q (q (w 0x57c3f780090082 0x24020864f0dbe 0x13c4310857a89d3 0x15742ac84d50abe) (w 0x16543f586e28b2b 0x12041bb84b70672 0x1b642e9815f032a 0x1af404e86b303a2)) (q (w 0x2742e286df0d32 0x2b42e9815f032a 0x25bc41b81390156 0x57c3f784e9000e) (w 0x174c0af81951332 0x1656146854e89d3 0x150c3708407117d 0x175c31d86f50a22)))))) (q (q (q (q (q (w 0x20ec273857f05b2 0x13a42e586bd03a2 0x2405e809d0d66 0x37434480ed01ce) (w 0x1af42e9880902be 0x6740af84e90b96 0x222ebc15f09d2 0x1f942a745e3879a)) (q (w 0x144641d85108c43 0xb523f5c5c904b9 0x9c44224837851a 0x57c0d9885f8cf2) (w 0x146c3e386350ba6 0xed43c186c7042e 0x10c2e98403080e 0x241e786e109aa))) (q (q (w 0x172c076881101ce 0x2741c5815f09d2 0x13a62eb86df0c9e 0x221a44cc09d0d65) (w 0x100c44c84e90e46 0x175c36f838b0c9e 0x193c3e4888689d3 0x113c4e945d78716)) (q (w 0x1f261c584fa8e47 0xe8e1d683a308fd 0x6cc46ac06d0cf1 0x1b3c04e86b30ba6) (w 0x14ea274c15f09d2 0x120c48648db849e 0x250e2b08570921b 0x120423e838707f5)))) (q (q (q (w 0xe8e1d1850a87f7 0x2240cc14d1031 0x13f24a2c0eb01ca 0x20341cf49518036) (w 0x11442564953899e 0x21124c6c8c70882 0x1c07b46378c6e 0x21ec20d49978006)) (q (w 0x6426787cb07fa 0x57c0a9819d0036 0xcaa1fec4e90ea2 0x254c3a849b786c2) (w 0x6b4316495389d2 0x1462316c5d302be 0xe3c3f7488b9116 0x133c0af8405073e))) (q (q (w 0x20fa4e4c4e90ea2 0x195c081831d02da 0x18c43e385a30b36 0x1b7c4e483b50a32) (w 0x15fc10b85290a22 0x3243168899033e 0x12242e9815f1012 0x118a081c4e90dae)) (q (w 0x744429416d851a 0x135426f86df0dea 0x174c0af88091132 0x23b449b84ac88c7) (w 0x1b8c231851191ee 0x40c370880d02da 0x1a6434488090912 0x2740af81ad0362))))) (q (q (q (q (w 0x1b5c3a884cf0ba6 0x40e35e830f09d2 0x100437587c512e5 0x203429184e9099e) (w 0x13a410782170dc2 0x174c0af81b31132 0x1fbc00e82e882db 0xe7c2028367032a)) (q (w 0x13a43a884cf0ba6 0x25fa231c15f0206 0x166c12e8319038e 0x146431885a38b92) (w 0x174c2bf83670a52 0x40c316883b1132 0xf2c37083b502da 0x13a4267875108c6))) (q (q (w 0xb9407587088207 0x2bc173416d85d2 0x5b442089890012 0x133c25684ab079a) (w 0x40c363815f02a6 0x672231c4e90ea2 0x83c198862d85c6 0x1102318c1c704ba)) (q (w 0xf3446387c788a2 0xb940b680e5054e 0x254c370480d85d2 0x170c3bf84b1107e) (w 0x133c231880d0c62 0x40c363875102a6 0x57c44c883b09d2 0x18b419545c38afe)))) (q (q (q (w 0x118c40685c30666 0x1b1c0af8153099e 0x118e27487510206 0x57c0a982df0339) (w 0x8ca16fc4e90ea2 0x9044a985c38f32 0x118c16f832b0662 0x57c0a984cf013a)) (q (w 0x13a43a881030d8e 0xcc412085c285bf 0xc843c1446382a6 0x133c2e9809d08c6) (w 0x40c363815312a6 0x276274875102be 0xf3438481b307f9 0x83c42886df073e))) (q (q (w 0x274195832d0506 0xb7c35e819d017a 0x20ec08186c702a6 0x1d4426785d302be) (w 0x1b7a04ec89909d2 0x2a42ac410383a2 0xa1419a831882bf 0x14a42bc42df869e)) (q (w 0x14841f2852487fb 0x1b403b866e88c7 0x1a8c034867480db 0x102c2a1406d80da) (w 0xd641aa869e899f 0x170e03b86a889d3 0x11b2081c1030d79 0x15404845d381a2))))))))) (q (q (q (q (q (q (q (q (w 0x18c603686b28c5b 0x118c29088db0659 0x1d4641a85808ceb 0x8642dec58d0b79) (w 0x1e0e13a81c48433 0x1dc434f480d84f2 0x20d60a685b68ee3 0x1ad241dc32504c9)) (q (w 0x1a72420c35706a6 0x8740e244e989d2 0x21463c4832c8d3b 0x1d6a3b8c8410ee1) (w 0x99a420c5570cb6 0x672429c20103f6 0x91c19648998296 0x236e05784ae848f))) (q (q (w 0x13f21c9c9130725 0x137c27b48f789be 0xb161628328926f 0x80610081fb04c5) (w 0x46a4a9c451087d 0x8741234025804a 0xb1615e82c4848f 0x99a4bfc78d0d8d)) (q (w 0x3bc3b349c983c2 0x27561a786bc93a7 0x187426d49d393a6 0x4e432f49d78b22) (w 0x274e4e986c693b3 0x197a4eec84b0011 0x74323465f8296 0x21ac1ea4647908e)))) (q (q (q (w 0x78417543d5895e 0xd9c32f884c85d7 0x9924efc9d3044e 0xcb24efc9df06ca) (w 0xabc19549e182a6 0x2796384819c93c7 0x1af23edc7db13c5 0x1b524f1c6b306aa)) (q (w 0x16a442646d58ac2 0x274c1b3865f8cbe 0x274e1578330909b 0x1724f3c4d70d7d) (w 0x176043808f07da 0x9a21f6c1d904cd 0xd5c35449e983ca 0xf4a4f6c6bd13d7))) (q (q (w 0x640cd43d38452 0x1cca4f8c73313df 0x27c400449f38032 0x235e2af88d693e3) (w 0x53c4f189f10dc1 0x18fc25049f18332 0x1efc1db840b108a 0x1b642bf86cf0cf2)) (q (w 0x22440cd801b0f16 0x6640a9814f0246 0x9ec13589f10a1e 0x102c314463f93c6) (w 0x1d9c1b54629876e 0x99413383250032 0x244f181990c7e 0x66231fc199029e))))) (q (q (q (q (w 0x18fe4f6863f0296 0x1d9e23e889f01e5 0x21fa4f8c1e504cd 0x6413349f58c56) (w 0xaec1ef839a93ef 0x15dc29e823b03ea 0x147a1cdc53f0af2 0x10622bbc5210086)) (q (w 0xcaa20bc41706de 0x140429f4419807e 0x27ee014811a93f3 0x1040ac49fd8376) (w 0x27fe1db84a082b3 0x1432330c5290cc1 0x280e1048a01875a 0x1bea502c2170a2d))) (q (q (w 0x221d6c3ad0742 0xf440044a07917e 0x282e42082e69413 0x28362ab865b0ad5) (w 0x1c5626b87150cd1 0x1432507c27504c9 0x12243444a118752 0x277c50ac6d71427)) (q (w 0xb9405382b093bf 0x83c1304a1785d2 0x7843b180089433 0x172c23e82e9015a) (w 0x120c4ef8a1501de 0x1acc4ea83530d52 0x6c4465476386a2 0xd3c3b186bd13bf)))) (q (q (q (w 0x1d8e1108264869f 0xd3e1a9834f0d51 0x99a50dc22b04c9 0x172a50ec20503fe) (w 0xf5c3754a1f8f1a 0x6844a04a2186de 0x22643c780089283 0xcb411387089133)) (q (w 0x12ac3df4a238656 0x9fc0e24a258962 0x4c0164a2784fa 0x28a605981208027) (w 0x28ae2f8806f0b1d 0x230a1f3c03d07cd 0x13442e948c3899a 0x174e264897489a3))) (q (q (w 0x23ea175c0f105d5 0x1449a44cd899a 0x168e1a885a291f7 0x1db2264c4c912ed) (w 0x132c43c476d800e 0x24d626b84ec90f3 0xe7a46cc00311b1 0xbfc0e249758796)) (q (w 0xdec27749778606 0x28be072829a945b 0xb9c00480af0729 0x140f54a31909a) (w 0x10c2c241eb8562 0x2ac0f089dc8563 0x277642682e705d2 0x1432304c57f0c11)))))) (q (q (q (q (q (w 0xbf2519c4f71226 0x1aa217ec5af0bb6 0x28bc0e245af86a6 0x394490897a8bb7) (w 0x248440d80089243 0x16bc4ea826703c2 0x25ec170819a92f7 0xb862d789d504ce)) (q (w 0x53436b84c90db1 0x182c371819d13ba 0xbb431388dd01ca 0x10c38384ef0012) (w 0x100c200826506ee 0x1b7c33c840b0d9e 0x7840e3834f0dea 0x6cc4ea826703c6))) (q (q (w 0xe5a264c40705c2 0xfc20286eb0b96 0x25dc517497b8086 0x2884517c221038a) (w 0x27740a681d7072e 0x25ec00480e5033a 0x99c0f081e304ca 0x28bc3c5439793aa)) (q (w 0x3940ce814d072e 0x75c132897b0012 0x275413381e303c2 0x3940038a30872f) (w 0x11ac21085f092f7 0x182c1ce86e3006e 0xf6c07f88dd0bfa 0x13bc30482ed0c4e)))) (q (q (q (w 0x1b3c36b837b0e0e 0x15fc37a86df0d12 0x25ec04989d5069e 0x99c0f181e1038e) (w 0x132417081b113aa 0x1fbc2e54421872e 0x3bc4ee85ca8fdf 0x15bc225878092f7)) (q (w 0x192c2c1839d08d6 0x2fc06380ff0c16 0x1c1c31386f107b6 0xdec01887a70c12) (w 0x1b7c34486cf0012 0x71c1a7857f0dea 0xb840d884210992 0x99c0f0839703c6))) (q (q (w 0x25ec4ea40bf93aa 0x138a05fc0bf0dae 0x2fc35440c78aa6 0x2fe1a886b306a6) (w 0x8ba07fc3510d65 0xb86290851f0086 0x2414021823f045d 0xddc27d43518f2e)) (q (w 0x5b40f08008872f 0xf6e0758008873b 0x66c1b185db0739 0x275413a8279128a) (w 0x18221b1c0ff017e 0x1b5c36f81c70dea 0x172c3d28269017a 0x1f441bb8043033a))))) (q (q (q (q (w 0x102c36784030802 0xd3c1b1827b0cf2 0x101c07f80bf13aa 0x19e420586ce86c7) (w 0xd4c1b186a8873b 0xd8e19c895886a7 0x18e2210c29d05c9 0x118c29d444b936a)) (q (w 0x112c2a1446b8a42 0xd4c05f826b069e 0xe4e1c984fc8897 0x132600183cf0b09) (w 0x1b5a2edc3690331 0x182637186d90ba6 0x16bc05f83690335 0x151c2ad86e28c4f))) (q (q (w 0xb8c0e384ed09aa 0x11b420e86f113aa 0x189c05e86350c06 0x112c2af834f0afe) (w 0x275407f81e30dbe 0x275407f81e30dea 0xd3c37a8542869f 0x2fc0f1835304d6)) (q (w 0x3bc36b89d501fe 0xd3e2d789d50c4e 0x24134803f0bb5 0x3ac07280ff017e) (w 0xd3c4ea85af0c4e 0x3fe052832a817f 0xcfc0e188a30f71 0xd4e17d870c869f)))) (q (q (q (w 0x2102225c0e305cd 0x77c2704547854e 0xa9c495855b941a 0x16be00d80f48aff) (w 0x24aa207c40f11e9 0x7122edc94b03f2 0x1040ad46278532 0x15c20adc9c7065a)) (q (w 0x236c19546398a02 0xda431f470782aa 0x1e9621b85548f03 0x189a451c7c3117d) (w 0xb9a46dc27d04fe 0x2516153892b0032 0x21224bdc9f70011 0x26d623e84810742))) (q (q (w 0x2756235824b0a41 0x28ca138c2710cdd 0x3a417349dd840a 0x28c60218400945f) (w 0xb9c17481df0c4d 0x28de0ef8392946b 0x15ea32cc65912b1 0x195c2bdc49f11ae)) (q (w 0x235e39f87030c26 0x270a51cc09d0cb1 0x28f61148a3b84f2 0x23d44cd84870add) (w 0x12240648704947f 0xa3416b470585ee 0xb1410081c49483 0xfc02188428403))))))) (q (q (q (q (q (q (w 0x1e863d083749487 0x712522c6330ab1 0x74435b4a478606 0x49434b4a498da2) (w 0x2fc10b88309497 0x1b3c1db86d89063 0x292e09b8a4a949b 0x1a1606880c10d09)) (q (w 0x293e35a82170d81 0x16a528c0bd08f9 0x16e0c481830072 0x1a3a41bc0bf106d) (w 0x1a4a529c12d026e 0x30c35c4a55824e 0x19e2342c6850d02 0xa0c45741a5834a))) (q (q (w 0x1fae3f585808d73 0x10dc43589b50955 0x295e05f8668936b 0x177a52cc0d105b1) (w 0x1c2423e45df817e 0x1494063833094b7 0x31e4638157045a 0x1b3a463c2291055)) (q (w 0x24fc5234a5d80ee 0x1b3a49fc35b05fe 0x170c3674a4791aa 0xca41af826494bf) (w 0x3ac4024a618452 0x298e4ea8264900b 0x2996154815f05cd 0x14ea0afc70902bd)))) (q (q (q (w 0x3840044a6787e6 0x1332535c0d714d3 0x11642b44a6d8c1e 0x5fc02a84c094df) (w 0x182c3044a718306 0x1656211859494e7 0x66a53ac3590d51 0x14a450240d381a6)) (q (w 0xca416e826294ef 0xd04111873c94f3 0x29f6153855894f7 0x192253fc0a708f9) (w 0x92c046440b8816 0x71c5194a8184a2 0x2a1604e87029507 0x2852543c22914c5))) (q (q (w 0x83c28c4a8993be 0xf442924a8b84ca 0x26241168872951b 0x21bc39b892b141a) (w 0x21be2a3888f054e 0x22ea439c61b09b5 0x78c4ee48bb83ca 0xcaa3b4c79b0ed2)) (q (w 0x27760a0829f853e 0x2a3e27b8a1d1465 0x2a4617a82f10b21 0x16da465c8cb1429) (w 0x10f441241398272 0x189631284ec8b6f 0x2222549c33306d5 0x18f428b4a958fca))))) (q (q (q (q (w 0x2a661e589b2952f 0x22e24abc3cb12ad 0xf4406348b98a1a 0x2a6e1e68988818f) (w 0x1e0a530c2a714c1 0x29842718817147a 0x2a1c2e8863f0f72 0x4f432047838452)) (q (w 0x29860998582947b 0x2a762948a9714ad 0x2a7e2ae865b087d 0x144e2be85130941) (w 0x15ee3bf879d0af5 0x1c42550c0cf0b05 0x20ba551c09d142a 0x2744200482f817e))) (q (q (w 0xb2c1b549d18dd6 0xbd40e482d4954b 0x2aa60c882da954f 0x244650289110af1) (w 0x162c530c12f14c1 0x2aa419b81cf0392 0x17643be831905be 0x2aae05f85810b36)) (q (w 0x13b2550c0cb1541 0x7242f64aad89ba 0x2abe1088215039e 0x1d4605f82170ea1) (w 0x1362558c26f1309 0x16322dac58b0b6a 0x1a92559c07300de 0x2acc0de4ab58d0a)))) (q (q (q (w 0x2ae626f8392956f 0x2aee292803f073d 0x2af611f824b0a45 0xc7418c80970529) (w 0x18ac28d4295817e 0x285a55fc4d71112 0xc0451441d783ae 0x2b0e1d5811a9583)) (q (w 0x246a14bc5cf052d 0x1ac36745cf844e 0x25e04b82969237 0x99214bc5350a45) (w 0xc84132427784ee 0x1a14064867e8643 0x344433453588c2 0x1b0c03b86a0958b))) (q (q (w 0x2b2614185de958f 0x1aca565c1df142d 0x1ac33c4acd9042 0x175609885d4959f) (w 0x58a568c2230659 0x222569c003000a 0x50c0044ad58052 0x1240434ad7828e)) (q (w 0xc0414e844a95b3 0x112e0a080088603 0xa342ef4adb828a 0x2b7e013811895bb) (w 0x46a516c1d11459 0xcaa570c45708be 0x14a43694ae38542 0x2b9e3e9822e95cb)))))) (q (q (q (q (q (w 0x2ba60e380bd05b1 0xc7a575c3eb04a5 0x8fc0e2431f842e 0x2bbe13f806c95db) (w 0x1a9a578c1d11269 0x28ca579c6cd00ee 0x70c1404af583d2 0x1ac3544af78382)) (q (w 0xa420a4af98362 0x1056046808707c2 0x1a6257ccaf90cf1 0x6ec41041a38346) (w 0x2bf603486a895f7 0x24122d7c0a70b5d 0x28ca57fc98f048a 0x117c05c4b0185ba))) (q (q (w 0x3d205cc17f030a 0x22bc17282e703ce 0x2c0e13e836a81eb 0x181c46f4b058372) (w 0x252246fc66711ca 0x137c4374b0784fa 0xb942d784fc9613 0x16be0ef84df05d2)) (q (w 0x2c2e0e08acb09c5 0xba4240801d0729 0x2c364d488aa872b 0xe2c07487530011) (w 0x148a3a9c8e3110e 0x220c5794b0f8f86 0xd2c5824ac7958e 0x2c16279848095e7)))) (q (q (q (w 0x2c462a9847909f9 0x233a589ca110805 0xdd4217855908b2 0x193c20183e10826) (w 0x280446743e18716 0xf841718b1109f6 0x25c423f43e18716 0x221c1c585531623)) (q (w 0x137c4cc85c4962b 0x4dc33945c59416 0x19de0c980690cee 0x156e0e0855b116d) (w 0x2c42254c1470951 0x2a6c3bb4b118716 0x1c7450888cf124e 0x28cc1c5894f12e2))) (q (q (w 0x14461e585108eef 0xd3a54dc1c11595 0x10640044acb8532 0xa6614c87b9067e) (w 0x248c11288010011 0xd0c0dc836a8833 0x20061c5847e8f73 0x1f62491c22d0a49)) (q (w 0xe8424a47d98e06 0x1f6258bc47d0902 0xe2c3924b198a02 0x2c0658088409637) (w 0x6f23a9c4370ea5 0x2c541734b1d84da 0x10a417343e187c2 0x216a214c32b0652))))) (q (q (q (q (w 0xdaa42dc01b08ee 0x22e258fc1b7137e 0x71445f836f0602 0xc0626f87c30a76) (w 0xc04127824b06d5 0x1cbc26f80090aee 0x1354541430190da 0x22e610b8a9d0fd6)) (q (w 0x195c31582831221 0x244638188890ea2 0x137c2bb88a3146d 0xd341b548a3837e) (w 0xa6e06a829a946f 0x77c45180e305d1 0x1cbc43683010012 0xa0411f89d49147))) (q (q (w 0x712140c9bf06d6 0x22541c8af053a 0xc1c013827f15b2 0x2bcc0dd872f1506) (w 0x6fc13f8a3695b3 0xf2c20a4a378382 0x285a20ac24d0f82 0x5fa0f5c8af03d6)) (q (w 0x11ac117803b007e 0x11aa117c3490166 0x7ac013827f15ce 0x138c0dd8af3045e) (w 0x8be12a8a8283d7 0x1a5a1fec56107f9 0x199234bc8851106 0x29ec0e24a178a52)))) (q (q (q (w 0x2c242ad834f0012 0x51442c434f854e 0x24740044ae78446 0x77c10284f69643) (w 0x21640a280089647 0xd0c1b581c5047e 0x139459182551596 0xd0c0db836b1642)) (q (w 0xdaa590c3050f76 0x22591c343036e 0xd045814b25845a 0xc144368b209607) (w 0x2c9e1e780089643 0x172c0e2804115fd 0xa740f381df0012 0x237407782e705d2))) (q (q (w 0x213c3e28a0695ff 0x213e0778395162e 0x19b446e83db0335 0x54454f43db8366) (w 0x240cd819905c6 0x137c57f8a3303ce 0x79c0b64aff91ba 0xfac540416d8012)) (q (w 0x1c5a1f5c5390a6e 0x137c58045378ac2 0x2c0602085849503 0x21c04683ab005d) (w 0x9461288a66805f 0x4e24eec34513b9 0xb3c29a41398352 0xc6e05f831a8353)))))))) (q (q (q (q (q (q (q (w 0xc6218ec0bf0639 0x2fc30a4319817e 0x18560d5866c8a6b 0x250207fc0a701fd) (w 0x140af494186ae 0x29161558a4482bf 0x22f23bec0bf0ef9 0x2fc47548bd817e)) (q (w 0x15fe0e0857e91d7 0x1552533c3591551 0x6c43b54aa989be 0xd5e1ab8a589653) (w 0x2a9a520c0bf1481 0x132c4ff4a5986aa 0xc7e05f831e8997 0xa9c1738195136d))) (q (q (w 0xdcc49449b786ce 0x11061ea844108a2 0x252c0a788570ab5 0x2514153834f0012) (w 0x191c50f434f91ba 0xa942e580ef02a6 0xd9c07782e905ce 0x91612281c48b97)) (q (w 0x23fa323c5290dc1 0x1efc30486050efe 0x8b402186e1131a 0x284c0d68361065a) (w 0x2f437186d70362 0x3940758009032a 0x15bc4cd857881cb 0xbe4326877f0972)))) (q (q (q (w 0x21d433388890cb2 0x3ae2b080bf0672 0x101c37088630db1 0xddc26b84230d9e) (w 0x13b42a784cf0a86 0x1bc4331863b09de 0x1b7c2b7864b0ca2 0x25fc56844ef8dea)) (q (w 0x13bc51a81e702da 0xba414182a5038e 0x3941b3836105ce 0x9540d986e70cf2) (w 0x1b8c07586c70ac2 0x6c434486d71426 0x103a072c1ad0d32 0x150c2b2856305f6))) (q (q (w 0x103e2b785750a7e 0x1b84523873b0c91 0x2f423783770df6 0x13be05f82550dce) (w 0x2fc19c85291221 0xa0c46685de8aeb 0x15d437084df1416 0x103c27f86f509de)) (q (w 0x199c31d864d0c0e 0x1b1c05f833914ae 0x95437380e5136e 0x6cc33c81ad0d32) (w 0x1b5c0d88a130d12 0x1bc213838081cb 0x141c236846f00e6 0x1c5c2b780c300ee))))) (q (q (q (q (w 0x1c0c3258a130d12 0x2bec277c6670c0e 0x6e4410456f8ac2 0x1aa42b786e28aeb) (w 0x15be0728a750dae 0xa9c53e88d30655 0x11b446f86c7083a 0x182c09187b3024a)) (q (w 0x15d434c873f11ca 0x67c50a86890186 0x39435486d714ea 0x3943548afb0ade) (w 0x15be1bb880a81cb 0x12ac25382a902b1 0x23cc30441598aba 0x232c37f864b0c06))) (q (q (w 0x2a2438b46038fba 0x158430186c7017e 0x24840b646038dc6 0x192c09188e882db) (w 0x5b417685930332 0x22443df45938b52 0x158407286890b26 0x164e36b86d90846)) (q (w 0xc140cb814f02d9 0x1b8c3ee859301b6 0x36e07286030dbe 0xbb434c89210fcd) (w 0x28543448aa301d6 0x1b7c47d86e30ac2 0x1b1c05f80e50c06 0x1b6206dc9df01b6)))) (q (q (q (w 0x29cc39f40eb91d6 0x1aa450a86890186 0x30e06d8a750dae 0x2c8417281f9115d) (w 0x13342a786990506 0x1cfc33386130c8a 0x1aa436c84230ac2 0x9541b586d70dc6)) (q (w 0x19620b6c30514ea 0xd0c2c9c6e30f7e 0x394061816d0666 0x28aa0b6c0db14ea) (w 0x182423884870022 0xf6425982e7017a 0x128c24f82830522 0x158409b84230a9e))) (q (q (w 0x1b8c35486d90d8e 0x181c322879d0dae 0x36c53a86671112 0x30e061830502da) (w 0x269a0b6c4ef0dad 0x79c14c42918686 0x236c0e282e5115e 0x2424004429984fe)) (q (w 0x12c429483070dc2 0xcfc32c8579038a 0x2c0c14c836b0666 0xc143dd86571046) (w 0x1aa42b0816d0e06 0x29d407282550dc6 0x22120b6c0c301b6 0x158427742998342)))))) (q (q (q (q (q (w 0x21b400443d98dc6 0xa0c29188af07a2 0x177c293820f0dc2 0x4942bc85a30b82) (w 0x462259c2550672 0x51c03f800901be 0x13ea06fc1830312 0x7ac1d0898305c6)) (q (w 0x1b841668ac10232 0x12fc47f85690052 0x2cc06f84b1097a 0x71414d84b30d32) (w 0xdac135827d04fe 0x1b8c2b086c704aa 0x2c2c17040df860a 0x35400441eb837e))) (q (q (w 0x22bc17383d110da 0x177c10782830a46 0x26fc34c8125117a 0x149c29486e103d6) (w 0x208406f83330af2 0x1b1c2b083d9060a 0x1dcc36b86e30d52 0x1c0c44485810cae)) (q (w 0x36c53a80e504aa 0x1bd2061c16d0186 0x1a24207846f072e 0x277c57e40d5942a) (w 0x18ec325860701aa 0x2fc52b87030cce 0x24ac17486c7017a 0x9fc10281f90cf2)))) (q (q (q (w 0xc0c1b586d704d6 0x1c3206ac0c301ca 0x36e2848507081a 0x29dc3af875d13ad) (w 0x2c2411940df8a52 0x5b61b2823f0bb6 0xd64354880512fd 0x14a428b862b1112)) (q (w 0x151c49f84d50dc2 0xcac107816d06d6 0xc3c153873d0f0a 0x27e436f416d84aa) (w 0x18ec05f85291172 0x2a42ae41eb94ae 0xc0426f82e701ea 0x714541829d15fe))) (q (q (w 0x1cec36740f586ca 0x22d4267854306ee 0x275436f86f509aa 0x92c11f867906a2) (w 0x7ac37080f504fa 0x18ec072825504d6 0x30c3638a570e26 0x37e06f86e081eb)) (q (w 0x1f6437a85011502 0xc144bb8a15046e 0x195c07a836b05da 0x295c381863b0c7a) (w 0x3940b686c7017e 0x35606a80c30a8a 0x3d650a86f50fb1 0xd0419f857f0389))))) (q (q (q (q (w 0x2fc488416d86b6 0x1b84294816d0d8e 0x1354312416d8666 0x29d40e386df0dea) (w 0xd3c4958b0910de 0xc1c50a423f84aa 0x1b3c1548717164e 0xdec29188b7130a)) (q (w 0x22d429381c706f2 0x1b7c37a89f909da 0x83c23584d509be 0x1c4c31d80bf0b46) (w 0x92e0f881bf14ae 0x16bc07a82590529 0x22243b98545059e 0x7c613681f1017e))) (q (q (w 0xf6c0f888a315b1 0x6fc1a6824b0dce 0xccc07282550382 0x1b1c05f85810dae) (w 0x3541ad816d047e 0x23433c41f18186 0x9342a1840f080e 0x295c31d8a830dea)) (q (w 0x1b1c05f87030c96 0x11aa125c689142a 0x137c3cb824d849e 0xf2c20a839c85c3) (w 0x1f042a185350db2 0x2a0c37a824b0506 0x168c10782e1115e 0x18ec2c0833304aa)))) (q (q (q (w 0x2fc444877314ae 0x95c4c0424b8d8e 0x90412782950a42 0x2a0c36f86f501ea) (w 0xccc2a282cf04aa 0x1b1c05f88890ee6 0x1aa212bc26d04de 0xb8457f820f0bd2)) (q (w 0x1b5c199868904ae 0x95e3638a570e26 0x105414ac5350db1 0x228c4578a830506) (w 0x1a6412586e704ae 0x22243b981f1137e 0x5b411f86c7017e 0x39412a835b06be))) (q (q (w 0x1b7a061c0d50186 0xa4a06ac6e30a6e 0x1edc4e240018002 0x19e40d186a881cb) (w 0x1b8c1fe86e08347 0x8fe381865703e3 0x1a62125c84d14e9 0x1f5c2a742578342)) (q (w 0x1bd4141841d099e 0x1b3c17383950ac2 0x3bc3ef86790dc6 0x1bd438742938366) (w 0x2832170c6e30ac2 0xb8e15384e11596 0xc063df88d70db1 0x1a62183c5f506fd))))))) (q (q (q (q (q (q (w 0x14f2075c6e301d6 0x14042b885431562 0xd4613a8762869f 0x164430d81cb1559) (w 0x15c42b285f106da 0x18ec389864b124a 0x295c381848d0916 0x1bd43678b19046e)) (q (w 0x72e36f81c50d12 0xe6a0ebc1c103ad 0xbe4246848b11ea 0x6b441142fb85f6) (w 0x175c52343798372 0x1dda1cac0ef0366 0x253c3e78b1103fe 0x7c419d8590872f))) (q (q (w 0x18d432b85f10ebe 0x1c0c246848b0976 0x158443a8237142e 0x1b8c34481c50a52) (w 0x8fa0f8c6e10d32 0x8de34c86c70672 0x1c8211fc3031535 0x20c425887bf076a)) (q (w 0xce409285290ff6 0x1a6436386a90dc2 0xce4092831a87b3 0xff6593864e87b7) (w 0x1b621b1c4b706c5 0x22f4141812d0e62 0x1b8419c82170ea2 0x1acc27086c70d32)))) (q (q (q (w 0x56432a88aa881b 0xc0c0eb4159886e 0x1b64141831e83af 0x15c42af87a50aae) (w 0x1604333859b0c9a 0x1b1c37086a90dea 0x83c18c431f89c2 0x246c33c440f8666)) (q (w 0xddc0e387a6882b 0x38c182847f05d2 0x12ee06186b28967 0xbec34444cf8b96) (w 0x1dfc31d81bb05f7 0x35444486691046 0x1b8c17086f50ac2 0x133c35984ef94ea))) (q (q (w 0xba40f38a1e899f 0x297229bc36701de 0x153e272853d872e 0x238c1948a2f1649) (w 0x152c2a6841d0506 0x14f22a5c8890fca 0x1aa42a7854b09aa 0x1b8c2b0853714ea)) (q (w 0x12ec267836706c2 0x1e1420444cf8d66 0xa9c39b89450656 0x10261b08367099e) (w 0x92e176824b05c1 0x18ec17dc4b305f5 0x19a4241877f0c46 0xb8406a88890cce))))) (q (q (q (q (w 0x1bd42b0879314ea 0x1acc259c6df0dc6 0x1b3a267c4bb0812 0x153c1fec07707fa) (w 0x2c0c51a80f101d2 0x106229bc6a91046 0x8944e383291206 0x2b6c16e832a8833)) (q (w 0x106427281f109ee 0x71424184ff1272 0xc0c1ad85730ae2 0x14dc17682ff060a) (w 0x222433387e50c9a 0x1b8c2b0879314ea 0x1acc26784bb0812 0x1acc53a830083e3))) (q (q (w 0x215c19983430246 0x1cdc416836b018e 0xb8c49f87930bb6 0x12ec0f882a70812) (w 0x13cc4708008818f 0x29ec416882703ce 0x156c5658a0d038a 0xa9c25d80c71612)) (q (w 0x144414940c783e2 0xde427780eb046e 0x30c271824b0966 0x16042cd873f0c26) (w 0x1b1c05f88890efe 0x3aa0f8c0c70d66 0x1b1c47d81ad0fde 0xa643a483da8497)))) (q (q (q (w 0x2bec0dc86890d32 0xd9c12586a91046 0x166c39f86130b32 0x2fc444877f0b02) (w 0xb9a125c6b30d8e 0x15c41e882ed105a 0x149c107899b0a46 0xc7414182890972)) (q (w 0x4941ed86590af2 0x1a6407582370672 0x166c39f86130ac2 0x1934444877f0b02) (w 0x1b1c05f86e30cce 0x3c407483fc81d7 0x1dc2eb86ce846f 0x9ac0f586e1046e))) (q (q (w 0x2bcc0e2834906d6 0x7ae11f86c71042 0x24e45668053005d 0xc1438881c50906) (w 0x7ac17682ff06ca 0x92c3c986a901d6 0x1b8c2b081f1047e 0x1acc36380bf0186)) (q (w 0x10dc14a40eb818e 0x2374173884f0506 0xd9c07781b30362 0x2f42e286ce81df) (w 0xf6c44280770506 0x103434c80ef0d52 0x3ac061819f06f2 0x16042cd873f0b32)))))) (q (q (q (q (q (w 0x31c35986c7017e 0xf6c51b86b881df 0x16042cd86991046 0x1acc35486c7017e) (w 0x8bc13f836a83d7 0x2824421416d82da 0x7c609181370db2 0xa0c04381fd05c9)) (q (w 0x2402481f10636 0x177a117c0f101d2 0x77414182a903e2 0xccc11782e905ce) (w 0x5b4541827f06d6 0x166c0f5882315e6 0x1aa436380bf0b02 0x1ca4503416d8d66))) (q (q (w 0x25841a781cb080e 0x1a24241848d0a1e 0xc141818b19063e 0x1e4c0b682ed05fe) (w 0x199c31d864d01de 0x2fc06186df14ae 0x151406386b30d8e 0x149c4ca40ef81d6)) (q (w 0x242d285770efe 0x2f407880e90d2e 0x5b45888a5c82db 0x137c0ac87bf02db) (w 0x67c36383d90d32 0x3ac07783950d52 0x15d406386b30186 0x1acc06183950d52)))) (q (q (q (w 0x6840b641cb81de 0x228c0ac86890f7e 0x1b1c1ec869909be 0x3ac0e587930d52) (w 0x31c35980c301de 0x1dc3a986ce82b3 0x11a0b6c8830db2 0x16cc30d83dd0b3e)) (q (w 0x37c26d833704da 0x1dfc31d8a770a32 0x14a42d285a70c56 0x20c2023c6e1042e) (w 0xed402080b90666 0x1b3c1f0864f0382 0x5b40c6804900ee 0xc44108079008e))) (q (q (w 0x3c407180e90012 0x151436386b3017a 0x1b84294816509ce 0x7145798a46808f) (w 0xb9c0ef8b15053a 0x11e359804705d2 0x1f0c1b789bd130d 0x9444108af30a76)) (q (w 0x3c407480090aee 0x2bcc140407989be 0xb9c0ef829d038a 0x137c451807905d2) (w 0x1e4c3548159008e 0x30c07780eb0396 0x13ea023c0c70d66 0x24e40f383911406))))) (q (w 0xf644108053005e 0xc1418189771502 0x1e4c354804706ca 0x30c07580ef0396) (w 0x17c0c70d66 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,900812294585450633),(18,65289410570967669760229511),(21,954875282531164297),(23,12282347614),(27,1012735900909727103666564030482),(45,544755279439118145865691332752),(46,53199082463666751790989448),(54,113260302041135),(75,34456525915544701768908806),(78,95),(95,516155),(105,87971601784979),(106,1089997559969808446),(109,3874194602381415907345),(114,103916399681711),(122,8486466127795843481656),(127,103366643605651),(129,126456051392551),(156,87421711753363),(173,65893947393870761792094364),(174,981886983952629915),(175,1099011909875818634),(209,86871888756769),(210,79167052046361),(212,711652309847171095),(222,222104838832168),(235,1089973376687399081),(256,842274846889312426),(268,17531121683048928624328710),(286,124523344187269095199424524),(290,130304208887976),(291,102816082665626),(294,1067482319471222954),(296,1941645),(299,85764121813017),(312,711647909250457630),(315,96218878656657),(328,120409073991837),(331,1058458625931321514),(333,828762948898070675),(335,846779546430816403),(344,8486466158037581258886),(353,73450582456316567458594962),(354,102816753819818),(367,1414162722278776874),(368,1089997559969595448),(373,968374537145409671),(381,517290349469270063785267109564967088234553),(382,2103172047373022330904),(387,15052930516600733884422),(390,101717040799896),(396,1414163272303001642),(398,1414163272302936090),(400,851283145924149423),(401,6973675491067398676618),(424,15772016813),(425,25390246441296929262764057),(427,11437373169657520111647),(433,1711431086426775581),(438,222656742391880),(448,30830486416546749686562822),(457,8523413693231168536710),(459,1089998118585032911),(461,940945655312424625848357388345),(462,13825605713),(463,120410416431258),(465,128108541436054),(470,1094503917571219657),(478,32039633624114613744893962),(489,71032730812578761746538634),(490,8634062630277010899082),(493,1414162721943052317),(499,111611974123661),(501,130307832676497),(502,96768768680071),(509,8523382168583801094294),(517,3948026613573687312401),(519,1414234198319259698),(522,13825605663),(523,14027440272),(527,27506272503542194532073478),(528,1094475876803190950),(530,8523206506205483950226),(532,6936818046012461826182),(536,118211795427475),(544,599233709255209296722970951818),(549,842259452384067718),(553,120410952949907),(557,977380085656101010),(561,129207784546474),(562,10201014327),(563,70730646787499311108415622),(564,977373487780929670),(565,129207784276138),(569,120410952958111),(585,14564376781),(596,8117553796212875042955),(607,121510733349021),(609,14832844956),(610,113812742299787),(611,8966135548799832473746),(612,1058472370632253579),(613,12765628834750780792858),(614,1558295504352436253),(616,12617969311018801094687),(617,11745411233),(628,100067236364351),(629,8338874179505261527154),(642,842260551895761030),(648,8670987648569691291822),(649,7708172336237054321208571025776666),(663,1711431637256339501),(666,1414180314733232157),(675,1094498966815842487),(695,129207314800711),(699,129758144512139),(701,1032515441575013017177448480794),(704,28991799358),(705,213856219643910),(706,1035945575932575878),(707,216055242899462),(708,218254266155014),(709,213308745809960),(710,222652312666118),(711,224851335921670),(713,8929206002162405457980),(714,111829918476942290041921591),(715,129204361674891),(716,3514655),(717,3547451),(718,1914089222441615402),(724,102815075917963),(725,3547423),(728,220455571390504),(730,3911169165217732329512),(731,1094495670428459155),(734,164378196393990),(735,10551929453568162258970),(736,11585037195888474431514),(737,10603847727),(739,3481903),(740,3547439),(742,1058472920723611783),(743,846779546028187787),(744,11745444001),(745,12618090910408166268950),(746,225330477396380492665574211590),(747,127008023109782),(748,3547447),(750,1657420881280696400),(751,423371354281492506),(752,842269348391436422),(753,986402131471908998),(754,2842939),(755,118208171557011),(757,396364600662482975),(758,17833685210871661313736710),(759,1058466873409683661),(763,222657078026316),(764,56825896815999337094086801),(766,3514703),(767,3187027),(772,12618662937388286410774),(773,3514711),(774,3383643),(775,2842911),(777,3514715),(778,87421711687819),(779,1053937981860438171),(780,8633918497494601515146),(783,16443408573),(784,1878064824006098994),(785,3449191),(787,842273747646120104),(788,32644945142697761582694417),(789,3416427),(790,62871706577752443885592712),(791,986406526632845459),(792,113261375897744),(793,1053958323832209555),(795,481935743032721456),(796,206715971493944),(798,3481963),(799,102816552321087),(800,10671595674),(801,114363102060679),(802,3449203),(803,1917037),(804,481936842544365616),(806,3449209),(807,127008023109834),(809,86441553801710807428620317),(810,133605831188693),(813,133605831123122),(815,118210050654367),(816,481942341042176062),(818,522476936711864382),(819,28186492990),(820,28454928446),(821,24361287742),(822,87971601817739),(826,1058470169796755610),(827,47524322875161557932398246693529968662),(834,963870386016215063),(843,708167594684214036332414230550),(846,842272098110234792),(855,3468402267056396288026),(874,133054732345422),(882,1094495120471548102),(883,11678122033),(884,14832836817),(885,13893189833),(886,118761685925959),(887,1035907085977903135),(889,2548015),(890,1884265),(891,129206509478033),(892,102260688543771),(893,1094503917638443206),(894,119311441690777),(895,206715971493976),(896,8486484160886587252763),(897,27716730942),(898,3837314614587719729177),(899,986399381686542483),(900,98416425255046),(901,3121467),(904,522469239727571000),(905,3481959),(906,34760565381074805980643366),(907,522474187932762174),(908,1058466873409683663),(909,968389932254576791),(910,127008761249990),(911,118211393175687),(912,1094495670428688586),(913,119311441748175),(914,119311240388806),(915,113813212455110),(916,118211460325511),(917,116562259992721),(918,71334740879533037279838348),(919,1094475876802961555),(920,1094498968963571890),(921,129205167055014),(922,91277699689437103546294314),(924,828762948495417479),(926,1094478076094898346),(927,28723363902),(928,23287545918),(929,28413114347620815381717014),(930,10738720915),(931,113812943978641),(933,87971601784967),(934,954876934013632657),(935,968386083359498375),(936,3948026603128125538351),(938,69823804979453883109982342),(939,1044962120431952007),(940,1094477525801844870),(941,16443408569),(942,208914457518133),(944,118211527385238),(945,129204428857517),(946,837771247731761298),(947,65289927304997658451706002),(948,127008761110703),(949,118208238706841),(950,8929066404873044705419),(951,3449143),(952,102266796490815),(953,3416379),(954,2580767),(956,10671571097),(957,7896026205551691227270),(958,423370803921633306),(959,3416445),(960,102816552460351),(961,129205167054911),(962,103366643826827),(963,120409073901718),(964,842269349062525062),(965,1053962173465280650),(966,102815008776326),(967,102815008735371),(968,1062978718233223343),(970,6383294111765882896523),(971,1094504467595583658),(972,120410416038027),(973,127005875372207),(974,3416411),(975,1094503917571162290),(976,968390482077540556),(977,990912328639307915),(979,196819494158374),(980,1053944579131490459),(981,8633787858466026315806),(982,128650578813027),(983,10671595659),(984,66196252509633430609363084),(985,119857236664347),(986,102816149790859),(988,842274297200484497),(990,119310904770704),(991,14631010397),(992,129206173802669),(993,15906513068),(994,14295900304),(995,1089992620221554834),(996,1044962121573064870),(997,127007553347719),(998,13356541721272637874250),(999,1040455773166624934),(1000,114363102093451),(1001,6494024117452704669832),(1002,8486484158686758821927),(1004,468426044199125048),(1005,73146948904731627220058258),(1008,120407261962379),(1009,1918659564040838266886),(1011,87421711696006),(1012,203417369329714),(1013,3468267135425726201894),(1014,96218073194631),(1016,1053944579131490442),(1017,711652307833905182),(1018,118211392823431),(1019,10671570967),(1020,13208332681418425950255),(1021,3948017595378309505050),(1022,8670987639222433071242),(1023,129206509420683),(1024,1040450275608486038),(1025,129207784136843),(1027,10805829656),(1028,88521356812343),(1029,129207314800838),(1030,12081045679),(1031,118208171532426),(1032,8523413684433464967302),(1033,11745411115),(1034,11744403495),(1035,129205167063215),(1036,120410684514451),(1037,792729752423358603),(1038,986406529451647123),(1039,1058466322848153759),(1040,9664061471),(1041,10604380207),(1042,990912328639144083),(1043,1094477526070509718),(1044,833253901725696136),(1045,11745444009),(1047,11585073225236054728730),(1048,32644945066126123295170586),(1049,761196307687768200),(1050,986376289995923603),(1051,11437499272096421175334),(1052,1058466323049865370),(1053,851283145722814619),(1054,11437733460926311882774),(1055,208914390679612),(1056,133605830893746),(1057,1094495120404332698),(1058,202317320814640),(1059,118211594215559),(1060,121510599164104),(1061,96768768565387),(1064,6936818041062713081990),(1065,12416573609),(1066,121510196502728),(1068,102815948423322),(1069,119310837670039),(1070,1094495120471548054),(1071,1657403834890846255),(1072,1094498968963555482),(1073,1058466322915647686),(1074,118211594494102),(1075,819750799357165599),(1076,11745443985),(1077,120410617782426),(1080,124807925784691),(1081,222109000056931),(1082,517965640100200504),(1083,102816283861146),(1084,3948017612972844769342),(1085,127007620407462),(1086,8634067138824709456076),(1087,199018786078794),(1088,109412682498185),(1089,10551947470165694996502),(1090,86441664356061815668711446),(1091,1040449725517127830),(1092,27918057534),(1093,13356375013869390274602),(1094,87421443252359),(1095,1099011914909311159),(1097,120407261962397),(1098,55616491349509745386070151),(1099,226507180834876),(1100,102815008735366),(1101,3468267139824309649430),(1102,3468379733113528795161),(1103,118761685926023),(1104,113813010128967),(1106,10671538321),(1107,15975159621249294188566),(1108,8486475169637500305608),(1109,133605831114962),(1110,9039940540592490430638),(1112,1094503917571178706),(1113,118208238706823),(1114,196819494387782),(1117,1040455772629491847),(1118,423371354281426970),(1119,129206576603275),(1120,208923651702844),(1121,12765561280205473407007),(1122,186368428949510),(1123,129205167055017),(1124,73450951463264434129682638),(1127,1040450275608510671),(1128,1612380482799722594),(1129,16443482301),(1130,9664323631),(1131,601692659760069931654302892058),(1132,981886983818403975),(1138,3468267126628559306774),(1139,968361341193633926),(1141,940939013525358918276846411805),(1142,129207784677578),(1143,1094503917571113162),(1144,129207784538314),(1147,1094503917571063974),(1148,118761684885527),(1150,972895731106177177),(1151,208914927673436),(1152,8929206035155875692742),(1154,1094504467595583690),(1155,1040450275608436886),(1156,1058466873409495179),(1157,103915392925853),(1158,118207567044679),(1159,70124486732194071539032209),(1161,127008761258150),(1162,1040450275608019079),(1163,73146911988722182323912850),(1164,8929066404872709161106),(1166,1058449279075721355),(1167,8929282601847367581903),(1169,1058470170803527819),(1170,202317119479885),(1171,8929264583050610270409),(1174,534854176828936409132123234440),(1175,1040450275608092807),(1176,972895730300870791),(1177,8560329705972183711912),(1178,13208386729564038815782),(1179,1094503917638443174),(1181,990912328638898323),(1182,8929070911221921120426),(1184,86441664338046867269173273),(1185,206715904393272),(1186,1094477526137757831),(1187,1094478076094898330),(1188,6494033124652764766344),(1190,129207314809039),(1191,1044962122311327951),(1192,1040455769877831815),(1193,995415378779332754),(1194,986399382491603098),(1195,129207784661199),(1196,208914927550524),(1197,1612345298024587305),(1198,121510599155912),(1199,127006881923177),(1200,1094493471136735379),(1201,1094495119531794579),(1202,1094493471136465043),(1203,932353985255563403),(1204,851282596369686674),(1205,1094495670428213395),(1206,1089990971155439762),(1207,1040449725315375251),(1208,127008761389254),(1209,130306356682952),(1210,129207314800794),(1212,8965964399367460831366),(1213,792729751819272330),(1214,972895731106570441),(1215,87421577379898),(1216,1612413468148555814),(1217,15638143153),(1219,1094503917571080390),(1220,116009685147786),(1221,118208171556999),(1222,599229175598864247485581377675),(1223,1094503917571096746),(1224,11745411217),(1225,70730204169238078947467402),(1227,963870386017198219),(1228,118211392749703),(1230,1058448728715903115),(1231,1842004685268148230),(1232,1058470720626352294),(1233,1824007878944710662),(1234,102816485294234),(1236,133605831155925),(1237,1094503917571219669),(1238,87421510426771),(1239,1035927981598785670),(1240,8671005642625087791238),(1241,120960977551507),(1242,1094495120403939478),(1244,1094478076094881962),(1245,1094478076094660755),(1247,12684951709),(1248,8117414157133615882380),(1249,1040428282691272873),(1250,12685107368),(1251,103366643761299),(1252,100617126535303),(1253,12416549017),(1254,1040448076048335047),(1255,1896072624640639014),(1256,121509928059024),(1257,73146911988722732079726738),(1258,129207784317098),(1259,4206317070397085155368),(1260,968361891486474387),(1261,972895730300936330),(1262,102816485187731),(1264,986391685037899935),(1265,12215238719),(1266,806231754809622662),(1267,8486321992267675230262),(1268,127005338452103),(1269,10603716663),(1270,12215107647),(1271,91819959640199),(1272,127005405601927),(1273,1058448728514551943),(1274,229255355842634),(1275,96768768532615),(1276,202317388111920),(1277,65289410570967669760229521),(1278,7969898747490334834833),(1280,15638143144),(1282,13355929156955920621615),(1286,133605830852786),(1287,11745468586),(1288,15638077608),(1290,14362542169),(1291,522476386956050494),(1292,96768768655403),(1293,129204428857483),(1294,15637799081),(1296,1053962173465305226),(1297,6936818041062713122950),(1298,115459191160925),(1299,12081045649),(1300,65288783476248604570755208),(1302,108202698242195238399959087),(1303,968375087236792467),(1304,114363102224523),(1305,127008760987814),(1308,63228093120572),(1309,127005338452137),(1310,12550660253),(1311,113643307179340436815118376),(1312,11437499272096421175318),(1313,1094495120404078731),(1314,9003105611335123452051),(1315,13825605679),(1316,8486430115490425069607),(1317,981870484633411611),(1318,119860592730187),(1319,8633913996085943459883),(1320,118761685925911),(1321,711654509138894875),(1322,6862891406993494630427),(1323,28454928443),(1324,1396146124410445865),(1325,7969961829223145488518),(1326,13824811039),(1327,13825720367),(1328,1751932692720738310),(1329,129207784300714),(1330,1099011912090706067),(1331,93693780387187691532574747),(1332,968358042658816138),(1333,118207768879242),(1334,1292583126337576989),(1335,16443654361),(1336,539805937133561809179447034001),(1337,15828396406213748391958),(1339,1630361895557357615),(1340,56826413437437686773571754),(1343,972895731106341011),(1346,3383358),(1347,129207784399023),(1349,13356235439114648641610),(1350,1058470171944239243),(1351,127008761045158),(1352,224853953536044),(1353,101166882226237),(1354,24898158654),(1355,1914089222441812010),(1356,1058466873409659027),(1358,481939042507120682),(1359,8966135553199758000274),(1360,1751930493697449994),(1362,1103483075923673248),(1364,1099011915513651410),(1365,28411933724469953783218207),(1367,2176963526717933445159),(1369,222654258995218),(1370,7896026205551489368087),(1371,1918673077040220200978),(1372,73450914551752541345202310),(1373,8670987648569691422859),(1374,129206173704365),(1375,34760565381074806249078826),(1377,65289705903524282327285908),(1378,6715398548336115179543),(1379,5801308950768048777592174132060182),(1380,806196014372839450),(1383,9664323615),(1385,981886983952621703),(1386,7674750846159474008204),(1387,120407060603014),(1389,102814874558598),(1390,4243174508307478405146),(1391,55616823422429918951276689),(1392,8154420235271450837128),(1393,1094478076094881946),(1394,128656685768782),(1395,102815948316811),(1396,11437733509854981980215),(1397,63173938086708093874684044),(1398,98967926169768),(1399,927838841360072751),(1400,108203104088588605979025455),(1401,101166680875153),(1402,8523413675636835025030),(1403,99517682008208),(1404,88520954871887),(1406,10603585553),(1408,8486466158036507517062),(1409,842274296999182481),(1410,8523418197380820164758),(1411,779210707002597512),(1414,133605831155922),(1415,1058460824954568874),(1416,1040455773166624918),(1417,128106997792936),(1419,968390482211307670),(1420,463922444571754552),(1421,1040450825364340943),(1422,1819482840048721960),(1423,828759099734991001),(1425,842274297200484505),(1427,1058459725509836934),(1428,14429708441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e1b489c90bc1 0xca203cc9d506d5 0x29e205cc2e504be 0xd94181835b0d3a) (w 0x189c05c40c385fe 0x10a205cc27504f2 0xdac4e48047054a 0xbc06180e50172)) (q (w 0xf3c58788be808f 0x30e02182648173 0x992063c2a9145d 0x1ce400440df9486) (w 0x148411081c50536 0x149c29486e10aee 0x158450a84850736 0x138c37180d505c2))) (q (q (w 0x195c31a86f503ae 0x1b5c36380bf0e06 0x161459386e081c7 0x150c4fc839d0a52) (w 0x30c2c240e58dbe 0x71c3d3837b0d9e 0x39413580c384ce 0x1c5a072c6df0012)) (q (w 0x2994397855f142a 0x39413d80c281d7 0x30e36b86df0012 0x27240f084211019) (w 0xbc07180eb0186 0x188c38186350dea 0x1b1c36f80bf0cce 0x120c17d40c3808e)))) (q (q (q (w 0x1b8c06a82e10ac2 0x1c0c32b86350dea 0x1b7c05f86670c46 0x1b8206ac0470d8e) (w 0x101c1ce8529117e 0xe72071c54313f2 0x1b8433084070806 0x71c3d383771436)) (q (w 0x38e071826b04ce 0x101c28c84011499 0x14a4330820f0086 0x286c06f86e104ca) (w 0x18d400480e304f6 0x188c444862b0e06 0xa7440640df8cce 0x31c06f82eb1392))) (q (q (w 0x1bd405f80c301aa 0x11c01786c70dbe 0x158454a854c8187 0xa7436386e3017e) (w 0x1e6c14184d5101a 0x30c0f182e50ed2 0x250a061c047005e 0x116458b40c78a02)) (q (w 0x258415480e90ab2 0x272406f40d58876 0x1bd417080f501aa 0xd94176802f0dbe) (w 0x1b1c05f80c3060a 0x30c1b2879b008e 0x23b44d94047805e 0x104c1ff40c38796))))) (q (q (q (q (w 0x2c40da811881ab 0x38e1158a8c81bf 0x462072c1b502fd 0x2942074c11d08d2) (w 0x275450d40eb8906 0x2b42ae40ef8456 0x195426040f58156 0x5b62a3894482b3)) (q (w 0x68600381571319 0x46a0e5c3c7094d 0x10e441241d788aa 0x72e0e5887c83bb) (w 0x1a8c34a83db0d85 0x78e20e87e883c3 0x2ad20f5c339105d 0x215447641a98352))) (q (q (w 0x220f8c6551156 0x170435a422f8f96 0x26ba11bc6c10d22 0xf5c202423f844e) (w 0xa063a280088497 0x46c08f82c70175 0xa4e17b868c8513 0x1a9c35188790d59)) (q (w 0x27409b849e852b 0x1a240d286a88533 0x132c18a883e834b 0x18f430986570a32) (w 0x2fc52b873f0e06 0x1c2214dc09d0a52 0x2b2446b42a581da 0x1302154c09d017e)))) (q (q (q (w 0x56216ec36f06e2 0x56646484df07de 0xa6a170c1370551 0x4b4154429b876e) (w 0xa6c37042a98672 0xa6e36c84b10d9e 0x107424f81230c81 0x2fc444879d1152)) (q (w 0x107414c86a9013a 0xb7426184b11152 0xa6c0ac88890f3a 0xa6e36c809d017e) (w 0x1aa2171c7411185 0x1e7426542e185c2 0x3740cb88890246 0x2fc0d6809d092a))) (q (q (w 0x1aa2172c6e10d9e 0x2fc25882e505c6 0x1b3c37083b708ae 0xb7426186d9013a) (w 0x1ac0d342e38536 0x162c2d68aa10e86 0x22ac26a895b0b62 0xcd419b83b9083a)) (q (w 0x1aa417088c30532 0x199c3ce86231652 0x1b3c36f86bd1112 0x11c07d80bf0db2) (w 0x5640b28495013a 0x12c426182dd05c6 0x1d3a07dc29b08ae 0x21e437041a78712)))))) (q (q (q (q (q (w 0x131c053855c8533 0x1d94514429b88fa 0xa9c45642e1855a 0x157c3e642a7911e) (w 0x222450b88790c56 0x19c2171c09d076e 0x1a72172c67b03a2 0x29fc3b342e78542)) (q (w 0xbae2e7897885d3 0xb9e19682e70655 0x209a17dc7590c31 0x112a078c1e701e2) (w 0x79e39e8947007e 0x1b8217fca1d0a19 0xe443ab42e385c6 0x1b4c57285168603))) (q (q (w 0xe440f284fc8607 0x173c22582ea860b 0xc56044806c85d7 0x1d9c17480070c31) (w 0xc6e56d82fa85d3 0xe440f282ff09f5 0xbfe363834305d6 0xc0e04e866b0605)) (q (w 0xc7e1858aef1645 0x1252174c6b305d2 0x154c1748457063e 0xba635983430656) (w 0x127c53381cf1345 0x136c3ce876f0c36 0x1adc18188890cce 0x107414c809d0d46)))) (q (q (q (w 0x12c417486551156 0xcb410784e70a8a 0x1acc56d832b0506 0xd0c0f38a3d09d2) (w 0xc6c1968223038a 0xd0c56d832b0542 0x3ec16e82ff0d8e 0x12c417141e78986)) (q (w 0x38424a42e38d9e 0xba644f848108ae 0x1b1c07884e905c5 0xbfc3638a3d01f6) (w 0x79c07d84c305ba 0xc2c59140f18db2 0x27b414c86ce83cf 0xd0c27082eb02da))) (q (q (w 0x292453386b682db 0x48c195828300ee 0x199c3ce876f093e 0x27b414a86b31112) (w 0xd0c51e816d054e 0x130c07d84b10d8e 0x138432a88ab083a 0x1ac2078c09d01e2)) (q (w 0x3c436c416d80ee 0xa5607d86c681e3 0xa661f783e30f21 0xa9e22884571151) (w 0xb740ac82990982 0x462171c29501e2 0x12543ad801708ee 0x1074454855905d2))))) (q (q (q (q (w 0x5c40ba8adb093e 0xd0c258832b0246 0xc520b8c09d054e 0xba424a8017036e) (w 0x28f40f885531152 0x1d641f883e9054e 0x1e740b88343123a 0x28f427486b31112)) (q (w 0xb7415384c1013a 0x130c14a80f102b2 0x274171802f05c6 0x130414c816c805f) (w 0xb740ac86a7054e 0x1b3407884c3147a 0xbe01780fb0d8a 0x14d2078c09d0d5d))) (q (q (w 0x64a07dc3630e16 0x2742504159813a 0x5c604e849e82db 0x11ba0bac09d0939) (w 0x2742384193813a 0xa5604e846c83e3 0x21d214cc09d0945 0x27444242a7813a)) (q (w 0xba604e889a85c7 0x1c42175c09d1139 0x2742c042ff813a 0xc5604e86668607) (w 0x1cfa18dc09d1111 0x274334431f813a 0xde04e8036866b 0x23921a7c09d0ef9)))) (q (q (q (w 0x2744754363813a 0xde604e866086cf 0x1c5a1c4c09d0e29 0x2744a04395813a) (w 0xf4604e86648773 0x102a1ecc09d0bbd 0x27454e43dd813a 0xf8e04e851287c3)) (q (w 0x19221f8c09d0ea1 0x2742bd43fd813a 0x102604e8aaa87ff 0x1faa205c09d157d) (w 0x27445e440d813a 0x108604e8adc8833 0x285a214c09d1631 0x2742c9444b813a))) (q (q (w 0x11a604e869688af 0x1f62236c09d0ced 0x274023446f813a 0x27604e8742808f) (w 0x64a238c613063d 0x6a434f44858c16 0x99c35941a98d0a 0x127603b86b2892b)) (q (w 0x127e0ac888314a9 0x1286114815b0a49 0x21a251c0490301 0x20fa259c04b04fa) (w 0x12c12944b98962 0x604374812084a7 0x46c37480908977 0x20604081888987))))))) (q (q (q (q (q (q (w 0xc6a263c14f1339 0x70428644cf8efe 0x13be10b834e89d3 0xe9e1d383a110c5) (w 0x144e0aa80a907a9 0x3c225cc3330971 0x108c14c45278846 0x14de30782988a6b)) (q (w 0xac611980030561 0x11229ec2c51279 0x10c0d040459462 0xa3416d41a18466) (w 0x1c02189d28a8f 0x6860d082308a97 0x1b12118c42302e1 0xaa2234c469093e))) (q (q (w 0x12dc1ff42a9896e 0x886110827687ff 0xee213bc6210635 0x167419a43b9824e) (w 0x153e1a1832c893f 0xcd22adc21d141d 0x2a1444b45738c7a 0xefc4e645758a52)) (q (w 0x15de39584010806 0xca224fc3b7093d 0x10122bdc32b0c2e 0x121418f457f8086) (w 0xf422c0c37b090b 0xe844ae43d18ac2 0x162a1d0c4010806 0xc7a19dc33b067a)))) (q (q (q (w 0x15cc28d433d8c16 0x164625586d88ae7 0x131e263822d122d 0x15322c9c8a70605) (w 0xa341a7459d8ac2 0xee653683b88b3f 0x10aa2d1c77507b5 0x169e0c981f1088e)) (q (w 0x2aea2d6c39906fd 0x30404e45af8796 0x6d44fd45b1817e 0x4741d788488b67) (w 0x5040bf43af8232 0x172e07f819c8b8b 0x242040c0850101 0x273c18a40858376))) (q (q (w 0x176e3d686de8b9f 0x20fa2efc3c90a45 0xdcc12544cf899e 0x178605f86c68497) (w 0x134a0c9c0c90325 0x1fb451145e9803a 0x1ed44bd4195832a 0x17c41ae81948be3)) (q (w 0x6541b080fe832b 0x18fa0cac2cf0c7e 0x17422f4c2cf0bd2 0x17a43c585f18452) (w 0x1e3c0a9814b0012 0xb3c31f8195033a 0x65636786a90bc2 0x6560ca83550d65))))) (q (q (q (q (w 0x654167c0470d79 0x17a60018b00832b 0x62c301c04713d9 0x1c9c2024195832a) (w 0x168e2d182e28c0b 0x100a303c60506e9 0x116c08f460f8e56 0x10dc58284e088b7)) (q (w 0xc2c1b546178e62 0x1c0af462184fe 0x18860dd862082bf 0x72a312c3550e69) (w 0xdbc0d341cb8f46 0x144e0038512834f 0x11b2313c6290329 0x62c563435986b2))) (q (q (w 0x27605f809c88db 0x131a2a5c0410a95 0x16fc36b44c7800e 0x18ee46985588c53) (w 0x1d5c4f882051625 0xe444b84641871e 0x2cc5764649925e 0x1bac4b984008ca3)) (q (w 0x14be19b852e8cab 0x1b1c36c82a90d31 0x1b8c2ed85ce8cb3 0x95c34446618dbe) (w 0xbdc06082e884af 0x622331c6a90d12 0x5760b1815d0072 0x199619981b70305)))) (q (q (q (w 0x1b0a333c2f705fd 0x19a635186cd026e 0x1b1a331c6630d79 0x1b6435e86890b62) (w 0xaac2ae45b18d52 0xecc396466b8876 0x1a2406083628767 0x191c24f46778d7a)) (q (w 0x127e36c86cf0dc2 0xb6415bc2b7012d 0x18e4355468585b6 0x1a4613c86308d1b) (w 0x37a34ac0470ee1 0x5740c140df81ae 0x1a5e1c6878a82bb 0x1a7625687c7095d))) (q (q (w 0x91628f82450a49 0x122c24682f906a5 0x22c0da888085f3 0x344355408b811a) (w 0x2c42e243538d7e 0x123601089488917 0x132a07dc28d01f5 0x294c34945c588e2)) (q (w 0x1a4e52586c5024e 0xae13f802b011d 0xba351c2170831 0x7cc27646a79086) (w 0x137c07a41f783ee 0x10bc247847c8d5f 0xeb44ed89128d63 0x296a1c3c4df070e)))))) (q (q (q (q (q (w 0x1ae6217865b1352 0x2b8a362c9e70d81 0xcfc4dc46cd867e 0xf6455784188da7) (w 0x26ac1d683748de3 0x10d425f893a875b 0x1a362b0868c886b 0x147a381ca73063d)) (q (w 0x1ff228fc3e704a2 0x182c14a43c18782 0x2a405288388e17 0x8fe001823e8e1b) (w 0x1f441e1804d0089 0x13619e81f0808b 0x22aa0afc15f12c9 0x1c3e07a843d10c2))) (q (q (w 0x2542388cb0d113d 0x79454747158032 0x13dc1048a328e2f 0xec4105850c89ef) (w 0xec624184288417 0x21ca126c24d0a41 0x1c9e10b86251566 0x1c9c136826f156d)) (q (w 0x25a431d472794ee 0x53407383fa8c77 0x181a1fdc4370586 0x181e467842f0716) (w 0x6c11388e70725 0x278a1c9c4fd04d2 0x6b446c472d808e 0x1cbe076819b033a)))) (q (q (q (w 0x203453186d309c5 0x1b1a39ac229102e 0x1cde05f872d0f06 0x8640ba809902d9) (w 0x18d403380610c1a 0x18dc42286270472 0x1b843238679076e 0x1cdc3968255017e)) (q (w 0xe7424b81ad0f7e 0x18fc0ca83f70366 0x18630180470bc2 0x19e02387810bc1) (w 0x19c396863d1515 0x19e0ca8529076e 0x160c062801f0201 0x264095816b0676))) (q (q (w 0x197426581750afa 0x9cc03385a10c22 0x19e434c86bd00c2 0x65437083b70a52) (w 0x1efc0d9819f0e6e 0x11c2f0863f035a 0x1af200fc4970c06 0x18fc00f80619012)) (q (w 0x7e30180470bc2 0x11c2f088070c7d 0x1a2200fc01f0c06 0x1b3a033c6bd0e0a) (w 0x662062c6e10b8a 0x18c53041018366 0x243a095c0bf02b2 0x52443b416b86be))))) (q (q (q (q (w 0xd8c04a82988433 0x25618f86130262 0x14fc4fc850913ad 0xcee17b82d884e7) (w 0x1e2a0c9c4890325 0x13ea1dbc4050086 0x66a0fcc20503f2 0x18042d3420595d2)) (q (w 0x12b425c832c8913 0x21fc28b83b5041e 0x59c4ac44b98a52 0xce451c416782d2) (w 0x132e2b0857482d3 0x142629682130a2d 0x14b622e84510ab1 0x9da2bec33907b1))) (q (q (w 0xa3451c84210932 0x23dc37144998ac2 0x22cc4ec80088b07 0x1cac3d045a18c2a) (w 0x180610b84088b8b 0xa34142828b0e4d 0xcd430085c90c7a 0x1cc4371460d8606)) (q (w 0x1b7c28080668c23 0x32430440678206 0x157437146098d12 0x185621181748abb) (w 0x1e2a313c41d0e15 0x187c4dd46378036 0xaac07a85570cb6 0xeac009811c8c7b)))) (q (q (q (w 0x4e0e08a290166 0xeae45885671551 0x12a61e684bf0951 0x167c146825b0b25) (w 0x151449e465b86aa 0x1c163cb86e28cbb 0x1b8a21bc4370dc5 0xa84371429d853a)) (q (w 0xa8e15186e28543 0x1b8a2b3c5670dc5 0x155437145578aae 0x15662ac86e28aab) (w 0x15a226fc4df0dc5 0x1d6437145698a8a 0x13962a284e48e4f 0xaba2a9c5530dc5))) (q (q (w 0x151422142af8a8a 0x10be21786e28887 0x1b8a219c4330dc5 0x10ec371443d887a) (w 0xace2a282b28877 0x1b8a155c2ab0dc5 0x151427147319086 0x1cde43086e289c7)) (q (w 0x1b8a39cc8ab0dc5 0x1514480473b9162 0x1bee37d86e28e7b 0x249a39fc9050dc5) (w 0x1b9437147418a8a 0x1d0e4b186e28dcb 0x247a3a4c9870dc5 0x25ac371474f8a8a)))))))) (q (q (q (q (q (q (q (w 0xb0e16186e28ea3 0x24623a9c8ef0dc5 0x15143b647578a8a 0x1d6e4dd86e28eb3) (w 0x1b8a3afc5450fb5 0x283437147679082 0x1db652186e28ed3 0x1b8a3b8c85d0dc5)) (q (w 0x29143714775936a 0x1df654f86e28eef 0x1b8a3c0c98f0dc5 0x15141cb45b78b6e) (w 0x115e2a28456872f 0x1b8a07ac0f50dc5 0xa6c371402f805e 0x1c8639086e28537))) (q (q (w 0x1b8a173c2e70dc5 0xbec37142a98552 0x1b562a286d485f7 0x11020d0c5450341) (w 0x151429e44418a8a 0x152e2a2854a8a7b 0x1b8a3c1c79f0dc5 0x15142634793926e)) (q (w 0x1e5e2a28a6e898f 0x25b21ffc3ff0dc5 0x1514330479b8a8a 0x185e30b86e28cc3) (w 0x1a7232cc6590dc5 0x1a9c371469d8a8a 0x19ae33586e28d4f 0x1b8a1c3c3870dc5)))) (q (q (q (w 0x1b4c37146cd8d9a 0xfee1fd86e28da7 0x1b8a357c6af0dc5 0x18ec37143ad875a) (w 0x57e0af86e28c77 0x1b8a303c6070dc5 0x1ac437146b98d72 0x1c4638886e28d63)) (q (w 0x1b8a381c5450e05 0x2ae4371470f8e1e 0x14b629686e28f3f 0x1b8a2a2c5450c11) (w 0xeac37146098c7a 0x5941b386588757 0x1dfc3ce87730d8e 0x1a6436c801f0636))) (q (q (w 0x13ec4c1826682cb 0xd9e0f28391125e 0x99c00e83b11261 0x1b1c05f880906d2) (w 0x11c35e898b02a6 0x3b40cd83670dbe 0x1e7400f831a86cf 0x1b643708a4d0532)) (q (w 0x1b621d8c1530246 0xc34b463d803e 0x24c43cd88468d2f 0x1b8e00e8153000a) (w 0x1b8c2ae841d0761 0x7942708265064e 0xda44c581530d2e 0x66c26980ed0336))))) (q (q (q (q (w 0x3b40cd85f101da 0x115e31e84568763 0x1aea269c75b10a1 0xd84269401f803e) (w 0x1d6440744d38762 0x6642698047033a 0x52c1d8850489a7 0x11c414c43b189a6)) (q (w 0xce41f1831c88e3 0x26c218ec12d096e 0x1db413443e38006 0x1fdc16c8a41038e) (w 0x114e229800902a2 0x2a5a269c28d05d1 0x1b22282c33509ae 0x6122f8c6cb0712))) (q (q (w 0x24d234bc9c102c6 0x2bc435a46e38a02 0x13ba3acc6cb0d92 0xcf42e9476d851a) (w 0x1dce0bc80868ba7 0xebe1b9845f075d 0x2060408349144d 0x15623cdc9cb06d5)) (q (w 0x137c543479d8506 0x1e8e39780088f43 0x196a3d2c80f0335 0x1dd23d6c18f031a) (w 0xb0c30880f5014e 0x3d62af879c814f 0x60c16080a1055d 0x18f424f40a18656)))) (q (q (q (w 0x7e1aa801e8587 0x9da1aac2f7054d 0x174c2b082a705a2 0xb4634086870846) (w 0x46224fc22909c9 0xb7401640238046 0x7140598a290302 0x22ea308c03b043e)) (q (w 0x265a24fc9e9093e 0x1a063c7814f0ef2 0x1d140a583610b95 0x11c340849f0012) (w 0x1e340f283928297 0xe4e0cc819b09ca 0x66c1c989f30f19 0xe4e0a583690332))) (q (q (w 0x127e0d8878d0331 0x127c07b85130585 0x11c13381e51132 0x99410788170296) (w 0x108c13b40f78726 0x79640c84408297 0x141213bc0470ead 0xcf414a43938a52)) (q (w 0x220c09b8536867b 0x21ec2198374893f 0x202c321860509ca 0x1040c044fd89fa) (w 0x14de2028513807a 0x127e36c849f0d8d 0xff20dac1b50945 0x1a435989f704d6)))))) (q (q (q (q (q (w 0xfdc0ca86a90cf2 0x190c203880b0dc2 0x11c05480f90036 0xa343ab86c68947) (w 0x102c26b820f0aa2 0x191435e86e10dbe 0x128c3958433062a 0x202c20e83f7032a)) (q (w 0x101425283b50c86 0x11c05480f90036 0x3e400d801909fa 0x1752205c0470152) (w 0xa6424384b5026a 0x182c309829502ea 0x1b5c05e86d9063e 0x65420283b50d52))) (q (q (w 0x6c005841d07ee 0x3e4205843f088a 0x183a09ac0470152 0x5d609a842f08f2) (w 0x2a40708b270809 0x1aca205c13508f2 0x128e0ba84459046 0x27cc0ba81a50b61)) (q (w 0x11c20580f30946 0x6dc0c041758152 0x1efc34981708303 0x4d40548a6882e3) (w 0xcbc0c386928817 0x70c15783630246 0x1484235824d04a2 0x2f424f418789c6)))) (q (q (q (w 0x9b414381bc84a3 0x18944d18a6704de 0x176436c86bd0206 0x1acc18183630b92) (w 0xfdc0ca825113e6 0x83c36f800b017a 0x2f41fb8195030e 0x11d439e845108aa)) (q (w 0x1aa423c8405076a 0x2a4023840b01e6 0x61e20e813502ea 0x1a641b181230a9d) (w 0x1af424f86890772 0x1b6405e83f7032a 0x1aa40c387cf0a3a 0x10141da8989083a))) (q (q (w 0x4d423c80470816 0x60c0918470830f 0x179414c41bd8686 0x1b1c1998137105e) (w 0x1b6412b81bd02ba 0x102c20283b50d52 0x6540c3819f0d7a 0x11c054841d07ee)) (q (w 0x5d439e845108aa 0x1ffc09a847508f2 0x11e4405813508f2 0x1c6c09a4175826a) (w 0x1a4371867c830f 0x219c0e883150c46 0x146a0dec6b30dde 0xc6c31586e11026))))) (q (q (q (q (w 0x65427287cf0bb6 0xfdc0ca81bd07ee 0xf344c487cf076a 0x11c0ba84e5030e) (w 0x11e43078135086e 0x1a820dec135085a 0x146c146820f0eae 0x1eac322862b0aa2)) (q (w 0x1ab435583150636 0x26243e781bd0d3e 0x61c1da84a5079a 0xfdc0ca843709ca) (w 0x4d402380a9083a 0x11e43c5418782ea 0x9461db8268837b 0x10c434875503dd))) (q (q (w 0x6420187c5080a 0x5d4272804713b6 0x4d423a84790e7a 0x6d42344287830e) (w 0x196c36341b586b2 0x1af429b8693065f 0xfdc0ca81b5033e 0x1acc18f8599098a)) (q (w 0x65400180f304a2 0x2a435480bd07ee 0x11e439e845108aa 0x4d4143818708ea) (w 0x1cf20dac04702ea 0x4d423a84790496 0x61c0da81750497 0x5d40c3824a836b)))) (q (q (q (w 0x1b6426686988497 0xc7c309819f0a6e 0x1d5a128c3f7032a 0x6541b181230086) (w 0x92c128840507ee 0x1cf422a8451036a 0x11c054841d017a 0x4d40c3847908ea)) (q (w 0xb9434241b58d52 0x1acc433806900e6 0xc41fb8195047e 0xc0c1b185d9061e) (w 0xcc2125c3f7032a 0x10c1d4894f0aa6 0x131420184050c0e 0x11d405e860f0496))) (q (q (w 0x11e40da842f0d52 0x127a125c047026a 0x92c20e8405076a 0x11e43548187017a) (w 0x183433e424b826a 0xa1e03482518ce6 0x144c13280b31019 0x1aca172c405076e)) (q (w 0x1cac0d182e5050e 0x5d40c383f7032a 0x11e40da842f0d52 0x2a400180f3026a) (w 0x11c12586bd033e 0xf456a8374850f 0x100a01ec74d0786 0xa1e09a8479050e))))))) (q (q (q (q (q (q (w 0xa1c20283c30981 0x11e40da842f030e 0x15fc2a74287826a 0xf2172c1a3028a) (w 0xb94143403d8e56 0x3cc125819f007a 0x11e402380a90006 0x6d609a81b5085e)) (q (w 0x6d40c381750379 0xefc21f4135826a 0x285419e417586e6 0x107405e83f7032a) (w 0x2a42f141878dae 0x4d20dac13501da 0x4b414c41bd901e 0x184c36c86990d8e))) (q (q (w 0x6b41b0832d063e 0x6f402080430332 0xed420e83f7032a 0x4b609a8187036a) (w 0x4b406c80a9164d 0x1043bc4187826a 0x4b406e817507ae 0x3760c380a9026a)) (q (w 0x4b406e84a50ef1 0x1b5a06ec405026a 0x3741bb8479009a 0x107405e83f7032a) (w 0x9742a38a4e81bb 0x1aac34f81d10be2 0xe2433e412d84e2 0x1bbc35e81d100d2)))) (q (q (q (w 0x172418a876f025a 0x4c518412d8606 0x1e14196875f055e 0xc0a280f3036e) (w 0x288420d40138686 0x2400d86430c0a 0x4c376812c826b 0x37446780bd026a)) (q (w 0x1f9a096c3f7032a 0x4b609680ed81da 0x1af209ac6370011 0x71c2f88319051a) (w 0x1844199827904ce 0x27444e58377030a 0xec021821f076e 0x26bc23381b7041e))) (q (q (w 0x4d4001801301e6 0x166c09686b301da 0x233c1fb81950606 0x7f458f40ed81ba) (w 0x6dc13d8267010e 0x4b610f89cb0076 0x138409680ed0535 0x233c11f89af0456)) (q (w 0x3b606e8003008e 0x4b623b848f0e49 0x10c37584a901d9 0x11c09688cf135e) (w 0x12ba076c0dd0006 0x25f209ac3cd028e 0x37423d417581ba 0x60431d817e830f))))) (q (q (q (q (w 0x196a0dac1b7008e 0x1afc36d86c9026e 0x7443d341bd8d56 0xc5431181bd0d7a) (w 0x194407241bd808e 0x1d7c1b58049065a 0xd0c00981450c42 0x1acc0db80bd037a)) (q (w 0x3b41bb83f7032a 0x3cc06e8135119e 0x4e023800301f2 0x155439c845d0309) (w 0x247419684e10076 0x156209ac343028a 0x414059856b05c2 0x6f60c2817f08be))) (q (q (w 0x8fe027803b0171 0x2c7c20d810b1291 0x2e40df8abd052e 0x92e0db87d1007e) (w 0xd7c082820d0389 0x6d41a487c106b6 0x138411f824b037a 0x6dc28581350536)) (q (w 0xc07688cf03de 0x4c06e804702ea 0xc07c80f3030e 0x4c23d40ed808e) (w 0x10c020854f0536 0x233c07683cf09c2 0x11c00180f901ba 0xc07980f9025a)))) (q (q (q (w 0x187c2ac4013808e 0x11c017815d12d2 0x9fc485815c81db 0x2bcc044808707d2) (w 0x4b60a2814700a2 0x5741fa834b0a71 0x12c432383d0826b 0x1a542718525026a)) (q (w 0x13944b84175882e 0x61e01f83ef0bbe 0x1b435981db0b2d 0x4d41a4834b038a) (w 0x3b40ba818702ba 0xfc0a3804100a2 0x6dc0968417028a 0xb0a076c6fd091e))) (q (q (w 0x13944b88175041e 0xbc31882791436 0x1ec40c0849112ba 0xd241a581c50686) (w 0x1bf402881b702fe 0x4b413f8084825b 0x12ec1a4834b038a 0x1bf402880ed02fe)) (q (w 0x11d4084810f021a 0x3cc0db80f910b6 0x14600980470006 0x80c009806d0929) (w 0xc079802703fa 0x15a41664085808e 0xba076c6e50566 0x1d5c07641098886)))))) (q (q (q (q (q (w 0xf9c35382dd008e 0x5fc0168371074a 0x71402481b70306 0x26fc0bf804f0076) (w 0x6dc07c810b010a 0x4c023800301e6 0x1e544e5403b80a2 0x3cc0db803b0242)) (q (w 0xee02880470006 0xdac13a8af30c61 0x1884348404f836e 0x6dc1b5804f038a) (w 0xec05981070026 0x13e023800301e6 0xecc14683770be1 0x10c27085390ed2))) (q (q (w 0x1af416d82650456 0x71c20b834b017a 0x76c18a876f03fe 0x5e4318827904ce) (w 0x14408280b3016a 0xc07989bf0026 0x11c4b4803b02fa 0x20cc02783430d2a)) (q (w 0x41402789bf02f2 0xc07981b70076 0x984318403b808e 0x48401381fd0406) (w 0xd2c4df81731396 0xdaa027c03f036e 0x6dc18586210d22 0xb416e815c810b)))) (q (q (q (w 0x272c0e28a290166 0x6dc001826504ea 0x4c02780850c62 0xec0a38145007e) (w 0x11c00180f300a2 0xb3422e856881db 0x7140ae802f0566 0x22413e8365020a)) (q (w 0x21401c81b7011a 0xec0a38145009e 0x3e4079801300a2 0x712044c0470006) (w 0xdac57980831452 0x42c414408d836e 0xe40db8089011a 0x14401d804f010a))) (q (q (w 0x11c00180f30026 0xd5435e401381da 0x1d9a00fc01f05a2 0x32419d404f857a) (w 0x99c3fb883c80a3 0x21613282351096 0xb643fb814d02c9 0x6b405f81c7084a)) (q (w 0x99c02386bd0d8e 0x1b1c05f83150ede 0x2362eb86d68113 0xa0c0b086170dad) (w 0x144fb87f70192 0x7b416c883705aa 0x22413380bf038e 0x1a240d68265043e))))) (q (q (q (q (w 0x1af418a876f0362 0x70c36380bf008e 0xc543b78085037e 0x11c35e86c7017e) (w 0x1dbc10287a8810b 0x1af436380bf062a 0x18dc0cd4089808e 0x25fc36c87bf018a)) (q (w 0x18fc09e814f02a6 0x2240918047061e 0xd9c22940898332 0xec4363831d0db2) (w 0xfdc0ca80470d7a 0x83c44583fc818b 0x71c133826904d6 0x31436b80c905b2))) (q (q (w 0x1dbc2cd86570c56 0xc0c542831b0c26 0x1af4323831f062a 0x1a240d68699008e) (w 0xfdc0ca80890362 0x26240ce40c58dc2 0x1ed410782c307aa 0x278431e40ed84ca)) (q (w 0x9ac1ae825f07fa 0x83c0a982c281e7 0x1b84079826501da 0x31404481b3073a) (w 0xb9c2e5844081db 0x83c11382c302a6 0x99c134827906ba 0x31404483b101da)))) (q (q (q (w 0x2fc13583dc81db 0x1b8407686c7010a 0x1b3c04481b30cf2 0x11c0304085818a) (w 0x206c1404061810a 0x226030874b06be 0x6643a287d1045d 0x14fc1ce84070dea)) (q (w 0xdac135827b07fa 0x191c54286350112 0x1a2403082ed0dc2 0x21402386bd05ee) (w 0x2fc31f86c6810b 0x1860238061010a 0x158431c8a330dbd 0x2a3c36f408589ca))) (q (q (w 0x155a044c26b13f2 0x9a4107851709aa 0xb640e38647010a 0xc6c326876f0c56) (w 0xaf434480c1062a 0x1af44f583090592 0x11c37080610d52 0x157c2aa408585da)) (q (w 0x1b7c15680af0c72 0x145c26a84f70ece 0x11c131820f043a 0x1da2062c27505da) (w 0x994107851709aa 0x3140e382d50506 0x1934323827505da 0xc6c31583150ede))))))))) (q (q (q (q (q (q (q (q (w 0x1844f58085038a 0x31637080470d7a 0x156c0e388370d8d 0x158431c86df1466) (w 0x19343b780c509ca 0x27ac04281c5062a 0xbb402386bd00c2 0x2a943b4408590a6)) (q (w 0xf8426a80890aae 0xb640e38269041e 0x198c17b80c10506 0xc543b786a90d12) (w 0x1af44f58a850c6a 0x9cc1f04089808e 0x15d41b5831104d6 0x1da42af82cb0a5e))) (q (q (w 0x195c3ae86350aae 0x36c33c40c5950a 0x9ac13d853f108a 0x84c2ba856304ca) (w 0x135428b820f0622 0xc6c3158635018a 0x27ac54286570eba 0x21436386470d7a)) (q (w 0x3163708061008e 0x71c0c187c90ef5 0x2f422582db0962 0x190416680e90abe) (w 0x1b7c27f839d0166 0x27e429f8845038a 0x9e413d827506be 0x18d418a876f04d6)))) (q (q (q (w 0x11c35e89eb150a 0x83c4e184e081b7 0xd2c18c8769038a 0x36c1b583330692) (w 0x1aa406283db0d32 0x1af44f583030b36 0x21436386470112 0x3163708061008e)) (q (w 0x2ac25881370b21 0x25a426783d9015e 0x2be14186c70666 0x2407487d10075) (w 0xe7405982a30c82 0x21140e286df080e 0x9e413d827513f2 0x1a64057836b04d6))) (q (q (w 0x224062828307b6 0x166c32386a90d8e 0x21454286350606 0x1af403089eb0dc2) (w 0xc841b5403b808e 0x28ca044c2a1101a 0x83c12f851709aa 0x27e40e286df0da6)) (q (w 0x2be135827904ea 0x1efc26a883b0971 0xcfc1a184cf0ed2 0x224057836b0666) (w 0x195c31a86470076 0x21418d862b150a 0x11c35e806113d6 0x15b4242403b8dc2))))) (q (q (q (q (w 0x71c36b835701a2 0x13d4519839706ee 0x211436f84ff073a 0x9e413d89f90a7e) (w 0x132c199836b04d6 0x1dbc31a803b09ca 0x2143238315150a 0x11c35e89eb0dc2)) (q (w 0x1b3a01dc0610d52 0x101c1da840107f2 0x83c1bc862b0a32 0x174437a86470636) (w 0x18402386bd13d6 0x18a2042c6e10076 0x1b64161849b1622 0x3fc304870707a2))) (q (q (w 0x13541da89f10f12 0x166431585170a32 0x191c107831f0636 0x27ac1b083690ba2) (w 0x18435480470d7a 0x214370803b033e 0x1fc40e38050810b 0x2b3c367839f079a)) (q (w 0x1a640db81b90d12 0x1dbc09181250db2 0x34418a8363013a 0x11c35e89eb0dae) (w 0x214363819f0d52 0x1452044c0610076 0x29c1da84d50c8e 0x2be37080470e62)))) (q (q (q (w 0x7542c584d70a11 0x290416d82f305de 0x161c2dc80af051a 0x1a2433c812b00c6) (w 0x1b6434c81b70372 0xb8c0918133025e 0x11c35e8363013a 0xc7c2cc86c7033e)) (q (w 0xc6c31583150ede 0xa342be40638dc2 0x1b62062c6c7015f 0x138406280a7063a) (w 0x6dc34c81250bae 0x18c05e80c10d12 0x2a14309859b0cae 0x11c35e831f0606))) (q (q (w 0x27ac12a86c70dc2 0x21435480470d7a 0x31604480610076 0x30434481bb15f1) (w 0x1b3c02386bd00c6 0x9540428089018a 0x1aa402386bd13d6 0x10aa01dc03b00c2)) (q (w 0x1342238099118a 0xcc03a837b0b02 0x374400406386c6 0x234c2ac4085919e) (w 0x12fc0a181828113 0x31626f85108133 0x137c0e0829d1265 0x9140ef82ac81b7)))))) (q (q (q (q (q (w 0x36e26f879301b6 0x22076c345053d 0x26940e240f3903a 0x3fe11488c7048e) (w 0xddc1c585eb0dad 0xdd41d68906820b 0xe441c38748821b 0x1ae439d410f8006)) (q (w 0x48626f80070876 0x36e15684e901b5 0x36c3b481c115e9 0xdbc23183e50456) (w 0x137c275842f021a 0x36e08781210012 0xeb4086842f08f9 0xf9449180da821b))) (q (q (w 0x48408684df0012 0x10c39f8047021e 0x118c08781210012 0x175a021c4df021a) (w 0x43636b80db817a 0x1b1c39683b10c05 0x7941ea40bf817e 0x1a040a9819507ee)) (q (w 0x2fc30180470bc2 0x1784301815301fe 0x18205fc63d0e5a 0x18205fc0bf0f42) (w 0x11c4f680bf0e6a 0x22030c04713c6 0x137c071870f0e2e 0x18603085e0817f)))) (q (q (q (w 0x173a071c1b10e95 0x89432e412b80c2 0xfbc2ef412d868e 0xf14079822d1212) (w 0x137c020867481e7 0x1562020c22d0f02 0x1694141877f1182 0xce406882e30b46)) (q (w 0x98c207836a826b 0x5d60d88744829b 0x142073c0e70085 0xbfa0bcc06103a2) (w 0x18412e417d80c2 0x56603081588303 0xb620c3c06105ad 0x18416a419580c2))) (q (q (w 0x6f603082da836b 0xba20efc061054d 0x18417541e580c2 0x8160308a8483db) (w 0xc52109c0610605 0x18418d421d80c2 0x89e030831e843f 0xd8a115c0610669)) (q (w 0x1841bc422f80c2 0x8fe0308388846b 0x28e2122c0610729 0x1841fe424780c2) (w 0x976030840c8497 0x112a12fc0610851 0x184237426180c2 0x3c603080f084c7))))) (q (q (q (q (w 0xf42139c0610a4d 0x1842c0428180c2 0xa5e0308574850f 0x198214dc0610ae5) (w 0x184333429d80c2 0xa9e0308662853f 0x1c0a168c0610ced 0x18404a42d580c2)) (q (w 0xb5e030860c812b 0x19a16cc0610931 0x184265406780c2 0xb86030839285b7) (w 0x1320b4c06102d1 0x184269404d80c2 0xb9603084ce85c7 0x164a173c0610a09))) (q (q (w 0x18412842e980c2 0x146030805084a3 0x174a031c06100c5 0x1840a542eb80c2) (w 0x84c2ec819480c3 0x5f407a81e48297 0x4e003801281eb 0x254a0bec2570d51)) (q (w 0xec439741098212 0x4b60e1812c84af 0x3da177c5450dad 0xc2c240f78762) (w 0xfc4d742f3879a 0x11c1e6864f0006 0xea17fc3cd073e 0xfc13484f30b5e)))) (q (q (q (w 0xc17f8585080a 0xbfe1e6839f079a 0x1f0a128c2510cdd 0x1c8429682ad0386) (w 0x253426484e30caa 0xf3400385af0a46 0x1e640ab803f008e 0x138405385e8855b)) (q (w 0x11c3cc8157055a 0x17ec29583ba8607 0x1ad42c78a050536 0x33436286c1149e) (w 0x33610f862b01a2 0x166c0a38123046d 0x11c3cc81570426 0x8de17f86b3055a))) (q (q (w 0x163c2818307047d 0x1db4364875903a2 0x1a6c14683da847f 0x8dc065823f0d96) (w 0x166c311800d019a 0xc0c109821d045e 0x48c018849707ee 0xab417f86b3028e)) (q (w 0x336023879902ae 0x17fc1be800d0b4d 0x9bc36b858b0bda 0xae4145823b0c16) (w 0x1a8c113825d014e 0x85c0e8876d069e 0x1a7c35686ab0d42 0x6f211bc4e1092e))))))) (q (q (q (q (q (q (w 0x1cc0e8823f051e 0x176432d86c90d96 0x63c10e86230426 0x1af418182f308c2) (w 0xfdc1568237019a 0xbfc35980470062 0x1e640a881570246 0x55c091832e8063)) (q (w 0x33606882ff0d66 0xc432786d70d7a 0x63e0238799079a 0x11741d787650ab1) (w 0x5f42bb84330396 0x55c0a380070346 0x544023864f0ef6 0xf343c0819f0006))) (q (q (w 0x8de0188799007e 0x63c34780af0d41 0x51c09186bd046e 0x11c3cc815102ae) (w 0x1e640a886a8815f 0x15dc562822e82a3 0x193c36b812305fe 0x11c3cc83cd0062)) (q (w 0x1a6a0c7c151015e 0x1b1c27786c1026a 0x12c422e85590506 0x1acc0c784330396) (w 0x55c0a3812305fe 0x2bc023864f0dae 0xfc1e6878102a2 0x54201fc0310f32)))) (q (q (q (w 0x193c36b803f019a 0x1af40188799079a 0x10dc2554031808e 0x2be33580a6807f) (w 0x33612f890d0f4d 0x4d649a87130455 0x79411385490e15 0x54617b80c9053e)) (q (w 0x220c7c4df0ecd 0x137c275423793de 0x2ac2fc81c48477 0x1764109423f8546) (w 0xab6141855c851f 0x6d215cc8170d65 0x1eb435e42f383a2 0xc3457942ff808e))) (q (q (w 0x10740784303808e 0xb2415e8558860f 0xc363d787a48593 0x4f409f813b0f45) (w 0x67c0cc819f13b2 0x9ec50d803a8277 0x197c2398164827f 0x1f8a09dc13b033e)) (q (w 0x1a620b2c211042a 0x1a62188c247096e 0x3f417140fb81f6 0x157c31c40fd83be) (w 0x814241864b02be 0x48609086df04be 0xfb400482f705c6 0x205c363813f0d12))))) (q (q (q (q (w 0x29c20afc03b04f6 0x10bc21d843702c6 0xd241b582c70592 0x205c09f8303038a) (w 0xb8a0b1c03b04f6 0x1b1c0af816305ee 0xec13d80c1102e 0x67c0d2817d0d52)) (q (w 0x4ec34480470d7a 0x58e081819482bf 0x3f4109818f0bb2 0x3f635e82f70d8e) (w 0x284428e84f90205 0x1c7c1c681950032 0x297c2ec89990e52 0xcac1948adb0426))) (q (q (w 0x4ec35480c101fa 0x1a2417b815f0d66 0xaf41a480470d7a 0x1b1a00cc303038a) (w 0x1b842bd80fd85ae 0xd241b582bd0032 0x1af40cf8303038a 0x1aa40af86b3008e)) (q (w 0x137c0b140198276 0x40c3e48a5e82c7 0xaf610985d9032a 0xb5c141857b0d8d) (w 0x1aa43598047054e 0xb1e0df835b0dc2 0x1b1c37082d70d51 0x11c35e82c70f72)))) (q (q (q (w 0x640af86b30276 0x17640b18768858f 0x84c17b8283051a 0x1aa40608047054e) (w 0xb2608182e882c7 0x4ec0af81630d65 0x70402386bd0d12 0xb1c00c87b90d8e)) (q (w 0x52e081814a82c7 0xbb410481fb0579 0x1aa4060801902c6 0x4ec34480470d7a) (w 0x1e1200cc15f0d66 0xd24024817f0582 0x58c076800882c7 0x9f413f81c515b6))) (q (q (w 0x28043a0850c81db 0x71c081839109f6 0x7ee10985d9032a 0x7ec10c8283054d) (w 0xbdc35480c1008e 0x1bcc0ca41fb8d12 0x43c36f81030c4a 0x7ec369820f0466)) (q (w 0x11c17b80ed0006 0x71435480c104d6 0x9f413f86890d66 0x1acc023814a81db) (w 0x7ee16b86e08297 0x1b1c171814b021e 0x30417b86a90d66 0x57c00c80ed0d52)))))) (q (q (q (q (q (w 0x11c35e86890276 0xbdc35e410f833e 0x1b1a104c689008e 0x11e42c1421983f6) (w 0x52c10c83ab0086 0x43c0f4820905c6 0x71406080ed0d8e 0x6413f827d0d52)) (q (w 0x1a2402386bd033e 0x5f40af86b30276 0x6609d81a50276 0x22076c5870be5) (w 0x4ee070810f8026 0x37c09d87730231 0x9fc31080270616 0xdd20a5c19f0032))) (q (q (w 0x21c04780550ec2 0x57405a8111020e 0x1234004408f86d6 0x57e0a589be820f) (w 0xdac184814b0389 0x5f600c819f02be 0x12fc08887610121 0x4c0a3818502fe)) (q (w 0x640be8053020e 0x5f60cf815f06d6 0x2c404c849113f9 0x640af817d01ae) (w 0x45c23e415f833e 0x1a5c07284c3015a 0x35c05881c500a6 0x1540454007800e)))) (q (q (q (w 0x114408483750e56 0x57423e847f0b66 0x45c374862c80ab 0x1560ae80550dfa) (w 0x5ec084872b0121 0x44c088847d011e 0xc240038055016a 0xc24003813b06d6)) (q (w 0x52c0cf801906d6 0x1e0a589bf02be 0x14c2458ae7020d 0x2c8c1a18309038a) (w 0x52c0cf8019000e 0x14e13e81c4800f 0x58a02ac0e11129 0x2cc02a8009028a))) (q (q (w 0x52c0cf80530612 0x712029c019000e 0x9f40a5805313ba 0xe840174053800e) (w 0x5fc05582cd0f2e 0x1fc04180991382 0x35c06f811d0052 0x1f4401740298166)) (q (w 0x1e5c166407f8dd2 0x51c03f82b30107 0x12408e817f0312 0x15401480090026) (w 0x71402383090166 0x52c0cf801900a6 0x52c4df800704fa 0xa240eb847c800f))))) (q (q (q (q (w 0x1bf402b80868053 0x2453580210052 0x2bac0484029833e 0x12c37e81170fa6) (w 0x1ecc3df83068093 0x42c3b8847d0db2 0x12e00c819f0966 0x166c363816703d5)) (q (w 0x81410987850cae 0xa4024804b055e 0x641b580470d7a 0x1b62014c19f04fa) (w 0x11f420e8439099a 0x77c11384830c26 0xaac07e86b28093 0x4842ac803b0dc2))) (q (q (w 0x35c2b580490876 0x1af401480050862 0x9f41b582ed008e 0x67c0038621038a) (w 0x3ac52040298032 0x5c436c404983be 0x1c34c404b886e 0x652014c6a90052)) (q (w 0x14e0e880cd017a 0x25a4218843b0e71 0x152c29140578ed2 0xdcc535853b045a) (w 0x15203fc92d023e 0x12c40ee80f30176 0x123c37e824708ae 0xd3416d86e100fe)))) (q (q (q (w 0x67c0138333008e 0xa40e280190616 0x494210407f800e 0x1fc1a086990d8e) (w 0xccc00380470d7a 0xd3203fc6a90052 0x22e13d803b0ec6 0x23e37a89810dbd)) (q (w 0x1b84311870500ae 0x93c16b86f1043a 0xccc02386bd0482 0x1aa434c86c7024a) (w 0xa403f808b0d66 0x1c1a68019000e 0xc02e40578052 0x22e285820d03de))) (q (q (w 0x12c43df83b50e41 0x1b8432387fb1062 0xc8c2ac40918d32 0x157c01f84370396) (w 0xb9414b84b10f7e 0xaa01fc3330a1e 0x8341b783710752 0x4fc02081ef0116)) (q (w 0x9fc023805d0006 0x67c00c830b004e 0xac01f86e08057 0x1c02b8341038a) (w 0x1b62014c07f0052 0x10841ff8559086e 0x1a643638125043e 0xccc02386bd0d52)))))))) (q (q (q (q (q (q (w 0xfe20e804a8057 0xfc23583ab011d 0x10643098623041e 0x244113821d0de2) (w 0xaa01fc6c70386 0x9ec1b582cb057e 0x1af40cf803f0d66 0x640148309008e)) (q (w 0x1aa43638339024a 0xce421080070d32 0x1a6435486c7024a 0x1e00380470d7a) (w 0xae52c85b50a99 0x1e1453585d714bd 0x15426a8af4807f 0xfc14182c10a9a))) (q (q (w 0x87432286b30382 0xa7410789d4807f 0x1b7c37a81030c4a 0x84c2e4803f09c6) (w 0xfe359826b0ac2 0x29ac021810304b9 0x1b4c3c2857b041e 0x9ec359803f0542)) (q (w 0x1c19f836b04d6 0x67c01481c30612 0x1e00c80470d7a 0xc241a48af706d5) (w 0x67c00c80070346 0x3a406b80088053 0x5c240403f8382 0x4641d784bf0212)))) (q (q (q (w 0x1407081a71332 0x3a4009803e8083 0x4e05983090382 0xfcc1f387910075) (w 0x4c020805b0312 0x6405983090052 0x68c1a4819f0386 0x138c28f403f800e)) (q (w 0xfc56987f10e42 0x62400a830107ce 0x10408c850d0306 0x4c00180e1034e) (w 0xc2405983490052 0x640cf81c10386 0x992009c0070346 0x8c0e240298486))) (q (q (w 0x99a011c0e11396 0x3a408c827903fa 0x35c087403f833e 0x10600381a30032) (w 0x104003803f0031 0x16437e847c807f 0xe400481c5015a 0xc2c1ad81830312)) (q (w 0x640cf8041007e 0xe600980070346 0x8c1a580290311 0x640cf8039101a) (w 0xa600980070346 0xdaa00bc01708fd 0xe618581190406 0xa600380290889))))) (q (q (q (q (w 0x9624880e10049 0x10408d83a508fd 0x67c25f8491004a 0xa400381a30032) (w 0x12c44ac802e804b 0x2574102865713a2 0xc2c01c811d0666 0x640cf82dd005a)) (q (w 0x1040128029000e 0x12444ae89d08073 0x10401c80290236 0xfe0cf8019000e) (w 0x9401f81df005d 0xa408d848305da 0x67c02080390232 0x1ba439440398032))) (q (q (w 0xfe070838d08fe 0xbc140812d0c8d 0x9240bf8ad3007e 0xd2c01284b1008e) (w 0xa40cf80130046 0x6401c80070346 0x245431c86de8097 0x77c10284830c96)) (q (w 0xfc176802f0ac2 0xdac0708029004a 0xe4011834b0096 0x640cf81a30026) (w 0x3840204023800e 0xf1c4aa40258032 0x106450c86b28053 0x1b6409b86c71046)))) (q (q (q (w 0x5cc01486a90d8e 0x79c0fe836b0666 0xe941ba802d0406 0x9408f80b508fe) (w 0x8c0588009033e 0x5c00381a30032 0x9400c819f023e 0x1c1c6806c802f)) (q (w 0x1c9403640258d66 0x1acc00b80b5004a 0xd2c0cf836b04ea 0x68c0098023038a) (w 0x2af2012c019000e 0x2bf412840298792 0x1af40d18ae70052 0x2413a86b3008e))) (q (q (w 0x7141a5836b004a 0x8c0588013033e 0x6400b86fd0346 0x1c4114017800e) (w 0x76450d8008804b 0x8c058803b04ce 0x5c01286b304f2 0x5e00381a30032)) (q (w 0x71441187630d65 0x6400380130616 0x92a009c01706ca 0x4c01d86e10dce) (w 0x1f433c4013800e 0x643b58013000e 0x1cac2004007833e 0x5e37b85c48027)))))) (q (q (q (q (q (w 0x120200cc1ab0b41 0x264a011c47f0e46 0x9600187cb071e 0xa611788f901e1) (w 0x8ba017c075133d 0xa340de40398262 0x7d40f98180807f 0x12e46386b28083)) (q (w 0x3d202ac55b0d65 0x1aca02bc2270c4e 0x1e84359405981fe 0x1b637c86d880b7) (w 0x7542dc80710b0d 0xa3452081bd05ea 0xfa03fc2130bb2 0x163c30e403f81a2))) (q (q (w 0x1b5a047c4dd0117 0x10e05e80d10086 0x23605e80d10119 0x11620880450781) (w 0x24608287470e39 0x8ea04cc5bd0435 0x137c39b84330d5e 0x2ee1c280d48157)) (q (w 0x1b5a066c6010d65 0xbc11740d58eea 0x33c065858e805f 0x78c255402f805e) (w 0xa042bc84b10626 0x35206bc1230ac2 0x89a06ac0bd01a2 0x121c20f40df8b32)))) (q (q (q (w 0x26c2c7848881cb 0x182c03a81f100e2 0x3ae47684ac8137 0x1b1c04ec09d0db1) (w 0x3f601d86b281e7 0x1b3c021818b0b86 0x10e02386bd01e6 0x19a4097800f00fd)) (q (w 0x62c117846d037a 0x8743b782270b32 0x143c01d40ff851a 0x8e403b86b30436) (w 0xd42c485bb0842 0x4dc2cf80cb019e 0x139c07f86d90d9e 0x10e16786c70086))) (q (q (w 0x17bc01d80cd0dc1 0x11f443284bf0dfa 0x1fa41ed841d0d32 0x2f406886d7051a) (w 0x4bc03f40cd8d8e 0x1d4066822f00ee 0x84c15386450b36 0x11c363828d043a)) (q (w 0x1fe02184e70316 0xc1437e8ad710d5 0x153420e84d508fa 0xa3436a81e10fd2) (w 0x166c10e86450d86 0x85404540cd8426 0x1804204854d09b2 0x874322828d0daa))))) (q (q (q (q (w 0x1a0c06686b30117 0x32c06780c10dae 0x139c0c580bd01a2 0x33603f86c30086) (w 0x161c2dc808b03a9 0xcc09782f5001e 0x33411781e5037a 0x1b0c146821d0ede)) (q (w 0xea007c4e700fe 0x1274021807f817e 0x2812007c6cf001e 0x1af2021c6c70c8e) (w 0x234007c047001e 0xea046c0f30117 0x3c117812312ea 0x199205fc08b011a))) (q (q (w 0xa9c34c84bd016a 0xa34092857707e2 0x11c36386790dc2 0x1a409189750316) (w 0x22c046800f045e 0x22e16780bf0d66 0x1b8426d82170535 0x267c4ba83b50c3a)) (q (w 0x16fc0398123073e 0x139c03f86b301be 0x1b5c04582cf001e 0x119407a408d8d8e) (w 0x120c01882cf14d6 0x10dc44380bd010a 0x22e046800f0116 0x2360e3895f04c5)))) (q (q (q (w 0x1b5c068808b0139 0x3ca04ec6c7059e 0x3c045809d01b6 0x8fc1c2802c801f) (w 0x81c0c7835b0df6 0x6dc08d811d0416 0x124c1d6402d8162 0x374384855c8117)) (q (w 0x1b1c17f800e813b 0x6940518ac28163 0xe9c05d883910c6 0x67c25f8143070a) (w 0x167205dc70d0796 0x53413c8a3309aa 0x166c176803f038e 0x84c0f2876f0c8a))) (q (q (w 0x3440cf828d043a 0x1c36b80470d7a 0x2c4359800f0d8e 0x25240bb879a8163) (w 0xa4a043c021010e 0x18ac50a80f510fe 0x20404340bf843e 0x13543e580bf016a)) (q (w 0x129c2758009076a 0x10cc25e84350956 0x67c062857706e2 0x1b5c058803101a2) (w 0x11c00786bd000e 0x2425e87508103 0xc404086410aee 0x818162)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(3,1761313),(7,127006075519007),(9,116562125734033),(11,1058464124160827537),(12,118208171581585),(15,65893172468450491483480111),(17,118211393142934),(18,8634116677870652891271),(20,65289926773522866186215450),(21,503669412980869863688796451468990805827628),(22,39050758147653011977833372388019978354),(23,123615579906902095955222538),(24,14698537099),(27,123624987840968476690931730),(28,409845160357314579),(29,1917103),(30,64080706283422559432220811),(31,93695994163116321102151711),(32,1360118426701742121),(33,13356496653940282900527),(34,71032730763038616022532241),(35,183),(36,93699684065904603773206583),(37,129205167005742),(38,47834259308566),(39,124257230561394),(40,1396163716931960857),(41,108210298805165559550238767),(42,12550774830),(43,4206254013405500727318),(44,129205166882862),(45,1058472918575366190),(46,53199082463666751790989448),(48,522480784801194034),(49,282281462117727569246406565910),(51,1035927980054601775),(54,119859249930267),(60,8670987631525717426336),(63,127008291283058),(64,69823546688996507607244831),(65,65591162518627196704292979),(66,127008090284239),(68,995410979054829682),(69,1058472920589451378),(70,1040440371479773223),(71,4206335084793312657414),(72,69823804943390994921349151),(74,409868250168680467),(75,34456525915544701768908806),(76,32038231518424478720802822),(77,8701435997499564709196886586941462),(78,8338860649461973041266),(80,544750443698991235197847158899),(83,8338914727845095194738),(85,71032915284526946693070962),(87,8338914727844826472562),(88,127006076198943),(92,1058459723429658763),(93,4766938251957524535259148955312161),(97,1058470171944542355),(98,71032915284523648158122098),(99,206715904385080),(105,87971601784979),(106,8080367521303252688919),(107,114861604440355864226258971),(110,14161666199),(113,10671562887),(114,27506346308536736438894598),(115,8671010164365583343730),(116,455612715245090992391564951686),(117,1058470171944501402),(118,179771359182854),(119,129207784300683),(120,50583642456090),(123,1040434330005135475),(125,702624769895784503),(126,1916974),(128,10671571089),(129,126456051392551),(134,127007485247511),(149,57181517660198),(154,517972787999858726),(156,87421711753363),(166,777481961752963220729441509426),(168,517962341498150937),(172,1288047087694594070),(173,65893947393870761792094364),(178,17833574512392270791196678),(180,63228093095965),(181,70124671235663605653512337),(182,1558296054712582170),(186,10671562899),(188,11437445244293988343833),(195,1396146674501828630),(201,1540278906014588953),(202,1396146674501730326),(208,70730241085226080816947315),(209,86871888756769),(210,86871620321313),(212,963870386419859479),(218,1396146674501828646),(222,1396146124410372118),(242,30790016974870),(246,47832447205401),(251,1612345298024603689),(252,127006882013353),(253,1053874752089088031),(256,842274846889312426),(258,413),(265,432),(270,420),(271,416),(272,129204361732241),(275,428),(277,424),(279,17594266632214),(280,12765664863547799822362),(282,7181500496),(283,752189109372600458),(285,71032915243979706371031154),(286,124523344187269095199424524),(290,7785472088),(291,7718273084),(293,7181303856),(294,129207784415402),(296,70729023347899136326623248),(297,71333560125763489681776779),(299,981902928012107911),(302,26391433527334),(303,6912933944),(304,7785504860),(305,6980042808),(312,711647909250457630),(313,517964540790104090),(315,842266599142604915),(320,7718404188),(323,463919145969901590),(327,311),(328,120409073991837),(330,1540279456911474710),(332,1558295504352788506),(335,63777580441625),(336,102816485367922),(337,99517816004722),(338,968372336846889098),(339,100066162573362),(340,62678270173213),(341,102816350888050),(342,124258907734067),(343,819754100241612915),(344,70730646913613844503167147),(347,34456525938062699905761286),(348,129205167063086),(353,128657491869738),(354,102816753819818),(356,8486321959278500765718),(359,54),(360,819738697212878874),(362,981902374229180438),(364,517963988953686071),(365,7718395964),(366,14832845001),(367,1414162722278776874),(368,63229100089386),(370,7181402172),(371,517973337956999210),(373,517963990832963606),(375,103371201321320822661120055),(377,11437445227251558137903),(380,400862152103395353),(381,70729060313450380912541810),(382,2103172047373022330904),(383,517946395895013407),(390,118208238706845),(392,85769625231420),(396,1414163272303001642),(423,32438948806682),(424,15772016813),(425,8486322015906839584791),(438,222656742391880),(448,30830486416546749686562822),(459,1040455773166624883),(461,940945655312424625848357388345),(462,13825605713),(463,120410416431258),(465,128108541436054),(478,32039633624114613744893962),(489,71032730812578761746538634),(497,1058472368484507787),(501,130307832676497),(504,481918149437308975),(509,571996610539296194023231053938),(522,13825605663),(524,32989308600346),(528,517946946456313882),(537,120410819158130),(539,120410953375858),(542,120410684416114),(545,981901281160478835),(555,119857237352508),(557,3732409073848838952774638649884808),(565,129207784276138),(569,120410952958111),(592,581900130816564151434351984796),(607,121510733349021),(611,71031291804385585078034547),(616,12617969311018801094687),(623,129208120270962),(625,15436898419),(626,15705333875),(629,8338874179505261527154),(631,481917599077490714),(666,12765664862997775466522),(670,6936818046562150465651),(679,102815746990234),(683,134155586650226),(684,134154512908402),(691,134704470073458),(695,129207314800711),(701,8633923006042299809964),(702,32438948700186),(705,1058472919313989746),(706,1035945575932575878),(709,213308745809960),(710,222652312666118),(711,224851335921670),(714,111829918476942290041921591),(716,3514655),(717,3547451),(719,517946396431958042),(724,102815075917963),(725,3547423),(726,12027678003709698695174),(731,990912327095312498),(735,10551929453568162258970),(736,11585037195888474431514),(738,968390482010407057),(739,3481903),(740,3547439),(742,1058472920723611783),(744,11745444001),(748,3547447),(750,1657420881280696400),(755,118208171557011),(758,17833685210871661313736710),(763,222657078026316),(766,3514703),(772,124257364500594),(773,3514711),(777,3514715),(778,12765664863547799822410),(780,8633918497494601515146),(784,103365435662481),(785,3449191),(786,11142297321521979711530),(789,3416427),(791,986406526632845459),(793,1053958323832209555),(796,206715971493944),(802,3449203),(803,1917037),(804,1040455773166231687),(807,127008023109834),(809,86441553801710807428620317),(812,119859250954354),(814,6936818044912748806259),(815,118210050654367),(821,1017931725836279922),(822,87971601817739),(826,1058470169796755610),(838,13872987458213014601758),(846,8080637785666051260531),(855,1058472916428152946),(856,968391028141899890),(866,8634112154473641828406),(870,102816485163122),(873,102816485294194),(874,113257550340174),(881,1612351895698726950),(883,11678122033),(890,1884265),(891,129206509478033),(893,1058473471284658290),(894,119311441690777),(895,206715971493976),(896,8486484160886587252763),(900,98416425255046),(902,1058466322848080019),(904,1017931727379685490),(905,3481959),(906,127008760848519),(907,127008761045127),(908,1058466873409683663),(910,127008761249990),(911,118211393175687),(915,842271545871089778),(917,116562259992721),(919,981902928750305415),(920,986406529451376754),(921,129205167055014),(925,1058472920253874290),(929,986399381619105906),(930,10738720915),(933,87971601784967),(935,8670987648570161225843),(937,1058472919716937842),(938,69823804979453883109982342),(939,6899902032168378056819),(941,846779544618819698),(948,124256894992498),(950,4243233054552609906714),(951,3449143),(952,986407080079573106),(955,9003065053099081228402),(958,8338910223695174844530),(961,1058472920119394418),(962,103366643826827),(963,120409073901718),(966,102815008776326),(968,1062978718233223343),(975,71032915262005098922950770),(979,196819494158374),(980,1053944579131490459),(985,119857236664347),(988,842274297200484497),(990,119310904770704),(991,14631010397),(997,127007553347719),(1000,114363102093451),(1002,8486484158686758821927),(1008,120407261962379),(1009,1918659564040838266886),(1012,203417369329714),(1017,711652307833905182),(1018,118211392823431),(1020,13208332681418425950255),(1025,129207784136843),(1028,88521356812343),(1029,129207314800838),(1031,118208171532426),(1032,8523413684433464967302),(1034,11744403495),(1036,120410684514451),(1038,986406529451647123),(1039,1058466322848153759),(1040,9664061471),(1041,10604380207),(1042,990912328639144083),(1045,11745444009),(1050,986376289995923603),(1051,11437499272096421175334),(1068,102815948423322),(1071,1657403834890846255),(1080,124807925784691),(1083,102816283861146),(1087,199018786078794),(1091,1040449725517127830),(1093,13356375013869390274602),(1094,87421443252359),(1097,120407261962397),(1104,113813010128967),(1106,10671538321),(1113,118208238706823),(1114,196819494387782),(1117,1040455772629491847),(1128,1612380482799722594),(1130,9664323631),(1144,129207784538314),(1150,972895731106177177),(1151,208914927673436),(1166,1058449279075721355),(1169,1058470170803527819),(1170,202317119479885),(1190,129207314809039),(1195,129207784661199),(1199,127006881923177),(1203,932353985255563403),(1207,1040449725315375251),(1210,129207314800794),(1220,116009685147786),(1221,118208171556999),(1224,11745411217),(1227,963870386017198219),(1228,118211392749703),(1231,1842004685268148230),(1232,1058470720626352294),(1234,102816485294234),(1238,87421510426771),(1239,1035927981598785670),(1250,12685107368),(1251,103366643761299),(1253,12416549017),(1258,129207784317098),(1260,968361891486474387),(1266,806231754809622662),(1268,127005338452103),(1273,1058448728514551943),(1274,229255355842634),(1288,15638077608),(1290,14362542169),(1298,115459191160925),(1302,108202698242195238399959087),(1304,114363102224523),(1309,127005338452137),(1310,12550660253),(1311,113643307179340436815118376),(1312,11437499272096421175318),(1315,13825605679),(1316,8486430115490425069607),(1324,1396146124410445865),(1326,13824811039),(1327,13825720367),(1328,1751932692720738310),(1331,93693780387187691532574747),(1333,118207768879242),(1347,129207784399023),(1352,224853953536044),(1353,101166882226237),(1356,1058466873409659027),(1360,1751930493697449994),(1369,222654258995218),(1389,102814874558598),(1391,55616823422429918951276689),(1392,8154420235271450837128),(1395,102815948316811),(1409,842274296999182481),(1411,779210707002597512),(1421,1040450825364340943),(1422,1819482840048721960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1acc06282170dc1 0x49419c807f0832 0x942043c0b10d32 0x62c35980c500d2) (w 0x1af4043808100fe 0x10a03fc0b1008e 0xa2c559861b09b6 0x87c31584e709de)) (q (w 0x20635e86e1031a 0x5b414c84b501c9 0x1d4c1da80910db2 0x137c1138613008a) (w 0x2084359806f00e6 0x1af43598081031a 0x3c00386d7008e 0xec022c07f0162))) (q (q (w 0xdac165855680ff 0x76c0e2804f0546 0x137c13d82670442 0x69401681a2809f) (w 0x2404e808b009e 0x1fc26f80ef1176 0x1c0cf818b008a 0x1aca016c0b1001e)) (q (w 0x11602386bd03f6 0x13e0168a5d0d65 0x6f417681c70299 0x166c10e876f03ca) (w 0xbb4549407f8426 0x21e01d804e8103 0x28c268811d1429 0xbb43c1841d0152)))) (q (q (q (w 0x1dbc0de81950506 0x71c113821d0c16 0x22c38b879f0012 0x13c04384df01de) (w 0x11c35e80d1033e 0x2c400780070dae 0x17b2007c6c7005a 0x112016c26f04da)) (q (w 0x205401f40458076 0xfe10e876f0b3e 0x1e9a027c00f0dbd 0x87431181d30022) (w 0xbb40e688368023 0xcdc1b58a610b16 0x9ec0dc80750666 0x105436782df0632))) (q (q (w 0x3ac23583cb041e 0xa3409286990246 0xd4427180470d7a 0x84c2cd821d0ede) (w 0x29c4d0873080eb 0x25d43674087808e 0x21c36b80d100c6 0x187426e84ed038e)) (q (w 0x1d437a8011133e 0x1af4036821d0c46 0x114287800f008e 0x4602781370246) (w 0x32c01a82390131 0x1af400684210b3e 0x1142878047045e 0x234201ac01104aa))))) (q (q (q (q (w 0x19e430e899109ba 0x188c038806b005e 0xbe02386bd043a 0x83c3d382d3069d) (w 0x266401189af06ee 0x34436b802f0d9e 0x2f435e86df0dea 0xd410e822f0c46)) (q (w 0x114287800f008e 0x29240de40118022 0xb4312402380ee 0x8c368802f862e) (w 0x35403b807312ea 0x8743b781230266 0xba011c2130b92 0x1f540c881bd00e6))) (q (q (w 0x11c09b81330e02 0x84c2e4821d0ede 0xa34533402f801e 0x1dbc02386b30206) (w 0x162a01ac00f043a 0xaec1088aa114b2 0xd4210859f00de 0x1dbc14688370592)) (q (w 0x443598103043a 0xba01ac047001e 0x8e00780470046 0x2f436b86b1002d) (w 0x8bc2df82d10d9e 0x19e401a802300ee 0x11c113859900d2 0x1af400886b3008a)))) (q (q (q (w 0x15bc2784011808e 0x9ec3a78414802f 0xa3417f86b300fe 0x1b5c068819f09c6) (w 0x8e02380070d7a 0x26c33c827b00fd 0x89c068837b00d6 0x101c00e85dc805f)) (q (w 0xf2c4a6880b0b0a 0x67c37a802f0d9e 0x1b7c24b86bd0dae 0x11c00382050c6a) (w 0x297c0478016803b 0x40c145807300de 0x8c00e86b30592 0x62c36f821d0c46))) (q (q (w 0x34400780450a1e 0x4435e80070dae 0x1b401f4017808e 0x1af436b82ff0d66) (w 0x11c0088007002e 0x10640408194803b 0x994133820f038e 0x150a011c21d0ede)) (q (w 0x9ec37a867900fa 0x1af40cf802304d6 0xbe02382050c6a 0x23c10881f70bd9) (w 0xb4145819504ba 0xb24081807300de 0x1dbc311802f0d66 0x1b7c036821d003a)))))) (q (q (q (q (q (w 0x3c022850f002e 0x1af400386d701a2 0xdfa007c0470022 0x34406780cb01da) (w 0x3e00786c68023 0x1cc0de82b70329 0x17640ac803303a2 0x66435440178b56)) (q (w 0x1aa200ec00f0246 0x6c004402d801e 0xb4452870d1016 0xbb403c402f8062) (w 0x167c5208333041e 0x8a019c4e30842 0x19c36b402384f6 0x584004801901b2))) (q (q (w 0x1b7a01ac0a512ce 0x1acc01a83770ff2 0xcc27584d50046 0x84c2ec80470d8e) (w 0xbc00e821d0c46 0x229405280dd017a 0x1b5a019c02d0332 0x15440b2872f084e)) (q (w 0x275405c84d50012 0x7cc1b581cf04fa 0x6f410782ed0576 0x167c52086b30666) (w 0x1b1c0118421051a 0x37405280330476 0xb44528199017a 0x84c2ec8047005e)))) (q (q (q (w 0xbe00e821d0c8a 0x1db427584d50085 0x1d1436380230d66 0x1aa445280bd01ba) (w 0x11c00e802f0dc2 0x7610f862b001e 0x6643a282370f51 0x19b409c80088047)) (q (w 0x222c2a0402f8e96 0x8c35986e7042e 0x1b1c40f86470dc2 0x18d400780310d52) (w 0x7410f862b040a 0x165418686d6803b 0x3c354856101f6 0x257c36f40238d8e))) (q (q (w 0x71c12f826306ee 0x1a2402882f70326 0xc3401786d7142a 0x1b6401182a90d32) (w 0x191400e86a90d8e 0x84c10e860b0bb2 0x11c35e800f044e 0x28fc47e86d6803b)) (q (w 0xbd417b839b0d12 0x1074223848305e2 0x15843f482450ae2 0x1b1c36f828d0dea) (w 0x18d432586570c8a 0x8e0168205043a 0x22017c8030331 0xce02383e304ae))))) (q (q (q (q (w 0x276401988d50d65 0x192400440198032 0x4a42be40338c5e 0x2c449858d0d32) (w 0x109c34488350012 0x186c01986d703da 0x153426a84d90fc2 0x87432285610fd2)) (q (w 0x3c35486c7051a 0x2e01184e70a1e 0x136430e8a910091 0x153419b841d0dae) (w 0x158416c87e900c2 0x84c2ec828d09ce 0x1b1c36c821d0c8a 0x2e00580230a1e))) (q (q (w 0x1db4161864701ad 0x1b1c01d86b3042e 0x81410e86570c8a 0x2e00586e1003a) (w 0xf8c3a588350011 0x28b40c986b30d12 0x1b7c23986d706f6 0x6432c40238d9e)) (q (w 0x24c01b82868033 0x1874004839d0bee 0xf8c3a589910c36 0x1acc34481c709ba) (w 0x28b40c987a7116a 0x8c00c86d706f6 0x1b7c36786f5124a 0x17f430586350c46)))) (q (q (q (w 0x11c1138205043a 0xb4005850f003a 0x8e38a819a8033 0x65c38489890f05) (w 0x2407386af0f3e 0x6426f802f0046 0x2e016800b003a 0x6642cd81230b81)) (q (w 0x1b1c44982130d32 0xec35982170586 0x7400786a90d8e 0x11c35e800b0dc2) (w 0x120c04286de8017 0x1fa420e8a248033 0x19142be812302d2 0x1b1c34c828d043a))) (q (q (w 0x76005802d035a 0x1b641f1880f0ee1 0x285402982a90d66 0x97c2ec86230906) (w 0x11c36f8213043a 0x6b434c81b10d8e 0x8e00786a91012 0x285420e80c90529)) (q (w 0x2ac1fd873b0dae 0x89c154860b0db2 0x1b1c023802309be 0x6b434c81b10d12) (w 0x74005800f0d52 0xa2c11e87e2803b 0x19402f81c9050a 0x92c12e83f100f6))))))) (q (q (q (q (q (q (w 0xce43638217040a 0x1b9c33c86990c8e 0xec0d981ad0d66 0x7437086a90d8e) (w 0x2852005c00b001e 0x9ec359400f8032 0x7612a81ee8033 0x8ca011c2290d65)) (q (w 0x9a4359402d84aa 0xce41586b2805f 0x1aca01ac2550c65 0x95440840378f22) (w 0xfe12a87548077 0x1aca021c3d30d65 0x80435940458e66 0x13e12a87768093))) (q (q (w 0x186202fc5d10d65 0x95417d406184aa 0x19612a82b080c7 0x1aca033c2550341) (w 0x9542bd406b8942 0x1c64f486b280db 0x1aca03aca870d65 0x3dc359407993e6)) (q (w 0x1f612a86e680f7 0x1b5a03fca3b0d65 0x2c1674081800e 0x21e1bb808c8017) (w 0x6f2045c1d10255 0x2ec54c408d84b6 0x2461e5869c811f 0x212049c1af132d)))) (q (q (q (w 0x21c0c940999636 0x84c2ec82f700a2 0x2a028c2270c16 0x138c03a4087861e) (w 0xcc0e240758016 0x2c01180550da6 0x164005403380ea 0x1b7c32382e680b3)) (q (w 0x26e148800a80eb 0x2a03ac0750dc1 0xcfc005409d8542 0x296112800a8147) (w 0x2a011c0230015 0x55c00540a78e4e 0x2ae0aa800a8153 0x2a058c1490015))) (q (q (w 0x53c00540b582a6 0x2ee193800a8173 0x2a05fc1450015 0xd0c00540c5827a) (w 0x33e0a0800a819b 0x2a06ac3290015 0xcac00540d7865a 0x36e155800a81b3)) (q (w 0x2a06ec2230015 0x1e3400540df864a 0x39e3c2800a81cb 0x2a01ac0350015) (w 0x1d0c00540eb923a 0xde01b800a81db 0x2a077c8250015 0x19d400540f3938e))))) (q (q (q (q (w 0x3de13b800a81eb 0x2a07dc75b0015 0x10c00540ff90b2 0x116022800a8087) (w 0x2a082c2c50015 0x2714005410782b6 0x126024800a8213 0x2a027c04f0015)) (q (w 0x21c04b410b8b6e 0x43e3dc800a812f 0x2a088cb030015 0x28f4005411395b6) (w 0x186030800a822f 0x2a031c0630015 0x14f4005411b9246 0x48632e800a823f))) (q (q (w 0x2a035c06b0015 0x21dc00541258a9e 0x1b6036800a8253 0x2a095c2b90015) (w 0x154005404b8096 0x4b6263800a80ab 0x2a097c7570015 0x1b3400541318cd6)) (q (w 0x4de369800a8267 0x2a000c0870001 0x1824005407980f2 0x4ee4d2800a8273) (w 0x2a09ec7870015 0x1ec00540a18142 0x4fe2d4800a80f7 0x2a02dc05b0015)))) (q (q (q (w 0x2b9c0054141903a 0x2e32f800a8287 0x2200bc087002d 0x21e21b80af0e22) (w 0x1afa019c03301f9 0x16407e40af85c2 0x10e401804280b3 0x8c03c81050231)) (q (w 0x1d2c072819880f3 0x2be05786c0820b 0x71200ac0150089 0x2a4004411981fe) (w 0x3411741458156 0x108c068804c801b 0x13636b86d90d7a 0x4220a3c0550389))) (q (q (w 0x224085410980fe 0x8c07e4089887a 0xbc43884048047 0x44c084806b020e) (w 0x1640198071028a 0x51402c402f8046 0x4260fc850c80d7 0x8c019807100d5)) (q (w 0x15405181c480d7 0x6a20a2c04b0217 0x8bc05e848101d2 0x110c00c805f0d52) (w 0xdc438853b06e6 0x41c0e182c1008a 0x48406a80f3023e 0x44c02581450256)))))) (q (q (q (q (q (w 0x1ac02180230246 0xcc0388059005e 0x1e2017c0fd0046 0x6940d18113002a) (w 0xdac06a80190582 0x1540e280490216 0x1640cf803300fe 0x5607e802f0046)) (q (w 0xcc03f8137028d 0x560238023002a 0xcc03d805b01f9 0xccc22b4015802a) (w 0x255c09480d90033 0x115a011c2af09c6 0xccc06680610062 0x54157802301b2))) (q (q (w 0x30c06680188047 0x1884153401989c6 0x36414180a5038a 0x1f412e40198032) (w 0x6610780190206 0x1d2017c20f00e9 0x83c00a80230032 0x8e52f80148033)) (q (w 0x138c07a40198032 0x6ec56f40338032 0xc4436e40378616 0x12c4077404385b6) (w 0xccc01a8043048e 0x640928121025e 0x2c7200cc0150066 0x171c12e80411566)))) (q (q (q (w 0x6f406581d10456 0x8743b781d1036a 0x11241ef836c8067 0x14fc140861b0a0e) (w 0x9b429984d90a82 0x15843f4802b0a9a 0x19143b782050c6a 0x1aa415a8033043a)) (q (w 0x4ec06c820f0506 0x143c00a80190146 0xce107813a8057 0x14c429982f905f9) (w 0x91402084470736 0x158428087e90c72 0x3641078283006b 0x18d415a80a30276))) (q (q (w 0x171c10286570c96 0x1afc10e86450456 0xae00a80190056 0x64015803300e9) (w 0xae0e8825c8033 0x6ec37e80b70239 0x1a2c37b85c50612 0x31a019c6d10cf6)) (q (w 0x20c23e404185da 0x266400480ad013e 0x70c401846b0176 0xe6400840438146) (w 0x10c36a82450f4e 0x1b5c01981d10082 0x192c27185bf0182 0x1dc1158713040a))))) (q (q (q (q (w 0x1bc11780bd00d2 0x6409182270b32 0x401a4011802a 0x23c410783b5012a) (w 0x255c37b846b0d76 0x4435f86b70ce2 0x1dc006806900de 0x70c00c812309c6)) (q (w 0x195c3258635056a 0x191411585c7040a 0x63548015043a 0x2b423e81150d11) (w 0xe8c00e8009041a 0x9ac020836b1332 0x83c05281c50056 0x200c102864b0242))) (q (q (w 0x37c126401189c6 0x1e9a008c4e30022 0x17d436a86ff0b5a 0x1b7c0e880110b1e) (w 0x16fc06080cb0dae 0x192c00680770002 0x2f41158713040a 0x89c2cc806f045e)) (q (w 0x1af400a80190246 0x461268120801b 0x9c431087f30d19 0x37c052802b038a) (w 0x81432586ab041e 0x4006869f0022 0x600c84e3002a 0x8ac38986e30dc1)))) (q (q (q (w 0x5400086df03a2 0xed445084f0801b 0x21fc12d82590a82 0x81431a80af0a52) (w 0x87c315821d0c46 0x1adc36086bf0d8a 0x4006869f00ee 0x16fc0864001802a)) (q (w 0x3610985ab045e 0x1eca008ca5d0029 0xe5c327851d024a 0xae006812312ea) (w 0x1b641cc80390701 0xac019c2d5009a 0x34091819112ea 0x1cc03783f709ce))) (q (q (w 0xae00080150046 0xed4141808d0a31 0x54018839f00c2 0x87c31582130bb2) (w 0xfdc27385290066 0x1b84091807300de 0x13941cb800d0322 0x5400080230056)) (q (w 0x602386bd0d52 0x25d4006c0ab0011 0xf3c08d402b8062 0xae2e6802a8067) (w 0x1b8416d816f11fd 0x1a6410286570056 0x242015c0110002 0x2c40008007011e)))))))) (q (q (q (q (q (q (w 0x6fc50887ca806b 0x1394033803b09ea 0x28425f8385006a 0xac058809b019a) (w 0x4003819f002a 0x1b7a015c011008e 0x11c37081030dc6 0x138c4ab821d0c46)) (q (w 0xae00880150056 0x1efc34c812704e5 0x13ea01ac0810db2 0xbb40e3836b0212) (w 0xa0c16e81e5037a 0x1af40cf81290142 0x84c2ec80cd008e 0xed429a86d88073))) (q (q (w 0x184c01c8123080a 0x11c35e80d1044e 0x4402683770102 0xac0038035008e) (w 0x40c09a40358002 0x12d41de86df0dea 0x8c429a8399089a 0x184c02686d905d6)) (q (w 0x3440378007044e 0x48c04080470d7a 0xac01a80470032 0x441fb8001002a) (w 0x179c00440018d52 0x24c0cc4011825a 0x70c0164019833a 0xae030812f055e)))) (q (q (q (w 0x22016c0110001 0x201ac001025a 0x285400f40399316 0x1c24030401f8dae) (w 0xaa01dc0150062 0x11c0164041800a 0xccc5128246805b 0x4b44f280d91032)) (q (w 0x5d4016801f022e 0x540008047006a 0x81431a885e803f 0x1b8400a8101073a) (w 0x3da016c001003e 0xe4016402f805e 0x1af40a88688805b 0xb402386d7142a))) (q (q (w 0xb600081990362 0x22ca01ac00101ca 0x291c00a40398366 0xd600080350072) (w 0x1b5c3df82730db1 0x48c05a80c5006a 0x502016c001005a 0x11c00840358796)) (q (w 0x4f2008c0011316 0xfc01740398076 0x44023801509ca 0x179c000802d1316) (w 0x39400040118002 0x4008802d0fea 0x184c30a86d88023 0x1efc20283b5044e))))) (q (q (q (q (w 0x140ce80910036 0xb40008117003e 0x265a00fc0110dae 0x11c0ce813f0362) (w 0x7c0158014805f 0x4008802f008e 0xb400f80388057 0x2854177402d8002)) (q (w 0x11c113860b0d7a 0xac4d680110073 0xbc020802d0002 0x11c0008015003e) (w 0x4072801f8022 0xac07180388057 0x4008801f016a 0x4600b82128003))) (q (q (w 0x5e200fc0c10d11 0x7fc508402b851e 0x1f2c1c786fb0b06 0x137c01981390012) (w 0x159414f402d8002 0xa9c039806f012e 0x5402380c1045e 0x401184e7001e)) (q (w 0x11c35e86a90d12 0xd438f8008801f 0x5a017c0310796 0x5410986df003e) (w 0x5200bc00f0002 0x1a92008c0010022 0xbdc3b7862300a6 0x19fc355821d0056)))) (q (q (q (w 0x1af40078015002e 0x6cc005400f808e 0x14a00bca470017 0x7e36f868905ee) (w 0x1b7a019c0510d11 0x3fa015c6890056 0x5c007403581ba 0x6cc3de4017802a)) (q (w 0x11642ac82a5027e 0xe2c04c844f0902 0x40078017010a 0x874311876f003e) (w 0xbdc02b400f802a 0x1b5c00086890192 0x11c35e800f142a 0x1c50a8032801f))) (q (q (w 0x11c00786bd0102 0x1af404080150056 0x42007c047001e 0x4635e86df01a2) (w 0x2a400bc1330389 0x33422d401f8002 0x272c3108027006e 0x2a40998035003e)) (q (w 0x11c00080f90012 0x3ea00fc00f0376 0x9e00080db0112 0x71413f810f00b9) (w 0x6ec00180211396 0x9c00f4003801e 0x61c1798352804f 0x4443b482ed0506)))))) (q (q (q (q (q (w 0x6ec00080150386 0x62015c047001e 0x223400580090172 0x3c0d880d3008e) (w 0x2e00a8a470046 0x21c2708a6b110d 0x3c0008437005e 0x660058031008e)) (q (w 0x7e01380ab003d 0x1c7426a89f5043d 0x1f2c2028413076a 0xb4370801f071e) (w 0x1c6200fc0190016 0x202c219801b15c2 0x244a680210e56 0x6ec00083cb01da))) (q (q (w 0x6e0058031001e 0x400a800d00c5 0x19409b8002801b 0xc4000800d0056) (w 0x6c27086d70016 0x5400f82130bb2 0xe02386bd0032 0xf4004896f00c5)) (q (w 0x54042838b091e 0xb4000800f0376 0x1aa432986d8801b 0x166436b86990d7a) (w 0x11c012800d044e 0x36001800b005a 0x49403180dd0389 0x33431081130266)))) (q (q (q (w 0x540168025001a 0xc005800f0002 0x660708998801b 0x1ecc01486f70df9) (w 0xc3df86a90db2 0x5aa00dc00f0016 0x35c08c850b1396 0x1f4409b838301fe)) (q (w 0x740008a310806 0x11c00a800f0032 0x101c37a8234803b 0x13840988009003a) (w 0x3c00c801b0dc2 0x6e000800d0016 0x29c00480cf0251 0x3c0758019003b))) (q (q (w 0x7e06680010016 0x405f8143002d 0x5c00c8008802f 0x188400f84e10262) (w 0x3c000801b019a 0x1aa200cc00d0016 0x6436b80470022 0x400e400d801a)) (q (w 0x9f406e82528023 0x39c1f5809d038a 0x157c310804f0012 0x1b8417282610666) (w 0x2c0008015005a 0xab2004c00f0376 0x22c164841d09aa 0x1bd43d980d101e2))))) (q (q (w 0x435486df0db2 0x1efc02386bd0102 0x940044019802a 0x2c3df8019005a) (w 0x4a004c003001a 0x1b428e82cd0ace 0x27409b80b30efa 0x8458381c51396)) (q (w 0x188400b8011000a 0x340038009019a 0x400a81bb0006 0x52000c00b001e) (w 0x412000c0011046 0x780010362 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h7 h48 h55 h59 h61 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1007 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3706⟩,⟨Z395,(R Z1231 u120 120),(R (R Z2222 u111 111) u123 123),Z3923⟩,⟨Z586,Z1423,(R u60 (R u56 Z2652 56) 60),Z586⟩,⟨Z719,(R Z1769 u33 33),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z719⟩⟩,⟨⟨Z172,Z1053,Z2067,Z3786⟩,⟨(R u65 Z440 65),Z1268,(R Z2300 u61 61),Z3965⟩,⟨Z617,Z1478,(R (R Z2748 u119 119) u125 125),Z617⟩,⟨Z778,(R u98 Z1827 98),Z3436,Z778⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1107 82),(R Z2114 u97 97),Z3833⟩,⟨Z518,(R u82 Z1322 82),(R (R Z2376 u112 112) u126 126),Z4045⟩,⟨Z650,(R u96 Z1528 96),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z650⟩,⟨(R u82 Z907 82),Z1881,Z3528,(R u82 Z907 82)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1176 u71 71) u95 95),Z2170,Z3880⟩,⟨Z547,Z1375,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z4136 u48 48) u112 112)⟩,⟨Z669,(R u128 (R u96 Z1648 96) 128),(R u62 (R u60 Z2966 60) 62),Z669⟩,⟨Z960,(R u98 Z1932 98),Z3593,Z960⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1011 82),(R u56 Z2014 56),Z3721⟩,⟨(R Z401 u71 71),Z1242,(R u60 Z2233 60),(R (R Z3931 u48 48) u112 112)⟩,⟨Z595,(R u96 Z1432 96),(R u60 (R u56 Z2665 56) 60),Z595⟩,⟨Z723,Z1781,Z3321,Z723⟩⟩,⟨⟨Z185,Z1064,(R Z2086 u33 33),Z3801⟩,⟨(R u65 Z447 65),Z1277,(R Z2324 u111 111),(R (R Z3972 u48 48) u112 112)⟩,⟨Z626,(R (R Z1495 u95 95) u125 125),(R u62 (R u56 Z2755 56) 62),Z626⟩,⟨Z804,(R u98 Z1837 98),Z3465,Z804⟩⟩,⟨⟨Z275,(R u82 Z1114 82),(R u34 Z2122 34),Z3854⟩,⟨Z522,(R u82 Z1329 82),(R u63 Z2394 63),Z4059⟩,⟨Z654,(R u96 Z1538 96),Z2922,Z654⟩,⟨Z922,Z1888,Z3543,Z922⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z1181 u71 71) u95 95) u119 119),Z2188,Z3884⟩,⟨Z554,(R (R Z1392 u95 95) u123 123),Z2598,Z554⟩,⟨Z675,(R u128 (R u96 Z1652 96) 128),(R (R (R Z3012 u114 114) u124 124) u126 126),Z675⟩,⟨(R Z964 u81 81),(R u98 Z1942 98),Z3613,(R Z964 u81 81)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1025,Z2041,Z3738⟩,⟨Z405,Z1254,Z2258,Z3944⟩,⟨Z605,Z1452,Z2707,Z605⟩,⟨(R u7 Z735 7),Z1792,Z3328,(R u7 Z735 7)⟩⟩,⟨⟨Z194,(R Z1071 u81 81),Z2094,Z3809⟩,⟨Z486,(R Z1286 u81 81),Z2329,Z4024⟩,⟨Z631,(R (R Z1499 u95 95) u125 125),(R u62 (R u56 Z2767 56) 62),Z631⟩,⟨(R u96 Z809 96),(R u98 Z1841 98),Z3489,(R u96 Z809 96)⟩⟩,⟨⟨Z282,(R u82 Z1121 82),(R u98 Z2148 98),Z3862⟩,⟨Z531,Z1344,(R u63 Z2401 63),Z4108⟩,⟨Z659,(R u63 Z1568 63),(R (R Z2938 u59 59) u61 61),Z659⟩,⟨Z935,Z1898,Z3572,Z935⟩⟩,⟨⟨(R u7 Z315 7),(R u56 Z1192 56),(R Z2196 u59 59),Z3901⟩,⟨Z558,(R u60 Z1398 60),(R (R Z2620 u55 55) u59 59),Z558⟩,⟨Z701,(R u98 Z1736 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z701⟩,⟨Z970,(R u98 Z1949 98),Z3641,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1044 u17 17),(R (R Z2062 u112 112) u120 120),Z3765⟩,⟨(R u1 Z424 1),Z1262,Z2283,(R (R Z3952 u48 48) u112 112)⟩,⟨Z612,(R Z1469 u61 61),(R (R Z2724 u55 55) u61 61),Z612⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 Z1801 34),Z3337,(R (R (R Z774 u71 71) u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1081 18),Z2103,Z3828⟩,⟨(R Z509 u66 66),(R u18 Z1293 18),(R u62 Z2348 62),Z4039⟩,⟨Z645,(R u62 Z1510 62),(R (R (R Z2801 u114 114) u120 120) u126 126),Z645⟩,⟨(R u96 Z817 96),Z1867,Z3500,(R u96 Z817 96)⟩⟩,⟨⟨Z293,(R u7 Z1132 7),(R u98 Z2157 98),Z3874⟩,⟨Z543,(R Z1366 u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4124 u48 48) u112 112)⟩,⟨Z665,(R u63 Z1573 63),(R (R Z2961 u123 123) u125 125),Z665⟩,⟨Z949,(R u34 Z1910 34),Z3579,Z949⟩⟩,⟨⟨Z353,(R u96 Z1213 96),Z2211,(R (R Z3909 u48 48) u112 112)⟩,⟨Z564,(R u60 Z1410 60),(R Z2644 u123 123),Z564⟩,⟨Z714,Z1754,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z714⟩,⟨(R u82 Z997 82),(R u7 Z1962 7),Z3661,(R u82 Z997 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1008 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3716⟩,⟨Z398,Z1235,Z2223,Z3928⟩,⟨Z588,(R u96 Z1425 96),(R u56 Z2653 56),Z588⟩,⟨Z720,Z1777,Z3317,Z720⟩⟩,⟨⟨Z175,Z1057,Z2076,Z3787⟩,⟨(R u65 Z441 65),Z1271,(R Z2302 u61 61),Z3969⟩,⟨Z618,Z1479,(R (R Z2750 u119 119) u125 125),Z618⟩,⟨Z779,(R u98 Z1828 98),Z3439,Z779⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1108 82),(R Z2115 u97 97),Z3835⟩,⟨Z519,(R u82 Z1323 82),(R (R Z2378 u112 112) u126 126),Z4053⟩,⟨Z651,(R u96 Z1529 96),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z651⟩,⟨(R u82 Z910 82),Z1882,Z3538,(R u82 Z910 82)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1177 u95 95) u119 119),Z2171,Z3881⟩,⟨Z548,Z1381,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4138 u48 48) u112 112)⟩,⟨Z670,(R u96 Z1649 96),(R u62 (R u60 Z2977 60) 62),Z670⟩,⟨Z961,(R u98 Z1936 98),Z3594,Z961⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1012 82),(R u56 Z2021 56),Z3722⟩,⟨(R Z402 u71 71),Z1247,(R u60 Z2239 60),Z3934⟩,⟨Z599,(R u96 Z1437 96),(R (R (R Z2694 u114 114) u120 120) u124 124),Z599⟩,⟨Z724,Z1789,Z3323,Z724⟩⟩,⟨⟨Z186,Z1065,(R Z2089 u33 33),Z3803⟩,⟨(R u65 Z449 65),Z1280,(R (R Z2325 u111 111) u125 125),Z3975⟩,⟨Z627,(R (R Z1496 u95 95) u125 125),(R u56 Z2756 56),Z627⟩,⟨Z805,(R u98 Z1838 98),Z3467,Z805⟩⟩,⟨⟨Z276,(R u82 Z1115 82),(R u34 Z2125 34),Z3858⟩,⟨Z524,(R u82 Z1332 82),(R u63 Z2396 63),Z4060⟩,⟨Z656,(R u96 Z1540 96),(R (R Z2933 u59 59) u61 61),Z656⟩,⟨Z924,Z1892,Z3553,Z924⟩⟩,⟨⟨(R u7 Z309 7),Z1182,(R Z2191 u59 59),Z3885⟩,⟨Z555,(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z555⟩,⟨Z677,(R u96 (R Z1653 u95 95) 96),(R (R (R Z3017 u114 114) u124 124) u126 126),Z677⟩,⟨(R Z966 u81 81),(R u98 Z1943 98),Z3620,(R Z966 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1032,Z2044,Z3739⟩,⟨Z406,(R Z1256 u17 17),(R (R Z2270 u112 112) u124 124),Z3945⟩,⟨Z607,Z1453,Z2710,Z607⟩,⟨Z747,(R Z1794 u97 97),Z3331,Z747⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1072 u81 81),Z2096,Z3823⟩,⟨Z497,(R Z1287 u81 81),(R u62 Z2335 62),(R (R Z4025 u48 48) u112 112)⟩,⟨Z632,Z1500,(R u62 (R u56 Z2768 56) 62),Z632⟩,⟨(R u96 Z811 96),Z1850,Z3493,(R u96 Z811 96)⟩⟩,⟨⟨Z287,Z1126,(R u98 Z2151 98),Z3866⟩,⟨Z539,Z1355,(R u63 Z2402 63),Z4109⟩,⟨Z660,(R u63 Z1569 63),Z2958,Z660⟩,⟨Z937,(R Z1900 u97 97),Z3574,Z937⟩⟩,⟨⟨(R u7 Z317 7),(R u56 Z1201 56),Z2198,Z3902⟩,⟨Z559,Z1402,Z2636,Z559⟩,⟨Z703,(R u98 Z1739 98),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z703⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),Z3644,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1046 u17 17),(R (R Z2063 u112 112) u120 120),Z3773⟩,⟨(R u1 Z426 1),Z1264,Z2285,Z3956⟩,⟨Z613,(R Z1470 u61 61),(R (R Z2726 u55 55) u61 61),Z613⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u34 Z1810 34),Z3339,(R (R (R Z775 u71 71) u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1087 18),Z2106,Z3829⟩,⟨(R Z510 u66 66),(R u18 Z1299 18),(R u62 Z2349 62),Z4040⟩,⟨Z646,(R u62 Z1519 62),(R (R (R Z2805 u114 114) u120 120) u126 126),Z646⟩,⟨(R u96 Z820 96),(R Z1874 u33 33),Z3521,(R u96 Z820 96)⟩⟩,⟨⟨(R Z296 u66 66),(R u7 Z1141 7),(R u98 Z2158 98),Z3875⟩,⟨Z544,(R Z1367 u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4127⟩,⟨Z666,(R u128 (R u96 Z1645 96) 128),(R Z2962 u123 123),Z666⟩,⟨Z950,(R u34 Z1911 34),Z3582,Z950⟩⟩,⟨⟨(R u7 Z357 7),(R u96 Z1216 96),(R (R Z2217 u111 111) u123 123),Z3912⟩,⟨Z565,(R u60 Z1414 60),(R (R Z2645 u119 119) u123 123),Z565⟩,⟨Z715,Z1763,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z715⟩,⟨(R u82 Z998 82),(R Z1979 u55 55),Z3670,(R u82 Z998 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1009 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3718⟩,⟨Z399,Z1236,(R u60 Z2226 60),Z3929⟩,⟨Z593,(R u96 Z1426 96),(R u60 Z2656 60),Z593⟩,⟨Z721,Z1778,Z3318,Z721⟩⟩,⟨⟨Z176,Z1058,Z2077,Z3789⟩,⟨(R u65 Z443 65),Z1273,Z2320,Z3970⟩,⟨Z621,Z1481,(R (R Z2752 u119 119) u125 125),Z621⟩,⟨Z782,(R u98 Z1829 98),Z3462,Z782⟩⟩,⟨⟨(R Z244 u71 71),(R u82 Z1109 82),Z2117,Z3837⟩,⟨Z520,(R u82 Z1325 82),(R (R Z2379 u112 112) u126 126),Z4055⟩,⟨Z652,Z1532,Z2912,Z652⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1886,Z3539,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1179 u71 71) u95 95) u119 119),Z2177,Z3882⟩,⟨Z550,(R (R Z1389 u95 95) u123 123),(R (R (R Z2539 u81 81) u97 97) u114 114),Z550⟩,⟨Z671,(R u128 (R u96 Z1650 96) 128),(R u62 (R u60 Z2978 60) 62),Z671⟩,⟨Z962,(R u98 Z1937 98),Z3595,Z962⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1021,(R u56 Z2027 56),Z3733⟩,⟨(R Z403 u71 71),Z1248,(R u60 Z2243 60),Z3935⟩,⟨Z600,(R Z1444 u124 124),(R (R (R Z2699 u114 114) u120 120) u124 124),Z600⟩,⟨(R u7 Z726 7),Z1790,Z3325,(R u7 Z726 7)⟩⟩,⟨⟨(R Z190 u66 66),Z1069,Z2091,Z3805⟩,⟨(R u65 Z450 65),(R Z1282 u81 81),(R (R Z2326 u111 111) u125 125),Z3976⟩,⟨Z628,(R (R Z1497 u95 95) u125 125),(R u56 Z2757 56),Z628⟩,⟨(R u96 Z806 96),(R u98 Z1839 98),Z3472,(R u96 Z806 96)⟩⟩,⟨⟨Z277,(R u82 Z1119 82),(R u34 Z2128 34),Z3860⟩,⟨Z525,Z1337,(R u63 Z2398 63),Z4104⟩,⟨Z657,(R Z1551 u126 126),(R (R Z2934 u59 59) u61 61),Z657⟩,⟨Z926,Z1893,Z3559,Z926⟩⟩,⟨⟨(R u7 Z310 7),(R u56 Z1186 56),(R Z2193 u59 59),Z3886⟩,⟨Z556,Z1394,(R (R Z2616 u55 55) u59 59),Z556⟩,⟨Z678,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u60 Z3091 60),Z678⟩,⟨(R Z967 u81 81),(R u98 Z1944 98),Z3632,(R Z967 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1037,(R (R Z2058 u112 112) u120 120),Z3756⟩,⟨(R u1 Z421 1),(R Z1259 u17 17),(R (R Z2275 u112 112) u124 124),Z3949⟩,⟨Z609,Z1455,(R (R Z2721 u55 55) u61 61),Z609⟩,⟨Z751,(R Z1795 u97 97),Z3333,Z751⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1074 u81 81),Z2097,Z3826⟩,⟨Z498,Z1288,(R u62 Z2337 62),Z4034⟩,⟨Z633,(R u62 Z1507 62),Z2789,Z633⟩,⟨Z814,Z1852,Z3495,Z814⟩⟩,⟨⟨Z288,Z1129,(R u98 Z2152 98),Z3868⟩,⟨Z541,(R Z1363 u59 59),Z2488,Z4111⟩,⟨Z663,(R u63 Z1571 63),(R (R Z2959 u123 123) u125 125),Z663⟩,⟨(R Z940 u17 17),(R Z1901 u97 97),Z3575,(R Z940 u17 17)⟩⟩,⟨⟨(R u7 Z318 7),(R u96 Z1210 96),Z2200,Z3906⟩,⟨Z560,(R u60 Z1403 60),(R (R Z2641 u119 119) u123 123),Z560⟩,⟨Z704,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z704⟩,⟨(R u18 Z981 18),Z1955,Z3651,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1051,Z2064,Z3774⟩,⟨(R u65 Z434 65),Z1265,(R Z2297 u61 61),Z3963⟩,⟨Z614,(R Z1471 u61 61),Z2745,Z614⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1824,Z3341,(R (R (R Z776 u71 71) u95 95) u111 111)⟩⟩,⟨⟨(R u65 Z227 65),Z1100,Z2109,Z3830⟩,⟨Z512,(R u82 Z1316 82),Z2362,(R (R Z4041 u48 48) u112 112)⟩,⟨Z647,(R u62 Z1520 62),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z647⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1875 u33 33),Z3524,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1151 u55 55),(R u98 Z2160 98),Z3877⟩,⟨Z545,Z1369,(R (R (R Z2513 u17 17) u33 33) u50 50),Z4128⟩,⟨Z667,(R u96 Z1646 96),(R (R Z2964 u123 123) u125 125),Z667⟩,⟨Z951,(R u34 Z1912 34),Z3589,Z951⟩⟩,⟨⟨(R u7 Z362 7),(R u96 Z1222 96),(R (R Z2219 u111 111) u123 123),Z3913⟩,⟨Z572,(R Z1415 u32 32),(R (R Z2646 u119 119) u123 123),Z572⟩,⟨Z716,Z1766,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z716⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),Z3686,(R u82 Z999 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1010 82),Z2011,Z3719⟩,⟨(R Z400 u71 71),Z1239,(R u60 Z2231 60),Z3930⟩,⟨Z594,Z1428,(R u60 (R u56 Z2664 56) 60),Z594⟩,⟨Z722,Z1780,Z3319,Z722⟩⟩,⟨⟨Z184,Z1063,Z2080,Z3791⟩,⟨(R u65 Z446 65),Z1274,(R (R Z2323 u111 111) u125 125),Z3971⟩,⟨Z622,Z1490,Z2753,Z622⟩,⟨(R (R Z803 u32 32) u48 48),(R u98 Z1836 98),Z3464,(R (R Z803 u32 32) u48 48)⟩⟩,⟨⟨(R Z269 u2 2),(R u82 Z1113 82),(R u34 Z2119 34),Z3839⟩,⟨Z521,(R u82 Z1328 82),(R (R Z2381 u112 112) u126 126),(R (R Z4056 u48 48) u112 112)⟩,⟨Z653,Z1534,Z2920,Z653⟩,⟨Z917,Z1887,Z3540,Z917⟩⟩,⟨⟨(R u7 Z307 7),(R (R (R Z1180 u71 71) u95 95) u119 119),Z2183,Z3883⟩,⟨Z551,(R (R Z1390 u95 95) u123 123),Z2594,Z551⟩,⟨Z674,(R u128 (R u96 Z1651 96) 128),Z3001,Z674⟩,⟨Z963,(R u98 Z1938 98),Z3596,Z963⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1023,(R u56 Z2030 56),Z3735⟩,⟨(R Z404 u71 71),Z1251,Z2253,Z3940⟩,⟨Z601,Z1447,Z2700,Z601⟩,⟨(R u7 Z729 7),Z1791,Z3327,(R u7 Z729 7)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1070 u81 81),Z2093,Z3806⟩,⟨(R u65 Z452 65),(R Z1285 u81 81),(R (R Z2328 u111 111) u125 125),Z4017⟩,⟨Z630,(R Z1498 u125 125),(R u62 Z2762 62),Z630⟩,⟨Z808,(R u98 Z1840 98),Z3488,Z808⟩⟩,⟨⟨Z281,(R u82 Z1120 82),(R u98 Z2145 98),Z3861⟩,⟨Z529,Z1341,(R u63 Z2399 63),(R (R Z4105 u48 48) u112 112)⟩,⟨Z658,(R u63 Z1566 63),(R (R Z2935 u59 59) u61 61),Z658⟩,⟨Z934,Z1894,Z3560,Z934⟩⟩,⟨⟨(R u7 Z314 7),(R u56 Z1189 56),(R Z2195 u59 59),Z3897⟩,⟨Z557,Z1397,(R (R Z2619 u55 55) u59 59),Z557⟩,⟨Z687,(R u98 Z1735 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z687⟩,⟨(R Z969 u81 81),(R u98 Z1948 98),Z3639,(R Z969 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1038,(R (R Z2061 u112 112) u120 120),Z3763⟩,⟨(R u1 Z423 1),(R Z1260 u17 17),Z2276,Z3951⟩,⟨Z611,Z1464,(R (R Z2722 u55 55) u61 61),Z611⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1796 u97 97),Z3335,(R (R Z773 u95 95) u111 111)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1076,Z2102,Z3827⟩,⟨Z501,(R u18 Z1290 18),(R u62 Z2339 62),Z4038⟩,⟨Z634,(R u62 Z1509 62),(R (R (R Z2800 u114 114) u120 120) u126 126),Z634⟩,⟨(R u96 Z815 96),Z1866,Z3496,(R u96 Z815 96)⟩⟩,⟨⟨Z289,Z1130,(R u98 Z2154 98),Z3873⟩,⟨Z542,(R Z1364 u59 59),Z2499,(R (R Z4115 u48 48) u112 112)⟩,⟨Z664,(R u63 Z1572 63),(R (R Z2960 u123 123) u125 125),Z664⟩,⟨Z948,(R Z1903 u97 97),Z3577,Z948⟩⟩,⟨⟨(R u7 Z320 7),Z1211,Z2205,Z3908⟩,⟨Z562,(R u60 Z1404 60),(R (R Z2642 u119 119) u123 123),Z562⟩,⟨Z705,Z1746,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z705⟩,⟨(R u18 Z985 18),Z1958,Z3658,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨Z146,Z1052,Z2065,Z3784⟩,⟨(R u65 Z437 65),Z1267,(R Z2299 u61 61),Z3964⟩,⟨Z616,(R Z1473 u61 61),(R (R Z2747 u119 119) u125 125),Z616⟩,⟨Z777,(R u98 Z1826 98),Z3378,Z777⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1103 82),(R Z2112 u97 97),Z3831⟩,⟨Z516,(R u82 Z1319 82),Z2364,Z4044⟩,⟨Z648,(R u96 Z1527 96),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z648⟩,⟨(R u82 Z906 82),Z1880,Z3527,(R u82 Z906 82)⟩⟩,⟨⟨(R u7 Z303 7),Z1156,(R u98 Z2161 98),Z3879⟩,⟨Z546,Z1370,Z2525,(R (R Z4135 u48 48) u112 112)⟩,⟨Z668,(R u128 (R u96 Z1647 96) 128),Z2965,Z668⟩,⟨Z952,(R u34 Z1916 34),Z3591,Z952⟩⟩,⟨⟨Z391,(R u96 Z1225 96),(R (R Z2221 u111 111) u123 123),Z3919⟩,⟨Z573,(R u96 Z1421 96),Z2647,Z573⟩,⟨Z718,(R Z1768 u33 33),(R u63 Z3246 63),Z718⟩,⟨(R u82 Z1000 82),(R (R Z2006 u71 71) u111 111),Z3697,(R u82 Z1000 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
