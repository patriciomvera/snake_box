import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2568089 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1089973376620322962) (lf 1925227) (lf 138554572243056)) (node (lf 5570256915) (lf 12550824107) (lf 1135043461982617780) (lf 5570256915)) (node (lf 86322065875085) (lf 15638012041) (lf 3359031) (lf 86322065875085)) (node (lf 8560118009301034123400) (lf 8120901657) (lf 136349106503696) (lf 8560118009301034123400))) (node (node (lf 13355901063) (lf 1396146674501828646) (lf 132507057873069) (lf 13355901063)) (node (lf 1237015) (lf 139100906021037) (lf 942139) (lf 1237015)) (node (lf 2214830105) (lf 14832738445) (lf 3342675) (lf 2214830105)) (node (lf 12684992683) (lf 14765670554) (lf 1277980) (lf 12684992683))) (node (node (lf 10403045515) (lf 66524816023607) (lf 132507057856689) (lf 10403045515)) (node (lf 1253401) (lf 35738222010417) (lf 139104060407996) (lf 1253401)) (node (lf 88521223381137) (lf 16309215443) (lf 3506535) (lf 88521223381137)) (node (lf 7583703085) (lf 194621209395299) (lf 117660227125306) (lf 7583703085))) (node (node (lf 918828892453707914) (lf 7084382990303170461848) (lf 134156727894194) (lf 918828892453707914)) (node (lf 7969822190145161560200) (lf 117661167575174) (lf 3440927) (lf 7969822190145161560200)) (node (lf 100066833784966) (lf 1540279456911474710) (lf 3424633) (lf 100066833784966)) (node (lf 1080969475564863656) (lf 13282160193960348811304) (lf 1917034) (lf 1080969475564863656)))) (node (node (node (lf 9799024774) (lf 4094074901) (lf 129207851638955) (lf 9799024774)) (node (lf 14161207443) (lf 1548349) (lf 1693419988130136120) (lf 14161207443)) (node (lf 6936696433977169445004) (lf 15772246155) (lf 3522871) (lf 6936696433977169445004)) (node (lf 102815948431499) (lf 119311441666201) (lf 102264782405656) (lf 102815948431499))) (node (node (lf 110510650499207) (lf 12416639155) (lf 139104396091597) (lf 110510650499207)) (node (lf 47832447000599) (lf 106115557073053) (lf 8389566557) (lf 47832447000599)) (node (lf 4362346521) (lf 7583965257) (lf 3539287) (lf 4362346521)) (node (lf 15906250925) (lf 6241820701) (lf 138548935098396) (lf 15906250925))) (node (node (lf 13624369291) (lf 66524816023593) (lf 132506990543024) (lf 13624369291)) (node (lf 101715094462613) (lf 1441187618644951072) (lf 3326211) (lf 101715094462613)) (node (lf 105563922071704) (lf 1089988771796639890) (lf 3244397) (lf 105563922071704)) (node (lf 7583834161) (lf 16242262243) (lf 133053390143546) (lf 7583834161))) (node (node (lf 122887) (lf 4094124075) (lf 13724936101522781667380) (lf 122887)) (node (lf 3959644171) (lf 7047028807) (lf 3178789) (lf 3959644171)) (node (lf 3288670217) (lf 118761685926086) (lf 3219847) (lf 3288670217)) (node (lf 63225610018867) (lf 132506789404873) (lf 2064508) (lf 63225610018867)))) (node (node (node (lf 4764852231) (lf 16443154611) (lf 1062978719843958954) (lf 4764852231)) (node (lf 7748434236364146507923) (lf 68723839311925) (lf 136905574121688) (lf 7748434236364146507923)) (node (lf 8117414157133615890572) (lf 14027432139) (lf 3440961) (lf 8117414157133615890572)) (node (lf 102266125508746) (lf 1117012018962530504) (lf 126454038577176) (lf 102266125508746))) (node (node (lf 110511187435657) (lf 100617327796375) (lf 1080994218401956012) (lf 110511187435657)) (node (lf 100615582834835) (lf 139100905906333) (lf 8389369917) (lf 100615582834835)) (node (lf 532513) (lf 131955422757064) (lf 3490145) (lf 532513)) (node (lf 8707709976289488486540) (lf 16980353229) (lf 117659958689846) (lf 8707709976289488486540))) (node (node (lf 95117487743115) (lf 136901614297241) (lf 7852679219) (lf 95117487743115)) (node (lf 101715094446217) (lf 1679561) (lf 3514795) (lf 101715094446217)) (node (lf 1482921) (lf 14832804051) (lf 3457393) (lf 1482921)) (node (lf 106114751766673) (lf 1612345298024710182) (lf 126456722931776) (lf 106114751766673))) (node (node (lf 6493974569610265067656) (lf 3959775259) (lf 139104664576213) (lf 6493974569610265067656)) (node (lf 102814874558603) (lf 14564270279) (lf 3326245) (lf 102814874558603)) (node (lf 12416524455) (lf 118211594469526) (lf 85771570872336) (lf 12416524455)) (node (lf 11289920815357093109778) (lf 136905372803273) (lf 131956831289446) (lf 11289920815357093109778)))) (node (node (node (lf 10134610055) (lf 12685058197) (lf 68727060930605) (lf 10134610055)) (node (lf 117108257235091) (lf 106115557187741) (lf 1024115) (lf 117108257235091)) (node (lf 157232310468622) (lf 14832771277) (lf 3547567) (lf 157232310468622)) (node (lf 7315234859) (lf 14832787611) (lf 138548666662936) (lf 7315234859))) (node (node (lf 2885804043) (lf 35737953558581) (lf 62129454063665) (lf 2885804043)) (node (lf 118209782145171) (lf 1581239) (lf 139104127525053) (lf 118209782145171)) (node (lf 4362346525) (lf 14430150867) (lf 3342691) (lf 4362346525)) (node (lf 166029477330958) (lf 193520221224992) (lf 136351656640566) (lf 166029477330958))) (node (node (lf 112710479126669) (lf 106115288604825) (lf 134706483716275) (lf 112710479126669)) (node (lf 6789122479188201341064) (lf 1630279) (lf 3522841) (lf 6789122479188201341064)) (node (lf 6912663591) (lf 16443449557) (lf 3277173) (lf 6912663591)) (node (lf 132504104607913) (lf 127558852591782) (lf 136352327729216) (lf 132504104607913))) (node (node (lf 7674638256168252850312) (lf 12685107355) (lf 139104933028021) (lf 7674638256168252850312)) (node (lf 12550627467) (lf 15638077641) (lf 3457327) (lf 12550627467)) (node (lf 11879653513) (lf 8120901719) (lf 1179664) (lf 11879653513)) (node (lf 133602945163411) (lf 1117024664621465800) (lf 133056611369066) (lf 133602945163411))))) (node (node (node (node (lf 1138823) (lf 3825639475) (lf 130307900334283) (lf 138554706460786)) (node (lf 10134659219) (lf 12550824091) (lf 2039929) (lf 10134659219)) (node (lf 103914386186389) (lf 8560262142083443769480) (lf 3424567) (lf 103914386186389)) (node (lf 1400875) (lf 136903762043093) (lf 138548129792016) (lf 1400875))) (node (node (lf 13356032135) (lf 1396146674501828630) (lf 139104127639757) (lf 13356032135)) (node (lf 1677910035) (lf 139100906021021) (lf 876603) (lf 1677910035)) (node (lf 2214830097) (lf 15906480269) (lf 3359063) (lf 2214830097)) (node (lf 15906218155) (lf 14765605018) (lf 126454307012636) (lf 15906218155))) (node (node (lf 11476787339) (lf 66524279136297) (lf 132507057660081) (lf 11476787339)) (node (lf 84628054252200188107210772) (lf 1441187618913452080) (lf 3162371) (lf 84628054252200188107210772)) (node (lf 106113677893785) (lf 14430134419) (lf 3539303) (lf 106113677893785)) (node (lf 4362477609) (lf 133606435250403) (lf 126456320278586) (lf 4362477609))) (node (node (lf 1171471) (lf 9150449853405433594024) (lf 134156727763122) (lf 1171471)) (node (lf 1269787) (lf 126457260597382) (lf 3473695) (lf 1269787)) (node (lf 126456052383911) (lf 1540279456911376406) (lf 3449251) (lf 126456052383911)) (node (lf 1080961228892078224) (lf 13282196222757367775272) (lf 1966192) (lf 1080961228892078224)))) (node (node (node (lf 1105927) (lf 12416622771) (lf 129758144512202) (lf 1105927)) (node (lf 12013756563) (lf 35738222026797) (lf 1693419987324829752) (lf 12013756563)) (node (lf 8117288054694580748428) (lf 128656552321162) (lf 3359035) (lf 8117288054694580748428)) (node (lf 129205167038635) (lf 136903762043033) (lf 105563317338136) (lf 129205167038635))) (node (node (lf 92919001325703) (lf 101717107957911) (lf 139104396091565) (lf 92919001325703)) (node (lf 3691175955) (lf 139101174472877) (lf 8389566525) (lf 3691175955)) (node (lf 270361) (lf 7583965201) (lf 3318163) (lf 270361)) (node (lf 12684992653) (lf 8389369885) (lf 102266795671606) (lf 12684992653))) (node (node (lf 13624500363) (lf 66524816023577) (lf 132506722107568) (lf 13624500363)) (node (lf 119307280507029) (lf 12953559225) (lf 3350935) (lf 119307280507029)) (node (lf 105563922071696) (lf 6241820755) (lf 3285391) (lf 105563922071696)) (node (lf 7583703057) (lf 1892455) (lf 136351925076026) (lf 7583703057))) (node (node (lf 9664848010) (lf 4094124059) (lf 139104933028083) (lf 9664848010)) (node (lf 10404224881745549475850) (lf 7047094345) (lf 3195173) (lf 10404224881745549475850)) (node (lf 7046832169) (lf 972895731106496662) (lf 3244411) (lf 7046832169)) (node (lf 32439284424723) (lf 132506789404841) (lf 128657222615126) (lf 32439284424723)))) (node (node (node (lf 10134560903) (lf 12685090997) (lf 129207784521898) (lf 10134560903)) (node (lf 29139004497941) (lf 35738221912093) (lf 136905574121656) (lf 29139004497941)) (node (lf 2214813711) (lf 14832738507) (lf 3473729) (lf 2214813711)) (node (lf 128654404575370) (lf 977398781112287384) (lf 128653061865496) (lf 128654404575370))) (node (node (lf 110512261243017) (lf 12282290327) (lf 1135037413930401964) (lf 110512261243017)) (node (lf 118207768879251) (lf 7084401006900703232156) (lf 139104664527069) (lf 118207768879251)) (node (lf 35736342732825) (lf 114912656949392) (lf 3514795) (lf 35736342732825)) (node (lf 2886000655) (lf 14832738461) (lf 128655075131446) (lf 2886000655))) (node (node (lf 95118293049483) (lf 106115288703129) (lf 64329148424243) (lf 95118293049483)) (node (lf 119307280490633) (lf 1745097) (lf 3547567) (lf 119307280490633)) (node (lf 1482925) (lf 16443416787) (lf 3482023) (lf 1482925)) (node (lf 132504104607917) (lf 128108608643271) (lf 128655746220096) (lf 132504104607917))) (node (node (lf 7674566190327676371080) (lf 11584825526706189451290) (lf 139104664576181) (lf 7674566190327676371080)) (node (lf 10537361547) (lf 15638012103) (lf 3162411) (lf 10537361547)) (node (lf 11342766217) (lf 1777753) (lf 100065222246416) (lf 11342766217)) (node (lf 133602945179827) (lf 136905372803241) (lf 133056342933606) (lf 133602945179827)))) (node (node (node (lf 11208351879) (lf 16443220149) (lf 13429788191944845393964) (lf 11208351879)) (node (lf 99516339658901) (lf 103916399665309) (lf 1024107) (lf 99516339658901)) (node (lf 157232310435854) (lf 15906513101) (lf 3260741) (lf 157232310435854)) (node (lf 4094042157) (lf 14832722075) (lf 100066027552796) (lf 4094042157))) (node (node (lf 10403029131) (lf 66524279136309) (lf 1657386792527921200) (lf 10403029131)) (node (lf 118209782145159) (lf 1532087) (lf 139104597410012) (lf 118209782145159)) (node (lf 2214797329) (lf 133605092925651) (lf 3359079) (lf 2214797329)) (node (lf 166029074677774) (lf 193520221159456) (lf 138550679928886) (lf 166029074677774))) (node (node (lf 112711552868493) (lf 136902151184553) (lf 134706483585203) (lf 112711552868493)) (node (lf 7969714099905612644488) (lf 127008023060679) (lf 3244315) (lf 7969714099905612644488)) (node (lf 127005875314855) (lf 16443482325) (lf 3309941) (lf 127005875314855)) (node (lf 132503030800529) (lf 127008761233574) (lf 138551351017536) (lf 132503030800529))) (node (node (lf 7674638256168252833928) (lf 103916399648939) (lf 1135043461982863572) (lf 7674638256168252833928)) (node (lf 837755303000948874) (lf 14027399305) (lf 3506479) (lf 837755303000948874)) (node (lf 15637815465) (lf 5973401625) (lf 126453501706256) (lf 15637815465)) (node (lf 133603213598867) (lf 1080992019110232232) (lf 136355146301546) (lf 133603213598867))))) (node (node (node (node (lf 1204359) (lf 4094074931) (lf 130307900334251) (lf 138555109113976)) (node (lf 10403111059) (lf 12550758555) (lf 1693419988130267224) (lf 10403111059)) (node (lf 103914386137229) (lf 15772262603) (lf 3473719) (lf 103914386137229)) (node (lf 3959791659) (lf 119311441764505) (lf 85772107743256) (lf 3959791659))) (node (node (lf 7305658333200028598407) (lf 1396146674501730326) (lf 139104127639725) (lf 7305658333200028598407)) (node (lf 3691192343) (lf 106115557138589) (lf 1702428836518248506) (lf 3691192343)) (node (lf 4362346525) (lf 1712209) (lf 3424599) (lf 4362346525)) (node (lf 12685025453) (lf 14094516378) (lf 128653330300956) (lf 12685025453))) (node (node (lf 13624270987) (lf 66524279136281) (lf 132506990739664) (lf 13624270987)) (node (lf 84628054252200188107210760) (lf 1441187618913452064) (lf 3227907) (lf 84628054252200188107210760)) (node (lf 106113677893777) (lf 133605092909203) (lf 3211625) (lf 106113677893777)) (node (lf 7583703081) (lf 15705358563) (lf 128655343566906) (lf 7583703081))) (node (node (lf 139279) (lf 1531963) (lf 133605831098546) (lf 139279)) (node (lf 3959660571) (lf 126458200121478) (lf 3490079) (lf 3959660571)) (node (lf 126455112851590) (lf 1540278906820018198) (lf 3539321) (lf 126455112851590)) (node (lf 1466419) (lf 13282196226605859799080) (lf 1982578) (lf 1466419)))) (node (node (node (lf 1006706695) (lf 12685058227) (lf 129758144512170) (lf 1006706695)) (node (lf 14161240211) (lf 35738222026781) (lf 136905641238745) (lf 14161240211)) (node (lf 8117414157133615939732) (lf 6241787981) (lf 3350935) (lf 8117414157133615939732)) (node (lf 129204227498123) (lf 136903762026649) (lf 1245208) (lf 129204227498123))) (node (node (lf 110511187370119) (lf 12416639143) (lf 132507057627309) (lf 110511187370119)) (node (lf 5838659603) (lf 139101174472861) (lf 8389501021) (lf 5838659603)) (node (lf 4362346513) (lf 132505178579089) (lf 3375457) (lf 4362346513)) (node (lf 15906349229) (lf 16980353237) (lf 105565330604086) (lf 15906349229))) (node (node (lf 7453250302387237781643) (lf 136901614297269) (lf 1085497268139327664) (lf 7453250302387237781643)) (node (lf 101715094462601) (lf 869298094524989600) (lf 3449251) (lf 101715094462601)) (node (lf 160532187676712) (lf 7852499029) (lf 3375473) (lf 160532187676712)) (node (lf 62126769446957) (lf 1612345848116297766) (lf 138550948364346) (lf 62126769446957))) (node (node (lf 9664848006) (lf 3959840811) (lf 136905641320661) (lf 9664848006)) (node (lf 102814874558611) (lf 7047028745) (lf 3227941) (lf 102814874558611)) (node (lf 7046897705) (lf 118761685926038) (lf 3383707) (lf 7046897705)) (node (lf 63225610002451) (lf 136904835915977) (lf 131955757547606) (lf 63225610002451)))) (node (node (node (lf 11208302727) (lf 12416622741) (lf 1941613) (lf 11208302727)) (node (lf 46731190542357) (lf 68723839311917) (lf 136905573990584) (lf 46731190542357)) (node (lf 1812127759) (lf 15906480331) (lf 3506497) (lf 1812127759)) (node (lf 1417261) (lf 1117012018828214424) (lf 133051108442136) (lf 1417261))) (node (node (lf 900812294115631238) (lf 828762948696850582) (lf 1135039063399170220) (lf 900812294115631238)) (node (lf 118207768879239) (lf 9298010295745849426076) (lf 139104664527037) (lf 118207768879239)) (node (lf 2214830105) (lf 1728595) (lf 3539297) (lf 2214830105)) (node (lf 166029477363750) (lf 16980353181) (lf 131953610063926) (lf 166029477363750))) (node (node (lf 112710479093899) (lf 136902151184565) (lf 7718199347) (lf 112710479093899)) (node (lf 119309428007061) (lf 1745101) (lf 3424537) (lf 119309428007061)) (node (lf 12081004712) (lf 14295916693) (lf 3506545) (lf 12081004712)) (node (lf 132503030833297) (lf 127558852821190) (lf 131954281152576) (lf 132503030833297))) (node (node (lf 7674638247921714299016) (lf 12685107379) (lf 134706483601589) (lf 7674638247921714299016)) (node (lf 12550643867) (lf 13490512009) (lf 3359023) (lf 12550643867)) (node (lf 15637749927) (lf 5973401685) (lf 102264245534736) (lf 15637749927)) (node (lf 102816485367955) (lf 132506789159081) (lf 136354877866086) (lf 102816485367955)))) (node (node (node (lf 13355835527) (lf 9002857885867424759956) (lf 139104396091627) (lf 13355835527)) (node (lf 117108525703317) (lf 139100906021045) (lf 1024059) (lf 117108525703317)) (node (lf 157231907782670) (lf 14027432077) (lf 3293509) (lf 157231907782670)) (node (lf 7315365933) (lf 14161633435) (lf 102265050841116) (lf 7315365933))) (node (node (lf 11476770955) (lf 35737953558569) (lf 1657386792527724592) (lf 11476770955)) (node (lf 819738705199775878) (lf 12886425782) (lf 139104597409980) (lf 819738705199775878)) (node (lf 4362346521) (lf 118211795902611) (lf 3424615) (lf 4362346521)) (node (lf 1450033) (lf 193519952724000) (lf 105565599039546) (lf 1450033))) (node (node (lf 112711552966797) (lf 136902151184537) (lf 133605898215603) (lf 112711552966797)) (node (lf 7969822190145161576596) (lf 118210990497927) (lf 3326235) (lf 7969822190145161576596)) (node (lf 127004935774343) (lf 14832803989) (lf 3252619) (lf 127004935774343)) (node (lf 132504104607889) (lf 1908841) (lf 1753174) (lf 132504104607889))) (node (node (lf 1812111379) (lf 103916399648923) (lf 1135043461982863540) (lf 1812111379)) (node (lf 33537051025429) (lf 15638143177) (lf 3522863) (lf 33537051025429)) (node (lf 15637881001) (lf 66526426882121) (lf 128652524994576) (lf 15637881001)) (node (lf 837769598330101906) (lf 1117020816129196200) (lf 138554169589866) (lf 837769598330101906))))) (node (node (node (node (lf 1204363) (lf 7852204085) (lf 130307900137643) (lf 1204363)) (node (lf 12013723795) (lf 846779546229620890) (lf 1693419988130267192) (lf 12013723795)) (node (lf 121508719730837) (lf 13758980235) (lf 3506487) (lf 121508719730837)) (node (lf 10994736881380184383498) (lf 136903762043081) (lf 100065759117336) (lf 10994736881380184383498))) (node (node (lf 84122371432583) (lf 1396146124410372118) (lf 130307900154029) (lf 84122371432583)) (node (lf 5838675991) (lf 139101174472885) (lf 2072701) (lf 5838675991)) (node (lf 270365) (lf 7583965261) (lf 3490135) (lf 270365)) (node (lf 11879686285) (lf 1810525) (lf 136349911810076) (lf 11879686285))) (node (node (lf 11476885643) (lf 66524816023605) (lf 132506990739632) (lf 11476885643)) (node (lf 84122774184073) (lf 1441187618913386528) (lf 3293443) (lf 84122774184073)) (node (lf 106113677861009) (lf 16309182611) (lf 3342697) (lf 106113677861009)) (node (lf 4362477585) (lf 16242229475) (lf 131953878499386) (lf 4362477585))) (node (node (lf 122891) (lf 4094124083) (lf 2007157) (lf 122891)) (node (lf 3959644179) (lf 1646665) (lf 3522847) (lf 3959644179)) (node (lf 126456052375686) (lf 119311441748167) (lf 3187075) (lf 126456052375686)) (node (lf 32439284441139) (lf 136905372803303) (lf 2031736) (lf 32439284441139)))) (node (node (node (lf 2617368583) (lf 12148170901) (lf 129758144315562) (lf 2617368583)) (node (lf 14161436819) (lf 35738221977629) (lf 136905641238713) (lf 14161436819)) (node (lf 8117414157133615939724) (lf 7315529805) (lf 3375425) (lf 8117414157133615939724)) (node (lf 129205167022219) (lf 136903761928345) (lf 117657945423896) (lf 129205167022219))) (node (node (lf 92919001391241) (lf 12282388631) (lf 139104127393965) (lf 92919001391241)) (node (lf 5838921751) (lf 139100905971869) (lf 8389500989) (lf 5838921751)) (node (lf 270353) (lf 132505178546321) (lf 3440993) (lf 270353)) (node (lf 15906218125) (lf 14832803997) (lf 1490998) (lf 15906218125))) (node (node (lf 86321394720907) (lf 136901614297257) (lf 1990771) (lf 86321394720907)) (node (lf 119307817394325) (lf 178126521466952) (lf 3482023) (lf 119307817394325)) (node (lf 1417385) (lf 14564368595) (lf 3441009) (lf 1417385)) (node (lf 62126769446953) (lf 1612345848116068390) (lf 1572928) (lf 62126769446953))) (node (node (lf 9597698182) (lf 3959840795) (lf 136905641320629) (lf 9597698182)) (node (lf 10537361555) (lf 14027399367) (lf 3309861) (lf 10537361555)) (node (lf 11879653543) (lf 118761685827734) (lf 83572547584016) (lf 11879653543)) (node (lf 11289920813158069854226) (lf 136904835915945) (lf 136353804124246) (lf 11289920813158069854226)))) (node (node (node (lf 13355786375) (lf 16443187381) (lf 68727060930637) (lf 13355786375)) (node (lf 86321931657363) (lf 68723839311901) (lf 136904768684216) (lf 86321931657363)) (node (lf 157232310468630) (lf 13758980237) (lf 3522881) (lf 157232310468630)) (node (lf 4094009387) (lf 14832787659) (lf 136349643374616) (lf 4094009387))) (node (node (lf 1812062219) (lf 1515577) (lf 1974385) (lf 1812062219)) (node (lf 118209782161559) (lf 1581243) (lf 139104664395965) (lf 118209782161559)) (node (lf 2214830097) (lf 1522279351851835410) (lf 3228003) (lf 2214830097)) (node (lf 166029477363726) (lf 1135028616360984732) (lf 133053121708086) (lf 166029477363726))) (node (node (lf 95118293082253) (lf 136901614280857) (lf 134706483716307) (lf 95118293082253)) (node (lf 119309428007049) (lf 14228750536) (lf 3490073) (lf 119309428007049)) (node (lf 1368103) (lf 14832836821) (lf 3539313) (lf 1368103)) (node (lf 106114751733905) (lf 127558852821158) (lf 133053792796736) (lf 106114751733905))) (node (node (lf 7674638256168252850316) (lf 12685107371) (lf 139104933028053) (lf 7674638256168252850316)) (node (lf 12550627475) (lf 14564335817) (lf 3440943) (lf 12550627475)) (node (lf 12416589993) (lf 5973401673) (lf 105562780467216) (lf 12416589993)) (node (lf 133603213615283) (lf 136904835670185) (lf 138553901154406) (lf 133603213615283)))) (node (node (node (lf 11208417415) (lf 1499191) (lf 132507057873101) (lf 11208417415)) (node (lf 954862087519248530) (lf 103916399599773) (lf 942187) (lf 954862087519248530)) (node (lf 1318945) (lf 15906611405) (lf 3342661) (lf 1318945)) (node (lf 11879686315) (lf 14765670602) (lf 105563585773596) (lf 11879686315))) (node (node (lf 13624254603) (lf 35737953558553) (lf 1657386792259289136) (lf 13624254603)) (node (lf 963870385950048390) (lf 1581121) (lf 139104597278908) (lf 963870385950048390)) (node (lf 4362346513) (lf 16309199059) (lf 3457383) (lf 4362346513)) (node (lf 4362477613) (lf 1859683) (lf 1523770) (lf 4362477613))) (node (node (lf 918828891648401546) (lf 136901614182553) (lf 134156727894226) (lf 918828891648401546)) (node (lf 7969822190145161576584) (lf 127008023044231) (lf 3359007) (lf 7969822190145161576584)) (node (lf 127005875298439) (lf 1761367) (lf 3375481) (lf 127005875298439)) (node (lf 864788446778294416) (lf 66528037642343) (lf 1884262) (lf 864788446778294416))) (node (node (lf 3422773267) (lf 103916399583387) (lf 1117027414004367540) (lf 3422773267)) (node (lf 51131384569883) (lf 14564270217) (lf 3309875) (lf 51131384569883)) (node (lf 15637749897) (lf 66526426882073) (lf 131951059927056) (lf 15637749897)) (node (lf 1089971177462849682) (lf 1117024664621220008) (lf 136355548954736) (lf 1089971177462849682))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181e0e581c90aed 0x14ea304c2f705ad 0x15b426f453b8ada 0x13da305c50f09bf) (w 0x15b4287460d8ac6 0x145e26985168c1f 0x139416484d10a29 0x184e2b185608c23)) (q (w 0x158c2a746158a22 0xbdc1ca454f8ac2 0x18661e183d48c2f 0x13d230dc38905ad) (w 0x158c297461d8ada 0xf7c24245618ac2 0x188626f852c8c3f 0x14b2311c56d0abd))) (q (q (w 0x15b428546258ada 0x13d630784f48a17 0x1822307c6230a01 0x134c27346238622) (w 0x13b42ae854889cf 0x5640da441b8836 0x152622b840a89db 0x138a313c1c90591)) (q (w 0xdba2a9c4f90aa6 0x7ec0044629816a 0x18b612082208c57 0x18be17782f706dd) (w 0x7f2318c5530231 0x68c25e46338416 0x142c28746358342 0x18de20e84448a17)))) (q (q (q (w 0x118a31cc2ad021d 0x1074205463b88d6 0xb1c305811a8c7b 0x176c14c85cc8c7f) (w 0xab415185bc8c83 0xfc424846418c82 0x191629985308c87 0x133428146478a2a)) (q (w 0x3bc0798008899b 0xb3c265851e8c93 0xe1430d451f89e2 0x192e1a083688c37) (w 0x13e2326c647058d 0x144c0dc84f9899e 0x19462b685008c9f 0x1222307c60f0449))) (q (q (w 0x194428746538c2a 0x141a32bc2250cab 0x1394112865989a2 0x14962b185248cb7) (w 0x15b4291465d89c2 0x13822b6c55f0a47 0x1964113465f899a 0x134c27e466189ca)) (q (w 0x13f61d882d689a7 0x1392331c5230a59 0x132c27844d189a2 0x11ac24a44cb829a) (w 0x13c61a1836c89cb 0x118220dc41b0299 0xf0c206466588d6 0x19a623584908ccf))))) (q (q (q (q (w 0x140a335c4290891 0x41c04f45038c1a 0x168a10cc21906ba 0xf3a306c5c3051a) (w 0x184408d43cf87be 0x19be1d9810a8cdb 0x19c60dc85530235 0x19ce0b781750895)) (q (w 0x112422382f907f9 0x170c07285a28ceb 0xbdc17e844a8cef 0x19ee26785508cf3) (w 0x1c233ec1c70591 0xdaa01ec03d0086 0x5dc0ef40438672 0x58e0b8816286d7))) (q (q (w 0xc0a33fc33905ad 0x140c0dd468182fa 0x13a42b384c28a07 0x121a261c14d0002) (w 0xe04244468387ba 0x1a1e17f80348d0b 0x1a262fd82410ba5 0x1a2e0db84f5058d)) (q (w 0x1a3611f82410b2d 0x1a12347c2450911 0x5641e84685848a 0x141626785048d23) (w 0x1a4e02380490825 0x144a34ac41d0819 0x12fa267c551099e 0x12ea2a8c4670512)))) (q (q (q (w 0xeb427e4697883a 0xe9234cc39f09fb 0x88a34dc0f70686 0x1a7e162869d8caa) (w 0x12ea350c0f70741 0x14fa351c4c10436 0x110c21845058a0a 0x14fe1f484448887)) (q (w 0x15fa352c35b0981 0x17622bfc1c9038e 0xd041d246a7848a 0x14f62b1853c8d53) (w 0xdc2307c60f090d 0xb5a355c01f0046 0x5ec1fe46ad86ae 0xb5a1fec4450892))) (q (q (w 0xc5418546af86b2 0x1ace024830a8d63 0xfea35ac20b04c1 0x1ade248849502fa) (w 0x130a35cc4cd0445 0x12020f3c1e703d6 0x4220f5c4b70436 0x53235dc0530552)) (q (w 0xd6425d451f8a3e 0x1afe1a7839e8d7b 0xef2326c64d0771 0x14cc2aa46c18656) (w 0x1b0e1a0836c8aab 0x1b161d883050745 0x117a314c61b0c51 0xcfc1d086c786b6)))))) (q (q (q (q (q (w 0x1b2e1bd83b88d93 0x1b36248817d0929 0x1b3e1b882f106d9 0x45c32ec65d06c1) (w 0xe9418983a08da3 0x1b5605381168da7 0x1b5e17c82ef07b1 0xe7a36cc3c308bd)) (q (w 0x46a359c3a10d66 0xb1236dc2230cbe 0x194c16246dd852e 0x1b7e1f3844a8ca7) (w 0x102a370c6210779 0x155429846e38846 0x149e32c85268a63 0x1b522aac65f0445))) (q (q (w 0x45a32cc53509ce 0x5bc0b246e18dc2 0x1b9e01380d88dcb 0xda2280c6250a01) (w 0x145c36e462585c6 0x146428446dd8a6a 0xda4010836c8a13 0xe7a312c6250dd3)) (q (w 0x45a375c31f062a 0xcfc16b46ed815e 0x14bc29283608ddf 0xf5c0b884968de3) (w 0x8c17046f387de 0x1bde1ea86f587ae 0x12ea37cc3e70921 0x1bf627e86fb88d6)))) (q (q (q (w 0xe7a28ec51d059d 0x84424046ff860a 0x1212380c45f08ca 0xe3424a47038ac2) (w 0x1c1e07c83a48e0b 0x12ea384c0af0445 0x1b741dc470b875a 0x1c3618c839e8dbb)) (q (w 0x194a387c3e70889 0x8fc16447118496 0x7ae1ad81ea8e27 0x2263c4c70001) (w 0x131400044c98992 0x1316274814c8003 0x532274c4eb0299 0x146c167414d89de))) (q (q (w 0x12962b584a4859f 0x135a26ac56309a9 0x146426c44d78a66 0x13ae2b384f289b3) (w 0x14da274c56909d1 0x157400044ef8aba 0xb3e2a582ce8003 0x1472263c52b098d)) (q (w 0x143426e44f38a56 0x132628684c889bb 0x18ca221c31b0885 0xa34162422b8456) (w 0x146626384fe8a1b 0x146e244856d06c1 0x119228ec3510d8d 0x10c2295c46106a6))))) (q (q (q (q (w 0x132a299c4bf035a 0x132429c4295852a 0x14de30a848a8993 0x6f41ee854b8592) (w 0x146a2aec449088a 0xd4c25f451b8152 0x158e0d1843486a7 0x122228dc2450a35)) (q (w 0x157c2a8c2c50aa2 0x14a429185170acf 0x13a42a283e08ad3 0x106420b851e8ad7) (w 0x106629984ba882f 0x130228fc4770975 0x86c23f45338436 0x185600e83708adb))) (q (q (w 0x15b625d856d0981 0x1af2363c1390c99 0x1c562b686bd86ae 0xb6c38bc3e907a9) (w 0xbbc22247198786 0xbe4223471b85e6 0xf0c380471d8892 0x122c10384688e3f)) (q (w 0x11c419d845e840f 0x81e10384848e43 0x1aca391c47308c1 0xe8a392c41d0852) (w 0x1ca607987278612 0x107c395c3050815 0x1cbe15281548e5b 0x151a398c31700e5)))) (q (q (q (w 0x191c1dc44cb8996 0x1b3c11983d88c8f 0x1aa2119c2db07d2 0x2dc361473381e6) (w 0x1c9e07c87268e6b 0x1cde1ed82f307ad 0xee239cc2790981 0x12c0c946f18de2)) (q (w 0xa34363473b8346 0x10742a486968d8f 0xb6405083708a93 0x1cfe16f836e8e7b) (w 0x18da3a0c71b06d1 0x1d043a1c2f705fa 0x25c0484741883a 0xe8c04683488e8b))) (q (q (w 0x1d2618583a28e8f 0x37c0708083013d 0xecc1d782d68107 0x104c18f85628e97) (w 0x8c0b045638816 0x1d3621484ba8047 0x8e1eb802307a9 0xf5c3798497045a)) (q (w 0x1d3e1f882d6845b 0x1d461c3838305ad 0x1d4e1ea82f10ded 0xe361c7838d05ad) (w 0x18261ab83190c11 0x125a3a3c747073d 0x3bc1d0475584ba 0x1d6615684c08eaf))))))) (q (q (q (q (q (q (w 0x1d6e23c824d0925 0x1302371c3050dc5 0x12fa3aec4250542 0x1ce23afc479053a) (w 0x130239cc6c50846 0x1d8e21287618562 0xfbc3b2c24f092d 0x111c0bb84968ecf)) (q (w 0x77a3b4c41d07e6 0xd1c232476b833e 0x8b61e1822c8edb 0x12fa3b7c1d50899) (w 0xec437d4771835a 0x1dd60a4807a8ee7 0x1dde1a086eb0ea1 0x118a18cc31905ad))) (q (q (w 0x1dca3bcc46f03ee 0x1c23b9c7510eee 0x10ac25e477780ae 0xb5c21486fa8ef7) (w 0x1dfe00180bc8efb 0x6423c0c17b07f5 0x11dc35b47838346 0x147c16b478585a6)) (q (w 0x1d2c1d1451f89fa 0x1e2604c80908f0f 0x46a2b0c5610771 0xc4c356478b815e) (w 0xd1405c836c8f1b 0x1e46236845e8f1f 0x1e4e1a380f70749 0xb5a116c3e70459)))) (q (q (q (w 0x1af620e87430d7a 0x156a3a1c20d03f9 0x14c41de455b89e6 0x1d5e1a387568f2b) (w 0x15b2381c7030779 0x125a2b6c2d50852 0x10fa3cbc3ef04be 0x14c619586c10a62)) (q (w 0x1242360c4790929 0x12fa3ccc4bb0c12 0x11cc25e479b88e6 0xc5e18b805e8f3b) (w 0x1e7e00f80890011 0x193236ec3ab0db9 0x16e23d0c2970756 0x12742d547a38496))) (q (q (w 0x19ae196866a8f4b 0x1e9e1ac834f08bd 0x83425f47a98786 0x1eb61d383b88f57) (w 0x152a103c55b040d 0x13022a5c1c907be 0xb5a2adc1a50352 0x1ea43a987af85fa)) (q (w 0x11bc23047b18786 0x69422447b383ee 0x94c12c81548f6b 0x1ee627e83a08f6f) (w 0x7fa3ddc4b9050d 0xc4419947bd8422 0xb5c1ab83a08f7f 0x195e32b82c88f83))))) (q (q (q (q (w 0xc623e1c0870011 0xc661d283a306a2 0x117c3e2c21103f9 0xbc417147c788ca) (w 0x1192171c37106da 0x84423247c98682 0x130a3e5c34108be 0x7f42324197832e)) (q (w 0x1f023e6c3410f96 0x8fc32b47c18da6 0xf6c0ba81608caf 0x1e0c20547cf87aa) (w 0x1b3c3e047838826 0xb6c16b47d186da 0x131627584c48fa7 0x6d2275c1c90e25))) (q (q (w 0xbcc1b744f589ea 0x1944110471385fa 0xb6c3e047d58a1e 0xdba3e0c37106da) (w 0xdfc30f47d785b6 0xd461a883488fb3 0x1f6e16b833f0f71 0xb4c1d683530f71)) (q (w 0x1f761f383d686a7 0x5523efc3f10889 0x82c140840d084a 0x1f8624a86cd0c66) (w 0x9d42098397097d 0x11ac22f84610502 0x18cc3d784928fc7 0x23c3f087e30f5f)))) (q (q (q (w 0x1f86235846108be 0x834208827b03f9 0x108c25d84bd0626 0x109415084bc841b) (w 0x1b34319820b02aa 0x1e9c3f0427b892a 0x117c047820d04f6 0x10d2106c46b08c2)) (q (w 0x9840a781770896 0xb5c31182fd0926 0xadc2068413071a 0x8343d782810f66) (w 0x1e9c230845f011e 0x103418a841284f7 0x171c24e86008f5f 0x180624e85e88b8f))) (q (q (w 0xb823f0c49d0bb5 0x1f8e00187cf06ce 0x6423f2c49d0b05 0xb4420f83fb0fc6) (w 0xa040fe815302a2 0x124c395808f0f5e 0x9ec3d782810c66 0x9ee230845f011e)) (q (w 0xd82395c0650af1 0x4bc2bb47e3815e 0x16fc07285a08fcf 0x1fae1d583b88fd3) (w 0x1bba3f6c4210819 0x554319818b0f5e 0x9ec36684950416 0x1bbe230845f011e)))))) (q (q (q (q (q (w 0x1ec3f3c1310fcd 0x28433647ef823e 0x1cac035857f004a 0x1e2c2f64025846e) (w 0x137c33d843b0b6a 0x1fc6164850f0a26 0x17b43f9c0af0db5 0x18c3f881c90b6a)) (q (w 0x58c11b802500ea 0xadc00485cf0fde 0x23c31981e50612 0xd0420a846108be) (w 0xfb4179830105f2 0x10340d781a90dde 0x62c3f683dd0826 0x125410581550c66))) (q (q (w 0x23c13d84910d9a 0x117a012c46108be 0x7242e741638682 0x10ca2dac43b04f7) (w 0x10ce223844b0636 0xb822b0c5610911 0xf0c1ed42e18e6e 0x1bbe1e183d68bdb)) (q (w 0x11fa3f7c53b0799 0xb406d46a58d4a 0x1dc63b884ba8fe3 0x11f23fac4250819) (w 0xcac2f1447d8d4a 0x16e02d807a8657 0xb8a352c41d088d 0x1b4c18547f7868a)))) (q (q (q (w 0x96c0aa430b874a 0x11ac25e47f984aa 0x1e418e80608ff7 0xc7c21847fd80e2) (w 0x2f23ffc4bd097e 0x1302400c36d0dd2 0xf7c21d480389fa 0xf541778672900b)) (q (w 0x36a1fac3f507ae 0x20260a388078062 0x1a5a405c3ed09f9 0x111a299c41d0a66) (w 0x10ac3da480d87ce 0x11e414e84bc8f6b 0x20461f884fc901f 0x12f2409c4fd097d))) (q (q (w 0xcbc16b4815883a 0xbf41788618902f 0x64602581909033 0x9228dc37f0a35) (w 0x1302012c46103e6 0xdec2cb481b874e 0xe042c7459786f2 0x165e2cb85ef103b)) (q (w 0x17be2c6837b0bb9 0x207e1b482f30c49 0x130401d832300bd 0x1f1202fc10d0222) (w 0xdb422f8087045e 0xc8e29587a70676 0xe82219c3f30865 0x108c26047c5874e))))) (q (q (q (q (w 0x208e182840e9043 0x12842db4825883e 0x209e04d80e08b6f 0x200c25f831b0d5d) (w 0xe4a357c2f70c12 0x110a414c2d105aa 0xfc18b44438352 0x20ae15c85ae862f)) (q (w 0x1c2a40ec3791039 0x4e43d0470b88e2 0x10ce0a784328f43 0x1ae035800300d9) (w 0x10c2036c3b10e71 0x49c2d447398346 0x185600c8614905b 0x20be001800501f5))) (q (q (w 0x186630c83c30de9 0x1bd61eb873707fd 0x64620681910815 0x124a1f1c4cb07c5) (w 0xb841ed421b8436 0xf6e04280bc85c3 0x132e215847d0ef5 0xe8a418c3410dd1)) (q (w 0xc24383483381ea 0x11f623e84bc8e0f 0xdb41b882f10d59 0x20d617883948d5b) (w 0x20de23b83570929 0x20e617c82f7092d 0x5523e2c3350f89 0x1aa241dc24d049e)))) (q (q (q (w 0x16ba41ec0470096 0x111a41fc5df02b2 0x112a420c493096a 0xfcc421c4970d5e) (w 0x10a4401484583b2 0xb5a423c47705ae 0x12f425f8429106e 0x20de42183f1108e)) (q (w 0x20dc25e84410925 0x210e1f380228883 0x2114220847902a9 0x552220c83703a6) (w 0x110441bc2a70556 0x211e2358492908b 0x21140ec83f31081 0x10ac0aa44418882))) (q (q (w 0x2106220825b04aa 0xc2a3fcc7f90881 0x127c2e24845811e 0x2942c748498942) (w 0x123c223458f815e 0xaac0e98441097a 0x15ba220c8410ff2 0x170209ac137026a)) (q (w 0x16c209bc589014e 0x123e2c78587014e 0x15be2dc81590be9 0x192a2c7c3410fa1) (w 0x192a179c2f305fa 0x207a2d8c2ef05ee 0x1e3428e864b07a6 0x1b4c35482f305ae)))))))) (q (q (q (q (q (q (q (w 0x8922dcc3410742 0xe40cb45f5815e 0x1c8a01cc1b9036a 0x62c3fa419783ee) (w 0x141628283cc8f1b 0x19b23fac1c9058d 0x17523fcc1c700ca 0x7822bfc57f0c0e)) (q (w 0x5e40f0460782ee 0x5520bcc07700e6 0x13aa0f0c25704be 0xa52420c23f0d3a) (w 0xd1c35042918522 0x212e0b78022852b 0x1252426c3e70925 0x1a92427c46f04aa))) (q (q (w 0x119c341485187d6 0x12e438e84fc8d07 0x138413386b890a7 0x55c1104267822e) (w 0x21561ac84be8d73 0xf9242bc46b097d 0xba61e683d105d2 0x112433c831f05ad)) (q (w 0xba61e082e887a3 0x8321f2c42905ad 0x1b5c29f48598786 0x11a62ac846890b7) (w 0x131a2acc3ed1025 0x1122409c06900ce 0xd5c1e8485d883a 0xb861e182e087a3)))) (q (q (q (w 0x217e0cf81a9081d 0x1124225842d0e9d 0xcb61968816885b 0x7540aa442d885a) (w 0x15c03b481783b6 0x85c10984bc80ef 0x218e396851e90c3 0x1e02432c0b10011)) (q (w 0x1e06272884705fa 0x7ce1e181f30e45 0x170229fc32f0a7d 0x112a2f5c5eb0946) (w 0xf62433c3e9065e 0x1db2434c39305e2 0x9042cd476d83f2 0x7c628c81f090d7))) (q (q (w 0x600084db01d5 0x14820ddc5530375 0x20419b80eb09ba 0x1fe03f81f08103) (w 0x3ae05785550dd9 0x103a0f8c0650c7d 0xa5c2d04337884e 0x109e29187e2852f)) (q (w 0x203226dc3f7092d 0xcda26ec1ad034a 0x71c0f843378316 0x7c61808034838f) (w 0x88a195c32b0af1 0x126c2dd45018a02 0xd5c17e83928a33 0x161a1abc4950926))))) (q (q (q (q (w 0x162a290c68d0f46 0x1fb22a9c68d0d4e 0x95c24a45558316 0xa4c0a6458788f2) (w 0x189c1638249048e 0x76c0aa468d8392 0x17fc20e85fa8d4f 0x178424f85e48f47)) (q (w 0x160412085728fdb 0x12c20386b090db 0x21be1f384968d63 0x1da32ac6550be9) (w 0x1954164407783aa 0x12a432948718262 0x15c08744b18962 0x21d625085e490e7))) (q (q (w 0x42a439c2b110e5 0x4321d7c3af013a 0x112a43bc09b055e 0xac43fd444b87d6) (w 0x140c1134879884a 0x21ee02780728a07 0x15c0c584210361 0x4e409f85708843)) (q (w 0x21f60af8008827f 0x21fe12b846f0929 0x179a435c86b0b4d 0x124a440c5af0482) (w 0x37a441c25f07de 0x11bc249426384c6 0x2216093859e8927 0x552443c49d0b79)))) (q (q (q (w 0x49c2ce4889833e 0x172425185f89117 0xaac26545f99092 0x223609385a09093) (w 0x16fc447c4a30bc1 0x172c25185fa9123 0x49c09785709127 0x171624e85c4912b)) (q (w 0x225e251849b0b99 0x22662d584a30b65 0x180e250849d0c05 0x180c2e684990b91) (w 0x180e1ab84be8b93 0x226e098812b0b15 0x227609581270b09 0x179a3d6c52d0f59))) (q (q (w 0x1b0244fc58d0702 0x4ec2b848a1849a 0x1b5209ac1350b0a 0x17a209dc58d0fd2) (w 0xee21d5c5a10756 0x7441664571913e 0x225c2e24145828a 0x1e9c1fb83928b8b)) (q (w 0x2122451c84709ca 0x10740c8484982a6 0x225c2e285fc914b 0x45c31085708bfb) (w 0xe941cf80e3074e 0x18863f481168ae3 0x5123d3c7a70e01 0xaa439741458552)))))) (q (q (q (q (q (w 0xeae1d583b8912f 0xdc2453c18f0825 0x42241ac36d106a 0x14c2454c04f01e6) (w 0x5ec1eb41cb8396 0x18c40db453182b6 0x171625385c48c63 0x1082424c4411091)) (q (w 0x54c265442183aa 0x71e09681c68997 0x1082096c12d0ff1 0x7542164421853e) (w 0x4e609c86dc885b 0x16220d1c1a302a9 0x16562ca86dd8942 0x1fe62c984a30b11))) (q (q (w 0x179c2ef87d90b19 0x153c30f47d98bc6 0x224185454f900a 0x22ae1bc85c08113) (w 0x4de2e0813706c1 0x172a2e0c341073d 0x22ac2e548ad8942 0x81e30982068b97)) (q (w 0x15c61a083090ae1 0x2e423183591069 0x20d61a2878f03f2 0x152a455c0b909e1) (w 0x5cc0b248af8496 0x22c624e859882e7 0x1632459c2bb0b91 0x165c07983ab0cb2)))) (q (q (q (w 0x22c232cc0e30bba 0x148c1b08137014e 0xcd41d383b90a5a 0x17f418483a50746) (w 0x19642cb82bb0bba 0x14bc30987d8826f 0x119c1d083a70772 0x19660fc834708c6)) (q (w 0xeac29a84e70275 0x4dc004865901de 0x165c45982bb0bba 0x118a09bc2b91136) (w 0x1ab41db822f06b6 0xe7c20780f30dd6 0xd04184883d0d52 0x172441a80090bfa))) (q (q (w 0x193209bc2bb026e 0x176a09dc4ab0952 0x12b4326422f910e 0x4ec2e1854f095e) (w 0x18042e6413b893a 0xae411781c90276 0xaec11781310576 0x4ee15d85c70572)) (q (w 0xdcc1bc87350bb9 0x4de09b88b30276 0x177c2a5824b0b19 0xee41a684f28277) (w 0x143c296861f0d1a 0x137c19383290c26 0x8be08b86e109c2 0x221a6c4f5058d))))) (q (q (q (q (w 0x4ea1d5c0f901ee 0x4ee15c85cf113e 0xe8c19a83a70de1 0xc2444843b7874a) (w 0x2dc2ee8379076e 0x4ee15d80a10276 0x175a254c795087d 0x1b1c2d044ad8942)) (q (w 0xc241d183a7076a 0x7242df84a30bc2 0x13d643a85be89e7 0xde42ee836d0682) (w 0x1932279c4f306e6 0x153e1d383b50c1a 0xae409d84f30b9d 0x174a09dc2bb026e))) (q (q (w 0xe8c18484f38946 0x16f4093859f076a 0x4dc15c813b0262 0xae42e7413b8576) (w 0x25c0a080d88b8f 0xc0c06780788b93 0xc40b281750dca 0x1f6c11a82e50122)) (q (w 0x1b142c781f9068e 0x128c25085e10bca 0x2403785bf0af2 0x92c192858d10ca) (w 0x152c0e584a9046e 0x22037c3df0392 0xdcc1bc85dd1156 0x1e3c2ee406f80de)))) (q (q (q (w 0xe842a7837306f2 0x2425085f3068e 0xaec09b806f0b86 0x4c42e381c90276) (w 0xdb42ee406f8b8e 0x1612048c37306f2 0x4ee2a5824b045e 0xcd426f87ad073d)) (q (w 0x2dc2ee86d1022e 0x1d209dc0a10276 0x8d203ac6e502e6 0xe9c209839f08ba) (w 0x128436385e10bca 0x1d42df85a10946 0x8dc192813b0af2 0xf7c2a581cb0952))) (q (q (w 0xec02481c901c6 0x173c02080f3008e 0x177c03782b90576 0x16542b887f88077) (w 0x17e203ac0a1016e 0xdb41a083c70826 0xde41c085dd00ea 0x124023803b06e6)) (q (w 0x2201dc2bb00de 0x81c2884075810a 0xa3436382c70752 0xf7c2df85a10942) (w 0x2dc0778008816f 0xf7c25483270652 0x2de2ef81c9094e 0x1d4048808d0011))))))) (q (q (q (q (q (q (w 0x1bc2e7803b016e 0x4c415c81370576 0xee2f182b90b9e 0x16fa037c33b08c5) (w 0x4c444240918942 0x4de09885ce816f 0x36209dc3b50741 0x179a06ec0dd0d0e)) (q (w 0x684265403b8076 0x1a920b2c8a50d2a 0x8dc1ee82350dca 0x14bc3098489090a) (w 0x130423383a70772 0x8d20b9c41d097a 0x1a9433a817502fa 0x8d43728175883a))) (q (q (w 0x1a540d088a48397 0x19340de8852840f 0x22117c289074e 0x177445583a50612) (w 0x1eaa11ac37306f2 0x8bc2e742118422 0xaec0b285f8845f 0x59645983c70076)) (q (w 0x16fa172c2bb1121 0xca62f48327893a 0x28431043a98576 0x8bc0fc84e702e6) (w 0xc241dc80090a6a 0xe9411a83a7076a 0xea415d82b90742 0x5ce01d82e502ca)))) (q (q (q (w 0x72c25e88610565 0x28422b845d031a 0xedc205840f076a 0x177418483790a92) (w 0x5cc1a383410012 0xb941d4841d0576 0x5ce01d82b902ca 0x636045808d08c9)) (q (w 0x11c207841d0651 0x5cc15d80090092 0x217a023c2e50076 0x5dc0aa855b0736) (w 0xca423981cb02ea 0x21404680f708c6 0x5cc01d80470116 0x16f2023c16505ca))) (q (q (w 0x4c415c82bb095a 0x15241d04165808e 0x176c2e983b50612 0x4c42de849d0946) (w 0x2c43a24173816e 0x5cc004834703f2 0x226c01d81650576 0x192415c8047016e)) (q (w 0x11e02382b9016e 0xe7a037c47100dd 0x72432740b1860e 0xd0c35041658c4e) (w 0x2c605886b282e7 0x5d63598309073d 0xc0c339801502c1 0x18200ac3e907b2))))) (q (q (q (q (w 0x69e0398079034e 0x11820e5c7d30c95 0x7e624a86cd0d6a 0x10ca117c3e70ea5) (w 0x210c1f383d702de 0xc0e1778368846b 0xdba1d4c5530b59 0x174a00ec01d0032)) (q (w 0x4842c544338262 0x4a42c241218b3e 0x12b61f987648953 0x12a2115c0870455) (w 0xb743144125824a 0x152632d81168953 0x153e04b80b301b5 0x16d22a9c41d0e39))) (q (q (w 0x209a267c627099e 0x4822adc1fd0c66 0xa5c2f44121824a 0x15ec0ac8572824b) (w 0x4f432384ea852f 0x173c2f185af0b1a 0x15ce20e88028ae3 0x11122bdc1770f01)) (q (w 0x19b42e7458587e6 0x171e30587f48b6b 0x140a2ebc2290c65 0x190c3be45f382b2) (w 0x1cac3f945f988d6 0x85e10b82608c03 0x1be2306c31505ad 0x6a436f461f88ee)))) (q (q (q (w 0x5b41f141a98e1e 0x30c03e811682db 0x182403d407d8146 0xc6c20740a381b6) (w 0x42c069807a87c7 0x184c287855081a7 0x159a2a8c4e109be 0x13342fa45678a1e)) (q (w 0x3dc044462189c2 0x18ce0d288528113 0x6ae0d281ab00f5 0x1b421d4c5210751) (w 0x36a290c33501c6 0x207c248409f813e 0x218a327c6f90c87 0x10ac3b04659883a))) (q (q (w 0x1bcc3b483c88cb7 0xeea343c3f30cd2 0x14541ddc6451036 0xc942bc87e70cfa) (w 0x10ac0d4842d09ba 0x1a1c30f85cf02aa 0x21bc11b86f908f2 0x124440884ba885b)) (q (w 0x22840aa842b09bb 0xaec2df44ad895a 0x12b423585e50942 0x196632c87ec895b) (w 0x23c3bd82a103f9 0x117c230858703c2 0x12b4272846b03f2 0xf1c23584dc83f3)))))) (q (q (q (q (q (w 0x13ec14483ba89bb 0x1f9c41f81b5069a 0x1f7c0de8325065a 0x19640c182d30aa6) (w 0x10742e7820d0d2a 0x10b4256841d09ba 0xf140fc87ec8777 0x133a0fcc42d0776)) (q (w 0xa8425e8137082a 0x8dc1ee817d02aa 0x1394334846b0f66 0x173c1e287ed1122) (w 0x1042216c1f90bc6 0x109431a8771072e 0x834126817d02aa 0x1394334846b08be))) (q (q (w 0x13340528224849b 0x20fc0e481b509ee 0x10342c685af0306 0x1d9424b823703c2) (w 0x178c2e7815507ee 0x1b8c28f880f03f2 0x9342f284a10b7e 0x62c20643f7885a)) (q (w 0x179425085bf07ee 0x195a1fbc42d049a 0x552208c0a50252 0x16342c381e109b6) (w 0xb5c41f81c90822 0x178c15d87850b5e 0x179425085bf0dc6 0x173c0fc8425049a)))) (q (q (q (w 0x1fba1fbc42d07ee 0x10ec41d854d107e 0xefc2ef8415084a 0x20fc12885ee895b) (w 0x191417983cd0772 0x143c28a80b70a76 0xe9c0aa82c310f2 0x1fec37d88610512)) (q (w 0x177c2e781c9095a 0xf7411b83c7077e 0x19a423586b702fa 0x10b41fb83c709ca) (w 0x9321e6c1f90bc6 0x1d7c0aa424d8786 0xfbc1f684fd0ee2 0x1fb4448866908d6))) (q (q (w 0xa742ac849087ef 0x1944384442d88f2 0x189c3e0850f0bba 0x7943de8237010e) (w 0xaec14384970b5e 0xe6c1cb83ed026e 0x1d7420784bd09fa 0x173c21282a10316)) (q (w 0x12842df81f90bc6 0xf341fb824d0bca 0xe9c1bd8570895b 0x100c3a344db8b1a) (w 0x11541b244dd8982 0x143c09985231082 0xa2415182c30b42 0x177405484db09ba))))) (q (q (q (q (w 0x16fc2e785e30392 0x16342d785e50942 0xb6c03682d68267 0x5c41ec82d90266) (w 0x1b3424b8477046e 0xfbc3b386f30f2e 0x16fc21684ad02aa 0xfdc12685e50942)) (q (w 0xf52099c1f9079a 0x103a0fcc6f705de 0x22042e7424d8972 0xd9609486d48587) (w 0x1e4080801901b5 0xef200cc02700f6 0x14b424582c90872 0x138426f86130a1e))) (q (q (w 0xb4c17b809e8203 0x86e109821a813f 0x1bca12ac2550925 0x85c24b43cd8ea6) (w 0x6c0b342178922 0xfde0e484108037 0x7fa216c38d09c9 0x11e43ff408f811e)) (q (w 0x5ac2b5443982a6 0x11f4304868682d7 0x18dc0a8841d0982 0x11e61e483c707d6) (w 0x27e17d814b013d 0xd3c223867907c9 0x211c334846302ee 0x20ca0a5c46b07e6)))) (q (q (q (w 0x82426143e5860a 0x30c0b4800d0336 0x46c06282c900fa 0xa74150815482d3) (w 0x5a60b482c48337 0x8260a7842b0ce9 0xeea0dac1c90369 0x9ac34543bb8d7a)) (q (w 0x9a42e343f38c62 0x12460e483f30232 0x201a249c3110e61 0x5ec31b44ad8282) (w 0xb4425444c390ba 0x8fc052866c8953 0x1376076810889b7 0x89227dc0650ce1))) (q (q (w 0x51c03d451f847e 0xf4630483d08a9b 0xf8a2acc12b0b21 0x9ec2f143e38622) (w 0x170c24e85f684f7 0x5b6175816c8ad7 0x21bc1ac86790725 0x22c00442eb909a)) (q (w 0xde42a886ec86b3 0xec42b643938482 0x16461bc83b88adb 0x1f5431345c3874e) (w 0x241d588448b8f 0x17de1bc83bc8757 0x195e16983390f71 0xa1a24fc49f0bc1))))))))) (q (q (q (q (q (q (q (q (w 0x13cc2de46598e76 0x19d61bc85dc89e7 0xdc00680fd0001 0x1f406280c304d6) (w 0x139c26c82c50236 0x1b441b085290a2e 0x1302006c0a70252 0xcfc23140fd862a)) (q (w 0x4ec05b431588e2 0x19f609884f288e3 0x15f62ba84a30af9 0x10c416b86790bf1) (w 0xc543b8831b0886 0x17f43f6846b0df6 0x17f418a87ec8863 0x15f6097857c862b))) (q (q (w 0xc6c2fe8419065a 0x157c19a84268833 0xb3411b84890d66 0x106423384b50cfa) (w 0xb5c2d885dd06f2 0x47c3f6831b0886 0x10662fe88931132 0xab43fc82590105)) (q (w 0x47c33e812b106e 0xbdc17d84438bfa 0x17f426086a305ae 0x110c017883685f7) (w 0x146c3fc85fd0cfa 0xcd42be88931132 0x17041cf85dd0722 0x119c17d82d10622)))) (q (q (q (w 0x106435184c10976 0x10c418a85fd0fda 0x128c2d242fb85ca 0xed417d43158b3a) (w 0xbee2fe8127062a 0xe460eb82590599 0x5142a680d10221 0xe440aa81d1035e)) (q (w 0xab426084bf08e6 0x19f42fe83b50fda 0x15f40938315023e 0x6bc09587f8835f) (w 0x19641d141af85f6 0xa8c07a83b50982 0xbec15b80b685f7 0x48c2bb42fb835e))) (q (q (w 0x6ba091c13f0b3e 0x4c42ed413f856e 0xbee09f82fb035f 0x4fc17d849b0865) (w 0x10cc24d81ae827f 0x1066235845e85f7 0x2221c8c1470721 0x4a426d4089800e)) (q (w 0x660a080188253 0x133a1ddc4410775 0x4c41c94431857e 0x11e24180468727) (w 0x17f2221c38b1061 0x14642d9445f856e 0x17a424d85e0896b 0x17ec24d8604899f))))) (q (q (q (q (w 0x14662b4836089b7 0x158228dc2b71121 0xdfc006457d86f2 0xdfe0d68154801b) (w 0xe6418f8739050d 0xf9c0cd84bf0ff6 0x11ac33486cd078a 0x224426787ed0cca)) (q (w 0x12fc18f87fa8b3f 0xfb40cd82d70b67 0x5822f0c46b07de 0x64c0a583d90006) (w 0xb5c31a873905e2 0x1fec1cc831f050e 0x178423582e5097e 0x19941e2859f069e))) (q (q (w 0x52e3f684cf1122 0x66c0b8825f10d1 0xd3c2f088470296 0x179c332859f078a) (w 0x22441af84cf0fda 0x64e16886b28297 0x133c1a7c63b0bcd 0x52c1a7435f8fda)) (q (w 0x5aa0a5c7ed099e 0xde40a5416b837e 0xd3e28d85ce837f 0x119c03f82050ca5) (w 0x1c240088463006e 0x19441b183350f16 0x159c2b485190aa2 0x4fc3f6844f0726)))) (q (q (q (w 0x52c4488265099e 0xb942d78881015e 0x6fc1a7814b0906 0x6fe17285ae8023) (w 0xa3c01b800f00fd 0x1e2c37685f50e12 0x145c2738509058a 0x9042d085910a6a)) (q (w 0x441d383b5037e 0x4fc3f6844f069e 0x52c4488265099e 0x1a641838074801f) (w 0xf1416d81cb0f72 0x1f24418864b06da 0x1774267806f0682 0xe82008c7ed001e))) (q (q (w 0x13020a5c279096e 0x1bc2e081930c1a 0x1fb400785dd0682 0xea42b04193899e) (w 0x64c1d383b10c36 0x133c09f82b70296 0x119c00883730906 0x3c2ee834108c6)) (q (w 0x4644887ed05ca 0x3c2ee834106bd 0x1e6a008c0110fda 0x7ec232413f854e) (w 0x80c03f414b868a 0x215c1bf86fa80ff 0x1cac2bf86308327 0x215c0d686fa837f)))))) (q (q (q (q (q (w 0x81605985c88407 0x22ba147c61b0a9d 0x178c2c685e7113e 0x7ec23142e58bbe) (w 0x19442b341fb868e 0xe92183c62d0482 0x104a1a2c3a306a2 0x16aa0d1c40b0346)) (q (w 0x6f41e8434f8b6e 0x1b2c29a85170592 0x13cc3fc85eb027a 0x8dc35e838f070e) (w 0x13d442384410cd2 0x4f61f882d1074e 0xca21a8c7a50b75 0x13f4194413d827a))) (q (q (w 0x7cc42c413d827a 0xd7e0a8821b07f6 0xdfe31d820b02a9 0x1b340aa884f0265) (w 0xeda1c9c4f508d6 0x2dc2d7858d0152 0xdfc1cb80a98732 0x13d40a882550eb6)) (q (w 0xe9404585d684ab 0x83420180a90c76 0x9540aa824f04b6 0xe1c17e85dd06ae) (w 0x10941c98373071e 0x2a627e84f508d6 0x14b429180a706c1 0x1ab212ac37b0d96)))) (q (q (q (w 0x8ac12a85dd0682 0x13f41688011074e 0x1fec0548315024e 0xbcc1ab425589ea) (w 0x22621abc46b108e 0x142411483d90d72 0x1b2c334853505e2 0x1ab41e285dd07da)) (q (w 0x8ac12a83350832 0xe9c3fc8357046e 0x440f284fd05a2 0x1fec0548315024e) (w 0xf1420c422989ea 0x19a40fe83ed068e 0x8a41c7842d04a2 0x4f405480110872))) (q (q (w 0x13d43fd84fd05a2 0xed415940a9876a 0x12e4430815504b6 0x8a632283b8827b) (w 0x173a128c3730c8d 0x94611b8251058a 0x94408f81ab0269 0xbfc09e82b10556)) (q (w 0x13f41d3838f05ee 0x4ca09ac0a90512 0x11ac36681550556 0x4d405484b910c2) (w 0xbf427240a989ea 0x13f40548847026b 0x12742c440a989ea 0xc24399413d8b32))))) (q (q (q (q (w 0x2a605483288357 0x15d2012c46f0049 0x1d41d042518fca 0xd04374830906da) (w 0x12742d440758b82 0x940d142558b3a 0x226c2478520804b 0x18ea0d1c3a3073e)) (q (w 0x68a046c08d0116 0x96c127820d0806 0x1d442ee838d06e6 0x1bec44884230d9a) (w 0xca405484f508d6 0x100c35f82d68347 0x68c42388a305fa 0x11ac366838d0ea2))) (q (q (w 0xca437d88910846 0xd7a0d1c0a909ea 0x554109821b026a 0x215c448841d0346) (w 0x2a419482030df6 0x1f8c2d740a989ea 0xde441885dc826b 0x25c26e41a386e6)) (q (w 0x37c10a80da8437 0x93e23586cc842b 0x173a12dc1e50021 0x552146c5a1051a) (w 0x143fb42b3849e 0x1fb40fb801085a3 0x93c109815485e3 0x632109c85709ca)))) (q (q (q (w 0xe141b642fd8786 0xec426043578676 0x8cc0b0435f8852 0xf6433983410d56) (w 0xd7c16b82db07d2 0x15b435e42338d5e 0xdee3a6874886bf 0x84a1bfc3410c29)) (q (w 0x5bc42142138406 0x7c20b7c7dd101a 0x206416b41f182fe 0x1efc38643878f52) (w 0xcce2d883410666 0x1c421c9c46b0b65 0x1e9c37443b7903a 0xc040bf83fe87f7))) (q (q (w 0x145c25582c48603 0x212c1eb440b8a6a 0x10b61da88328833 0x1106150842b0981) (w 0x106a069c14101a5 0x95c10e430f861e 0xe6e1cd84c084af 0x20220dc5530ae5)) (q (w 0x17b42f24081806e 0xe4e1c985e488df 0x18e2106c20d0bc9 0xadc09e4483876a) (w 0xf142018759096f 0xadc15c87570f9a 0x13741da813c89bb 0x4f615b8595056e))))))) (q (q (q (q (q (q (w 0x179226ec5c10b29 0xed425b44f38f92 0x4f615b813d09ba 0x165426ec38700e9) (w 0xab425185931042 0x227409e84b7076a 0x4c42c582b70b12 0x119623285e4827b)) (q (w 0x179225bc2b70321 0x1d4436044f58c76 0x141d580108a33 0xb442f243ab800e) (w 0xffc0be80e085a3 0x11d436c417d8602 0x199c2f243018e3e 0xd061a085e488eb))) (q (q (w 0x17920fbc1f70bc9 0x11842f2447388e6 0x118e23185e488c3 0x11ea1e1c3c30bc9) (w 0x113c23f447b889e 0x146e31585e488ff 0x17921e4c44f0791 0x11742f2445988b2)) (q (w 0x115e22b85e488bb 0x17920ffc44f03fd 0xcec2f2446b88d6 0xcfe19f85e48677) (w 0x17921a4c44f0691 0x116c2f24347868e 0x806227820088b7 0x1792236c46d0bc9)))) (q (q (q (w 0x113c1e345218d52 0x14b636485e4878f 0x17922a7c7010bc9 0x1c842f245518e3e) (w 0x15a638c85e48acf 0x179228ec51d0bc9 0x1c2c2f2452b8a56 0x8b611685e48ae7)) (q (w 0x17922c9c64b0bc9 0x113c3a345958ee6 0x16ae3c985e48b3f 0x17922d9c44f0e29) (w 0x1f342f245b78eae 0x175e3e585e48b93 0x17922f0c7db0bc9 0x19942f245eb8f62))) (q (q (w 0x17e630c85e48bdb 0x17922fdc8310bc9 0x113c265416382c6 0x18363fd85e48997) (w 0x1792191c3230bc9 0x113c23e46198e46 0x18ae3bc85e488fb 0x1792316c7c70bc9)) (q (w 0x1bf42f24631907a 0x16e62dc85e48c6b 0x17922d8c5b10bc9 0x65c2f2458f8b1e) (w 0xbce17985e4832f 0x1792272c4e50bc9 0x21642f241f383e6 0xa5614a85e48c73))))) (q (q (q (q (w 0x212231dc6d90bc9 0x1db42f24647889e 0x1be03785e48c97 0x17922b6c44f0ad9) (w 0x17042f2418d831a 0x72e0e585e48b83 0x17922bdc57b0bc9 0x113c3de46538cd2)) (q (w 0x199637785e48cb3 0x179223cc44f08f1 0x1e442f244438886 0xd1622783448ccf) (w 0x1792101c2030bc9 0xacc2f2408d811a 0x1d603a85e48567 0x179209fc13f0bc9))) (q (q (w 0x113c1a741938326 0x93e12785e4869f 0x17920d1c1a30bc9 0x52c2f241ab8356) (w 0x7ee0fd85e48297 0x1792012c0250bc9 0xbf42f242338466 0xe1e1c385e485fb)) (q (w 0x1792109c2130bc9 0xd5c2f246698d86 0xcce19985e486af 0x1792047c44f011d) (w 0x113c1af43fb87f6 0xdfe1bf85e486bf 0x1792170c2e10bc9 0x1e742f2444f89ba)))) (q (q (q (w 0x19ce43f85e489bb 0x15da180c3010bc9 0xd04185457790da 0x1986330811c8bcb) (w 0x5b621e816d0875 0x208a21ec06d093d 0xec42cf46798846 0xcc216ac2d5060a)) (q (w 0xc4435980750d7a 0x167e2e085b10682 0x16b6098882b0b59 0x84425f827503f9) (w 0x80c319860c8cfb 0xbcc2d884448407 0x56403281b885e7 0x13a4242854507c2))) (q (q (w 0x15dc11d84d30c26 0x15f429a852f0486 0x87c0ca83790b22 0x55c42d856e80cb) (w 0x1942c080af09f6 0x69409184bd08ce 0x10dc0de81d503a6 0xed41d3842b043e)) (q (w 0x10ac2ee871d05ce 0x10ac27e82f309fa 0x13040d2820880cb 0x1c0a0cac42b00ca) (w 0x48c2e088930cea 0xc9419687bf07ba 0x11d438e87b5088e 0x6940d08467032a)))))) (q (q (q (q (q (w 0x196c22087710556 0x10ac2b980650982 0x1dba032c42b0406 0x15540544123865e) (w 0x65603283c7093e 0x584002801f013d 0x1c3c42d8609042e 0x53c0a9821f032a)) (q (w 0x10ac27e83f10246 0x27e0328647076a 0x27e04f84410151 0x27c26582a10579) (w 0x1960328647043e 0x153204fc71b0e2d 0x77419682d70062 0x48e0038061075a))) (q (q (w 0x22720cac1dd0cd5 0x19444a81950246 0xed405b82b90b5a 0x5540bf80e08247) (w 0x86415383d1088e 0x22743db82cd0972 0xae40ee85ad00ca 0x48c08f80b7112a)) (q (w 0x12842ce4123876a 0x2dc0bfc2b7024e 0x68632e811a832b 0x724289867b0875) (w 0x21c2c742038fea 0x1724043c4f3031a 0x15cc04f82d6831b 0x27e1e1872d083a)))) (q (q (q (w 0xb12015c02b01b1 0x6640c342098482 0x85e0a1810a830f 0x118a11dc12b0b11) (w 0x31c04d84810ab6 0x31e087810906ba 0x15602a81430cdd 0x2fc06580f30c36)) (q (w 0x32e15c8003017a 0xb5c19c874b02e9 0x2f405f80550066 0x87202ac2b90006) (w 0x164c10083b508f6 0xbd43aa82b9056e 0x43401a81f105a6 0x14c0aa804f0286))) (q (q (w 0x33402a88970212 0xc05e8143017e 0x1eda01ac0cb0572 0x50c01a80e10d76) (w 0x32c15c8003017a 0x120c184845e806b 0x67c0a2806b009a 0x1360a182cd00a6)) (q (w 0x4ec01f8755018d 0xae41a08521056e 0xadc048403f8286 0x26c0aa817b007e) (w 0x1340a180c9059a 0xd406480cb017e 0xfe15c8003017a 0xa643a187290021))))) (q (q (q (q (w 0xd401f81070572 0x1d44400403581e6 0x136396849e807f 0x118a029c2f10bf9) (w 0x3bc086405583d6 0xa2420d406b8e96 0x9041648209037a 0xb5c1ad844e817f)) (q (w 0xf0c2b4872d02c6 0x3261da8194818f 0x17e2065c33f0ccd 0x41e21a814f07fe) (w 0xb120a1c32d0891 0x17720a2c1170c16 0x4620bac58d06ca 0x216c401417b8c22))) (q (q (w 0x6e416381570512 0x7ae18282d6833f 0x15841dc84510a01 0x80612280a50256) (w 0x1ab210ec4990bd1 0x215416b4243872e 0xdb43e886cf04f2 0x100c1ea82e484f3)) (q (w 0x1d441b3889b0b66 0x173c182821d0c36 0xb740044299893e 0x1c4c31b829906de) (w 0x5cc13c867f0c5e 0x24410e82b70486 0x522121c49f060a 0x1cac13cc1a7056e)))) (q (q (q (w 0x5240d3429980c6 0xb9e3148617057b 0x18bc25480290531 0x104c142865705ae) (w 0x1b4121872b085a 0xbce048821d093e 0xce41ca802905cd 0x1cfc1b886290ea2)) (q (w 0x1b417983c705be 0x1cac10e842d056e 0x127c03180910486 0x244121869b0012) (w 0x90e34d800880db 0xc0a179c7bb0819 0x1d040a481790d5e 0xbcc0308277056e))) (q (q (w 0x2cc1a180630f1a 0x5cc27e83b501ee 0xbfc0d341798e56 0xb6c0a483690c46) (w 0x1cac0bc83c7056e 0x2cc32b83b509fa 0x2407b81730686 0x127c3e18243060a)) (q (w 0x3de0368063043a 0x1b741d383810401 0x2e405983a1069e 0x22b40048343010a) (w 0x21603680f70152 0xbdc303849705c9 0x524198807105f2 0x18439580630532)))))))) (q (q (q (q (q (q (q (w 0x7fa05cc1210b9e 0x1b5c05c40f78422 0x7c00983310173 0x1b404280b501ea) (w 0x48429986a68243 0x1cac15b814900e2 0x1b400980b500c6 0x18424f821d010a)) (q (w 0x127c10e875d01ea 0x18c39580f504f2 0x2140368013016a 0x52633c849e8243) (w 0xfc40082b705cd 0x52409083ad0732 0x4c05d8005043a 0x214010872b016a))) (q (q (w 0xa1407a806300da 0xaf419680b88043 0x1cac05a801f0026 0x195c16b806300da) (w 0x21424f80210d8a 0x87415082a3056e 0x1ac407b8286807f 0x141d1803f0982)) (q (w 0x874010806d0176 0xadc05c40f7810a 0x109420e80b98532 0x1b405a801f0026) (w 0x84362865705ae 0x3dc1da8085093e 0x62c1434121843a 0x12f419686590172)))) (q (q (q (w 0x1415b803f057a 0x2d400f80130176 0xb5c031806d0e56 0x127c01086c50cae) (w 0x87407b83b5010a 0x10c2002c0910242 0xf641ee85e30586 0x229c0b083c705b6)) (q (w 0x82c2e781510a32 0xaec143819503fe 0x13f420a841d0972 0x10b40a4840f056e) (w 0x2440c780f90e4e 0x1400180070612 0x1e22002c21d093e 0x1a0c2304013867a))) (q (q (w 0x55c00883c30cca 0x184c111822503ca 0x1a642fe4021899a 0xb7c00480f90092) (w 0x163c36783710116 0x1f5a01fc0110682 0xdc2024c2d7070e 0xdb2036c2df0682)) (q (w 0x1261c380490676 0x18c42c7835909e5 0xf0c03680490f5e 0xc04239863a8093) (w 0x130c2998154810b 0x2cc1c584f08117 0x88c32f81168173 0x7c16f846e81ef))))) (q (q (q (q (w 0x2cc356401f80da 0xd6003803480db 0x89a090c12f04a1 0xd041d0414983da) (w 0x52e0a5818c82c3 0x185400480ef1059 0x1061a0858f0082 0x240b9c0270925)) (q (w 0x1d2c07785830b82 0x1b3c30d882d025e 0xd04020858f0cd2 0x8740958599023e) (w 0x122422982228083 0x1f141dc41798482 0x1454291864506c2 0x9142c6418b8a1e))) (q (q (w 0xf0c31641958bce 0x7b609885bc834f 0x80602b82b10221 0x852105c1db0895) (w 0xb5a108c0b5004e 0x4ac09e4215813a 0x8e1e18022827b 0x2d4121c0350011)) (q (w 0x186c188831884a3 0x86408280d30712 0x94406c810301be 0xe440178259040a) (w 0x34e08f813d03ae 0x40e04b820102a9 0x2408880d50039 0x34c44b40d580ae)))) (q (q (q (w 0x94c0698154820b 0x4f408f8105059a 0x1ddc3a580d48403 0x35600480270952) (w 0x1d2c068862f00f5 0xd4079810f0212 0x4f4100805701aa 0xd608f8105059a)) (q (w 0x25c03583891011 0x4f408280350166 0x2d43734035823e 0x814018806a81a3) (w 0x22a4004406b8136 0x94c04d80d100d6 0x34c08f813d02aa 0x744397803503a2))) (q (q (w 0x16a01ac0d3006a 0x16e30d80d70d5e 0x6c4177842f05ad 0x334028803d00f6) (w 0x1ba41b683690012 0xadc24e859c807b 0xf2028c127006a 0xdb4059822b00de)) (q (w 0x16a402d817f0682 0xadc0e882cd00a2 0x4f41c88155023e 0x93a01ec127006a) (w 0x2643a140518716 0x16e04180e100de 0x5fa035c4fd0dfd 0xc3fe406f806a)))))) (q (q (q (q (q (w 0xfe40c0801b02ce 0x108c1e184b68037 0x49c155825480f7 0x6c03d83148133) (w 0x16c02883890c36 0xad40eb802f04b2 0x47c093809902aa 0xf401a813d0572)) (q (w 0x189200dc2b700de 0xcec191836907a6 0x1c74224832d070a 0x1bc01e81ad088e) (w 0x4f400d82b703ba 0x19ac30d805a80a3 0x55415a802f04b2 0x6c0ee82b700a2))) (q (q (w 0xae408f803d00de 0x95200dc035027a 0x83c070403d824e 0x13f41a0803108c6) (w 0x137418f861b08e6 0x94c153817f027e 0xd401e813d0036 0x17a00dc2b7023e)) (q (w 0x78c15b81210246 0xb3404d815302a2 0x94c00d8895054a 0x55201ac11f027a) (w 0xae05a87b70056 0x225409e80b30485 0x192444a403d8036 0x85c18b878680a3)))) (q (q (q (w 0x37406c803300a2 0xaa4015803d0596 0x6c44a813d023e 0x10c16b4033806a) (w 0x186c06d802d002e 0x14405a802b00ba 0x47c019810d0222 0xd400d8895027a)) (q (w 0xe2405a87f08057 0x36c17a836e805b 0x1d2c1c4802d007a 0x6c44a813d023e) (w 0x129c090402b8056 0x160a016c01b056e 0x5c0f84033825e 0x1d5412880df06de))) (q (q (w 0x25c08f838b04ba 0x6c44a813d0056 0x4f405a803c802f 0x208430d8668807b) (w 0xed425f847f0022 0x7f401e8017013a 0xac04b82b9056e 0xcc44a82ad006a)) (q (w 0x5e09e801b005a 0x6e03c831d00e1 0x186a015c049007d 0x170444d87e702e6) (w 0xdfc2fd8017023e 0x1d2c1c4889a805b 0x5c05b85fb005a 0x2dc254874a805b))))) (q (q (q (q (w 0xb2019c0171136 0x2dc07a80358122 0x126c020403d802e 0xc1f282a30866) (w 0x5c44d80b5016e 0x16401e810f0122 0xcc016811f0c36 0x5c44d87e7016e)) (q (w 0x55416e8680805b 0xce02c805705ae 0x274019801d00e5 0xb410880db01be) (w 0x2dc3f380b5004e 0xb600b811f1136 0x226a019c0170fcd 0xce00b8033004e))) (q (q (w 0x10424d83e30865 0x222418d80030982 0x37c0bb8155034a 0x12a416b801b0422) (w 0x2d406d809d003a 0xb405b889b0066 0xecc08f80170fce 0x36c04e84a905ae)) (q (w 0x226c019811f016a 0xd200dc017016e 0x188c30480b71066 0xb444d801b070a) (w 0x11c4020401b802e 0x1c059834301de 0x7600b80b71136 0xb42016c6cf05ad)))) (q (q (q (w 0x6ac00440338166 0x1274251801d0866 0x5c04880b703da 0x11443d401d8036) (w 0x1d2c00480310b62 0x58429086d300da 0x6c08f80f50682 0x5c3f380b71136)) (q (w 0xa6c0844035803a 0x7fc143403d8136 0x3c40c4803f8576 0x15c14f821b0012) (w 0x7400d811f02a6 0x5c3f380b71136 0xf401f4041806a 0x6ba01fc11f003a))) (q (q (w 0xfc15180438932 0x2dc0788035000e 0x1e00b801d1136 0x7424d842d035d) (w 0x12c2198017016e 0x5c00e8007031e 0x8140bb80a2800f 0xf40858155005e)) (q (w 0x2407680b3012e 0x7400d811f000e 0x5c3f380b71136 0x7d400940078082) (w 0x12b401782d702aa 0xa3c07680b3012e 0x13c02c80090c36 0x2dc3f38041000e))))))) (q (q (q (q (q (q (w 0x6c00b811f1136 0x52c05e4007803a 0x14c1da813e8027 0xb3c2344017893e) (w 0x25404982ed061a 0xee43f5868f0916 0x157c06180c5077a 0x141c32884d70c8a)) (q (w 0x4424f81e50446 0x194a00dc381048a 0x20200ec2131016 0x1b5408d826b01fe) (w 0x15842b2834b09ce 0x18ec2338489076e 0x29c125800d066a 0x14940bc8360801b))) (q (q (w 0x5a2017c613099a 0xd626b84d10a1e 0xf623982af1029 0x179a01fc0af0b5d) (w 0x108c31a40418b22 0x1e2a022c38f071a 0x13241e0404b8c42 0x2bc02485dc809f)) (q (w 0x2fc2d740518142 0x822029c5cf0bce 0x8408b851104d6 0x8540be40598202) (w 0xe1c1e186650e6e 0x60c212847480b7 0x55c0ad81b502aa 0xebc196405d83e6)))) (q (q (q (w 0x15e0a0805700ee 0x14cc40b885102a9 0xca202fc53f09fa 0x1a4c2dc406d813e) (w 0x13cc11887c30cca 0x1be1e18049003e 0x504394887d00b5 0x9a414681bf076a)) (q (w 0xf0c371864b04d6 0x14c400c80fa80e3 0xc9419580030bc2 0x17dc17087370dea) (w 0x145430e864500ba 0x179c03887f50a1e 0x1b8c1c3864b0bc6 0x1b403785dd0652))) (q (q (w 0x6604883c30b7e 0xde400c800d0b19 0x2442f3806f0bba 0x17741bc8058801b) (w 0x16bc161818d00a2 0x179c03685e3001a 0x3604883c30b7e 0x173a00cc09f0fc1)) (q (w 0x53c0c8400d801a 0x57c39b86f5020e 0x1bc3c18009060a 0x69a028c3c30c96) (w 0xf0c296833f05fa 0x86010851080b3 0x1440af86e300b5 0x186413140518786))))) (q (q (q (q (w 0x16c2ad879f02ba 0x69c1e186e3070e 0x4c4006405180a2 0x1761da87e080b7) (w 0x24402d80190b79 0x6402887e08033 0x1ca42db8009004e 0x2dc2de811f00ba)) (q (w 0x16c00687e71136 0x167c224400d8122 0x661a083b50e4a 0x52006c00d1121) (w 0x5616d85b10466 0xc3a028c58f0bb9 0xb04402843f033a 0x16e1ef82470492))) (q (q (w 0x64202ec0bb008d 0x4ec32d84bb08ae 0x224c2d387a3076a 0x1742c7406d886e) (w 0x1a2c08a818a80df 0x1782038c0e3058e 0xdea03bc6c50aa6 0x4418583b508b6)) (q (w 0x1c40de80770b4a 0xc0d1806f0bba 0x39425180e3008e 0x81a03bc27104d6) (w 0x107434b84c108ae 0x38c03b806c80f3 0x1b619480e50946 0x1c203bc5370589)))) (q (q (q (w 0x91c124814d039a 0x177c1ef84c700ee 0x68c00585dd0bc6 0x3a4071804700de) (w 0x9c413585e701ce 0x16fc048800d00da 0x28405780508017 0x166c036c69f00a3)) (q (w 0x904036406f90d6 0x16ba036c60506a2 0x4d429485170412 0xcd42ee85e706f2) (w 0x1b41da813b02c2 0x9bc135800b00de 0x24407185bf01ca 0x1b613381448017))) (q (q (w 0x1be20e874107f9 0x13f43df8079073d 0x15cc2a9885d0286 0x9a41634071883a) (w 0x1c4448407787e6 0x137c2878077037a 0x11a03bc0910232 0xe9c146864d0346)) (q (w 0xcb40aa808b007a 0x15cc0de81db03aa 0x179c448841d00e2 0x2c2df80770e56) (w 0xb201ec00d0122 0x1741ab84a900d6 0xd042f382e50076 0x17624885e2808f)))))) (q (q (q (q (q (w 0x19ec287805b058d 0x9ca02dc4e309be 0xa2c0c287f50a16 0x204c27f814d03de) (w 0x92402d8117015a 0xec0d1854b048e 0x179c2f185df0392 0x87c02385dd00ba)) (q (w 0xf444885bf0946 0xca4048800b001a 0xd04199806e8077 0x1634035861a807b) (w 0x28405286690d9e 0x16bc12085bf00da 0xfc03640478682 0x17742d785bf0586))) (q (q (w 0xec00585e7008e 0x3ac2ee40478122 0x22640c681e50482 0x16e1e288930022) (w 0x95429a85170a19 0x17041d383b30772 0x19a41b9861b060a 0x2bc05285dd0b32)) (q (w 0x16ec120806d0142 0x16c02385cd0c0a 0x244006800b0076 0x17ec004400b864e) (w 0x4c400585ce801b 0x11dc196400b8b9e 0xee20e86370f32 0x82c0aa875b1085)))) (q (q (q (w 0x187a023c3e70352 0x11c19681f90706 0x11dc16b404787ce 0x8f40e782c880b7) (w 0x1ae1c6858c80bb 0xe8a036c3730425 0x165432740778ac6 0x190a03cc34108d6)) (q (w 0x1ee1a0846b0b2a 0xf9c01d83c9008d 0xdbc19c87d28077 0x20630d804786da) (w 0x284057802b0bb9 0x5740aa408b8122 0x16dc394813f0012 0x20a049c3b50ec6))) (q (q (w 0x6540a38031010a 0x15241958335046e 0x24c3f486e10da2 0xb5c1bc873702ae) (w 0x63437185dd070e 0x22441e18059013e 0x24404585e70652 0xae42d780a90572)) (q (w 0x22e23687048107 0x2561f483f50045 0x8dc232879f01bd 0x55c113822503ca) (w 0x17ac16b87370062 0xc61e18309060a 0x44c13782710a05 0x26600385dd015e))))) (q (q (q (q (w 0x198408e826d0375 0x1cdc049888c8137 0x16419486e305ae 0x24444783c30106) (w 0xf0c04a40938572 0x16439682d6812b 0xe44081409d8786 0x4432083b503fa)) (q (w 0xafc2e285fd002e 0x8ec44582b9023e 0x20c049812f0aea 0xc429387e2802f) (w 0x2bc2a88077066a 0xe440aa40318786 0xab409f876300ef 0xc6018809f876a))) (q (q (w 0xbf43c1839d034d 0x2a42e580310d26 0x1c2ee811f00b2 0x4bc2ba82b90b5a) (w 0xf0c041888b0476 0xc60498091002e 0xc40ee88670139 0x15d404882b9002e)) (q (w 0x5e0498083025e 0x79a018c3b50eb1 0x16627681c50382 0x177a041c0e300a1) (w 0xf7c28240918be6 0x20fc2f3804f044e 0x24403485e30bbe 0x9c4041826f0152)))) (q (q (q (w 0x100425080e901ce 0x186c0188598809f 0x1d2c2e086ff0806 0x20bc17140318682) (w 0xd0433486cf0062 0x5c15c8051031a 0x2bc2ee80a1014a 0xc6447849d0942)) (q (w 0x178c13680590bbd 0x26c113806900ce 0x13e427084cd107e 0x13c018811709c6) (w 0x16bc00b888f0572 0x21dc03b40318572 0x15ac1da82ad10e6 0x17cc14b85590cee))) (w 0x47c00b812f0132 0x16b400385dd015e 0xc408980e30572 0x27c27104de))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(2,14429347855),(3,1761313),(5,16644571322),(6,972895726811037810),(7,15704932439),(8,1917106),(9,68312241727916948677771378),(10,5132046386646207308121320438808690),(11,15503728826),(12,9335137987016541839474),(13,70726624807237218069585942),(14,1139547610426310770),(15,1058472920454586482),(16,97024819964834275916177430),(17,8671014676762847412338),(18,9187537018878160076914),(21,127008022642802),(22,968390482211733654),(23,1042382087327481035551121268758),(24,1080970025923731488),(25,1035946122064060530),(26,8702173809157704125690484762001418),(28,747734221765796387574675292166),(29,9335174030110902853747),(30,626472622171607642006491365490),(31,12214525975),(32,1585403414450987040),(33,138551350943777),(34,9335174026811428511858),(35,1040450275608461462),(36,1058472920454709362),(37,3209985700643714891790),(38,132506319429747),(39,1080970025923731483),(40,84670046199831),(41,792358098851404558506376216608),(42,9150580471538992431218),(43,72844163912380725442257038),(45,1139547611365736648),(46,11806425149669825126432),(47,76473450484247543483302033),(50,139104395567159),(53,136903761952792),(54,1139547609687277657),(55,626472622171607642006491906256),(56,9335137998012329361522),(58,1058466873208397938),(60,1139547611097391218),(61,1139547610359193714),(62,86448526675474819022266387),(63,34456525938062699905761286),(64,1040449725114032278),(66,9150643533480057020530),(67,124259243548786),(68,128655411044499),(69,1121513417552896114),(70,1139547605325471858),(71,950359589014364275),(74,8892389116447519326322),(77,2176963519569698406414),(79,76473228929620988803555442),(84,2039994),(88,128657626120331),(91,12886179873),(92,136903627317395),(99,1085496718316462194),(100,139103052914721),(101,136904366006386),(123,2066283061724913549334),(126,1139531665762771132),(146,138548934615101),(148,292764215570276366),(150,35737886179345),(153,139104932790464),(154,1540331134025130066),(155,1572897),(156,562998336295469085),(157,139102315061402),(161,1085497266796888209),(164,11437499269896189689875),(165,1017931725500735602),(176,120960708722802),(177,134155586953330),(178,4169256925423013724174),(180,53174921293816300060066955865673089034),(181,33853797224871844670505009),(182,7464223873909382567510261274902572),(183,9187564045975429071030),(186,1288147151373213722),(189,2398328957551801221134),(195,10994750418568285085706),(201,9335174018562608398450),(203,1139534963089514610),(205,139100906021032),(207,53175245745567444087558085030015401998),(208,3247018815222586720270),(218,1360149214235279398),(227,35738154614801),(229,8523368657785053610098),(240,136901614207129),(245,129206845006024),(251,102816485367922),(253,134152969150578),(257,4169450606597081890848),(261,1085494517749325969),(262,9335174026812032729202),(265,1139547609688113266),(270,2064499),(276,235851418894368),(278,9187564045425673175154),(279,9187564043226314383574),(282,76171514199766513923932342),(294,9335110968719057592490),(295,1139547609419292786),(299,75264635128894884081246356),(301,1916979),(317,16107700273),(328,1842040971433844776),(330,120958829617266),(331,1035927979517337616),(345,9335174016363585175666),(353,136352328237113),(362,1139539912703975539),(368,8671010163816297185394),(369,1035946125889290374),(370,9150666050924544794656),(372,59822521789457141373682874577469112358),(373,75264524642103368145567896),(376,15705006261),(381,138554170146849),(387,5131994359914411147643331310567456),(396,114912522731674),(404,2064570),(406,132505379938449),(411,1058458625931436205),(416,14430134386),(418,963881381267652723),(419,14161174642),(420,963886882650996851),(422,2398346971950981890080),(425,139102516641946),(431,9335169526511544508531),(437,864792845160382608),(454,136903761952921),(457,1139547608681250930),(461,1139540461721452699),(468,1116998272919207993),(469,15705006227),(477,1139547611097555148),(481,129208120270962),(483,15436898419),(486,9187523510829668024489),(487,13208413754460270542886),(493,819740354534367366),(497,129206643695786),(498,1058466872469971101),(507,508942495712067609),(509,76171477238713925323776114),(517,13023964330318157512736),(520,292764215570382873),(523,37783101318056363772248104),(524,1044962122311057585),(525,1139543212648005808),(528,8892389092256384262289),(531,1860035030454779959),(540,9335174029561348718773),(542,139101979762803),(545,1121514514984001650),(556,134705409581170),(557,134704335839346),(558,124808731189362),(565,139104933027954),(567,1058472919313989746),(568,1139526167331815457),(572,9335137993614417010803),(574,9335169523759611019379),(575,1117027411990839411),(583,117659959230487),(591,1917043),(594,1783493629810917434),(596,118210990121095),(600,37783396393906147640672288),(602,138554170064950),(610,164380478373928),(614,3449143),(615,2064618),(617,3547439),(618,3449113),(620,3547417),(621,138555110015096),(622,1139540460714762354),(623,3383583),(626,1139547609419415666),(627,3547423),(629,11806425149669825052697),(630,1360143716006101034),(631,3252579),(633,124259243802738),(634,1139547609016713330),(636,3481903),(638,16980353224),(644,3547447),(651,3547457),(652,9335174015815440072885),(653,842271545871089778),(654,124259646742642),(655,11437274089914821189654),(656,118211057238130),(657,3383639),(661,124259109585010),(662,124259109388402),(669,3383655),(670,3449191),(676,2066283055127843782678),(679,9298276030116244635762),(682,1085496717980688557),(686,596758433233301074223644999712),(689,9298240006267967611082),(691,1139534964968824946),(694,1139547061341495411),(696,8855301946574799339608),(697,139104060350578),(701,76473745650164368942637170),(702,4464634533977860276256),(703,131954281414705),(706,1121528814205796521),(707,1139547609419391129),(711,118207835979890),(715,136353804386393),(725,111063224967282),(726,12214255649),(730,7083801952274027298830),(737,1585388572990169120),(739,34154552733074675485425696),(747,124259243827314),(752,1139522869333803122),(754,1053960520640577650),(758,1139547610090455154),(759,14362542169),(762,1396163716999208998),(764,8671014676764995158130),(765,118761685311602),(768,5313054137185949073440),(769,76473745668169972097417368),(774,1139547610761625714),(775,36574286156372784414244886),(777,3449209),(781,119311441690777),(782,3383599),(787,1441214007528063008),(789,1121511768487010418),(796,9335174026812368273522),(798,1139543212648317130),(799,2398346971950310670350),(808,3383607),(810,1445703312900284454),(811,139102651064474),(817,2892119),(818,1058473471284396146),(821,1139543210634641553),(822,2398328957551801188366),(824,216193674982375438),(825,1121515066619011186),(829,3481969),(830,9335151500564605853842),(834,1693419988129865753),(835,9335174030110903435433),(836,9150639008432972570679),(840,1612345298024710199),(842,1139543212648317098),(844,139102315430088),(845,118211057508499),(846,1445686270402904086),(862,1139543212648243404),(866,139103993176218),(871,118211594494102),(872,3247018815222586753046),(873,14094540954),(877,2066283061724913516558),(886,1288077325875019802),(892,1121530463808970968),(895,129207381934285),(899,129206710657163),(903,1121528814205984976),(915,129207381745803),(917,1179663),(918,132506923581645),(926,118211593429015),(935,1121528814004502732),(936,136903762043084),(949,864788446711185552),(954,515041091276016255618669183112),(959,819738705199775883),(965,1288077325875019790),(966,1139539913509134509),(972,9335174031760506552529),(976,562998336295403549),(988,139102315413658),(993,98416425255046),(999,1040455772025569414),(1017,3209985700644520198158),(1018,1441214007528095776),(1030,1121528814205984944),(1031,1139547610761617589),(1035,132503232192657),(1042,132506923409578),(1044,119311374590104),(1051,139101174472872),(1052,136903225057464),(1055,15436529703),(1056,34154552728568325870919702),(1057,9187564043226314096808),(1064,9335137998015349260457),(1075,1085494517279621265),(1080,3210026233591258021926),(1088,136351656190009),(1089,1121530463137374361),(1092,98967926169768),(1095,1916987),(1101,12886147105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568089,get4 s2568089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x5c14b872b0135 0x16b400385dd015e 0xc4097804f0572 0x163404f85a0802f) (w 0x49c09580170652 0x5e44780310942 0x74c41b84dd02a9 0xca420e807103b2)) (q (w 0x5e00b888f0942 0x1a4113807f0449 0x16fa018c03702b2 0xc408d4017802e) (w 0xc62738509022e 0xde1f6805b0929 0x1ba027c2d9079d 0x15cc01e8341065a))) (q (q (w 0x1cf4348403d883a 0x564328853b044a 0x22c3a7849680b3 0x107c0a1405b871a) (w 0x16342bc805b0116 0xe3401b849680df 0x1c61f783cc806f 0xd2203bc41502d9)) (q (w 0x4ec0868355012e 0x1d44175407f876a 0x10a43438171006e 0xf5c0b788430832) (w 0x5c005408387ce 0x5e132800b8152 0x2a045c2b70015 0xa74005409183ee)))) (q (q (q (w 0x25e0c7800a8127 0x2a04cc51b0015 0x3d4005409b81f2 0x27e13e800a813b) (w 0x2a051c2870015 0xaec00540a78546 0x2b6140800a8153 0x2a059c2830015)) (q (w 0x9d400540bb850a 0x30e13b800a817f 0x2a062c2a10015 0x1c9c00540cd84fe) (w 0x34e00b84a481a3 0x2a06ac5ab0015 0x1c1c00540d7901e 0x36e315800a81b3))) (q (q (w 0x2a06ec1970015 0xcdc00540df852a 0x600b800081c3 0x2a072c4210015) (w 0x66c00540898112 0x3a63c6800a81cf 0x2a075c5550015 0x7ec00540ed85e2)) (q (w 0x3c61d5800a81df 0x2a079c017030d 0xf9400540f5887a 0x2e34d800a81f3) (w 0x176a00bc0170061 0x22018c49b0482 0x3ee1a0814b07f6 0xb427e80fd0d31))))) (q (q (q (q (w 0x147405840fd8d9e 0x58c1a080fb0902 0xde42f340b18bae 0x17d207fc5dd026a) (w 0x1a22080c5090586 0x195416240318062 0xd1c02a80de8207 0x37e04e80b680ab)) (q (w 0x4161a284a90011 0x414083c2e50b9d 0x3fa005c0970016 0x2c2ee80410cc6) (w 0xe941d380c9066a 0x11fc16b8407097e 0x30c362835308fa 0x6d2005c49f0116))) (q (q (w 0x2c10e4041907e 0x143c16186268017 0x22c2e780410c3a 0x22c2e740c98bc6) (w 0x90441f816481ff 0x21c2084c5e7020b 0x140d985dd0586 0x724064808b0212)) (q (w 0x3262f185af01fe 0x23c05180a7016d 0x2c04580c908e2 0x1ac099400b843a) (w 0x20fc24f86c507ee 0x16bc07f800b0116 0x66426280f28017 0x2e00585e280d7)))) (q (q (q (w 0x23e0f482390441 0x1fa005c00b0439 0x226c00380b7014e 0x30c23e4007823e) (w 0x8741e38695083a 0xeec2f4407f893e 0x1fc24f8499009a 0x522005c00b078e)) (q (w 0x143c029404d8156 0x35c276808b0c3a 0x87434a841d0306 0x13c2ec4053893e) (w 0x162c30d858706de 0x1464440404f8baa 0x177402782c9046e 0x294057853d0a1e))) (q (q (w 0x22c27b861d0142 0x87436281b90ce2 0x4ca027c49f02b2 0x21c4161807f871a) (w 0x178c2e783f70b1a 0x13c00285dd0116 0x56424f821d0d8a 0xf1c00585df00a6)) (q (w 0x874049841a809f 0x7242f14053893e 0x2c02980ff0157 0x2e2d7804f037a) (w 0x13e005808b0085 0x2c027808b000d 0x18f4066839a8017 0x1032027c695083a)))))) (q (q (q (q (q (w 0x41411c829300ee 0x189c3fa81c90306 0x17c42e885a30082 0x143c27184f90cf6) (w 0x9ec0dc404189be 0x274020c04102b2 0xf1c10e804f0116 0x177437684e309f2)) (q (w 0xe2029c00b01c6 0x72402e808f009a 0x178c2e7883f0fea 0x13e4287805300d2) (w 0x138427184df099a 0x22c07185dd0dda 0xf1c005821d009e 0x1363a881328073))) (q (q (w 0x46427184f90081 0x2740718039000a 0x2c10e804f0116 0x2e24f85af078e) (w 0xe62b6835f008d 0x214420d809302a9 0x13e4287819f037a 0x46c020c4e309be)) (q (w 0x107403280390142 0x1774020878a8073 0x173c20e80650072 0xe624f800b0116) (w 0x2c01c805f0e55 0xe624f841d00ca 0x20e416b80c307c5 0x77c1b5847708f2)))) (q (q (q (w 0x1c3c1f3803b0f32 0x107401c8083101a 0x2c24f808b00ca 0x28436280808073) (w 0x5ec2da858d01c6 0x22c13d82c30252 0xee005849f0072 0x1224243837d02d5)) (q (w 0x189c22881e90bfe 0x184c05787f30cda 0x1e2c26f850f09c2 0xf2c01d85dd1102) (w 0x22c2e780390016 0x2bc1bc802e8077 0x1416485dd0a22 0x173c13d85e70586))) (q (q (w 0xbe01c808b0076 0xbc04580f50099 0x8dc01b858c8077 0xb5405581290592) (w 0x17743c584df0a1e 0xbc01c849f0076 0x2e04585cf0016 0x21042878455084d)) (q (w 0xe34057858d09d6 0x4cc16a85dd06e6 0x2c2e785e3000a 0x127c0458039005e) (w 0x10e2002c21d0b5e 0x2a4002400b8126 0x1406f8006800b 0x1604580050086))))) (q (q (q (q (w 0xd32003c4090145 0x8d2017c1c9107e 0x147c2c640378106 0x9340514039907e) (w 0x36418480d108ba 0x8340778009012e 0x180a01dc00508d6 0x19b431f82370512)) (q (w 0x226c235872b0afe 0x26c0044041800a 0xee002803b011a 0x10141d2845d0145) (w 0x10e23584bd0806 0x1842bd82f70ee9 0x31405380e70566 0x178401480430126))) (q (q (w 0xe00180050d8a 0xe9c12783730ae1 0x11ac30184bf04c2 0x13d405f800501b6) (w 0xa6002863900f6 0x38c1cc806d0da1 0xec01483350006 0x177424785cf0082)) (q (w 0x226c31c820d00f6 0xe640514003800a 0x12f404880db080a 0x93c10980e704c2) (w 0xa6106846b09ca 0xa400188290d79 0x14054863900f6 0x21c02a80068007)))) (q (q (q (w 0x163c06c80bd0f86 0x1e00283410a42 0x4e1e180130091 0xe2003c003000d) (w 0x142c785af0142 0x173c313850f0ca2 0xc1d48007003e 0x1e00285e31136)) (q (w 0x4c1ed834105c5 0x177a003c007000a 0x34c27783c100b2 0x143c00283410b5e) (w 0x1c00f85cf0c4e 0x129c20080050bc6 0x1e44d80030752 0xd8c29481010b5d))) (q (q (w 0xb843e7815705b2 0xa62ee80050786 0x179a01dc89b020d 0xd8c291855f0916) (w 0x199423783dd05b2 0x374074815502ba 0x165c01d83c30052 0x1400385dd091e)) (q (w 0xf2003c0030752 0x7c0094029800a 0xa600280290027 0x179c2b9832d0ab9) (w 0x165c2e7812d0af2 0x1c20e8029091e 0xc1d480051136 0x1e41f83f68007))))))) (q (q (q (q (q (q (w 0x2001c0a90005 0x17a40ba807d0272 0x137c26a858d0bde 0x143c288806700d2) (w 0x123c0e486270cda 0x8fc2d740018bc6 0x173c00080298b1a 0x226c00280130006)) (q (w 0xec117822c8077 0xee00280130786 0x644d80010b9d 0xb4c0aa83eb0bf1) (w 0xf0c075854f010a 0x13640b4858c807b 0x14a4033851709ce 0xf419a83610342))) (q (q (w 0xea42cb80010b9e 0x1774001889b0076 0x60028013091e 0x8c01283ed03d5) (w 0x84313401380e2 0x173c2f185af0bce 0x1c2d74021800a 0x178c00085cf0b1a)) (q (w 0x151c34282e8800f 0xb1414884ab0a72 0x70c2a185650a1e 0x89420880170ca2) (w 0x20fc2ef85e9014a 0x1004002858d0b5e 0x2ec4124023886e 0x961a0858f005a)))) (q (q (q (w 0x226c00380290045 0x2a400180010b9e 0xe24d85da8003 0x1682003c25b1081) (w 0x3b400d88170032 0x1c2f180790bce 0xa4052812d0af2 0x66002858d0b5e)) (q (w 0x19ac43380b30bc1 0x3b42bc85e3102e 0xa40968007001e 0x1774247858d0b5e) (w 0x226c00080050032 0x2243bf40078b9e 0x3e071858f0bca 0x1e0038001099d))) (q (q (w 0xa4052800f0a91 0x142c685af107e 0x1c2e7889b0002 0x194403380348003) (w 0x17bc01c804b0a0e 0x16342d7883f0052 0x1c00085dd091e 0x605485cf1136)) (q (w 0x170a003c0bf0725 0x2007c3070a6a 0xc4c2b140018116 0xe2c03a80c70396) (w 0x141e180cb0002 0x2a431c80cb0026 0x262009c0050786 0xd04279801f01b2))))) (q (q (q (q (w 0x8200cc0050786 0x2cc295401b8586 0xfc00d401f8a5a 0xb5a00cc0190bba) (w 0xf0c00f872d012a 0x2a40098019000a 0x39c212860c8027 0x14339824f0566)) (q (w 0x400280450002 0x2e406c80088033 0x1400084430682 0x7e41f88708037) (w 0x7242d087a10bd1 0x105c10140218b9e 0x125c1ee85e9024a 0x7c11b823d0472))) (q (q (w 0x840e4837706ea 0x178a011c5e30b9e 0x177401183730042 0x16bc00980190036) (w 0x12bc035802e8043 0x5c03385570876 0x20fc2ef85e90ce2 0x8f411c849707ba)) (q (w 0x173c0e4801f046e 0x177400c80050802 0x1774057801b0026 0xecc07c40238036) (w 0xe3401185e28053 0x16bc00080210052 0xc6405d840e8043 0x41c6838f0636)))) (q (q (q (w 0x76c44488248047 0x15e411b806f00b6 0x20fc09281c70206 0x2bc00080c1000a) (w 0x552016c01b0bba 0x15a017c29701ca 0x12c0f0857900c6 0x8dc12f812d005e)) (q (w 0x1404e802900b6 0x6c2ee80af0002 0x1433985cf005a 0x2a401080190002) (w 0x18c0db40198026 0x33c294807309a6 0xc840138257026a 0x6f43b5848d066a))) (q (q (w 0x111436983a302aa 0x30c00485850892 0x60c04b80ad0176 0x209407080d50046) (w 0xdcc1c6841f060a 0x6c2ee80050002 0x642d7401b8152 0x6605480210036)) (q (w 0x141a080d90019 0x1a441148540801b 0xefc05a837105b2 0x1a641d380fb0012) (w 0x186c1c483050dfe 0x3642ef800d06e6 0x400283410066 0x7a006c0130032)))))) (q (q (q (q (q (w 0x17742e781c90586 0x64009800d0bc6 0xe14012400d8b5e 0x36400485fb016a) (w 0x400283410066 0x106c25585e88013 0x6f414485650912 0x7c081801706f2)) (q (w 0xb0c41f85df0bce 0x177405780050b9e 0x4c00c800d0012 0xee4205857c8013) (w 0x242d7400d8962 0xde400640098152 0x2609b8008801b 0xe3444183b10325))) (q (q (w 0x14005801d08d6 0xb22005c4cf0002 0x1b4c1c640138d3a 0x116422e80b30df2) (w 0xdc00880050002 0x1c03f400b8016 0xf1400285ed0002 0x6004800b099e)) (q (w 0x284003c2c30025 0x142f1802b0392 0x724003400b83ca 0x178c057801103ca) (w 0x173c008800b0bba 0x1e2d780090002 0x2fc32b80150f71 0x2e00283410166)))) (q (q (q (w 0x180200ac32d0415 0xd4c2ee80150586 0x2cc05f81550016 0x2400880ed03ca) (w 0x16bc003800100ca 0x2e01884da800f 0x1e0038009099d 0x284028809f01f9)) (q (w 0xb0c41f85c6802b 0x584259844c8033 0x38c0de83dd065a 0x3dc009860f0e56) (w 0xb0c41f85e70db6 0x7940b184670ace 0x241e2800509e6 0x13cc2b38341002a))) (q (q (w 0x4e00483c5000a 0x79400980190bc5 0xf1400284f30b9e 0x4e00380090002) (w 0x179c00b8379001d 0x440f285df107e 0x17742e780af000a 0x400380090026)) (q (w 0xc2e9400f8b5e 0x2c00685e88007 0x177425a800309b6 0xf14002800f0162) (w 0x2a400080070012 0x11c422d867c8003 0x44078809d076a 0x2400280b705f6))))) (q (w 0x4580a90002 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h39 h48 h55 h59 h61 h79 h95 h97 h103 h109 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have good : Claims4 f s2568089 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1287 u81 81),Z2700,Z4164⟩,⟨(R u1 Z424 1),(R u95 Z1484 95),(R Z3017 u114 114),(R u1 Z424 1)⟩,⟨Z702,(R u98 Z1841 98),Z3572,Z702⟩,⟨Z1021,(R u48 Z2242 48),Z3916,Z1021⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1363 u31 31) u59 59),Z2783,(R u65 Z129 65)⟩,⟨Z512,Z1535,(R u63 (R u61 Z3137 61) 63),Z512⟩,⟨(R u15 Z778 15),(R u98 Z1949 98),Z3706,(R u15 Z778 15)⟩,⟨(R u82 Z1107 82),(R (R (R u109 Z2325 109) u111 111) u125 125),(R (R Z3949 u39 39) u103 103),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1401,Z2898,(R u65 Z231 65)⟩,⟨Z565,Z1617,(R (R Z3227 u125 125) u128 128),Z565⟩,⟨Z814,(R u109 Z2102 109),Z3791,Z814⟩,⟨(R u23 Z1186 23),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4054,(R u23 Z1186 23)⟩⟩,⟨⟨(R Z298 u66 66),Z1441,(R (R Z2960 u123 123) u125 125),(R Z298 u66 66)⟩,⟨Z617,(R (R Z1794 u97 97) u103 103),Z3463,Z617⟩,⟨(R (R Z964 u81 81) u87 87),(R (R Z2193 u47 47) u59 59),Z3860,(R (R Z964 u81 81) u87 87)⟩,⟨(R Z1230 u87 87),(R Z2670 u50 50),(R (R Z4109 u39 39) u103 103),(R Z1230 u87 87)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1305 18),Z2745,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z447 65),Z1500,(R (R Z3094 u59 59) u64 64),(R u65 Z447 65)⟩,⟨Z718,(R u109 Z1898 109),Z3579,Z718⟩,⟨Z1057,Z2258,Z3924,Z1057⟩⟩,⟨⟨Z174,(R u95 Z1368 95),Z2793,Z174⟩,⟨Z522,Z1540,(R u61 Z3183 61),Z522⟩,⟨(R u15 Z783 15),(R u48 Z2028 48),Z3724,(R u15 Z783 15)⟩,⟨(R u82 Z1115 82),(R u48 Z2342 48),Z3960,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1412,(R (R Z2909 u119 119) u128 128),(R u65 Z238 65)⟩,⟨Z594,(R (R Z1631 u31 31) u64 64),Z3327,Z594⟩,⟨(R (R Z826 u79 79) u112 112),(R Z2114 u97 97),Z3813,(R (R Z826 u79 79) u112 112)⟩,⟨(R u23 Z1191 23),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4062,(R u23 Z1191 23)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),(R u61 Z1456 61),(R Z2990 u50 50),(R u23 (R u15 Z317 15) 23)⟩,⟨(R u15 Z632 15),(R u34 Z1802 34),Z3488,(R u15 Z632 15)⟩,⟨(R u18 Z982 18),(R (R Z2217 u111 111) u123 123),Z3868,(R u18 Z982 18)⟩,⟨Z1239,Z2679,(R (R Z4113 u39 39) u103 103),Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1323 82),(R Z2751 u125 125),(R u1 Z101 1)⟩,⟨Z455,Z1513,(R (R Z3118 u123 123) u128 128),Z455⟩,⟨Z723,(R u98 Z1932 98),Z3616,Z723⟩,⟨(R (R Z1070 u81 81) u87 87),(R Z2270 u112 112),Z3934,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨Z185,Z1381,(R Z2802 u114 114),Z185⟩,⟨Z541,Z1546,(R u61 Z3187 61),Z541⟩,⟨(R u48 (R u15 Z787 15) 48),(R (R Z2058 u103 103) u112 112),Z3762,(R u48 (R u15 Z787 15) 48)⟩,⟨Z1126,(R u109 Z2363 109),Z4039,Z1126⟩⟩,⟨⟨Z276,Z1430,(R u61 Z2919 61),Z276⟩,⟨Z605,(R u98 Z1735 98),Z3337,Z605⟩,⟨(R u82 Z907 82),(R u98 Z2148 98),Z3829,(R u82 Z907 82)⟩,⟨Z1222,(R (R Z2620 u55 55) u59 59),Z4073,Z1222⟩⟩,⟨⟨Z400,(R u61 Z1467 61),Z2997,Z400⟩,⟨Z652,(R u98 Z1827 98),Z3496,Z652⟩,⟨(R u82 Z998 82),(R (R Z2222 u111 111) u123 123),Z3896,(R u82 Z998 82)⟩,⟨(R Z1260 u17 17),Z2690,Z4154,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1331 82),Z2768,(R u65 Z125 65)⟩,⟨Z489,Z1529,(R u63 (R u61 Z3125 61) 63),Z489⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1942 98),Z3620,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u18 Z1083 18),(R u109 Z2309 109),Z3939,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1395,Z2878,(R u1 Z206 1)⟩,⟨Z554,(R u127 (R u95 Z1586 95) 127),Z3223,Z554⟩,⟨(R u48 Z793 48),(R u109 Z2091 109),Z3774,(R u48 Z793 48)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z4048,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨Z288,Z1437,Z2947,Z288⟩,⟨Z612,Z1746,Z3439,Z612⟩,⟨(R u23 Z935 23),(R u98 Z2157 98),Z3847,(R u23 Z935 23)⟩,⟨Z1226,(R (R Z2645 u119 119) u123 123),Z4077,Z1226⟩⟩,⟨⟨Z404,(R u95 Z1476 95),Z3004,Z404⟩,⟨(R u109 Z664 109),(R u98 Z1837 98),Z3540,(R u109 Z664 109)⟩,⟨(R u82 Z1008 82),(R u48 Z2229 48),(R (R Z3906 u39 39) u103 103),(R u82 Z1008 82)⟩,⟨Z1277,(R Z2694 u114 114),Z4159,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1290 18),Z2732,Z4166⟩,⟨(R u65 Z434 65),(R u95 Z1485 95),Z3071,(R u65 Z434 65)⟩,⟨Z703,Z1850,Z3575,Z703⟩,⟨Z1023,Z2252,Z3917,Z1023⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1364 u31 31) u59 59),Z2787,(R u65 Z130 65)⟩,⟨(R u15 Z513 15),Z1536,(R u63 (R u61 Z3139 61) 63),(R u15 Z513 15)⟩,⟨(R u15 Z779 15),(R u98 Z1950 98),Z3716,(R u15 Z779 15)⟩,⟨(R u82 Z1109 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3955,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1403,Z2901,(R u65 Z232 65)⟩,⟨Z588,(R (R Z1628 u31 31) u64 64),Z3317,Z588⟩,⟨Z815,(R u109 Z2103 109),Z3792,Z815⟩,⟨(R u23 Z1187 23),Z2525,Z4059,(R u23 Z1187 23)⟩⟩,⟨⟨Z300,Z1442,(R (R Z2961 u123 123) u125 125),Z300⟩,⟨Z618,(R (R Z1795 u97 97) u103 103),Z3464,Z618⟩,⟨(R (R Z965 u81 81) u87 87),(R (R Z2195 u47 47) u59 59),Z3861,(R (R Z965 u81 81) u87 87)⟩,⟨(R Z1231 u87 87),(R Z2671 u50 50),(R (R Z4110 u39 39) u103 103),(R Z1231 u87 87)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1316 82),(R (R Z2747 u119 119) u125 125),Z88⟩,⟨(R u65 Z449 65),Z1502,(R (R Z3096 u59 59) u64 64),(R u65 Z449 65)⟩,⟨Z719,(R (R Z1901 u97 97) u103 103),Z3589,Z719⟩,⟨Z1058,Z2259,Z3925,Z1058⟩⟩,⟨⟨Z175,Z1370,Z2794,Z175⟩,⟨(R u15 Z524 15),Z1541,(R u61 Z3184 61),(R u15 Z524 15)⟩,⟨(R u48 (R u15 Z784 15) 48),(R u48 Z2031 48),Z3756,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u82 Z1119 82),(R u48 Z2345 48),Z4034,(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1413,(R (R Z2910 u119 119) u128 128),(R u65 Z239 65)⟩,⟨Z595,(R u95 Z1633 95),Z3328,Z595⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z2122 34),Z3823,(R (R Z827 u79 79) u112 112)⟩,⟨(R u23 Z1192 23),Z2594,Z4063,(R u23 Z1192 23)⟩⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R u61 Z1457 61),Z2992,(R (R (R Z350 u79 79) u87 87) u103 103)⟩,⟨(R Z643 u45 45),(R u34 Z1811 34),Z3489,(R Z643 u45 45)⟩,⟨(R u18 Z983 18),(R Z2218 u111 111),Z3869,(R u18 Z983 18)⟩,⟨Z1247,Z2680,Z4119,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1325 82),(R (R Z2752 u119 119) u125 125),(R u65 Z116 65)⟩,⟨Z471,Z1514,(R (R Z3119 u123 123) u128 128),Z471⟩,⟨(R u15 Z726 15),(R u98 Z1936 98),Z3617,(R u15 Z726 15)⟩,⟨(R (R Z1072 u81 81) u87 87),(R Z2271 u112 112),Z3935,(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨Z187,(R u95 Z1384 95),(R Z2804 u114 114),Z187⟩,⟨Z542,Z1547,Z3220,Z542⟩,⟨Z789,(R (R Z2059 u103 103) u112 112),Z3763,Z789⟩,⟨(R u23 Z1141 23),(R u109 Z2364 109),Z4045,(R u23 Z1141 23)⟩⟩,⟨⟨Z281,Z1432,Z2922,Z281⟩,⟨Z606,(R u98 Z1736 98),Z3339,Z606⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),Z3830,(R u82 Z910 82)⟩,⟨Z1223,Z2623,Z4074,Z1223⟩⟩,⟨⟨Z401,(R Z1468 u31 31),Z2998,Z401⟩,⟨(R u109 Z653 109),(R u98 Z1828 98),Z3517,(R u109 Z653 109)⟩,⟨(R u82 Z999 82),Z2223,Z3901,(R u82 Z999 82)⟩,⟨Z1265,Z2691,Z4155,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1332 82),(R Z2778 u50 50),(R u65 Z126 65)⟩,⟨Z497,Z1532,(R u63 (R u61 Z3126 61) 63),Z497⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1943 98),Z3637,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u18 Z1087 18),(R u109 Z2311 109),Z3944,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1398,(R (R Z2881 u55 55) u64 64),(R u65 Z225 65)⟩,⟨Z558,(R u127 (R u95 Z1592 95) 127),(R (R Z3224 u125 125) u128 128),Z558⟩,⟨(R u48 Z795 48),Z2093,Z3784,(R u48 Z795 48)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z4049,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨Z289,Z1438,Z2948,Z289⟩,⟨Z613,Z1780,Z3445,Z613⟩,⟨Z952,(R u98 Z2160 98),Z3848,Z952⟩,⟨Z1227,(R (R Z2646 u119 119) u123 123),Z4078,Z1227⟩⟩,⟨⟨Z405,Z1478,(R Z3012 u114 114),Z405⟩,⟨(R Z665 u79 79),(R u98 Z1838 98),Z3542,(R Z665 u79 79)⟩,⟨(R u82 Z1009 82),(R u48 Z2230 48),Z3912,(R u82 Z1009 82)⟩,⟨Z1280,(R Z2696 u114 114),Z4160,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1293 18),Z2733,Z4167⟩,⟨(R u65 Z443 65),(R u95 Z1487 95),(R (R Z3092 u59 59) u64 64),(R u65 Z443 65)⟩,⟨Z714,(R u109 Z1886 109),Z3577,Z714⟩,⟨(R u23 Z1025 23),Z2253,Z3918,(R u23 Z1025 23)⟩⟩,⟨⟨Z139,(R (R Z1366 u31 31) u59 59),Z2788,Z139⟩,⟨(R u15 Z518 15),Z1538,(R u61 (R Z3149 u45 45) 61),(R u15 Z518 15)⟩,⟨(R u15 Z780 15),Z2011,Z3719,(R u15 Z780 15)⟩,⟨(R u82 Z1113 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3956,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1404,(R (R Z2906 u119 119) u128 128),(R u65 Z233 65)⟩,⟨Z590,(R (R Z1629 u31 31) u64 64),Z3321,Z590⟩,⟨Z817,Z2106,Z3794,Z817⟩,⟨(R u23 Z1189 23),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4060,(R u23 Z1189 23)⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z1447,(R (R Z2964 u123 123) u125 125),(R u23 (R u15 Z308 15) 23)⟩,⟨(R u15 Z621 15),(R (R Z1798 u97 97) u103 103),Z3465,(R u15 Z621 15)⟩,⟨(R (R Z966 u81 81) u87 87),(R (R Z2196 u47 47) u59 59),Z3864,(R (R Z966 u81 81) u87 87)⟩,⟨Z1235,(R Z2673 u50 50),(R (R Z4111 u39 39) u103 103),Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1319 82),(R (R Z2748 u119 119) u125 125),(R u1 Z89 1)⟩,⟨(R u65 Z450 65),Z1503,Z3111,(R u65 Z450 65)⟩,⟨Z720,(R u34 Z1916 34),Z3613,Z720⟩,⟨Z1059,Z2265,(R (R Z3928 u39 39) u103 103),Z1059⟩⟩,⟨⟨Z176,(R u95 Z1372 95),Z2795,Z176⟩,⟨(R u15 Z525 15),Z1542,(R u61 Z3185 61),(R u15 Z525 15)⟩,⟨(R u15 Z785 15),Z2053,Z3758,(R u15 Z785 15)⟩,⟨(R u82 Z1120 82),(R u109 Z2361 109),Z4035,(R u82 Z1120 82)⟩⟩,⟨⟨Z244,Z1424,(R Z2911 u128 128),Z244⟩,⟨Z599,(R Z1658 u128 128),Z3333,Z599⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2134 34),Z3826,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1197,(R (R Z2616 u55 55) u59 59),Z4064,Z1197⟩⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),(R u61 Z1465 61),Z2994,(R (R (R Z351 u79 79) u87 87) u103 103)⟩,⟨Z650,(R u34 Z1815 34),Z3491,Z650⟩,⟨(R u18 Z985 18),(R (R Z2219 u111 111) u123 123),Z3881,(R u18 Z985 18)⟩,⟨Z1251,Z2681,Z4120,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1328 82),Z2753,(R u65 Z117 65)⟩,⟨Z472,Z1515,(R (R Z3120 u123 123) u128 128),Z472⟩,⟨(R u15 Z735 15),(R u98 Z1937 98),Z3618,(R u15 Z735 15)⟩,⟨Z1076,(R Z2275 u112 112),Z3937,Z1076⟩⟩,⟨⟨(R Z190 u66 66),(R Z1391 u123 123),(R Z2805 u114 114),(R Z190 u66 66)⟩,⟨Z547,Z1551,Z3221,Z547⟩,⟨(R u48 Z790 48),Z2064,Z3764,(R u48 Z790 48)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u109 Z2365 109),Z4046,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨Z282,Z1433,(R u61 Z2931 61),Z282⟩,⟨Z607,(R u98 Z1739 98),Z3434,Z607⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2152 98),Z3831,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1224,(R (R Z2641 u119 119) u123 123),Z4075,Z1224⟩⟩,⟨⟨Z402,(R u95 Z1474 95),Z3001,Z402⟩,⟨(R u109 Z654 109),(R u98 Z1829 98),Z3536,(R u109 Z654 109)⟩,⟨(R u82 Z1000 82),(R u48 Z2224 48),Z3902,(R u82 Z1000 82)⟩,⟨Z1267,Z2692,Z4156,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1337,Z2781,(R u65 Z127 65)⟩,⟨Z498,Z1533,(R u63 (R u61 Z3128 61) 63),Z498⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1944 98),Z3639,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u18 Z1094 18),(R u109 Z2320 109),Z3945,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1399,(R (R Z2883 u55 55) u64 64),(R u65 Z226 65)⟩,⟨(R Z559 u79 79),(R u95 (R (R Z1600 u79 79) u87 87) 95),(R (R Z3225 u125 125) u128 128),(R Z559 u79 79)⟩,⟨(R u48 Z796 48),Z2094,Z3787,(R u48 Z796 48)⟩,⟨Z1182,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z4050,Z1182⟩⟩,⟨⟨Z293,Z1439,Z2958,Z293⟩,⟨Z614,Z1781,Z3449,Z614⟩,⟨Z953,(R u98 Z2161 98),Z3854,Z953⟩,⟨Z1228,Z2647,(R (R Z4103 u39 39) u103 103),Z1228⟩⟩,⟨⟨(R u1 Z411 1),Z1479,(R Z3013 u114 114),(R u1 Z411 1)⟩,⟨Z677,(R u98 Z1839 98),Z3543,Z677⟩,⟨(R u82 Z1011 82),Z2231,Z3913,(R u82 Z1011 82)⟩,⟨(R Z1282 u81 81),(R Z2697 u114 114),Z4161,(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1303 18),Z2736,(R u65 Z28 65)⟩,⟨(R u65 Z446 65),(R Z1498 u125 125),(R (R Z3093 u59 59) u64 64),(R u65 Z446 65)⟩,⟨Z716,(R u109 Z1887 109),Z3578,Z716⟩,⟨(R Z1048 u17 17),Z2257,Z3923,(R Z1048 u17 17)⟩⟩,⟨⟨Z172,(R (R Z1367 u31 31) u59 59),Z2789,Z172⟩,⟨(R u15 Z519 15),Z1539,Z3177,(R u15 Z519 15)⟩,⟨(R u48 (R u15 Z781 15) 48),(R u48 Z2025 48),Z3722,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u82 Z1114 82),Z2329,Z3959,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1407,(R (R Z2907 u119 119) u128 128),(R u65 Z237 65)⟩,⟨Z593,(R (R Z1630 u31 31) u64 64),Z3325,Z593⟩,⟨Z820,(R u109 Z2109 109),Z3800,Z820⟩,⟨(R u23 Z1190 23),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4061,(R u23 Z1190 23)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R u61 Z1454 61),Z2965,(R u23 (R u15 Z314 15) 23)⟩,⟨(R u15 Z630 15),Z1799,Z3467,(R u15 Z630 15)⟩,⟨(R (R Z969 u81 81) u87 87),Z2198,Z3866,(R (R Z969 u81 81) u87 87)⟩,⟨Z1236,Z2678,(R (R Z4112 u39 39) u103 103),Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1322 82),(R (R Z2750 u119 119) u125 125),(R u1 Z100 1)⟩,⟨(R u65 Z452 65),Z1512,Z3112,(R u65 Z452 65)⟩,⟨Z721,(R u34 Z1917 34),Z3614,Z721⟩,⟨Z1069,Z2269,Z3929,Z1069⟩⟩,⟨⟨Z184,(R u95 Z1379 95),Z2799,Z184⟩,⟨(R u15 Z531 15),Z1545,(R u61 Z3186 61),(R u15 Z531 15)⟩,⟨(R u48 (R u15 Z786 15) 48),Z2056,Z3760,(R u48 (R u15 Z786 15) 48)⟩,⟨(R u82 Z1121 82),(R u109 Z2362 109),(R (R Z4038 u39 39) u103 103),(R u82 Z1121 82)⟩⟩,⟨⟨Z275,Z1429,Z2912,Z275⟩,⟨Z604,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3335,Z604⟩,⟨(R u82 Z906 82),(R u98 Z2145 98),Z3828,(R u82 Z906 82)⟩,⟨Z1200,(R (R Z2619 u55 55) u59 59),(R (R Z4067 u39 39) u103 103),Z1200⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R u61 Z1466 61),Z2995,(R (R (R Z352 u79 79) u87 87) u103 103)⟩,⟨(R u109 Z651 109),(R u98 Z1826 98),Z3495,(R u109 Z651 109)⟩,⟨(R u82 Z997 82),(R (R Z2221 u111 111) u123 123),Z3895,(R u82 Z997 82)⟩,⟨(R Z1259 u17 17),Z2682,Z4122,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1329 82),Z2767,(R u65 Z118 65)⟩,⟨Z486,Z1516,(R (R Z3122 u123 123) u128 128),Z486⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1938 98),Z3619,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),(R u109 Z2307 109),Z3938,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1394,Z2859,(R u1 Z205 1)⟩,⟨Z548,(R u127 (R u95 Z1583 95) 127),Z3222,Z548⟩,⟨(R u48 Z792 48),(R (R Z2089 u33 33) u45 45),Z3769,(R u48 Z792 48)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R Z2381 u112 112),Z4047,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨Z287,Z1436,Z2946,Z287⟩,⟨Z611,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3437,Z611⟩,⟨Z917,(R u98 Z2154 98),Z3832,Z917⟩,⟨Z1225,(R (R Z2642 u119 119) u123 123),Z4076,Z1225⟩⟩,⟨⟨Z403,(R u95 Z1475 95),Z3003,Z403⟩,⟨(R u109 Z663 109),(R u98 Z1836 98),Z3539,(R u109 Z663 109)⟩,⟨(R u82 Z1007 82),(R u48 Z2228 48),Z3903,(R u82 Z1007 82)⟩,⟨Z1268,Z2693,Z4157,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1341,Z2782,(R u65 Z128 65)⟩,⟨(R Z510 u66 66),Z1534,(R u63 (R u61 Z3135 61) 63),(R Z510 u66 66)⟩,⟨Z777,(R u98 Z1948 98),Z3641,Z777⟩,⟨(R u82 Z1103 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3946,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1400,(R (R Z2884 u55 55) u64 64),(R u65 Z227 65)⟩,⟨(R Z564 u79 79),Z1606,(R (R Z3226 u125 125) u128 128),(R Z564 u79 79)⟩,⟨(R u48 Z797 48),(R u109 Z2096 109),Z3789,(R u48 Z797 48)⟩,⟨(R u23 Z1184 23),Z2488,(R (R Z4053 u39 39) u103 103),(R u23 Z1184 23)⟩⟩,⟨⟨(R Z296 u66 66),Z1440,(R (R Z2959 u123 123) u125 125),(R Z296 u66 66)⟩,⟨Z616,Z1792,Z3460,Z616⟩,⟨Z963,Z2170,Z3858,Z963⟩,⟨(R Z1229 u87 87),Z2652,(R (R Z4108 u39 39) u103 103),(R Z1229 u87 87)⟩⟩,⟨⟨(R u1 Z423 1),Z1481,(R Z3015 u114 114),(R u1 Z423 1)⟩,⟨Z681,(R u98 Z1840 98),Z3560,Z681⟩,⟨(R u82 Z1012 82),Z2233,Z3914,(R u82 Z1012 82)⟩,⟨(R Z1285 u81 81),(R Z2699 u114 114),Z4163,(R Z1285 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
