import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2546779 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12483076154) (lf 155655) (lf 155655)) (lf 100617059360903) (lf 14832771277) (lf 942187)) (node (node (lf 113809185431691) (lf 131956831289446) (lf 113809185431691) (lf 113809185431691)) (lf 62125695688721) (lf 6241820693) (lf 3350935)) (node (lf 30238650327047) (lf 1515577) (lf 16980353237) (lf 3539321)) (node (lf 87971601760398) (lf 106115489988768) (lf 139104396091597) (lf 117658348077086))) (node (node (node (lf 4764852231) (lf 131954281152576) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 114363102445710) (lf 1139544861982818492)) (node (lf 1187857) (lf 132504104607917) (lf 1540278906820018198) (lf 3162443)) (node (lf 17044376608779) (lf 136902151184553) (lf 1585320401323032608) (lf 15369109520)) (node (lf 35736342732817) (lf 56630687948871) (lf 132506722107568) (lf 12885426211))) (node (node (node (lf 9740205152083120300038) (lf 126457662455886) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315267629) (lf 132505178595529) (lf 3490065)) (node (lf 1812111379) (lf 133603213598867) (lf 53332287332377) (lf 3244381)) (node (lf 10671579275) (lf 35738222026781) (lf 1908965) (lf 14362001432)) (node (lf 123708011454609) (lf 7047028807) (lf 139104933028053) (lf 105564793733166))) (node (node (node (lf 42333143965709) (lf 15369764960) (lf 42333143965709) (lf 42333143965709)) (lf 1360112928808026126) (lf 47834460741651) (lf 3309863)) (node (lf 14161436819) (lf 16443154611) (lf 14161633435) (lf 3285391)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 66528037642313) (lf 117658213859356)) (node (lf 1482915) (lf 58829174317131) (lf 1761463) (lf 113261912113206)))) (node (node (node (node (lf 1335431) (lf 131953878499386) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 14832738445) (lf 8389566557)) (node (node (lf 96217938927759) (lf 16107044970) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446953) (lf 16443416787) (lf 3506497)) (node (lf 118208171532435) (lf 66524816023607) (lf 16980353181) (lf 9663873040)) (node (lf 18144022470673) (lf 680003) (lf 1135037413527748780) (lf 126454441230366))) (node (node (node (lf 9597689991) (lf 13825065027) (lf 9597689991) (lf 9597689991)) (lf 1400875) (lf 53331750412361) (lf 3227907)) (node (lf 97316511015053) (lf 132503030800529) (lf 118211661586583) (lf 3457359)) (node (lf 87421711769747) (lf 4094124059) (lf 123709890896033) (lf 133050571571216)) (node (lf 53328528744465) (lf 118211393167559) (lf 7852679219) (lf 14362632278))) (node (node (node (lf 1138699) (lf 136353267253326) (lf 1138699) (lf 1138699)) (lf 11611234445) (lf 132505178595473) (lf 3244315)) (node (lf 3422740499) (lf 1482805) (lf 136903762043093) (lf 3473761)) (node (lf 6862900449933387776138) (lf 68723839311901) (lf 57731273252903) (lf 868376)) (node (lf 1008911880453062800) (lf 7047159881) (lf 9150688575524852891828) (lf 123156980039726))) (node (node (node (lf 17043571204107) (lf 133055940280416) (lf 17043571204107) (lf 17043571204107)) (lf 96218744414351) (lf 16309199059) (lf 3457327)) (node (lf 46731190542357) (lf 12685058197) (lf 14765605018) (lf 3506545)) (node (lf 1302559) (lf 9298023808193998979228) (lf 132506789404841) (lf 131951865233436)) (node (lf 1482925) (lf 13758980235) (lf 1693419988130267192) (lf 15369420854)))) (node (node (node (node (lf 89070240874630) (lf 12885450816) (lf 89070240874630) (lf 89070240874630)) (lf 3288670217) (lf 1504246261309063238) (lf 139104664527037)) (node (node (lf 113810124955787) (lf 133057014022256) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849709) (lf 14564368533) (lf 3195205)) (node (lf 963870386419851410) (lf 66524816023605) (lf 123709890863261) (lf 95667175669776)) (node (lf 35736342749209) (lf 1679561) (lf 1657386792527724592) (lf 136350046027806))) (node (node (node (lf 13355835527) (lf 868419) (lf 13355835527) (lf 13355835527)) (lf 102815948431499) (lf 62128917192781) (lf 3350935)) (node (lf 114910844690577) (lf 63225878470707) (lf 53332287348821) (lf 3162451)) (node (lf 102814874558611) (lf 103916399583387) (lf 123709555343520) (lf 10603446296)) (node (lf 106113677910173) (lf 127007083520135) (lf 134706483585203) (lf 1335402))) (node (node (node (lf 9597722763) (lf 15369683030) (lf 9597722763) (lf 9597722763)) (lf 12684992653) (lf 132506252353737) (lf 3490079)) (node (lf 5570453523) (lf 4094107701) (lf 136904298930389) (lf 3359079)) (node (lf 51131384569877) (lf 139101174472891) (lf 1612345298024710182) (lf 16912449560)) (node (lf 1368227) (lf 14564270279) (lf 2040039) (lf 11677810734))) (node (node (node (lf 43433863553039) (lf 1876074) (lf 43433863553039) (lf 43433863553039)) (lf 96768768655502) (lf 16309182611) (lf 3277107)) (node (lf 1237015) (lf 1396146674501828646) (lf 53332555767837) (lf 3309941)) (node (lf 1288047087694561294) (lf 1441187618913452064) (lf 9150634525732254580904) (lf 10603487262)) (node (lf 1368103) (lf 6241755211) (lf 16712114393) (lf 133053121708086)))) (node (node (node (node (lf 2617319431) (lf 12885729344) (lf 2617319431) (lf 2617319431)) (lf 12416524455) (lf 114912858300559) (lf 139104597409980)) (node (node (lf 113811198697607) (lf 138554706460786) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783057) (lf 1761367) (lf 3342661)) (node (lf 84628054252200188107210772) (lf 106115288719541) (lf 1843297) (lf 9664225296)) (node (lf 53330676293663) (lf 1876181) (lf 132507057660081) (lf 12214255651))) (node (node (node (lf 7305658333200028598407) (lf 16912449603) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 837764100167843978) (lf 123709085573325) (lf 3547567)) (node (lf 7674638256168252850316) (lf 102816485367955) (lf 53332287348761) (lf 3424599)) (node (lf 12550643867) (lf 103366643761306) (lf 860261) (lf 12482723864)) (node (lf 123708011454623) (lf 963883583378350214) (lf 112434676543674628493180980) (lf 16644333688))) (node (node (node (lf 13624270987) (lf 133055269191766) (lf 13624270987) (lf 13624270987)) (lf 26941189316623) (lf 8855446076609906966728) (lf 3260709)) (node (lf 12013723795) (lf 7852171285) (lf 1117015867454570696) (lf 3539303)) (node (lf 121508719763613) (lf 139100906021037) (lf 1908841) (lf 100066027552796)) (node (lf 434217) (lf 15638143177) (lf 1990871) (lf 138550143057966))) (node (node (node (lf 43432789794823) (lf 16644874360) (lf 43432789794823) (lf 43432789794823)) (lf 62125695688749) (lf 7852433491) (lf 3424567)) (node (lf 47832447000599) (lf 101717107957927) (lf 15101305045) (lf 3424633)) (node (lf 87421577519247) (lf 106115288670369) (lf 7181262891) (lf 102265185058846)) (node (lf 100617059377319) (lf 14027432139) (lf 1121530463204868280) (lf 12482797626))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369453626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338427527) (lf 15906513101) (lf 942139)) (node (node (lf 87420906365063) (lf 133056342933606) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605713) (lf 7852433429) (lf 3375425)) (node (lf 47830836371463) (lf 31339772813337) (lf 14832803997) (lf 3187075)) (node (lf 87421510402190) (lf 106115221553312) (lf 139104396091565) (lf 123155906297886))) (node (node (node (lf 2617434119) (lf 133053792796736) (lf 2617434119) (lf 2617434119)) (lf 12416524425) (lf 113813011087502) (lf 3162371)) (node (lf 26939175854089) (lf 132503030833297) (lf 14564384979) (lf 3342667)) (node (lf 32437673631771) (lf 1116994424628740264) (lf 1585320401054597152) (lf 126453501706256)) (node (lf 53328528777233) (lf 47834057990151) (lf 1085497268139327664) (lf 12886237248))) (node (node (node (lf 9740205152083657170950) (lf 13825294414) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7315234829) (lf 114912858284177) (lf 3424537)) (node (lf 3422724115) (lf 6863008549520194945170) (lf 66526963769417) (lf 3318163)) (node (lf 12550660251) (lf 68723839311931) (lf 1941733) (lf 15033171992)) (node (lf 864779649745649808) (lf 4899528713) (lf 139104933028021) (lf 11677491246))) (node (node (node (lf 918828891648401546) (lf 126458870415456) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510375) (lf 63227757748243) (lf 3326247)) (node (lf 7748434236364146507923) (lf 12685090997) (lf 14765670602) (lf 3375473)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 108807456308923179341512744) (lf 123155772080156)) (node (lf 1417385) (lf 58829174300683) (lf 1117025763931635894) (lf 117659958689846)))) (node (node (node (node (lf 1204363) (lf 133053390143546) (lf 1204363) (lf 1204363)) (lf 3288670247) (lf 15906480269) (lf 8389566525)) (node (node (lf 113810124972175) (lf 16241279082) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446929) (lf 14295916693) (lf 3522881)) (node (lf 100615985488007) (lf 31339772715033) (lf 139103322218709) (lf 85771570872336)) (node (lf 35736342749213) (lf 811075) (lf 1974385) (lf 10604068894))) (node (node (node (lf 10134560903) (lf 14362001475) (lf 10134560903) (lf 10134560903)) (lf 58827026571307) (lf 62128917192783) (lf 3285391)) (node (lf 114908697059469) (lf 132504104607889) (lf 14430134423) (lf 3490127)) (node (lf 87421711769739) (lf 3959840795) (lf 123709823844560) (lf 136349106503696)) (node (lf 53330676293657) (lf 127007486189767) (lf 7718199347) (lf 15033172003))) (node (node (node (lf 1812062219) (lf 138552290541646) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 132506252353741) (lf 3359007)) (node (lf 5570224147) (lf 3825639475) (lf 123709622509769) (lf 3490145)) (node (lf 1286173) (lf 106115557187765) (lf 1612345848116297798) (lf 16107044888)) (node (lf 319523) (lf 5973286921) (lf 9298262528114529304756) (lf 11677769774))) (node (node (node (lf 17043571204103) (lf 136354475212896) (lf 17043571204103) (lf 17043571204103)) (lf 792729753094504590) (lf 14295916691) (lf 3506479)) (node (lf 99516339626131) (lf 16443220149) (lf 120960373571738) (lf 3539313)) (node (lf 17044242358287) (lf 1581121) (lf 136905372803273) (lf 133051376877596)) (node (lf 1876141) (lf 13893197963) (lf 1693419988130136120) (lf 126456051843126)))) (node (node (node (node (lf 1105927) (lf 113262583201856) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 1504246261309063182) (lf 139104664395965)) (node (node (lf 113811198697611) (lf 136355548954736) (lf 113811198697611) (lf 113811198697611)) (lf 106114751783081) (lf 16443482325) (lf 3227973)) (node (lf 963870385950048390) (lf 66524816023593) (lf 139103322218653) (lf 100065222246416)) (node (lf 53328528793625) (lf 1745097) (lf 1657386792259289136) (lf 138549069316126))) (node (node (node (lf 11208417415) (lf 16107044931) (lf 11208417415) (lf 11208417415)) (lf 102816082649227) (lf 62128917192777) (lf 3449251)) (node (lf 6493974569610265067656) (lf 63225610002451) (lf 66526426882133) (lf 3277139)) (node (lf 10537361555) (lf 102816351084699) (lf 126459139874978) (lf 1335320)) (node (lf 123705863954589) (lf 127008023109831) (lf 16309182643) (lf 16107044899))) (node (node (node (lf 13624254603) (lf 126458199326806) (lf 13624254603) (lf 13624254603)) (lf 15906349229) (lf 123709085524113) (lf 3522847)) (node (lf 10134659219) (lf 7852204085) (lf 136904298930377) (lf 3424615)) (node (lf 121506840682651) (lf 103916399665309) (lf 128108608413863) (lf 86871887822876)) (node (lf 1400995) (lf 15638012103) (lf 2040023) (lf 131953073193006))) (node (node (node (lf 25840603750411) (lf 16107044965) (lf 25840603750411) (lf 25840603750411)) (lf 96218677297294) (lf 1089988771796639890) (lf 3309875)) (node (lf 17044108140563) (lf 1396146674501828630) (lf 53332555702301) (lf 3342709)) (node (lf 88521357615255) (lf 1441187618913386528) (lf 7315742819) (lf 10940039198)) (node (lf 30239724216359) (lf 7315497035) (lf 16712114361) (lf 136351656640566)))) (node (node (node (node (lf 4764803079) (lf 15369502784) (lf 4764803079) (lf 4764803079)) (lf 15637749927) (lf 114363102478534) (lf 139104597278908)) (node (node (lf 113811198828687) (lf 138555109113976) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607919) (lf 1540279456911474758) (lf 3162439)) (node (lf 84628054252200188107210760) (lf 106115288719529) (lf 1585320401323098192) (lf 113259361976336)) (node (lf 18143888220177) (lf 125358554317000) (lf 132506990739664) (lf 12215148598))) (node (node (node (lf 13745036271623) (lf 117661569302606) (lf 13745036271623) (lf 13745036271623)) (lf 837765199679471754) (lf 132505178595533) (lf 3211529)) (node (lf 7674638256168252850312) (lf 133603213615283) (lf 66526426882121) (lf 3473751)) (node (lf 102815008776339) (lf 846779546229620890) (lf 893029) (lf 12885426200)) (node (lf 106113677893777) (lf 1035945575462789254) (lf 139104933028083) (lf 16912769148))) (node (node (node (lf 11476885643) (lf 136353804124246) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417126) (lf 8855378520966094717072) (lf 3309861)) (node (lf 14161207443) (lf 12416622771) (lf 14832787659) (lf 3211625)) (node (lf 121508719730829) (lf 139100906021021) (lf 66528037642343) (lf 102265050841116)) (node (lf 10773348927599370633250) (lf 14564270217) (lf 1990839) (lf 102266795671606))) (node (node (node (lf 43433863667727) (lf 16912449637) (lf 43433863667727) (lf 43433863667727)) (lf 35737416622121) (lf 6241853525) (lf 3473719)) (node (lf 30238650327059) (lf 12416639155) (lf 15101305037) (lf 3449251)) (node (lf 720663361889681550) (lf 869298094524989600) (lf 1941613) (lf 105563719991326)) (node (lf 96218610196615) (lf 14832738507) (lf 1024115) (lf 113262180548666))))) (node (node (node (node (node (lf 1138823) (lf 126456320278586) (lf 1138823) (lf 1138823)) (lf 6715398561535624495238) (lf 14027432077) (lf 876603)) (node (node (lf 96216999387271) (lf 136354877866086) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446957) (lf 14564368595) (lf 3440961)) (node (lf 47832447049751) (lf 35737953558569) (lf 16980353229) (lf 3219847)) (node (lf 1318945) (lf 581699) (lf 139104127393965) (lf 10604027934))) (node (node (node (lf 4764917767) (lf 136352327729216) (lf 4764917767) (lf 4764917767)) (lf 15637881001) (lf 1712209) (lf 3187075)) (node (lf 82209907429036952849072140) (lf 106114751733905) (lf 119311441748119) (lf 3359055)) (node (lf 32437673615371) (lf 1531963) (lf 123709890961617) (lf 9664544784)) (node (lf 53330676293661) (lf 98531217785703672605851654) (lf 1990771) (lf 13825064995))) (node (node (node (lf 110510650499207) (lf 131955220676686) (lf 110510650499207) (lf 110510650499207)) (lf 11879686315) (lf 132506252353743) (lf 3490073)) (node (lf 5570207763) (lf 8929043885775664726162) (lf 66526963769369) (lf 3375457)) (node (lf 12550627475) (lf 35738221977629) (lf 2007269) (lf 1875992)) (node (lf 1008894837821505680) (lf 7047094345) (lf 139104664330421) (lf 113261375242286))) (node (node (node (lf 918828892453707914) (lf 15033253984) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524510351) (lf 12470512450370236071954) (lf 3359023)) (node (lf 15944596496403) (lf 12416622741) (lf 120960373571738) (lf 3457393)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 108807751456828358694338600) (lf 15369207836)) (node (lf 1482921) (lf 12175328511995280900106) (lf 2039929) (lf 123157516910646)))) (node (node (node (node (lf 1335435) (lf 136351925076026) (lf 1335435) (lf 1335435)) (lf 3825541159) (lf 1695823) (lf 8389369917)) (node (node (lf 113811198713999) (lf 16643981418) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783085) (lf 14832836821) (lf 3547567)) (node (lf 118208171532423) (lf 66524279136297) (lf 123709890928797) (lf 86871082516496)) (node (lf 53328528793629) (lf 696397) (lf 1657386792527921232) (lf 131951999451166))) (node (node (node (lf 10134610055) (lf 15033172035) (lf 10134610055) (lf 10134610055)) (lf 58827026554891) (lf 53331750412305) (lf 3293443)) (node (lf 97317584773263) (lf 8855234388183685070992) (lf 972895731106496662) (lf 3539279)) (node (lf 102815008792731) (lf 103916399648939) (lf 123709823844512) (lf 138548129792016)) (node (lf 53330676293649) (lf 113812943986823) (lf 16443662547) (lf 15033720928))) (node (node (node (lf 5033287691) (lf 123159664394326) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 123709085556881) (lf 3440927)) (node (lf 3422773267) (lf 4094074931) (lf 136904298930391) (lf 3514795)) (node (lf 33537051025429) (lf 106115557187757) (lf 1612345848116297766) (lf 16241279000)) (node (lf 352291) (lf 7047028745) (lf 9298276040562678857908) (lf 15369355310))) (node (node (node (lf 25840603766799) (lf 138553498501216) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688294) (lf 16309215443) (lf 3522863)) (node (lf 116558702747794) (lf 9002857885867424759956) (lf 14094516378) (lf 3195253)) (node (lf 1288047087694594070) (lf 35737953509409) (lf 136905372803241) (lf 136349911810076)) (node (lf 1876149) (lf 113263389532298) (lf 1693419987324829752) (lf 12214681654)))) (node (node (node (node (lf 1006706695) (lf 117660629778496) (lf 1006706695) (lf 1006706695)) (lf 7046766601) (lf 1504246261309030414) (lf 139104127525053)) (node (node (lf 96217938911367) (lf 138554572243056) (lf 96217938911367) (lf 96217938911367)) (lf 97318524493969) (lf 16443416725) (lf 3260741)) (node (lf 963870386419851398) (lf 66524816023577) (lf 139103053717661) (lf 102264245534736)) (node (lf 35736342749201) (lf 1876169) (lf 132507057856721) (lf 11677319203))) (node (node (node (lf 13355901063) (lf 16241279043) (lf 13355901063) (lf 13355901063)) (lf 837765199746654370) (lf 62128917192721) (lf 3482023)) (node (lf 7674566190327676371080) (lf 92487031319405306755432466) (lf 53332287348809) (lf 3342675)) (node (lf 102814874558603) (lf 103366643826858) (lf 1089997568963535010) (lf 11677319192)) (node (lf 106113677910161) (lf 118211393151111) (lf 1099011914909499570) (lf 16241279011))) (node (node (node (lf 10403045515) (lf 14362165334) (lf 10403045515) (lf 10403045515)) (lf 15906218125) (lf 132505178546321) (lf 3178789)) (node (lf 14161191059) (lf 4094074901) (lf 1117015867454570708) (lf 3457383)) (node (lf 103914386186381) (lf 139100906021045) (lf 15503777959) (lf 10940022812)) (node (lf 1466531) (lf 14564335817) (lf 2039991) (lf 133052584837166))) (node (node (node (lf 43432789794827) (lf 16241279077) (lf 43432789794827) (lf 43432789794827)) (lf 1450033) (lf 1744981) (lf 3326259)) (node (lf 30238650343447) (lf 1396146674501730326) (lf 68725987057693) (lf 3252619)) (node (lf 88521357615247) (lf 1441187618644951072) (lf 7315742795) (lf 95668115193886)) (node (lf 56628540203047) (lf 6241787981) (lf 16712016057) (lf 138550679928886)))) (node (node (node (node (lf 1543626759) (lf 126456722931776) (lf 1543626759) (lf 1543626759)) (lf 12416589993) (lf 936862535504150670) (lf 139104060407996)) (node (lf 6420178585566483398790) (lf 132503030849681) (lf 1540279456911474710) (lf 3293511)) (node (lf 1269787) (lf 136902151184567) (lf 12986944727638820388896) (lf 117657408552976)) (node (lf 35736342732825) (lf 1630279) (lf 132506990739632) (lf 12482723875))) (node (node (node (lf 22541666230281) (lf 123159127523406) (lf 22541666230281) (lf 22541666230281)) (lf 4094009387) (lf 114912858316945) (lf 3326217)) (node (lf 7674638256168252833928) (lf 102816619585683) (lf 66526426882073) (lf 3490135)) (node (lf 10671579283) (lf 102816283967642) (lf 958565) (lf 548888)) (node (lf 123705863938193) (lf 1646665) (lf 139104664576213) (lf 100067235512366))) (node (node (node (lf 13624369291) (lf 138552827412566) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417102) (lf 1728595) (lf 3326245)) (node (lf 12013756563) (lf 12685058227) (lf 14832787611) (lf 3309929)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 66527500755017) (lf 105563585773596)) (node (lf 1384611) (lf 8560262142083443769480) (lf 1892567) (lf 105565330604086))) (node (node (node (lf 87420906365067) (lf 16913309820) (lf 87420906365067) (lf 87420906365067)) (lf 35737416622097) (lf 7852466261) (lf 3506487)) (node (lf 47830836371475) (lf 12282388631) (lf 16980386013) (lf 3473785)) (node (lf 87971601793174) (lf 106115490054320) (lf 68727060930667) (lf 10603749406)) (node (lf 127005338443943) (lf 15906480331) (lf 1024107) (lf 117660227125306))))) (node (node (node (node (node (lf 1204359) (lf 12483117114) (lf 1204359) (lf 1204359)) (lf 8486322021408760414342) (lf 15906611405) (lf 2072701)) (node (node (lf 113809185431687) (lf 138553901154406) (lf 113809185431687) (lf 113809185431687)) (lf 35737416572945) (lf 14832804051) (lf 3473729)) (node (lf 100615985488019) (lf 35737953558553) (lf 14832738461) (lf 3383707)) (node (lf 18144022470681) (lf 614467) (lf 1080994217999302828) (lf 15369224222))) (node (node (node (lf 4765048839) (lf 138551351017536) (lf 4765048839) (lf 4765048839)) (lf 15637749897) (lf 53331750412365) (lf 3195139)) (node (lf 82209907429036952849072136) (lf 132504104607913) (lf 14430134471) (lf 3440975)) (node (lf 10404224881745549475850) (lf 4094124083) (lf 123709890961569) (lf 131951059927056)) (node (lf 35736342700049) (lf 98531217821732469624815622) (lf 7852679251) (lf 14362001443))) (node (node (node (lf 110512261177481) (lf 133054732320846) (lf 110512261177481) (lf 110512261177481)) (lf 12684992683) (lf 123709085573265) (lf 3522841)) (node (lf 1812127763) (lf 8929061901273685835922) (lf 123709622509781) (lf 3440993)) (node (lf 12550627467) (lf 35738221912093) (lf 1892455) (lf 15435874328)) (node (lf 1008911880453079196) (lf 5436416009) (lf 9298276040563618513076) (lf 117659421818926))) (node (node (node (lf 1171471) (lf 131956428636256) (lf 1171471) (lf 1171471)) (lf 97318524477583) (lf 14430150867) (lf 3440943)) (node (lf 29139004497941) (lf 16443187381) (lf 14765670554) (lf 3482023)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 132506789404873) (lf 10469851164)) (node (lf 1876137) (lf 13893214411) (lf 1693419988130267224) (lf 12214640694)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (lf 3825606697) (lf 44535523106831) (lf 139104664527069)) (node (node (lf 96217938911371) (lf 16912449642) (lf 96217938911371) (lf 96217938911371)) (lf 97318524526737) (lf 16443449557) (lf 3178821)) (node (lf 118209782210711) (lf 66524279136281) (lf 139103322218701) (lf 10939924496)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 1657386792527921200) (lf 133051511095326))) (node (node (node (lf 11208351879) (lf 15435874371) (lf 11208351879) (lf 11208351879)) (lf 102816082665643) (lf 62127843434513) (lf 3326211)) (node (lf 114910844559501) (lf 1466419) (lf 1777753) (lf 3211601)) (node (lf 10671595675) (lf 103916399648923) (lf 123709823778976) (lf 10469212184)) (node (lf 88521357631633) (lf 118210990497927) (lf 16443662515) (lf 868387))) (node (node (node (lf 2885902347) (lf 14362124374) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 132505178579089) (lf 3473695)) (node (lf 5570256915) (lf 7852171315) (lf 136903762043081) (lf 3539297)) (node (lf 51129237069845) (lf 106115557187741) (lf 1612345848116068390) (lf 16643981336)) (node (lf 417827) (lf 14027399367) (lf 2040051) (lf 126455514972206))) (node (node (node (lf 43432789811215) (lf 868453) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688270) (lf 14430134419) (lf 3162419)) (node (lf 116560313360530) (lf 1499191) (lf 1810525) (lf 3277173)) (node (lf 1288047087694594062) (lf 1441187618913452080) (lf 132506789159081) (lf 138548935098396)) (node (lf 1026919682631073954) (lf 1679437) (lf 16712114409) (lf 131953610063926)))) (node (node (node (node (lf 1543577607) (lf 123158187999296) (lf 1543577607) (lf 1543577607)) (lf 11879653543) (lf 1504245711217672206) (lf 139104597410012)) (node (node (lf 113810124955783) (lf 136355683172466) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849705) (lf 9003002018649834406036) (lf 3293509)) (node (lf 48929945346057) (lf 66524279021593) (lf 9298167940976408625308) (lf 105562780467216)) (node (lf 53328528793617) (lf 1745101) (lf 132507057856689) (lf 11678277678))) (node (node (node (lf 13356032135) (lf 16643981379) (lf 13356032135) (lf 13356032135)) (lf 783720904639398026) (lf 101553901283135817486237712) (lf 3514795)) (node (lf 7674638247921714299016) (lf 102816619602099) (lf 66526963769431) (lf 3359063)) (node (lf 10537361547) (lf 103366643826842) (lf 133056209641634) (lf 12214255640)) (node (lf 123705863954577) (lf 127007486173319) (lf 2007157) (lf 16241680498))) (node (node (node (lf 11476787339) (lf 131955757547606) (lf 11476787339) (lf 11476787339)) (lf 1433647) (lf 132506252353681) (lf 3195173)) (node (lf 10403111059) (lf 7852236853) (lf 1117012018962530504) (lf 3506535)) (node (lf 121506572230797) (lf 103916399599773) (lf 1044962122311188646) (lf 95667980976156)) (node (lf 1859747) (lf 15638077641) (lf 1990887) (lf 136351119769646))) (node (node (node (lf 25840603750407) (lf 16242221170) (lf 25840603750407) (lf 25840603750407)) (lf 35737416622125) (lf 6241820755) (lf 3359031)) (node (lf 47830836387863) (lf 1396146124410372118) (lf 12839492372788570325020) (lf 3375481)) (node (lf 88521357582479) (lf 106115557171377) (lf 7315742763) (lf 100066161770526)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 136905641238745) (lf 105565599039546)))) (node (node (node (node (lf 2617368583) (lf 12885770304) (lf 2617368583) (lf 2617368583)) (lf 11879653513) (lf 114363102478478) (lf 1139544861982818492)) (node (lf 7600842263877932630150) (lf 106114751766673) (lf 1540279456911376406) (lf 3342663)) (node (lf 17044376608787) (lf 136902151184565) (lf 1585320401323098144) (lf 123154966773776)) (node (lf 53328528777241) (lf 47834058006599) (lf 132506990543024) (lf 12483584058))) (node (node (node (lf 40133852274697) (lf 13825253454) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 123709085573321) (lf 3457297)) (node (lf 1204243) (lf 133603213631667) (lf 66526963769429) (lf 3539287)) (node (lf 102815008776331) (lf 1548349) (lf 1876195) (lf 13825064984)) (node (lf 123708011454621) (lf 5436416071) (lf 139104664576181) (lf 102266258800686))) (node (node (node (lf 13624500363) (lf 15033213024) (lf 13624500363) (lf 13624500363)) (lf 1360113478899384334) (lf 63227757764691) (lf 3211559)) (node (lf 14161240211) (lf 12148170901) (lf 14832722075) (lf 3342701)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 66527500754985) (lf 113260167282716)) (node (lf 1417379) (lf 1663051) (lf 1892535) (lf 12214362166))) (node (node (node (lf 96216999387275) (lf 15435907174) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446959) (lf 7852499029) (lf 3522871)) (node (lf 47832446984211) (lf 828762948696850582) (lf 15101304989) (lf 3506553)) (node (lf 87971601793166) (lf 106115490054304) (lf 110016824868412175078228012) (lf 113260301500446)) (node (lf 100616656707719) (lf 13758980237) (lf 1024059) (lf 123157785346106))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f0229dc53b0afd 0x1c5a2bfc2810516 0x15fe2bf871104fe 0xe6a44ec42b0821) (w 0xf3c20f489f87aa 0x15fc2c948a18846 0x1b4638386d09147 0x1a0c325c7070c95)) (q (w 0x199a453c16d114b 0x156c43548a98df6 0x1c1c34148ab90c6 0x1a2e31c868a915b) (w 0x18dc34448af86ea 0x1be2458c65106ea 0x22d634288b38df6 0x22e61ba88b78bd2))) (q (q (w 0x194c2f586390e01 0x22f638386649177 0x1be445fc6fb0d8d 0x17ac461c5231183) (w 0x231e0cc8522918b 0x1b12464c55b0bcd 0x23360b888cb8c96 0x17aa467c7070ded)) (q (w 0x1b1237cc6330df2 0x18d436a48d18e0e 0x199645686648dab 0x1d02467c8cf0ced) (w 0xfe444f48d3898a 0x1b8a46bc42111ab 0x110c1cd48d98e0e 0xc543a4443d887a)))) (q (q (q (w 0x194a46ec5eb11b7 0x1b3432046538c72 0x237e0fa825a8c83 0x1d0a470c2290671) (w 0x9fc1ba48e3897a 0x19a4373864e91cb 0x235e46b842291cf 0x1c7a451c55b1145)) (q (w 0x42474c199032a 0x19ba475c1d50582 0x43c0c1466f8e06 0x23b618482f0821f) (w 0x5c2477c8e702dd 0xb0a478c19301ea 0x92c30c48f385b6 0x13f441348f5848e))) (q (q (w 0x121446a48f7902e 0x13a4273852d0a5e 0xdcc452817091f3 0x23f604d817e91f7) (w 0x1b2a47fc7a90021 0x240e34489018d9a 0x1b9c35449058a42 0x24261538382920f)) (q (w 0x19e2355c6cd0d55 0x232c29046338c66 0x144c1b281669217 0x243e4828372921b) (w 0x42488c7bb0021 0x1eb400847a38f46 0x1e7e3cf80108f5b 0x1a62486c1bf1219))))) (q (q (q (q (w 0x244e32e838f0c62 0x245627d843f0735 0x245e287850b0735 0xd8c30e824f0701) (w 0x14141f384e89233 0x247627e88f89237 0x97c334c6350cd1 0x10e41cd491f8d0e)) (q (w 0x248e38386769243 0x17aa492c8cf05e9 0x248c3414927916a 0x19f2495c2f51253) (w 0x194417a892d8c6e 0x150c2a28616925f 0x14bc27188d51263 0x1bec35c493389fa))) (q (q (w 0x127c49bc64d126b 0x24ee38386b69273 0x18cc326493d8dee 0x164c31c86ea927f) (w 0x194449682f69283 0x250e31c86be925b 0x19b23cdc79b0021 0x24d435346398c72)) (q (w 0x251e1468380928b 0xc2442d494986c6 0xe6a4a5c8150fc6 0x12dc3f9494d8a0a) (w 0x1b124a7c7e50fc6 0x18dc32849519276 0x194645686b68c6f 0x1f9440b830910d5)))) (q (q (q (w 0x1f6414681ee8d6f 0x19c2456c87d0f76 0x18ae32c82b50c56 0x22b645682930fb1) (w 0x1ea642887a903dd 0x18624a9c68f071d 0x7ba4aac5430a8a 0x19723ddc87d0f76)) (q (w 0x139a318c1db0c62 0x23c0bf465d81b6 0xdf4122833490fb 0xd4419b4957869a) (w 0x256e45e86c492b3 0x60a4aec90306e5 0x8cc3d6495f8286 0x23c0c149618f92))) (q (q (w 0x60a4b2c13f12c7 0xa6c1be49678136 0x25ae48f837292d3 0x25b6083813d02f9) (w 0x1b14383c7070d49 0x193a4b8c41512df 0x250c24f4973920e 0x1b5435d49438cfe)) (q (w 0x19e6454867892eb 0xa841c048a984be 0x16404e497786c6 0x5c204ec4210836) (w 0xfac27149799272 0x1d9c1a4888e92f7 0x25fe458817092fb 0x9ba3cbc7970021)))))) (q (q (q (q (q (w 0x239c0b849818466 0xf5c2b8498384be 0xcd24c2c59f0b3a 0x16824c3c34b056e) (w 0x1b924c4c3d507b2 0x12dc3eb498b8c6a 0xedc210498d8f8e 0x78c0f48322876f)) (q (w 0x264613e8374931f 0xfb24c9c59d10cd 0x265627384ed07f6 0x109421049978136) (w 0x266e2a185889333 0x26762ee85d91105 0x267442985d710b1 0xb6c1718336933f))) (q (q (w 0x268e0d587409343 0x9824d2c21d0f51 0x1c0c31146798cf2 0x76c0018655134f) (w 0x8ae115822d1353 0x17aa116c5590bd1 0xcfc19b49ab898a 0x21ac1878742935b)) (q (w 0x26c63418372935f 0x21624d9c3070e81 0x216a4dac5cf0ba6 0x26de4da88970bb2) (w 0x26e63f185db10b1 0x26e42f085d90fe1 0x97433283729373 0x189431180029377)))) (q (q (q (w 0x18961e783ba8c47 0x8dc1a6824506f9 0xd4210423b8476 0x4f432e8182937b) (w 0x26fe334825a8cbb 0x270617a88cf0bd9 0x18962118625083d 0xdc24e1c2450471)) (q (w 0xcdc34189c5867e 0x7440e98272938f 0xc1c184874e9393 0x1ef418487c09397) (w 0x273e0a184e6939b 0x17aa4e8c4410735 0xc3c4d549d3861e 0x275649488ec9357))) (q (q (w 0x17b24ebc30906e9 0x236435249d98ab6 0x18d631a86868d4b 0x9c246cc5b70c2d) (w 0x18d437249db806e 0x186a372c3750c6b 0x1d024eec5b7067e 0xc243bd49df861e)) (q (w 0x176c2ef853493c3 0x2536280894c8a6b 0x36c0be49e389c6 0x7a42e488f493cb) (w 0x27a624785c893cf 0xdc44f5c92905e5 0x23662bd88d893db 0x139a4f3c9e7046d))))) (q (q (q (q (w 0x25344bd49ef828a 0xfac21184a70752 0x18741758616894f 0x92c127826e93e3) (w 0x91c126826e93e7 0x27ce4f9861d13eb 0x81a4fbc21704dd 0x9bc13982170066)) (q (w 0x27ee02d827293f3 0x187430b82eb0b91 0x60c25584ec93fb 0x140423484e293ff) (w 0x138c2d686169403 0x28041cd85050806 0x280e24484729403 0x2ca502c31b06f9))) (q (q (w 0x11042104a07854a 0x282e22181c89413 0x9c2506c5990b0d 0x50c19e4a0f852a) (w 0x284e249861c9423 0x1a3c358c7030d61 0x1a8638186a0942b 0x5f250bc0f90e85)) (q (w 0x13e448a4a198372 0x286e2968531122b 0x1e5a50ec4450a55 0xcda50fc0970136) (w 0xd4430d49c5938a 0x1f4c13e87269443 0xc3c4124a238afe 0x25c0198182944b)))) (q (q (q (w 0x28a62708182944f 0x1b4a515c46d09d9 0xecc21146d38df6 0x28b627d839a8767) (w 0xc3c2ad89250bd1 0x28be246839a924b 0x60a518c3a90835 0x8842b84a33827a)) (q (w 0xe6a51ac59b0b3e 0xe6a51bc4c70996 0x13e45164a3989a6 0x28f625e85ea9477) (w 0x17a251fc2af0679 0x10fc4904a418b6e 0x290e04d84229243 0x19b2522c4450835))) (q (q (w 0x1ccc008466d9282 0xc4d3868e8e67 0xfc01d868f871e 0x46408d80e901ca) (w 0xb741bf403b8336 0x173201fc8f30586 0x42072c61305d6 0x87419141dd83ba)) (q (w 0xe6a2e6c38106fe 0x1f40bf48f388a2 0x14c4200852c9283 0x269e1c8839709ae) (w 0xce2523c2bf0679 0x244c0ed4a49869a 0x14bc1ea852c9227 0x293619f861c9497))))))) (q (q (q (q (q (q (w 0x5fa527c48f0c2d 0x14ca528c07d036e 0x11c1cd45338a7e 0x36c0894a5383ce) (w 0x295e4ae851e94ab 0x1ba252cc4350a45 0x12e428f46e98d9a 0x297627e861a94b7)) (q (w 0x16a4315c62b03b5 0x24dc24e4a5f859e 0x90c4894a6182da 0x298e465851e8487) (w 0x299627683fb09cd 0x299e06e832f0291 0x14ba534c0f702d9 0x46a535c1c1089a))) (q (q (w 0xfb201ec03d062e 0x139c271831780ba 0xbcc49f817094db 0xd261a4837094df) (w 0x29c617085b10b91 0x116a539c92706e1 0xe4c295852d037a 0x101c2c4445b872e)) (q (w 0x29d60a183368b13 0x148a53bc2a70b39 0x29e624f895192a2 0x17b413a85590b41) (w 0x28e253dc31506ea 0x112c4794a3989a2 0x166c127858891e7 0x17c1f64a7d8b42)))) (q (q (q (w 0xb84175833494ff 0x232e46585229503 0x2a0e037842d02de 0x156c26288c30bd9) (w 0x1c240c4872e9187 0x27de4fb8272950b 0x2a1e02e8055083d 0x5fa365c6e90d95)) (q (w 0x64c39a46e9825e 0x148c4b784109513 0x2a3615782f29517 0x5b449fc93f05e5) (w 0x1ae445f851e951f 0x127449b81708d73 0x232e465816c917f 0x5b2548c42b0b19))) (q (q (w 0x148a49cc1051272 0x6343ab4a938852 0x2a5e1b2837e952b 0x1dd254cc0f70e69) (w 0x1a641c74a899512 0x4e454a816c8d33 0x234433b4a95823a 0x234617986778a3e)) (q (w 0x1cd254dc0910305 0x29e254ec7bd061e 0x1cd254fc0f90356 0x1b3435e4aa18972) (w 0x2a8e1a887be8d7b 0x1f0233fc68d0cfd 0xc420d4aa594f6 0x2a843e34aa7883e))))) (q (q (q (q (w 0x1634365851a9543 0x168411283829553 0x1ae424f4aab854e 0x2ab6153837c8d73) (w 0xeee20d8aa70775 0x14aa557c42b0b21 0x135c2954ab1895e 0x2ad6082816c9567)) (q (w 0x2ade20384030a55 0x16e434b86c30de1 0x156c2a54ab9871e 0x1b1c49a849c9577) (w 0x1a4e349838e957b 0xe3a55fc5bb0c2d 0x23042f346978d2e 0x13bc2db851b1583))) (q (q (w 0xdc2561c61d0c32 0x193c0b74ac5939a 0x1054354c6a90dce 0x28541c74ac780de) (w 0x25c42914a1588ca 0x2b260a384ec92e3 0x2b2e07b819314f1 0x1f02566c10505e5)) (q (w 0x140430b4ac5958a 0x17b445a8370959f 0x2b4e285861695a3 0x2b56297848d0a61) (w 0xcda551caa31399 0x2b660968ad7869e 0x185a56dc0d902f9 0xe8444e4917922e)))) (q (q (q (w 0x2b76037816e913b 0x14ca56fc30706e9 0x744102453383ae 0x17262a285c8840b) (w 0x14da2e5c5450b95 0x754162453783ae 0x8d60e98234858b 0x8da11cc1d30471)) (q (w 0x744103423783a6 0xb1e0ea82c6840f 0xb0a2e3c5450b8d 0x150c2c342c383aa) (w 0x15c62a085708b0f 0x287a511c36b1445 0x15144f44a1f8122 0x270e0e989c293d3))) (q (q (w 0x29c20ebc1d70a69 0x124c07245358a8a 0x158e29c856281cb 0xe9a2dcc53d0b71) (w 0xe1c1f243a7870a 0x159629c856487cb 0x119215ac1cf0569 0x72c0fb44658712)) (q (w 0xe961c283a483ef 0x216a506c5431419 0x74c11d49df93be 0x27264e489f88477) (w 0x116a01fc1d5007d 0x14f452f445b8a1a 0x8ae0e6822a93f3 0x2a7a4f3c1d313cd)))))) (q (q (q (q (q (w 0x18b40014a5f8972 0x18be31780028c5b 0xa313c6270005 0x19540ed40038c52) (w 0x195632b81da8c53 0x76a32bc65903b5 0x1a441c741db8cb6 0xe3e34a838e8cb3)) (q (w 0x18fa321c6fb0c85 0x1b34322463f8dce 0x191e34686468c8b 0x1bb232dc7030d35) (w 0x1c14313468d8e0a 0x195638286548c4f 0xa32cc7050cb1 0x1bd434940038dea))) (q (q (w 0x195e37086568d23 0x1a721c7c6e1071d 0x1b0c31646938d86 0x1a5636186968c5b) (w 0x198a31ec6810c79 0x1a0433a46638d02 0x18be340862e8ceb 0x420e8c1d10021)) (q (w 0x74c00841e183c2 0x7560ea801083a7 0x420efc1df0021 0x1edc00846818ee6) (w 0x1a6e3aa80108d2f 0x4234ec7b90021 0x1c3c00846c38f62 0x2600481ee8023)))) (q (q (q (w 0x7ba006c00d03dd 0x14fc29b400f801e 0x14d6244853483df 0x2832072c54501c9) (w 0x73c4fc45378806 0x1b860cb8a828d9b 0x1b9e25d84b30d29 0x15ec2be89170fb1)) (q (w 0x1f443e6855b0b1a 0x78c2b885a08afb 0x7522b8c99b049e 0x244a376c00d0012) (w 0x44a2aec55d0abe 0x16c11b455f805a 0xcdc12382368deb 0x2c06f86fb867a))) (q (q (w 0x1c1631686728e07 0x1272387c5fd0fb1 0x29723aac5eb127a 0x1f643e0877386a2) (w 0x19fc17985fd060e 0x1ef407c849d0d7e 0xeea3d8c2af057e 0x1b9c0ed47b787ce)) (q (w 0x193445985ec8dcf 0x1dd439a8a69097a 0x1b923dcc1850372 0x1ee43e088a30afe) (w 0x1b962ad8185153a 0xabc375867f05e5 0x16d42be80f9061e 0x1b9450d848f0e6a))))) (q (q (q (q (w 0x109422284470fa6 0x1ef429987cf0f9a 0x1f5c2ec87c70bb6 0x1f4a2bec4690b9e) (w 0x1dd42ad81b9154a 0x1a1437b8a690bda 0x19f431989230c6e 0x16d407c82af05e6)) (q (w 0x2a74257848f0e6a 0x15f456a852b030a 0x17643e385330f9e 0x47453685cf0fae) (w 0xe6c27c846909ce 0x15f62ed87bd0f9a 0x1c3a372c5811469 0x1f443e683f91402))) (q (q (w 0x15f41cb84fb1566 0x105a2bec5d90b9e 0x5bc3ba470f8d52 0x1684127899a8f73) (w 0x175c2be48a38b36 0x186c12985868afb 0x18ba49ecad31227 0x27e60b8810301fa)) (q (w 0x4ac0bf805102bd 0x28364c585909403 0x58c06982e901dd 0x14ba50dc17d02be) (w 0x29c6288844d037a 0x18c2541c057046d 0x22d42f64a9f8426 0x9d42ac88b586ea)))) (q (q (q (w 0x1e5a552c59f0b36 0x2ace006800f0012 0x1bc21786a90825 0x2b861a8861c8d53) (w 0x1642571c6050f7d 0x1bc21784130aea 0x1a1c4c586830e0e 0x1f642fe87d095cb)) (q (w 0x2b9e07b8a608fb3 0x1d52574c471143d 0x1a94208475581f2 0x2bc1c046a58b1a) (w 0x186a0b1c34f02c6 0xd6c30d4aeb8912 0x2bbe07c849c95db 0x1d52578c02f03a1))) (q (q (w 0x1a5436e4755861e 0x3dc0c788be95e7 0x27742f54af5897a 0x2be637b8af786e2) (w 0x2bee35f893b0d16 0x195632a86db0ac5 0x60236dc4bd0df1 0x18043e84afd8106)) (q (w 0x2c062be8aff8faa 0x2b9c32685a70df1 0x2a9c3cb46f994d2 0x2bd2581c4e1150e) (w 0x6e439a877500de 0x50409e8796960b 0x244e4898616960f 0x4742734b098b82)))))))) (q (q (q (q (q (q (q (w 0x2c362e086169617 0x2c3e22e83df09c5 0x18d61ba86350b25 0xcda588c2eb0b91) (w 0x1872589c11d055e 0x2aca588c6171622 0x29de53b8ab38f9a 0x2c561b8868b0d59)) (q (w 0x293e588848d149d 0xe0258bc1ab06e1 0x1d5c1b28b198556 0x6a40cf87c10e22) (w 0x167258dc1850356 0x1cd258ec59f07ae 0x7420b4b1b9636 0x16e21d1c3a3093e))) (q (q (w 0x2c7e2f385ed05a6 0xfc61fa83f10821 0x1044026801d0c5d 0x32c232401d882a) (w 0x1ad2590c49b093e 0x127c0658465003a 0xff41f640cb8936 0x1a4436084f69647)) (q (w 0x104402683e489ef 0xd7c53b404d882a 0xcfc1268a570f82 0x240c28f43e584ea) (w 0x74351469186e2 0x1b0617085c88d47 0x4740a18ab50ee9 0xcf41ac823694ef)))) (q (q (q (w 0x2c9e329816c964b 0x185c30e85b11649 0x2ca61f684e107fa 0xcda595c3510671) (w 0x2ad2596c61b0b62 0x50c3ba818d14c6 0x184c19b4a63823a 0x2af655e851e965f)) (q (w 0x1f42598c5d715fd 0x2cd63df8b338c0a 0x6342ed89390f79 0x4e40a187570eea) (w 0x1f3c1d084e7023a 0x263457f8b31166a 0x17c11b4b358f8e 0x126c23c88c8966f))) (q (q (w 0x1c1c49d88b30196 0x10ac28d86c50d8e 0x4e419b4b398742 0x15bc1f2859c9677) (w 0x18541ac8ab31636 0x17c19e83390576 0x1efc53184ed07da 0x141428487571666)) (q (w 0x176c3de87d9129a 0x2ce43e9840d0f9a 0x2cc43e78b3509de 0x1f1c4c68aff0b4a) (w 0xf963e187950fae 0x1f044e68b1b06e1 0x291c19c833f06a2 0x22743e98b2900be))))) (q (q (q (q (w 0x1a2c20684e907be 0x298e35d89070d7e 0x13c421480750d1d 0x147c291816f07e2) (w 0x4c54a818d01fa 0x50c3cb87570eea 0x298c08e81470272 0x1f2c3e886050f7e)) (q (w 0x194c23887950f86 0x1b1c35d89070d7e 0xe8422e849b126a 0x15bc2cd43f18f9e) (w 0x1f5c1f887d894c7 0x2cc44c683e515fe 0x2c6c3ec43f18f8e 0x13bc59c851f0fa6))) (q (q (w 0x126c49a86c707e2 0x1f3c1d083e508ba 0x1f0c57f85a51662 0x26343e387d70f2a) (w 0xfc616e82c487cb 0x2bfa54ac33d0672 0xf961f28ab38bb2 0x1bcc29d838d163d)) (q (w 0x83c16986310dbe 0x164c46485ed0482 0x1b24363898b1166 0x9062ad851b1552) (w 0xce2169c90b02d9 0x37c239453b826a 0xe8424d46df89d2 0x2c7e22e849a9193)))) (q (q (q (w 0x11cc381c0e10e05 0x14ac2288b009653 0x13f45258b009667 0x2cd61f287c90fb2) (w 0x37c59cc3ed09d1 0x2cf653684730016 0x2a662578a990939 0x1ec24eec9dd06e1)) (q (w 0xcf23d8c45d0b62 0x50c53fc4e914fe 0x2b9c08e8a7e967f 0x11743d88b3f0eea) (w 0x1f4430287bf14da 0x12bc26587c70e6a 0x15f41c8840d1666 0x6141f287c915fe))) (q (q (w 0x12f43d84a7f966a 0x29b43e88b3f0e6a 0x2a72599c57d0722 0x1dd457283750bb6) (w 0x2c143e0857f1666 0x29b4302845d0f7e 0x14ac22987110fa2 0x15f41c887d7081a)) (q (w 0x6141f287c915fe 0x2b9653f87d3166a 0x2bfc57285d90f8d 0x17ac46c859095cb) (w 0x1a1434388b31316 0x15fc217831506ea 0x6dc0dc87110f82 0x2bec3e0457f830a)))))) (q (q (q (q (q (w 0xcec5238351153a 0x47427483ed00be 0x117454c8ae70f62 0x12bc0c2839114da) (w 0x15f439a84cb0f8e 0x1f4430287bf0fa2 0x12bc39a857f0eea 0x103453f87d315ca)) (q (w 0x1f2457f87d90fae 0x1bca2bfcb3507ca 0x1d44d447b18c62 0x1f6427e857e8f83) (w 0xdc21f2c3e50f92 0x140c1cd457f8602 0x1a844a945038a0e 0x2bcc2b24507809a))) (q (q (w 0x1a862c086168acb 0x132626784c90735 0x227a267cb0b1569 0x138a44fc48d0802) (w 0x4cc27346df8dbe 0xd0e1a183728267 0x23662e183550c35 0xcd419c80dd0589)) (q (w 0x172e17585ca94ff 0x186a54cc3931601 0x175c2994ae584a6 0x2c0607a816c95e7) (w 0x2c1620383fd09c5 0xce2200c4010735 0x160c30c4b0b8286 0xf942e78afe9667)))) (q (q (q (w 0x2cd61a6837c87cb 0x2cfe04581af02fd 0x1c44097808b02fd 0x67c0d487750eae) (w 0x2d0639a81850326 0x2d0e20d83d10775 0x287e0338a1f0f71 0x1ee25a2c3e70dbd)) (q (w 0x1174276811d160e 0x2a9c1ce80670936 0x1e5a3dcc41b083e 0x2bba3cbc0870102) (w 0x2c241cd4aef8972 0x2c261cb8b44960f 0x2c364a68b0d0735 0x27e60b7812113f1))) (q (q (w 0xe925a3c6cb0b21 0x9624e849b004a 0x187a5a4c057083d 0x37c5814b4b8a6a) (w 0x2d36460851e9607 0x2d3e14282890c61 0x5c25a8c3510669 0xd441bf4b53820a)) (q (w 0x2d5e0dd837e96ab 0x4ca1fdc3fb145d 0x1dd40c687570a12 0x1d5e3cb808b08e2) (w 0x2a223cbc0dd09cd 0x28be0c280f10302 0x2a26238814509d9 0x27425acc3fd0b35))))) (q (q (q (q (w 0x15ac45149d18876 0x28c25adc39b0882 0xff42b84b5d8882 0x2d7e16e82c28ae3) (w 0x28d25b0cb591145 0xb0419e45718ae2 0x28bc1ce849e96c7 0x240428f87570842)) (q (w 0x17b437b86ff1276 0x109421a8711153a 0x1f1c2ed83e50f8a 0x1f4c2ad85d9131a) (w 0x173c3eb85d70f9e 0x181455185ec8e23 0x15ec3638ac31166 0x1c4455482410a36))) (q (q (w 0x1e543e587d30ab6 0x175c3e785db0b4a 0x173c3eb85d9131a 0xcbc27342418c0e) (w 0x16f4234861b0b6a 0xe6c21d87b68e23 0x8da3abc94d0e22 0xcdc19c85af11ea)) (q (w 0xcfc1a88ac48f2b 0x1f2c53b87948f97 0x1d5c22087b907d6 0x1a2c329893b0f7e) (w 0x147c36786c50c0a 0x1f1c2ed87bd0f9a 0x173c3eb85d9131a 0x1f1412087d10a66)))) (q (q (q (w 0x90458d85d707ca 0x9063e48aff0fb2 0x1e562c686cb0a45 0x26623dcc4b70a45) (w 0x1f4e03387cf873a 0x24040b8849f0a46 0x1bdc37f86531276 0x11ac273498d8e02)) (q (w 0x4ce23881329333 0x2c42517cac10a45 0x1dd253bc3970b02 0x47450f816f027a) (w 0x85c1024a1f80ce 0x2a8e201839a840b 0x138a554c3970b0d 0x100c1f3891b1606))) (q (q (w 0x3741978b5e9583 0x2b8a561c4e70b6a 0x13a41f58237067a 0x176c56185b31606) (w 0x94c1f287c50fa2 0x2b8a561c6170c36 0x161c56184410eae 0x185c30d82531582)) (q (w 0x1f1412084ef0f9a 0x2bfc3e8853307ca 0x1d5e5988ab30fb2 0x2d424c6c1051319) (w 0x17ac18089cd0476 0x1efc0a18775131a 0x1ef44bd84e70c0a 0x1f242ed85ad0b5e))))))) (q (q (q (q (q (q (w 0xf943e2824109de 0x16dc55987c70fa2 0x2bfc3ab85bb0fae 0x1b2c2c9423b8fb2) (w 0x8ea120c43514b2 0x8ee3e48ab31542 0x8ec1f28b410f89 0x23ac19b423b8f92)) (q (w 0x41e083817c8d97 0x5c23abc39109ad 0x13ec36f47bf81ee 0x29723e4ca39099a) (w 0x1a0c2f587cb0b6e 0x1f2e326864b1166 0x5c42738ae90ee9 0x2a7407c87cb143e))) (q (q (w 0x61425785db0f7a 0x132c3e387d70a5e 0x1084033873509a6 0x14ac57f857d07a2) (w 0x2a6449087d909fa 0x1f341f287c50476 0x29ba11dc7d115c6 0x16fc30d43e581ea)) (q (w 0x15f607084728997 0x287239ac4391471 0x17dc2cd477589fa 0x18622fbc5810c2e) (w 0x2d1c52c47c5849e 0xffc03147cb886a 0x1f36119833887ff 0x1f5e3f984bd0e6d)))) (q (q (q (w 0x1fca3ecc1a90e6d 0x17fc3ed498d862a 0x131418a8690939b 0x1444286839a8d23) (w 0xce416e833c943f 0x3c006879a9533 0x4e419c4a9d8fd2 0xbc13382049543)) (q (w 0x99e0048a9c840b 0x18723ecc7d90e25 0x2141384a9d86b6 0x2b0607b87369567) (w 0x9ca561c0930845 0x186a562c9f7040e 0xdc1394ae385ba 0x28b62468a2c95d3))) (q (q (w 0x270e13889c304e5 0x2bfe27480df09c5 0x5fa4bcc0f712f1 0x139a581c12d0366) (w 0x108258dc48d090a 0x16d42f14b318136 0x292c26b4b418a66 0x2d9615d8334968f)) (q (w 0x104a3d8c7b10b71 0xe4c26c496f92de 0x2cb427344d589aa 0x1366284813906b6) (w 0x14ba133c7e904cd 0x4bc59f4b2d888e 0x67c3bb8759167f 0xcda5b3c7370326))))) (q (q (q (q (w 0x13fc5964b698582 0x2dae0c28b670fca 0x2a1c06b80350f35 0x22c0bf81810842) (w 0x2d9c3f28447030a 0x2dac0c3875896cf 0x2d9e39b8b670eee 0x9c25b5c35d06fd)) (q (w 0x156c45a4b6d811a 0x155410348b584fe 0x934127861c96df 0x86e10d820696e3) (w 0x2dce04380810f35 0x9b25bac1b50705 0x37419a4b7783fa 0x2c0894b798672))) (q (q (w 0x584128806296f7 0xeac1cd425182be 0x12242e44b7d9236 0x17fc2dc4b7f8b5a) (w 0xb3c33986f1056a 0x2e0e0d187529703 0xb125c2c94d09cd 0xb40ea4b8785c2)) (q (w 0xa444c24b8981b2 0x19b412f4b8b83c6 0x28ce0848a328cdb 0x752495c92b06e9) (w 0x121c2004b8d81b2 0x270a200c4ed09d2 0x26a25c7c27300b6 0x8cc54a423d847a)))) (q (q (q (w 0x74c0e882729723 0x24ae183892a9727 0x5f2454c8a905ed 0xf3c20041098212) (w 0x5fa200c423083e 0x8a451f4b958282 0x2b7a5cbc25b05ee 0xa8459a4adf84fe)) (q (w 0x1a0c49182f09733 0x172e30985ca9737 0x60a5cec47309d9 0x13a25cfc13d01b6) (w 0x2dea5d0c12f0a12 0x2c9419b4b7b800a 0x11cc24384e8964b 0x93c2c34ba39592))) (q (q (w 0x2e9e1be8619174b 0x28225d4c1f510c5 0x11a45c24a09875a 0xf4c2104bab8736) (w 0x2e125d6c4411146 0x2bae1c9850115d6 0x2ebe298850d1241 0x18725d8c097076d)) (q (w 0x15ac2cd4bb38b0a 0x1c403d870c976b 0x1dfc036871a976f 0xe8420a4bb7976e) (w 0x1e5621587949773 0x148a5d4cba90fc9 0xe844bc496f92de 0x2ef6082849c9777)))))) (q (q (q (q (q (w 0x205c3bd81970e2d 0x2f0627a851e977f 0x29ba5e1c0f512fd 0x2c5444e4bc5820a) (w 0x1e343c4877f0ef6 0xe8420b4b158f02 0x1dea5e3c8451102 0x208a5e4c81300f6)) (q (w 0x1a5a5e5c7290532 0x2f3643b800d0012 0x2f3e149828d0011 0x2f46149828d0dd9) (w 0x200c00680090f3d 0x74c0e8826c97a7 0x2bc25eac00d0012 0x2bc6137826d00aa))) (q (q (w 0x2bc25e9c00f17a5 0x3c5ea4bd796f2 0x2f5e5eb833897ab 0x343404bd9845e) (w 0x1e1c00787870012 0x2f7600787a297b7 0x206c11782330012 0x240068bdc97bf)) (q (w 0x2543d14bdd9036 0x1684201899a97c3 0x2540f0499b8b3a 0x23c5f04be3811e) (w 0x2d365a685ea97c3 0x2f9609d813f0f45 0x20525f3c0e109d9 0x17645f4c81d0742)))) (q (q (q (w 0xb8c19a4beb8bae 0x87410c826c97db 0x2fc61ac8a7e97df 0x185a509ca130b91) (w 0x160c5c54ae595ca 0x8bc4fa83389717 0x2fb616d8bec97e7 0x21122e3ca130b8d)) (q (w 0x1682509c42d086a 0x10d44614bf591e6 0x104a5fcc1a917ef 0x4a40844bfb8e0e) (w 0x2ff602d82388213 0x254044808f0021 0x43404a818297ff 0x11bc4cb8a329803))) (q (q (w 0x8cc0a18c0103a6 0x2e3404f8182932f 0x5fc02b83389467 0xb1419e4c03827e) (w 0x5fc5c48336980b 0x301e2dd86189713 0xdfa5c4cc031711 0x101c2c34c038696)) (q (w 0xb9c604c61b0c32 0x30361aa83349817 0x18a607c21904e1 0x18e0ae81610812) (w 0x155a204c5d71681 0x26525a0c5d703de 0xe0a4f2c00b13ca 0x2bcc2da4c118642))))) (q (q (q (q (w 0xdfa06fcb6901be 0x16d25b4c34b1816 0x6a43e54c1389ba 0x7ec55947cb898a) (w 0x7ec042826a9567 0x114c1cd4c15852a 0xcc1384c17889a 0xa445ed4c19805a)) (q (w 0x17f43c54c1b852e 0x2040438680983b 0x307e21585208d03 0x2fbc13880570471) (w 0x308610e821903c6 0x9fc2c7c55b0b1d 0x126c4a284109847 0x30961ad8aa0928b))) (q (q (w 0x10a613c35106f9 0x148c20a83cb0036 0x18721e5c42d014e 0x18143c54c29929a) (w 0x30b602e81489857 0x30be2e183550c31 0x2fb4618c6f51341 0x173c300878e9867)) (q (w 0x18043c54c358f16 0x6ac3984c378f1e 0x30ee1908c269873 0x309a61ec8f30a55) (w 0x253430d4c3f854e 0x310e2ca86169883 0x712615cc2b0ef1 0x11541cd4c458892)))) (q (q (q (w 0x312613a88ae988f 0x139a622c4451889 0xd9c30d4c4b8272 0x1d4c0cf873086cf) (w 0x1d5625e8754989b 0x1ce2627c4ef0c39 0x1d02628c80d097a 0x238a629c7370bc2)) (q (w 0x12e443548e3896e 0x2132471c8e30e9e 0xfe459e48d391a6 0x234c42d4c558dbe) (w 0x12e441d48d391c6 0x12e43a44c578e7e 0x12e44344c5990ca 0x15c1364c5b8e9a))) (q (q (w 0x115c5db4c5d84e2 0xc7c5ed4c5f888a 0x3e43984c618642 0x2eb61c88bac98c7) (w 0x1d2462c80f90d71 0x15b44cd46b990ca 0x2c060c38b009337 0xfee44f83fb0835)) (q (w 0x29f61ec850914f9 0x194c47885d50fd9 0x22243c58a590d9e 0x6ec53e81b10e4a) (w 0x21940c284af0e92 0x235c03383fb113e 0x149c26a848d10e2 0x1efe3df878a94fb))))))))) (q (q (q (q (q (q (q (q (w 0x319603381850e92 0x1ae443f854904bd 0x174421a82810b26 0x175439287d10fda) (w 0x262c63281b50136 0x1b3c36486390ca6 0x21940c288890a3e 0xac445446b980ce)) (q (w 0x222c40381f501f2 0x173c595887f0fda 0x8dc3e885d10baa 0x168413a82a10536) (w 0x13bc53e85170d72 0xfac1ec84af0e92 0x137c24688d700ce 0x227c20d83fb0722))) (q (q (w 0x149c26a885510e2 0x72404581c68563 0x974470880687b3 0x22c3e88a230686) (w 0x1efc03381850136 0x564284888f16b6 0x1a2c31c865307b2 0xac440f851f0d9e)) (q (w 0x1d24277885509aa 0x19c4328185095e 0xe4426f848d11ae 0x227c20d852707f6) (w 0x23c4c0415990e2 0xd0e27784e68563 0x14e41c2839f0ac9 0x1c340d6878287b3)))) (q (q (q (w 0x10ac3f043fb91d2 0x149e27f88f88a2f 0x1f8a2b2ca370a61 0x10ac29146b99582) (w 0x1f462e2839a8f7f 0x14da0ebc53f03ad 0x124c2e54537849e 0xffe02983fe8a7f)) (q (w 0x2efa2c4c5430b11 0xdc5b743fb87f6 0x1a0604586808b97 0x1bb2454c5bd159d) (w 0x16a45c046ed801e 0x23a62208bb491c3 0x2b2a511c1eb1715 0xe645754a7d8972))) (q (q (w 0x2b060f48b688733 0x266a4f2c13d13c9 0xe841ec499b83c6 0x1ede1c887b687b3) (w 0x1572388c5010e21 0x13443e4455d8a72 0x44400381148f93 0x37e16080de8223)) (q (w 0x58a08ac00b1721 0x6ac34841638376 0x2b2e12585868d23 0xe8421680710829) (w 0x2bae4c78b34959f 0x1dba360c5af0d81 0x2f4a5adc86d031a 0x1c0a448039006))))) (q (q (q (q (w 0xcc0c04149800a 0x3ac094806296d3 0xdf2031c00b06ba 0x154c10d40eb931e) (w 0x240428f4553806e 0x212c216872c96df 0x2e2e18c837c9703 0xe842a74b9197aa)) (q (w 0x15042a1859c976b 0x212c1d08886977f 0x3196094810697a7 0x1d72633c05f0c49) (w 0x156c44d4c69833e 0x6c454b4c6b910e 0xdde1bb8618952f 0x282224ac49501dd))) (q (q (w 0x10bc41e4c6d812e 0x2644de4c6f8e3e 0x31ce0d4873098e3 0x31d6441855b112d) (w 0x31de43f855b1119 0x3463cc00f1725 0x31ee1468293179e 0x24006800f0d39)) (q (w 0xfe45ac4c7d90f2 0x102e205806496b3 0xcda63fc0d7066d 0x7a44c386f58dea) (w 0xa9c5024c818696 0x320e2c1861c940b 0x2cca642c4bd0e61 0xcd2643c5830b8e)))) (q (q (q (w 0x1bb217cc26b05f2 0x98c1be4c89856e 0x108a131c34b130e 0xdf24c3c09913b6) (w 0x1f8a4edc3210526 0x156c2f44c8b8fae 0x5145f38336991b 0x48408f862e97cf)) (q (w 0x324609c84e8991f 0x1862605c1e91815 0x2aa42e445c78b8e 0x161a554cc090b8e) (w 0x93c2e34c93960a 0x11741a14c959552 0x325e00582368687 0x168260ecc1d0f25))) (q (q (w 0x5145784c99888a 0x326e1d0877e95e3 0x3072065c3a10195 0x3e44e04c9d86a2) (w 0xcda4e0c30f097a 0x17c5154c9f86aa 0x247c1b74ca180b6 0x34007873286df)) (q (w 0x1d163a280090e8a 0x3c00680090d85 0x8bc5bc4ca390e2 0x3c00481d2994b) (w 0x21040fa87e0994f 0x1fec30288429953 0x200c3028ca29957 0xb1c07682ed195b)))))) (q (q (q (q (q (w 0xb1e300880a81db 0x26540acc1590c0a 0x4f400582ed01aa 0xbb40ac8a3285db) (w 0x1c005800f027a 0x2e72076c48d01da 0x50c11b800b00be 0xf440e280ed1616)) (q (w 0x21a2076c48d0736 0x3b20acc6010a3e 0x175451c861b0a12 0x165c2fc85cf0ba6) (w 0xdfc30c85430b02 0xa841558aad12d2 0x180465140ed86fa 0x16ec2e1800f179a))) (q (q (w 0xa8455680ed0a8a 0x180c40140ed86fa 0xd7c1a8836305db 0x1814301888a9467) (w 0x2ab41638806955b 0x173c556c351058f 0x181440140ed81da 0x2f340e98a33066a)) (q (w 0x1bb400780091946 0xc7c2a18583001a 0x200e2e780ed0642 0x17cc40183770b39) (w 0x1862076c0ed0bea 0x3844ca437786a2 0x200e03888468beb 0x28ce3018601100d)))) (q (q (q (w 0x2e7608280f50e81 0x1eb2657c5090389 0x32c6006800f0012 0x32ce0d1819f0e11) (w 0x1c7a35ccb9d0d71 0x425cec18f0326 0x21846584011801a 0x32d61af837e9963)) (q (w 0x2f3265bc30f0e91 0x7d44c14bcd801e 0x221265dc06d1973 0x168265ec7f303ea) (w 0x1ec20b4cbf8892 0x330e08282f49983 0x96a662c1b50701 0xb40be4cc78452))) (q (q (w 0x332e13f83729993 0xdc2666c1910e85 0x205a667c3070322 0x1b44bf4cd1999a) (w 0x19d43794cd384fa 0x335614c83808ceb 0x335e18389eb15bd 0x9c266cc29f0701)) (q (w 0x6e40bf4cdb83f6 0x337e036878099bb 0x5f258bc315162d 0x33860968b899712) (w 0x1ea2671cb4f0de5 0x2a4a147c28f052a 0x234c2f54a938986 0x339e0448b0299cb))))) (q (q (q (q (w 0x23fa674c6b90f01 0x6443a04ceb8262 0x33be078816c99db 0x2132678c47113dd) (w 0x2240bf49a39346 0x260603f898099e7 0x1d0267ac09304dd 0x4ac4a04cf78d22)) (q (w 0x33ee1f5841e99f3 0x6c45c44cfd8102 0x100267fc34f025a 0xa443d44d018132) (w 0xdc2114d03852e 0x34160d38740806f 0x1eda683c19d0e81 0x13ec5a24d098872))) (q (q (w 0x27ac6674b45872e 0xb7416d896893d7 0x1c740d4874085bb 0x313e2bd8c4e9a17) (w 0x2532686c60510a9 0xbc10d4d0f963a 0x343668687fc8437 0x186a688c49102cd)) (q (w 0x16dc6464d138b76 0x2624203839a991b 0x22cc1164d158b3e 0x345e1558cbe845b) (w 0x14bc29885111471 0x34662e089d08a23 0x1c72377c6ef0b71 0x1cc3164d1b998a)))) (q (q (q (w 0x16f430d4d1d80ee 0x348622b852e9a3f 0x3452691c1c11659 0x26cc3f14d15891a) (w 0x239c12e4d25902a 0x113e2278c469a4f 0x1862623c5fd10a9 0x30a2694c2e705c6)) (q (w 0x11f42dc4d2b963a 0x168223ec5e90bda 0x185a696c56708aa 0x12245364d2f9406) (w 0x34ce51c852c9a63 0x1e0269ac1bd0ec1 0x341440a4ced99da 0x34de18487589a0b))) (q (q (w 0x275a382c7050569 0x23342914d3984fa 0x14ee119853a919b 0xda2589cb1305e5) (w 0xda619b833d048e 0xe0018649024d 0x49e0b888e704c1 0x1282324c09904e1)) (q (w 0x8ea1c4c3850712 0x19c0f8825904e2 0x33438248e784ea 0xa1c1ba4705839e) (w 0x13aa182c3051a77 0x1b141ef893b163e 0x2ad2275c5231516 0x27da58fc105127e))))))) (q (q (q (q (q (q (w 0x1b447d4d3d8126 0x17f42fd888a9a7f 0x350e5f9823a9a83 0x9ca6a2c93b1779) (w 0x9f469f4d478132 0x352604c89f69a7f 0x284c38d842b0e4d 0x1c9e2fe88648e37)) (q (w 0x27b2509c5fd0fe9 0x16826a5c30701f2 0x11242b68d4d8552 0x1cdc5e287309a9f) (w 0x272c4c687369aa3 0x272c512873a931b 0x126435c8c629397 0x318e03d8170944b))) (q (q (w 0x346534d5381ee 0xd641aa8cb0994f 0xc441a381da9aab 0x9fc47283730626) (w 0x356616787049aaf 0x356e4218601108d 0x2f3237ac6f50669 0x35763008bcd90ee)) (q (w 0x193a641c3591905 0x17c5914a0d941a 0x222430088909abf 0x358e30088709ac3) (w 0x359644b86011119 0x359e27984f10d31 0x1b326b4c8a50691 0x24a46614d6b81a2)))) (q (q (q (w 0x35b61a386289253 0x35be0cc892906e9 0x1836306860914e5 0x327a09ac13519d5) (w 0x42675c00d1912 0x32fa008c009001e 0x1c126b8c2a90ade 0x19e417b4d73859a)) (q (w 0x35d646c82c48cf3 0x35de383893b0195 0x22225dac1f51769 0x17b26bcc8950bfa) (w 0xcda6bdc309096e 0x34dc3b64d7d8576 0x1f8418488489a6f 0x24007869a9aff))) (q (q (w 0x142430e4d81801a 0x361615782f69b07 0x117c3474d87866a 0x36260c6875c88bf) (w 0x1bb26c5c245194d 0xd444aa8aa9054e 0x363e30088549b1b 0xd8c6434d9190b2)) (q (w 0x3656300888e9b27 0x223c44480ed1119 0xd8c1af8cac9b2f 0x2034302888c9b33) (w 0x6340cb870a9b37 0x7a41af8c089b3b 0x368637686f49b3f 0x203a6d1c5ff100d))))) (q (q (q (q (w 0x1e4a6d2c6050bfa 0x18143f64b5b96b6 0x2e0c3864da78fb6 0x18f41e54b839b3a) (w 0x17fc44c43cb9ace 0x17ec4054d9d8c06 0x1d8a6cecd9d101e 0x16fc6044da98312)) (q (w 0x33626d6c1e91b57 0xa841be4daf869a 0x6640c9873a9b63 0x30e60cc8c389b67) (w 0x31340c9818d0e5d 0xdf415581c4989b 0xe844404db586fe 0x202430288889b6f))) (q (q (w 0x1bb465383349b73 0x36f62ad82409b77 0x36fe4118601103d 0x37063fb8605103d) (w 0x2d426e1c29f1989 0x1c840084dc5994e 0x1cbc0d4870a8023 0xd8c6e14cb39966)) (q (w 0x372603681709b8f 0x31ca6e5c5fd0e91 0x64c3844c73832e 0x2422639cc730e1a) (w 0x4b419c49098636 0x209c2fe881e9b9b 0x6ec14f837a9b9f 0x368e6d28da286f7)))) (q (q (q (w 0x223e6d18da5111d 0x7125abc36516ad 0xdf414f824f1b06 0x7a46c94d8386fe) (w 0x36962ed82c69b27 0x22625ddc07b1775 0x176c6cacd411b2a 0x4e418c8db49ba3)) (q (w 0x322419a8337194e 0xd444aa80ed1b26 0x32246408aa89b6b 0xcd26e9c35112aa) (w 0x171c17d85851596 0x17546e981e91b06 0xd4428c82571b6a 0x360e6d28dd10bb6))) (q (q (w 0x36d6402860510fd 0x312c19b83990af9 0x7142bec1390a12 0x176c613837f054a) (w 0xc6c6d28dd106a2 0x360e28c84991b06 0xdea6e9c11d05a5 0x10b4394437b86c2)) (q (w 0x130434c4dd5908e 0x2332260c4310866 0x3202466c07b0856 0x10b45fd4c81856e) (w 0xd8c6d84bfb8d8a 0x1f163e28c089b63 0x2f326ebc5cf1b35 0x6ec0b042ed85da)))))) (q (q (q (q (q (w 0x360c2f08d9082c3 0x17fc3a84d838bb6 0x93c15645ff8e72 0x10d41408592855b) (w 0x18143a44dd98ab6 0x372c3a84ddb8e72 0x23be477825c9b97 0x1d226c0c7651b01)) (q (w 0x21526eec74d0c02 0x1f45ca4c5998b2 0x377e0858afc972b 0x244648885fd0d85) (w 0x102a401c8030e51 0x181c6d1425584aa 0x28961778a248817 0x3662605c2e31815))) (q (q (w 0x3b46c94d9986a2 0x33e60d78cf89b27 0x18a63fc0d918fd 0x2efc4c2406383d2) (w 0x24f6285893c930b 0x34fa643c1e9190d 0x6546694d3f832a 0x15f61ad857c99a7)) (q (w 0x1ba26d1c4df0671 0x6c40314de18362 0x24f62de893c80c7 0x3452131c31904c5) (w 0x1645d14d15977e 0x121c1cb8b389bc7 0x2a0a243c99508e6 0xadc6c64b39848a)))) (q (q (q (w 0xd445958337048a 0x363419a4de59ba2 0x32042e3824f046e 0x50c6f24de786a2) (w 0x17546e88c271b06 0x37a61258ca69bcb 0xc6418e85c71616 0x25546c18de50636)) (q (w 0x371218ecdd106a2 0xc741634d838dda 0x186c53b87d0863b 0x29d23e8c1ed129a) (w 0x8da6e2c351057e 0xc6465a4de5848a 0xc762ed831c996b 0xc74393c72710d9))) (q (q (w 0x180c3ff4deb8372 0x37b618d8c268c07 0x37be434860110c9 0x21926f8c31d0372) (w 0x37d63ff8df38c0a 0x6e46f58df11b8a 0x4e456b4dc5863a 0x326e64d878895af)) (q (w 0x226c6f5c4bd0ea1 0x311e623885c9be3 0x37b26fbc31d1bdd 0xcdc6f4824b1b1a) (w 0xd442e389551656 0x2b2c17d8b509b1b 0x14ac6138a6d188a 0x27a45018de7156e))))) (q (q (q (q (w 0x13f40a28a5d028e 0x36341a885c7037e 0x37446fb82571902 0x712640c2c71b8a) (w 0x176c6404dc58afa 0x2e945704c818baa 0x2ee25a2c4fd168a 0xc646014ba5920e)) (q (w 0x300e17d83348633 0x2b562988ad509ad 0x370a628cc510ff9 0x34442964dc3869a) (w 0x63c385450d8a1a 0x2a1654287308e17 0x34463c981870edd 0x379e1a6834b18f9))) (q (q (w 0x37b61a6834b1799 0x37de29788d50dbd 0x1c2a550c34f1541 0x21a2385ca85030e) (w 0x37e618e86038c06 0x14bc2968537149d 0xd441c18df909fa 0x37e66ca8c8106fe)) (q (w 0x13f429689e90c35 0x32d464a83809bf7 0xbb26fecc811b2a 0xc6c6fe835106c6) (w 0x32046ca8cb51bf2 0xc746fd8cb09bf3 0x2ab465a890912ee 0x17546408d951bf2)))) (q (q (q (w 0xe261c4882a9213 0x25de42a84bd0e91 0x24c2556c4fd0a5d 0x176c4844c8189fa) (w 0x32c6149823a9213 0x1ffa65ac0850389 0x1d1a3fec7fd096e 0x1d326fcc853097a)) (q (w 0x36a43c14dfb897a 0x8ea6d4cb830e3e 0x12dc42e49099212 0xd844a34dfd90da) (w 0x37fe0c38762928f 0x1c8a700c1431431 0x138a391c8810502 0x61c3b54e0388da))) (q (q (w 0x18143924e058e9a 0x38260c3874e9c0f 0x3252484c5e11211 0xbe218cc3810632) (w 0x171c6c68de902ea 0x25546138b8b0636 0x5cc17f42f986a2 0x32546448c9f04c6)) (q (w 0xbe41bc828d0526 0x37120b9c35112aa 0x374448481730532 0x2cf4582861c82e7) (w 0x280c0b98b4509fa 0x98c2e282ff01ae 0x32543e28c89193e 0x25541bc828d0526)))))))) (q (q (q (q (q (q (q (w 0x5ce6e8890906a2 0xc6c2e38de91805 0x25540b98c271716 0x178418c8dd106a2) (w 0x2e420b9cdd106a2 0x98e502829b1446 0x242413185db02e5 0xb1c6e8835112aa)) (q (w 0x11c05b41738bb6 0x1d4c0cd870c808f 0x2f6a131c70b150a 0xa7c3a28d81030e) (w 0x12dc43342f984c6 0x203218cc89310ae 0x18144bb431b8ffa 0x33621bccc511b36))) (q (q (w 0x177c0b9436386c6 0x1c2e0cb8a5882e7 0x31723fec22f194d 0xc5445a490983f2) (w 0x36cc61c877a940b 0x2d160d48716950b 0x2ffa5c5c13b020d 0x1cca5c8cbe1035a)) (q (w 0x4fc5f28be18356 0x2a140c28b9102fe 0x2e2e0c28a851716 0x2f963fb81ab0e71) (w 0x1826305860914ad 0x2ffe19c835919d5 0x36fa601c0890391 0x5145924c518bb6)))) (q (q (q (w 0x33660058c95857a 0x2ffe5ff823119d5 0x3772628c17318a1 0x21fa675c8b5062a) (w 0x33ac6c6c8830c02 0x33ae628823b0bb6 0x26c26e2c2bd1649 0x131462949b1867e)) (q (w 0x314e1778ceb096e 0x2a14397835b19c1 0x314c0c281a50356 0x31466288dd102e6) (w 0xcdc114833f1375 0xaf40e949bb867a 0x21da629c339066e 0x176c6b04ce19ac6))) (q (q (w 0x1d32628cc5119d7 0xc546ed4d61862a 0x11742778abc9ac7 0x1cea55ec4ed09d2) (w 0x6144a08b45968a 0x1d740cf873a9c17 0x36243bd4e0d8256 0x383e2628dda9b13)) (q (w 0x36fa628cc511b49 0x3846119833d057e 0xa2c135807f0e11 0xcfc58b837304ea) (w 0x27f258bc2330672 0x139c1f484670b0e 0x12dc2778d9109d2 0x1a244808523183e))))) (q (q (q (q (w 0x34f46ad842b162e 0x38446708bff03f2 0xce419e8359057e 0x11f24fec1730466) (w 0xdc41ba82d719c6 0xfac6554b178bd2 0x147c21584ef09d2 0x358c2f64ce38a46)) (q (w 0x338c36388b30ab6 0x27f47078dc11b6a 0x27f66288dd102e6 0x27f64fe81471b49) (w 0x338e0ea81d30679 0x1e7e3cf86050d85 0x1a446ee4d6399c6 0x383e06d89ef09de))) (q (q (w 0x383c17f830115a1 0x7e46df84b7057a 0x176c6c88ce1194e 0xcf464f833f06b2) (w 0x3694568c2bd18a6 0x176c4414e0f8ab6 0x1784707887f0c02 0x31446e881731ac6)) (q (w 0x18043614d6393fa 0x383e2ed8dd18d2e 0x358c70781451b49 0x6643a949fd93fa) (w 0x139a6b1cd89034a 0x2f843d14d898a12 0x6940d5872e97c3 0x1e7a6d2ce0d0256)))) (q (q (q (w 0x2f82706c10710fa 0x2e2c7068da5027a 0x5cc4fe8a85030a 0x15fa4fecceb18a2) (w 0xb7c0b2457f867e 0x43e047810e85bf 0x27f64fe85db1ac9 0x2d225c5c1470d39)) (q (w 0x300c0c14b4980be 0xc4c69d4c0382fa 0x1b96372839a8627 0x1d32484c2971211) (w 0x7e41364c5194f6 0x2c5d14ceb852e 0x1f346294d3b80be 0x314c69d83388f9b))) (q (q (w 0x34ee0ea8b2498a7 0x1682687c6151a1d 0xe6c6b2c9d10ade 0x9d45df8d0e9c1b) (w 0x383e19f84ef14ae 0xfb2571c2e115c5 0x254a4b1c96312ce 0x124239862308ea)) (q (w 0x2fa440940498016 0x1ca4300872497d3 0x9d413e85a308aa 0x15bc19f861514ae) (w 0x13bc02f8bff0672 0xaf4671445599c2 0x13146ee4a57964a 0xe6c52b84551c23)))))) (q (q (q (q (q (w 0x140411d8ce11b7e 0x5cc2738a6509da 0x157222ac9fd1b2a 0x18042a787af1062) (w 0x105c13b82590e9a 0x1b54188831506e6 0x1aec57d868b120e 0x13ac24d84270d7e)) (q (w 0x364423983a108ea 0x13a41ef85e108ba 0x36347088d5b1b7e 0x17c1f58339067e) (w 0x8ec0b98a570e06 0x9666ca84e908aa 0x295c38185e11745 0x115412c84db1b2a))) (q (q (w 0x24245ff4259858e 0x156414b85a088ab 0x2b44235800f13a2 0x29dc22a8ce307da) (w 0xd5470784e709d2 0x36fc6c887cd096e 0x288c0b982c719c2 0x27f412c8d950bc2)) (q (w 0x274420d42598bb6 0x5140a38dd088ab 0x154312425984b2 0x964163405d80ba) (w 0x6ac38442598bb6 0x382c4a084eb835a 0x6140838be1030a 0x4bc0d2869a820f)))) (q (q (q (w 0x25b40838da50f46 0x36244134107830a 0x9640838a848a9f 0x118c22f410782e6) (w 0x117e2248cfc84b3 0x1cfa231c43f0a55 0x50454d455d8322 0x1f3604d8b928d37)) (q (w 0x2e8a4a0ca031225 0x138a4b6c00b028e 0x4f44cc4a5787d2 0xe5c1fe86de9333) (w 0x15c42a08b6094cb 0x15042a1859a8ae3 0xbf617e833c8a83 0x2a6e1f4814709d1))) (q (q (w 0x2b461f58a8709d1 0x2d86472827f123d 0x29b25c9c46f13dd 0x100c5274a5794ae) (w 0x1d225d1c4cd146e 0xfac4b64be181ea 0x33f6145863499c7 0xbd4674ca2519d1)) (q (w 0x24f44904da583ea 0x382e22284398872 0x1072707c2a1194d 0x50c5c44e1389b6) (w 0x2bf60868afc9c2b 0x29b270bc9970679 0x60a70cc39708d2 0x190c01d4e1b96f6))))) (q (q (q (q (w 0x38762fe885c8077 0x2afa70fc2331589 0x10fc5834abf8806 0x35606a80ee887f) (w 0x434077c0970305 0x38864e587dc821b 0x31cc3a18b9d0f05 0x21940cc881e973b)) (q (w 0x1e2c0c9874898e7 0x1d240ce87669c47 0x1cec0c3877a9c4b 0x6443974e278eba) (w 0x207c0d587489c53 0x38b615280bc9c57 0x229e66780f5114d 0x10b40388bfb0a41))) (q (q (w 0x1d0c0d3871e97f7 0x242c56e44eb89d6 0x2c645ce490b885a 0x38be0c887089633) (w 0x114c2984e31832a 0x38d60df85109c67 0x2192714c18b1c51 0x62c3c14e2b9c56)) (q (w 0x358e6b188170ec6 0x2a1440b8ccd0f05 0x3336497816c950b 0x1e3271bc29d1a59) (w 0x18a271cc77f0856 0x2d1440b43118622 0x7047194b4589d6 0x38ee4c683749c67)))) (q (q (q (w 0x38a4398819d0ea5 0x62c4134e279c4e 0x7d44b54e298ede 0xaec11786ec92d7) (w 0x1b2e29d86ca9c7b 0x38f619c8e3d066d 0x2ca71fc8eb0df5 0x2f943ff4e418446)) (q (w 0x390e14b8cda97cb 0x1cca1b7c98d06dd 0x74c19a4e4599f2 0x14ec36588eb0262) (w 0x14ee11981d28263 0xdc413a833f17ad 0x331e13a8cc68d97 0x391e44081f50fdd))) (q (q (w 0x318a724c1930e71 0x6dc298492f925e 0x15cc2c74e4b88a6 0x393632186848ae7) (w 0x2baa365c6cb06e9 0x393e1a88c090f8a 0x332a707c2a71c1d 0x3dc3a648a5914a)) (q (w 0x394e137823a9ca3 0x33a635c8ce90eed 0x25e233cc1f50cf1 0x24dc2504e5580f6) (w 0x395e1d084a0926f 0xa6018802907b9 0x20ec3f08bc50efd 0x1e245e287ea9cb3))))))) (q (q (q (q (q (q (w 0x25cc0b84e5b90a6 0x7d44974e5d8826 0xbe01782069cbf 0x3986190831f17a9) (w 0x86e136821b04dd 0x1e043f18cb910a5 0x337e66f871c9cc7 0x309c1a8831f14fd)) (q (w 0xc7c4aa87fc9ccb 0x309c1a88c3b1cca 0x399603781708ffb 0x23ea3b9c5bb0ee5) (w 0x148a733c06f0516 0x2042104e699206 0xedc1f586969cd7 0xfdc2c84e6d883e))) (q (q (w 0x10c436286e30a42 0x39be262874c87ef 0x29a738c07b0829 0xc544bf4e73886a) (w 0x349e69381709ceb 0x108273bc1ab0e99 0x39ee4238e79873a 0x120624080c10d1d)) (q (w 0x1a3e4728e4d0231 0x13c011820d0479 0x5bc12f825d018e 0xb44329863902e2) (w 0x8c027862e841b 0x5bc12f825d018e 0x1ec32588bd18c6 0x13e6b088968047)))) (q (q (q (w 0x264211ec5831799 0x148c39486cf0d16 0x4b40d7817c85a3 0xdd410683728c5f) (w 0x3040b6420d8d16 0x1a5a060c0f30232 0x2f32079c08300fa 0xd841ae8155140e)) (q (w 0x61407986e882ab 0xd863a681a90e52 0x2a60ae80a91989 0xd3c0aec3651b39) (w 0x34c06b817f0152 0x1d340d4872906c2 0x2a673b8823030a 0x2a43b5819f0e99))) (q (q (w 0x1e3c0c9874c8153 0x3cc0c040a98152 0x1ca43b5817d0252 0x64c0d4819f0f1e) (w 0x2a60c280a90e9a 0x287a069c34f1b39 0x2d2094c52d1c66 0x59a05ac52502ae)) (q (w 0x2d2057c52f015e 0xe0205aca1f07b6 0x14bc60b8491015e 0x61405488690252) (w 0x88c5e640af90ee 0x2d4057835d02aa 0x61405488690252 0x5740b040af90ee))))) (q (q (q (q (w 0x14bc60b81630922 0x21a443b81850252 0x263c05784ff0152 0x6140948a3902e6) (w 0x21dc054886914e2 0x2f40ad8380815f 0x61427f852e816b 0x14320aac0a910d2)) (q (w 0x2ac248890d01a6 0x4a40578155182e 0x614054886910ee 0x2be6258d9c8157) (w 0x305c44f848516ae 0x2a443481850252 0x2dac5e640d390ee 0x14bc1ed80b5054a))) (q (q (w 0x2ac1bd80d315aa 0x29c40948a371472 0x2a4434818510ee 0x10140978a1a8157) (w 0x21a40c28a37098e 0x1d340c7878f0152 0x1ca443b8155113e 0x4bc12840b58156)) (q (w 0x269c26b84911402 0x1e3c0548869030a 0x21dc44f874d031e 0x2ac394815507aa) (w 0x181444540b5816a 0x101450d812d1016 0x21a40c28a3909a2 0x1d340c7878f0152)))) (q (q (q (w 0x1ca443b8155113e 0x21a2055c0b50156 0x2ac29680a909fe 0x2ae0548869030a) (w 0x305c0c284f90a59 0x2ac3b5819b0e52 0x21dc05488690e9a 0x12144e78d9c816b)) (q (w 0x21dc60b80b5113e 0x38143c780a910d2 0x2ac3b5819b0e52 0x37b205ac6070e9a) (w 0xf6c5c480651c5a 0x28b40a18b9509f6 0x1ca443b8d9d1b86 0x1e3c3a6876b0336))) (q (q (w 0x14bc29880ab1c0a 0x2d40c280a910d2 0x3cc72040b58c0e 0x2e544cc838300ca) (w 0xd7c1a882ed054a 0x142c296848f0c36 0x61443b8c17089a 0x1ca46e380a910d2)) (q (w 0x1e3c3a6876b0336 0x226455680ab1c0a 0x2a44348185016a 0x14b47258a1e8157) (w 0x67427f876a816b 0x21a405588230e9a 0x4bc6c440d38152 0x14bc60b8485015e)))))) (q (q (q (q (q (w 0x1ca43b580b501a6 0x6440d3819d0f1e 0x21a405588230e9a 0x2a643b81850152) (w 0x28f2055c42b1cd1 0x192c459868313ba 0x293a057c3150c9a 0x21dc51b84cd07fa)) (q (w 0x22cc3418af6816b 0x2be2069c64d0c96 0x4f434b40f38d06 0x148c21283b7150e) (w 0x239444186891202 0x60c3a68315140a 0x2ae2094c08b0152 0x182423f82d90862))) (q (q (w 0x17ac291851f0ac2 0x1a2445989010bda 0xc54472868f0d0a 0x4a4078874d04fe) (w 0x1f54054883510ea 0x1a2c6b088e48253 0x211c21585230d9e 0x1f5444b80a90252)) (q (w 0x21a2094c8971cde 0x556212842b0a56 0x1a6430f80231361 0x16441e0857b07e6) (w 0x55473884130b26 0x1ab423a84850912 0x2a403d820d0dd6 0x21d441a87b504fe)))) (q (q (q (w 0x55e21589708047 0x56e2dc86750569 0x12341cb858b1225 0x29a43c7415d891e) (w 0xb1c5c289cf023a 0x2a418a887701a6 0x134442c88970e9a 0xe4c2578877146e)) (q (w 0x58e2468485072e 0x4743c788a71371 0x12641638b85139e 0xe4c43b81ab09aa) (w 0x123430d833f090a 0x17940b18869091e 0x3dc69f41638e9a 0x273c6a7878f0e52))) (q (q (w 0xb1c1aa8bcd14da 0xcfc30b8253090a 0x12340ae88910c36 0x21dc2648859091e) (w 0x58c44b874d072e 0x19343198cc282bb 0x59e07a874c82c7 0x21dc5e68c891819)) (q (w 0xb661aa86f484a3 0x13a21aec4bd0e75 0x24ec24e43618286 0x351c04981d486f7) (w 0xf560c7873a876f 0x5141f9c0db1329 0xbee17d833c880b 0x8cc5f989f70019))))) (q (q (q (q (w 0x11d62eb881c8827 0xbca246c4df0839 0xb8c30d44919286 0x13460c887508993) (w 0x60a285cb9f08e5 0x2463c450d9832 0x8cc0e84525801a 0x2dc029825483a3)) (q (w 0x24c6334053883e 0x8e611a8239000a 0x8dc541800518cd 0x15865f68a7e84ab) (w 0x17e42b6821d0b41 0xa450446098ada 0x19d6674816c8053 0x25b2347c2730475))) (q (q (w 0x10223eac23700be 0x1f720ebc5b503ae 0x3882204c73b01f2 0x13f459e4883931a) (w 0x24362878a769133 0x250e0db8c170a5d 0x30124b8c58114d9 0x2b4a4d8c00b00be)) (q (w 0x303c5ea49dd8b82 0x186c2fc82e31403 0x17042c185950b32 0x317c4798b0d0476) (w 0x14ac498844b08a2 0x8d2502c06709fa 0x2c3c20b42358faa 0x193c49a89070942)))) (q (q (q (w 0x1f565a981050c9a 0x2e141ef811d0e1d 0x13242fc470f89c6 0x13262ca8ca30b86) (w 0x328a503cc430bf1 0x29fc1634a1b9aba 0x19743078608945b 0x182232ec541001e)) (q (w 0x2824004839b0b82 0xfac32e8dd10a82 0x174c3db85cf083e 0x18243088a2c8cbb) (w 0x25c12a8dd1001e 0x150432e809b0122 0x17442e985d50b9e 0xe6c4a689988cbb))) (q (q (w 0x17e44d082c69333 0x78409e89990ad6 0x174c3db85cf0a82 0x293e32e85c30ba2) (w 0x125a55cc09119f5 0x108417480351452 0x25c1cd894d1882 0x170c5278c6d154e)) (q (w 0x174c3db85410cba 0x2c3232ec5d11572 0x23641634a4f91d2 0x170430485410012) (w 0x11ac24b4ab98b06 0x2ae450d82e903c2 0xfac2e0861b0c12 0x173c1dd839b129a)))))))))) (q (q (q (q (q (q (w 0x174c3db8a4f0b06 0x182450d42e98a82 0x125e2c186110777 0x3c14b82551459) (w 0x150456884971ba2 0x160c2ea85d30b9e 0x183c1dd44978b42 0xeee2c185cf092e)) (q (w 0x38e26d84df01c5 0x38e0718be7058d 0x11cc54383eb09d9 0x186c08880e303c2) (w 0x17e416d82e505c6 0x15ac01483bb0b86 0x160c32e82e90726 0x17542e987b7149e))) (q (q (w 0x38e2a085d10b9e 0x1a5a0f0cd550c05 0x3400785cf0c02 0x160c30a84c90012) (w 0x2efc586400f8a86 0x11045ee837304ea 0x112422283fb0876 0x7ac58642e5867e)) (q (w 0x1484367868b05ca 0x3c21d8441084a 0x784222844907f6 0x3e07184450b9e) (w 0x11040f585831851 0xb964aa8dba83c3 0x78417285cf05d9 0x3102007c0e3001e)))) (q (q (q (w 0x79c4e885c10882 0x24042908dee83c3 0xcfc6df83710d12 0x17042fc830103c2) (w 0x79c2b689d10b9e 0x11141fd8425001e 0x2c32007c0e30892 0x110417185f90b2a)) (q (w 0x31042e181ed0876 0x110400781ed0b86 0x151468c400f81c6 0x231c25c8ddc83c3) (w 0x36441b886891202 0x37bc172c3011b7e 0x109461a85cf0ba6 0xcfc224844507f6))) (q (q (w 0x13bc0f0861b140e 0x243a007c0e3001e 0x13bc19f81ad04ea 0x21844aa8721177e) (w 0x25320d6c81b1262 0x112422281ad0882 0x78430d42e9884a 0xfc450882c685db)) (q (w 0x11140d6843b1332 0x9542e782ed084a 0x185c2c182570ba6 0x112422085d503c2) (w 0x166450043bb85d2 0xb8c2f986170b06 0xb8e04d81e1140e 0xbb417183bb0475))))) (q (q (q (q (w 0x112422281ad05d2 0x1744071800f084a 0x38e1488bd8801f 0x356a0d6c9710c2d) (w 0x24aa007c00f0b9e 0x13a2171c0f50322 0x229a174c6150662 0x17f442142ed8322)) (q (w 0xfee6bf88128777 0x10ee25e80f70939 0x167a24bc3591765 0x114c51d44c98892) (w 0x1484426459590a2 0x180e0cd87408b33 0x614686834b1c29 0x1d8409c89a08c13))) (q (q (w 0x1d043048781030e 0x614686834b06fe 0x36c2ca89ee8c13 0x20c03288ff017a) (w 0x88c66e8a1914a2 0x30440c38781134e 0xd3c3b0819f109a 0xa941c187410702)) (q (w 0x34346d786090f52 0x20c0594595830a 0x4fc09d806511fe 0x21343c089a70b2a) (w 0x1d843a0819f030e 0xe041c1834f0446 0x18243d482a51822 0x2ce0c28d0d1b5e)))) (q (q (q (w 0x4ee0598d071029 0x21742fd8e3f10b1 0x20c47f8c7f06b6 0x339c5818a510c5e) (w 0x33b409d87611a1a 0x33b2111c0b3102a 0x20546868223025a 0x268c09d87610166)) (q (w 0x2132059c0b3102a 0x2c0a09dc0b31a16 0x1e04686812d1992 0x1d840c2813b031e) (w 0x2cc38e87410336 0x88e2ea81728277 0x1e022cac6030ec1 0x66c0c787611b9a))) (q (q (w 0x214418f87411b16 0x87468680b30e3a 0x18260c2838106fe 0x18240c282230b99) (w 0x5f403181128c13 0x1d840c781350f02 0x61430486030e82 0x343409d80b30e3a)) (q (w 0xd3c2ca40638446 0x2cc38e8d0d00c6 0x18e059871d1a0a 0x1682059c8b102dd) (w 0x2a0c70d41358ad2 0xa345eb413b846e 0xee22cac22f069a 0xd343d443b98062)))))) (q (q (q (q (w 0xd4470e46038696 0x18be2dd8c088c13 0x1e04674893f1601 0x2baa32ec7410fc6) (w 0x16c12e823704ea 0x2d4419b86690452 0xf940b882af0c9e 0x18c3a08ce9061e)) (q (w 0x34341a8885b0fc6 0x9b2390c7810f8e 0xb8a017c26f005e 0x180c1bf48a784fe) (w 0x24ac078895e8c07 0x19c458c0630e82 0x1f1c3f181f504fe 0x19fc5cb48c79a1a))) (q (q (w 0x2b8442e490f8c72 0x164427784f50af6 0x243c36786eb0a42 0x6d438e8281086a) (w 0x60c0bf876101e2 0x243e03181431bc2 0x2052301c2a50c05 0x7d468688c7121e)) (q (w 0x231e03387c70fc6 0x2054487c8a70e81 0x231c3c087e303ea 0x173c42c493f8f8e) (w 0x180e301838292e3 0x18cc17b82b312e1 0x3ec08f8b010c9a 0x19ec11589be8567)))) (q (q (w 0x213c15a82f710aa 0x76c13c8d8f1056 0x216c1598d1d0ce6 0x213c18783030616) (w 0x7d4192882b0f4e 0x1d040dd876100ee 0x331c59542798c06 0x130429042b3984e)) (q (w 0xacc42e84f51782 0x19ec33e86691202 0x333417a811d191e 0x1d843a08ce904f2) (w 0x1dc49f86030376 0x3434463878119be 0x18c41587a7109e 0x9e63e387e303ea))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,1026919682631073927),(6,1026919682631073931),(7,9335174030109896605774),(8,810742502202146832),(14,8296332496021207130562548075782162),(17,344405968933519757765236859420712928403487),(18,846849518089030855946956030024),(20,72846340893923491622494343),(23,8486322025807343861928),(27,932356184748441735),(29,4694442991860514126867617576783566700420407306),(30,693282995252667918627511648273),(31,7121280982050149761170),(35,62871559003804801206173836),(36,329428892308288283059520311762498661531654),(38,100957481266335730660638790),(39,1117025756145786937),(41,586846450401634976841080094856),(46,8486466158036507517062),(49,14362001441),(78,62871780463815627174445190),(84,16241279009),(85,11843318655411645177888),(87,710654055225011278907630157849),(89,19647110820264355939172366),(90,626470808192514848562787999858),(96,708186330525489717430808944659),(101,465561775529117575319551556915063255744546),(105,710654055225011279457386168352),(106,116562393989269),(111,1099011912359174291),(113,1085470876840091821),(114,136355885326525),(117,9150454358654328373421),(118,139104932995265),(119,932332544376094855),(121,1020139065046356348182167224352),(131,9150620989088540336225),(132,968361891486474387),(134,968387730009702535),(135,7932924206644854997131),(136,117659959279767),(138,8929066404873044705419),(147,14206428078128464511811598),(148,5030636797278768260128403947790401),(152,8965964399368870273158),(153,133605428011155),(154,1085494517749383337),(157,64684246747946395762942106),(164,837756402579759239),(170,73148129626917696531210319),(171,34155733468823776454246414),(172,106394401359084189374939168),(173,307044495029234019142147137554),(174,76473487292155195501846575),(176,66498041368780108440174737),(177,10588822942266880737311),(179,1089933785677684759),(185,16644579511),(214,9335151512112028336334),(232,6899870507521614692486),(233,94018043199622),(234,98416089710726),(235,9150684072474041794738),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,9335174032310597722319),(247,1982691),(251,10847144907794660253702),(258,100067437764751),(259,1035927981128999046),(262,71946493676246668789299004826024402958),(269,8597218666330316988586),(273,1581239),(277,2170465435547780508135207559380998),(278,1896143544348737592),(282,1089988769246183595),(283,95669055742090),(284,8486466158038588162219),(285,1425454),(286,76473487400254785128300658),(288,34155991763778151360233489),(289,18112759891526742782501742838389424141),(296,626470806790395641032617558130),(298,8486466158037782855851),(300,19109680895795185690677187267669344262),(305,86871888756769),(307,819754099772031030),(316,4340891272128459259032542277976079),(327,7896017208799139078230),(342,8855504605810728960144),(344,842269899086880907),(346,11289920815357093109778),(353,837769598330101906),(354,1089971177462849682),(355,1982650),(360,40212067821756279651060850093109665824),(361,29319845686869884500394006),(364,9334894773945100517548),(366,1085473625216540847),(367,66497856869826268782346380),(369,2398324453952576544793),(370,4908873020455783459055512903221279),(372,9335119965472079437995),(374,2398346975798534291481),(380,58337312421501896743944225),(381,842274847426166938),(382,842273747041992855),(386,11806208971389213605905),(392,960678044181140015910979174434),(393,11806461178465904492561),(395,113263389532315),(396,9150666047630171045977),(397,9150593984536695742522),(398,106115153797167),(417,10335526995),(420,11806479192865420607517),(430,864757654882017344),(432,120959836577951),(433,1139516820207960209),(435,1139544860908757149),(436,76169411027718040785748122),(439,614073268008688053928732180494),(443,1139544861982597307),(444,136353804664921),(445,1860035030454779926),(452,188030850195478),(455,14794739153262386675778),(460,139102516641946),(465,103375480398456633684475911),(466,12027736546106405347334),(467,12027736550504451858438),(473,1040449725315760270),(475,62568515887658852229988495),(476,963883583378350223),(477,13825450062),(485,17678366104435189346673272208154565777410110947572537050144782),(490,864726315042070545),(492,297137346941367964621597106216),(498,16926990841650492131713038),(504,1089975025887764626),(505,927826195768303754),(507,15200626076826045120544),(509,9150512907648506642489),(511,111611974123661),(512,1026934528051200142),(514,927844337710162058),(516,864791189852258327),(517,1523837),(521,68915671611061580860604555),(540,76473524289234388137943247),(541,12618117929806504124441),(542,1026937277300465809),(543,5132066196407398642241792841998540),(551,1085492868750647441),(554,8892357580805170086086),(557,8855450584058294812829),(559,132505043869835),(561,1013430876934627529),(562,1522279351851835410),(570,133603548512320),(574,931043344219167655751412285492),(576,16617236399593237087901235419493253126),(579,8929188015255713890442),(582,8154397743114857177230),(584,26599578080273431238426646),(586,134702255218834),(587,1139531665762640045),(595,9335079440223466274955),(612,1085497266461343889),(613,1139544311153000629),(615,86446313615642172389064735),(616,1134975280180633631),(618,136354476007638),(620,139104529899677),(629,123154966519841),(635,307039356319737415769300418588),(641,125359158263965),(643,55497419007051623021921723318199173186),(645,8929188018558074085518),(646,6494042131302062342279),(648,9187505493131415257245),(651,7600878275629433888822),(658,8412526041763293757582),(659,1026944420837302426),(665,1884387),(666,136355885244595),(667,15906513073),(669,842269349062525062),(671,134706416558269),(672,16175112400),(679,7748497288408465375296),(681,128106460790951),(686,927784408554151967),(687,963870385950048399),(688,8929070911222122463402),(689,13282160193960348811304),(690,8412728725739174199456),(696,76171477306276165937881288),(697,111225640025577310462435376),(702,1139543760994525341),(703,1441255797023055904),(707,131957301805228),(708,138554371711148),(711,13577348635934797389872),(714,106115422871725),(716,106393737231253292817448992),(732,13724936101522781667380),(739,9335169527061367193780),(740,1117027414004367540),(741,109413622153383),(742,9150454358654328406176),(762,927839939864977546),(763,76473745654662473696542925),(767,16912957464),(769,64684652634869408860348502),(772,7896075762192169656406),(774,37783396393906147640672288),(785,14351864145614343323654),(786,8486466158039661658246),(787,14499438098204019736582),(788,14315123789751604543522),(789,2312442300355490579888528234397714),(790,14942159955973048975366),(791,9335174031211018813612),(792,15089887040847405711394),(793,3449143),(794,34155991687204313848217632),(795,3514655),(796,3547439),(798,3350793),(799,3481873),(800,3514641),(801,3449113),(802,3514649),(803,3547417),(804,932341891634348167),(805,3383583),(808,2810177),(809,3547423),(810,2271889873848535090615370251567138),(811,14794739135668052885538),(812,14499591248083033849922),(813,3187015),(814,529893348768493690934127730714),(817,3350823),(818,2629935),(820,3481903),(822,34155991687194967395319822),(823,3186995),(826,86446092128651529427345434),(827,1400672816600907808),(828,31131869222130632009891854),(831,3547447),(832,932325396946477086),(837,3547457),(838,3219829),(839,93469629595694),(840,4464548965583463874585),(841,3318087),(842,14942313105852063088706),(843,1089951383434608754),(844,15052993570294320398402),(845,113810125013131),(846,1116972981198831736),(848,1139544862318362829),(849,6775144348107096136484854834585618),(850,34156139369251542462447686),(852,34155069322960886986653713),(853,3514703),(856,3187027),(859,9150593972441799458873),(860,117659958239255),(862,3514711),(864,136355885252787),(865,80273610948714),(869,96720965439677298989531168),(870,4316799350066922192914),(872,3383655),(873,3449191),(874,3481959),(877,15532703509395867631641),(879,1089992070465749194),(880,3579064710499651502097),(882,626472622171585122908642083016),(883,20106601897586841678289148997976522786),(884,87971601817742),(886,1026919683100868776),(887,14757953769650516557876),(890,846779546229653676),(892,2454456314850465775970684909076505),(893,842270998531358858),(897,116011027513491),(898,282270278373146871828672757766),(899,3383631),(901,12987016787981636984849),(903,42041460300844690331590099581383467022),(904,1139544311555858619),(909,1080977169931051089),(912,5132063712668010778220917571633166),(913,8855473062466562695215),(915,16913268832),(921,80273610948632),(922,9187505493132019638479),(930,98967590600728),(938,4464634531228745654297),(939,1117012018962530509),(953,9335174031210012221627),(954,1139543211977146575),(970,34156139369260888915304480),(971,120960373383315),(973,819735405792378934),(975,102264380407942),(977,864771402066083904),(980,963869287847886934),(982,1008886590141939808),(984,2515308503280075497716417898545186),(987,1035945575999725773),(988,12987052816778589241376),(989,1135006073687965820),(991,12987016787981637378080),(992,136126074233601554334350604022784301588486),(994,1139544862250991793),(996,9187568545176607203530),(997,36574175493945280184918033),(998,7637740263871517638790),(999,113808983597127),(1000,76473708765689469635887285),(1001,113804889874447),(1002,544719914337044784998907109390),(1003,1116992769119412278),(1004,819734303528632353),(1022,626472924439766858985140256943),(1025,8929151952371149299727),(1086,788217906391629963),(1089,136352328237113),(1095,2064570),(1100,76473487328184548854448332),(1102,100949475365906288218857546),(1103,125359158403281),(1104,113813011112078),(1105,1135039612819472588),(1106,10588940040805330313248),(1107,34154552728566677006180377),(1108,139104530301141),(1109,9150621011627119288416),(1110,9298028306845622304814),(1111,1950094376537817120),(1112,4340898692816190795291273028042790),(1113,3449209),(1114,299615645461891771489036132384),(1115,1445722008624889912),(1116,36574286156377732283760672),(1117,1292599621294161976),(1118,3383599),(1119,26599578134303431016497166),(1120,3088737),(1121,299615645461932312132019552281),(1122,36574286124865180886564896),(1124,12618036865563303231567),(1125,29319698112917294823981078),(1126,279803768576604364068803043350),(1127,3088695),(1128,240188176162094098593387642902),(1129,136354475982937),(1130,1026940026280878283),(1131,8412692695292820635790),(1132,1139547609687875765),(1133,66527567552569),(1134,13872496542763283316801),(1135,11142297321521979711530),(1136,1819518576525467666),(1137,136354474958935),(1138,11806425149669892284448),(1139,3288653839),(1140,1121528814205788361),(1141,1094477525801844870),(1142,11437526296992653131814),(1143,14508844018487257410519054),(1144,10551974489564368805902),(1145,1085492869623087313),(1146,139104596893867),(1147,995401079087431744),(1148,1026944424863858842),(1149,19647258394216945615552526),(1150,932341340871843994),(1151,963850593868234838),(1152,3514721),(1153,2892097),(1154,1445708812874547232),(1155,3481935),(1156,1085468127255666827),(1157,29319845682366284873023505),(1158,9335169527061703041229),(1159,529872492141679615824556769311),(1160,138548264124550),(1161,1139544862251253964),(1162,1026944424931369167),(1163,9335151509363786260680),(1164,1139531664957218976),(1165,139102114128026),(1166,1139536065151107226),(1167,1445681871819423758),(1168,1026944424327389391),(1169,3383607),(1170,299616552525258912430752473110),(1171,1445722008624758840),(1172,11843201539279130247199),(1173,19647073926779507122053142),(1174,1292563332980850710),(1175,195611453197918226425913270294),(1176,16980418780),(1177,9335065930524431892640),(1178,3449175),(1179,1292580927314640918),(1180,26599578080272879938953242),(1181,3383639),(1182,9335147007962980720844),(1184,626470808745917169124538679442),(1185,8412728728488221335697),(1186,26599578134329822517215302),(1187,869290946961080477),(1188,1139516820342284448),(1189,9150548936445525671993),(1190,139103523545288),(1191,9150593984536427307062),(1192,1544788004408262688),(1193,14315123807345938333762),(1194,16980418748),(1195,869297544769192109),(1196,1139516821147631770),(1197,2892079),(1198,1589806406616612896),(1199,102815008735374),(1200,67706745750898610778406958),(1201,7527185909015792271510),(1202,842269348257251467),(1203,932341340804694166),(1204,1085473625686343855),(1205,255035295351214087569393582094),(1206,1089988771125354635),(1207,29319698112943136232964110),(1208,136903559888982),(1209,2744607),(1210,2941271),(1211,117655865213017),(1212,26599578080260235488075790),(1213,120960373612683),(1214,1134992875118403645),(1215,19647110820264355939139598),(1216,842269899086766219),(1217,14508844000472858901004302),(1218,9150670557827942449320),(1219,932356185352691847),(1220,132505715417264),(1221,3481969),(1222,136351656190009),(1223,136351858475181),(1224,11806208971939372072977),(1225,8707908161061572706400),(1226,115462546604170),(1227,968376735967305887),(1229,1135044011469701289),(1230,14429339750),(1231,7651246166),(1232,102816753819802),(1234,7896039728446677811286),(1235,1117016417008984224),(1236,2028404384168011861222355525255174),(1237,13872496542762679066649),(1238,102816283836477),(1239,1117015859333111863),(1240,73147502307052189104947339),(1241,963817603619823671),(1242,16711041110),(1243,8053997654),(1244,7651115062),(1245,463043377573595008880301309966),(1246,936862532081139847),(1248,4464580488031405129753),(1249,837765749099577482),(1250,96720965453179301778620448),(1251,124526259304315772796862496),(1252,8486322025257252348046),(1253,136352327213111),(1254,102266796220470),(1255,120960373448863),(1256,1085492868750647503),(1257,13872496542762075086873),(1258,11843354666614263267366),(1259,11806461178466844147744),(1260,13872496541113814548536),(1261,1121502422705234089),(1262,1139547610761928917),(1263,1117010361103884343),(1264,7084261359569871495198),(1265,1139536064144818376),(1266,113260436381843),(1267,626472622208469595058162983050),(1268,1117027414004408500),(1269,160950341060676716899353174038),(1270,19647258430258388293386262),(1271,120960373448851),(1272,139104060407989),(1273,1139531663749259406),(1274,103915594293390),(1275,96218677321870),(1276,8296213655892576140887563882962958),(1277,788221204657979531),(1278,9150666050926625734753),(1279,968384981230633102),(1281,1103514963975757970),(1282,76473745654665222408093711),(1283,626472924513770026206316077240),(1284,1085481323139809415),(1285,67707557569797681046626460),(1286,1292595222710714416),(1287,788222854663643278),(1288,102816283967647),(1289,138550679789622),(1290,282280555201983913344918634514),(1291,1008859098928046103),(1292,1013416029702013078),(1294,1085491220020134095),(1295,1026944424931295389),(1296,1139544860908855483),(1297,9335169526511208620205),(1298,86867257516055),(1299,932336942758183047),(1300,950371132476932238),(1301,133605092835482),(1303,36574286156395326617550880),(1304,968388282987135177),(1305,1523827),(1306,74962293209726508034818248),(1307,1026944424662982860),(1308,1121521666642092236),(1309,125359426871496),(1310,13872496542762007986201),(1311,102815746965555),(1312,1693488158186733624),(1313,932356186829086879),(1314,1085491219147604166),(1315,1094477526070542490),(1316,869297544030929050),(1317,123709823721632),(1318,139104060407869),(1319,76473745654671270527754444),(1321,954875282531164297),(1322,963886330949066886),(1323,120960373604491),(1324,12987016787981636993041),(1325,12986944727638752886809),(1326,139104597319868),(1327,29319661219450040407744537),(1328,26599578134303431016529942),(1329,1085497266528657577),(1330,1090001416717254861),(1331,6973675491067398676618),(1332,10551929440923711389721),(1333,1013430876196315281),(1334,120960373604556),(1335,16926990841650492131688462),(1336,123708816728209),(1337,36574286084320138514333728),(1338,103366643826847),(1339,9335169527061703000269),(1340,29319698144468883111936022),(1341,7626978365443625745080110658355225),(1342,3579060207452397232153),(1343,8929070911221921120426),(1344,134702725243050),(1345,95669055742095),(1346,123158188507169),(1348,133604220297363),(1349,29319698112943136233275424),(1350,1396214294534086678),(1351,16926990841650492131721238),(1352,13577312604388730871887),(1353,12987052816778052313120),(1354,8929066404872709161106),(1355,1139516820946149533),(1356,102816485294234),(1357,120960037904523),(1358,1139540462862295197),(1359,123616539322239865447612450),(1360,106115422830749),(1361,1067478470241165512),(1362,596758433233301074223644999712),(1363,114363102478471),(1364,76473708765688919074701484),(1365,1085481872358973600),(1366,139103322112160),(1367,13577312604388260962352),(1368,123709823778905),(1369,792729753027223687),(1370,10551929453568162258970),(1371,130307229155533),(1373,13208413754460270772294),(1374,61056435924611024069853206),(1375,9335174031209676808397),(1376,9335133471323024957600),(1377,932356186829086859),(1378,8486322025257252274310),(1379,24181431293125797785845777),(1380,115462278439051),(1381,131957301805227),(1382,11437373169657520209951),(1383,100949106403997718168330257),(1386,9150598488137800417440),(1387,106115422896285),(1388,869297544366383261),(1389,806232304901111955),(1390,10551893412126692425745),(1391,96718234826095207838384153),(1392,1139540462862344379),(1393,139102986346675),(1394,139104597278893),(1395,26599578134303431016529945),(1396,896312544523829383),(1398,1139544860908806301),(1399,12618009843415447429145),(1400,842269899086971035),(1401,1990883),(1402,36573216146123571549315086),(1405,849303339624973870246088081440),(1406,968361891486376071),(1407,14765605011),(1408,10551785325185745502233),(1410,15906521293),(1411,76473745650163272316977352),(1412,1089992070465708237),(1413,103366643761311),(1415,14764630091),(1416,9335169527061367455956),(1417,93698687838109396166205462),(1418,2676402519162269579412255576103265678586544158),(1419,4192975679358904340354670985729690661581766688),(1420,72846045642424522569400353),(1421,14564368538),(1422,132506990485680),(1423,26296202859679909463449626),(1424,103375628089503363965288518),(1425,130305953980554),(1426,9334894772295564476554),(1427,1950076232918056982),(1428,8929188018558074314926),(1429,1139516821147566234),(1430,1013430876330262673),(1431,9335156004714324574362),(1432,936862535235526815),(1433,1139544862318100653),(1434,869297544769175725),(1435,111612108570795),(1436,97318457401487),(1437,103366643826845),(1438,8929215041255417430220),(1439,113810125070481),(1440,127558852591782),(1441,8486479672687237652682),(1442,123158188392481),(1443,74961702841851407526166688),(1444,114363102224523),(1445,76473708738656327737770163),(1446,36574286124867380446691360),(1447,123616834470152191827386402),(1448,1139516821147631786),(1449,10551929453568162258958),(1450,1139516821147680928),(1452,132506722083019),(1453,9298167906338033598497),(1454,1085485721589465289),(1455,851282596369686674),(1456,34154552733070276633559054),(1457,1094477525197996179),(1458,1094478076094881962),(1459,932345188155047969),(1460,752189109372567687),(1462,932341891634348177),(1463,1932097572630626336),(1464,139102986313901),(1465,7637771781922016583734),(1466,869295894964723857),(1467,1040428282691272873),(1468,103366643761299),(1469,117659959222411),(1470,76473081513324626279194778),(1471,136355885244596),(1472,9298086833846011830353),(1473,711654512695975969),(1474,1139536064144801946),(1475,1103514961828012178),(1477,9150427318912206028920),(1478,98416425255046),(1479,837765749099683982),(1480,58034896418080613427060769),(1481,120960708993171),(1482,87971601719435),(1484,1085473625619234989),(1485,1445686270402904102),(1486,123155906691105),(1487,116009148244110),(1488,139101778206877),(1489,626470808303217832652583919825),(1490,15680196381248863199246),(1491,76473561182709339269857464),(1492,8486511180284925698087),(1493,9335147001364501561498),(1494,1135039611141693582),(1495,68917073748281311054004381),(1496,1040445877024710791),(1498,108202698242195238399959087),(1499,927828394320977935),(1500,12322888959833724805134),(1501,255042247670909137507758366745),(1502,12617969311018801094687),(1504,12987070831177165439005),(1505,160949132097932079029763121166),(1506,26296202859679909463449614),(1507,827016490278240978391219650574),(1508,7600923336362504347663),(1509,8929021365024385925136),(1510,1089970077414260850),(1511,8412584591307564245127),(1512,68915892971992665942253714),(1513,9298194954321929101383),(1514,8412526042313250930856),(1515,846779546095444138),(1517,810742502202261534),(1518,864790096045736000),(1519,58035339234529919429312576),(1520,58277807513623),(1521,815247750492995727),(1522,1008911882129981473),(1523,111063292403859),(1524,8486466157489234174016),(1525,1094480267869478976),(1527,101716571013289),(1528,76473487157030168680571050),(1530,8892375604000980631728),(1531,299615645461932298936269348881),(1532,36574175471427282584936465),(1533,29319845682389375690997777),(1534,102266125508763),(1535,76472970648196653763477643),(1536,968370137823658119),(1537,67706930236360894685855894),(1539,1139547611231781052),(1540,1139544862250991788),(1541,139104328556725),(1545,9003105606939358675099),(1546,788223404620783751),(1547,1026944424327389329),(1548,96768768532615),(1549,8892141388779454971934),(1550,16912728094),(1551,12987016787981905813536),(1552,102266997956777),(1553,111225640025577860217970735),(1554,139100771664029),(1555,1139516821147680944),(1556,1139540463399272636),(1557,12483543070),(1558,7490215850328657715346),(1559,1139547610761617589),(1560,6899915549015916511403),(1561,842274847291981996),(1562,16711401502),(1563,16241639454),(1564,86867928686625),(1565,9335174003719671251113),(1566,8892357587952868196564),(1567,9335137974922652352681),(1570,8892272009660383608988),(1571,16913186902),(1572,1950155949793017888),(1573,120960373448861),(1574,86871888371745),(1575,139100838273117),(1576,62480206772200039030160962308694089760),(1577,73147908139928159322849414),(1578,8929215041255417454798),(1579,963883576465236046),(1580,123159664476249),(1581,1089994262777110615),(1582,96768768655499),(1584,9187347845151808798750),(1585,10551893420373096783894),(1586,824246703410618515),(1588,7084252339176946802713),(1589,9298276032309361516649),(1590,1085481323139948679),(1591,8265069165717538734161),(1592,936862533691826311),(1593,1008911876761067551),(1594,9150675058121249792105),(1595,1117019159009247337),(1597,8412584591307564245134),(1598,1116991675178483832),(1599,103366643605651),(1600,16980418785),(1601,1139543211641364653),(1602,711635267551420446),(1603,9335169527061702738093),(1605,1117010367546597430),(1606,13873054991866326212664),(1607,123615100178952994481725446),(1608,120959836577949),(1609,131957301854380),(1610,9334894775044343488650),(1611,95669055742099),(1612,1085495068646301872),(1613,8486430102296889712670),(1614,869298644481982494),(1615,1139513522210095258),(1616,133605092581515),(1617,98967590600810),(1618,846779546028318867),(1619,1026919682631098536),(1620,8486430115490425069607),(1621,13825949774),(1622,102266662387880),(1623,9335061429120404799632),(1624,106114751733806),(1625,85771571437601),(1626,67706302984011444022009991),(1627,66527567487031),(1628,255032272593907155633241767950),(1629,255032272593907155633241767953),(1630,9150620988537844391975),(1631,1085495067438088337),(1632,12322780866295170981919),(1633,11437373169657520111647),(1634,869298093987979409),(1636,720663361889624199),(1637,11806425149670160719904),(1638,16926990787607296603275286),(1639,11806208974138932191257),(1640,1008911876089978911),(1641,2398328957001978265617),(1642,869298093920878737),(1643,279794095952431733781381193750),(1644,1139513522344280211),(1645,792729753027199111),(1646,1013416029702013070),(1647,7895918111459421577231),(1648,1982693),(1649,1089988771460898955),(1650,113648177637759674756268088),(1652,117659959279639),(1653,1085468127255675049),(1655,1288112508703596570),(1656,133605428256915),(1657,788217906391629969),(1658,932341891634380939),(1659,64681995898348245719982140),(1660,87421711687819),(1662,34155991687204313848086545),(1663,106115422740637),(1664,8412647653796840947847),(1665,8892294512816187367510),(1668,1035951623716331725),(1670,14362820694),(1671,9335137994166387581104),(1672,9297870667660967288857),(1673,1139547611231649980),(1674,1085489020795486384),(1675,1085495067438227601),(1677,64684652639368610373615632),(1678,122406174417886809864421391),(1679,1139544311153205436),(1680,1085491220019675281),(1681,1013430876330533009),(1682,963875885588070457),(1683,14508844018487257410486286),(1684,139104060121269),(1685,9335137998564903846064),(1686,1085494517279621265),(1687,76473487377727443424665746),(1688,1103502869280702668),(1689,9187505493132220924064),(1690,8301998692009973039132),(1691,9150404801458388541468),(1692,96718529974000387191210001),(1693,76471457956619870029299846),(1694,932341341543014539),(1696,1982589),(1697,842268248410013742),(1698,15237406969485557424159),(1699,932341341542989959),(1700,932341341543014535),(1701,26296534923593984359268377),(1702,1085495067505139857),(1704,450657930079738895810215215118),(1705,86441406191725022686732313),(1707,67132504457827065467285634022837059613),(1708,289712426013869455805281026054),(1709,16242032718),(1711,130305953980587),(1712,1089937637928083513),(1713,1008911880251736097),(1714,72846193301955953277927593),(1715,123314123386407213708361757),(1716,10588994084000590200861),(1717,4316911943906366947368),(1718,960671696029296936800586317853),(1719,240186664156269352916145717279),(1720,1085481323140030609),(1721,282270278483854357868694290438),(1722,626472924439888456175079284882),(1723,68623707732133345900019043124610875426),(1724,16913399920),(1725,113643491624268673533354039),(1726,1094478076094881946),(1728,810742502202245148),(1729,76472970675220451356410024),(1730,1396214294466838550),(1731,93698687838172068329078806),(1732,139102315061402),(1733,1026919682966642856),(1734,16242229350),(1735,14362239062),(1736,16242098262),(1737,1139543762806513837),(1738,2064626),(1739,869262905857409130),(1740,139101174472872),(1741,16644522104),(1743,1139544862251032757),(1744,68915708536077675792793768),(1745,995407130697097386),(1746,767587508603611621298312503343),(1747,12483739702),(1748,1008893188419747873),(1749,9335147007960497430700),(1750,1139544312495177909),(1751,869297544030847121),(1752,1139543209829400749),(1753,105559626096671),(1754,15436562534),(1755,8855473044873370263623),(1756,16107651184),(1758,299615645461932316529529192465),(1759,16241918016),(1760,12886425664),(1761,869297544030838929),(1762,76471457997163262328856714),(1764,10551749296938616537105),(1765,2064408),(1766,846779545692659869),(1767,16913006656),(1769,46849454592792328503812118),(1770,8929151952371149709393),(1771,16308977784),(1772,111225640025575111036100625),(1773,1523736),(1774,1982488),(1775,824246703410520199),(1777,73147908135406415270502539),(1778,97318457401482),(1779,9150454359204419666040),(1780,1067478468093370536),(1781,1134975283939188823),(1784,1135043453861437527),(1785,15033172027),(1786,15033909344),(1787,599231896087867831312828760224),(1788,1035945570160394329),(1789,1089937637928280151),(1790,9298167937122211668057),(1791,8264843959342521901081),(1792,1013416031581102230),(1793,133605428486346),(1795,9664159760),(1796,1116958680500396061),(1797,9335147001365910921423),(1798,72846193301955953479254185),(1799,8892357570357997478059),(1800,133049027928153),(1801,8154411254464099434638),(1802,103366643679391),(1803,7932942222693705703578),(1804,133605428469966),(1805,7896026206101379858571),(1806,138552827273302),(1807,69520134529876093897367686),(1809,86868532928545),(1810,85769021038625),(1811,105563720744993),(1812,9298023790048297885727),(1813,123158188081185),(1815,648554082684100624),(1816,79169199546399),(1817,1013428676904624273),(1818,9187505493131415527581),(1819,1085494517279613073),(1820,8855364983771751915550),(1821,11807033199941621514272),(1822,73450656103665879947215002),(1823,8965959888621007880326),(1825,1085463728806281351),(1826,5866771760855215292440),(1827,8855473083357954695207),(1828,837722860897443871),(1831,76473708774696118665044150),(1832,1089933787825168407),(1833,96768432914478),(1834,217903743965704388027491803161),(1835,12618036865013211848726),(1836,4340945741489597362302450498011150),(1837,4665484102188652763256395961466894),(1838,24181431311140196295294990),(1839,255039526444008785631066185750),(1840,75264044855604722401665196),(1841,38219645765129442846264554911344803854),(1842,10551893412126692392977),(1843,279798327561780294207553060881),(1845,936862535235281035),(1846,73148535419309650628165746),(1847,1089937637928345689),(1849,673473537104535523494402834440),(1850,299601136322662327557977980942),(1852,114363101986887),(1853,8929160958470892666951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546779,get4 s2546779 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546779 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3372159c1c10c05 0x1f1c1598cdf0286 0x24ac3a0430380ce 0x22c466f430b81e2) (w 0x130640a827f00ce 0x18c0db830b0301 0xc2c48787808617 0xc0c40a827f0982)) (q (w 0x34340338279109a 0x9e63e387e303ea 0x18c40a89b316c1 0xc0e3e387e303ea) (w 0xc3c2fd897110b5 0x18cc61382f510ba 0x23c4731864d04ea 0x6d43c0874119d2))) (q (q (w 0xc0c1598603109a 0x7d42a380631a1a 0xace13c87c70fc6 0x19b410a83cd0085) (w 0x19ac32084351ce6 0x398a021c28104be 0xa042a3806319d2 0x9e43e382b30e3a)) (q (w 0x2b7c70088148607 0x3c43e380630e82 0x10c31e86988617 0x5c1e6811708f6) (w 0x39cc52c866d0a42 0xc2c426843507ee 0x1904031882b109e 0x22f4341866b1202)))) (q (q (q (w 0x7d438e828104be 0x11ec12140178f8e 0x14840528215079a 0x39cc52c866d0b22) (w 0x2404320843507ee 0x97c45e86e30cd6 0x6e45aa40438502 0x18c3a08adf102a)) (q (w 0x17ec4b889de822f 0x10c426811710ba 0x5c17a82f70596 0x22f431986830606) (w 0x1c74140825f0cce 0x34340fa82790566 0x18c41587a7109e 0x247200bc7c70fc6))) (q (q (w 0x175c6c841178286 0x5e00b821590a6 0x216c2e3857b0f95 0x13f460f884c8487) (w 0xb1213cc06309de 0x10d429042b381c2 0x8a41578a108607 0x8540fa825b05e2)) (q (w 0x248c45e827f0fc6 0x5c18088e50d06 0xc2e68680630f8e 0x1a0c4918da50fc5) (w 0x1f1c00b830111ca 0x85610a830b00c6 0x349c2eb82290ac1 0xd4400b80631cc6))))) (q (q (q (q (w 0x337c6868215102a 0x1f1c38e828102d2 0x158412585c68617 0x234c28f884c87ef) (w 0x301c0e084ef0983 0x9d4565838115c2 0x2cac48d822904b6 0x19f408e86691202)) (q (w 0xbd4666883b0cf6 0x7d4674830b125e 0x1f8c03185d710a6 0x5c18087c70b16) (w 0x343410a881506a2 0x1c72185cd9102d2 0x6e40da884d17ee 0xb9c6cf44f580c6))) (q (q (w 0x175c42984f50b9a 0x34341a883010b16 0x346a2a3c85b0e82 0x34a22fdc2750502) (w 0x213412187cb0af6 0x33141c0871d0372 0x2682121c85b06a2 0x90c10e8d8b0286)) (q (w 0x5c42885470ac2 0xc2c3c085fb0e82 0x85440a8d0d06a2 0x301c2b042438f8e) (w 0x36422a3c245049e 0x17ee6868351180e 0x1ea42fd824b1615 0x1e041218321063e)))) (q (q (q (w 0x85440a83510616 0x1d8200bc0171a1a 0x5c62342158cba 0xdc4166862a802f) (w 0x1b342f487010d16 0x1532121c289050a 0x1a1c368898b0ae6 0x156c12183750d06)) (q (w 0x213c06485cf10b6 0x90e42c80630f4e 0xc2e2ad8a411811 0xbd4429824310a9) (w 0xc2a121c32505e2 0x162c36589b7045e 0x2174185c371067e 0x1a0c37b88550bfa))) (q (q (w 0x214c03182431246 0x1f8c42c85d71366 0x363c40a8d0d002e 0x15361018d468487) (w 0x21444ed81431c79 0x1d044ef84f48ae7 0x13d62b98e1510b6 0xe044a48ac11349)) (q (w 0x21740e2857386fe 0x162c27a85fd0142 0x2860a5851910aa 0xc8442d88d313b1) (w 0x4744918e3d0dee 0xc046748ccd05ea 0xa64662837d0f02 0x214c42887e300c6)))))) (q (q (q (q (q (w 0x343400b88590bae 0x17ee28c82431b1e 0xdf442d83011185 0x180e031829313b6) (w 0x1d0430181391c79 0x1c7421a80a10ec2 0x214c42887e30bf6 0x343400b88590bae)) (q (w 0x343430482431b1e 0xe6a050c24310aa 0x7045358e191496 0x182442a45fb9a46) (w 0x2492301c2431a1a 0x162c727885b0b6e 0x21743a085d710a6 0x21340dc8ce90bfa))) (q (q (w 0x363c42c82430142 0x1dcc68687e310aa 0x216442a85fd10ba 0x21341218d8f1a1a) (w 0x15cc70e40a18142 0x162c42a86030142 0x2861218d0d002e 0x1972121c57b06ed)) (q (w 0xaec5e7837d0602 0x23fc09c87611b22 0x5c42882af01ba 0x15ce08e80551a1a) (w 0x175c6048c8d10a5 0x216c2fe8d9110ba 0x9941be83011cc2 0x22cc2b98335045e)))) (q (q (q (w 0x18c033816f0c9a 0x343400b858b10a2 0x15ce3c0811d10aa 0x17a46748b270e01) (w 0x329c149837d0602 0x216c2db85bf0ab6 0x214403185cf1812 0x175c42987810b16)) (q (w 0x5c6868335045e 0x9aa301c8551c3a 0xccc06e82bb17a2 0x343400b88510c06) (w 0x15cc08e80a103e2 0x50c686426b9b22 0x13d4429426b84d6 0x343400b87e30bae))) (q (q (w 0x19c13844f59b22 0xdf4180874107ca 0x1f8c0318e3d0526 0xabc05081f110a2) (w 0x343400b826b066e 0x329a135c4f50f02 0x30241708aa913b6 0x9ac6c844f5845e)) (q (w 0x9ae68688550c12 0x22413845739a4a 0x180e05081f1002e 0x1e046748b131601) (w 0x9d468687e30c06 0x15cc18546038e82 0x364442e85d710a6 0x1a0c37b85fd0c02))))) (q (q (q (q (w 0x2054686801700c6 0x34d4297430b84d6 0xc2c491864b0c06 0xa2c38e8371067e) (w 0x9ac40a806306ea 0x16345488425109a 0x20ec13c861d0af6 0x9d4145871d16da)) (q (w 0x5c05081f106ea 0x20540318371067e 0x262c13585fd10ba 0x186c2db85e90dfa) (w 0x1c745b6883b04f2 0xdd419f82750516 0x2840f8806306e2 0x156c2fe885d102a))) (q (q (w 0x9ac6c885d710a6 0x2a44426430b802e 0x185c489857b156e 0x1eda13cc58b04f2) (w 0x15ce30b89130806 0x2db43e28355051d 0x13f442683030e3a 0x9e441d857309de)) (q (w 0x17a42f685b7095e 0x1a1434388b31316 0x7c42c580630616 0x156c2fe885d0142) (w 0x5c6c885d710a6 0x22cc58b40179a1a 0x5c36786c70d16 0x18c3d3884f0ab6)))) (q (q (q (w 0x214c30085fd102a 0x26dc1358d910bae 0x5e1358d250c02 0x2152050c0950f01) (w 0x2a0430c4017802e 0x34a42e3426b86aa 0xa3e109865484f3 0x9c42ab83cf0771)) (q (w 0xc2e2b481fd026a 0x166c13a85591171 0x8b434243b98b3e 0x186c2bf8a06845b) (w 0x30c419143cf8b82 0x16846138561044a 0x15fe1a88d9301da 0x8162ab82050841))) (q (q (w 0x4ea045c08b0841 0x20ea301c23700b6 0x1c8403d8cdf1a2e 0x3b43e386030f02) (w 0x34341a8837d044a 0x180e00b8857054e 0x194c47f88f10141 0x148c2db86cf01be)) (q (w 0x18c42688d3118a 0x286033874110b6 0x2845fa85291a3d 0x9c462e85a1084a) (w 0xc041c080ed10a2 0xa9c1be8219044a 0x2c2c10a452986a2 0xabc19c811d184a))))))) (q (q (q (q (q (q (w 0x180c6868351066a 0xa9c1be83010a52 0xd446c887e30f52 0x85600b88571a1a) (w 0x215c076898f1b61 0x13740eb4529802e 0x16fc64f8a210c07 0x3b429482150576)) (q (w 0x34346c8801710ae 0xaec3018e3c842b 0x10b4050452983ca 0x1c7441d8a5d109a) (w 0x23fc66d80850132 0x1ea46818bd70466 0x214430d80df0a52 0x109446988c48143))) (q (q (w 0x15bc61e85a1109a 0x1604307839b1312 0x16dc42d885100c6 0x34ac2df8d030b7a) (w 0x2842df87a91a06 0x364442887e31296 0x5c42b82151a1a 0x323a050cd910b9e)) (q (w 0x37e0b781710202 0xfb41b0452980de 0x359c29487810562 0x113c290883b0e3a) (w 0x1684426842513a2 0xef44c4856f187a 0x175c29987110736 0x20ac3d3884f0d42)))) (q (q (q (w 0xd6c3b088510fc6 0x1a0c32583551a06 0x252c1b886891202 0x5c42b8d910b9e) (w 0x2054031833f1a1a 0x245c2cc4603842a 0x18542cf8b1d084a 0x1a24480860309de)) (q (w 0x18c2e7894b06e2 0x85440a8d9110a2 0x34341aa8d03067e 0xdc22ccc01710ae) (w 0x216c4a5859d045a 0x16642db85bb0c22 0xcfc1aa87a91a06 0x215c0318d0d0142))) (q (q (w 0x85440a8d91002e 0x14844d583ca8143 0x21340388a9304fa 0x18fc480883b0e3a) (w 0x113c47987071166 0x1a1c344842513a2 0x1d841dc86830d0a 0xcfc1ad861106e2)) (q (w 0x2144031882b109e 0x241469c422d8b6e 0x113c479871d109a 0x18741dc84ef084a) (w 0xcd21dcc85100c6 0x16b42d78a6d04aa 0x113c2d043cb8bae 0x34e41ba871d04ea))))) (q (q (q (q (w 0x160430783ca8b33 0x216c4a5822d0772 0x1f8c2db85bb0b7a 0x34346c8801710ae) (w 0x2843e38215102a 0x18c2cc422d8412 0x297426043cb90a2 0x15bc1e586891202)) (q (w 0x13bc42880630736 0x1f1c30c861b080e 0xc2430d85010bca 0x21321e5c5a5136e) (w 0x1144531440799ee 0x13bc30a8407122e 0x3392203c33f10a2 0x13cc278869511c2))) (q (q (w 0x20ac427884d19ee 0xdc42f286851166 0x257a228c3bd00c6 0x9d4674836f00ce) (w 0x3242b7845117ea 0x23b417a839b01e2 0x214c29981f50e22 0x215c42887e30bae)) (q (w 0x1d846868d91002e 0xdc434185e51246 0x1a8410a881500c6 0xcfc1ad87c7080e) (w 0x5c42b8d910796 0x85440a8d0d0fc6 0x3266c885a5136e 0x8b406485cf1295)))) (q (q (q (w 0x28410a8d910f52 0x32415d82d88193 0x2860508d0d1b22 0x1f1c42d894b0771) (w 0x38c60385b70b7a 0x2841ac85831666 0x364400b88570fc6 0x311c10a88151a1a)) (q (w 0xd541ac8bd4802f 0x284c3f640a19852 0x147c5b387d88193 0x1f7461187bc842b) (w 0x2e9c1258bd70af6 0xc0460487c50c32 0x22cc2f385ed0b6e 0x156c36486c71316))) (q (q (w 0x85428b422d8fde 0x8563f7822d0a36 0x8b625884b50d31 0xb663f989d90fd5) (w 0xee634186f714f5 0x126c23c85a71641 0x8746c543cb8d6a 0x272210ec38106fe)) (q (w 0x101e11981150bae 0x27fa228c4b90a45 0x101424344b180be 0x2540a1895f022a) (w 0x1184351804c880b 0x24ec6bb849b071a 0x148c36286050e0e 0xb544d4404d8742)))))) (q (q (q (q (q (w 0x4641088015047e 0x5c408d83750182 0xa0c143831085ab 0xcda141c37306e2) (w 0xd4451084e70a6a 0x30b4273428789fa 0xb541b8431189c6 0xe3625e897885ab)) (q (w 0x207a230c1910e95 0x1fda260c7670316 0x2d4a28bc80d0612 0x16663f8878f0152) (w 0x208c44b830911c9 0x36cc40b46038fe2 0x18ae26c857c8c13 0x18f619b80e509cd))) (q (q (w 0x19062e785af0b5a 0x94e12986150b11 0x16261f68d4903a9 0x16262c4805913ed) (w 0x19560f185831309 0x155a12dc27f04b5 0x29740e243b18762 0x155e30a860f0a12)) (q (w 0x2c145368c451595 0x13f430e8b510a56 0xa5c5bb461586a2 0x10610880408cbb) (w 0x1d32108c3070e99 0x144032466791e2 0x2e205dc0bb017a 0x13f42848065038e)))) (q (q (q (w 0x71e176874c8173 0x2a429584251cb9 0x2bd444b466b8f1e 0x1d3407b866b09a6) (w 0x11ac237839b10b2 0x1bc43b84e708ba 0x13f457f83df0f1e 0x174c63a858c88df)) (q (w 0x2b842bd84250bba 0xb1a0a4c8910292 0x262c0a48697028e 0x1e3c0548add0c9e) (w 0x1ca429681bf0a56 0x28dc61e839b1c66 0x211c43b84fd08ce 0xa1c4054149823a))) (q (q (w 0xf7c35485d30246 0x1ca43b5814909d2 0x14b47198891037e 0x21dc51b839b187a) (w 0x1e3c27e80a9108e 0x26d4588414988ce 0xa1e27e8397156e 0x1aa432683e30075)) (q (w 0x1fc407a8b01061e 0x6fc08e876b02e6 0x222c55684e91122 0x2d444b890d0e9a) (w 0xa1c25784cd1746 0x1ed41f78a6b0e52 0x211c43b8875106a 0x126427e878f0152))))) (q (q (q (q (w 0x138c57f81488077 0xc5a05ac03b09fa 0x52205ac0b50076 0x1ca405a84e708de) (w 0xec51b852d0382 0xee27e884710ee 0x2c0a287031329 0xa841538bcc816b)) (q (w 0x126407a89b88293 0xa862848c90850f 0x87218bc45b08b1 0xce40d88a971342) (w 0x2e1a1f1c12d06b6 0x2f0a18ec377063a 0xc240594459860e 0x116e1ad8dcc8167))) (q (q (w 0x1e3a237cc750b25 0x79412841298252 0xb6c10e458d83d2 0x313c2c8466b86fe) (w 0xc1c0c883e48cdb 0x47411488ee8ce7 0x5ba351c9bb066a 0x1a8c08e833f114a)) (q (w 0x1d52351c27f1376 0x96a35ac5a90b56 0x260a332cadf0cca 0xc1c17a46cb80da) (w 0x264237ec0f50da3 0x1c7613e806d123e 0x2b3425b85a90bd5 0x15142a1861e8e43)))) (q (q (q (w 0x41449b8b528c3f 0x1d8644f8d148e83 0x1bb23b9c1951ccd 0x64c72a47818522) (w 0xe7c12c47a78742 0x29c40de8d32873f 0x92411b47b7943e 0x143c24b47bd816e)) (q (w 0x318c4b98cc0892f 0x1c6c63788668a1f 0x1f2e1ad8e268f8f 0x5b23ecc64b19dd) (w 0x268465347e381fa 0x15a45a0480b8432 0x3e424f456983fa 0x60241dc4b9102b))) (q (q (w 0x35e04d88fd01ae 0x30a202ec00500b9 0x211e450841f0a6e 0x137c57083fd1595) (w 0x31ec1708337108e 0xd442ca8c0904e2 0x108c1fc8420909b 0x21462e18d9e909f)) (q (w 0x1082429c4451559 0xeec4254857811a 0x15762ae877e8777 0x1d2242ccdb319a1) (w 0x118c44c485d833a 0x118e1cd84fd1472 0x1bf41808c271045 0x9d4326863305ea)))))))) (q (q (q (q (q (q (q (w 0x368243bc98302e2 0xa7c6f282a51502 0x1f161a882ab0f8a 0x2392452c5051611) (w 0x22c60548d61116e 0x27cc13983311551 0x22c411d80990402 0x12245c289ef0d2e)) (q (w 0x244c63a85b70b8a 0x22946718ce11122 0x225c1118dbf1b2a 0x177c1c984990baa) (w 0x19240ee48b1858e 0x2f344f781f9052e 0x282245bc5c50912 0x51434b88b98132))) (q (q (w 0x1b041cd82eb066e 0x140445b48c78b92 0x229667188a5118e 0x29dc53684891679) (w 0x37545638c36916f 0xa7408e81430e52 0x1b044348b1d066e 0x3944a684fd0c1e)) (q (w 0x356c1d088b70926 0x26e46c68a23114a 0x338417785df0bc2 0x22961638d950152) (w 0x1ca4477c90b186d 0xcdc14e811d0286 0x183c3608869163a 0x124c072894d09fa)))) (q (q (q (w 0xb1c6ca8ce109de 0x23ce0698b0091e3 0x1dac1848ddd098a 0x4e44348dbf186e) (w 0x30f44b48997023a 0xbac1738a81066e 0x2dfc29a84890946 0x23c453b8a6d116e)) (q (w 0x36540548ce11ab6 0x22943f88897058e 0x231c5a48a8085d7 0x1492251c5c913a2) (w 0x1a5c04c89f31c86 0x171424489ef12f6 0x128a2e2ca770946 0xbac2e284930a0a))) (q (q (w 0xbae1638d9519c2 0x2c74249c2971799 0x253429f860f01c6 0x1b7c5ac8b3c81c7) (w 0x170c007840d01c6 0x3b42f885ef0b82 0x365467082eb0ba6 0x2c8c17440e3858e)) (q (w 0x281c10c8bef18ba 0x174c0d68b3d090a 0x168435086170c36 0x2bc2174c56d052e) (w 0x3c58d82eb8662 0x1684174840d13a2 0x2b945e682970ada 0xba607688d90c36))))) (q (q (q (q (w 0x128e1d08a5f1bb9 0x174400789b51b1a 0x3b46df8425113e 0x17543f884fd10d2) (w 0x128a2e2cd9519c2 0x3c6c689b5085a 0x21a40768dbf0ba2 0x36542ea87f109fa)) (q (w 0x1b3c18388ae8947 0x128c25781591bba 0x168413a829d0e52 0x222c2ea87f10b8a) (w 0x33844a6856b09de 0x21a4284876b034a 0x36540768dbf09fa 0x128c67082e88947))) (q (q (w 0xba607182c71b2a 0xcc4138841909d1 0x4d432e830b03fa 0x2642434135852e) (w 0xcc4138800703fb 0x242467581f9020e 0xa5c0f781350bc6 0x50c70b430b858e)) (q (w 0xfb404c8e428947 0x171608a84e90d2e 0x17145c981350bc5 0x4d614b82eb03de) (w 0x21a404d81c310a5 0xc2c1f6827116da 0x4d42f0890903f2 0xba453b889709d2)))) (q (q (q (w 0xa5c175835b1442 0x38c30d8359179a 0x186a09ac2c71b2a 0x365409a835501c6) (w 0x110473d4135858e 0x19c037849f1ab6 0x1fc461b8599020a 0x25342f18e370e52)) (q (w 0x24ec367865319c2 0x364425b851f0d8a 0x21a427782e9112e 0x2a46ca813509fa) (w 0xd642498d0e83f3 0x50c477430b86aa 0x2f9c1628337023a 0x27443948d5b07da))) (q (q (w 0x15bc11985a1089e 0x13bc5e68a7f052e 0x21a4280894d0a0a 0xc2c64380a909fa) (w 0xba467082c7026a 0xa1c46844939b2a 0xb746ee89cb098a 0x12b426e8337055e)) (q (w 0x225c61b81f9075e 0x21a44a684ef05d2 0x4d418580a909fa 0x1fc46ca8ce1058e) (w 0x265c20241f98926 0x1a5c4c38c1903f2 0x2f5c119876117ce 0x365467081350616)))))) (q (q (q (q (q (w 0x22e40ea41f9858e 0x137c1f683370572 0x14145eb823303f2 0xb1c09a830b129a) (w 0x7e62498d9519c2 0x1a244808e6f02b1 0xa6c6df830906ea 0x222c3f881f904ea)) (q (w 0x13f443484ef112e 0x365409a82e90152 0x186429b8c5083f3 0x36fc0718ce10616) (w 0x22cc367868b0446 0x26e425b851f0d8e 0x225c16381f905de 0x13f443484ef05d2))) (q (q (w 0x38e0548d95026a 0x2146ad8dd51771 0x38c13880670132 0x12dc28f86c50e0e) (w 0x41c4dc8d8d0402 0x2a40fc82ef0bbe 0x4d427784fd10d2 0x38e6ca82e9112e)) (q (w 0x50c61b8bbb0e99 0x141638d5b090e 0x21c0294135800e 0x264439484490992) (w 0x89c2f687010d16 0x109416841f98ab2 0x32642d08cbf10d2 0x4d46ee831503f2)))) (q (q (q (w 0x36fc315823504a2 0x17844dc8d8d0caa 0x8ec6ca85df02e6 0x179416382ef01c6) (w 0x4d46fd89b8826b 0x4d62ea889705de 0x338c08e8dc503b9 0x2eec0578d5b14d2)) (q (w 0x8ec61b8dfb1bba 0xb1c2ef8d8d01c6 0x257a0fccd9509fa 0x1c0c17e86971bc6) (w 0x9440fc89cf0286 0x36fc434823509fa 0x41c2f089b90caa 0x2a409a85df02e6))) (q (q (w 0xb1c17785d5112e 0xb1209ac0e31b2a 0x17c59281f995c6 0xd843818a95050f) (w 0xa1a168c9cf0286 0xa1e27384e90e06 0x51c1988c87046d 0x7a45f84287850e)) (q (w 0x1bd41708a7e85d3 0x2a52185c2e90c36 0x71c08e84e70e06 0x30dc143830b067e) (w 0xb1c07184fd05a2 0x30f2202c7f11b2a 0x1012249c39b1312 0xa1c1854405826a))))) (q (q (q (q (w 0x10144118351050f 0x38c6ca82c709fa 0x4d41434405826a 0x17166ca82c701c6) (w 0x132465f822700a5 0x19c03687290892 0x199a029c7f10cce 0x192c0298d5b00f6)) (q (w 0x2f3418483710d06 0xd541ac835b1b7e 0x30dc2e2833f06a2 0x8ec6ca82c705a2) (w 0x2a409a87f101c6 0x14e2028869112e 0x40434f81f5074d 0x166406f841504c2))) (q (q (w 0x194c383857918c6 0x1b3c3628bfb0c72 0x109422785210e52 0x2a43f888350f6a) (w 0x24ba06fc07b02d2 0xc246c681f502ce 0x15fc2d08dbf0ace 0x8ec44582c701be)) (q (w 0x2a409a87f101c6 0x13bc2028869112e 0x1dac4a683bd0a02 0x365467080530a12) (w 0xae404381d48203 0x2a0c38e833b0e52 0x10840fa84df07d6 0xc246c68bcd08aa)))) (q (q (q (w 0x36fc2b3856f07a6 0x356c220857f0b42 0x38c11d82c70202 0x225c05481350fe2) (w 0x343c6438501129a 0x4066ca8ce100a6 0x8d411b8a830961 0x4043c781431616)) (q (w 0x36540298d0f190e 0x14e07182c719c2 0x2c7458585830469 0xb444a68d0f0ba6) (w 0x3c06f85a08203 0xef42b588690ed6 0x140427e85090ec2 0x37e07684ef129a))) (q (q (w 0x2edc13e84591bb9 0x16840f0844f0e52 0x36fc05487f10ada 0x37c30d85c101da) (w 0x4d40298101186e 0x338444580e30476 0x187411e8d95058e 0x40461b80df11b2)) (q (w 0x222c071823b026a 0xb1c6ca805319c2 0x11042e98b3c83c3 0x192c6a942278726) (w 0x3c34189b51bba 0x89c1cd815d079e 0x15b42d0859d0806 0x23640f08359179a))))))) (q (q (q (q (q (q (w 0x36fc0808c3701be 0x3384054805301da 0x8ec6ca888b058e 0xdfa029c13501c6) (w 0xa1c1358c330aae 0x364c0a482ab0452 0x208c693835101da 0xb1c3f8845901ea)) (q (w 0x38c0b480a90476 0x37e6ca805304ea 0x363444b83a10719 0xbbc2ef85d51372) (w 0x2a411d807b01be 0x3dc73a410181c6 0x88c4dc88971b7e 0x2a406f82ef0baa))) (q (q (w 0x1f4206fc05304ea 0x7d46c683ab0ba2 0xd542c687f105c6 0x10846f28dbf179a) (w 0x117c15582a30552 0x19c03687290892 0xb1c0808d5b01be 0x14c13a823b1b2a)) (q (w 0x1b140ac40df81c6 0x2a42cc84b70c96 0x12dc434410190d2 0x4d627784fd02b2) (w 0x72206fc0df0e99 0x14dc154817d0a56 0x57430b825105fa 0x280c11a857d1b7e)))) (q (q (q (w 0x178411187031652 0x8ec16889cf16e2 0xb1c06f878f0286 0x52607180531b2a) (w 0x2ca40028c6d1329 0x50c2ef85e1020e 0x17c54a41e1858e 0x812113c0b507da)) (q (w 0x13b4113844116fa 0x7bc2f18b290ace 0x36fc19f836e840b 0x37940338b2b1616) (w 0x11041d483eb0842 0x8144ce81f516ba 0x1fc411d81430a0a 0x13f4434889703c2))) (q (q (w 0x33840a4894d0a02 0x37c3c78d95058e 0x8f6071805304ea 0x89c54a8b3913fd) (w 0x784102823d016a 0x37c3c78143112e 0x14140718053058e 0x21a42808ce1129a)) (q (w 0x7866ca814909fa 0x338c1298de51615 0x2ca42768227149e 0x14040f085d50ba6) (w 0x1e3c0a181490a0a 0x33846ca805301be 0x1a5a029c0e3058e 0x21dc3a640df828e))))) (q (q (q (q (w 0x2c44565830a81c7 0x225a0a4c3930722 0x222c6ca81350ba2 0x180c1a8814883c3) (w 0xb1c6ca81e10ba2 0x95c05480531122 0x1a0c3628d8d133e 0x5c4071864b03ea)) (q (w 0xb1c0b382ef0152 0x92403240e39b2a 0xe0405b85610376 0x208c1a887c506fa) (w 0x36340fa8ddd114e 0x1ca421e80451cda 0x19c03d806d1ab6 0x33846ca825701c6))) (q (q (w 0x140298891058e 0xbbc1c98391000e 0x1ff413c837c816f 0x10846ad40e386a2) (w 0x1ca4212842b010a 0x14c4488bf91186 0x184419a41498152 0x244c5888b871596)) (q (w 0x161a0b3c3930722 0x5220f0cacb05d2 0x13f4434874d061e 0x1c4da89b702ce) (w 0xb1c02980b70476 0xbbc00b83af1b2a 0x374c2434149933e 0x1c002840d0856)))) (q (q (q (w 0x14fc17285f8847b 0x137c19b833f06a2 0x235c211842507ae 0x356c04c83ad0842) (w 0x2a444884ef047a 0xe4c2318869020a 0xb1467081490932 0x2dc11d81e1185e)) (q (w 0x365416380530722 0x2f32124c2ef000e 0x2641ac833113ee 0x92459e861d09ce) (w 0x2dc11d81e1185e 0xb1c029839105de 0x52424c84731b2a 0x356a124c393000e))) (q (q (w 0xf5c033823d1cda 0x80c1d8810110d2 0x59c2f184ef09fa 0x12640828249112e) (w 0xbbc05b823b0292 0x222c1638d9503de 0x1c05480531122 0x394411e40b782d2)) (q (w 0x13bc02988911ab6 0x2a46c884fd10d2 0x109423741019b2a 0x9c421085df04ea) (w 0x1f8a0a4c2010132 0x355c1068d1d023e 0xeb40a4823b04fe 0x1a2c329898b0202)))))) (q (q (q (q (q (w 0x4d43b586cf0d92 0x20d43da8d950a12 0x14c448888b10ea 0x36fc44b8d910152) (w 0x2dc3f885d502e6 0x192c534874c8203 0x224402788e50d06 0x3124375416780a6)) (q (w 0x2640a4804f04e2 0x4740b3823b0402 0x40459e84e7075a 0x11cc2ea81731b7e) (w 0x2a402988911b22 0x1fc41c98391000e 0x2dc3f885e1016e 0x25c2f08486809f))) (q (q (w 0x1c002810b0306 0x7a416240b78286 0x1c0028b25046e 0x21344908a0a8203) (w 0x121c63880331b12 0x265c0c1817f0a16 0x2dc54a8101012a 0xe4c027878f0286)) (q (w 0x14c1638ce11b2a 0x2e12027c007000a 0x13c4a680071a5e 0xdc205bcd9519c2) (w 0x2ad43258683149a 0x2dc08e8143186e 0x225c5708dbf0612 0x2a40298b0703c2)))) (q (q (q (w 0x3654670804f129a 0x2de1638d910fe2 0x3384027894d1621 0x30545e641499b2a) (w 0x59e30e83590662 0x1aa43948149185e 0x273c1ef811d186e 0x11cc36f8d5b090e)) (q (w 0x2dc1cb8b0914ca 0x2a40298891058e 0x13c4a68007000a 0x23ea05bcd9519c2) (w 0x9fc082807b149a 0x2b844e78dbf186e 0x2c2453284731ab6 0x14c44882c7072e))) (q (q (w 0x13c4a680070152 0x5266c88d9519c2 0x50c0f7c1011529 0x1c0f74201800e) (w 0x180c0f08ae083df 0x47455a864b0d06 0x2c1c1008c3703de 0x364405b823b0292)) (q (w 0x2a40298891058e 0x3654670804f129a 0x1f6425640b78fe2 0x180c1da815d0d06) (w 0x119c5708a6d1b7e 0x22441cd8b0703c2 0x13c4a680a900a6 0x30dc11d80b719c2))))) (q (q (q (q (w 0x5266ca82c70402 0x10f41da83e70839 0x1ec0368d5b0e52 0x5761cb8ce100ce) (w 0x36fc35183f10c39 0x7be1638d9515c2 0x36fc3018d750d45 0x14c44882c71b2a)) (q (w 0x80c1a8830a8407 0x7bc3418585046e 0x5240ae816f0c96 0x1405480531122) (w 0x3384027894d000e 0x80461b823b016e 0x52608e8d95058e 0xe6c0ae83fd03dd))) (q (q (w 0x5245c284e908ce 0xb1c11d8201186e 0x1c05480531122 0x3654670804f129a) (w 0x174c2e44149816e 0x1c1cb8b87193e 0x253427483fd0c2e 0x2dc6ca8ce1009e)) (q (w 0x3ec3e0415d858e 0x5b40b78289050a 0x1c04345865306ea 0x186c63a85b70bd2) (w 0x236444b83090bba 0x20d43da82c906aa 0x2a4029889110ea 0x3384027894d0026)))) (q (q (q (w 0x47405b87f11b2a 0x36fc1638143186e 0xcfc0e340fb9ab6 0x25342e4811d0c36) (w 0x1fc46ca8ce1009e 0xb1c0a18c37072e 0x174c0ae80fb1b7e 0xed442740fb816e)) (q (w 0x194c29441c78132 0x309c37586991796 0xb9c54884c3097e 0x225c2e48c75145e) (w 0x16dc434842b0ba6 0x2b84510803b0af6 0x356c07d836b0bba 0x4e461b876b038e))) (q (q (w 0xe5c1f7815d0286 0x21d441a87b5058e 0x253405480531122 0x1fc46ca8ce1009e) (w 0x28201dc149016e 0x109431a827519b6 0x1774184842118ea 0x29b46df8099076a)) (q (w 0x784233889715c2 0x52401d839b160e 0x224416387f1016e 0x13c4a680a900a6) (w 0x364201dcd9519c2 0xe6c050c5e11162 0x3654670894d00a6 0x2dc0e38b08816f))))))))) (q (q (q (q (q (q (q (w 0x3654670804f129a 0x178401d40b78076 0x1ca44f8816681f7 0x50c1ef8c370d52) (w 0x121c53286df023a 0x14c448839701f6 0x253400380050152 0xb1c6ca8ce1009e)) (q (w 0x250207dc0b71ab6 0x14c1cd8a6d08ce 0x3384027894d000e 0x2de07d80b71b2a) (w 0x1a8a07dc2230075 0x187461b832f00f6 0x17842438a650286 0x2a402988911ab6))) (q (q (w 0x13c4a68007000a 0xb1c01d8d9519c2 0x3ec6df80b70476 0x3ec2f08b0881f7) (w 0x3654670804f129a 0x8c61b40fb8076 0x356c1f68a6d06c2 0x8ec0028891058e)) (q (w 0x5cc6df839b016e 0x13c4a680fb160e 0xec6ca805319c2 0xec07d839b0142) (w 0x33846ca804f129a 0x325434b402380a6 0x8c2ef89fc8077 0x2dfc489404f80a6)))) (q (q (q (w 0x21a427e84e71536 0x2ffc0f28053009e 0x95c01d8ce1028e 0x13e6ca82c70046) (w 0x17c48985350679 0x13f427384e91536 0x175402740a1828e 0x2de0a280de809f)) (q (w 0x7d41088b9b11c9 0x2c942e882af1b1a 0x95c05480531122 0x2dc6ca804f0fe2) (w 0x2c1a06fc023058e 0xcea07dc94d1536 0x25b20a4c3590462 0x161c61785d31362))) (q (q (w 0xe440278023016e 0xb1c02980df01f6 0x52207dcd9519c2 0x2c07d81e9058a) (w 0x8c05b8d9501be 0x302206fc04f058e 0xfc45c382c503d2 0x15dc46f40fb9b2a)) (q (w 0x338a0a4c27f1846 0x4a4434415d8bba 0x26ec050807b1006 0x95c01180b71b2a) (w 0x356c13f800b01f6 0x262c0a48d8d02ba 0x180c34188bd0d0e 0x1fc444b836b0152))))) (q (q (q (q (w 0x37c4458891009e 0x27ba07dc2c700a6 0x36544cf8703026a 0x1a5c054888b058e) (w 0x262c480814901f6 0x1a0c3438689117a 0x1fc406f88970c06 0x2244445836b009e)) (q (w 0x95c01180a900a6 0x23d42f983f6809f 0x8dc6f282b9166a 0x2cac12b86970076) (w 0x13c4118351066e 0xb1c01180b71b2a 0x183c18e88688077 0x8c42748c0909fa))) (q (q (w 0xcdc01d800b00be 0x13c41183511656 0x8c05b80531b2a 0x17544fe403b858e) (w 0x13e27e88690bbe 0x13c54d858909d1 0x4541198bff067a 0x14c6708d950016)) (q (w 0xec11d8023016e 0x316c4a2404f858e 0x36340aa852b0742 0xfb41fc85d10be2) (w 0x117402988911ab6 0x2e4c6c884e907be 0x38464f846b0b92 0x3654027869709ce)))) (q (q (q (w 0x37e1638023016e 0x37745778651199d 0x259c2318c3710d2 0x17543f880df1236) (w 0x11ac22e8ce10b92 0xcfc5c98d9101b6 0x139c0708337193e 0xec11d804f0d2e)) (q (w 0xb1c6ca8023016e 0x244c532861681bf 0x2e4c0298d9501be 0x8c0278697058e) (w 0x3ee1d08d8c81bf 0x12841f0801d0459 0x1c1c49d84110936 0x10ac60f83a10d8a))) (q (q (w 0xa2c4ae8302803b 0x356c312808d0e52 0x136c19b833f003a 0x20d43da845d01c2) (w 0x14c448888b10ea 0xec11d80b70152 0x13c34b80bf058e 0x13f443484ef0046)) (q (w 0x363406f8d911b2a 0x2342218046803b 0x19413a828b0e52 0xcfc1ac8bcd06e6) (w 0x562023c337193e 0x13bc054888b18b6 0x37c6c88d9509fa 0x84456641299b7e)))))) (q (q (q (q (q (w 0xaf44b187f1186e 0x19fc02382af171a 0x13b409486cf0d16 0x14c448801d132a) (w 0x13c34b80b70152 0x33844a685050046 0x37c6c88d950a12 0xb1c01d823b1b7e)) (q (w 0xdc419f8618803b 0x1b3c5a6868b0b6e 0x225c09a84b70612 0x177c2e887f103c2) (w 0x14c4458d91003a 0x141427782c70152 0x37c6ca84fd10d2 0x23040ac401d9b7e))) (q (q (w 0x272c63a84c50bda 0x26d44db89b91bba 0x21a400e84990bba 0x36fc06f84ef09fa) (w 0x14c448888b1b2a 0x13d419b401d8152 0x74023c3511656 0x8c05b803b0476)) (q (w 0x14c1638ce11b2a 0x12d41ec8506803b 0x148c2c9847b09e6 0x1b3c356842b183e) (w 0x277462a40238dd6 0x14ac21285910af6 0xe7a01dcd9509fa 0x29a424f849d0242)))) (q (q (q (w 0xf7c6ee83a301ee 0x12bc51c87c907de 0x192c01188650076 0xd6c1b987670d06) (w 0xb1c6708d95067e 0x180441887af10de 0x1ab42068499003a 0x8e2f286eb0d7e)) (q (w 0x13f430e8a6508c5 0x10ac3368c1e8077 0x30242e0803b10ca 0x33846ca88890046) (w 0x1b3c24c801d0c02 0x353439240238dd6 0x31642918425085a 0x126400e86010a32))) (q (q (w 0x3632027c56d0d9e 0x28e42e88a051772 0x33846ca84250896 0x14ac2fb8a3880a7) (w 0x13c43284fd00a6 0x365465182090046 0x5a400e860119c2 0x170401d40238d5a)) (q (w 0x307c444403b94ba 0x13e30d8b3309de 0x15ac2d182a30e49 0x14844448425085a) (w 0x13bc4a6860f183e 0x160c557888880a7 0x13c029861d0af6 0x36541ac803b10ca))))) (q (q (q (q (w 0x7430082c719c2 0x13e37586cf0932 0x13bc4328a5b0e91 0x8c1aa88d90076) (w 0xb1c6708d95009e 0x1b3c24c801d0c02 0x13e25b851e8047 0x297430d886509de)) (q (w 0x14e00e86011b2a 0x2372054c29d0b41 0x18044468701096e 0x161a05bc5b7003a) (w 0x13f430e88b714ca 0x365402980b710ca 0x2234367840d0932 0x34c206fc01d0c02))) (q (q (w 0x103429f85c9072e 0x4a61638d9506aa 0xf0c0308049090d 0x47406384150206) (w 0x1bc73280a7014a 0x109422b872515ba 0x29b423584850a56 0x185c53288991226)) (q (w 0x1ebc4378d9509fa 0x126400e86011062 0x96424d4049881a 0x27e403a8079081e) (w 0x148c28f84271ace 0x1244328a93096e 0x1a1c325863f0252 0xd6c1b987670d06)))) (q (q (q (w 0x21bc1638d95067e 0x1afc35688310f5e 0x1804011888d0d9e 0x125c6984049803a) (w 0x7a443285c909fa 0x12402980df016e 0xb1c6ca8023111a 0x1b3c206801d0c02)) (q (w 0x12603d820c8047 0x7430088db1119 0x14e011868b06ea 0xc5453985a715cd) (w 0x37744bb811d186e 0x36fc19f82fd0216 0x22341638d9506a2 0x364400e86010baa))) (q (q (w 0x169c53940618bc2 0x1a0c49d843b12ee 0x30dc6ee831506e2 0xbfc197848701de) (w 0xd446df833f00c2 0x8d46c885d5111a 0x33640ee81ff0bc2 0x7430083591946)) (q (w 0x1861638d9506aa 0x1d9c1a8885d1b7d 0x743008d9506b6 0x115c3924075858e) (w 0x1214029852b04fa 0x2842738899186e 0x356c432818309fa 0x41c6f182fd07d2))))))) (q (q (q (q (q (q (w 0x140a3896d19c6 0x364411a807500c2 0x36fc1ac85e10bbe 0x18042ea888d06a2) (w 0xb1c66c823b003a 0x8d417d40539b2a 0x119c5c240618bc2 0x1a4443240a18726)) (q (w 0x14a052c4ef09fa 0x51c6ca835900c2 0x3bc2434061858e 0x127461b80f10286) (w 0x25dc51e85a70876 0x7430082c71b22 0x7742f080a79bba 0x1a1449d88b300c2))) (q (q (w 0x37740ce83710d06 0xcfc66c80530602 0xd6465183511b7e 0x36541ad876706aa) (w 0x18042ea888d058e 0x3ec6ad4053803a 0x30dc0a189670bbe 0x126c24e843b01e2)) (q (w 0xdc42d386831276 0x37744bb831514e6 0xcfc03a85e11b22 0xb1c6ca83511b7e) (w 0x7430085d5111a 0x2c2421f405380a6 0x13f42958843001e 0xe842e88d8c801f)))) (q (q (q (w 0x22342578c59001e 0x16ac35a849d0942 0x33846c88d4b01f2 0xc1c1b886831276) (w 0x1d9c0ce80530fda 0xcfc00e860106b6 0xb1c6ca83511b7e 0x2222030c5d3001f)) (q (w 0x12bc2ad8865187a 0x29cc2f489ab03ee 0x28431385a90cbe 0x48408f89ed003e) (w 0xbb407a8171023a 0xb142518c370dfa 0x18444680a51726 0x1ebc6708257001e))) (q (q (w 0xd6465182091062 0x1a0c491864b06aa 0xc1c1b886851166 0x1d9c0ce80530fda) (w 0xcfc00e860106b6 0xb1c6ca83511b7e 0x1d62338a6c801f 0x70c2238c17089a)) (q (w 0x2194296852b05a2 0x33840528977098a 0x36fc19f8053001e 0x3654163835b06a2) (w 0x286257801d0c02 0x115c229844d160d 0x14b429582d10386 0x174c62c40b789fa))))) (q (q (q (q (w 0x28444680b7018f 0x14c0078ce1095e 0x3654163835b06a2 0x30da050c01d0c02) (w 0x16a44f680f505a2 0x18444680a514e6 0xc1c0ce800f0142 0x1d9c1a88dbf067e)) (q (w 0x1fb46ca82c706b6 0x3e00e860100a6 0x14e13e806d12d5 0x1682030c3a10fa9) (w 0x10c411640a18ada 0x10940508889169e 0x28641887af10de 0x1d22052c4db0959))) (q (q (w 0x3e00e8601001e 0x1be205bc6db0c99 0x18046ee8977062a 0x50c61b811d003a) (w 0x223406fcd91058e 0xcdc2f085d501f7 0x7430082c7001e 0x4640a88370820f)) (q (w 0x390a08fca5b0217 0x8dc55485e103fa 0x338419c8de90496 0xadc2e38005057a) (w 0x4a66ca800f058e 0x223409485e101bd 0x1754083801d0c02 0x51c2f08c5281bf)))) (q (q (q (w 0x41c15e80df0d86 0x3c00e8601058e 0x23e409c876681bf 0x30dc639818b09fa) (w 0x36fc06f81851c2a 0xb1c6708d950446 0x37e007801d0c02 0x2ab42478ba31bed)) (q (w 0x23cc44641078a5a 0x12bc2668ddd1106 0xdac06f87ed1b2a 0x4e43b3818b023a) (w 0x50c61b801d0c02 0x111c03a4129858e 0x2adc29581c3182e 0x4e40a1836b0252))) (q (q (w 0x186c08382c70c3a 0x1d66ca8ce1001e 0x338403a803b01f5 0x180409c87670316) (w 0xb1c0a18c37003a 0x47a01dcd95001e 0x1b146ee8c59060e 0x193432586430d06)) (q (w 0x1fb46c88105156a 0x1d9c0c5811d01be 0xb1c0a18c370272 0x74300803b10ca) (w 0x22344d5874880eb 0x2c043a440fb8b6e 0x174c07d87010ca6 0x1d9c08e80df0fda)))))) (q (q (q (q (q (w 0x3c30d8143186e 0x219416381391b2a 0x1d400e86010076 0x1d65068adc8077) (w 0x78207dc5d31119 0x141416380df0b16 0x2822083cd950076 0xebc1ee411f810e)) (q (w 0x8c28f8017095e 0xa7411d80490d9e 0x1ebc43782750b2e 0x11400e86011062) (w 0x15645da8d908047 0x147c25783dd095a 0x193432586d30d8a 0xb46c6816f0476))) (q (q (w 0x34b403380850062 0x47c6ad80230172 0x41c4448b33089e 0x37c3f6800f008a) (w 0x51c361811d06d6 0x4e43b3818b028a 0x13bc1638143186e 0x1404670894d0a0a)) (q (w 0x180427e886509ba 0xec6ca860f003a 0xeb422a81e08047 0x8c392890b1086) (w 0x51c361811d01be 0x4e43b3818b028a 0x13bc1638143186e 0x1404670894d0a0a)))) (q (q (q (w 0xec27e886509be 0x8e00e86011b2a 0xeb4043843d0919 0x1265f087ec808b) (w 0x41e25784ad18b1 0x15ac44683090bd1 0x15646ad842b1112 0xac01683dd091a)) (q (w 0x18642db87ed020e 0xb4c212800f0046 0x147c257864d1166 0x1240b6864b0d8a) (w 0x51c361894d09ba 0x47467080df028a 0x30dc09c87670316 0x219427782c70286))) (q (q (w 0x18046ca803b09fa 0xebc62c4023803a 0x192c362851f0046 0x13f4432804902da) (w 0x62c01d84ef129a 0x51c61b87670d86 0x4740a281430272 0x18041638ce11b2a)) (q (w 0x2e2011c0df003a 0x321c042829d1806 0x14142e983390202 0x1c94002850909fa) (w 0x1094215842d1112 0x3c1b580df058e 0x18046ca84fd10ca 0x1c2438d5b003a))))) (q (q (q (q (w 0x2c2a01dc0050046 0xf92080c201132e 0x23b46ee8e3b11ce 0xabc2e9888d0612) (w 0x40461b87ed066e 0x8c0028007090e 0x1a2c163800f01be 0xec29086cf0cfe)) (q (w 0x1d9c27e8865034a 0x743008d950a12 0x121c4ca84ab09de 0xee00380050046) (w 0xcdc0f08b870c31 0x9f422c87488203 0x21c11d8c370e4a 0x6940338099012e))) (q (q (w 0x14243b384fd10ca 0x41e00e86011b2a 0xec0838a090201 0x37c3f682c7000e) (w 0x2534282800f0046 0x743008d9519c2 0x41e18387488077 0x7430080df0fda)) (q (w 0x1c842e8888c823f 0x7d449188b31b1a 0xdd46b786830d0a 0x21940d280df0fda) (w 0x3654284876709fa 0x4a611d801d0c02 0x2e444485830991 0x10f4094827504fe)))) (q (q (q (w 0x30dc0828cd30e4a 0xdac06f87ed19c2 0x141400780230732 0xb1c6718d911b2a) (w 0x47c11d801d0c02 0x47e63f81828173 0x12dc13a80a11119 0x1a0c28f852106ea)) (q (w 0x19f449183451202 0x4140d28acd13da 0xabc15c8ca3020e 0x30dc05c8ca5066e) (w 0x364467186c3023e 0x37c3f6800f058e 0x13f443284ef0046 0x18046ca85090ece))) (w 0x50c03b003a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,163425615864559321056148537350),(4,1026919682631073927),(6,1026919682631073931),(7,1982653),(8,810742502202146832),(11,14362787926),(14,1982578),(17,16241614913),(18,846849518089030855946956030024),(20,72846340893923491622494343),(23,8486322025807343861928),(27,932356184748441735),(29,133055739125825),(30,693282995252667918627511648273),(31,7121280982050149761170),(32,9740205157030922625030),(33,153824247165768652291024141555170449432590),(34,564567458888018956502940393607),(35,626470808745953186375074701466),(36,100062671921175),(38,1271282688770091462077457424766480533688680471),(39,12987052816778924843040),(41,255035295351214087018631127057),(46,1035945575932190859),(48,544724750335511681091605094414),(49,14362001441),(58,2292179704442555594092023589847057),(69,936862535235395729),(78,62871780463815627174445190),(80,8929219544854708731969),(82,8154433776310258548886),(83,7627032835107807230262231201423416),(84,1085495067505189009),(85,11843318655411645177888),(87,710654055225011278907630157849),(89,299601136580988802734108131342),(90,113262248444051),(91,10588976097641707798553),(93,515044718053547161499015979144),(96,708186330525489717430808944659),(99,136904230912089),(100,16912924726),(101,465561775529117575319551556915063255744546),(105,710654055225011279457386168352),(106,116562393989269),(107,932341340871843987),(111,1982647),(113,626470808598221604499569901743),(114,136355885326525),(117,9150454358654328373421),(118,139104932995265),(119,932332544376094855),(121,1020139065046356348182167224352),(125,14429388906),(128,5132048865245963036551076228841618),(131,58278478815287),(132,968361891486474387),(133,53174799136369103457312189370161373206),(134,968387730009702535),(135,7932924206644854997131),(136,117659959279767),(138,8929066404873044705419),(139,9335079445719682384031),(147,14206428078128464511811598),(152,8965964399368870273158),(153,133605428011155),(157,64684246747946395762942106),(171,34155733468823776454246414),(173,307044495029234019142147137554),(176,66498041368780108440174737),(177,10588822942266880737311),(214,9335151512112028336334),(227,968387733096882311),(232,6899870507521614692486),(233,94018043199622),(234,98416089710726),(235,9150684072474041794738),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,76473487395751187111698614),(251,10847144907794660253702),(252,9335142493365351112850),(258,189339732067392708518920700883767269197170915520397466),(259,1035927981128999046),(266,2821370972585495376894619756300612719921004598),(269,8597218666330316988586),(270,8412584595705812050080),(273,1581239),(275,599225246221020122068079198362),(277,2170465435547780508135207559380998),(283,95669055742090),(284,8486466158038588162219),(285,1425454),(288,34155991763778151360233489),(289,1139544859096866925),(298,8486466158037782855851),(301,11142342363015744405542),(305,86871888756769),(307,819754099772031030),(321,7870367244415686452791706793541649),(327,2271889873848535090615370587144226),(336,139101778436253),(342,8855504605810728960144),(344,842269899086880907),(345,1089987120515678387),(346,11289920815357093109778),(353,837769598330101906),(354,1089971177462849682),(355,1982650),(361,29319845686869884500394006),(362,239478555724302879372056982676053456799775627191435274),(364,931005871429744064899861381174),(366,1085473625216540847),(367,66497856869826268782346380),(369,2398324453952576544793),(373,851283145722814619),(374,2398346975798534291481),(380,58337312421501896743944225),(386,11806208971389213605905),(392,8117513250619136376978),(393,11806461178465904492561),(395,594276508710496062912792690845),(396,9150666047630171045977),(397,9150593984536695742522),(417,10335526995),(420,11806479192865420607517),(430,864757654882017344),(433,1139516820207960209),(435,1139544860908757149),(436,76169411027718040785748122),(443,1139544861982597307),(444,136353804664921),(445,1860035030454779926),(452,188030850195478),(455,14794739153262386675778),(460,139102516641946),(466,12027736546106405347334),(473,1040449725315760270),(475,62568515887658852229988495),(476,1020135437826175646525613670425),(477,16913121358),(485,15054083459546891345990),(490,864726315042070545),(497,9335079428127496331421),(498,16926990841650492131713038),(505,927826195768303754),(509,9150512907648506642489),(511,111611974123661),(512,1026934528051200142),(515,56523997470041351514079371),(516,864791189852258327),(517,1523837),(521,68915671611061580860604555),(540,76473524289234388137943247),(541,12618117929806504124441),(542,1026937277300465809),(551,1085492868750647441),(552,12986944724889504055321),(554,8892357580805170086086),(557,1139513521471742109),(560,1080925487582421023),(562,1522279351851835410),(570,133603548512320),(574,931043344219167655751412285492),(576,16617236399593237087901235419493253126),(584,26599578080273431238426646),(585,72846193360509895997751472),(586,134702255218834),(595,9335079440223466274955),(608,864776897475911711),(613,1139544311153000629),(615,86446313615642172389064735),(616,1134975280180633631),(618,136354476007638),(620,139104529899677),(629,123154966519841),(635,307039356319737415769300418588),(641,125359158263965),(646,6494042131302062342279),(647,23879015370789649801011222),(648,9187505493131415257245),(651,9150449853946866901047),(658,8412526041763293757582),(659,1026944420837302426),(665,1884387),(666,136355885244595),(667,15906513073),(669,842269349062525062),(672,16175112400),(675,626472922447491476327232839853),(678,1040445325121503367),(679,7748497288408465375296),(681,128106460790951),(686,927828389891940385),(687,963870385950048399),(689,13282160193960348811304),(690,8412728725739174199456),(692,1085494517078286505),(696,76171477306276165937881288),(697,76473561182723634733170895),(707,131957301805228),(711,13577348635934797389872),(714,106115422871725),(732,13724936101522781667380),(739,9335169527061367193780),(740,1117027414004367540),(741,109413622153383),(742,9150454358654328406176),(762,927839939864977546),(765,8966144564247706214545),(767,16912957464),(772,1008911873942495263),(774,37783396393906147640672288),(778,42041399443712358804527816650544890012),(783,139103590645948),(785,14351864145614343323654),(786,8486466158039661658246),(787,14499438098204019736582),(788,14315123789751604543522),(789,139102583742621),(790,14942159955973048975366),(791,9335174031211018813612),(792,15089887040847405711394),(793,3449143),(794,34155991687204313848217632),(795,3514655),(798,9150688557929915105434),(800,134706483388570),(801,3449113),(802,3514649),(803,3547417),(804,932341891634348167),(805,3383583),(808,2810177),(809,3547423),(810,9335169526511208628397),(811,14794739135668052885538),(812,14499591248083033849922),(813,3187015),(817,3350823),(818,279794095952418220234122723353),(820,3481903),(821,8412584595705744941216),(823,3186995),(825,2398324455051618361358),(826,86446092128651529427345434),(827,1400672816600907808),(828,31131869222130632009891854),(831,3547447),(832,932325396946477086),(837,3547457),(838,3219829),(839,93469629595694),(840,4464548965583463874585),(841,3318087),(842,14942313105852063088706),(845,113810125013131),(846,1116972981198831736),(848,1139544862318362829),(850,34156139369251542462447686),(852,34155069322960886986653713),(853,3514703),(856,3187027),(859,9150593972441799458873),(860,117659958239255),(862,3514711),(864,136355885252787),(865,80273610948714),(869,14508844000472858901004305),(870,4316799350066922192914),(872,11437274089914821189654),(874,3481959),(880,3579064710499651502097),(882,626472622171585122908642083016),(883,20106601897586841678289148997976522786),(884,87971601817742),(886,1026919683100868776),(887,14757953769650516557876),(890,846779546229653676),(893,842270998531358858),(898,282270278373146871828672757766),(899,3383631),(901,12987016787981636984849),(903,42041460300844690331590099581383467022),(904,1139544311555858619),(909,1080977169931051089),(913,8855473062466562695215),(915,16913268832),(921,80273610948632),(922,9187505493132019638479),(928,26297162157928485549760526),(930,98967590600728),(938,4464634531228745654297),(939,1117012018962530509),(953,34155069282443883503075345),(954,1139543211977146575),(960,72846193157825370428661928),(970,34156139369260888915304480),(971,120960373383315),(973,819735405792378934),(975,102264380407942),(977,864771402066083904),(979,255044967790932804961032200217),(980,963869287847886934),(982,1008886590141939808),(984,2515308503280075497716417898545186),(987,9187505493130878361745),(988,12987052816778589241376),(989,1135006073687965820),(990,515036255499018370953050669192),(991,12987016787981637378080),(994,626466575771405935862577504394),(995,1080987069696835665),(997,9334917296341887729697),(998,7637740263871517638790),(999,113808983597127),(1001,113804889874447),(1003,1116992769119412278),(1029,68915671633577930871070874),(1034,12617969311017995788313),(1053,12618009843414642122777),(1059,76472970738279093013717134),(1063,113813212414094),(1064,1139547611030102197),(1065,1139543211977072800),(1067,936862535235526801),(1068,123158187483167),(1086,788217906391629963),(1089,136352328237113),(1095,2064570),(1102,100949475365906288218857546),(1104,113813011112078),(1105,1135039612819472588),(1108,139104530301141),(1109,9150621011627119288416),(1110,9298028306845622304814),(1113,3449209),(1114,299615645461891771489036132384),(1117,1292599621294161976),(1118,3383599),(1119,26599578134303431016497166),(1122,36574286124865180886564896),(1124,12618036865563303231567),(1125,29319698112917294823981078),(1126,279803768576604364068803043350),(1127,3088695),(1129,136354475982937),(1130,1026940026280878283),(1131,8412692695292820635790),(1132,1139547609687875765),(1135,11142297321521979711530),(1136,1819518576525467666),(1137,136354474958935),(1138,11806425149669892284448),(1140,1121528814205788361),(1141,1094477525801844870),(1142,11437526296992653131814),(1146,139104596893867),(1147,995401079087431744),(1148,1026944424863858842),(1149,19647258394216945615552526),(1150,932341340871843994),(1152,3514721),(1153,2892097),(1155,3481935),(1157,29319845682366284873023505),(1160,138548264124550),(1161,1139544862251253964),(1162,1026944424931369167),(1164,1139531664957218976),(1165,139102114128026),(1168,1026944424327389391),(1169,3383607),(1171,1445722008624758840),(1172,11843201539279130247199),(1174,1292563332980850710),(1175,195611453197918226425913270294),(1176,16980418780),(1177,9335065930524431892640),(1178,3449175),(1179,1292580927314640918),(1180,26599578080272879938953242),(1181,3383639),(1182,9335147007962980720844),(1185,8412728728488221335697),(1187,869290946961080477),(1190,139103523545288),(1191,9150593984536427307062),(1192,1544788004408262688),(1193,14315123807345938333762),(1194,16980418748),(1195,869297544769192109),(1196,1139516821147631770),(1197,2892079),(1199,102815008735374),(1200,67706745750898610778406958),(1202,842269348257251467),(1203,932341340804694166),(1204,1085473625686343855),(1206,1089988771125354635),(1207,29319698112943136232964110),(1210,2941271),(1211,117655865213017),(1212,26599578080260235488075790),(1213,120960373612683),(1214,1134992875118403645),(1215,19647110820264355939139598),(1216,842269899086766219),(1217,14508844000472858901004302),(1221,3481969),(1222,136351656190009),(1223,136351858475181),(1225,8707908161061572706400),(1226,115462546604170),(1227,968376735967305887),(1229,1135044011469701289),(1232,102816753819802),(1235,1117016417008984224),(1236,2028404384168011861222355525255174),(1237,13872496542762679066649),(1238,102816283836477),(1239,1117015859333111863),(1246,936862532081139847),(1248,4464580488031405129753),(1249,837765749099577482),(1250,96720965453179301778620448),(1251,124526259304315772796862496),(1252,8486322025257252348046),(1253,136352327213111),(1254,102266796220470),(1255,120960373448863),(1256,1085492868750647503),(1257,13872496542762075086873),(1258,11843354666614263267366),(1259,11806461178466844147744),(1261,1121502422705234089),(1264,7084261359569871495198),(1265,1139536064144818376),(1266,113260436381843),(1267,626472622208469595058162983050),(1268,1117027414004408500),(1269,160950341060676716899353174038),(1270,19647258430258388293386262),(1274,103915594293390),(1275,96218677321870),(1277,788221204657979531),(1284,1085481323139809415),(1287,788222854663643278),(1290,282280555201983913344918634514),(1291,1008859098928046103),(1292,1013416029702013078),(1294,1085491220020134095),(1296,1139544860908855483),(1298,86867257516055),(1299,932336942758183047),(1300,950371132476932238),(1301,133605092835482),(1304,968388282987135177),(1305,1523827),(1306,74962293209726508034818248),(1307,1026944424662982860),(1308,1121521666642092236),(1309,125359426871496),(1310,13872496542762007986201),(1311,102815746965555),(1313,932356186829086879),(1314,1085491219147604166),(1315,1094477526070542490),(1316,869297544030929050),(1317,123709823721632),(1321,954875282531164297),(1322,963886330949066886),(1323,120960373604491),(1326,139104597319868),(1328,26599578134303431016529942),(1330,1090001416717254861),(1331,6973675491067398676618),(1333,1013430876196315281),(1334,120960373604556),(1335,16926990841650492131688462),(1336,123708816728209),(1337,36574286084320138514333728),(1338,103366643826847),(1340,29319698144468883111936022),(1342,3579060207452397232153),(1343,8929070911221921120426),(1345,95669055742095),(1346,123158188507169),(1348,133604220297363),(1349,29319698112943136233275424),(1350,1396214294534086678),(1351,16926990841650492131721238),(1355,1139516820946149533),(1356,102816485294234),(1358,1139540462862295197),(1359,123616539322239865447612450),(1360,106115422830749),(1361,1067478470241165512),(1362,596758433233301074223644999712),(1363,114363102478471),(1364,76473708765688919074701484),(1365,1085481872358973600),(1366,139103322112160),(1368,123709823778905),(1369,792729753027223687),(1370,10551929453568162258970),(1373,13208413754460270772294),(1374,61056435924611024069853206),(1375,9335174031209676808397),(1377,932356186829086859),(1378,8486322025257252274310),(1380,115462278439051),(1381,131957301805227),(1382,11437373169657520209951),(1383,100949106403997718168330257),(1386,9150598488137800417440),(1387,106115422896285),(1388,869297544366383261),(1389,806232304901111955),(1392,1139540462862344379),(1393,139102986346675),(1395,26599578134303431016529945),(1396,896312544523829383),(1398,1139544860908806301),(1399,12618009843415447429145),(1401,1990883),(1405,849303339624973870246088081440),(1406,968361891486376071),(1410,15906521293),(1413,103366643761311),(1415,14764630091),(1418,2676402519162269579412255576103265678586544158),(1420,72846045642424522569400353),(1422,132506990485680),(1423,26296202859679909463449626),(1424,103375628089503363965288518),(1429,1139516821147566234),(1430,1013430876330262673),(1431,9335156004714324574362),(1432,936862535235526815),(1434,869297544769175725),(1435,111612108570795),(1437,103366643826845),(1439,113810125070481),(1441,8486479672687237652682),(1442,123158188392481),(1443,74961702841851407526166688),(1445,76473708738656327737770163),(1446,36574286124867380446691360),(1447,123616834470152191827386402),(1448,1139516821147631786),(1449,10551929453568162258958),(1453,9298167906338033598497),(1455,851282596369686674),(1457,1094477525197996179),(1458,1094478076094881962),(1460,752189109372567687),(1462,932341891634348177),(1463,1932097572630626336),(1465,7637771781922016583734),(1466,869295894964723857),(1468,103366643761299),(1469,117659959222411),(1472,9298086833846011830353),(1473,711654512695975969),(1475,1103514961828012178),(1477,9150427318912206028920),(1478,98416425255046),(1479,837765749099683982),(1480,58034896418080613427060769),(1482,87971601719435),(1484,1085473625619234989),(1486,123155906691105),(1487,116009148244110),(1488,139101778206877),(1490,15680196381248863199246),(1492,8486511180284925698087),(1493,9335147001364501561498),(1494,1135039611141693582),(1495,68917073748281311054004381),(1496,1040445877024710791),(1502,12617969311018801094687),(1504,12987070831177165439005),(1506,26296202859679909463449614),(1507,827016490278240978391219650574),(1508,7600923336362504347663),(1511,8412584591307564245127),(1512,68915892971992665942253714),(1513,9298194954321929101383),(1515,846779546095444138),(1517,810742502202261534),(1518,864790096045736000),(1519,58035339234529919429312576),(1521,815247750492995727),(1522,1008911882129981473),(1523,111063292403859),(1524,8486466157489234174016),(1525,1094480267869478976),(1530,8892375604000980631728),(1532,36574175471427282584936465),(1534,102266125508763),(1536,968370137823658119),(1540,1139544862250991788),(1541,139104328556725),(1545,9003105606939358675099),(1546,788223404620783751),(1547,1026944424327389329),(1548,96768768532615),(1549,8892141388779454971934),(1550,16912728094),(1551,12987016787981905813536),(1552,102266997956777),(1554,139100771664029),(1555,1139516821147680944),(1557,12483543070),(1561,842274847291981996),(1562,16711401502),(1563,16241639454),(1564,86867928686625),(1565,9335174003719671251113),(1566,8892357587952868196564),(1567,9335137974922652352681),(1573,120960373448861),(1574,86871888371745),(1579,963883576465236046),(1584,9187347845151808798750),(1585,10551893420373096783894),(1586,824246703410618515),(1588,7084252339176946802713),(1589,9298276032309361516649),(1590,1085481323139948679),(1592,936862533691826311),(1593,1008911876761067551),(1595,1117019159009247337),(1598,1116991675178483832),(1599,103366643605651),(1600,16980418785),(1601,1139543211641364653),(1602,711635267551420446),(1605,1117010367546597430),(1609,131957301854380),(1611,95669055742099),(1612,1085495068646301872),(1613,8486430102296889712670),(1614,869298644481982494),(1615,1139513522210095258),(1616,133605092581515),(1617,98967590600810),(1619,1026919682631098536),(1620,8486430115490425069607),(1621,13825949774),(1622,102266662387880),(1623,9335061429120404799632),(1624,106114751733806),(1625,85771571437601),(1626,67706302984011444022009991),(1627,66527567487031),(1628,255032272593907155633241767950),(1629,255032272593907155633241767953),(1630,9150620988537844391975),(1632,12322780866295170981919),(1633,11437373169657520111647),(1636,720663361889624199),(1637,11806425149670160719904),(1638,16926990787607296603275286),(1641,2398328957001978265617),(1642,869298093920878737),(1643,279794095952431733781381193750),(1645,792729753027199111),(1646,1013416029702013070),(1648,1982693),(1649,1089988771460898955),(1652,117659959279639),(1656,133605428256915),(1657,788217906391629969),(1658,932341891634380939),(1660,87421711687819),(1662,34155991687204313848086545),(1663,106115422740637),(1664,8412647653796840947847),(1668,1035951623716331725),(1670,14362820694),(1672,9297870667660967288857),(1673,1139547611231649980),(1675,1085495067438227601),(1678,122406174417886809864421391),(1679,1139544311153205436),(1680,1085491220019675281),(1691,9150404801458388541468),(1693,76471457956619870029299846),(1694,932341341543014539),(1696,1982589),(1697,842268248410013742),(1698,15237406969485557424159),(1699,932341341542989959),(1701,26296534923593984359268377),(1704,450657930079738895810215215118),(1708,289712426013869455805281026054),(1709,16242032718),(1711,130305953980587),(1713,1008911880251736097),(1714,72846193301955953277927593),(1715,123314123386407213708361757),(1716,10588994084000590200861),(1717,4316911943906366947368),(1718,960671696029296936800586317853),(1720,1085481323140030609),(1721,282270278483854357868694290438),(1724,16913399920),(1725,113643491624268673533354039),(1726,1094478076094881946),(1728,810742502202245148),(1729,76472970675220451356410024),(1730,1396214294466838550),(1731,93698687838172068329078806),(1732,139102315061402),(1734,16242229350),(1737,1139543762806513837),(1738,2064626),(1739,869262905857409130),(1740,139101174472872),(1741,16644522104),(1743,1139544862251032757),(1745,995407130697097386),(1747,12483739702),(1748,1008893188419747873),(1749,9335147007960497430700),(1750,1139544312495177909),(1751,869297544030847121),(1752,1139543209829400749),(1754,15436562534),(1755,8855473044873370263623),(1756,16107651184),(1758,299615645461932316529529192465),(1760,12886425664),(1761,869297544030838929),(1764,10551749296938616537105),(1765,2064408),(1767,16913006656),(1771,16308977784),(1772,111225640025575111036100625),(1773,1523736),(1774,1982488),(1775,824246703410520199),(1778,97318457401482),(1779,9150454359204419666040),(1780,1067478468093370536),(1781,1134975283939188823),(1784,1135043453861437527),(1785,15033172027),(1786,15033909344),(1788,1035945570160394329),(1790,9298167937122211668057),(1791,8264843959342521901081),(1793,133605428486346),(1795,9664159760),(1796,1116958680500396061),(1797,9335147001365910921423),(1798,72846193301955953479254185),(1799,8892357570357997478059),(1800,133049027928153),(1801,8154411254464099434638),(1802,103366643679391),(1805,7896026206101379858571),(1807,69520134529876093897367686),(1809,86868532928545),(1810,85769021038625),(1811,105563720744993),(1812,9298023790048297885727),(1813,123158188081185),(1815,648554082684100624),(1816,79169199546399),(1817,1013428676904624273),(1818,9187505493131415527581),(1820,8855364983771751915550),(1821,11807033199941621514272),(1822,73450656103665879947215002),(1823,8965959888621007880326),(1825,1085463728806281351),(1826,5866771760855215292440),(1827,8855473083357954695207),(1828,837722860897443871),(1833,96768432914478),(1835,12618036865013211848726),(1836,4340945741489597362302450498011150),(1837,4665484102188652763256395961466894),(1839,255039526444008785631066185750),(1840,75264044855604722401665196),(1842,10551893412126692392977),(1845,936862535235281035),(1852,114363101986887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546779 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea445088d70149 0x1b0a052c94d0732 0x29445083eb18fe 0x3c01182c70142) (w 0x18046ca8ce1129a 0x10a050c03b003a 0x30dc4448053068a 0x20404884550e4a)) (q (w 0x1ebc4378ce107d6 0x3c01183991062 0x1d9c27e8865034a 0x2840338d950a12) (w 0x180406f87ed03ea 0x279c19c4043803a 0x17746c680430ba6 0x8c1cc82c70476))) (q (q (w 0x33844a683a9001e 0x19cc6ee40439b2a 0x26c19b8c37055e 0x1fb400782c70086) (w 0x8c00e860101be 0x1d22021c0a100ce 0xcdc61b82af0ce6 0x180400782c70136)) (q (w 0x1d22029c067003a 0x17446c681f50cca 0xae458e85c71112 0x8a46f282370496) (w 0x25340078339066e 0x13f443281a519c2 0x8ec6ca85090ece 0xb1c67186c300a6)))) (q (q (q (w 0x8c01d80a10086 0x7430080df0fda 0xcdc2fa86c28087 0x10c05a8053822a) (w 0x3c06f80230076 0x286163801d0c02 0xb1c0078023066d 0x2404708851e814b)) (q (w 0x69427788ed0cfa 0x14243b384fd10ca 0x17746c681f5055e 0x1b0c282822712da) (w 0x8ec05080a51b2a 0x8c01d804300a6 0x37c3f682c7001e 0x25b407d801d0c02))) (q (q (w 0x14c05086c3044e 0x3654282803b0086 0x3c00e8601058e 0x7e201dc02301be) (w 0xec273833701c2 0x3c1638d950046 0xacc273402381be 0x185465a403b866e)) (q (w 0x17244f48e430912 0x1b0c11b89db1552 0x50c09c81470666 0x92c6f4803b028a) (w 0x28845708a7f043a 0x356c21780748077 0x1b0c53281c70e4a 0x9d414c8185186e))))) (q (q (q (q (w 0x50c0a3888903c2 0x309c1bf811d028a 0xb9c19b86f512d2 0x15ec01d81e905c2) (w 0x33846ca8ae11442 0x8c40f80df001e 0xee163801d0c02 0xc0405383d30959)) (q (w 0xa6c2d08c191b2e 0x35040f0858b12d2 0x1094011881f001e 0x193449a88b305a6) (w 0x192c362851f095e 0x253426e804902da 0x5140a386c30a0a 0x63408e8ce101be))) (q (q (w 0x1d9c1638143186e 0x13f443284ef0a12 0x743008d950076 0xa64423871a8087) (w 0x10c071829b04ca 0x207c0078b510dea 0x12416984df0046 0x6342778ce101be)) (q (w 0x21941638143186e 0xec284876709fa 0x47400e86011b2a 0x2a9c2168d5a8087) (w 0x367c61382ab0e4a 0x10940218b8705b6 0x1b0c024818d05a6 0x50c0a384df186e)))) (q (q (q (w 0x37c163811d028a 0x21942778023103e 0xec284876709fa 0x7a400e86011b2a) (w 0x237c4ad852080a7 0x17746ad8d8d085a 0x8ec11b8a83094e 0xb740768725040a)) (q (w 0x40413a82ab030a 0x8a415c8c2706fe 0x14c59583371342 0x37c3f6800f03d2) (w 0x13bc1638023103e 0x1404670894d0a0a 0x365401d84fd10ca 0x3592029c01d0c02))) (q (q (w 0x1d60f08de91c1e 0x8dc6f285f31669 0xddc2e388e9008e 0x2c5f383ed00ea) (w 0x25342828337058a 0x29fc6ca803b0a02 0x3c0298ce101be 0x743008023103e)) (q (w 0x1144214047858e 0xb4c444842b038a 0x1b0c02180491b26 0x50c0a38333186e) (w 0x614023811d028a 0x21940298a7f043a 0x253428084fd0a12 0x8c40f803b09de)))))) (q (q (q (q (q (w 0xb1c6708d9501be 0x3e007801d0c02 0x7642a89770939 0x49a011c5db001d) (w 0x37a201dc18b00f6 0x2c543c140438a86 0x11e1bd8682808b 0x343425b8df30635)) (q (w 0x1fe400140498bca 0x12c00a814d0f3a 0x30408d81190652 0x194c323837102e2) (w 0x298424e86bf0d16 0x3a029c0f70322 0xd7c6d640758bb2 0x276735809c8143))) (q (q (w 0x75a052ce070e29 0x3c2de8469098e 0x380c4d340a7911e 0x3c05388d50736) (w 0x13f4498852d1496 0x2afc51c40a7911e 0x13f42968931014e 0x3a053c88f001e)) (q (w 0x17640eb40b98b9e 0x223c00785bd08d2 0x2940d48dda81bf 0x223c4988913089e) (w 0x16b453640e38806 0x100c1cd800f0882 0x37040d58dda81ef 0x223c0c2891901f7)))) (q (q (q (w 0x45622e8d448203 0x38c07b81010b0d 0x223c4988df50806 0x10f422e8a6c81c7) (w 0xd946ed8cb30eaa 0x176400b80fb111e 0x24c46fa8da7001e 0x223c30b85b70c3a)) (q (w 0x11743aa8dda81ef 0xfe470184e3002e 0x38c30b85b701ee 0x366c6d3888f001e) (w 0x29c01180b901be 0x18143b340e3830a 0x67c6ed40f78eb6 0x3dc28480e281f7))) (q (q (w 0x29c6fa888f01f6 0xb9c2e640e3830a 0xd9454b861b1a26 0x6ac0c98dc11856) (w 0x3ec07b85091bb6 0x3ee4478185001e 0x38c07d8aad1be9 0x38e0c28023111e)) (q (w 0x8da07dc35b1675 0xcf438f807d0112 0x205c0a181a102fe 0x6141a883591ac6) (w 0xd8c37a41018ec6 0x38546d48d6319aa 0x61455680fb0202 0x74c47e89e48203))))) (q (q (q (q (w 0x5fc02b802d1506 0x358c0a1833d02fa 0x47e0c2835106b2 0x358c66a87c50701) (w 0xcdc0a381431b52 0x47c094c955030a 0x38c080851901f6 0x24c408b8e268203)) (q (w 0x6141a8811f09fa 0x16f4551411781f6 0x13f45258a5d0c3a 0x3ec08b89550252) (w 0x38c0808185001e 0x1bd466a82628203 0xcd412281390286 0x45e0c28381066e))) (q (q (w 0x22b414985fd1945 0x50c679411f84ae 0x66c60e87250253 0x6143b38749030e) (w 0x4a43964135869e 0x1dbc3a8819b1a22 0xd3c0c281350bfa 0x50c5ca86fa8253)) (q (w 0x66c688872d026b 0xd3c0c2876f0ea2 0x307409a87248293 0x1d9c3a481870336) (w 0x4040c281490bfa 0x40409480e3069e 0x45e071811701c6 0x1d42094c19f0e91)))) (q (q (q (w 0x27940ee4135833a 0x2a0c04d8057005a 0x30720a4c6e902fa 0xcf43dd814909a2) (w 0x1dbc09c835306ae 0x38c0c28827026a 0x31ca09ac1170202 0x328c0a48c1d0a4e)) (q (w 0x4e41a98357067a 0x21c408080e3030a 0x389408b81350bfa 0x45c09a85fd103e) (w 0x209c0cc886c826b 0x24f20a4cc730bfa 0x25ec52b414d872e 0x55617c8e2682a3))) (q (q (w 0x242a0acc5411469 0x14e4147415d832e 0x5ce0f48c3282cf 0x2720c3c24d0a8d) (w 0x4fc209409d800a 0x62e1c98316827f 0x4fa085c19d0215 0xe5c0c5413f811e)) (q (w 0x38c09a83368317 0x38a42fe84c0831b 0x29d460e818d0272 0x38c0808117026a) (w 0x4062ec801681c7 0x38c011800f156a 0x158c46683a4822f 0x34417b854903ee))))))) (q (q (q (q (q (q (w 0x1b74359865b08ca 0x1a541c789530cc6 0x147c27984771ace 0xc3c3a841358782) (w 0x11740eb85b70bd6 0x3c44d8df1093a 0x45c32689351166 0x2e424c8105023a)) (q (w 0x12746b585ea831b 0x28f42db81d6832f 0x3c00e874908ba 0x32dc082888d0932) (w 0x6342fe80b9111a 0x45c32688b3126a 0x18f40eb4117823a 0x666447800f031b))) (q (q (w 0x1c120d0c43b0ea1 0x46c56682cf002a 0x12c082830f0eaa 0x17ac00f8d588353) (w 0x71e0258cc3159a 0x2d4c6f581a90ea1 0x194c323867f156a 0x66422e81a10d7e)) (q (w 0x38c00785a51136 0x45c24c888f064a 0x66641c80230192 0x192c001804b16a5) (w 0xdc44f68683019a 0x1ec11d41a1820a 0x3c2e781988353 0x127422e84ec8333)))) (q (q (q (w 0x22320f0c64d126a 0x21fc0f085d112ee 0x12640b8812703ea 0x100442141e1820a) (w 0x15c02f81e100f6 0x38c19e86fb0452 0x8c0648117111e 0x95c0cc85fd10e2)) (q (w 0xc242e7888c80af 0x5c4325868306e2 0x192c55a41e1801e 0xd244f686830e0a) (w 0xd4c44687670612 0x3c2d282c90b9e 0x17f44188105064a 0x41c0d041e5867e))) (q (q (w 0x1ac41887af064a 0x38c082833f03c2 0x8c0648117066e 0x41e0cc85fd111e) (w 0xa2c446899b1af1 0xdc41b9830904ea 0x41c55a864b0d06 0x7941b48ca70296)) (q (w 0x784035806910e2 0xcfc19e8247103e 0x4144478117066e 0x17f407180230192) (w 0x175c00740698332 0x41e32085b480d7 0x2444042829519b5 0x8cc007810708e2))))) (q (q (q (q (w 0x35a20d0c88f067a 0x4844468ab50612 0xd4c0f285cf0ece 0x244400981a11946) (w 0x1ac299810708e2 0x3c40f80690e4a 0x91c0cc85fd01c6 0x45c19e8233066e)) (q (w 0x8ec44780230192 0x47c559406980ae 0xe8403787408343 0x79604c8cda83c3) (w 0x210c0f081a10e49 0x1174238891103ca 0x3c299887f020e 0x21c4653823301c6))) (q (q (w 0xd2c08f81990bfa 0x45c19e8337048e 0x8ec44780230192 0x3c2eb806900ae) (w 0x15e011800f0202 0x3c4cb8ca10df5 0x15c60e8143067a 0x11c1b84069911e)) (q (w 0x1d4407c8827060e 0x11c25e889a808f 0x194400e40478ea2 0x207c44680f906e2) (w 0x272c02385fd0e92 0xb44f28910803b 0x33740dc8a190136 0x75a023c88f0286)))) (q (q (q (w 0x29d400789cf01ca 0x1a402b8c1d111e 0x11c00e41178172 0x50c06480e30df6) (w 0x15c60e8a75067e 0x8c0348017111e 0x11e08b845d0172 0x8c02382330275)) (q (w 0x50c19e8a75048e 0x1a44478057183a 0x22342fe889a808f 0x60c0788abc8333) (w 0x38c37d8a8300be 0x50c19e8a75048e 0x12dc4478057183a 0x1a400b80b90332))) (q (q (w 0x11e02387270046 0x2541a5811f0a19 0x11c1198911003a 0x2e408b845d08e2) (w 0xcfc1238069002e 0x30740a18a75067a 0x3c44780c900ae 0x11d200ec0e30046)) (q (w 0xa5c2f688210ab6 0x1bdc1b88bdf104a 0x127435f893b0d16 0x185c29b852a808f) (w 0x11c25788d309fa 0x1264071800f04e2 0x220c19f833d193e 0x7419b83510046)))))) (q (q (q (q (q (w 0x3c32081d708ba 0x60c01980f10932 0x1264089800f0b9e 0x139a023c1830046) (w 0x11c06d81d70c26 0x3c2e784990306 0x74a023c01d066e 0x26c04a899508e2)) (q (w 0xcf4119800f008e 0x120c061815a808f 0x274c08c82f3059e 0x191c25e80f9061e) (w 0x24ec37b86bf0cfe 0x11e0a1804680af 0x29d419e83590275 0x7401180470286))) (q (q (w 0x12dc55e40478932 0x2382034c82511ee 0xc1432b41178d2a 0x200415a868b0ce2) (w 0xd141a383410e02 0x16dc07b8a3d14e6 0x75c0e580d1025e 0x117417a82f309ce)) (q (w 0x250c24e8923014a 0x13f44988afb01e6 0x74071800f0b4a 0x369c6ed830701f2) (w 0xde406f8d9b0046 0x37e24c80470172 0x139c085812f01ed 0x1174277868b0c8e)))) (q (q (q (w 0x28f43aa8b4d0e02 0xbca085c30701f2 0x1a2c33f8371064e 0x117424e86bf00ae) (w 0x37d408585b703ae 0x2e46cd837901be 0x16946ed80f9060e 0x7430380e3001e)) (q (w 0x8c0238da70932 0x21bc302880081bf 0x47e30287f88217 0x3e46ed413b9062) (w 0x60e57d849c82b7 0x11fc1e280c3022d 0x1d542f6811905e6 0xfd405c8d9b061e))) (q (q (w 0x1b1437b851f0a46 0x1afc49d86470cfe 0x4ec08580e315de 0x8c0238da701f2) (w 0x30c50a41178972 0x464179883b0786 0x191c33f893b0236 0xfd423b87010dee)) (q (w 0x16dc4628b4d0bd6 0x16946cd81d7061e 0x42c24c80e3001e 0x8c6d380f90276) (w 0x173c061c45d0972 0x11c00781170343 0x2ab208bc0471bb6 0x37d40dc80a7814e))))) (q (q (q (q (w 0x11c06f8dc1022e 0x29c00e4047803a 0x24ec0d08bbc814f 0x3c25c85230d8a) (w 0x30ac0118da701c6 0x37d42128ddb008e 0x36f46dc40df814e 0x9d415282a7014a)) (q (w 0x45e1bf83831b32 0x7d40d0c55b1381 0x8ec6ed8db903df 0x175c6da8c211556) (w 0x7e600785cf1b36 0x32b412083630149 0x45c6dc8c0b0ab6 0x175c6da85cf1b36))) (q (q (w 0x36641c08275001e 0x8ec65d80a483fb 0x9d40fe829b0556 0x45c0fc8d990702) (w 0x173c6da8d9b096e 0x45e082800f0bae 0x15c195867f1599 0x30c5de8ae70d7e)) (q (w 0x181c071800f0b4a 0x30ac0118da7003a 0x7e618785e5008e 0x29c6fa80df022d) (w 0x38c0118da71856 0x367a053c047003a 0x87437a85bf0536 0x2d444aa8381048a)))) (q (q (q (w 0x7400780a706a2 0x28845798c12814f 0x2d3206fc351066e 0x44401c4117896e) (w 0x7f66af84e28073 0x24842c387570a55 0x2db409881c517ea 0x86411281fd03ca)) (q (w 0x10c37a8293184e 0x29c0238ae10496 0x16fc1a8895516a2 0x37c2d685bd0b76) (w 0x10e007801d0932 0x7f60a984fd0389 0x51434e8b4d12c1 0x7f404281c111c6))) (q (q (w 0x309c180821904e2 0x1bd465382570526 0x16c4aa804701c6 0x16ec2df85b716a2) (w 0x29c277800f01be 0x741a883370086 0x78c19189568087 0x37c2df85bb0086)) (q (w 0x10e00e8023001e 0x24ec5de80c31bb5 0x366c25b851f0d8a 0x13bc27e8df50172) (w 0x11c615801d01c6 0x21601180431b4e 0x12dc01181f91b4d 0x376c02180b91b36)))))))) (q (q (q (q (q (q (q (w 0x16dc05b40c38086 0x38c00781d7099e 0xc3c0238c2b0932 0x21405c8d9b1bb6) (w 0x21601180431b4e 0x298424e812300ad 0xde407b808508ba 0x30c6fa81bf1bb6)) (q (w 0x30ac08280b91b36 0x8c05380431b4e 0x181c071800f0b4a 0x10e0238499003a) (w 0x11746ed84bd00a5 0x369c18480471856 0x14e0218dc10046 0x2162f2849906f1))) (q (q (w 0x840e582cd1351 0x8fc10580cf0096 0xbd41798bbd093e 0x24ec1ba8ab516a6) (w 0x1bdc34586530cfe 0x21453985eb0e02 0xc2402981d70b6e 0x1264071800f0bca)) (q (w 0x10c6e0813b0216 0x369c0238c2b020a 0x14e0078dd70046 0x9540fa803b1091) (w 0xee11488850476 0x1d043958067141d 0x2122042c3a103c2 0x74c0fd80851a02)))) (q (q (q (w 0xd6463e803b0466 0x136c19b8c9f067a 0x117424c80e309ba 0x414021882510f2) (w 0x8c3f980470f22 0x1db42eb888508e2 0x14c007801d09b2 0x1a8414b8e0c814f)) (q (w 0x74413740b78ae6 0x21403381fb042e 0x126405b884900c2 0x11a4238887908ba) (w 0xd5463e8885001e 0x1d3a030c61b06b2 0xec19e811d05da 0x186c19f835900c2))) (q (q (w 0x175c26c876d014e 0x14c24c801d01c6 0x1e440828043104a 0x2e401187f3008e) (w 0xee00785ad001e 0x2984345811d1389 0x1865de81050d7e 0x21ac20d842505a5)) (q (w 0x253427e84df075a 0x21608e887909de 0x248443588d31195 0x29e3c88879084a) (w 0x1cac65e827d1305 0x19c04c80870476 0xe6c1d680a70842 0x21e404284e307ce))))) (q (q (q (q (w 0x21608e88250f22 0x21e58e829d1bc9 0x307c0ae88930e56 0x183c27e833510d6) (w 0xe4453684ef0c26 0x742e7884901c6 0x305463e40a7801e 0x8ec39583590662)) (q (w 0x2c1403d806f0c3a 0x29c1cd894d0e1e 0x1b1404288490742 0x51455a869d0c96) (w 0x1904442811d028e 0x4142df85bd0bae 0x21e43c887f303ae 0x8c007803b0b9e))) (q (q (w 0x11c24c801d01c6 0x2faa01dc0530086 0x1ec2878bc71996 0x2f72042c5d7081a) (w 0xbac13a829506e6 0xd6437280850476 0x18741ef83f9067e 0x175c2828b0513c6)) (q (w 0x192c341864f120e 0x1c5a053c11d02da 0x9d41b988210d52 0x29c042823b05d6) (w 0x193c32589070d06 0xcfc1ef811d02da 0x1b942828b050c3a 0x2162eb89e307f2)))) (q (q (q (w 0x1c4c3878c150351 0x99c3cd86a90742 0x21408287ef0fd6 0xfe41ac83310dca) (w 0x2c144f1861d07be 0x175c2f2839b0a0a 0x2160a28147023a 0x1b8410a80870e25)) (q (w 0x17943f5894f0fca 0x156c4c940878722 0xdd42f482750ab2 0x13c40b88630d6e) (w 0x192c45986830d8a 0xcd40438ab50c9a 0x13bc309860f09fa 0x8c042839114da))) (q (q (w 0x16dc206804301c6 0x742de85bf0a8a 0x19040a3811d0bae 0xec2f2849903ae) (w 0x1e0a042c053001e 0x21e27784fd022e 0xcfc5398ab10089 0xf7c1fc861d0dca)) (q (w 0x29b42718391160a 0x1ddc3bd8309010e 0x38c01185d7010a 0x16dc2068043008e) (w 0x12640eb85bd0a8a 0x3c00e803b0bca 0x2164f08776808b 0xdc41e482cd02cd)))))) (q (q (q (q (q (w 0x22cc34185e90bd6 0x192c0e5827704fe 0x24bc4bf8bc50c9a 0x21e082807b18c6) (w 0x1a63ee810500d1 0xdc4053c903009d 0x395a05bc77b0f06 0x13c3f28863020a)) (q (w 0x1a0c344893b1202 0x30c1b880688187 0x26b427785e5016e 0x38c011800f0bae) (w 0x14c02180470c0e 0x13f426e845d0076 0x220c02284db003a 0xec2f280430046))) (q (q (w 0x14f416b86e680d3 0x25fc0438371047e 0x24bc0f981cb00f6 0x414631864b0d06) (w 0x2de0e38b52810f 0x24ec329867f0dee 0xd7424e8a610d7e 0xc9400785a51022)) (q (w 0xe840fb40c3820a 0x76466184a10cc2 0x1c14491893b0c5a 0x27b434181cf019a) (w 0x47419b833f06e2 0x2d4c55a804b00f2 0x1e6082832518c6 0x1a3432c853908f9)))) (q (q (q (w 0xfbc04381f70cbe 0xcfc166861f0736 0xdc401383a10416 0x330c56684a106ea) (w 0x22cc31989350d06 0x181c03c864d0c96 0x18425d84b3020a 0x30c03084bd0e7a)) (q (w 0x10c00e80e30b4a 0x11a422e803b00a6 0x9e034800f008a 0x17943eb8afb0935) (w 0xe842eb87ea810f 0x8c01387dd010e 0xec021801d01c6 0x1a4007804508ba))) (q (q (w 0x38c35c8182804f 0x117401d8499003a 0x8c3ee8069008a 0x179401187d70086) (w 0x16b448940878076 0x1a4022801d001e 0x218a061c0270722 0x1e2066c3a10bae)) (q (w 0x20b425086bf0ca6 0x30c61e8817019a 0x14c02180e30b4a 0x3c022846908ba) (w 0x414013839500d2 0xec25b84af010e 0x71c0308810804f 0x194c33f86f716a6))))) (q (q (q (q (w 0x2ef453086bf1276 0x16940438105004e 0xc9402180e3001e 0x11422e803b00a6) (w 0x11745128182804f 0x9c3bb8c850ef6 0x11c00e80e30046 0x1a4022803b0086)) (q (w 0x179402180231106 0x10e429540278076 0x15c39d4045943a 0x1862578607177a) (w 0x75c2de81c31265 0x3ec022806108ba 0x38c00785a509fa 0xc940238499003a))) (q (q (w 0x1f7401d85e500a6 0x9c409881b0046 0xc3409a40618086 0x18cc36285eb0bce) (w 0x4c326864b1166 0x4743d18ab51272 0x139c0a885b70eba 0x169422e81d71896)) (q (w 0x20442f2849901c6 0x8c3ee81051032 0x14c678803b096e 0x2eaa034c00f0086) (w 0x20843d18a091236 0x2d4c38583eb00ce 0x47432986c509d2 0x2ef453086bf1276)))) (q (q (q (w 0x38c0078cf100d2 0x41440d8053003a 0x9c40980230fba 0x18440b84b70e2e) (w 0x63203cc03b0086 0x2ad45de811d08ba 0x1b3c36286531276 0x12dc03c84ef009e)) (q (w 0x38c0078061102e 0xec2f280530932 0x18602180230fba 0x2d4c24f80671cf1) (w 0x1b3c36286531276 0x23dc027843d096e 0x181c07184ef0a02 0x41440d803b003a))) (q (q (w 0x9c40980230fba 0x22ea03cc0610086 0x11455a8883095e 0x139c40b85b7023a) (w 0x3c22e806903ae 0x179424c801d01c6 0x206c01187dd0076 0x1e402180271026)) (q (w 0x21e1d6842080d3 0xfac22180670f46 0x246c2748bab16a6 0x298435f811d0ca6) (w 0x206c00e80e3177a 0x18401187dd020a 0x204c029807919e2 0x1a40078043004e))))))) (q (q (q (q (q (q (w 0x12dc022881680c3 0x204c03c8061095e 0x10c00e800f1036 0x22aa030c0270076) (w 0x1c7c14586350bae 0xc640438425087a 0x3c5a980671412 0x12dc02186b701c6)) (q (w 0xec2f28023129e 0x192c4e340698932 0x11a41f587ad00d2 0x246c27384e91756) (w 0x14c678806101c6 0x7425780450d6e 0x8c25b8043001e 0xe92034c03b0bca))) (q (q (w 0x34425040798a92 0x11f415a807980f2 0x18a434986f30cde 0xd1c10581db0c62) (w 0x1a0c1b88375059a 0x192c00988b3126a 0x33343d687630c9a 0x51c09c8ab5163e)) (q (w 0x1adc0828069023a 0x11442f87ab129e 0x181c07185a50046 0xc940218499003a) (w 0x12bc03080270bca 0x33c401d84bb096e 0x24c439f800f00a6 0x9c01d801d097a)))) (q (q (q (w 0x16f423481d68027 0x179424c801d001e 0x47433a40698076 0x1ae424e40c389ce) (w 0x2bec06980c308ba 0x8c00988830932 0x10c023801d01c6 0x4e030803b0bca)) (q (w 0x3c26d84df0319 0x12642f2801300a6 0xd146b640c38076 0x48418986230506) (w 0x5bc389810301fa 0x2a240338b7302e2 0x1f9c3cc87df1142 0x1b3c34586530186))) (q (q (w 0x1f943ac894d009e 0x8c00787e90fc2 0x9c01d805301c6 0x142427e84ef00c2) (w 0x2da061c01d0026 0x1afc41686530cfe 0x136c5de8a61157a 0x16dc0eb845d09ba)) (q (w 0x38c00785a50bd6 0x179402983250932 0x41400e801309fa 0xec03080c30612) (w 0x12c0108d72816f 0x2ad45668389093e 0x19fc49d837116a6 0x1c0437b868b0ca6))))) (q (q (q (q (w 0x38c00785a5016e 0x41402983250932 0xec03080c30612 0x12c00f87048043) (w 0x2ad46618acd068a 0x194c33f837116a6 0x2cbc0eb401f8d16 0x19c08e88a109b6)) (q (w 0x38c0078b53156a 0x30c2f280530932 0x8425b8861129a 0x4c00e84fd0076) (w 0xad40008078816f 0x1a4c379866f08fa 0xd1c0ed86310c52 0xdc41ba820b059a))) (q (q (w 0x18cc3418cc3159a 0xc24082864d0c96 0x7c35f8701016e 0x217c41687ab0ec6) (w 0x169401084b70976 0xc9430380e3001e 0x142427e802700a6 0x30c184801d0026)) (q (w 0x1b3a000c03b00c2 0x20f43af804f003e 0x30c18480011052 0x4c27784fd0a12) (w 0x38c00785a500c2 0xec0298325003a 0x27541b84001804e 0x941a282cf0a92)))) (q (q (q (w 0x1bc422e8b210b72 0x13dc0eb865b0d62 0xf142db89530d2a 0x17b42f583f508fe) (w 0x1b3c380804f0a46 0x38c00785a50d7e 0x179424c801d0c0e 0x1df43bd8777004e)) (q (w 0x10c00080850f0a 0xec25b8023008e 0x1abc18284368027 0x359c32c8b4f0c62) (w 0x1b9200fc4f107ea 0xef4219878d0bae 0x13c2918425003e 0x1df43b887870bca))) (q (q (w 0x23b200fc4b70f0a 0x9407f85490d9a 0xf2c22e83c1093a 0x16dc31881d70d3e) (w 0x22cc2f685eb0426 0x7c36286c71276 0x126400e800f068a 0x1a42f28053064a)) (q (w 0x9c3c287710eee 0xdd411f867f096e 0x1dec009868b06e2 0x10c01d8001010a) (w 0x4e0718023008e 0x70c1e8868111ad 0x175c3c38d090736 0x1144908cf1155a)))))) (q (q (q (q (q (w 0x1d4c009878309fa 0x43c3877f01f6 0x74007802700d2 0x14c02180470932) (w 0x3c01181010003 0x760df852c8027 0x7e0a181b911f1 0x360a010c35f0995)) (q (w 0x1d0a012c35112aa 0x1e42013cc4d1bfe 0x145c3ed403b810a 0x208418488928087) (w 0xc3c5fc40478fde 0x167c110859a80a7 0x1a62df836680c3 0x27b203cc2970f01))) (q (q (w 0xedc13940858612 0xc2449180f2816f 0x4f43d140c391da 0x17f441340cd8282) (w 0x3460a18dc0819f 0x28a2069c469001d 0x38e04d841f18e2 0x14dc26d8a9d0391)) (q (w 0x270c4138a430162 0x289c2fe80351832 0x1e8c071881f12ce 0x270a079c09b173e) (w 0x50c01bc4e1006e 0x26c5cf87a301e6 0x7242fe854e81e7 0x270c05889cf122a)))) (q (q (q (w 0x289c6388c19103e 0x26c40d896711fa 0xcc4e140b181a2 0x259c06c80128067) (w 0x2c605880cd0f46 0x11142448913019d 0x136c40f80f31242 0x259c01a8a43109e)) (q (w 0x2e7c3d180e31036 0x2c2067c0b10136 0x50c0668141006e 0xfac20040378136) (w 0x26c40d8037019e 0x3340a08032806f 0xdc0bf81810286 0x3e43a340338136))) (q (q (w 0x2c66db8844806f 0x1fd2066c1fb0475 0xdc3f540cf939a 0x204a01bc8c9093a) (w 0x2022068c8210856 0x163c42440d98856 0x38e2c8842b1082 0x149a079c3510f95)) (q (w 0x114c3db40fd8272 0xaec00740ff8a22 0x305c22b818a8203 0x29c42b28a37088e) (w 0x48664582d88207 0x207c3f689d71119 0xa9452980ba826b 0x54615780128177))))) (q (q (q (q (w 0x17320aec4bd0771 0x4a0b3c22306ca 0x1574409416f8666 0xce415d821c8307) (w 0xaec009418b866e 0x145468f418d801e 0x1d0c0d2873a8353 0x6743b141b98e5e)) (q (w 0x1f9458f8782838f 0x1bc5d2864e839f 0x12020e8ce65085a 0xd2c6be41d9878e) (w 0x7861a58b6483b7 0x7de71883d50e2d 0x7e60978cc90dd1 0x1e420fdcde50f79))) (q (q (w 0x26f20fec74f0322 0x11b400741ff805a 0x79c0f58cac8403 0x22a44e880608407) (w 0x27dc11d406183ce 0x826480804e840b 0x387a101c1ed0405 0x2392105c0050126)) (q (w 0x1f40bd40ab8156 0x2d7c16f412b8256 0x6bc095417b8586 0x1d0c4e0886a8257) (w 0x24c34e420d8fca 0x40e0de81028423 0xf920fec1fd1049 0x127a109c30f055e)))) (q (q (q (w 0xbd210ac3a1096e 0x12f440a4221861e 0x9c42a98420844f 0x1f3c291422d8b42) (w 0x192c49a86c5093e 0x16040ac42318c9a 0x13f427441598722 0x8f63198d84846b)) (q (w 0x14b211fca3f05ed 0x9060c28e270a26 0x91e2f4836d0b25 0x33e457e81090e65) (w 0x4ae5bd812a8213 0x9266ef8c651c89 0x30e41b58b3f0371 0x1cca125c4eb0e86))) (q (q (w 0x4ac0fc824b07e6 0x6140be84eb0492 0x6e43a18c39025e 0x30e40dc810906d6) (w 0x1d0c0c2836b09d6 0x25447589588213 0x5bc5eb412b82ea 0x16bc604416f86a2)) (q (w 0xe8472d417586a2 0x1f5c0ba856912f2 0x35444aa8e6107ca 0x6142ec8017055e) (w 0xd441be83010702 0x175c64d41758446 0xbcc33e86bd093e 0x5d43c88777097a))))))))) (q (q (q (q (q (q (q (q (w 0x19240188e591aa2 0x256471e82af11d6 0xc04033826902de 0x2f5c1198381030a) (w 0x25542ca8e61002e 0x88c674835106fa 0x16fc06f40318bb2 0x202c10c8333004a)) (q (w 0xc20b7c35112aa 0x8cc0b782710256 0xe041be859517ae 0x36ac012403186a2) (w 0xc414d8293051a 0xd44604403186a2 0xc6018800e8257 0x23d412285bb01d5))) (q (q (w 0x17320b7c3510446 0x88c1bf8381030e 0x3aa0bac1e906a2 0x88c5708d13055a) (w 0x13f4075c1e306a2 0x3c01881750382 0x3b44c78b98830f 0x7120c3c223030e)) (q (w 0xa7c07581531616 0x61c0188c271b62 0x3c0b78a4902ea 0x173c19140eb86a2) (w 0x3c07581e303d2 0xd4431740eb8446 0x32ba0a9c0ed01d6 0x9461d82a509fa)))) (q (q (q (w 0x88c53f821d01d6 0x170c1a8895502a6 0x3b41a880eb1812 0x4ae076812a82df) (w 0x29d40bacc97170d 0x5bc09585c314fe 0x3ac01883510446 0xc437a412b82a6)) (q (w 0x29fc0ba80eb06a2 0x54c0958a2111b2 0x3ac01883510446 0x1e440f787888257) (w 0x54e39887770f1a 0x28820b7c5b70485 0x178c37a84fd0b5e 0xc409580eb06a2))) (q (q (w 0x18cc6c341758446 0x5c4093864d0452 0x5cc2e6412783ea 0xc41a8822306fe) (w 0x32a40d041878256 0x1f8442088490e7e 0xaec06f41a1908a 0x156c10641b98b7e)) (q (w 0x21ac5d4886310ce 0x2cac59b84ec841b 0x1b3c329816d023a 0x324c57042198a3e) (w 0x302429a821909de 0x61c0c288d306a2 0x33a40ba820d01d6 0x4ac018823b02a6))))) (q (q (q (q (w 0xd4437a8223002e 0x8da0a9c03101d6 0x50c5858abd07d6 0x61446980eb06a2) (w 0xc411d820d030e 0x88c00b812b02ea 0x1a6c11b421982a6 0x3e43f7421d9616)) (q (w 0x37643a342438e96 0x1c4a122c74f0e12 0x3e43f987eb1bb2 0x3c410e4249848a) (w 0xc407583510432 0x924121421982a6 0x274c0b780e28493 0x9143f588850e46))) (q (q (w 0x92453c80b10742 0x1b24363898b1166 0x8640d087c70a46 0x8ec1068153036a) (w 0x6144698223002e 0xc40ba812b030e 0x38e10e873e8163 0x148c3628707159e)) (q (w 0x3c40c280eb06a2 0x1d1c67481b50e12 0x4ac46981870476 0xc4111801702ea) (w 0x54c21680e282a7 0x3c401880eb0e12 0x88c67481b506a2 0x8743f040e3830e)))) (q (q (q (w 0xd44075842d02a7 0x54a0b7c0310446 0x148c3628707159e 0x3e43f5871302de) (w 0x614075835101c6 0x5d409588d30476 0x6d40788031002e 0x38e0c3822319d2)) (q (w 0x5c0718a170fc9 0x19e2071c1750446 0xabc11588df0146 0x39c01e86f510ca) (w 0xf8c0da87630e3e 0x3ac018835112aa 0x464416885f10c6 0x88c3f2830f0236))) (q (q (w 0x237a01ec18510d6 0x189c114863b0082 0x474025806d1656 0xf43c18ccd024e) (w 0x127406283c30036 0x1af408c811b093e 0x19ec33e86690c8a 0x1f943a1830f05ea)) (q (w 0x2ea443187ab105a 0x8ec0c2835110d6 0x5d409588d3030e 0x38c0188223002e) (w 0xf631581c48037 0xdf411281730049 0x1061a882ab1a2e 0xa9c01281b90bc5)))))) (q (q (q (q (q (w 0x3ac1118301184e 0x2884277851c8147 0x1bd42d085af084a 0x94153837d044a) (w 0xd4411185e30372 0x2404062c0eb0062 0x7d405182f50cfa 0x234c058823b030a)) (q (w 0x38c01881750256 0x37a051c1870036 0xbcc4d582af0b6e 0x1b1c2f1867f1166) (w 0xc3c11180c50d9e 0x2c40c280a3110a 0x5d409588d3030e 0x30fa051c01b01c6))) (q (q (w 0x6e417a80250602 0x31436785e30cfe 0x6c071818501d6 0x8ec051874703ea) (w 0x4ac46981870162 0x28e018822302ea 0x2c407580410079 0xf60188175030e)) (q (w 0x1ddc01e87a70fc1 0xc400b88d30476 0x1cdc09581750036 0xf611180a30fd6) (w 0x1061d0842d14f1 0x1043f082551615 0x1fac01e81b50e26 0x614071801b0146)))) (q (q (q (w 0x5c0ba88d3030e 0x4ac075803106a2 0x139a00dc06b0446 0x2b8c16180dd01c2) (w 0x97a01ec01309fa 0x18cc0f98cc3041e 0x10632786690c9a 0x225444382811971)) (q (w 0x13f427340a380da 0x316222841e8163 0x21f206fc2ab16e9 0x38243b640e18282) (w 0x3ae2a68b8a81c7 0x4a093c0230415 0x41455a864d047a 0x50c09c879101c6))) (q (q (w 0x7c401187f3023a 0x351c095c07510b6 0x3ae07581270d3a 0x1e42093cde71105) (w 0x54e033809b02e2 0x1a0c491812705e9 0x9cc13a81f106e6 0x379c412833f04de)) (q (w 0x7c411f41278fe6 0x23ec319827504da 0x1a743c8864d028a 0x24c04d809902a6) (w 0xcfc3f9812700ce 0xce40118de7104a 0x9ca095c12b024f 0x5140958d470422))))) (q (q (q (q (w 0x2d8c0074127824e 0x26434e81450257 0x216a0a9c9f71a7a 0x38c2ee8127020a) (w 0x9341ab8791005e 0x2e3463e87f312ce 0x2de419e8a99057a 0x54c003800b028a)) (q (w 0x33d404c81de81c7 0xce463e824d13ea 0x3ac07181531532 0x28ac42d40e381c6) (w 0x224c3b980eb820a 0x2f4403c872b104a 0x9cc136807f00b2 0xcf45b180e31092))) (q (q (w 0x4fc3c88339067e 0x291c3f988791532 0x3ac4968e6480ff 0xabc424819501d7) (w 0x2a6409f8791067a 0x1640f887f310f2 0x85c4c0872b04de 0x1fc5238005040e)) (q (w 0x624075412781c6 0x49c412834f0eda 0x9bc4c080590e56 0x1fc0f88207042e) (w 0x212443c813f0f22 0x1fcc19c8a9901c6 0x1419e82af148e 0x3ae1a8819880ff)))) (q (q (q (w 0x3ac412888313d5 0x1e4419f874f01ea 0xabc52383390fe6 0x2544fa40eb867a) (w 0x49c4fb8c7c824f 0x1fc47580eb012a 0x3c19e8a990672 0x3ae475800e80ff)) (q (w 0x2e00580070026 0x21fa093c1bf01f9 0xe845e981458bfa 0x251c01341538776) (w 0x5be0b481850c12 0x1c32084c1090e75 0x65439841739c5e 0x22220b9c173034e))) (q (q (w 0x11c4007417598ee 0x6262d9800e830f 0x3a0d0c5b1001d 0xafc00741a78b5e) (w 0x716160800e8373 0x3a0f9ca2b001d 0x22a4007414d829a 0x83e388800e840f)) (q (w 0x3a099c133001d 0x33c400742119756 0x4c6098800e842f 0x3a10cce3d001d) (w 0x75c007421d9c7e 0x8962fd800e83af 0x3a022c045001d 0x41c007422b8b4a))))))) (q (q (q (q (q (q (w 0x86010800e820f 0x3a034c069001d 0x6a4007418b8316 0x186030800e8353) (w 0x3a0edc1db001d 0x382c00741e183c2 0x3e050800e847b 0x2652050c1431801)) (q (w 0x28400587cd0402 0x23c20340a18286 0x50c050810f12ca 0x43e2158a8a8143) (w 0x28ec27c84530175 0x1f4041879a847f 0x6cc0978526848b 0x1cd45d7852c8493))) (q (q (w 0x62a0dfc1bf1c6a 0x6ee0dd824b869e 0x20343ff8043022d 0x1864360800084a3) (w 0x5c58e8583049a 0x25342c1820705de 0x1952129c07503d6 0x94c30e824d00d6)) (q (w 0x1ffa126c0b90b06 0x94e3fb875b034a 0xbe0f1822f005d 0x1e0a12cc0750035) (w 0x2c62013c027189a 0x2a140c2802706ca 0x71e0d581c684bf 0x4240e38c69102d)))) (q (q (q (w 0x440d18d808213 0x2545c887ac8023 0x315c41e408f811e 0x71e18483708347) (w 0x9863dd85fd10e1 0x32040f681eb03ce 0x29e05381c684cb 0x8c43c87a90fd2)) (q (w 0x13bc19f80b900ea 0xd6c3b281a51262 0x21842a185450c32 0x80c0128bdd04ca) (w 0x9840f581ed03ce 0x960f681eb03ce 0x2e340e9833d0f3d 0x69606d802d0122))) (q (q (w 0x1c920f3ce130a55 0x1cb20f5c78b1b92 0x28e06485fd0146 0x92a0f6cdfd1135) (w 0xa043654203804a 0x1fb4392887f03ea 0x8c088424b9112 0x98672487788223)) (q (w 0x7fa088c2010221 0x79a132c02513a2 0x79e01284671242 0x9a601280d31241) (w 0x12a4298817703cd 0x5de1348111094a 0x9a40bb81ff14a9 0xff448941778046))))) (q (q (q (q (w 0x10944a841e78c2e 0x44c46981ff093a 0x36c22e80f1002e 0xbca0ffc02302ee) (w 0x1f944d7826982a2 0x127435f867f03fe 0x5dc22e80f111a6 0x80405c8023002e)) (q (w 0x223c57182c282ef 0x5e40d241ff8026 0x13740ff41798222 0x36c0bc817f0286) (w 0x8c0bb81850222 0x40e012810281b7 0xe6a088c18d111d 0x9447c4177804a))) (q (q (w 0x696012892082f3 0x32135c0251471 0x94004400d804a 0x9ce01285028013) (w 0x1bb213cc0250801 0x941084281804a 0xa0e0128bce8423 0x2452142c025182d)) (q (w 0x944e84287804a 0xa2e0128ca68513 0x862146c0250dc9 0x9451d4219804a) (w 0xa4e012844e851f 0x4fa14fc0250a49 0x94112413f804a 0xa8e0128526844b)))) (q (q (q (w 0x7a022c0250089 0x9461e401f804a 0x62e012818a854b 0x3fa07ec02501f9) (w 0x9403c40ff804a 0x8f6012823c80f3 0x124a154c0250cd5 0x9409342ad804a)) (q (w 0x8fe012823e824f 0x6fa124c0250491 0x940dd41bf804a 0x6ee07c8220804b) (w 0xc66fa80310e4d 0xfd408c81d90235 0x25a44288c1c83b3 0x276c2ca8c6117b6))) (q (q (w 0x1c62110c779193a 0x1bc21285590152 0x1b5420b84110a96 0x4141c486bb120e) (w 0x20ac1c58387070a 0x2042037c06b105e 0x1c6439e830701be 0x105c66080710efa)) (q (w 0x1b5c3558301070e 0xe2c3e181f50aa2 0x2a6035882f070a 0x50c06fc1891329) (w 0x1d4037877d0562 0x4ec009818d00f2 0x336c004406f881a 0x3ac03c824d0132)))))) (q (q (q (q (q (w 0x17f4009818d1072 0x20a4177820b1062 0x2609d806b00de 0xa9c41b83091021) (w 0x5dc2b785a10172 0x18410785810512 0xbc414080a91052 0x63441c82af049a)) (q (w 0x1b6433f85fd0026 0x1f0c08f81f50aa2 0x20bc41885330012 0x261c5838500d6) (w 0x18627e818909cd 0x20ac1c282270e79 0x2e441b8abb12ea 0x24419838b070a))) (q (q (w 0x260358075105e 0x1f7c08f81b90025 0x205a004c8310012 0x592037c86d0036) (w 0x49c41340a9892a 0x47e0b481911a22 0x1cec38b818f0ef5 0xa5411d412782e6)) (q (w 0x1e4c09782a28277 0x6ac0c8876f10da 0x223a0b2c185033a 0x47c447417399fe) (w 0x5cc3c9819310da 0x1eea08fc165104e 0x370c1a584fb047e 0x1cb44478e15003e)))) (q (q (q (w 0x34440cf819b10da 0x594413811f0ede 0x18cc134401f830a 0x59606e8012823f) (w 0x33ca0c7c8cf0bd5 0x7d40dd419b835e 0x67e230878c833b 0xe3a0d5c00909ed)) (q (w 0x244a941b98012 0x32e00480ca8417 0xa11fc0091a39 0x2438240038012) (w 0xa5600482d484d3 0x762026c0090099 0x88c01f40098012 0x76625c87a6807f))) (q (q (w 0x27205dc1e30175 0x16c562409d8756 0x24c1f583b3000a 0x24c1f582790046) (w 0x15544fd827880b7 0x24c02d86251586 0x2ad202dc3eb000a 0x9e2049c105126e)) (q (w 0x2045ce41e387d6 0x2d1a13cc1e30122 0x57c00e81bf0916 0xfac27f812709ca) (w 0x78c04880510102 0x2041318279030a 0x27200ec1e30122 0x14602d828f050e))))) (q (q (q (q (w 0x69204ec4ff04c5 0x274272852f08ce 0xfac0c2801d04f2 0x760f180910102) (w 0x92a04ec3eb09d1 0x41406440a38146 0x307400b823b0146 0x8c1f58a450147)) (q (w 0x13f400e808100b6 0x78c048809d00a2 0x13f404080a282bf 0x78c048801d00a2) (w 0x228c04e802300b6 0xa1c147815f07a6 0x28c404e84fd09f6 0xfac04e828f050e))) (q (q (w 0x16e1f581f280a3 0x238c55e88bf0f05 0x7403380b919d2 0x244011801700a2) (w 0x13b422e805b03c6 0x1d402e401d87d6 0x4dc0134051803a 0x98a02dc01d0282)) (q (w 0x50409b805b088e 0xfac00e8055083e 0x5040a38c2a80b7 0x12dc6fa405d803a) (w 0x2e46cd823d1272 0x51c08e888f1b4e 0x8c1d98017083e 0xfac0288423073a)))) (q (q (q (w 0x17402d801d00aa 0x1461878008803b 0x97202ac07112dd 0x208202dc27d00e2) (w 0xaa419c405d833e 0x1c60968ad9069e 0x240424e83430a3d 0x20634186891276)) (q (w 0x46c06080150005 0x2da43e640158096 0x27649383748123 0x28e18780f5151d) (w 0x223a012c1390049 0x38cc1474137807a 0x57e046823a8283 0x1d9a0cfc29d0475))) (q (q (w 0x1c60c280710252 0xfe01f813d15b5 0x388c009818500e2 0x31a038c5191c56) (w 0x1d24262888d0a32 0x19fc54681d6818f 0x147c08b86cf0b6e 0x5d414d85a08253)) (q (w 0x11442f684250ab2 0x19f449189010dee 0x1d442a80f905e6 0x223418780c700e2) (w 0x88c3f687490172 0x31e0358013055e 0x3d41878151151d 0x147c00c8008827b)))))))) (q (q (q (q (q (w 0x1b1408d82f50a46 0x193432586430c66 0x223a004c4c5061e 0x3540b04175864a) (w 0xd946c485090732 0x49400481eb02ea 0x21bc3d7813d023a 0x2234063823b00e2)) (q (w 0x1e2c07a87670172 0x263a482230fda 0x191431b80c10005 0xf9433e804b00ee) (w 0x2b5c15780a305e6 0x1e2c07a8009100e 0x31c11d80710f5e 0x131411187ed061e))) (q (q (w 0x1d9c3a480b9111a 0x6c40b381728013 0x263b380b90012 0x8608885090041) (w 0x2152004c7670012 0x88c3f680f900ea 0x6e437740c78e92 0x3a407383cd07ea)) (q (w 0x147c5e089d30bda 0x1bdc08c811b0a46 0x19f449186451202 0x4c11582af05e6) (w 0x31c06ac4c5061e 0x1d2405c888d0012 0x1c443782230fda 0x31e2ca823a8013)))) (q (q (q (w 0x29e2073c22f0475 0x182c08b404d809a 0x3a618a860d0d22 0xbd428f801900a1) (w 0x191c33f86c50236 0x29f435f893b024a 0x147a00cc83b1272 0x1b1408c8015029e)) (q (w 0x1afc49d86530c8e 0x20ec49c89790032 0x6c6ed4015861e 0x1a0c14a40199b96) (w 0x82a028c6450c6e 0xba088cb210d62 0x454362402f8522 0x24b455a41158252))) (q (q (w 0x13c4244117820a 0x7440524119983e 0x2d4a08dccab1b6a 0x89c39d412582c6) (w 0x61469081f6827b 0x203402787fe829f 0x1b1418884ef02c3 0x5c445f864b08ba)) (q (w 0x1d4686416382d2 0x72c12d87b282cf 0x12dc08a804e82e7 0x8f4556404f820a) (w 0x6145968126822b 0xa145258ad482eb 0x40e2898103037a 0x29e20dcc2890841))))) (q (q (q (w 0x12dc215815702d6 0x5ae0d081e682af 0x13bc30d81a109cd 0x71c009804f067e) (w 0x13e08284b70102 0x2034027803d0ffd 0x8c02187db1a1a 0xf608e880f00ea)) (q (w 0x13e4f6810502cd 0x7fa0b3cd370eb2 0x13a0dec5090266 0x6f444d80cf0612) (w 0xcac194802302ce 0x33f201ec03d0246 0x68430d404f886a 0x15d408740cf867e))) (w 0x1efc440410f8f2a 0x91c4b7042a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1458263),(1,17530678889124769464139782),(4,12952879201),(5,1532051),(6,98967590600843),(7,139104328622261),(8,54408008319310177917214753),(9,178),(10,1349331213576545591808247678088578475061616662),(11,14362787926),(12,14362877976),(13,139102583791803),(14,1695883),(15,138546786869273),(16,12953493661),(17,183),(18,106115422724241),(19,123155906789409),(20,72846340893923491622494343),(23,8892366574258851537069),(24,123158255755360),(25,932350687727312960),(27,103371643899028217363316815),(28,529898185357576209040342581383),(29,9150449851754554531870),(30,614076294787637396060374294555),(31,869296994677686431),(32,86743637538542289527496718),(33,9150449853955188408377),(34,1139534415548580047),(35,9150666030035837517881),(36,1008923976758403161),(38,155185875094005305429377127048888541528096),(39,34155991763765507513384977),(40,4784070647042639330752900292227786498428289034),(41,36574175471427282517827601),(42,240186966941230172021448769553),(43,6957173539756478022558477596229657),(45,11142189240628413808657),(46,1080969474289303585),(48,139103321874586),(49,14362001441),(52,139102986346653),(53,231),(55,8265105218154795892800),(56,7114334241),(58,215),(60,1085466478256726191),(63,74961887160650264221007992),(64,97021979058146242017361942),(66,36572404390318332344270870),(67,936862535436583047),(69,936862535235395729),(71,67706930236360894014677025),(72,512560072930688757814973808778),(73,26297162157928485549760538),(78,36574286084320138245832736),(80,118210050777247),(81,36572035410388216220696601),(82,12483428368),(83,299610809352780439751368302624),(84,606657117106701645274896547980),(85,279803768576604373966018437152),(87,710654055225011278907630157849),(88,139103322128538),(89,299601136580988802734108131342),(90,113262248444051),(91,7637758287067730985106),(92,249),(93,524949448326762066995364200593),(96,708186330525489717430808944659),(97,5131994359914411147643331310567456),(98,1085491219147604110),(99,106115422855214),(100,16912924726),(101,56831271426894235268499945912483307554),(102,92919940833326),(103,1139531666165227581),(104,8855365002463449587776),(105,1745107),(106,299611716231468458128246513686),(107,932341340871843987),(108,8855274878243026100282),(109,14161666199),(111,113261711409290),(112,96218006151307),(113,9150517408498885935224),(114,136355885326525),(115,102815948431406),(116,309521583406453126157295681561),(117,102816350814342),(118,139104932995265),(119,932332544376094855),(121,1139514622124212257),(123,12483526684),(125,139100771729565),(126,123707608793245),(127,1121520013012082833),(128,12550840499),(129,9335169517713907490961),(131,1017928977057464474),(132,123158188490785),(133,1523813),(134,968387730009702535),(135,279806791481530298336880934944),(136,6936866365004220860874691359342662),(138,139103322103968),(139,26296165943667166837727258),(140,871584748658291338996532043808),(141,4665464296356433485451605968150550),(143,231450956193814),(144,931005871429888218022766116918),(145,58492968992901483835211836577024311318),(146,26296202859673312393682958),(147,105563720646689),(148,2765583721218570893979413392552302102022717462),(149,102815746965651),(152,846779546028187782),(153,14765236371),(154,96723216019022085041291296),(155,15101018294),(157,97318121644078),(158,103370241671758487270981687),(159,842272098110136459),(160,1013431426690326673),(162,15436062822),(164,1135030264284848159),(166,139104328884437),(167,8892344074403326468127),(168,51),(169,1135033563759697991),(170,6641625096039064371233),(171,2454451365810391832186183173267483),(172,9335169526511208890573),(173,102260420304919),(174,1020135437826175645975857856537),(175,113809185431598),(176,871584749322702885673759096864),(177,2765597328526273749816247004413562924281544718),(178,1269907),(181,9335133486168042725555),(183,8264929570068720001055),(185,11142914320168420458531),(186,8302025738899659407393),(187,14228750536),(188,123709823385754),(189,544749839051600474697813344396),(193,927847086958428193),(195,1728659),(196,1728691),(197,869298094726185114),(198,1532085),(199,1400686012351053880),(203,511841506800300719987525046715560516452374),(204,16913465464),(205,788217356501598353),(206,93696215596118192817561625),(207,132503030603822),(208,16443400371),(209,1008923978100318286),(210,123709286916303),(211,2007219),(212,139102516641949),(213,37480390175749196260900892),(214,9335151512112028336334),(220,1085484072321990798),(221,11437526309087280939033),(222,139100704653469),(226,12550824083),(227,11806461178467179749408),(231,4543710409148386094868209466605594),(233,94018043199622),(234,98416089710726),(235,1117026862369489074),(236,31133418915283602346598425),(237,106115422920858),(238,92918531571846),(239,95117554827398),(240,106115422920874),(242,932341891634372743),(246,9298276029016866521177),(247,36574175471421784959868953),(252,87971601817735),(253,62870562857093628412641416),(254,1116998271308333089),(256,1761491),(257,869297543158407322),(258,93469830922286),(259,16980476117),(260,15827851404130195791904),(262,614090803521236674385374011439),(263,139103389262011),(264,139101912760474),(265,54103894787536067051593742),(266,103367622153040725921095702),(267,14765482131),(268,846779546028277914),(269,8597218666330316988586),(270,842268798165794950),(272,9187347839653310316574),(273,1581239),(274,123709823656081),(275,12618117929805699014681),(277,115),(278,72845455409661261185933454),(280,710640149700285549333606301718),(282,139103322063002),(283,95669055742090),(284,8486466158038588162219),(285,1425454),(286,139103322120399),(287,14942074387581001416719),(288,9335065929973333475361),(289,1080963973643952151),(290,6715330995445109481526),(291,7627097171416228316218063256559649),(292,15100797085),(294,139104395567159),(296,41210611604508806885528399841291878432),(297,8265006138415385100321),(298,8486466158037782855851),(300,16980123835),(303,1139543211909562401),(304,837756398619541537),(305,86871888756769),(306,1085484072321605767),(307,819754099772031030),(308,34456525915544701768908806),(309,136904298930380),(313,14832697501),(320,98968060395688),(321,869293696008708231),(322,123709286916241),(324,132505379938511),(325,98967590625448),(326,76473708761179823500034248),(327,15101305032),(329,132505379938449),(335,810744151738220686),(336,139101778436253),(337,123705796829338),(338,1085491220020134100),(340,869298094189404320),(342,8892344074404670046384),(353,837769598330101906),(366,1085473625216540847),(369,2398324453952576544793),(397,9150593984536695742522),(477,16913121358),(485,15054083459546891345990),(509,9150512907648506642489),(511,111611974123661),(516,864791189852258327),(517,1523837),(552,12986944724889504055321),(557,1139513521471742109),(584,26599578080273431238426646),(618,136354476007638),(665,1884387),(667,15906513073),(669,842269349062525062),(687,963870385950048399),(696,76171477306276165937881288),(741,109413622153383),(767,16912957464),(801,3449113),(805,3383583),(809,3547423),(820,3481903),(825,2398324455051618361358),(827,1400672816600907808),(831,3547447),(837,3547457),(839,93469629595694),(840,4464548965583463874585),(850,34156139369251542462447686),(859,9150593972441799458873),(872,11437274089914821189654),(884,87971601817742),(890,846779546229653676),(899,3383631),(915,16913268832),(930,98967590600728),(954,1139543211977146575),(971,120960373383315),(982,1008886590141939808),(984,2515308503280075497716417898545186),(988,12987052816778589241376),(991,12987016787981637378080),(1001,113804889874447),(1053,12618009843414642122777),(1065,1139543211977072800),(1067,936862535235526801),(1068,123158187483167),(1089,136352328237113),(1095,2064570),(1102,100949475365906288218857546),(1113,3449209),(1114,299615645461891771489036132384),(1118,3383599),(1124,12618036865563303231567),(1129,136354475982937),(1136,1819518576525467666),(1138,11806425149669892284448),(1142,11437526296992653131814),(1150,932341340871843994),(1152,3514721),(1155,3481935),(1160,138548264124550),(1165,139102114128026),(1169,3383607),(1172,11843201539279130247199),(1178,3449175),(1180,26599578080272879938953242),(1181,3383639),(1191,9150593984536427307062),(1199,102815008735374),(1203,932341340804694166),(1214,1134992875118403645),(1215,19647110820264355939139598),(1222,136351656190009),(1226,115462546604170),(1235,1117016417008984224),(1248,4464580488031405129753),(1252,8486322025257252348046),(1255,120960373448863),(1266,113260436381843),(1270,19647258430258388293386262),(1292,1013416029702013078),(1305,1523827),(1326,139104597319868),(1331,6973675491067398676618),(1333,1013430876196315281),(1334,120960373604556),(1335,16926990841650492131688462),(1336,123708816728209),(1337,36574286084320138514333728),(1342,3579060207452397232153),(1346,123158188507169),(1349,29319698112943136233275424),(1356,102816485294234),(1359,123616539322239865447612450),(1360,106115422830749),(1362,596758433233301074223644999712),(1366,139103322112160),(1369,792729753027223687),(1370,10551929453568162258970),(1374,61056435924611024069853206),(1378,8486322025257252274310),(1380,115462278439051),(1381,131957301805227),(1382,11437373169657520209951),(1387,106115422896285),(1396,896312544523829383),(1398,1139544860908806301),(1410,15906521293),(1413,103366643761311),(1415,14764630091),(1423,26296202859679909463449626),(1432,936862535235526815),(1441,8486479672687237652682),(1442,123158188392481),(1445,76473708738656327737770163),(1449,10551929453568162258958),(1453,9298167906338033598497),(1462,932341891634348177),(1463,1932097572630626336),(1469,117659959222411),(1472,9298086833846011830353),(1473,711654512695975969),(1479,837765749099683982),(1486,123155906691105),(1488,139101778206877),(1494,1135039611141693582),(1496,1040445877024710791),(1502,12617969311018801094687),(1506,26296202859679909463449614),(1508,7600923336362504347663),(1518,864790096045736000),(1521,815247750492995727),(1522,1008911882129981473),(1524,8486466157489234174016),(1534,102266125508763),(1540,1139544862250991788),(1548,96768768532615),(1549,8892141388779454971934),(1550,16912728094),(1554,139100771664029),(1557,12483543070),(1562,16711401502),(1585,10551893420373096783894),(1589,9298276032309361516649),(1590,1085481323139948679),(1601,1139543211641364653),(1605,1117010367546597430),(1612,1085495068646301872),(1613,8486430102296889712670),(1620,8486430115490425069607),(1621,13825949774),(1624,106114751733806),(1630,9150620988537844391975),(1641,2398328957001978265617),(1642,869298093920878737),(1643,279794095952431733781381193750),(1646,1013416029702013070),(1652,117659959279639),(1657,788217906391629969),(1663,106115422740637),(1668,1035951623716331725),(1670,14362820694),(1675,1085495067438227601),(1693,76471457956619870029299846),(1697,842268248410013742),(1701,26296534923593984359268377),(1711,130305953980587),(1720,1085481323140030609),(1724,16913399920),(1725,113643491624268673533354039),(1732,139102315061402),(1741,16644522104),(1745,995407130697097386),(1747,12483739702),(1751,869297544030847121),(1754,15436562534),(1756,16107651184),(1760,12886425664),(1765,2064408),(1767,16913006656),(1773,1523736),(1786,15033909344),(1788,1035945570160394329),(1802,103366643679391),(1805,7896026206101379858571),(1811,105563720744993),(1820,8855364983771751915550),(1821,11807033199941621514272),(1827,8855473083357954695207),(1833,96768432914478),(1837,4665484102188652763256395961466894),(1839,255039526444008785631066185750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546779 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xabc1848b1f1a19 0x366c0098da700ea 0x31201ec03d0046 0x3162228bad0ae2) (w 0xf66e0840b0079 0x5a40ba416790b2 0x185c2db824682eb 0x1c1c2bd88b30dc6)) (q (w 0xf7c20886a50d4e 0x34c2ad83a109c6 0x17421281fd0306 0x18c0c28aad0206) (w 0x17fc71384ff00ea 0x389c27f814f014a 0x6440b481670e8e 0x5d4035803d032a))) (q (q (w 0x5a4713816709fe 0x1fea01ecdc1007a 0x160c133405d81b2 0x3660a0852c814b) (w 0x3620a0c223026d 0xc411d40d98382 0x18140048df48063 0x8405f82c2829f)) (q (w 0x12c03b80030026 0x1e741118b53156a 0x102c0d540038296 0x1ee423b83bf07ea) (w 0x1b145de849f02c2 0xc326864b126a 0x146468681050296 0x4a001c80d1002)))) (q (q (q (w 0x58c22e84ef0f2e 0x1b140338bbd02c2 0x19343258231126a 0x2e72010c519020a) (w 0x2fe0c283830532 0x2192038c07110c9 0x2ba456240098012 0x5bc3a2414b8846)) (q (w 0x2fc1b58321063e 0x13bc5b740bf82d2 0x1124046822c82c7 0xbd41658268811b) (w 0x12c0fa807705ee 0x3dc06a80188097 0x61c06e81051b12 0x3c03a82c31a1a))) (q (q (w 0x1f6c400888f0026 0x2e440687ff0446 0x12c0b8400f829e 0x12e329867f02da) (w 0x5a43ff8261001d 0x106455e400f829e 0x9bc16185a101ba 0x88c14d82dd0436)) (q (w 0x1ee43e9817080ef 0x1afc3678021093e 0x1dc11d804b0006 0x20343ff88050472) (w 0x3c447824d0026 0x343408280b90636 0x1f6c035822b00ea 0x9c2001c223029e))))) (q (q (q (q (w 0xbdc11d806703e2 0x194c33f804b02e2 0x46c10a82ab0d7e 0x1ffc40280030ff6) (w 0xabc00780b9101a 0x1d468681050026 0x53c3ed806b0456 0x3c447825f0446)) (q (w 0xe111813702d2 0x26c06b8091171d 0xc615400f91fa 0xfe01f80128043) (w 0x1094228404b8042 0x1afc33f819c80ef 0x203402988048123 0x6d40a787390e2a))) (q (q (w 0x1ac6dc804b0042 0x352029cdf50172 0x3e468640d781f2 0x3dc6ed80d500ea) (w 0x14c076810b1b36 0x223c02580210362 0x117401b40219bea 0x12e04c823a806f)) (q (w 0x27a029c0950475 0xa5c11d409584ae 0x27e14d823a8133 0x8ea06ec257046d) (w 0x22411d40ed8466 0x26e04d823a8113 0x8ea08dc9c90475 0x306c11d41678506)))) (q (q (q (w 0x5b6136823a82d3 0x8ea0b7c9670475 0x2cc411d41719832 0x60e5f1823a82eb) (w 0x8ea0cac2571a75 0x86411d41318262 0x6c666a823a8357 0x8ea0dac2570439)) (q (w 0x33cc11d41bf8436 0x72e12b82548383 0x8ea0e8c29f0475 0x23f411d413f827e) (w 0x79e12b86f483c7 0x2d20f5cb6d0475 0x79411d40b584ae 0xce019823a83cb))) (q (q (w 0x8ea05bc0b70475 0x2acc11d407980f2 0x7de12b81fa83e7 0x8ea03fc07f0475) (w 0x14ec11d40e381c6 0xbe017823a83f7 0x8ea050c0a10475 0x88411d408f811e)) (q (w 0x66e0cd823a83fb 0x8ea046c08d0475 0x3c11d41ff90ae 0x52e0a5823a801f) (w 0x8ea05fc0bf0475 0x1d403140e181c2 0xc0a7877880c7 0x3e00e800e8007)))))) (q (q (q (q (q (w 0xc0108185007d 0x86089817c8007 0x6140be855f02fd 0x53c3ed403f80ea) (w 0xe0a082230006 0x18c06584771191 0x24ec48087bf0a36 0x17b437b86ff0e0e)) (q (w 0x24ec08840638ab6 0x29c539868308fe 0x4f2065c309038e 0x29c4713411197d2) (w 0x4f6120826b024e 0x2320a0c00317c9 0x1124045408d833e 0x2260448b448117))) (q (q (w 0x53e444827f0269 0x9d40f881eb00b9 0x24041ba88ed0f72 0x1c0437f868b0cfe) (w 0x13c00b87151af6 0x1fdc6da855b00ea 0x4c1578d9b1012 0xc05c82ef0086)) (q (w 0x4da027c7ff00d6 0x13e027805d85de 0x1d408f815b002d 0xbbc02188e50d0a) (w 0xc3fb8809009e 0x1740a0404f8172 0x7a41ff404f809e 0x4cc0cd817b0586)))) (q (q (q (w 0x4ce284812f1742 0x1d9c1a08d4b1bb5 0xabc02786050266 0x370403a80170026) (w 0x47a0a0c2ef0006 0x5040a7868502b6 0xc240388075002e 0x37046cd86051856)) (q (w 0x13c1778003007a 0x3702027c88f0172 0x174027411f8006 0xc01e8c2a809f) (w 0x3c04681c8807b 0x3e02782ef0006 0xdd41e58a9f0bd9 0xb5c345893b1166))) (q (q (w 0x1b3c36286c7068e 0x13bc0b080a704a2 0x3c3fd81ad0742 0x69c0c481330eb6) (w 0x1ffc402831b0026 0x1e74400880d0086 0x5c035811f0006 0xbbc027803d00ea)) (q (w 0x6e429b8206801f 0x81434785cb02ea 0xbbc04d82391ca6 0x13c03a806b049a) (w 0xbbc09980128087 0x10a4065405d807a 0xe840268341084e 0x12465580f70f5e))))) (q (q (q (q (w 0x37d4302810b1b6a 0x1746cd82ef002e 0x1d4035811f001e 0x3e519803d0086) (w 0x6040bf8bfd0235 0x61412f806b0112 0xc12682ef001e 0x3e1778137009e)) (q (w 0x82201ec2ef0379 0x23b4061867d09de 0x1d40fa80170092 0x3c08f82ef1b6a) (w 0x1ac00982af1bea 0x1814129400f9b36 0x3c0388003007a 0x223c05c82ef026e))) (q (q (w 0x252001c0231b4e 0x1ba40fc84e900b2 0x3e0d984ff025e 0xa01ec3250005) (w 0x357c5a5404384b2 0xa8407d85091b12 0x126001813906b6 0x2fa026caa10005)) (q (w 0x404001404f8326 0x2261a5800280bb 0xa046c0eb0005 0x4e40014095828e) (w 0x2fe0a18002814f 0xa065c3330005 0x4b400140eb865e 0x4061a7800281ef)))) (q (q (q (w 0xa085c3350005 0xd6c001411b8672 0x4b619e8002823f 0xa073c0e70005) (w 0xd3400140ed81da 0x4ce0e28002825f 0xa09bc32d0005 0xcc4001413986b2)) (q (w 0x50e10780028283 0xa095c12b0005 0x2c2c00141479592 0x56e6a18002829f) (w 0xa0b0cc250005 0x368c0014175842e 0x5f66d7800282f7 0xa0c0c1950005))) (q (q (w 0x6ac00141318262 0x65667f80028327 0xa0cdc1b50005 0x4fc001419f939e) (w 0x69e70a8002827f 0xa0d5c45b0005 0x2d400141b383ce 0x31e0638002816b)) (q (w 0xa0cbc03d032d 0xf402b40fb81f6 0x41e083800280af 0xa0c6c18d0005) (w 0x3f4001418b8316 0x3ce079800281fb 0xa0dacaed0005 0x78400141b983b6))))))) (q (q (q (q (q (q (w 0x71656b8002837b 0xa0e3cc830005 0x2c001401b8036 0x1fe03f80028017) (w 0xa0edca990005 0x7ec00140e381c6 0x79e101800283c3 0xa017c02f0005)) (q (w 0xf40fe40a18142 0x1be0378002807b 0xa0f4c95f0005 0x8140e84003804a) (w 0x76c0f5c15b004b 0x2d4c08e806703f3 0x68431041fb956a 0x142448d8d891596))) (q (q (w 0x3ee053811f01f6 0x87c10883ad0071 0x794066891b00ea 0x74c14580cb0096) (w 0x39c005818d0026 0x59c0f2403981da 0x40409881b90326 0x61c0834131814e)) (q (w 0x7940b3c1e1011a 0x39c0dc828b1962 0xc24413418781da 0x13bc09a81290bfa) (w 0x41425b84e70102 0x9d403a80170312 0xa2c06581e5030e 0x3074009819903a6)))) (q (q (q (w 0x2c0c680c90e4e 0x3b407385330072 0x4ec0f940398172 0x26540d08c088253) (w 0x39c00980cb026e 0x24e2073c0ed0072 0x6640a984b702ae 0x35e439383bb183a)) (q (w 0x1d400b80e70192 0x29f46e540398072 0xeec60e81530856 0xe2073cd790e4e) (w 0x5ec30e40398172 0x947298139049e 0x4c046804b0296 0x4d600e8039031a))) (q (q (w 0x4146e584b90461 0x12c03a801703f6 0x3243938c1d1222 0xe400e81350016) (w 0x22745878092826b 0x48c27788850742 0x24d448386c50232 0x193c325804707f6)) (q (w 0x41455a8b1f0c9a 0x156c1d0810e808f 0x1fac3f087ed129e 0x24e00b87ef0fe6) (w 0x38e401d84b700c5 0x1dc43bf87890f22 0x2fa4545403b8f1a 0x2141ef881301a2))))) (q (q (q (q (w 0x46c25b833f157a 0x11c082811d00fe 0x4c15780930076 0x47408d403b802e) (w 0x41404281cf067e 0x1e0c43588170d6e 0x4c157803b0fca 0x1d400d80b9002e)) (q (w 0xe609a80390456 0xe403a80e7002d 0x3ec0b04039826a 0xee03a801b1c4e) (w 0x61c5c181410361 0x30740a481850262 0xe401d85330e4e 0x940af8b82808f))) (q (q (w 0x5240de8131018e 0xec0238727183a 0x124713403b8072 0x1d42023c0750036) (w 0x11c03885fd003e 0x2d6a00fc0390076 0x1d400d804d0bfa 0xe400f8a8500e2)) (q (w 0xf40278030803f 0x8c01c801f150a 0x37c04c81e4803f 0x32c09b808d0326) (w 0xc600f80ed0026 0x2f7413380670165 0x27c13a802502d2 0x6240a340258132)))) (q (q (q (w 0x394c06681dd00b2 0x4cc03c828102da 0xbc018801300ba 0x7aa00fc023003e) (w 0x76c09681d50096 0x32c00940318256 0xee07580128073 0x38ec6c480810e4d)) (q (w 0x4ec13a88d30392 0x17404681d102e2 0x3c406d8033020e 0x78c0b7815b030e) (w 0x5c04d801d0062 0x7c05f85330142 0x62409f89948067 0xf605f8013031a))) (q (q (w 0x42019c033003e 0x1eb40ee81df009a 0x14c047818303a6 0x78c0e0817f13ca) (w 0x2fc019818501c2 0x15c1134011803e 0x2e40118010803f 0x69404381768023)) (q (w 0x13e406984e68067 0x34240258032808f 0xc4299807502ce 0xc60088047003a) (w 0x4b2019c0ed02cd 0x12e29980330312 0x12c276805903f1 0xcc095812d03aa)))))) (q (q (q (q (q (w 0x624009404b8a66 0xc40258005132a 0x12e0df8c98800b 0x70a01cc0390009) (w 0x5dc02283d103fe 0x10c11e84fd022a 0x45c0644045829a 0xabc05b81f1183a)) (q (w 0x5c022803b0216 0x29c0b280751a12 0xe4002811d0022 0x12c0c68024808b) (w 0xe40718045005e 0x96002811d0022 0x18740d08b0514d9 0x2540538a6714ba))) (q (q (w 0x116009802f89fa 0x66406480a31b95 0x47401d810b055e 0x140128039008a) (w 0x940228c1d0022 0x389a002c011000a 0x4a41314025814e 0x79c0dc80330516)) (q (w 0xce0c2818b025e 0xa0413182850175 0x5e427d8033025a 0x4bc0f381b9008e) (w 0x14cc00881850316 0x61415180108067 0xce00280331c4e 0x137407280eb03ad)))) (q (q (q (w 0x1d413182250362 0x29c0028011030a 0x1401980250066 0x114c13140058172) (w 0x3f4298852d051e 0x29ac1314011830a 0x134c135828f1c4e 0x460c280fd0022)) (q (w 0x1405f80310079 0xc609087ee800b 0x12019c1111049 0x24a41b840058046) (w 0x1603580048073 0xee0e681730f41 0x6ec25e830f031d 0x1160248160807b))) (q (q (w 0x71402681010551 0x12e03e8e1a8093 0x1cfa026c0050302 0x152027cca90da2) (w 0x7b4425872d1702 0x15613981c880a7 0x5fa029c05310d9 0x312031c1b70106)) (q (w 0x1c622280971762 0x396c3f281d90e6d 0x15c41d407994de 0x1e0c3bb8c9b0f22) (w 0x397a03ec6070e62 0x1f74409881d01ea 0x40a03fc73b0ef6 0x389c09380f30352))))) (q (q (q (q (w 0x1cfc18387e08103 0x21605c898c8107 0x1cec40e80910065 0x21e05c88828067) (w 0x2a14002806b00fe 0x23e0a88cd680ff 0x46e582af0ce5 0x141dd807b0192)) (q (w 0x415780788123 0x5c002807b010a 0x1cc028407999d2 0x13c092867d1246) (w 0x1f8465480830346 0x1e441f87a50e7e 0x1ac03a801719d2 0x13e03f8a85000a))) (q (q (w 0x307461a806b00f9 0x2a140278075002e 0x21c537404f8456 0x1f745e48001055e) (w 0x1d46748017000a 0x1ec0428a6e80a3 0x1ce0028001055e 0x13f405780b90fe5)) (q (w 0x1463180730e6e 0x33c27340738122 0xabc27e802f13da 0x1cc3f080830002) (w 0x5c02780510122 0x372a017c07519d2 0x3fc0408dcf0322 0xbc0c28e27024e)))) (q (q (q (w 0x326c00f402f809e 0x5c61a879100d6 0x1cc4115860700ea 0x3072028cc1d0eee) (w 0x389c09380ff0102 0x13c0178051030a 0x1c0cd402f8046 0x2d1407b804b007e)) (q (w 0xca003c0050212 0x5c05c882500d6 0xce3ee800500ea 0x13e05f82010161) (w 0x23a019c0230065 0x1d0c3f2805181f2 0x1cfc02887e080e7 0x1da2028c0730156))) (q (q (w 0x224c439804501aa 0x219c3a582431af2 0x1c46980510fde 0x2e44418075002e) (w 0x146019802f000a 0x69c3b781af00a5 0x2af419f80d507be 0x3a407c8d4b10f6)) (q (w 0x1c9c0cc8dcb055e 0x2fc00288d30002 0x53c02f80dc80a7 0x3e46a58abd067e) (w 0x415780bf000a 0xbc4277867680bf 0x1d3c3a381f50186 0x4157800500be)))))))) (q (q (q (q (q (q (w 0x218c1d0801e80bf 0x17c3a1883d10d6 0x5c12686070456 0x1d4003806b11a6) (w 0xcc02880b91106 0x5c0198053005e 0xbc03a80070172 0x24ec01b81ac803f)) (q (w 0x1a4434185b709de 0x7da01bc37114e6 0x13414981e90056 0x53c0e482450096) (w 0x50c01b833f034e 0x3a429987f5008a 0x1cdc3f287f300d6 0x2fc05a801f0fc2))) (q (q (w 0x5c44180510066 0x1c00280b911a6 0x82003c02f00ea 0x16a00fc1b700c6) (w 0x19ec114872d0cd2 0x25f4179814f0bfa 0x372c6a580f9067e 0x5ac00040218776)) (q (w 0x13f411a80b1002e 0xbc05f8007009e 0x8415780008057 0x220c01f80330056) (w 0x7c00780170172 0x1401780b5017e 0xac064400f800e 0x7a2007c075001e)))) (q (q (q (w 0xe441f68b7b00b2 0x13f411a82a509ae 0xae05f8047009e 0x406482af0041) (w 0xac03a8017003e 0x2e4441800f0492 0xbc05f80b5007e 0x8c00280070066)) (q (w 0x20740f78824800f 0x3e39d87dd1042 0x25fc060823f11c1 0x1e243a3849d08f2) (w 0x32f40fa8df9013a 0xec01882f305ea 0x248c49d88b30c86 0x1a0c342864b117a))) (q (q (w 0x3c674827f11ca 0x1ec200fc0171106 0x9ec5de847905ae 0x12f402b803d04ee) (w 0x224c72382e30072 0x1fbc3a588730f66 0x220c007801f0f1a 0x181c002806b0172)) (q (w 0x8ac0118075002e 0x4940338420803f 0x209400a81f5073a 0x1cec3ee8817103a) (w 0x220c3bd87a11032 0x2342b78028802b 0x934000818d0502 0x35c40c680a48043))))) (q (q (q (q (w 0x843f98713154a 0x74011800519a6 0x574491819c8043 0x1cc43bb87890f22) (w 0xa2414680150042 0x7c67480170286 0x220c0358533000a 0x135446980070046)) (q (w 0x6d200ac0b900ea 0x47c05380690152 0x108405681c307fe 0x71c156817507a2) (w 0x50c27e8b4309ae 0x214c29980750eea 0x1c00a823d02b2 0x5600f80b900d6))) (q (q (w 0x54542813d0101 0x140478d78802b 0x546e7401f9b96 0x24d425e81968043) (w 0x10465e82771166 0x2f14092897f0c9a 0x1dc210402996a6 0x19f41ce87271202)) (q (w 0x19c5668491018a 0x401484bd055e 0x1400f81991b96 0x5c67480c90046) (w 0x84441801500ea 0x1c01180b900d6 0xa8a00ac015183a 0x2a147138185004a)))) (q (q (q (w 0x3bc0c04015802a 0x7e00280bf003a 0x3246e58cd71af1 0x74086808c8043) (w 0x5c012c013017e 0x1c0118015001e 0x3e002806b0172 0x35405f8061102d)) (q (w 0x10240d5875d0002 0x1d412680170396 0x1ac00a8005001e 0x8c3ee873b1032) (w 0x373c05c8825000e 0x234c0b1820c8003 0xbcc058819f0cfa 0x2fc00f80f101b6))) (q (q (w 0x5c009800b055e 0x220c00a8005004a 0x1c011806b0172 0x50c132819a801f) (w 0x2c05f801d003e 0x1c00a801f800a 0x3e007806b0a66 0x1fbc0128c8b1169)) (q (w 0x44418015000a 0x3c3f9806b0fd6 0x7c00380230172 0x1c03580150a66) (w 0x31b40388054801f 0xd4010819f0116 0x3bc07c817f01b6 0xabc0468017012e)))))) (q (q (q (q (w 0x4c05f801d00ea 0x2e400a80051b96 0x3c00080070046 0x6011800f0192) (w 0x8c00580bf007d 0x60008015000f 0x514443400f8086 0x4c1098dca802b)) (q (w 0x324002807b0332 0x411180b9001e 0x3c60e800f0776 0x156468b872c803b) (w 0x2704635889500da 0xc3c0fa85fd178a 0x372c00a8009055e 0x1d400b81990026))) (q (q (w 0x740008223000a 0x4e05c800f00d6 0x19c2ad80c51af1 0xc3c0fa81251382) (w 0x5c0cc8dcb002a 0x88c002801300ea 0x3c035801d0002 0x3240078c1d0172)) (q (w 0x3e0008223001e 0x66443d80d70edd 0x6c00b801900de 0x242fe822306d6) (w 0x3c0ca80b900ea 0x1d408940098002 0x2fc50c8cdd005a 0x3c11180090016)))) (q (q (q (w 0x6c06440098002 0x4111800900ea 0x9c0018b9c8013 0x22001c0010012) (w 0x2f2005c0030022 0xf6c006815500ca 0x269c14281770176 0x5f406c80750016)) (q (w 0x240c2804904c6 0x6ca005c0010006 0x13e4005805d0112 0x124131817d044a) (w 0xc0048185000a 0x1c00440018002 0x2 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h59 h61 h76 h95 h97 h109 h117 h123 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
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
  have good : Claims4 f s2546779 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4057,(R u1 Z9 1),(R u1 Z9 1)⟩,Z960,(R u98 Z1942 98),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z330,Z4154,Z330,Z330⟩,Z1192,(R u34 Z2135 34),Z3613⟩,⟨Z529,Z1394,(R u109 Z2361 109),Z3864⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1656 u95 95) u128 128),Z2793,Z3970⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4075,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),(R Z3229 u128 128)⟩,⟨Z353,Z1223,(R (R Z2196 u47 47) u59 59),Z3661⟩,⟨Z620,Z1438,(R (R Z2459 u47 47) u64 64),Z3911⟩,⟨Z791,Z1763,(R (R Z2910 u119 119) u128 128),Z3987⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4108,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1089 18),Z2043,Z3397⟩,⟨(R u1 Z411 1),Z1280,Z2236,Z3745⟩,⟨(R u109 Z659 109),Z1503,(R u98 (R u82 Z2583 82) 98),(R Z3929 u76 76)⟩,⟨Z823,(R u34 Z1802 34),Z3003,Z4019⟩⟩,⟨⟨⟨Z262,Z4134,Z262,Z262⟩,(R (R Z1155 u31 31) u55 55),Z2068,Z3505⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),(R u109 Z2320 109),Z3823⟩,⟨Z720,Z1540,Z2664,Z3950⟩,⟨(R u82 Z903 82),Z1855,(R u127 (R u123 Z3063 123) 127),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4061,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,(R u98 Z1949 98),(R u61 Z3183 61)⟩,⟨⟨Z334,(R Z4158 u117 117),Z334,Z334⟩,Z1200,(R u98 Z2151 98),Z3618⟩,⟨Z551,Z1401,(R u109 Z2365 109),(R Z3895 u76 76)⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),(R Z2804 u117 117),Z3975⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4079,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,Z2016,Z3321⟩,⟨Z382,Z1227,Z2211,Z3684⟩,⟨Z645,(R u61 Z1457 61),Z2476,Z3915⟩,⟨Z795,Z1777,(R u61 Z2919 61),Z3996⟩⟩,⟨⟨⟨Z194,Z4112,Z194,Z194⟩,(R u82 Z1108 82),Z2047,Z3445⟩,⟨(R u1 Z420 1),Z1288,Z2252,Z3761⟩,⟨Z665,Z1516,Z2604,(R (R Z3935 u76 76) u117 117)⟩,⟨(R Z829 u76 76),(R u34 Z1813 34),Z3015,Z4025⟩⟩,⟨⟨⟨Z302,Z4138,Z302,Z302⟩,Z1167,(R u109 Z2096 109),Z3540⟩,⟨Z472,(R u82 Z1331 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3831⟩,⟨Z724,Z1552,Z2680,Z3957⟩,⟨(R u82 Z910 82),(R u109 Z1887 109),(R (R Z3093 u59 59) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4065,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z982 18),(R (R Z1979 u47 47) u55 55),Z3221⟩,⟨⟨Z341,Z4162,Z341,Z341⟩,Z1212,(R u98 Z2158 98),Z3633⟩,⟨(R Z561 u76 76),Z1407,Z2370,Z3900⟩,⟨Z783,(R u98 Z1735 98),(R (R Z2883 u55 55) u64 64),Z3979⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4093 u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1057,Z2025,Z3328⟩,⟨Z399,Z1248,Z2224,Z3697⟩,⟨Z650,Z1481,(R (R Z2486 u111 111) u128 128),(R Z3919 u76 76)⟩,⟨Z806,Z1782,Z2948,(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4117,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1119 82),Z2054,Z3465⟩,⟨(R u1 Z426 1),(R u18 Z1299 18),Z2261,Z3784⟩,⟨Z690,Z1530,(R (R Z2620 u55 55) u59 59),(R Z3939 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),(R u127 (R u123 Z3049 123) 127),(R Z4029 u117 117)⟩⟩,⟨⟨⟨Z310,(R Z4144 u117 117),Z310,Z310⟩,(R (R Z1180 u95 95) u119 119),(R u109 Z2109 109),Z3559⟩,⟨Z512,(R (R Z1363 u31 31) u59 59),Z2342,Z3848⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2697,Z3961⟩,⟨Z917,(R u34 Z1910 34),(R u123 Z3100 123),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4071,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z998 82),Z1988,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z345,Z4166,Z345,Z345⟩,Z1216,Z2170,Z3641⟩,⟨Z588,Z1421,Z2435,Z3904⟩,⟨Z787,(R u98 Z1742 98),Z2901,Z3983⟩⟩,⟨⟨⟨Z139,Z4101,Z139,Z139⟩,(R Z1074 u117 117),Z2039,Z3339⟩,⟨Z403,Z1267,Z2230,Z3719⟩,⟨(R u109 Z654 109),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),(R Z3924 u76 76)⟩,⟨Z813,(R Z1794 u97 97),Z2990,Z4014⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4121,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1135,Z2058,Z3493⟩,⟨(R u65 Z446 65),(R u18 Z1308 18),(R Z2274 u76 76),Z3792⟩,⟨Z713,Z1535,Z2647,Z3944⟩,⟨(R u18 Z891 18),(R u98 Z1839 98),(R u127 (R u123 Z3056 123) 127),Z4033⟩⟩,⟨⟨⟨Z318,Z4150,Z318,Z318⟩,Z1186,(R u34 Z2125 34),Z3575⟩,⟨Z522,Z1369,(R u109 Z2356 109),Z3860⟩,⟨Z761,Z1649,(R u61 Z2720 61),Z3965⟩,⟨Z948,(R u98 Z1932 98),(R Z3123 u128 128),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4058,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z962,(R u98 Z1943 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z331,Z4155,Z331,Z331⟩,Z1196,(R u34 Z2137 34),Z3614⟩,⟨Z530,Z1397,(R u109 Z2362 109),Z3866⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1657 u95 95) u128 128),Z2794,Z3972⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4076,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),Z3317⟩,⟨Z359,Z1224,(R u123 Z2199 123),Z3670⟩,⟨Z621,(R Z1444 u76 76),(R (R Z2460 u47 47) u64 64),Z3912⟩,⟨Z792,Z1764,(R Z2911 u128 128),Z3988⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4109 u117 117),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1095 18),Z2044,Z3434⟩,⟨(R u1 Z414 1),Z1282,Z2240,Z3756⟩,⟨(R u109 Z660 109),Z1504,(R u98 (R u82 Z2586 82) 98),(R Z3931 u76 76)⟩,⟨(R Z824 u76 76),(R u34 Z1803 34),Z3004,Z4020⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4135,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1156,Z2080,Z3506⟩,⟨Z455,(R u82 Z1325 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3826⟩,⟨Z721,Z1541,Z2670,Z3952⟩,⟨(R u82 Z906 82),Z1868,(R u123 Z3068 123),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z971 18),(R u98 Z1950 98),(R u61 Z3184 61)⟩,⟨⟨Z335,(R Z4159 u117 117),Z335,Z335⟩,Z1202,(R u98 Z2152 98),Z3619⟩,⟨Z555,Z1402,Z2367,Z3896⟩,⟨Z780,(R u34 (R u1 Z1669 1) 34),Z2859,(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4081,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1027,Z2019,Z3324⟩,⟨Z383,Z1228,(R u123 Z2212 123),Z3686⟩,⟨Z646,(R u61 Z1466 61),(R (R Z2482 u111 111) u128 128),Z3916⟩,⟨Z796,Z1778,(R u61 Z2931 61),Z3999⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4113,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),Z2051,Z3460⟩,⟨(R u1 Z421 1),(R u18 Z1290 18),Z2254,Z3762⟩,⟨Z671,Z1527,(R (R Z2615 u55 55) u59 59),(R Z3936 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1814 34),Z3016,Z4026⟩⟩,⟨⟨⟨Z305,Z4139,Z305,Z305⟩,(R Z1176 u95 95),(R u109 Z2097 109),Z3542⟩,⟨Z491,(R u82 Z1332 82),(R (R u109 Z2327 109) u125 125),Z3832⟩,⟨Z735,Z1606,Z2690,Z3958⟩,⟨(R u82 Z912 82),(R u109 Z1893 109),(R (R Z3094 u59 59) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨Z88,Z4067,Z88,Z88⟩,(R u18 Z983 18),(R (R Z1982 u47 47) u55 55),Z3222⟩,⟨⟨Z342,Z4163,Z342,Z342⟩,Z1213,(R u98 Z2160 98),Z3635⟩,⟨(R Z562 u76 76),Z1412,Z2371,Z3901⟩,⟨Z784,(R u98 Z1736 98),(R (R Z2884 u55 55) u64 64),Z3980⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4095,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1063,Z2028,Z3333⟩,⟨Z400,Z1251,Z2226,Z3703⟩,⟨(R u109 Z651 109),Z1490,(R (R Z2537 u97 97) u117 117),(R Z3921 u76 76)⟩,⟨Z807,Z1789,(R u123 Z2954 123),Z4009⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4118,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1120 82),Z2055,Z3467⟩,⟨(R u65 Z434 65),(R u18 Z1303 18),Z2266,Z3787⟩,⟨Z701,Z1532,Z2630,Z3940⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),(R u127 (R u123 Z3050 123) 127),Z4030⟩⟩,⟨⟨⟨Z314,Z4145,Z314,Z314⟩,(R (R Z1181 u95 95) u119 119),(R Z2114 u97 97),Z3560⟩,⟨Z513,(R (R Z1364 u31 31) u59 59),Z2344,Z3849⟩,⟨Z751,(R (R Z1630 u31 31) u64 64),(R u61 Z2705 61),Z3962⟩,⟨Z922,(R u34 Z1911 34),(R u123 Z3101 123),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4072,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z346,Z4167,Z346,Z346⟩,Z1217,(R (R Z2191 u47 47) u59 59),Z3642⟩,⟨Z590,Z1425,(R (R Z2456 u47 47) u64 64),Z3906⟩,⟨Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2906 u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨Z146,Z4103,Z146,Z146⟩,(R Z1075 u117 117),Z2040,Z3352⟩,⟨Z404,Z1268,Z2231,Z3721⟩,⟨Z656,(R Z1498 u125 125),(R u34 (R u18 Z2560 18) 34),(R Z3925 u76 76)⟩,⟨Z817,(R Z1796 u97 97),Z2992,Z4016⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4122,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1151 u31 31) u55 55),Z2060,Z3495⟩,⟨(R u65 Z447 65),(R u82 Z1316 82),(R u109 Z2307 109),Z3794⟩,⟨Z717,Z1536,Z2652,Z3945⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1840 98),(R u127 (R u123 Z3057 123) 127),Z4034⟩⟩,⟨⟨⟨Z320,Z4151,Z320,Z320⟩,Z1187,(R u34 Z2128 34),Z3577⟩,⟨Z524,(R u123 Z1371 123),(R u109 Z2357 109),Z3861⟩,⟨(R Z772 u111 111),(R Z1653 u95 95),Z2753,Z3966⟩,⟨Z949,(R u98 Z1936 98),(R u63 (R u61 Z3125 61) 63),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4059,(R u65 Z24 65),(R u65 Z24 65)⟩,Z964,(R u98 Z1944 98),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z332,Z4156,Z332,Z332⟩,Z1197,(R u98 Z2145 98),Z3616⟩,⟨Z531,Z1399,(R u109 Z2363 109),Z3868⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),Z2799,Z3973⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4077,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1011 82),Z2011,Z3318⟩,⟨Z377,Z1225,Z2200,Z3680⟩,⟨Z632,Z1447,Z2472,(R Z3913 u117 117)⟩,⟨Z793,Z1769,Z2912,Z3993⟩⟩,⟨⟨⟨Z174,Z4110,Z174,Z174⟩,(R u82 Z1103 82),Z2045,Z3437⟩,⟨(R u1 Z415 1),Z1285,Z2242,Z3758⟩,⟨(R u109 Z663 109),Z1512,(R u98 (R u82 Z2587 82) 98),(R Z3933 u76 76)⟩,⟨(R Z825 u76 76),(R u34 Z1811 34),Z3010,Z4022⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4136 u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1158,(R Z2089 u45 45),Z3536⟩,⟨Z460,(R u82 Z1328 82),(R (R u109 Z2324 109) u111 111),Z3829⟩,⟨Z722,Z1542,Z2671,Z3954⟩,⟨(R u82 Z907 82),(R Z1877 u45 45),Z3071,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4063,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z972 18),Z1958,(R u61 Z3187 61)⟩,⟨⟨Z336,(R Z4160 u117 117),Z336,Z336⟩,Z1210,(R u98 Z2154 98),Z3620⟩,⟨Z556,Z1403,Z2368,Z3897⟩,⟨Z781,(R u34 Z1723 34),(R (R Z2880 u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4085,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1039,Z2020,Z3325⟩,⟨Z387,Z1231,(R Z2218 u111 111),Z3688⟩,⟨Z647,Z1478,(R (R Z2484 u111 111) u128 128),Z3917⟩,⟨Z797,Z1779,(R u123 Z2941 123),Z4000⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4115,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),Z2052,Z3463⟩,⟨(R u1 Z423 1),(R u18 Z1293 18),Z2255,Z3763⟩,⟨Z677,Z1528,(R (R Z2616 u55 55) u59 59),(R Z3937 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1815 34),Z3017,Z4027⟩⟩,⟨⟨⟨Z308,Z4140,Z308,Z308⟩,(R (R Z1177 u95 95) u119 119),(R u109 Z2102 109),Z3543⟩,⟨(R (R Z507 u66 66) u76 76),Z1337,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3843⟩,⟨(R (R Z747 u31 31) u47 47),Z1623,Z2691,Z3959⟩,⟨(R u82 Z914 82),(R (R Z1901 u97 97) u117 117),(R (R Z3096 u59 59) u64 64),(R Z4045 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4068,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z986 18),(R (R Z1983 u47 47) u55 55),Z3223⟩,⟨⟨Z343,Z4164,Z343,Z343⟩,Z1214,(R u98 Z2163 98),Z3637⟩,⟨(R Z563 u76 76),Z1413,Z2374,Z3902⟩,⟨Z785,(R u98 Z1737 98),Z2897,Z3981⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4097,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1071 u117 117),Z2031,Z3335⟩,⟨Z401,Z1260,Z2228,Z3706⟩,⟨Z652,(R (R Z1495 u95 95) u125 125),(R Z2538 u97 97),(R Z3922 u76 76)⟩,⟨Z811,Z1790,(R Z2963 u125 125),Z4011⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4119 u117 117),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1121 82),Z2056,Z3488⟩,⟨(R u65 Z441 65),(R u18 Z1305 18),(R Z2272 u76 76),Z3789⟩,⟨Z705,Z1533,(R u123 Z2640 123),Z3942⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),(R u127 (R u123 Z3051 123) 127),Z4031⟩⟩,⟨⟨⟨Z315,Z4147,Z315,Z315⟩,Z1182,Z2117,Z3561⟩,⟨Z518,(R (R Z1366 u31 31) u59 59),Z2345,Z3854⟩,⟨Z752,(R (R Z1631 u31 31) u64 64),(R u61 Z2708 61),Z3963⟩,⟨Z935,(R u34 Z1916 34),(R u123 Z3106 123),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4073,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1007 82),(R Z2006 u111 111),(R (R Z3227 u125 125) u128 128)⟩,⟨Z347,Z1218,(R (R Z2193 u47 47) u59 59),Z3649⟩,⟨Z618,Z1427,(R Z2457 u47 47),Z3907⟩,⟨Z789,Z1746,(R (R Z2907 u119 119) u128 128),Z3985⟩⟩,⟨⟨⟨Z158,Z4105,Z158,Z158⟩,(R u18 Z1081 18),Z2041,Z3359⟩,⟨Z405,Z1273,Z2233,Z3722⟩,⟨(R u109 Z657 109),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),(R Z3926 u76 76)⟩,⟨Z818,Z1799,Z2997,Z4017⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4123,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1153 u31 31) u55 55),Z2064,Z3496⟩,⟨(R u65 Z449 65),(R u82 Z1319 82),(R u109 Z2309 109),Z3799⟩,⟨Z718,Z1538,Z2655,Z3946⟩,⟨(R u82 Z901 82),Z1850,(R u127 (R u123 Z3061 123) 127),Z4035⟩⟩,⟨⟨⟨Z328,Z4152,Z328,Z328⟩,Z1190,(R u34 Z2131 34),Z3578⟩,⟨Z525,(R u123 Z1383 123),(R u109 Z2358 109),Z3862⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1654 u95 95) u128 128),Z2755,Z3967⟩,⟨Z950,(R u98 Z1937 98),(R u63 (R u61 Z3126 61) 63),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4060 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R u98 Z1948 98),Z3177⟩,⟨⟨Z333,Z4157,Z333,Z333⟩,Z1199,(R u98 Z2148 98),Z3617⟩,⟨Z550,Z1400,(R u109 Z2364 109),Z3881⟩,⟨Z778,(R u34 (R u1 Z1666 1) 34),(R Z2802 u117 117),Z3974⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4078,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1012 82),Z2013,Z3319⟩,⟨Z378,Z1226,(R u123 Z2210 123),Z3683⟩,⟨(R Z643 u45 45),(R u61 Z1454 61),Z2474,Z3914⟩,⟨Z794,Z1770,(R u61 Z2918 61),Z3995⟩⟩,⟨⟨⟨Z186,Z4111,Z186,Z186⟩,(R u82 Z1107 82),Z2046,Z3439⟩,⟨(R u1 Z417 1),Z1287,Z2250,Z3760⟩,⟨(R u109 Z664 109),Z1514,Z2594,(R Z3934 u76 76)⟩,⟨(R Z826 u76 76),(R u34 Z1812 34),Z3013,Z4023⟩⟩,⟨⟨⟨Z300,Z4137,Z300,Z300⟩,Z1161,(R u109 Z2091 109),Z3539⟩,⟨Z471,(R u82 Z1329 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3830⟩,⟨Z723,Z1545,Z2679,(R Z3956 u117 117)⟩,⟨(R u82 Z909 82),(R u109 Z1880 109),(R (R Z3092 u59 59) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z981 18),Z1965,Z3220⟩,⟨⟨Z340,(R Z4161 u117 117),Z340,Z340⟩,Z1211,(R u98 Z2157 98),Z3632⟩,⟨Z557,Z1404,Z2369,Z3899⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),(R (R Z2881 u55 55) u64 64),Z3978⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4091,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1051,Z2021,Z3327⟩,⟨Z395,Z1235,Z2223,Z3690⟩,⟨(R u109 Z648 109),Z1479,(R (R Z2485 u111 111) u128 128),(R Z3918 u76 76)⟩,⟨Z805,Z1781,(R u123 Z2942 123),(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4116,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),Z2053,Z3464⟩,⟨(R u1 Z424 1),(R u18 Z1297 18),Z2257,Z3764⟩,⟨Z678,Z1529,(R (R Z2619 u55 55) u59 59),(R Z3938 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),(R u127 (R u123 Z3045 123) 127),Z4028⟩⟩,⟨⟨⟨Z309,(R Z4143 u117 117),Z309,Z309⟩,(R (R Z1179 u95 95) u119 119),(R u109 Z2103 109),Z3553⟩,⟨(R (R Z509 u66 66) u76 76),Z1341,Z2329,Z3847⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2692,Z3960⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,(R u123 Z3099 123),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4070,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z997 82),(R (R Z1984 u47 47) u55 55),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z344,Z4165,Z344,Z344⟩,Z1215,Z2166,Z3639⟩,⟨Z574,Z1414,Z2381,Z3903⟩,⟨Z786,(R u98 Z1739 98),Z2898,Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4099,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1072 u117 117),Z2034,Z3337⟩,⟨Z402,Z1262,Z2229,Z3716⟩,⟨(R u109 Z653 109),(R (R Z1496 u95 95) u125 125),(R (R Z2539 u97 97) u117 117),(R Z3923 u76 76)⟩,⟨Z812,Z1791,Z2965,Z4012⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1129,Z2057,Z3489⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),(R Z2273 u76 76),Z3791⟩,⟨Z706,Z1534,(R Z2643 u119 119),Z3943⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),(R u127 (R u123 Z3055 123) 127),Z4032⟩⟩,⟨⟨⟨Z317,Z4148,Z317,Z317⟩,Z1184,(R u34 Z2122 34),Z3572⟩,⟨Z519,(R (R Z1367 u31 31) u59 59),(R Z2354 u45 45),Z3858⟩,⟨Z755,Z1643,(R u61 Z2709 61),Z3964⟩,⟨Z940,(R u34 Z1922 34),Z3111,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4074 u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1008 82),(R (R Z2008 u111 111) u119 119),(R Z3228 u125 125)⟩,⟨Z349,Z1222,(R (R Z2195 u47 47) u59 59),Z3651⟩,⟨Z619,Z1433,(R (R Z2458 u47 47) u64 64),Z3909⟩,⟨Z790,Z1751,(R (R Z2909 u119 119) u128 128),Z3986⟩⟩,⟨⟨⟨Z159,Z4106,Z159,Z159⟩,(R u18 Z1087 18),Z2042,Z3395⟩,⟨Z406,Z1274,Z2235,Z3724⟩,⟨Z658,Z1500,(R u98 (R u82 Z2577 82) 98),(R Z3928 u76 76)⟩,⟨Z819,(R u34 Z1800 34),Z2998,Z4018⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4133,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1154 u31 31) u55 55),Z2067,Z3500⟩,⟨(R u65 Z450 65),(R u82 Z1322 82),(R u109 Z2311 109),Z3817⟩,⟨Z719,Z1539,Z2656,Z3949⟩,⟨(R u82 Z902 82),Z1852,(R u127 (R u123 Z3062 123) 127),Z4036⟩⟩,⟨⟨⟨Z329,(R Z4153 u117 117),Z329,Z329⟩,Z1191,(R u34 Z2134 34),Z3579⟩,⟨Z528,(R Z1388 u95 95),(R u109 Z2359 109),Z3863⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1655 u95 95) u128 128),Z2778,Z3969⟩,⟨Z951,(R u98 Z1938 98),(R u63 (R u61 Z3128 61) 63),Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
