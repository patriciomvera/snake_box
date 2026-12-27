import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2209567 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 178126521466952) (lf 62129722712109) (lf 138555109113976)) (node (lf 204823) (lf 15906513101) (lf 16712106216) (lf 204823)) (node (lf 1417385) (lf 1761367) (lf 3227973) (lf 1417385)) (node (lf 1466419) (lf 778319) (lf 3539327) (lf 1466419))) (node (node (lf 13356032135) (lf 118211393151111) (lf 13577380161132188991568) (lf 13356032135)) (node (lf 6789122479188201341064) (lf 114363102478478) (lf 25636634718) (lf 6789122479188201341064)) (node (lf 11879653543) (lf 66526963769429) (lf 3490135) (lf 11879653543)) (node (lf 16443154611) (lf 194620672491619) (lf 119856968712216) (lf 16443154611))) (node (node (lf 11476885643) (lf 1663051) (lf 134706483716307) (lf 11476885643)) (node (lf 119857237680274) (lf 1080978823360118984) (lf 3514795) (lf 119857237680274)) (node (lf 129204227498123) (lf 68725987057755) (lf 3457383) (lf 129204227498123)) (node (lf 11511308765289616048152) (lf 127558852591782) (lf 123159127523406) (lf 11511308765289616048152))) (node (node (lf 5570256915) (lf 129206509461643) (lf 139104664576181) (lf 5570256915)) (node (lf 2214780943) (lf 133605092909203) (lf 3408183) (lf 2214780943)) (node (lf 8707709976289488486540) (lf 123709890863261) (lf 3408249) (lf 8707709976289488486540)) (node (lf 8389107741) (lf 1117020816129196200) (lf 126458870415456) (lf 8389107741)))) (node (node (node (lf 9799024774) (lf 14228750536) (lf 132507057873101) (lf 9799024774)) (node (lf 5838659603) (lf 8707854109071898132620) (lf 2072701) (lf 5838659603)) (node (lf 1368103) (lf 12617996332616565440534) (lf 3244363) (lf 1368103)) (node (lf 133602810945683) (lf 106390194929471084095537232) (lf 1753174) (lf 133602810945683))) (node (node (lf 109962438189190) (lf 1035941177416278150) (lf 132507057856689) (lf 109962438189190)) (node (lf 828750302635278472) (lf 53331750412365) (lf 8658034801) (lf 828750302635278472)) (node (lf 12416589993) (lf 12765570287955625001034) (lf 3490139) (lf 12416589993)) (node (lf 16443220149) (lf 15705358563) (lf 131951596797976) (lf 16443220149))) (node (node (lf 95118293049483) (lf 58829979639883) (lf 134156727894226) (lf 95118293049483)) (node (lf 103914386186389) (lf 1728595) (lf 3408159) (lf 103914386186389)) (node (lf 4094009387) (lf 123709890978005) (lf 3457387) (lf 4094009387)) (node (lf 16711622825) (lf 13282196226605859799080) (lf 133054732320846) (lf 16711622825))) (node (node (lf 14161191059) (lf 1053962173263995018) (lf 1135043461982863572) (lf 14161191059)) (node (lf 1288081172622131214) (lf 1089990970819895442) (lf 3178809) (lf 1288081172622131214)) (node (lf 2886000655) (lf 9298167940976811344076) (lf 3219847) (lf 2886000655)) (node (lf 12684992669) (lf 1630362445917470762) (lf 136354475212896) (lf 12684992669)))) (node (node (node (lf 10134560903) (lf 12027736546106405347334) (lf 139104396091597) (lf 10134560903)) (node (lf 118207768879239) (lf 12322848423588720623686) (lf 14020102025498287898684) (lf 118207768879239)) (node (lf 11275657350) (lf 14430126230) (lf 3440975) (lf 11275657350)) (node (lf 1482805) (lf 123709890896033) (lf 1917034) (lf 1482805))) (node (node (lf 2885902347) (lf 5973352521) (lf 132506990739632) (lf 2885902347)) (node (lf 6107144219) (lf 123709085573325) (lf 3187075) (lf 6107144219)) (node (lf 15637881001) (lf 121510733439179) (lf 3375457) (lf 15637881001)) (node (lf 170428060811302) (lf 1612345848116297798) (lf 119857237147676) (lf 170428060811302))) (node (node (lf 1171471) (lf 120410416455883) (lf 2007157) (lf 1171471)) (node (lf 6936696433977169445004) (lf 12470512451469814947858) (lf 3522847) (lf 6936696433977169445004)) (node (lf 12684992683) (lf 139103053766869) (lf 3375473) (lf 12684992683)) (node (lf 3422904347) (lf 136904835915977) (lf 126458199326806) (lf 3422904347))) (node (node (lf 14161240211) (lf 7315497035) (lf 1135043461982617780) (lf 14161240211)) (node (lf 6509830173) (lf 6241853525) (lf 3473723) (lf 6509830173)) (node (lf 166029074677774) (lf 6510338139) (lf 3441021) (lf 166029074677774)) (node (lf 1135011022027194524) (lf 129758144512202) (lf 136354877866086) (lf 1135011022027194524)))) (node (node (node (lf 11208351879) (lf 113812943986823) (lf 1135037413930401964) (lf 11208351879)) (node (lf 117657878806662) (lf 114912858300615) (lf 139104597410012) (lf 117657878806662)) (node (lf 3825541159) (lf 53332287348809) (lf 3162451) (lf 3825541159)) (node (lf 7852236853) (lf 123709823778976) (lf 2064508) (lf 7852236853))) (node (node (lf 13624254603) (lf 15638077641) (lf 1666395641519816786) (lf 13624254603)) (node (lf 221195) (lf 132506252353743) (lf 3293443) (lf 221195)) (node (lf 368683) (lf 120960977551514) (lf 3162467) (lf 368683)) (node (lf 1515577) (lf 128108608643271) (lf 131951865233436) (lf 1515577))) (node (node (lf 9597698182) (lf 120410282221707) (lf 139104933028083) (lf 9597698182)) (node (lf 8117414155484147122316) (lf 133605361361107) (lf 3440943) (lf 8117414155484147122316)) (node (lf 15906250925) (lf 139103053766813) (lf 3539315) (lf 15906250925)) (node (lf 172626681348122) (lf 136905372803241) (lf 128657491050586) (lf 172626681348122))) (node (node (lf 117108525703317) (lf 14832738507) (lf 13872528070710125199416) (lf 117108525703317)) (node (lf 15100813469) (lf 14295916693) (lf 3309885) (lf 15100813469)) (node (lf 1369155862660481064) (lf 6376087631) (lf 3408255) (lf 1369155862660481064)) (node (lf 1515681) (lf 1062978719843958954) (lf 138554169589866) (lf 1515681))))) (node (node (node (node (lf 1138823) (lf 1679561) (lf 68726792478765) (lf 1138823)) (node (lf 5838675991) (lf 14027432077) (lf 136905574121656) (lf 5838675991)) (node (lf 1482921) (lf 12617996333166656897094) (lf 3342661) (lf 1482921)) (node (lf 434227) (lf 1843297) (lf 1245208) (lf 434227))) (node (node (lf 92919001325703) (lf 127007486173319) (lf 13577380161132188794928) (lf 92919001325703)) (node (lf 720660063086346376) (lf 114363102445710) (lf 8658067577) (lf 720660063086346376)) (node (lf 12416524455) (lf 66526963769417) (lf 3359067) (lf 12416524455)) (node (lf 12685090997) (lf 194621209362531) (lf 123155503644696) (lf 12685090997))) (node (node (lf 13624369291) (lf 50033081294923) (lf 134706483716275) (lf 13624369291)) (node (lf 119857237680266) (lf 1080987069898670284) (lf 3547567) (lf 119857237680266)) (node (lf 11544125578) (lf 53332555816989) (lf 3539303) (lf 11544125578)) (node (lf 12416622745) (lf 127008761233574) (lf 126457662455886) (lf 12416622745))) (node (node (lf 10134659219) (lf 129207314768011) (lf 139104933028053) (lf 10134659219)) (node (lf 1812127759) (lf 133605361344659) (lf 3424567) (lf 1812127759)) (node (lf 3288686631) (lf 139103322218653) (lf 3424633) (lf 3288686631)) (node (lf 11658900734476825231388) (lf 1117024664621220008) (lf 128657893703776) (lf 11658900734476825231388)))) (node (node (node (lf 1543626759) (lf 1630279) (lf 132507057873069) (lf 1543626759)) (node (lf 188423) (lf 1695823) (lf 14020102025498824900700) (lf 188423)) (node (lf 335911) (lf 118211661586583) (lf 3342667) (lf 335911)) (node (lf 12081062034) (lf 106390194929471084095537184) (lf 1785946) (lf 12081062034))) (node (node (lf 1812062219) (lf 1035945575462789254) (lf 132507057660081) (lf 1812062219)) (node (lf 828750302635262088) (lf 53331750412361) (lf 8658034785) (lf 828750302635262088)) (node (lf 11879653513) (lf 12765570287955625000986) (lf 3539291) (lf 11879653513)) (node (lf 9002857885867424759956) (lf 16242229475) (lf 136349643374616) (lf 9002857885867424759956))) (node (node (lf 112710479093899) (lf 12175256455500821782538) (lf 134156727894194) (lf 112710479093899)) (node (lf 103914386137229) (lf 63228026216531) (lf 3440927) (lf 103914386137229)) (node (lf 4094042157) (lf 123709890977997) (lf 3539307) (lf 4094042157)) (node (lf 16711622809) (lf 136905372803303) (lf 136353267253326) (lf 16711622809))) (node (node (lf 12013723795) (lf 1679437) (lf 1135043461982863540) (lf 12013723795)) (node (lf 1288081172219478030) (lf 5973385299) (lf 3309881) (lf 1288081172219478030)) (node (lf 166029477363750) (lf 8265136760400524181660) (lf 3375485) (lf 166029477363750)) (node (lf 16980091053) (lf 1630362445917274154) (lf 138553498501216) (lf 16980091053)))) (node (node (node (lf 11208302727) (lf 12027736550504451858438) (lf 139104396091565) (lf 11208302727)) (node (lf 83573018345606) (lf 12322848423588720623630) (lf 139104664527069) (lf 83573018345606)) (node (lf 15436406918) (lf 118211594469526) (lf 3457359) (lf 15436406918)) (node (lf 3825639475) (lf 15101296848) (lf 1966192) (lf 3825639475))) (node (node (lf 9597722763) (lf 14027399367) (lf 132506990543024) (lf 9597722763)) (node (lf 6107144219) (lf 132505178595533) (lf 3195139) (lf 6107144219)) (node (lf 15637749897) (lf 120960977617098) (lf 3490145) (lf 15637749897)) (node (lf 170428060811286) (lf 1612345848116297766) (lf 123155772080156) (lf 170428060811286))) (node (node (lf 122891) (lf 129206509478091) (lf 68727597867123) (lf 122891)) (node (lf 8117288054694580748428) (lf 12470512453668838203410) (lf 3178789) (lf 8117288054694580748428)) (node (lf 11611234445) (lf 121510733455517) (lf 3482023) (lf 11611234445)) (node (lf 172627352502314) (lf 136904835915945) (lf 136353804124246) (lf 172627352502314))) (node (node (lf 14161436819) (lf 6241787981) (lf 2039929) (lf 14161436819)) (node (lf 6509830169) (lf 7852466261) (lf 3506491) (lf 6509830169)) (node (lf 1450033) (lf 6510338127) (lf 3539325) (lf 1450033)) (node (lf 1548473) (lf 129758144512170) (lf 138553901154406) (lf 1548473)))) (node (node (node (lf 13355835527) (lf 127008023060679) (lf 1135039063399170220) (lf 13355835527)) (node (lf 84122774184073) (lf 114912858267791) (lf 139104597409980) (lf 84122774184073)) (node (lf 3825606697) (lf 66526963769431) (lf 3277139) (lf 3825606697)) (node (lf 12416622771) (lf 15101198496) (lf 85772107743256) (lf 12416622771))) (node (node (lf 10403045515) (lf 14027399305) (lf 1666395641519816754) (lf 10403045515)) (node (lf 745499) (lf 132506252353741) (lf 3326211) (lf 745499)) (node (lf 7181017131) (lf 120410617757850) (lf 3309923) (lf 7181017131)) (node (lf 8120639541) (lf 127558852821190) (lf 136349911810076) (lf 8120639541))) (node (node (lf 13825597578) (lf 129206375243915) (lf 136905641320661) (lf 13825597578)) (node (lf 8117414157133615890572) (lf 133604958691475) (lf 3457327) (lf 8117414157133615890572)) (node (lf 12684992653) (lf 139103322218709) (lf 3309941) (lf 12684992653)) (node (lf 1548349) (lf 132506789159081) (lf 131956025983066) (lf 1548349))) (node (node (lf 954862087250813074) (lf 15906480331) (lf 13872528070710125068344) (lf 954862087250813074)) (node (lf 15100813465) (lf 16443482325) (lf 3350935) (lf 15100813465)) (node (lf 16174686381) (lf 778331) (lf 3441023) (lf 16174686381)) (node (lf 1450145) (lf 129207784521898) (lf 136355548954736) (lf 1450145))))) (node (node (node (node (lf 1204359) (lf 1745097) (lf 13429788191944845393964) (lf 1204359)) (node (lf 5838675991) (lf 15906611405) (lf 16712106168) (lf 5838675991)) (node (lf 1482925) (lf 12617996333166656897046) (lf 3211591) (lf 1482925)) (node (lf 417811) (lf 53332555800609) (lf 1277980) (lf 417811))) (node (node (lf 110511187370119) (lf 127008023044231) (lf 13577380161131920359472) (lf 110511187370119)) (node (lf 828750302635278484) (lf 113813011087502) (lf 8658067569) (lf 828750302635278484)) (node (lf 11342766217) (lf 66526963769369) (lf 3391835) (lf 11342766217)) (node (lf 12416622741) (lf 194621209395299) (lf 126454038577176) (lf 12416622741))) (node (node (lf 13624500363) (lf 58829174317131) (lf 134706483585203) (lf 13624500363)) (node (lf 119857170497674) (lf 1080987069898670280) (lf 3383707) (lf 119857170497674)) (node (lf 15704883371) (lf 68725718605853) (lf 3178857) (lf 15704883371)) (node (lf 16711622837) (lf 1908841) (lf 128656685744206) (lf 16711622837))) (node (node (lf 10403094675) (lf 981897982156300426) (lf 139104933028021) (lf 10403094675)) (node (lf 1288081172622163990) (lf 981902380739747986) (lf 3506487) (lf 1288081172622163990)) (node (lf 3288686607) (lf 139103053717661) (lf 3449251) (lf 3288686607)) (node (lf 12685058205) (lf 1925227) (lf 131956428636256) (lf 12685058205)))) (node (node (node (lf 2617368583) (lf 47834058006599) (lf 139104127639757) (lf 2617368583)) (node (lf 712727) (lf 44535523139599) (lf 14020102025498824900668) (lf 712727)) (node (lf 319495) (lf 14430126278) (lf 3359055) (lf 319495)) (node (lf 16241819827) (lf 106390194929471084095471648) (lf 1835104) (lf 16241819827))) (node (node (lf 2885804043) (lf 5436416071) (lf 132506789224625) (lf 2885804043)) (node (lf 1269787) (lf 62128917192783) (lf 8657969249) (lf 1269787)) (node (lf 15637815465) (lf 12765570287955624935450) (lf 3342685) (lf 15637815465)) (node (lf 3825623063) (lf 16242262243) (lf 138548666662936) (lf 3825623063))) (node (node (lf 112711552966797) (lf 12175328513094859710474) (lf 134156727763122) (lf 112711552966797)) (node (lf 121506572181645) (lf 50033618214931) (lf 3473695) (lf 121506572181645)) (node (lf 7315267629) (lf 139103322218715) (lf 3244397) (lf 7315267629)) (node (lf 4094058523) (lf 132506789404873) (lf 138552290541646) (lf 4094058523))) (node (node (lf 14161207443) (lf 5436448843) (lf 1117027414004367540) (lf 14161207443)) (node (lf 1318945) (lf 6241820755) (lf 3359035) (lf 1318945)) (node (lf 166029477363726) (lf 9298154428528259072156) (lf 3391869) (lf 166029477363726)) (node (lf 16980091037) (lf 1630361895557480490) (lf 128658296356966) (lf 16980091037)))) (node (node (node (lf 13355786375) (lf 118211393167559) (lf 132507057627309) (lf 13355786375)) (node (lf 117657945956498) (lf 12322848423588720590862) (lf 139104664527037) (lf 117657945956498)) (node (lf 1384489) (lf 14430027926) (lf 3490127) (lf 1384489)) (node (lf 4094107701) (lf 123709823778976) (lf 1982578) (lf 4094107701))) (node (node (lf 10403029131) (lf 15638012103) (lf 132506722107568) (lf 10403029131)) (node (lf 221203) (lf 123709085573321) (lf 3227907) (lf 221203)) (node (lf 8560118009301034123400) (lf 990912328639266970) (lf 3514795) (lf 8560118009301034123400)) (node (lf 170428060712982) (lf 1612345848116068390) (lf 126454307012636) (lf 170428060712982))) (node (node (lf 122887) (lf 113813212455051) (lf 66528306159669) (lf 122887)) (node (lf 8117414157133615939732) (lf 120410953392339) (lf 3309861) (lf 8117414157133615939732)) (node (lf 15906218155) (lf 139103053766861) (lf 3391859) (lf 15906218155)) (node (lf 172627352502298) (lf 128108608430249) (lf 123159932829786) (lf 172627352502298))) (node (node (lf 86321931657363) (lf 7315628109) (lf 66528306077753) (lf 86321931657363)) (node (lf 10805813401) (lf 14832804051) (lf 3522875) (lf 10805813401)) (node (lf 7583703085) (lf 794719) (lf 3359103) (lf 7583703085)) (node (lf 1548449) (lf 1062978719843958954) (lf 131957099724906) (lf 1548449)))) (node (node (node (lf 11208417415) (lf 118210990497927) (lf 1974385) (lf 11208417415)) (node (lf 101715094462613) (lf 114363102478534) (lf 139104597278908) (lf 101715094462613)) (node (lf 7046832169) (lf 53332287348761) (lf 3342675) (lf 7046832169)) (node (lf 12685058227) (lf 1859683) (lf 113259898847256) (lf 12685058227))) (node (node (lf 11476787339) (lf 15638012041) (lf 1666395641519685682) (lf 11476787339)) (node (lf 120407060603027) (lf 132506252353737) (lf 3449251) (lf 120407060603027)) (node (lf 352267) (lf 1810525) (lf 3342691) (lf 352267)) (node (lf 8120639529) (lf 127558852821158) (lf 117661569302606) (lf 8120639529))) (node (node (lf 13825597574) (lf 129207314800843) (lf 136905641320629) (lf 13825597574)) (node (lf 2214813719) (lf 133605361377491) (lf 3522863) (lf 2214813719)) (node (lf 15906349229) (lf 123709890928797) (lf 3252619) (lf 15906349229)) (node (lf 8389107765) (lf 1117024664621465768) (lf 136354072559706) (lf 8389107765))) (node (node (lf 954862087519248530) (lf 13758980237) (lf 13872528070709319761976) (lf 954862087519248530)) (node (lf 434217) (lf 14832803989) (lf 3547567) (lf 434217)) (node (lf 16174686377) (lf 6376054863) (lf 3473791) (lf 16174686377)) (node (lf 103366442483872) (lf 1941613) (lf 138554572243056) (lf 103366442483872))))) (node (node (node (node (lf 1204363) (lf 1745101) (lf 139104396091627) (lf 1204363)) (node (lf 188435) (lf 14832738445) (lf 16712007864) (lf 188435)) (node (lf 12081004712) (lf 12617996333166656798742) (lf 3342663) (lf 12081004712)) (node (lf 942131) (lf 53332555735073) (lf 1687630) (lf 942131))) (node (node (lf 110512261243017) (lf 963883583378350214) (lf 132507057856721) (lf 110512261243017)) (node (lf 828746454143238280) (lf 1712209) (lf 8658067553) (lf 828746454143238280)) (node (lf 15637749927) (lf 1794139) (lf 3473755) (lf 15637749927)) (node (lf 16443187381) (lf 133606435250403) (lf 128653061865496) (lf 16443187381))) (node (node (lf 7453250302387237781643) (lf 58829979623499) (lf 133605898215603) (lf 7453250302387237781643)) (node (lf 1286173) (lf 1080987069898653896) (lf 3359007) (lf 1286173)) (node (lf 15704875146) (lf 105181121517887267174711324) (lf 3391851) (lf 15704875146)) (node (lf 12416524441) (lf 66528037642343) (lf 131955220676686) (lf 12416524441))) (node (node (lf 12013707411) (lf 1053955576194228362) (lf 139104664330421) (lf 12013707411)) (node (lf 1288081172622163982) (lf 1089988771796639890) (lf 3522871) (lf 1288081172622163982)) (node (lf 3288653839) (lf 139103053652125) (lf 3187075) (lf 3288653839)) (node (lf 16980091061) (lf 58830516477995) (lf 133055940280416) (lf 16980091061)))) (node (node (node (lf 4764852231) (lf 56630687948871) (lf 139104127639725) (lf 4764852231)) (node (lf 118207768879251) (lf 44535523106831) (lf 14020102025498824769596) (lf 118207768879251)) (node (lf 843815) (lf 118211594469526) (lf 3408207) (lf 843815)) (node (lf 16241811602) (lf 106390194929471083827036192) (lf 1884262) (lf 16241811602))) (node (node (lf 5033287691) (lf 7047028807) (lf 132506990739664) (lf 5033287691)) (node (lf 237595) (lf 62128917192781) (lf 3162371) (lf 237595)) (node (lf 12416524425) (lf 12765570287405265141786) (lf 3318163) (lf 12416524425)) (node (lf 3422871575) (lf 1892455) (lf 113260167282716) (lf 3422871575))) (node (node (lf 112161729912970) (lf 12175328519691929477130) (lf 133605831098546) (lf 112161729912970)) (node (lf 121508719730837) (lf 12470404365078758055954) (lf 3490079) (lf 121508719730837)) (node (lf 11879686315) (lf 123709890977949) (lf 3285391) (lf 11879686315)) (node (lf 4093992987) (lf 132506789404841) (lf 123159664394326) (lf 4093992987))) (node (node (lf 12013756563) (lf 6241755211) (lf 1135041812513849524) (lf 12013756563)) (node (lf 2214830105) (lf 7852433491) (lf 3391803) (lf 2214830105)) (node (lf 166029477330958) (lf 9298167940976408625308) (lf 3416479) (lf 166029477330958)) (node (lf 139100905971869) (lf 130307900137643) (lf 131956831289446) (lf 139100905971869)))) (node (node (node (lf 10134610055) (lf 127007486189767) (lf 1080994218401956012) (lf 10134610055)) (node (lf 117657945956486) (lf 12322848423038629232654) (lf 139104664395965) (lf 117657945956486)) (node (lf 3288670247) (lf 53332287348821) (lf 3539279) (lf 3288670247)) (node (lf 7852204085) (lf 15101296800) (lf 2031736) (lf 7852204085))) (node (node (lf 11476770955) (lf 13490512009) (lf 1990771) (lf 11476770955)) (node (lf 6107127827) (lf 132505178595529) (lf 3260675) (lf 6107127827)) (node (lf 1400875) (lf 120960977617050) (lf 3539297) (lf 1400875)) (node (lf 170427658059798) (lf 1612345298024710182) (lf 128653330300956) (lf 170427658059798))) (node (node (lf 647183) (lf 129207314784459) (lf 13724936101522781667380) (lf 647183)) (node (lf 8117414157133615939724) (lf 133605092925651) (lf 3408175) (lf 8117414157133615939724)) (node (lf 11879686285) (lf 121510733389981) (lf 3424627) (lf 11879686285)) (node (lf 172627352436762) (lf 136905372803273) (lf 126458467762266) (lf 172627352436762))) (node (node (lf 99516339658901) (lf 14027432139) (lf 13872528070710125199448) (lf 99516339658901)) (node (lf 123705863938201) (lf 16443416787) (lf 3178813) (lf 123705863938201)) (node (lf 7583703081) (lf 6376087639) (lf 3383707) (lf 7583703081)) (node (lf 1515697) (lf 129758144315562) (lf 136355146301546) (lf 1515697)))) (node (node (node (lf 13355901063) (lf 127008023109831) (lf 70926083956785) (lf 13355901063)) (node (lf 101715094462601) (lf 936862535504150670) (lf 139104060407996) (lf 101715094462601)) (node (lf 7046897705) (lf 66526426882073) (lf 3424599) (lf 7046897705)) (node (lf 12148170901) (lf 63229100089443) (lf 117657945423896) (lf 12148170901))) (node (node (lf 13624270987) (lf 1044949476249747592) (lf 1666395090623021106) (lf 13624270987)) (node (lf 120407060603019) (lf 1008921229322191048) (lf 3482023) (lf 120407060603019)) (node (lf 876587) (lf 53332555817037) (lf 3424615) (lf 876587)) (node (lf 8120639513) (lf 1044962122311188646) (lf 119860592590926) (lf 8120639513))) (node (node (lf 5570224147) (lf 120410416439435) (lf 139104664576213) (lf 5570224147)) (node (lf 2214813711) (lf 120410953375891) (lf 3178801) (lf 2214813711)) (node (lf 15906218125) (lf 139103322218701) (lf 3375481) (lf 15906218125)) (node (lf 8389107757) (lf 1080992019110232232) (lf 138553095848026) (lf 8389107757))) (node (node (lf 1237015) (lf 14832771277) (lf 136905641238713) (lf 1237015)) (node (lf 160532187676712) (lf 1098999269653364884) (lf 3178821) (lf 160532187676712)) (node (lf 131953275011240) (lf 778327) (lf 3506559) (lf 131953275011240)) (node (lf 630857) (lf 68727060930667) (lf 136355683172466) (lf 630857))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa4615683730521 0x180e15282330541 0x131a302c0910011 0x159426c44c78aee) (w 0x392304c53f0c0f 0x15942b1460b8176 0x18361d383ba8ac7 0x175a307c3c708ed)) (q (w 0x131c29846118176 0x13142ba84a08c27 0x18562bb8530898b 0x14c430bc5770ae9) (w 0xe3e1c786198942 0x1502276c57709d9 0x157a2a0c3b7097e 0x183c25086178c2e))) (q (q (w 0x186e12e83328c1f 0xa8a30ec12707c5 0x15dc2a8461f802e 0x95410446218aea) (w 0x188e26184d084ab 0x1014280855d0a99 0x43c0b544058402 0x15362bf84a08a03)) (q (w 0x134425084c30b01 0x136c2a984cc89a3 0x189e04883148c4b 0x5b2314c0bb01cd) (w 0x87c2c7462b827e 0x8cc18a462d8b12 0x8a415982088c5f 0x66c0c546318466)))) (q (q (q (w 0x18d6203842e8c67 0x41a31bc1ed01ad 0xae41cd46398386 0x18f629a85328c77) (w 0xe6a289c5530a25 0x14d428a463f857a 0x19060f381068a2b 0xe3225ec4bd09c5)) (q (w 0x2fc00446138c26 0x15dc29140bd817a 0x190e26084f28a47 0x1324322c56f09dd) (w 0x190e32185288c8f 0x822324c5230ad5 0xd7c1ad864b856a 0xa72326c3970736))) (q (q (w 0xd2c325464f843e 0x15ee2bd84a08c97 0x19461af835b0411 0xce2329c1c70c71) (w 0xc3232ac35504a2 0x12fc26d465785ba 0x19660dc81b4897f 0x30606180070181)) (q (w 0x1392061c2b10411 0x159428f44e58982 0x196e25e84ca8a3f 0x128426d85530af9) (w 0x137232ec16f09b7 0xd5410444dd8986 0x197e2b7856c86ab 0xe32267c4c1099d))))) (q (q (q (q (w 0x802260c4c10a66 0x71c083453389fe 0x198e12f83388cc3 0x112a332c4590909) (w 0xe9c1f9466788b2 0x14c42bb850c8cd3 0x15de15e86508a1b 0xa8a335c56f0a49)) (q (w 0x1164240466d843e 0x129c25185e88cdf 0x12a425685e88ce3 0x138e30384e28ce7) (w 0xa8c14e803f00b1 0x14462b285108c0f 0xed233ac25f0665 0xd5c0694677878e))) (q (q (w 0x178425585f08cf3 0x18c631884348cf7 0x19f609081270869 0x10cc218823907c1) (w 0x1a0605785b48cff 0x3a22bfc5350afd 0x12ac2fd468389a2 0xeb2339c6730bca)) (q (w 0x106a342c04307ee 0x88c15146878502 0x78409f81d68447 0x155e2b285568d13) (w 0x1062345c27704d1 0x1a3621a84310502 0xa04347c3e10869 0x1a4633f84190406)))) (q (q (q (w 0x175a349c2d5061d 0x15bc2704695821e 0xdd42c646978aaa 0x1a6e15382a28d33) (w 0x11e4245865f0ac1 0x1a760a781068ac3 0x5c2094c129020d 0x159c25744e389c6)) (q (w 0x3fc00084d30d3f 0x15562b785548d43 0x5c234bc6970365 0x12bc00046a3827e) (w 0x8cc11544af8962 0x1a9600f82a28963 0x12c615284b10541 0x13be277856f09ad))) (q (q (w 0x13d2353c2b70411 0x13b42b544c38986 0x13d612e82a489db 0x10c42198239057d) (w 0xf401f83fa8d53 0x1ab620383f28d57 0x50a357c4070931 0xd441aa46b18082)) (q (w 0xd56047830e86a3 0x13c4359c5530a91 0x1ade0c381d48d6b 0x151a35cc13f07d5) (w 0x138627085478ade 0xb9a35dc19d0315 0x10ac20b46bd85ee 0x1afe26181d28857)))))) (q (q (q (q (q (w 0x1462360c2fb093d 0x173228cc4ff0ace 0xd2432546c388a6 0x1b161cb839b0c97) (w 0xcea363c2b90725 0x8d409a46c984ba 0xffc24846cb846e 0x1b3e238844a8d9b)) (q (w 0x14fa368c2dd0675 0x87c15245658aca 0x1b561a582088da7 0xf8236bc2150539) (w 0xf862178433025a 0x11ba36cc2f50411 0x1b6e2408487034e 0xc3236ac3490da9))) (q (q (w 0x4c41ef46dd8532 0x105a36fc481090a 0x1264370c49d02ba 0x30e15a80c28dc7) (w 0x1b62372c2b90539 0x13fa373c2b50562 0x13fe10080010d3e 0x1a7e0c181850d41)) (q (w 0x1ba602481e901a1 0x822375c2bd0411 0x9fc1cb46ed8472 0x10c15246ef8736) (w 0x1bce16e83108de3 0xcdc37ac2fb0891 0x97414e46f785b2 0x1bee1a6849c8df3)))) (q (q (q (w 0x1bf624081310909 0x1bfe19d8279066d 0x11ea380c56f0991 0x114c23dc4a10c2e) (w 0x186630c838a8c2f 0xca4381c66b0af1 0x8cc1e047058942 0x10c13347078472)) (q (w 0x3a2133c3370666 0xe4a384c1b30cb6 0xa1420c470b8582 0x1c3e0be84308e1b) (w 0x4a2388c3cb0869 0x1c04292412988ba 0x1bae15d86ea8a4b 0x10d421781590e19))) (q (q (w 0x14a429a854c8e03 0x15242a985268e27 0x154e05780e48a93 0xa238ac3410659) (w 0x13ec285412f825e 0x1c5e000824d0976 0x94c38cc40d07e1 0x1c760c0844c8e37)) (q (w 0x6ca272c4e50a41 0x724083465b8cb6 0x1c8615684208e3f 0xc1c250857f0a41) (w 0x1c8e2bc84a08aff 0xc4a392c1550285 0x15bc2bc47278452 0x122c2b6c4a10ada))))) (q (q (q (q (w 0x140e28182008adf 0xfea2bcc0fb0c99 0xe22394c41b02aa 0x14822bac5750c2a) (w 0x2342bf45218a6a 0x62c00381428aff 0x1cae26185808c2b 0x22396c4a103b2)) (q (w 0x13f4273472f84c2 0x12840d9858109cf 0xc3400f831089fb 0xa8400d829c8e63) (w 0x1cce00b82a48037 0x6a39ac1e103a9 0x139c0db401b8572 0x1cc4114830c8e6f))) (q (q (w 0x1cee04680e48e73 0x1cf614282810725 0xec2310c6210941 0x48c243473f878e) (w 0x89a3a0c3d3077a 0x89a3a1c2650006 0xeec113c3bd0042 0xeec30e83c28e8b)) (q (w 0x1d1e1e584808c3b 0x7623a4c4590931 0x2ec196474b8176 0x113c0d084708e9b) (w 0x534202474f8892 0x1d460a78142880b 0x8022bac5750941 0x14d429442018a32)))) (q (q (q (w 0x14a639584a08a33 0xb0229ac08d0365 0x114132472b840e 0x7523a9c3f307e2) (w 0x144429f45298a52 0x12661ad84988a23 0x5ec083453f88be 0x1284381832a8eab)) (q (w 0x186e1a4861a8e07 0x223abc3c50861 0x87c186475980d6 0x1d663ac83108eb7) (w 0x182a385c2f50e15 0xdc438a460b86f6 0x12e625c80008e2b 0x225dc4bb0001))) (q (q (w 0x12d400044b38966 0x625b8000896b 0x3fa25bc4d301fd 0x160425040ff89aa) (w 0x12862be84a089a7 0x12ca26ac5670a71 0x157425a44b38ad2 0x62a78000896b)) (q (w 0x12ea25cc52f0971 0xa0421544bb89f6 0x13ee1bf873a8857 0x15fa297c0410d09) (w 0x19ac287453986fe 0x564080868e8a1f 0x2cc39a454f8832 0x159e14284328abb))))))) (q (q (q (q (q (q (w 0x15a60bd817d020d 0xf822bec4e70365 0xbd437a457f8822 0x112c17b844e8b03) (w 0x1a3e20981068d0b 0xa8c14e803f04d1 0x10d40ac84188deb 0x1b8424c4419885e)) (q (w 0x1244324832c8933 0x1b860f083450166 0xb9239ac45b0e8d 0x12ec29e473b80e6) (w 0x11323afc3a30ebb 0xf2c38047618592 0x153426780e48e03 0x1c7e0e2871e8ec7))) (q (q (w 0x10e23b2c1550835 0x1d4a3b3c39d08a2 0xa40534769880e 0x1dae0f28106814f) (w 0x41a210c6210841 0x141c108476d8346 0x118c37145078976 0x1dbe05683388dc7)) (q (w 0xcaa3b8c2c90621 0x127a3b9c0b1068a 0x19403d47758352 0x84a3bbc0db01ae) (w 0x9e41f842138a0a 0x80610082d08ef3 0x15d2168c2490e09 0x9fc15f4575855a)))) (q (q (q (w 0xd941b382088e0b 0xc3403682e88ef7 0xf341dd477d862a 0xe8421d477f8436) (w 0x8d4119842e8f03 0x10cc11c84308f07 0x1e1e1d3874e8f0b 0x11223c4c3a707e1)) (q (w 0x223c5c45f05ae 0x95c1f8478d80da 0x82c18a478f8812 0x1e4e10d830c8f23) (w 0xef23cac1a1020d 0x1d4a3cbc3c3046a 0x1e661d3878904f2 0xc32112c2250629))) (q (q (w 0x184c07247838f06 0x1e0e20387828c27 0x1e6e3a984410935 0xb9e19c807105cd) (w 0x1e7610282330ef9 0x1e7e102821b0ef9 0x1e8610183cd0831 0x10f23b8c07f0ee1)) (q (w 0x90419c47a38592 0x2ac031807c8f4b 0x5c3c640638152 0xd5c1a982088f4f) (w 0xfec14287648f53 0x1144241476587e2 0x1306260854c8f57 0xef41dd80210221))))) (q (q (q (q (w 0x1ebe10d83148f5b 0xfc23d8c7410f59 0xbec36d47b38812 0x1b6a3dac3cb0e8e) (w 0x10ba3dbc20507ae 0xb9c19947b98812 0x1eee0e5848685cf 0xefc00e81230221)) (q (w 0x7b424f47bd862a 0x1c6612b87188f7f 0x1f0610282390db5 0x10e62bd85570871) (w 0x11ba3e1c3c50769 0x119408341a98352 0x9dc13c839288df 0x18d637586348f8b))) (q (q (w 0x41a3dcc6eb0f71 0x20407247c78dfa 0x1dae0f4876a8f93 0x126a3e5c27f0411) (w 0x1cec22547cd8826 0xe9c3d8473b8892 0x1f4612982088f9f 0xc520ffc1ff0421)) (q (w 0x1b7a108c2210c3e 0x82230fc20508c6 0x103c24d47d385ee 0x1b8e37182088fab) (w 0x1df23ebc7a90671 0xa823ecc205042a 0x9841fd87db807a 0x1ece12987b28fbb)))) (q (q (q (w 0x19023efc453091d 0x8141b5464183d6 0x1f8e04680e88fc3 0x1a9a00cc0190221) (w 0xadc36b46a78566 0x1f3e1e587ce8fcb 0x1f9e10182150de9 0xf84150827b0a9d)) (q (w 0x1fa61e7870e8a9f 0x1d6a36cc2790db1 0x1fae10f831500da 0x13a140c2810411) (w 0x56e06980d502b6 0x75a3f6c2cb0609 0x7e424347ef8c86 0x1fce230849c8fe3))) (q (q (w 0x75a3fac4610935 0x104c38f47f78986 0x1fee0e484868ff3 0x5fa3fec1590935) (w 0xcaa3ffc103020a 0xe9c30e48018166 0x1e3600e878c8c3b 0xfea401c2210629)) (q (w 0x7842484805874e 0x2d405c84ba900f 0xd841ae82089013 0x1272406c3931017) (w 0x19406d480f833a 0xe9c394406581ae 0x16415047298f12 0x1a2427686cc9023)))))) (q (q (q (q (q (w 0xd4419b481383c2 0x205e15b829c902b 0x2066186878d0629 0xcec19c82f50f95) (w 0x206e0d0818a8f97 0xa8a40ec44f0892 0x554083468b8d16 0x207e16e844e82ab)) (q (w 0xb7422481a1089d 0x208e0a486a09043 0xb74410818b089d 0xf0c09381109043) (w 0x1d741d248258776 0x13be27781d28ebb 0x1c961fd872507e1 0xeda413c21f0785))) (q (q (w 0x8cc3e548298416 0x822415c2a50542 0x87c412482d8436 0x126c142836a905f) (w 0x61c21e4831893a 0x20d62aa843c9067 0x6c241bc4dd02d5 0x87c18a4839830e)) (q (w 0x20f611a83149077 0x5c241fc10f0741 0x195410444ef89de 0x4e409e86a09083) (w 0x82416c88149087 0x106411a82a2908b 0x7740e94419856e 0xd7406141dd8306)))) (q (q (q (w 0x1942423c3970736 0xf5c2174849842e 0x1cc31984849097 0x1164426c44b0892) (w 0xfcc13d83fa909f 0x214e02b858690a3 0xc1242ac0570d05 0x2bc2d74857811a)) (q (w 0x216e05785b890b3 0xa4a384c08d0e11 0x12b4390485d855a 0x1afe35f84d28e43) (w 0xa216fc2df061d 0xe9c1e1485f846e 0x218e1d383bc90c3 0x11b2432c2f505c9))) (q (q (w 0x9405146c18d82 0x11ae360846a90cf 0x41a360c6eb0869 0x714083486983d2) (w 0x21b6124859090d7 0xdb22e4c6c30b91 0x126a361c3970dde 0xa1420b486f88b2)) (q (w 0x1d862288760882f 0x21c6101820506d9 0x105c24e4873872e 0x1cc404944178936) (w 0xd441b548758622 0xbec3bd827f0ca2 0x98c05f833890ef 0x21ee153839a90f3))))) (q (q (q (q (w 0xb0e16182030589 0xe4a162c2ad0719 0x66c225487d8b02 0x8cc33e41a7834e) (w 0x21fe1ed83bd0776 0x1e8610286eb0f41 0x48e091812103f9 0x1aba440c6850411)) (q (w 0x127a3bac4070eea 0xe4a43bc49b10ee 0x151c1f448838dd6 0xcb2442c13f0e46) (w 0x14441d848878492 0x1df400282288763 0xffc210488985d2 0xe9c4264421894a))) (q (q (w 0x223609f83e89117 0x223e08083e30f59 0x822448c2630011 0x822449c409079a) (w 0x974150489587a2 0x17ac2558600912f 0x150425046718ce2 0xc7c2d14541873e)) (q (w 0xc742f448998636 0x167a44cc8990b56 0x1caa192c5cf064a 0xc942e9472b840a) (w 0x8ec01443259132 0x8c04880a89133 0x227615c88529137 0xc44224806b1035)))) (q (q (q (w 0x106240dc68505ae 0xf6434644198406 0x1f2607787c8913f 0x22861868235090d) (w 0xe5a451c40d093d 0x4401448a5869e 0x1dc0554011814a 0x36c01a804e914f)) (q (w 0xbec1cb404f81aa 0x56421548a9890a 0x1d361bd874c8857 0x1b323efc4a30fbd) (w 0xdfc42b46cd894a 0xdde1bb87ec90af 0x18a23b9c37b0ee5 0xdfc3f1462986f6))) (q (q (w 0xb1625682c48fc7 0x227a3f6c4a51025 0x12a430748138202 0x185e25186168c1f) (w 0x1722bac4ad0ae9 0x25a02dc05b0006 0x217202ec095000a 0xdcc162409586e6)) (q (w 0xb161b98574812f 0x1b3a168c37905a1 0xcf419b45758d0a 0x18341d382268d9f) (w 0x21761cf83b2844f 0x1b8244fc25d1055 0x83c2f946e18492 0x144414a48ab8b9a)))))))) (q (q (q (q (q (q (q (w 0xef43cb83e28a23 0x814103870a915b 0xfc402281428e17 0x1143a848af87e6) (w 0x1f7a3a8c6690f12 0x98425848b183c2 0xddc2e748b38006 0x123a2e7c5e70baa)) (q (w 0x15241f645e78c92 0x104c23587cc8a93 0x22de0418376916b 0x121245cc3c708f1) (w 0x8e424348bb88c6 0x1b3e16486ce917b 0x1f7e251856d0fbd 0x15ac1958761091d))) (q (q (w 0x1d862a684c50a32 0x6ca0e4c1c90905 0x72443548bf830e 0x1fac00441c98906) (w 0xc34198829c8fd7 0x230608785c290d7 0x125624184950861 0x10ca461c3d9090d)) (q (w 0x824462c41110ee 0x121c1eb848508c6 0x126c2148482918f 0x2326087858e8907) (w 0x18a4465c0af0b61 0x120c46348cd81ce 0x233e1e587ac8907 0x5ec461846f0905)))) (q (q (q (w 0x120e320846f918e 0x75409f80af0b6d 0x2334264864503a6 0x234609f8590918f) (w 0x234e2e082490ba9 0x1252465c0bb1195 0x11bc241817d07b2 0xe5a241c7f908df)) (q (w 0x13840d844958ca2 0x61c1cf810f111a 0x1fe638f846e89c3 0x11bc218847f0f99) (w 0x120c3fc81eb02f6 0x234040859e88df 0x120e079858c88ff 0x167e1fe824107d5))) (q (q (w 0x195a3fcc83709a5 0x129425048378466 0x235e04681b491ab 0x5bc0b5802d1045) (w 0x23660dc81fc9047 0x6da46dc0af0f91 0x65c07f48dd830a 0x15c2e048df8232)) (q (w 0x173e29085ce91c3 0x1212419c2cb1065 0x43c2f648e388a2 0x22322f6c16f0c56) (w 0x83c14a48e587fe 0x1fbe3f7832c91cf 0x12ba474c53b0745 0x97400d48eb8172))))) (q (q (q (q (w 0x1fde3fb84d28037 0x23b6204825307ed 0x23be204825707ed 0xb2422885e70655) (w 0x23c60f486608bcf 0xd3c479c0f9072d 0x75c32380ea91eb 0x11740e2848483af)) (q (w 0x23e604584ae91ef 0x82247dc23d0051 0xd0c40048a39146 0x1e8e22887a291fb) (w 0x127247fc3d70d81 0x12a445c490188b2 0xedc11783c89173 0x4f425d422f8766))) (q (q (w 0x10a43d643c98a7a 0x6f408581b08853 0x2d40c2872c837b 0x5c407181b69207) (w 0x43408586a0920b 0x74c05c81df120a 0x13740ee89030e5a 0x77e26984c309ce)) (q (w 0x12dc475c0b511d5 0x1e0646f87809207 0x23e246fc4b90a7a 0xc8c1c448f9810e) (w 0x1afe09f86be8647 0x10ea427c3a7109d 0x14ec07f83a108aa 0x15402984b888ab)))) (q (q (q (w 0x242622f849c920f 0x3aa485c4070865 0x72c242490d89a2 0x1aac020882a921f) (w 0x9243a646ab87f6 0x53c0ac83f69223 0x245609f81d29227 0x245e219878510ed)) (q (w 0x11e423e82f308ad 0x115e02b862885e7 0xe4a23ec3db0411 0x92435c4919917a) (w 0x18041a085dc8d73 0x3a431281708c03 0x246e1a0858a8c4b 0x2476046865b09f5))) (q (q (w 0x13ea06cc03701b1 0x111c426491f8c46 0x238c21e4445888a 0x2c60588584888f) (w 0x164a471c31b0b2d 0x1792490c587055a 0x15c0744923894a 0x1f1e22c87c6924b)) (q (w 0x1972310c6210849 0x101c2fb465d821e 0x246c2cc49278bf6 0x24a605d87629237) (w 0x16ba495c1810a51 0x121a496c5bf0166 0x9b4196492f8796 0xcfc39184c10cd6)))))) (q (q (q (q (q (w 0xc00280c484db 0xd4c03c80d2867f 0x1dc0f780d49263 0x24ce09f85f683df) (w 0x2a249ac3cf0869 0x138c0db4937803a 0x24e60c3852889c7 0x28a191c2ab0645)) (q (w 0xffc2e3493b85fa 0xb2c21f493d8b8a 0x574346493f830e 0x1d442ca44318862) (w 0x250638a81e28ea3 0x1d323a5c13f0e95 0x122a2a4c13f0a92 0x4b434e46498c92))) (q (q (w 0x250e087885c8d3b 0x17e42fa846f0bed 0x15c07888cc8bf3 0x19024a2c5bf0b62) (w 0x3c42c2494787a6 0x4140f384169293 0x253608888ac9297 0x17f24a7c62301cd)) (q (w 0x17d24a8c4ad094e 0x4fc2774953827e 0x2556078855289df 0x1612478c1c311e1) (w 0x3cc2c14957815e 0x256e20387e892b3 0x17724aec4570b15 0x24f4248495f8176)))) (q (q (q (w 0xbf403d49618b9a 0x1d8a4b1c0d101ae 0x22ba4b2c85510b2 0xab41c74967880e) (w 0x57c13283f892d3 0x11a0a9c153009a 0x2ec2ef43f984f2 0x25b605d858a92d7)) (q (w 0x1fb42d7496f81ca 0x25c623785968fdb 0x105a4b9c0bb0b7d 0x7ac3ea47fd8ffa) (w 0x7ac207846b0fab 0x5f41e7868c881f 0x1dac0fe446b8202 0xf1c310468d81ea))) (q (q (w 0x154c30585b08c43 0xdf61be88e692eb 0x25521b8c37111f9 0x41420748e786ea) (w 0xc8e2558322881f 0x22d224cc35b0931 0xdfc38448b5820a 0x23f610288fe8e13)) (q (w 0x21521bac3750c25 0xdcc19146138702 0xdce1bc88868647 0x16421bcc45f0931) (w 0xdcc2c8449987fe 0x221e1ff85e290ab 0xc7e2cb831f0b05 0x154a47fc34d0725))))) (q (q (q (q (w 0xd2437540838106 0x25de07785b892ab 0x25e62c180ef0b09 0x23324bdc34d0731) (w 0x25242c6497d8c46 0xe6c44c80aa9293 0x25de4bb85a89133 0x7524bfc2dd0665)) (q (w 0x8224c0c1e1015e 0x1e4c10447af8f5e 0x260e16487388f27 0x14444e866d10a5) (w 0x22c61a288b08cdb 0x23324c2c1810e95 0x1f5a4c3c85309a2 0x8544204989817e))) (q (q (w 0x262e12e87249083 0x1f6a4c6c359066d 0x15fc10447db808a 0x1f9e35387e70aff) (w 0x259c35681511169 0x80c13d83e0916b 0x259a13dc6f5053a 0x203a4c7c6ad02a2)) (q (w 0x1a9c14e480f8342 0x1bc038844e9323 0x26562c083689327 0xe621bfc37f0b11) (w 0x161a4cbc34f01f2 0xdec2c543818702 0x266601f82a286f7 0x30c4cdc2d70621)))) (q (q (q (w 0x1b7636e8332933b 0xb024cfc30b0675 0x85430349a18f82 0x26961c986989347) (w 0x201a4d3c2350451 0xd162df85af068a 0x1fae151803f0fd5 0xcca1a2c93d0689)) (q (w 0x30a403c26704c6 0xb5c3ad49a985aa 0xe0436e89a49357 0xe0434c89a51352) (w 0x152a36ec37b06fe 0xde4061457d8afa 0x442158c2b90562 0xf0411f867d0026))) (q (q (w 0x8544354013879a 0xd2c1a483810412 0x1a621a5c6990dba 0xd2c36e83810c96) (w 0xfc21a5c37b06fe 0xbec1048279050a 0x81c16c826686f3 0xdfe416865686f7)) (q (w 0xf2c1de81211025 0xb5c39c4381919e 0x202c1cb43bd8e6a 0xbec3ad86de8cfb) (w 0x9a4152469985ea 0x204e36a83968dbb 0xdea435c2330619 0x69403e48cf8daa))))))) (q (q (q (q (q (q (w 0x17ea03ec0a30152 0x171a4d2c4a3094a 0x1b821a2c345094a 0x169c2ce85a107fe) (w 0x3be1a580ef12ee 0xd2c4d2856d0689 0xd2c05d832a868b 0x1b8630585250adb)) (q (w 0x120e4ac84830b45 0xd2c12480bb0fdd 0x2cc0f087ee92b3 0x26b612489778696) (w 0xfac1b981cf0d99 0x131435985190ad6 0xffc25288d50a9a 0xd2c30c43eb8696))) (q (q (w 0x1b3648885da8c33 0x1d861a5892b0ec1 0xe9c142858106d9 0x19b40eb48d58f32) (w 0xb24188873900fe 0x4fc27985191002 0x24b42e281e10d12 0xd2c2e685bf0b5e)) (q (w 0x19b609f895883af 0x25dc2dd84a30e45 0x9241b9813f0cd6 0x1d82344c34b0176) (w 0x16dc2fb81e10946 0x115a344c0bb0d12 0xb24195852b0c46 0x1b0c38080ed0e72)))) (q (q (q (w 0x2ec34483bd0dd6 0xd2c19e887103ae 0x10ca0ebc5990b16 0xe4439e83bd83f6) (w 0x1ce417a86c306da 0x75e43881d711aa 0x75c40580f90c7d 0x80c102836883af)) (q (w 0x43c26d817086d3 0xa144ca44578696 0x159a26dc799074e 0x19ac42a456784fe) (w 0xd2c05d833d0e46 0xa141f046898b0e 0x129c2c6470184fe 0x24460eb868910ab))) (q (q (w 0x1c8c33589830ad9 0x136c1b4833d1257 0xd2c0eb8911125b 0x9e448985669223) (w 0x129c0eb858c92b3 0x1ac39341d79222 0x4fc22b4727800a 0x75c2c5491180ae)) (q (w 0x1c9c31941d78b32 0xbd417d844d090a 0xfae12483ea8e4f 0xcaa4bbc5b90b6e) (w 0x11d427e82c9039a 0x8cc210807f061a 0x3e41cd82a70c5e 0x25841a2880b0ade))))) (q (q (q (q (w 0x24f42e385c50b96 0x1c8c32f866b067a 0x1d820e6c34b134a 0x15b21a2c1e10166) (w 0x1086119830d0592 0xd8407c839b0582 0x19ac0e6834512ee 0x75c4d2833d0e46)) (q (w 0xfac36641cd8696 0x17c02b80ea868b 0x15b419082430402 0xb1419180bb0e9a) (w 0xd142f185f50bee 0x188c335863d0b0e 0xc0426987230a9a 0x90e1a589a5086e))) (q (q (w 0x90a1a2c6b30d71 0x162c0eb833d039a 0x1c8c335856c839b 0x24aa1f5c2c90487) (w 0x269419e887111aa 0x11d61a581cd03ae 0x202a2b7c2e10315 0xe6c391866b0842)) (q (w 0x269419e847501f2 0x734496834b03ae 0x162c1a581d7134a 0xd8444a8480839b) (w 0x1fb42e2442186ba 0x254c4d644758b8e 0x18ca32fc5f50b72 0x228422786cd80d6)))) (q (q (q (w 0x179c36f47618622 0xcf443880bb0e72 0x19241b945e78696 0x18bc1cd464987fe) (w 0x1fb607580ed00fe 0x86c45e84410f79 0x1c9c36147bd87a2 0xbd438e48a190e2)) (q (w 0x7e407786c3118e 0x3be1a58485121e 0x1b0c2b980ed12f9 0x3bc22882fb091e) (w 0x11d433680570b6e 0x3be1a580bb067a 0xdcc1ff83450a4d 0x11d40f0865f0b6e))) (q (q (w 0xcf446a80bb01de 0xe6a077c1cd03ae 0x202c21087930f7a 0x3bc1ae836101f2) (w 0x261422540ef839a 0x1524295839d0986 0xd1605d824906e6 0x3be07784db0d11)) (q (w 0x112422581c50add 0x19242db4361890a 0x179c0f085af0b72 0x1d821ffc33d0176) (w 0x11441ff880b07d6 0x73419e83a906c2 0xfae1a581d701de 0x8e41ffc0f90735)))))) (q (q (q (q (q (w 0x108636f848110e2 0xb2437080810b35 0x1ce40f080ed01f6 0xcf443885e71142) (w 0x11d60eb81cd01de 0x1c7c0a981e912c5 0x11040498003067e 0x18bc0e5830d05c2)) (q (w 0x202c1cd88bd0466 0x108422e847501f2 0x3bc0e681d707d6 0x122c24c859282a7) (w 0xfae2b685230ad6 0xfaa210c34b0485 0x1ce4164844107e2 0xa1413c86df08a2))) (q (q (w 0x54c1b487270412 0x7340eb833d01de 0x12940eb859281df 0x3be2cc858b01de) (w 0x176a0a9c8870bc9 0x16da0e6c5bf055a 0x19ac1a582d11002 0x4a0ebc34b0e46)) (q (w 0x87431342d18436 0xda61a584c4843b 0x82c2dc82910b65 0xb241b9830d0166) (w 0x15340eb866b0a2a 0x2ce1a582490e46 0x17042df83710b5d 0x178c469874c8523)))) (q (q (q (w 0x11d6168877a87d7 0xc4440e806b089d 0x12663c983a90917 0x1c8c335856d0592) (w 0xd941b3833d0696 0x17c2a944db81de 0x8061a585af0402 0xbac100828d1199)) (q (w 0xe341c5826d0462 0x18f41f5856d065a 0x1c8c2a6866b099e 0x28a100c34b0176) (w 0x1e12146c075011e 0x1e2c1b5438b880e 0xfae3cc83a7050a 0xdaa291c2030fc1))) (q (q (w 0x194439c870105ea 0x16cc38988008a93 0x1014212456f8696 0xb141e383210e42) (w 0x16e42da8323055a 0x146440082910b76 0x13142a685310aa2 0x1702162c34b0706)) (q (w 0xc862f185d5068a 0x176c2e383450be9 0x251425584d08647 0x8021c1c34b0bba) (w 0x8061908383086e 0x12ac2e583450bf1 0x8064a48200880b 0xc041908383080a))))) (q (q (q (q (w 0x109620e8489067a 0xd6c32886eb05a1 0x1772212c0ef084a 0xc8619084ab080a) (w 0x194441881e70315 0x1124170844b0f16 0x101607784250752 0x130c2c8813f03b1)) (q (w 0xd2c05d832b0a56 0x134632381d8898b 0x176409f88cb119a 0x18fc0768853098a) (w 0x60416484050a46 0x10941d4844b0892 0x1702202c34b067a 0x109633985e30166))) (q (q (w 0xc44226808f0315 0xcf41808200898b 0x3bc20286510ce6 0x172c25485c68403) (w 0x17dc25485f48ae7 0x177425485da8b67 0x131403580928bcf 0x13161888731089a)) (q (w 0x16fc46580571219 0x17722fac34b0842 0x12a42b985b3068a 0x86c18a807f0bea) (w 0xb840c5844b0752 0x252c19184c50592 0x11243c983a88647 0x8021a2c2050406)))) (q (q (q (w 0x3bc19e84050646 0x44407a81228403 0x18bc383801d0126 0xc8e0f683a908ea) (w 0x16fc2ec89110bad 0xd2c2a685190ada 0xc84191877f080b 0xd8c244833d083a)) (q (w 0x1dec1a282e10592 0x136a190c20101de 0xc8410083630ce6 0x22142ec432381de) (w 0x62c225839d0646 0xb84190894b0ce6 0x126c1fe877b068a 0x3bc100836303da))) (q (q (w 0x12ac2e542018696 0x15a42b343218b82 0x804230845f0412 0x253c295432381de) (w 0xd2c42980bb0656 0x43c04086248657 0x17642eb85a1027e 0x214c24582c90656)) (q (w 0xb4407680fb0752 0xc8c29186eb0c7e 0x3bc100845f067a 0x1c4c14842d18696) (w 0x3c44b242918696 0x16da191c34b0b5e 0x153405984cf11ce 0x19cc21283230696))))))))) (q (q (q (q (q (q (q (q (w 0x2cc1c185d48167 0x75a059c31100fe 0x3c404b41d78ce6 0x75c2ea85b10bb6) (w 0xb2414883690a62 0xcf432886730166 0x162a059c2d101de 0x12a42cb41d78842)) (q (w 0xb240eb82918b26 0xb4405982030932 0x3bc100845f067a 0x24cc25585e28167) (w 0x12ac2ea42d1827e 0x135c335856d0bba 0x15c08782d102e2 0x1dfc202867b0642))) (q (q (w 0xd2c339824285a3 0x110416882438b16 0x117c19e84990592 0x2cc3bd836706c6) (w 0xe2a059c20101de 0x1e642a4863f03f6 0x148c2a44201880e 0x80620387990402)) (q (w 0x8cc1cd80ed130d 0x2092168c34b061a 0x86c3cb8315003a 0xb240eb4323874e) (w 0x12a42f741d785a2 0x43c1db42d18be2 0x3ac265832b8aca 0x122c03f820b073a)))) (q (q (q (w 0xd161a58311061a 0x14ac31187ed0c51 0xb441a282c90ada 0x214c0eb85e70176) (w 0x80419e86510646 0x75e1a580ef0166 0x162c33982c50add 0xb2417a836b04d6)) (q (w 0x75c29183eb0e72 0xf94244833d0402 0x8220ebc0ef0166 0x806203879b0f06) (w 0x172c2e3873f0b85 0x159405d80eb00ae 0xd2c2a6857b099e 0xab4288873e858b))) (q (q (w 0x17542ed85d700ae 0xe7416285bf0bba 0xc34245807f0416 0xd8c10086730622) (w 0xd940f682090646 0x2cc07781d706ce 0x18cc45342c58696 0xb2412142d18316)) (q (w 0xd940f68201058a 0xcf40eb836306ce 0xc32059c0ef0166 0xf441dc820905ea) (w 0x1f5443783a9050a 0xd840e281070c82 0x116433284810dfa 0x722059c0ef0166))))) (q (q (q (q (w 0x3be08383a907a6 0x16ba0ebc2f50e71 0x12942c942018ee6 0x170425385cc8487) (w 0x171449e83e8850b 0x2042c142c58b9a 0xd1608785ee8647 0xd864a889230bd5)) (q (w 0x1c0a1b5c34b0af5 0x75c44443838696 0x172a0ebc0b30e72 0x13b42ae43b78b92) (w 0xd2c07243d39162 0x3a61a580e881cb 0x39a181c34b0605 0xd2c07540e78696))) (q (q (w 0xcb61a5832c81d7 0xe32194c34b0651 0xd2c1c4438d8696 0xc1e1a583068713) (w 0xc12184c34b0611 0xd2c19743058696 0xa4e1a58292865f 0xa5a14ac34b0529)) (q (w 0xd2c34142978696 0x10161a5861687d7 0x13f2210c34b0aa5 0xd2c23d44258696) (w 0x112e1a584d28883 0x153223ac34b0e45 0xd2c250447b8696 0x12861a5872c8933)))) (q (q (q (w 0xe3a252c34b0ec5 0xd2c400438f8696 0x134e1a58540898b 0x130221cc34b0871) (w 0xd2c30744c18696 0x13b61a587c889b7 0x1f7a27ec34b1199 0xd2c29445118696)) (q (w 0x14a61a587ee8a47 0x1afa295c34b11b5 0xd2c0ef45418696 0x15261a587f883bf) (w 0x9b22a6c34b0cb9 0xd2c3fb426d8696 0x15761a5894e8aa7 0x18922b7c34b1271))) (q (q (w 0xd2c4ba45738696 0x17261a5896e8af7 0x2592041c34b0105 0xd2c4b445f18696) (w 0x17de1a586208beb 0x2492307c34b1251 0x1b540eb434b8696 0xf661ec87fa8c2f)) (q (w 0xc1a2a1c7370a85 0xdc1fb46218a42 0x138a01bc25b0512 0x4a42434289821e) (w 0x212c1eb81590902 0x244c219412991fa 0x7e41cb41598816 0x1654441845b090a)))))) (q (q (q (q (q (w 0x1bac09486508c4b 0x1c242de462786b6 0x174638485d08c93 0x4a62ca82bd0251) (w 0x160432ec40b0751 0x1fc41b684330796 0x159c31380f90722 0x83c1d8462782f6)) (q (w 0x227432485d106fa 0x102c21982a712f2 0x16241e281b90302 0x1214226839d0752) (w 0xbd42c0890f0902 0x5ec22d873506ba 0x41c313863b0166 0x18942ca83d911ee))) (q (q (w 0x41c0bd85670412 0x189447b812907b2 0x4a431286d50b2a 0x6a60d484848253) (w 0xd7623781f51152 0xec60fd842d0735 0x133446085130525 0x90409b80e90ae6)) (q (w 0x1ce419983f308fe 0x214c153842704ce 0x1b1c1c9820705ee 0x3b407d86d51106) (w 0x121424383b103fa 0xeac237835d0f6e 0x204a1aec129086e 0xec60fc81f711fa)))) (q (q (q (w 0xd761d8892f06b9 0xec615d84270ea5 0x17342df82cb0401 0x191435b42018b7a) (w 0x168404181e10992 0x232c23785b10bbe 0x3b407c80fb0252 0x1d9c1dd408386ba)) (q (w 0x147c184820b0e8e 0x182c26484cb0aaa 0x3ec18083cb08fe 0x109e09482cb01da) (w 0x22ac10787730b69 0x80616583010402 0x1b9419e82410651 0xc2410582010d8e))) (q (q (w 0x1324265866b0a3e 0x11bc16584270c16 0x3b407c812906ba 0x3ec180808308fe) (w 0x2042100c5890107 0x1400381d70db2 0xbdc17486eb1106 0x1edc24384850796)) (q (w 0x80418881f908de 0x75e094843706ba 0xbdc100c1f90909 0x10dc1ae806d05d2) (w 0x1fc2194c1d70252 0xc343db82290796 0x4a421b846f0e62 0x8a619480830b12))))) (q (q (q (q (w 0x1f1413483790401 0x24c00380590542 0xca40eb80fb0e62 0xeac1ae80f910e2) (w 0x8a415c86c70f6a 0x1624094843708de 0x90c2cc40838106 0x8061a6879c83af)) (q (w 0x8a615a86990185 0x15441c682750845 0x1f4a121c2af0a62 0x9d6243848507ae) (w 0xf7a157c0570529 0x2bc0734329907a 0xbb403084fe86f3 0xf5e08c816a80c3))) (q (q (w 0xe221efc50d0719 0x12ac18d847b0c7a 0x108e311844a8713 0xd8c1cb442781d6) (w 0x3a631180e8899b 0x1282286c10307c5 0x143c1494551827e 0x15ce34582a48a1f)) (q (w 0x16f60c380af1239 0xaec3dc83cf0afd 0x18d22bfc203040e 0x149419745d188fa) (w 0x18962ae85168a4b 0x1b8a313c8490de9 0x61c0ec46358e7a 0x125631f84948c7b)))) (q (q (q (w 0xa4a324c6eb085d 0x18ac2c846258c4a 0x19b620388768cbf 0x1d4a341c0030db9) (w 0x127a344c3f104ee 0x104c356895902a2 0x1a2e19e838c82a3 0xeee3a282330775)) (q (w 0x11d234cc5210611 0x15c07546b7906a 0x19f631f867c8d7f 0x30a36ec6b30931) (w 0x118e1c9849d08c6 0x11960828465082d 0x19441ad83cd0d81 0x19f607b867c8dbf))) (q (q (w 0x2202370c7e9020d 0x1b8e30683a70466 0x5c2372c249065d 0xbc27f470391a2) (w 0x13143a6805f05d6 0x39c005851904da 0x2bc252847b099e 0x2e26086190462)) (q (w 0xbe18b83190a05 0xfb202fc62108f5 0x2ec2ed42318dba 0xfb639b844a84db) (w 0x2602262c1870941 0x13fe0c3852b0c8e 0xc1c18482eb05a5 0x140e1d588b485a7))))))) (q (q (q (q (q (q (w 0x14ae1cb81f91231 0x8fa310c25d0d55 0x15c14b43d587aa 0x1aae490858c8c8f) (w 0x147c30c86cf0609 0x187c06146cf86d6 0x1b7608f86a08c3f 0xa12211c4230c51)) (q (w 0xa8a142c32108de 0x1ff2190c2a504ee 0x21542cc462988b2 0x166425185968e13) (w 0x1c761bc85848e27 0x163218fc31f0b11 0x1c862cb871f8956 0x1b02391c4a30b95))) (q (q (w 0xb5440a447d88fa 0x11642244727840a 0x19d633a88068e5b 0x1c02121c4ad0485) (w 0xc30347018406 0x12a625485f68c0f 0x17d22fbc411093d 0xae41d845f5895a)) (q (w 0xc14471858c8763 0x180c14082a08e63 0x107e20f85928503 0x177a39ac4150865) (w 0x1fca251c5dd0946 0x143c196473783ce 0x143e256858c865b 0xfe01d803f0f95)))) (q (q (q (w 0x10ba39fc4cf0b91 0x102434484330d3a 0x2042d0469d90a2 0x30401a80da8e8b) (w 0x2ec37240c1818a 0x2e1a1800a8dcb 0x39a1a1c69d0ed1 0x5743a4469d899e)) (q (w 0xd042e647479202 0x1d8602b85c68e9b 0x16fa060c0c101a9 0x5541fd474d8e9a) (w 0x97c4c4415587e2 0xcbc32181d887e3 0xc221fdc2cb030e 0x18a184c1b709ca))) (q (q (w 0x1d040aa44e5804e 0x11744264643874e 0x1f920aac15508bb 0x1d0610a86a71332) (w 0xf4a3b1c06b031d 0xff42b043d3830e 0x158621a8433078a 0x19423b3c1c303f9)) (q (w 0xd8c08181c709ca 0x1e741cd44e586b6 0x1dce328834d0166 0x255c311808d01d5) (w 0x161c2c7837d0a2e 0x214c3b9858910f6 0x161a1bec3630c9a 0xd6c44a4517852a))))) (q (q (q (q (w 0x1a5c419477386be 0x166c2d88085030e 0x116437e459b8b7a 0x1a5e04684a48b7b) (w 0x24d237ec13f0aa5 0x82c157477f82fa 0x101c29f85d08f07 0x2c605880e48ba3)) (q (w 0x24fa072c0fb0c7d 0x15540ec832f07ce 0xb2c26486450cd6 0x16dc2d888cb0af6) (w 0x1fac32741d9830e 0x22446e432f8422 0x47c08c83b28113 0x19942de876c823f))) (q (q (w 0xe9c4c943e79202 0x86c40c87968aab 0x1d6434245b1874e 0xd9448445bd85ae) (w 0x193e235875486cb 0xf9a335c13f0a01 0x1de43b443e78e8e 0x4cc47d4759880e)) (q (w 0x11ec1c785ce8ed3 0x177445b85aa8b9f 0x1c922e9c5d30bfe 0x68424245ff84a6) (w 0x1a9600b86a48edb 0x1de613087db07ed 0x17e625584a70bf1 0x1e4e11e813307c5)))) (q (q (q (w 0x14043cdc90711d1 0xe8a3dbc13f0c56 0x3fc26a890708ae 0x1edc0ba8177096e) (w 0x72226ac13f11ca 0x87c19741c9928e 0x26ac353432f8166 0x50a197c0b3065e)) (q (w 0xacc476825302b2 0x1ede435873882b3 0x1ee618683b90915 0xe5c36182fb0901) (w 0x23441d85888f7b 0x6fc32d47c980fe 0x204a276c08109da 0x18844c5465b8c7e))) (q (q (w 0xd2e040834a8f97 0x90419e83df0525 0xcca1efc33b066e 0x131c12085310d16) (w 0xf7c05680e70c4a 0xf7e07d83968667 0xe2e485838b0cd9 0x202a312c217102d)) (q (w 0x3ec1cd466d8c7e 0x1f4e05d80ea8d17 0x1d020f0c1e10a21 0xbd42264511840a) (w 0x1dcc33742fb85f6 0x20dc36a43e787ce 0x1dce17488748cdf 0xb02337c66f0165)))))) (q (q (q (q (q (w 0x80613f89a10402 0x1f1c42687d50751 0xf9e47b83e708b2 0x16523e3c3fd0d71) (w 0x1f1c24d47d590c2 0x14a429381db0d66 0x92609f824906e6 0x77a1b9c3590c6d)) (q (w 0x61426a4527827e 0x137435981870306 0x126622584990a4e 0x16a226ac81f0b29) (w 0x12ac25685ab08de 0x12da253c4a70b5a 0x143c2c944ab832a 0x129e25385a28a1f))) (q (q (w 0x1292294c34d0c4d 0x17e22d4c585015e 0x2ec27644ad895a 0x12b42f180f90b6e) (w 0x61c25685e3092a 0x17e639185cc8b6f 0x185e30b866f0f69 0x1c22313c0830e25)) (q (w 0x12b42f1463788de 0x14043048942895b 0x41c0e2876c8bc7 0x18260bd817d0ce2) (w 0x1824338c71f12e1 0x126c215839a8c13 0x5f40fd81070342 0x214a304c60902f6)))) (q (q (q (w 0x15a2359c0510546 0x1214389471f8336 0x5ec3ca86090e3e 0x1c7e0eb860982fa) (w 0x6840c686290521 0x1826304871f0ffa 0x104c208847d0f29 0x117c14886eb0866)) (q (w 0xfa435a874a8823 0xff436f85b30bce 0x126c24e839d0752 0x1cc20886fb0892) (w 0x604468818d0316 0x134427e44118c12 0x8d435984d19196 0x3b41c884350ca2))) (q (q (w 0x105c0fe86fb06c6 0x4140cd81a1101e 0x18240c088d10822 0x11941f3818c8723) (w 0x15f21c8c39108de 0x6e40e583e908fe 0xc442248665073a 0x21bc035807307fa)) (q (w 0x11940c6818b08b2 0x104625681810ce6 0x3b440a877b0af5 0x6e408481fd0e0e) (w 0x188c27381b3036e 0x1dfc1f4808d0a96 0x41c1ce83a90b12 0x1f3422483fd0622))))) (q (q (q (q (w 0x1ac0c0849b093a 0x6ce0c5807300de 0x10d414486a710a5 0x23443f83db0cf6) (w 0xc4420985890f2a 0x110c22f82090f0a 0x12b430481810366 0xe44468841108de)) (q (w 0x6ce0c5807300d6 0x162220bc2031189 0xfa4197854b123e 0x1604465839d0752) (w 0xcbe10483510ef6 0xa2408487070cf5 0x18bc2c4428989c6 0x214c144807f011a))) (q (q (w 0x9ec0594289856e 0xa74142427b8cae 0x2341848331041e 0xb2413d85890e76) (w 0xea433d8449021e 0xa2421a83cd046a 0x3b41fe832f040a 0x68440781fd0936)) (q (w 0x60420b81b30336 0x104423784ad0c12 0x250a0d0c39111a2 0x19ec1e2810f0a86) (w 0x6ce1448797086a 0x132c276851f0ba5 0x76446584a7064a 0xd443bd80a70af6)))) (q (q (q (w 0x3b42c4808d0366 0x1cc0fe81110622 0x66c0cf880f000a 0x6340c787630206) (w 0x11bc0d08595075a 0x23441c884ad0822 0x1c24053c6090302 0x686041839a833f)) (q (w 0x15c2fc84190a9d 0x686028889d0342 0x22740d087110e25 0x1cf410441a183ae) (w 0x1a2c4bc84d08367 0xe4c0ecc6d51016 0x1d3a107c1810f42 0x8140c6818b00e6))) (q (q (w 0xe4c38681d9020a 0x604219820f0752 0x232c436832c83b3 0xcf44aa880b0946) (w 0xae42fc82bd054e 0x9ee0768396841f 0x99c1bd8073031d 0x83c13d88f309a2)) (q (w 0x76415d82b90dd6 0x66c0c641d98302 0x20c09481fd086e 0x67c0d081d703b2) (w 0x29e4688609014e 0x6340eb86650521 0x66e053819d03e6 0x67409484370319)))))))) (q (q (q (q (q (q (q (w 0x1c720cfc19b014e 0x25e438e41d981da 0x1da444e81d90146 0x13cc26784310866) (w 0x14035806703a6 0x41c0ae81e90d76 0x6740ed818111a2 0x56a0aec19b014e)) (q (w 0x3e43a78581040e 0x1c037807300ce 0x4040ce86bb03e2 0x574053846b0752) (w 0x6740c6819f0336 0x29c0ce8569014e 0xd3419b406f8336 0x194422f82fe82bb))) (q (q (w 0xe4a0cfc2bd0dd6 0x24d41d48449092e 0x15a40838067033e 0x66c0c686bb00e6) (w 0x29c0ce806f03d6 0x19c338870880cf 0x1164077872c80df 0x7ac35d818d00e6)) (q (w 0x1bc0ce867306c2 0x6a2033c0a700ce 0x1c4c09488a9086e 0x1be384862703e6) (w 0x20e2039c6270e11 0x23440b884d9097a 0x19b42da40a78252 0x16942f9839709fe)))) (q (q (q (w 0xeb41c080a7021e 0x1c4c09481cb086e 0x68403981fd0372 0x2322037c70900de) (w 0x4a421b83ad0702 0x22a432440738e12 0xf141fe8107038a 0x4a41cf85e307d2)) (q (w 0x163c0b584d70a8e 0xeb41c080730b22 0x5ec0be8129086e 0x1bc38481730c4e) (w 0xc412406f91a2 0x1be037871280e7 0x18c2053c44f0b29 0x14a410c823503f6))) (q (q (w 0xd6c1a6864d0dea 0x161c037835f0ca2 0x161a0b5c06f0aee 0x1ba0b5c16b0d8e) (w 0x5ae0b5818d8ce2 0x66e3fa8755122d 0xb9403481f70355 0x1bec1ad80b3089a)) (q (w 0x19c08384610e6e 0xa2c0c6819b0826 0x6aa0cec06f02d6 0x1b7c03483a9034e) (w 0xd6c059844d05ca 0x19c23087370df6 0x1bc0c6816b0516 0x66c209819d020e))))) (q (q (q (q (w 0x1a3c037406980de 0x127423388828337 0x169a0cec06f031a 0x2ec12489270b6e) (w 0x5ac037846f083a 0x16840df84e0833f 0x67c2ec85dd0bae 0x1a2c1fe806f08de)) (q (w 0xd6c24986eb0dbe 0x1bc0ce833d069a 0x1a42ca819b031a 0x164435c858a80d3) (w 0x214c0b684d70a8e 0xff40b5828b11a2 0x10ac47f806902e6 0x1a60c6806f00d2))) (q (q (w 0x1a403782bd10ed 0x7ec1cd419b831a 0x634034819b0866 0x160a034c06f0c82) (w 0x7d424a419b8696 0x18f20cec06f031a 0x117c13385951196 0xd6c322849d05ee)) (q (w 0x66c20b847d0992 0x3ec076817d0516 0x1a40ce849501f2 0x2344037816b031a) (w 0x1be467859480d3 0x5ae468818709a1 0x74a0c6c0690521 0x23240b8419b8d3e)))) (q (q (q (w 0x1a4287419d91a2 0x7e411c839a833f 0x5aa0d0c4850902 0xe6c37a80ed10a6) (w 0xd341af8239046a 0x1ec41be416b86c6 0x5ae328816b0fe2 0x5ac24f852b0c69)) (q (w 0x67c1f38595075a 0x1e0c2c3416b80d2 0x12fc289819d0786 0x74c27784f10212) (w 0x23442ca83ad030e 0x199c22c80ee833b 0x67420f816c81df 0x13c425f806910a6))) (q (q (w 0x23442ca818703a6 0x6740fa864c833b 0x7ac0f380ef03b6 0x67c2c8806702d6) (w 0x19e03481d7031a 0x1bbc1cd88a90dd9 0x1622034c1cb0f76 0x6e43be85950b36)) (q (w 0x22f411983e708a2 0xe5c1a686510342 0xe6c326872b0736 0x13344bc81d7099a) (w 0xec43de40ef83ae 0x10dc3da83ab0736 0x4a41ae83970cda 0x3be03380ef08de)))))) (q (q (q (q (q (w 0x228a094c52b0411 0x22ec3f883d10ca2 0x19c07781f903ea 0x5ae077808303ae) (w 0xfcc09b83fb0b15 0x12143ec84930b12 0x17fc12084630412 0x1f2c3ee88cb0e4a)) (q (w 0x7e445d80f90c3e 0x7d41f383ab0b2a 0x3bc04181d700ce 0x1564223418d82d6) (w 0x61c2c482cb0aba 0x144d3419d90a6 0x67e3be87730fe2 0x232c0cf819d0b15))) (q (q (w 0x16540fc88bb01f2 0x20c0b581d707ce 0x636077818d01da 0x6341a687190251) (w 0x7e445d83e70756 0x20c033816b03ae 0x3be389808381de 0x79c033838b0521)) (q (w 0x7ec31f41298106 0x4a403387750ca2 0x3bc09487ff01de 0x5ae3cc85948253) (w 0xa420c6c3a7115d 0x7ac1c5419d8106 0x19c0ce810702f6 0x4a604187130252)))) (q (q (q (w 0x4a4077895b0521 0x1a7a0cfc08300ce 0x174428141a182ea 0x3bc0cf819d0afe) (w 0x19e03380830252 0xa4403380fb0929 0x19c07d80690e26 0x23dc1d588ae80cf)) (q (w 0x19c2874069820a 0x1f4a041c0670c6e 0x2cc3a440ef80ae 0x19c04187208253) (w 0x20e316858680cf 0x14a20cec69d08f5 0x4c4055419f86be 0x672098c79307c6))) (q (q (w 0x3120cec06700ae 0x1940b080d70282 0x36c141804e834f 0x420d1c1a50346) (w 0x40c45380770476 0xe9c1d882268023 0x61c0b483ec8353 0x16520e2c067098a)) (q (w 0xb742ca41d78cd2 0x6260c4859483b3 0x16520f8c44d0b29 0x10dc23441f3874e) (w 0x7e621b846c83ef 0xba20fdc4370759 0x11642ca420f886e 0x92622f85948433))))) (q (q (q (q (w 0x11e2133c06708ed 0xb5c2ca427b80ce 0xa2616c8594850b 0x1652148c2db0b29) (w 0xb842ca42bd85c6 0xb66033849085af 0xe3216dc0670919 0x19c24742dd80ce)) (q (w 0x63e21b818e85c3 0xfaa171c45b0b29 0x10dc29742e980ce 0xc26368859485ff) (w 0xeaa196c4370d79 0x10dc36d432f886e 0xd4603386188697 0x10921aec6f70b29))) (q (q (w 0x14fc2ca435f80ce 0xdee033853886c3 0x1df21c0c7870b29 0x1e2c2ca438d886e) (w 0xe9e30685948723 0x11021b4c06706d1 0x19c22543ab80ce 0xdae033836a875b)) (q (w 0x11ea1f3c06708e9 0x19c25043eb80ce 0xfce2c0859487db 0x12921fdc6850b29) (w 0x1f3c2ca441180ce 0x107e3c48594882f 0x1652212c4370f3d 0x10dc17344418cae)))) (q (q (q (w 0x110e21b87c085cf 0x1652223c4370f39 0x18742ca44498e76 0x113641085948897) (w 0xe3a227c84d0b29 0x1ca42ca438f80ce 0x116e422859488b3 0x165222fc06709a5)) (q (w 0x19c21c44619116 0x118e43e85948873 0x1652232c6670b29 0x89c2ca44678aea) (w 0x11a603384c0844f 0x16521bac06706e9 0x20742ca446d9036 0x11de033852288eb))) (q (q (w 0x150223cc6f30b29 0x24042ca447b80ce 0x11fe427859488fb 0x77a179c06705e5) (w 0x20142ca41df80ce 0x123e0338548891b 0x184a248c0670a99 0x19c2a9449780ce)) (q (w 0x1286033856e8937 0x17c2207c437081d 0x19c30744a380ce 0x129e4ce8594894b) (w 0x115a059c0b30b29 0x122c2ca445780ce 0x12b64bf85948917 0xe0a1bfc37f0b29))))))) (q (q (q (q (q (q (w 0x11142ca438380ce 0xede21b83b6888b 0x131225fc6e30b29 0x218c2ca44c180ce) (w 0x8c60338230898b 0x1b3a005c0670015 0x19c21344c980ce 0x17e033805e884f)) (q (w 0x1652266c0670d6d 0x19c34b44d18e8e 0x135e321859489a7 0x158222ec45d0b29) (w 0x19c2a844d980ce 0x108e033842289c3 0x16520aac1550b29 0x16c42ca436586ca))) (q (q (w 0x13b603386fc89c7 0x1652277c5550b29 0x266c2ca44f18b7a 0xac6158859489e7) (w 0x13f603384370b9d 0xcca27fc7b90b29 0xbec2ca433380ce 0x140e337859485f7)) (q (w 0x149a100c4370401 0x19c24c443780ce 0x19e03385a88933 0x16520c6c18d0b29) (w 0x6a42ca41298252 0x143e385820e8353 0x177206cc04101b1 0x35a289c5d50636)))) (q (q (q (w 0x16ea291c065018a 0xc8a1b8c5e906e2 0xf1c42e452781f6 0x14a6028869a878f) (w 0x1382295c18706bd 0x147c1b5452f830e 0x211a1bbc3770a73 0xd3c059453f81f2)) (q (w 0x104c0bd89168a83 0x11a42c641eb83d6 0xdc61b885dc8827 0xbf4052812f1275) (w 0x150e0918110825f 0x1526001882d1049 0x120a2a5c1c5084d 0xefa1b1c97906c6))) (q (q (w 0x235c207810903f6 0xeb40dc81cb09ce 0x8ec21280630b12 0x1a2c1be82390466) (w 0xd8c07681050ca2 0xdf64a4834d06b6 0x18c0f387ff03f9 0xd6c072823b0c72)) (q (w 0xdf41b180ed09ca 0x2524328868b1292 0x5dc0b7406386c6 0x38447c84b70216) (w 0x78c0a5816c81c3 0x1e02072c1cf032a 0x3940e9847b0272 0x43425c853b09f2))))) (q (q (q (q (w 0x2e406f80b5021e 0x61c2a5835f036e 0xeb426184e709ba 0x10ea072c36b0aae) (w 0x6540cc8839107e 0x4f425c80e10a76 0x138425084c10272 0x394045808701ba)) (q (w 0xdac26e84e70aae 0x11e206ec187075a 0x1ae22684d500d6 0x177c2ee81bf0809) (w 0x1332042c08506ee 0xddc2298405035a 0x16842d685ab0596 0x8c0504085810a))) (q (q (w 0x38634c83ea8047 0x3962b183c504f5 0x66628882551321 0x6fe30580bb0a49) (w 0x8220f3c73f07d5 0xc840fd87070512 0x5c1e184f50d4a 0xe402180d284ab)) (q (w 0x6fe0df85d48087 0xf7a1adc76f0821 0x26402e86a50c96 0x250c2c8436380da) (w 0xf14240437d8b1e 0xcb41b5856506fa 0x26400f801709ea 0x8e43dd432d80da)))) (q (q (q (w 0x17419682890412 0x5c00f86a50642 0x1cc2190c06d0132 0x1fc2c483eb0a42) (w 0xc861b183210592 0x56e076815b1291 0x7c00e82550641 0x2c212ac06d0132)) (q (w 0x1fc1cb80ed01ee 0x21941d6858b0c46 0x2c602e825500da 0x26405882c70d49) (w 0x9541728207040a 0xc6c30040b180da 0x147c298830505ba 0x9d2163c4cb098e))) (q (q (w 0xb1c0df43218396 0x3140ad83210b92 0xbe410385890592 0x90417282f70d5e) (w 0xa9c43286c7054a 0xc02e807f0d4a 0x7c12a80b1002e 0x1a0a02ec06d0132)) (q (w 0x26402e8017003e 0x1b412a82e5040e 0x2c63e9858a80bb 0x144062c3eb099e) (w 0x6fe0f9882482b7 0xa920adc07f02b5 0x1b4048815b0e5e 0x79a0adc05d0616)))))) (q (q (q (q (q (w 0x56e0ad807f0906 0x34a12ac33d08d1 0x3cc2d042c781ea 0xb74074853681e7) (w 0x1a1c1ac89490b1a 0x1c1c19e81110202 0xfc197833907ee 0x974310803b007a)) (q (w 0x1be415384f500a2 0x97400b89910012 0x56c0ec82d509ea 0x174185806d00fe) (w 0x163412a835a807b 0xa9c00480910906 0x1b403f87a7053e 0x165a01fc05d0616))) (q (q (w 0xf1c1e284390f56 0x15942c8837d073e 0x43c32c810f06d6 0x164c2c783ad09ce) (w 0xfc001882f01d3 0xc2c164807f1322 0x1740ec81fb05aa 0x1fc074403f807a)) (q (w 0x97c3c688270592 0x76401e81fb007e 0x1a9400440e980ba 0xb5403680e90d4e) (w 0xfe02e803f04be 0x34c02180330549 0x232c0e280ea8087 0x10e2e480ed0086)))) (q (q (q (w 0x133c021803b0de1 0xbd417c807f07d6 0x17401f830b071a 0x9a439980088087) (w 0xe34103806d0086 0xf402e803f0616 0xfc03f81e68087 0x164424c859881a7)) (q (w 0x27421581fc81d3 0x3060f680c1093e 0x304074c0e90b25 0x66401e803f1292) (w 0x1741858043050a 0x3b403680030126 0x174185860701a6 0x3062b6858a8087))) (q (q (w 0x10c19e83eb0a32 0x15ca021c03f0592 0xf41858009002e 0x1b402e8043007e) (w 0x3b44798066802f 0xa9415a86d9072e 0xc2c03f87a70546 0xe6a01ec01700ba)) (q (w 0xfe07d83df0dce 0x1b401e80030126 0x97c4154017802e 0x10e1988864807b) (w 0xc3202ec07b01b1 0xcac1b5406d802e 0x1ee245839d0b1e 0x43c069c187036d))))) (q (q (q (q (w 0x3661b584bd0b1e 0x1ee105875b00f6 0x1dc23882d103e1 0x35c06882fd0136) (w 0x5c03f807a81d7 0x1b6001809900da 0xfac4b985150529 0xc3410588530942)) (q (w 0x202c10786ab00f7 0x34416381db0166 0x80c103804b0cf2 0xf0406c415b81ea) (w 0x1ee03d807f0616 0x214c1f585150a2d 0x1ec142830d0416 0x1b404c815b0412))) (q (q (w 0x19d203dc0030126 0x1aac03d82d50f52 0xb040fe81db101a 0x4cc092812b0412) (w 0x1b40ad80f5004e 0xc049809f0132 0xd640fb81aa80f7 0x2ca092c441031e)) (q (w 0x1240bf415b841e 0x1ec346876b01a2 0xc04980f5013e 0x2ac374865280f7) (w 0xc04980f500f6 0x27e21280d880f7 0x13741d6417f8166 0x63e0fd85490bda)))) (q (q (q (w 0x63c226837f0751 0x9e4104817f04c6 0x16c06b8853008e 0x7f40b98049029e) (w 0x1eec075417f81ea 0x764184898d0072 0x22440c7403981ea 0xce2075c00304b2)) (q (w 0x267c11f40cd819a 0x35c1a787a90586 0x26c01c80eb019a 0x41c096817300f2) (w 0x3d404e81fd00ee 0x12c1fc80d68073 0x33404f8208819b 0xeb426e816d026e))) (q (q (w 0x5ba04fc0f500fe 0x145426e82951182 0x86c066c3eb075a 0x1aac104823f0416) (w 0x35c1cb804b0586 0x214c01c809f0166 0x5fc083812d00b6 0x26403f81fd02e6)) (q (w 0x26c04e806d01ea 0x24c03d807900ee 0x82c06640398006 0x12e0b9812d047e) (w 0x159443c837d0881 0xfac26780b106d6 0x12c3658135078a 0x1dac001807f0226)))))))))) (q (q (q (q (q (w 0xe5c35582c310a6 0x86c1ea404b81ea 0xe5c161876b0096 0x514023404b81ea) (w 0x162a023c87904b2 0xfac2c384cf01de 0x16c0258209008e 0x1b404c81e900fe)) (q (w 0x24c03c809b013a 0xe406580cf0006 0x214c213403980f6 0x12e03f8426808f) (w 0x1fc03680ad008d 0x9c10440398072 0x44c3db8135050a 0x9c15f405b897e))) (q (q (w 0x82443c8424804f 0x4d403c80cf0226 0x102402d80270156 0xc3878431086a) (w 0x5f40fe81ed0cfa 0x2aa013c0f5038e 0x16e104873905f2 0xfdc09b84570b1d)) (q (w 0x119a03dc40904b6 0x214c03d83a901b2 0xf3c1ed813300b6 0x7f40f688c3004e) (w 0x40c0e3817d0316 0x1da4453405b81ea 0xa4453409b8006 0x4940ad409f8006)))) (q (q (q (w 0x13c0558237061a 0x121c04f8203040a 0x5ec08380770136 0x13e3b580f50d1a) (w 0x2b4025c8530095 0x274329804901a2 0xe402d876b009e 0x26404980f500da)) (q (w 0x181401cc07f0006 0x1340af86a8809f 0x344056842680b7 0x7a4429867d00b6) (w 0x27407a807f0ca6 0x36202dc1c30ad2 0x19fa036c4750786 0x14ac3ea40938cba))) (q (q (w 0x114413d85968137 0x7ec1b581f10ac6 0x24c1e083c50136 0x26400e801f00da) (w 0x15a432986cd0c0a 0x72c0e1805b002e 0x760dc803900fe 0x7e33f84090d21)) (q (w 0x7a02dc17b0e69 0xb9a00fc67f082a 0x212036c20704ae 0x3e43774085864a) (w 0x1c0403485688137 0x1dda04ec4090ace 0x7a402681fd0396 0x81c0348569020e))))) (q (q (q (q (w 0x1a604e83d90812 0x4140f286b101ad 0xf8413b83f70506 0x1ea04fc4090406) (w 0x19fc080814310a6 0x9dc1fb809f0ad2 0x27403483e10d4e 0x1a620482070406)) (q (w 0x1b203dc4090dc1 0x2400e841f044a 0x1ddc13b81a70282 0x159c0fe816100ca) (w 0x5ec0f4804d00b6 0x1a43f4820700f6 0x68c0fe405b8812 0x79408285670866))) (q (q (w 0xfdc17f814280cb 0x9fc21680d70f5a 0x10243f482770506 0x148a036c1e5020a) (w 0x50c47783f704fa 0x41420480370812 0x2142c4403783ca 0x1b401b407b871a)) (q (w 0x16c0328105031a 0x1ea01bc40900d2 0x1ac41fa407b840e 0x694068807b0772) (w 0x2160f281050386 0x1c01c80770149 0xfdc1dc814300f6 0xa1c13c8085115e)))) (q (q (w 0x10bc01b836706ae 0x414032818d00da 0x1024034809b00b6 0xf2c1a58416806f) (w 0x81c034803708de 0x7b41b385f6806f 0x35c020814680b7 0x1c02e406583d2)) (w 0x58403280f5028e 0x159c0f4804d082a 0x16c235864f020e 0x2dc3a9040e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,53332421115933),(8,7711567784658569765017),(9,1085494517749588166),(11,14161666199),(12,11275657359),(13,8892389113150192607367),(14,72844606683779739640062098),(15,76171477306276165736333480),(17,55616823422429918951276679),(19,4888635183645644653197180171133067),(23,1837521980254511180),(27,1085496716571181213),(28,86321797415051),(30,986402128183541899),(31,123709219791001),(33,995413179554685074),(35,13824638998),(37,13825663002),(39,968360241816330386),(45,8892384610649137119389),(47,48384350666774),(48,28110587807869520008265734),(49,1139532212229529633),(50,70730277794064993440997516),(51,10469244950),(53,124259512541298),(55,70730462468694406227099762),(57,127008761233547),(62,64078972100324597892792456),(65,109408252772430),(68,170430141087763),(73,74962293182703257513205928),(74,12322934001327489499150),(75,12987016787981905813536),(83,124258908258418),(89,995415378846400626),(94,120407060603014),(96,190230142091346),(97,123709286916303),(98,14629912590),(105,170432020135958),(110,558509583296110620),(112,47834259308566),(114,1896143544348737592),(115,157232310468622),(116,16913400042),(121,981868288160776225),(127,222104838832168),(143,1612345298024603689),(145,103365435777184),(148,76473745632143375913828466),(151,66801010747491558844711046),(152,74962256302711064495333524),(168,9335137998015013953709),(169,8855491120847081283680),(170,9187537018878160076914),(172,1085496716705767562),(174,1139534415481421978),(181,71335294367430789385797746),(196,99517816004722),(205,94902890647218711393550342),(206,5301862426),(207,76473192207307015183794383),(208,4169193871180073877510),(212,40047760311273757084720126559883165810),(217,130307229122760),(222,170432422887465),(223,1058472919313727602),(228,9335174031760170655916),(230,8855419053355559501905),(235,1062978720179241074),(236,120410953375858),(238,172631714603050),(239,8389017642),(240,563016481593065501),(243,14629994518),(245,16980517037),(247,76472675473257231524511897),(248,134154512908402),(249,129208120270962),(252,1117027411990839411),(255,12027736546106740891654),(256,616566683415326501548720767091),(264,118211460325511),(265,14462706768234112671750),(268,139104933027954),(270,118210990121095),(273,1040445877024571527),(274,127008022642823),(275,71032952232058840738758770),(276,75264487721597473333584079),(279,891425031574052344718489354278),(280,58830449360938),(289,15200626076826045120544),(292,139104664330354),(307,1693419988130267224),(310,131956025983003),(314,1121528812528042168),(320,1067469673812541582),(322,118211795902578),(324,120410819158130),(326,7932820613957418115208),(328,117112149532786),(329,1504246261309063182),(331,1504245711217672206),(343,183623811194950),(344,9335106467318923386994),(350,120410684416114),(354,896344759624742151614636867626),(361,846853145309220564801958363154),(363,118211661160562),(364,1711436585126035516),(365,1711436585663037500),(367,986406529182908563),(368,1711436585662906428),(369,136905641074802),(372,2147663886),(377,931043344219167655751412285492),(381,121510330515570),(385,1540279456911474758),(386,1540279456911474710),(387,1540279456911376406),(388,986406529451376754),(399,136353804386393),(401,1245207),(402,1117015867252736089),(404,8855486620552029077654),(407,15436898419),(409,66196436693305054948753422),(415,14631002247),(417,76473450479738995181469876),(418,131956831289383),(424,53332488683552),(426,968389381894381715),(430,1017933926604423282),(431,3758506006),(432,1139540463198052466),(434,1139527816330846322),(436,413),(437,420),(440,104581233990652157318070354),(441,9335038877586894831756),(442,3579082725447983906838),(443,517963990832963606),(444,157232310493198),(445,5906292806),(447,8523382168583935721586),(448,76171477279255118197964914),(449,50583642456090),(452,544988887400505424),(453,1139543212648005808),(455,53332220182560),(456,1139534964968824946),(467,1058473471284658290),(469,66528238829624),(470,432),(472,72846451650959024357851345),(475,9298276019114752237646),(477,8560329705974331482318),(478,132506990543009),(484,195166199758854),(489,563016481593057309),(491,1360118426768850985),(495,15101296793),(499,416),(501,428),(502,3355787290),(504,986402131270672523),(505,124259646742642),(509,124259109585010),(511,15101198493),(520,2147696662),(521,123151476981792),(523,1121528814138876018),(524,9298244509316563935374),(527,1062978720179503218),(528,157232310493206),(529,6107168782),(530,1040451375120064627),(531,1745010702),(532,8892398123648451748008),(539,8389484594),(545,1135044009322422387),(546,136903359094898),(547,981902930294153331),(548,9003029041347177382002),(549,74962256311735308865028210),(551,136905574072434),(554,8195009592078595304595239553302568),(555,6912557070),(556,76171182131349938308202610),(557,9335038901779036323954),(558,136904365744242),(559,517972787932479526),(560,1121530463406317682),(561,1017937225139748978),(562,1139547610090455154),(563,9298276030114096889970),(564,53332488618016),(566,124259244089458),(567,16980582641),(570,124258907996274),(571,4026941466),(572,120410952876146),(573,7181140018),(574,1139547609687883890),(575,1139547610694869106),(577,15033630753),(582,1058472919582457970),(583,3221569574),(584,6912606222),(586,139104395993248),(587,5301862422),(588,8389533803),(589,4026875930),(592,7718010906),(593,113260166905878),(594,6107168790),(595,8302003222002040750194),(596,544997684231667760),(597,1747430194349965352),(598,990912328974811250),(599,213856219643910),(600,8486466158039661658246),(601,216055242899462),(602,218254266155014),(603,213308745809960),(604,222652312666118),(605,224851335921670),(606,3449143),(608,7717863450),(609,3547451),(610,1058473471284396146),(612,66194370657973198062354454),(614,63779392602162),(615,3514655),(616,1139547609687761010),(617,5838733338),(619,9187537021626939244658),(620,596749969571990183645884940344),(621,544999334170386520),(622,3547439),(624,7181058074),(625,8671010164368401842290),(627,3547447),(630,7181139994),(631,1058472916428152946),(632,8338896712343852466290),(633,118211795402866),(637,157236001505306),(638,554663031952743786333545431062),(639,1049465721200459890),(640,166033168400426),(641,8302030246898474532978),(643,30830486416546749686562822),(646,1117024664621220021),(647,72543851193611650849718387),(649,9150593986729276547159),(650,3514703),(651,1504315530608689166),(652,3514715),(656,3514711),(659,15100813335),(660,113812741693455),(663,7718395930),(665,213310893555784),(666,170430141235250),(668,343),(671,15101190301),(672,8302030246898272804978),(673,103365301502086),(675,3416427),(677,7717732374),(683,3449203),(690,3449191),(691,132505983885488),(692,16174710961),(694,190221686366290),(700,139103322103961),(701,1288149350664634390),(719,1630433370859986986),(740,157244792766486),(758,1360215745761771534),(762,508960090113040416),(769,113813011112078),(771,114363102445707),(776,126458467762203),(778,98968060395691),(779,5111783787105867728239913338519752),(781,8670983144970466771151),(784,1058470171944542347),(786,1085494517682487497),(789,166033436835854),(790,113812808974422),(791,118211527385238),(792,72846340956976084891861126),(793,12416606354),(797,132506252337312),(799,132506252288160),(803,183623744045126),(805,1013431426891784399),(806,139103322103968),(808,139103322218696),(809,12416549017),(810,1139531116141191322),(813,132506252435616),(815,166041959661582),(816,101716906573977),(817,990912328437547147),(821,166033437286448),(827,13208413754460270542886),(830,132506251927705),(832,126454307012635),(836,8707921672962785812686),(837,15101198489),(841,986406530189934742),(842,126458467663911),(847,229707772936142854),(848,1918659564040838266886),(849,166033436753934),(851,132505379938511),(853,131956429406289),(854,1139543212648317098),(863,157235464585238),(864,1085495068646342832),(865,9298172442926768193692),(866,123709756661920),(867,132506252443855),(868,1058466323049865370),(873,1040449725315760270),(874,123709890977992),(875,968388282987135177),(878,31736405927919789812039686),(882,1558304301049856079),(885,132506252378321),(887,15101173920),(895,120410617782426),(897,166041959579662),(898,1008927826593300680),(899,127007620407462),(906,12765709902292852490266),(907,32039412254177976394006534),(908,1139539913509396685),(909,1139539913509298381),(914,129207784521866),(915,1139531116678127770),(917,131955691233486),(928,8892299034010014261387),(929,65894353303314524758671559),(930,119856968712215),(934,9298140911124588765262),(936,1062978720179298418),(937,8707921672962785788108),(939,132506990280809),(940,76473450479738995382894798),(941,127008023134415),(942,4206335084793312657414),(943,4206317070394803175430),(944,131955220676623),(946,9298240006267967611082),(947,846776247560437913),(948,15637487750),(949,12684951709),(952,14429085719),(954,1139543212648267957),(956,1062978718636040331),(957,139103053611165),(961,183631797157967),(962,132506990485680),(967,1085496717980950733),(968,14429634631),(971,127008761258150),(973,513466439257178127),(976,9298244509318174744777),(977,1666466566462398514),(978,120960977158219),(980,121510733349021),(982,127558852821160),(983,1040449725651320982),(984,136904768807138),(985,1085496717980852429),(989,16712007833),(991,139104060407965),(993,1612416766616059942),(994,15101173963),(996,15503843351),(997,129207784661199),(1000,1058462474557808840),(1002,1058472919313989746),(1003,986399382491603098),(1009,157236001505294),(1011,5132063720829772909830683879964879),(1025,118211392749703),(1028,27447746566),(1029,123709890822301),(1041,747734221765796387574675292166),(1042,127008761233542),(1044,1612398074918617126),(1045,986402131404865678),(1046,1040449725651321031),(1052,170432020283430),(1053,127008023109782),(1056,76472638732920062094139546),(1057,234210822807764998),(1059,123708950970525),(1064,129207784546474),(1065,1687567),(1067,188022394642514),(1068,113260167282715),(1069,131951865233435),(1071,109412682375302),(1075,7416311777694326096007),(1076,103915929796765),(1080,1135028616763613340),(1081,9298172442926029996188),(1083,1139540462124204220),(1087,1085494518957547689),(1094,199018853261410),(1095,9150666051479267770541),(1097,8892398125847945208020),(1099,1058466322915647630),(1100,68008866511834724789551238),(1101,7932928706946014584967),(1102,132506252353551),(1103,1058466322848104590),(1106,123709756276893),(1110,9150666051479267508390),(1111,129758144512172),(1113,8671005660219421343883),(1116,13872496542763753201720),(1118,136903225057464),(1119,170432020283414),(1120,126457662259239),(1121,136905372401833),(1124,1884199),(1125,14631010331),(1132,103365905481785),(1135,4549855657513092737182362124116101405744381958),(1136,123159127523343),(1141,26105569286),(1144,103916265250969),(1145,15101296797),(1146,15101288605),(1148,26105536522),(1153,234211372563652614),(1154,11438341440277997469723),(1155,27179237391),(1159,16712106137),(1162,172630506700850),(1165,138553095626845),(1175,136905372786872),(1176,66196547657538609962229900),(1179,6789154008234084860039),(1181,8154420235271450837128),(1184,57495520299320238845096499909224529946),(1188,15033663521),(1190,9150666051479267508358),(1194,1085491220087267537),(1198,157244793151520),(1199,136354072559643),(1203,1139543212648317100),(1205,138553095847963),(1206,1785883),(1209,119860592492571),(1212,10470228001),(1213,1139534415481405600),(1223,1139543212648317117),(1224,1085484072322023622),(1227,123709756670109),(1233,968388282987126918),(1236,8302021239699354034383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209567,get4 s2209567 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209567 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5e3ad80171075 0x176188807f06e9 0x172034c1f30f95 0x11d202ec33d054e) (w 0x112a036c1f3000a 0xfec23184450762 0x1ee1d381f3040a 0xaec1cb88930779)) (q (w 0x2cc27182090896 0x1b403d82e5002e 0x160018005074e 0x55417187c50411) (w 0x7cc002844f07a2 0x6fc3ea83a7024e 0x1b62498392800b 0xb9403687b10701))) (q (q (w 0x86c1328449000e 0x82410b8233046a 0x7cc428848d03ae 0xb8c230406d800a) (w 0x984113407b80da 0x22b41f180210012 0x860f9841b0202 0xa1401086c70e85)) (q (w 0x214424681d70522 0x1b41f98205000a 0x11d2010c07b03e6 0x86010807b83e6) (w 0x1c132829908c5 0x14428848d0042 0xe5a010c1f300da 0x84124849d03ea)))) (q (q (q (w 0x860f9806d07e6 0x1b61c982330581 0xfcc24980b30891 0x7d424e406d80da) (w 0x193410486510492 0x101c0f9806d042e 0x1a22036c005081a 0x5ac1c940858186)) (q (w 0x1b41b080850137 0x85c3e8409d83e6 0xd8420f809d013f 0x26a036c00500da) (w 0x140f98085013e 0xa641c94085883e 0x21410383f30ea6 0x21600281f3083e))) (q (q (w 0x6a204dc1f308c5 0x1164363809b08da 0x7cc102820707e6 0x8404283ef00da) (w 0x7cc08187ac8137 0x6cc042409d8316 0x4843d6409f8136 0x1e5c11a84590d82)) (q (w 0x1b400281f30406 0x26c010808507de 0xd3c1ca4005813e 0x18603083048043) (w 0x82c10f837b0b11 0x80c0a8888e80db 0x107c1298129115e 0xe4423c87af081a))))) (q (q (q (q (w 0x13c41c0408583e6 0x26e0f9800705ae 0x2760c5850d0139 0x27423381031299) (w 0x11d414287af0406 0x276112809b03e6 0x27204fc4f30f5d 0x11420f809f0812)) (q (w 0x2144112809b0012 0x135a022c1f3013e 0x7cc04f825b08ba 0x1852022c085008a) (w 0x13140c481110202 0x2416b84ff014e 0x27c4288225008a 0x3c283404583e6))) (q (q (w 0x38418c802b016e 0xb2c1bb82e90822 0x26e3ac8774810b 0xa5c25982ab0425) (w 0xba428a808b0526 0x26c1a1409d87d6 0x27e0ed81d28137 0x109a055c0f7108d)) (q (w 0x30c16040b18ec2 0xe6c37788bd05c6 0x2de07d81cb121e 0xd141d684e70369) (w 0xe600380388197 0x2a066c2b90451 0x73c0b6400b81e2 0x36610b8606819f)))) (q (q (q (w 0x2522075c0510e05 0xc0a077c34d06b2 0x165c2c6831b0a72 0x3b424180a90396) (w 0x8dc10580990b12 0xc11580070592 0x3b403e897881ef 0x8407b833a8203)) (q (w 0x8ac10282370202 0x264076825f0536 0x8601e8003000e 0x8fc15383890b19) (w 0xf7406b833d0f52 0x194c0e3859703d2 0x162404c80a90396 0x24c44c880070006))) (q (q (w 0xf401984831292 0x35e010825f01da 0x35c07bc23b0c0d 0x86010894907e2) (w 0x35e01080ed1149 0x4061ef864b0d15 0x8406b810592f2 0x1b5432580d88043)) (q (w 0x1c1a06bc25f0672 0x3dc05481c70032 0x25241f88217053a 0x26401080d70906) (w 0xf412f80070006 0x1d04074401981da 0xcbc3e583390f52 0x25241b98931002e)))))) (q (q (q (q (q (w 0x3b401e80330906 0x8612f80190612 0xd3c325868b12f1 0xcd44d483988067) (w 0x3b400c80210066 0x234174401984be 0xf400c80510b12 0x1b5432586d70043)) (q (w 0x104a04cc25f0cc6 0xce419e829d054e 0x6600c809904be 0xc24197862101d1) (w 0x5cc2b3409984be 0x2641d684dd0bda 0x6442082150412 0xce400b832f0c42))) (q (q (w 0x97c184803d00a2 0x2324075401985aa 0x1b2400b83ad09ba 0x66010803d0032) (w 0x186c4a4805d0b19 0xcbc14084ad03b2 0x18841fb88971166 0x2fc02080ad04be)) (q (w 0x163a010c0190076 0x1ac2c888c908be 0xc15284b10416 0xea400c803b04be) (w 0x14bc2c840038042 0x6405f89488043 0xf600c80bf020a 0x1b4c2c480ad09a5)))) (q (q (q (w 0x6401d825f0006 0xa3c1834003807a 0xee0ec83368033 0x56201ec7910ced) (w 0x10615984090ef2 0xc60e9803103a9 0x1760f984290ea1 0xba204cc2ad0665)) (q (w 0x9bc23440bf90a6 0xfac28a82a90526 0x36603c820881af 0x126c09c813d0d3d) (w 0x3ae1d684c303aa 0x3de22186170401 0xe6a082c1f30f59 0x1504405834f088e))) (q (q (w 0x120c4bc853f01da 0x4460768483072e 0xc4a01cc0390011 0x8ec146850f009e) (w 0x19f440585410466 0xe5c1a7839b0a7e 0x162c1e985988227 0xb0406685850b2e)) (q (w 0x18c1cd86ef10e2 0x3b40888113072e 0x165c0f085988243 0x48401980f70b0a) (w 0xe5c031833d0736 0xce07681110226 0xbd4465804b0621 0xcc31d89550dd6))))) (q (q (q (q (w 0x444089839b072e 0x40c44c403381da 0xbf417d86330316 0x129c061808f0122) (w 0x12e1cd83970a06 0xce07681110066 0xeaa031c8f9084d 0x1fc0da40c3870a)) (q (w 0x16e201ec10f007a 0x18a07bc5e501e2 0x42c08684b711d6 0x5b40b7813d0272) (w 0x1632031c3ad09ba 0x64403141038066 0xe6047803880c7 0x70c00880a50422))) (q (q (w 0x5cc031885300ee 0xcc4a481e503fa 0x4607681110386 0x2443298023020d) (w 0x252401c81108047 0x23c44a440398066 0x28409581fc80c7 0x217c1aa4077838e)) (q (w 0x240388077051a 0x36c01a833f0072 0x252408880ed01aa 0x71c05240358066) (w 0x8c01c876b00e3 0xcc4a4803503d2 0xd607681110022 0x29203bc0bd1291)))) (q (q (q (w 0x7a4011803900c6 0xcc4a4811101da 0x1a4c104408f8022 0x1340518025002a) (w 0x36c03b80910046 0x3b401a808f01aa 0x4401989490222 0xd60488866804b)) (q (w 0x28c026c2370629 0x3b43d480350072 0x9401989490222 0x134038802880ef) (w 0x28c01c811101da 0x13608880ed0072 0x1dc0ab833f01a1 0x3b4008802303d2))) (q (q (w 0x44402680331292 0x23e048880280e3 0x157c11288b90b1d 0x114c0dc859306d2) (w 0x166403b808f0166 0x24401280350ef6 0x1c40fe81cb0b2e 0x44026802303d2)) (q (w 0xcc08880ed1292 0x28438284d88143 0x165c04780b308a6 0x1c40fe81b90396) (w 0xd40f4877b0b32 0xcf403b804d0046 0x252408880ed004a 0x822011c0110066))))))) (q (q (q (q (q (q (w 0x71c112821d003e 0x41a00fc09103fa 0x7c0f480631136 0x8c03c801101da) (w 0x11cc01989490222 0x3942b8401f8912 0x76c3b582e1004e 0x10540328160804b)) (q (w 0x18bc1048705006e 0x940fe86530092 0x1a9c00f80390012 0x3b40c5807909b2) (w 0x2524088802300ea 0x163200fc0110066 0x442b4801f0186 0x76448d401f8066))) (q (q (w 0x1d40c5858d03e2 0xcc4a481110046 0x16a012c4890022 0x9e3c28209006e) (w 0x24c18a84151059 0x7f40e3801d020e 0x9c1fe82d903b6 0x1e41b4856b08ce)) (q (w 0x1d407685690316 0xcc4a481110046 0x9424484730022 0x11c400f801d88a6) (w 0x44401180790912 0x4423980331292 0x1e4238801c803f 0x122423981110046)))) (q (q (q (w 0x7601989490022 0xe141fe875704cd 0x15ac00e82e105b6 0x7f40ed83690abe) (w 0x442b4801f0372 0x76019858d01da 0x7b40f5866103f9 0x7e2b4894901da)) (q (w 0x72c461886903f9 0x7c2cc801d0b2e 0x44400880ed0ad2 0x1da2008c0331292) (w 0x760548315002a 0x3b40e587bb009e 0x2524088802300ea 0x24401c401f8066))) (q (q (w 0x246c06040258222 0xd612c87d6804f 0x12241f58519004d 0x7f406480350b1a) (w 0x8dc10480290256 0x1e418883150592 0x2407680250152 0x2524088802300ea)) (q (w 0x5418a40098066 0x44407680a90012 0x214c28b4009804a 0x159401e862d0d56) (w 0xeb41b5851509ce 0x164c2cb830107d6 0x9400f83150416 0xcc00480110372))))) (q (q (q (q (w 0x136c15780828013 0x82c0608385070e 0x11e418883150592 0x11441f585150a32) (w 0x7c2cb8301093a 0x442c980dd004a 0x25240f68103018e 0x7e01980090b32)) (q (w 0x2cc10e862f1345 0x37400f80ef0ef6 0x9400485990b26 0xcc4a480c70022) (w 0x111c40540098222 0x4642383970166 0x7e2cb84a90b1d 0xe0a008c0110735))) (q (q (w 0x1332011c4110ee2 0x46c1eb40258592 0xba429080188053 0x18200cc38f07d6) (w 0x8b4007802b04e6 0x104417483510a42 0x13f42ea83eb00be 0x2ec2ea400f86ee)) (q (w 0xd604680d28067 0x23427d80850065 0xe62c483eb099e 0x67201ec4990bb1) (w 0x1142c440498176 0x108a022c07f011a 0x5c2c4404d90a6 0x16e10582d2809f)))) (q (q (q (w 0x4c2026c04d0b15 0x7cc262879701b2 0x1860ce858680bf 0xd243b280430701) (w 0x13bc03d404383e6 0x18e0f9835d0512 0x8241c982390775 0x1960f9834d0e32)) (q (w 0x1622038c3590f49 0x2b4264407588f2 0xadc00940778822 0xc6c03b4013842e) (w 0x1e60e881b680ef 0xfa2041c2b112f5 0xfa2042c13b0806 0x1d2047c13b029a))) (q (q (w 0x1f9a048c07f011a 0x822049c3a90722 0xc54020821509e6 0x2642f440418126) (w 0xd0401140938bf6 0x2663b283388047 0x1ab44b3814f0715 0x149c2bd40a1931e)) (q (w 0x1944051c39711e6 0x2961f584cf084a 0x1bbc00882f506d9 0x1fc2938311072e) (w 0x15ec07c80108153 0x461f584cf0152 0x2340f340a5814a 0x29605280a98b12)))))) (q (q (q (q (q (w 0x2cc1f584cf0145 0x1b52052c0a9014a 0x149c18a83970436 0x29605280bf00fe) (w 0x2942c4808d017d 0x2f647a84a2814b 0x86423e84d10391 0x1eec07a801c8183)) (q (w 0x175200ec1cb0b5e 0xc4416486e5004e 0x30e03f83eb0a32 0x17042e683410ad9) (w 0xc4406182c90b7e 0x79c03f80450b22 0x2cc06083eb0a32 0x16fa060c0a9014a))) (q (q (w 0x2572061c4a5092e 0x2232064c3eb099e 0x7b424f83fd0f36 0x108c01185af0b9a) (w 0x17044b985c50016 0x2941d780c90b7e 0x151c04380450166 0x16fa022c0c307ce)) (q (w 0x12942ea85130032 0x3040228589011a 0x2ec0114019814a 0x72c3a285a30b5a) (w 0xb2421e8451090a 0x1fc1b585570622 0x7343c18314808b 0xfac28a80490baa)))) (q (q (q (w 0x204022846f00fe 0x2c00e40c1830e 0x3042df85c10b3a 0x1fc04680810b12) (w 0x7600c80a503ce 0x78c07e852f08a9 0x172c2e0800b0046 0x23e425c84f70092)) (q (w 0x13042508149005a 0x155c1d780bb0846 0x22c043818706d6 0x30c04685890b16) (w 0x6600e8019014a 0xd1a00ec0a50b19 0x12642fa809705e2 0x18ac085814b02f2))) (q (q (w 0x274127847b0d46 0x2e4285852d09be 0x35c1bc880911d6 0x133c26e8057033a) (w 0xda41f583ad0a62 0x23419383af030e 0x6400e808b010e 0xf241d0401d892e)) (q (w 0xedc21b81df0876 0xdac2ab81870b9a 0x4e44838454805b 0x133c26080e70a5e) (w 0x12f40de855707d6 0x7e2024c18706d6 0x3d41ac849d03de 0x2b442c872703da))))) (q (q (q (q (w 0x16242ce802d0092 0x234043808b0102 0x742e58019075e 0x64048802d817e) (w 0xdfa02bc4970093 0x76401d86ff06a6 0x2b442c80770b12 0x15c2e585c10822)) (q (w 0x64052802d0092 0x12143d18310805b 0x2042c4859d0396 0xee0c3807f011a) (w 0xdac2ab801d017e 0x54c446401d805a 0x24405f402d8bd6 0x1f2400cc019003a))) (q (q (w 0xe3a024c1e7003b 0x6202bc2e90a52 0x1b402b4097802e 0x1b1407d831e80af) (w 0xae40ae80e8813b 0x1b442b82a30592 0x2b444f858d013a 0xba4208852100a2)) (q (w 0x25c2c4801907d6 0x70204ec01d0092 0xa4483819509d6 0x22fc05a813f08f6) (w 0x162418d831d030e 0x2b444f859100ae 0x104425e84dd00a2 0x641b583ad05d2)))) (q (q (q (w 0x27400e8049012e 0x59c121802e8093 0x3449788090bb6 0xcc45f80350372) (w 0x162429f8039001e 0xba4208857b002e 0x6414583af0f92 0x12f41f584cf06d2)) (q (w 0x19a006c04906d6 0x3e00c801d0a7e 0x65425784e90381 0x2d401a847b0232) (w 0xc7402a8187117e 0x3c2c8858d00ae 0x2b444f80170b12 0xba420880510056))) (q (q (w 0xdac25e800d003a 0x3600c804908e6 0x3e0e5892f016d 0x7609f875f0461) (w 0x227c12080b50b22 0xac02a80ad1056 0x234174841100a2 0x13c0068019075e)) (q (w 0x6400b80a90032 0x5e07d865a801b 0x661e6887f0209 0x7cc031878f0412) (w 0xe615c83fe8057 0x5cc0b1809f03f9 0x202409c88de8093 0x245401881d3016a)))))))) (q (q (q (q (q (q (q (w 0xdac2ab81870942 0xc608683ad0986 0xc42a580df019d 0x130c0dc80350092) (w 0xeb41af84bd09ba 0x162404680ed06d6 0xebc018c1870012 0x1d9c0794049801a)) (q (w 0x2ec01981070ed6 0x12ac29a404f81da 0x43434f819b11d6 0x5b4351811702ea) (w 0xdac25e80df0172 0x16241d684c309ba 0x7202bc13f0012 0x4342c880e900e2))) (q (q (w 0x37c05c80b50e06 0x25241d684dd015a 0xa04120801c80e3 0x7b424f8365030a) (w 0x164407484e106b2 0x109c028805500a6 0xebc034894900e2 0x340048589011a)) (q (w 0xf44b540718092 0xba01ec0bb04da 0xb4446806d04e2 0x14ec12083a3054a) (w 0x61448384bb003a 0xf9c2a383af09c2 0x109c029805500a2 0x6e429a4097811a)))) (q (q (q (w 0x5d408681fd0d3e 0x1a8c0f6817302ee 0x2e4136803d0cbe 0xdac25e80ed01be) (w 0x242c483ad09ba 0xa0443b403d8b22 0xd9412086030542 0x14c0f68185003a)) (q (w 0x25c270805100aa 0xebc2c8803d084e 0x1c40048589011a 0x25e00689490092) (w 0x90438b826b08b1 0x16640138715059a 0x9e1f280090b12 0x82408282390445))) (q (q (w 0x17c1b281230a86 0x9c23f871b03da 0x154029858b0b1a 0xfac28c842700a2) (w 0x242c4808d01da 0x344a484830516 0x25c4b6804903e6 0xc5c299402780e2)) (q (w 0xb41068857048a 0xe8c16982c9058a 0x90429e851d0676 0x43400e88eb1012) (w 0x37c05c80b50d46 0x164409f808d015a 0xeb426e83eb0a42 0x242c483e70a8e))))) (q (q (q (q (w 0x12642e6402d864e 0x23401680b10d7e 0x16241f584cf0b22 0x15c07b402d8012) (w 0x74120833906b2 0x2e405a86a3021a 0xeb426e80ad01be 0xebc016804700bf)) (q (w 0x16440138049011a 0xb600680090b12 0x11c01ec03d1195 0x242c4808d005a) (w 0x5c2016c027001a 0x1e5c08481b703a2 0x37c04c82570412 0xdac25e808d015a))) (q (q (w 0x242c483ad09ba 0x16240f9808d008e 0x8f449b40718012 0x82c19283a7104a) (w 0x29c16480e110ae 0x6dc0da81810372 0x1c6410487970212 0x148425e807108fe)) (q (w 0x23407683eb06d6 0x18c0f980090b12 0x1240168027001a 0x82c039872480e3) (w 0x73404a82af0482 0x2ec13689730066 0x1c03d403381be 0xe0c12082c90e4a)))) (q (q (q (w 0x7cc2e6874d0e2a 0x1e2df83eb0a32 0xfac28a8033008d 0x340048589011a) (w 0x12401681f3004e 0x159c1b7402780e2 0xcec19c87d70512 0x43400e82410c4a)) (q (w 0x2d432f86a302e6 0xebc05680df0172 0xb61d684dd0b22 0x90428d805b0549) (w 0x14c0c2801d0002 0x109c270805100aa 0xce1f58521011a 0xb432a801308b5))) (q (q (w 0xebc1938033015a 0x16242c880270092 0x1632009c00d0012 0x91c152806d005e) (w 0x61400e84bb0482 0xcc028805500a6 0x2341d7842709c2 0x242c4801312da)) (q (w 0x4e00685910092 0x14f40bc83a3011d 0x434475880909be 0x37c32f86a3022e) (w 0x151c1d684dd0b22 0xebc009804707ce 0x340048589011a 0x4e013841d0092)))))) (q (q (q (q (q (w 0x82200cc1f30031 0xb60f980630f1e 0x7f405d81db08ed 0xf3c036805d0a26) (w 0x6e408484c50faa 0xfec0c0835f036e 0x3b420b87b30412 0xb41b584bd011a)) (q (w 0x9c02481f30032 0x3400485890026 0xdc2058752805f 0xce07688cb009e) (w 0x109c35f800711c1 0x89c1e7805d0066 0xb41f584cf005e 0x4c0f980a10032))) (q (q (w 0x340048589011a 0xe62003c0270092 0x3b407482b1033e 0x4e0038049001a) (w 0x11c2c980570b21 0x340048589011a 0x10c1cb40138026 0x1940078381057a)) (q (w 0x3e002806900c6 0x3c4bc88a50009 0x3400480ed0026 0x18ea007c0070092) (w 0x1bc104401381da 0x6624a87a10dde 0x2341cd889d0189 0x6407680090b12)))) (q (q (q (w 0x12400680ed0026 0x12006c007001e 0x124007800d0056 0xd643df4005800e) (w 0x14bc4648904800f 0xdac25e813f030e 0x3600283ad09ba 0x43c01a400f8b22)) (q (w 0x4e00485890062 0x6da00cc4990be5 0x43c0bb81750d3e 0x9e05c80190cd6) (w 0x774275831d0381 0x241c26480770052 0x9c2f280cb0bfa 0xdac25e8591027e))) (q (q (w 0x2341d684c309ba 0x15427d80b5015a 0x9e1f584cf0fc6 0xd64003859f0671) (w 0xa60bb81a0800f 0x19ac08781b710b6 0x15401380070b6a 0x1f8c21080ad0172)) (q (w 0x164409f808d09f6 0x133c007806b0b12 0x13741b584bd07d6 0xea41f38547075a) (w 0x642f74027800a 0xae09f84570033 0x43c0b988d90369 0x76c00c802d8cd6))))) (q (q (q (q (w 0x12f401580df09da 0x3b41d684dd06d6 0x37c22b805e8033 0x7fc125402b827e) (w 0x1424282801d05a6 0x12d4259802d0a36 0x14c0c281db0002 0x109c27084ed00aa)) (q (w 0x23400c802b0d7e 0x12f426e802701da 0xdac1d684cf0a42 0xc9c035858907d6) (w 0x3c2c880050752 0x9b424c896a8003 0x4fc014848e803b 0x17f401185da804f))) (q (q (w 0x6bc02980270bca 0x138407385890116 0x133c00e84fb0822 0x154014401d87d6) (w 0x19ac0878457120a 0x4fc30880b904da 0xeb426e836b097a 0xbcc08e869e804f)) (q (w 0x52c0f180c706e2 0x123c27c855b0592 0x14c4838465014e 0x6040c181af035a) (w 0x13b407380870116 0x1224013841109c2 0x157c2678519003a 0x141d4836907d6)))) (q (q (q (w 0x40078591027e 0x223420081e2803b 0x17842f783a301e2 0x241c016853b09f2) (w 0x12f426e85470912 0x109c0c1818503b6 0xdac1d683e70032 0xf404684e109da)) (q (w 0x7407680090b12 0x1644002800f0002 0x10ec17782ce8003 0x204022400f887e) (w 0x8c2f9401d830e 0x1e4432340238bae 0x35c404850b049e 0x1fc071808b0076))) (q (q (w 0xdac2ab83eb0a2a 0x23040db40278172 0x94049402b892e 0x1a840dd81970b96) (w 0x124441c81390236 0x3c1d0810f08ae 0x2024013853d0a3a 0xf9405c80b501c6)) (q (w 0x162404583270aae 0xcbc3e5802b011a 0xdac25e81870002 0x43e58061000a) (w 0x121a012c005065e 0x11cc0e081150652 0x6e4040807f000a 0x172c0de84b6804f))))))) (q (q (q (q (q (q (w 0x2c1268940805f 0x2e2fd85dd0486 0x9c00581bd1085 0x13a427b8509032a) (w 0x59425784b51072 0x14c2c4813902d2 0x128426080870116 0x67420880e709f6)) (q (w 0xf940c3802512da 0x146426783690002 0x2e1b584bd07d6 0x960e880290a01) (w 0x227c01585c30b8e 0xba424b805100aa 0x12f405680b90122 0x9e1d684dd06d6))) (q (q (w 0x104427d807f00e9 0xc61f584cf004e 0xecc4af83c50f75 0x6c448183a50376) (w 0x74409c81770a7a 0x1d1422b84911012 0x159425e80e30116 0x1434a861106d6)) (q (w 0x15401240338176 0x1a5401982e9036e 0x2ec05c861104da 0xeb426e836b097a) (w 0x43c4144025800a 0x1d742c78033862a 0x21c04580530b12 0x104407384fb00fe)))) (q (q (q (w 0xf940058031004a 0x15941f584cf0002 0x92005c00506d6 0x961f28005004e) (w 0x115a005c00b0b19 0x163c013c10f00f2 0x12f42c4808d01be 0x2c018c00906d6)) (q (w 0x37c0134035800a 0xde0048589011a 0xf61b584bd0025 0x52c41140438016) (w 0x1d7408f80eb0d3e 0x6dc0da80890306 0x154029858f021e 0x10c01a8427008b))) (q (q (w 0xeb425e856509ba 0x1400083e506d6 0x2c0048589011a 0xba4048858a8003) (w 0x115c2eb400b90a6 0x9d201ac0e30122 0x6d42cb83370372 0x162403b87a904a2)) (q (w 0x1ac20c882b1192 0xba42e4800700a2 0x2ec005803500ce 0x133c09f83a9015a) (w 0x151c1b584bd07d6 0x2e006800507ce 0x13cc10587c30c61 0x123c18a880302e6))))) (q (q (q (q (w 0x163c2c3807f0b12 0x67420884fb035e 0x133c09f800b09c2 0x141b5856507d6) (w 0x2e0008591001a 0xb3c17582ed06a1 0x46c07f8197099a 0x115c24888390272)) (q (w 0x147400783a1021e 0x38c40484b90a7a 0x2e405d81870116 0xdac2ab84bd016a) (w 0x6dc3e58694801b 0x234006400f8056 0x2ec1b584bd001e 0x360c3832f07ca))) (q (q (w 0x742ab87cb0075 0x2342c4819d06d6 0x2c19780a1001a 0xed2007c0050002) (w 0xc54011820b0dba 0x20e40ca802f0f96 0x4e407388f902d2 0x133c25e8565027a)) (q (w 0xfac1b584c10942 0x1fc0ce8187065e 0x2342c4808b010e 0x419780a1001e) (w 0x1044002800b001a 0x36002800b001a 0x47c07f81bb045d 0xdac25e85650362)))) (q (q (q (w 0x1d740e881390a8a 0x175c01a88f90972 0x2ec05c80910d2a 0x8a007c08b010e) (w 0x761b585650066 0x162403f846f08f2 0x39c029875d011a 0x22c00283eb099e)) (q (w 0x214a011c3e5010e 0x8c23c801d0082 0x133c07380530eba 0x21c03f83e507d6) (w 0x1404685890116 0xf9420e8005001e 0x14444f8852801f 0x2ec05682e90b16))) (q (q (w 0x4005800d001e 0x4006800f0822 0xf4005c58d0016 0x5e41d18084801b) (w 0x20242f984df0a7a 0x42c086800711d6 0x5b435186810c22 0x4fc05680df006e)) (q (w 0xeb426e836b097a 0x1e00283e70a8e 0x13b40ed802d0b1d 0xeb425e84dd000e) (w 0x420e859106d6 0x1624046800501da 0x6006800b0012 0x1e00580050061)))))) (q (q (q (q (q (w 0x12f42b284dd0089 0x2341b583ad084e 0xf9400380090b12 0x2c002800d0002) (w 0x21cc110812e8003 0x1b14361803f0626 0x16242bc80ab07be 0x1fc04683230a4e)) (q (w 0x7c2c940078002 0x39c0b282a7019a 0xfb42c4839b072e 0x61c046852712da) (w 0x133c19787cb0002 0x25b4208800507d6 0x2e002832f0f96 0x3600081010645))) (q (q (w 0x3e00580250821 0xc8c293804b0b11 0x3c0058001011a 0x8cc16f807c8017) (w 0x1bbc39582c10476 0x149c2c481130736 0x1fc000808d0646 0x76005804d001f)) (q (w 0x162426780b30145 0x7e000808d07d6 0x2fa011c0bd0001 0x225a005c00b003a) (w 0xae4001801b00b2 0x8c00b83228007 0xe000800b0006 0x6e00080391195)))) (q (q (q (w 0x1a2c00d83230821 0x2c00180010572 0x26c00880008037 0x6c0018005065e) (w 0x234061400b8016 0x6c001800b0b12 0xc00f81e68017 0xf4001c00b0036)) (q (w 0x47c41180ea8017 0x6dc3ae81930052 0x163c4648089036a 0x109c02980550b26) (w 0x139c2b2858b0176 0xf941d6836b09ba 0x243628589011a 0x4001800b01da))) (q (q (w 0x3b4000863b000a 0x23d42da400b8006 0x214c21380af006e 0x139c2c4808d0002) (w 0x460028009075a 0x184200dc00b0006 0xeb421384e7006e 0x14005801b10a6)) (q (w 0xc0048589011a 0x2e29f80008007 0x36005800d00cd 0x139c009808301d1) (w 0x3b40018001075a 0x3c05e4013801a 0x4c00880130002 0x265c4bc800c801f))))) (q (q (q (q (w 0x400780170572 0x4647a8000801b 0x3c00b83230945 0x25e40088001001a) (w 0x400780170022 0x232c0038410801b 0x62003c00d0016 0x2344bc85910af2)) (q (w 0x2c00380090b12 0x1e00180050002 0xc8c04681130b11 0x340f3800101f2) (w 0x214c01386108017 0x3e1d684e7008e 0x2c0048589011a 0x2e0038005001a))) (q (q (w 0xc2088021003d 0x3400588cb000e 0x429384108007 0x162404680468023) (w 0x232c00180098012 0xe00680070016 0x19f41918039001d 0xc0068001000a)) (q (w 0x4bc00a830e800b 0x125436182f51276 0x162426780a30c7e 0x134c1f5807f0646) (w 0xc00288cb0822 0x18ec0048001001a 0x1446580030002 0x232c0084001801a)))) (q (w 0x4076800d000a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h23 h32 h55 h59 h61 h72 h95 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u96 := (R (R (R Z3903 u8 8) u32 32) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u27 := (R (R (R Z3901 u8 8) u72 72) u91 91)
  have u29 := (R (R (R Z3902 u8 8) u72 72) u93 93)
  have good : Claims4 f s2209567 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2757,Z4167⟩,⟨(R u27 (R u15 Z518 15) 27),(R u98 Z1943 98),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u27 (R u15 Z518 15) 27)⟩,⟨(R u82 Z906 82),Z2170,Z3635,(R u82 Z906 82)⟩,⟨Z1235,(R u63 (R u15 Z2402 15) 63),Z3886,Z1235⟩⟩,⟨⟨(R u65 Z130 65),Z1790,(R Z2880 u55 55),(R u65 Z130 65)⟩,⟨Z612,(R (R Z2008 u111 111) u119 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z612⟩,⟨(R u82 Z997 82),Z2235,Z3722,(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3930,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1852,Z2946,(R u65 Z237 65)⟩,⟨(R (R Z667 u79 79) u93 93),(R Z2060 u72 72),Z3337,(R (R Z667 u79 79) u93 93)⟩,⟨Z1059,Z2332,Z3789,Z1059⟩,⟨(R Z1420 u32 32),(R (R Z2645 u119 119) u123 123),Z4105,(R Z1420 u32 32)⟩⟩,⟨⟨(R u1 Z424 1),Z1894,Z2998,(R u1 Z424 1)⟩,⟨(R u15 Z729 15),Z2106,Z3574,(R u15 Z729 15)⟩,⟨Z1126,Z2370,Z3859,Z1126⟩,⟨(R u29 Z1510 29),(R Z2697 u114 114),Z4135,(R u29 Z1510 29)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2782,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u27 Z528 27),Z1955,Z3177,(R u27 Z528 27)⟩,⟨Z917,(R Z2196 u59 59),Z3665,Z917⟩,⟨Z1271,Z2456,(R (R Z3907 u8 8) u72 72),Z1271⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R Z1795 u97 97),Z2898,(R (R Z190 u66 66) u72 72)⟩,⟨(R Z616 u108 108),Z2013,(R u63 Z3269 63),(R Z616 u108 108)⟩,⟨(R u82 Z1007 82),(R Z2297 u61 61),Z3739,(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3936,(R u82 Z1332 82)⟩⟩,⟨⟨Z281,Z1866,(R (R Z2959 u123 123) u125 125),Z281⟩,⟨Z703,Z2064,Z3462,Z703⟩,⟨(R u18 Z1081 18),Z2356,Z3806,(R u18 Z1081 18)⟩,⟨(R u96 Z1438 96),(R Z2673 u50 50),Z4111,(R u96 Z1438 96)⟩⟩,⟨⟨(R u65 Z441 65),(R Z1903 u97 97),(R Z3012 u114 114),(R u65 Z441 65)⟩,⟨(R (R u15 Z749 15) u31 31),(R Z2115 u97 97),Z3581,(R (R u15 Z749 15) u31 31)⟩,⟨(R u23 Z1141 23),Z2376,Z3868,(R u23 Z1141 23)⟩,⟨(R u96 Z1540 96),(R (R Z2722 u55 55) u61 61),Z4139,(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1769 u33 33),Z2793,(R u65 Z116 65)⟩,⟨Z547,(R Z1979 u55 55),(R Z3201 u61 61),Z547⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3683,(R (R (R Z964 u81 81) u87 87) u91 91)⟩,⟨Z1288,Z2476,(R (R Z3913 u8 8) u72 72),Z1288⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1810 34),(R (R Z2907 u119 119) u128 128),(R u1 Z211 1)⟩,⟨(R u15 Z622 15),Z2039,Z3318,(R u15 Z622 15)⟩,⟨(R u82 Z1011 82),Z2307,Z3758,(R u82 Z1011 82)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3951,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨Z300,Z1880,Z2965,Z300⟩,⟨Z718,(R Z2088 u33 33),Z3467,Z718⟩,⟨(R u82 Z1107 82),Z2361,Z3826,(R u82 Z1107 82)⟩,⟨(R u29 Z1464 29),Z2681,Z4118,(R u29 Z1464 29)⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1911 34),(R Z3017 u114 114),(R u65 Z450 65)⟩,⟨(R u15 Z781 15),(R u34 Z2128 34),Z3594,(R u15 Z781 15)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u63 Z2385 63),Z3876,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨(R Z1551 u93 93),(R (R Z2747 u119 119) u125 125),Z4156,(R Z1551 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1779,(R Z2804 u114 114),(R u65 Z126 65)⟩,⟨(R (R Z564 u79 79) u91 91),Z1985,(R (R Z3224 u125 125) u128 128),(R (R Z564 u79 79) u91 91)⟩,⟨(R u18 Z972 18),Z2228,Z3697,(R u18 Z972 18)⟩,⟨(R u18 Z1306 18),(R (R Z2485 u111 111) u128 128),(R (R Z3917 u8 8) u72 72),(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1837 98),(R (R Z2933 u59 59) u61 61),(R u65 Z227 65)⟩,⟨(R u29 (R u15 Z632 15) 29),Z2045,Z3325,(R u29 (R u15 Z632 15) 29)⟩,⟨(R u29 (R u23 Z1025 23) 29),(R (R Z2326 u111 111) u125 125),Z3765,(R u29 (R u23 Z1025 23) 29)⟩,⟨Z1394,Z2623,Z3957,Z1394⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z1887,Z2992,(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z722,Z2096,Z3539,Z722⟩,⟨(R u82 Z1115 82),Z2365,Z3841,(R u82 Z1115 82)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z2691,Z4128,(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨Z498,(R u98 Z1936 98),(R Z3093 u59 59),Z498⟩,⟨(R u96 Z819 96),(R u98 Z2152 98),Z3603,(R u96 Z819 96)⟩,⟨(R (R Z1208 u8 8) u32 32),(R u63 Z2396 63),Z3882,(R (R Z1208 u8 8) u32 32)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z2751 u125 125),Z4161,(R u96 (R u95 Z1638 95) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1735 98),Z2762,(R u65 Z24 65)⟩,⟨(R u15 Z519 15),(R u98 Z1944 98),(R (R Z3119 u123 123) u128 128),(R u15 Z519 15)⟩,⟨(R u82 Z907 82),(R Z2191 u59 59),Z3641,(R u82 Z907 82)⟩,⟨(R u29 (R u27 Z1236 27) 29),Z2435,(R (R Z3895 u8 8) u72 72),(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨Z175,Z1791,(R Z2883 u55 55),Z175⟩,⟨(R Z613 u108 108),(R (R Z2009 u111 111) u119 119),(R u63 Z3265 63),(R Z613 u108 108)⟩,⟨(R u82 Z998 82),Z2240,Z3733,(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3931,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1854,Z2947,(R u65 Z238 65)⟩,⟨(R (R Z668 u79 79) u93 93),(R Z2061 u72 72),Z3339,(R (R Z668 u79 79) u93 93)⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2333,Z3792,(R (R (R Z1070 u81 81) u87 87) u93 93)⟩,⟨(R u96 Z1432 96),(R (R Z2646 u119 119) u123 123),Z4108,(R u96 Z1432 96)⟩⟩,⟨⟨(R u65 Z434 65),Z1898,Z3003,(R u65 Z434 65)⟩,⟨(R u15 Z735 15),Z2109,Z3575,(R u15 Z735 15)⟩,⟨(R u23 Z1130 23),Z2371,Z3860,(R u23 Z1130 23)⟩,⟨(R Z1526 u32 32),(R Z2699 u114 114),Z4136,(R Z1526 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1746,Z2783,(R u1 Z99 1)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1958,(R Z3198 u61 61),(R u27 (R u15 Z529 15) 27)⟩,⟨(R u27 (R u23 Z922 23) 27),Z2211,Z3670,(R u27 (R u23 Z922 23) 27)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2458,(R (R Z3908 u8 8) u72 72),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1796 u97 97),Z2901,(R u1 Z205 1)⟩,⟨(R Z617 u108 108),Z2016,(R u63 Z3270 63),(R Z617 u108 108)⟩,⟨(R u82 Z1008 82),(R Z2299 u61 61),Z3741,(R u82 Z1008 82)⟩,⟨Z1337,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3938,Z1337⟩⟩,⟨⟨Z282,(R Z1874 u33 33),(R (R Z2960 u123 123) u125 125),Z282⟩,⟨Z714,Z2076,Z3463,Z714⟩,⟨(R u18 Z1087 18),Z2357,Z3809,(R u18 Z1087 18)⟩,⟨(R u96 Z1439 96),Z2678,Z4112,(R u96 Z1439 96)⟩⟩,⟨⟨(R u65 Z446 65),Z1905,(R Z3013 u114 114),(R u65 Z446 65)⟩,⟨(R (R u15 Z750 15) u31 31),(R u34 Z2119 34),Z3586,(R (R u15 Z750 15) u31 31)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2377,Z3873,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨(R u96 Z1541 96),(R (R Z2724 u55 55) u61 61),Z4140,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1770 u33 33),Z2794,(R u65 Z117 65)⟩,⟨(R (R Z559 u79 79) u91 91),(R Z1982 u55 55),Z3220,(R (R Z559 u79 79) u91 91)⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),(R (R Z2220 u108 108) u123 123),Z3684,(R (R (R Z969 u81 81) u87 87) u91 91)⟩,⟨(R u18 Z1290 18),(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R Z3914 u8 8) u72 72),(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),(R u65 Z221 65)⟩,⟨(R u29 Z628 29),Z2040,Z3319,(R u29 Z628 29)⟩,⟨(R u82 Z1012 82),(R (R Z2323 u111 111) u125 125),Z3762,(R u82 Z1012 82)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3952,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),Z1881,Z2966,(R u23 (R u15 Z314 15) 23)⟩,⟨Z719,(R Z2089 u33 33),Z3488,Z719⟩,⟨(R u82 Z1108 82),Z2362,Z3830,(R u82 Z1108 82)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2682,Z4122,(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1916 34),Z3071,(R u65 Z452 65)⟩,⟨(R u15 Z784 15),(R u34 Z2131 34),Z3595,(R u15 Z784 15)⟩,⟨Z1182,(R u63 Z2390 63),Z3879,Z1182⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z2748 u119 119) u125 125),Z4157,(R u96 (R u95 Z1633 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1780,(R Z2805 u114 114),(R u65 Z127 65)⟩,⟨Z593,Z1991,(R (R Z3225 u125 125) u128 128),Z593⟩,⟨(R u18 Z981 18),Z2229,Z3703,(R u18 Z981 18)⟩,⟨(R u82 Z1316 82),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3918,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1838 98),(R (R Z2934 u59 59) u61 61),(R u65 Z231 65)⟩,⟨(R u29 (R u15 Z634 15) 29),Z2051,Z3327,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u29 Z1032 29),(R (R Z2328 u111 111) u125 125),Z3773,(R u29 Z1032 29)⟩,⟨(R u27 Z1398 27),(R (R Z2641 u119 119) u123 123),Z3959,(R u27 Z1398 27)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z1888,Z2994,(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z723,Z2100,Z3540,Z723⟩,⟨(R u82 Z1119 82),Z2367,Z3848,(R u82 Z1119 82)⟩,⟨Z1500,Z2692,Z4129,Z1500⟩⟩,⟨⟨(R Z509 u66 66),(R u98 Z1937 98),(R Z3094 u59 59),(R Z509 u66 66)⟩,⟨(R u96 Z822 96),(R u98 Z2160 98),Z3613,(R u96 Z822 96)⟩,⟨(R u96 Z1223 96),(R u63 (R u15 Z2398 15) 63),Z3883,(R u96 Z1223 96)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z2752 u119 119) u125 125),Z4163,(R u96 (R u95 Z1640 95) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1736 98),(R Z2778 u50 50),(R u65 Z25 65)⟩,⟨(R u27 Z522 27),(R u98 Z1948 98),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u27 Z522 27)⟩,⟨(R u82 Z910 82),(R Z2193 u59 59),Z3644,(R u82 Z910 82)⟩,⟨(R u29 (R u27 Z1247 27) 29),Z2448,(R (R Z3896 u8 8) u72 72),(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨Z176,Z1792,(R Z2884 u55 55),Z176⟩,⟨(R Z614 u108 108),(R (R Z2010 u111 111) u119 119),(R u63 Z3266 63),(R Z614 u108 108)⟩,⟨(R u82 Z999 82),Z2242,Z3735,(R u82 Z999 82)⟩,⟨(R u82 Z1328 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3934,(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1855,Z2948,(R u65 Z239 65)⟩,⟨(R (R Z670 u79 79) u93 93),(R Z2062 u72 72),Z3341,(R (R Z670 u79 79) u93 93)⟩,⟨(R (R (R Z1071 u81 81) u87 87) u93 93),Z2339,Z3793,(R (R (R Z1071 u81 81) u87 87) u93 93)⟩,⟨(R u96 Z1433 96),Z2647,Z4109,(R u96 Z1433 96)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1900 u97 97),Z3004,(R u65 Z437 65)⟩,⟨(R (R u15 Z747 15) u31 31),(R Z2112 u97 97),Z3578,(R (R u15 Z747 15) u31 31)⟩,⟨(R u23 Z1132 23),Z2374,Z3861,(R u23 Z1132 23)⟩,⟨(R u96 Z1538 96),Z2700,Z4137,(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1751,Z2787,(R u1 Z100 1)⟩,⟨(R u27 (R u15 Z531 15) 27),Z1962,(R Z3199 u61 61),(R u27 (R u15 Z531 15) 27)⟩,⟨(R u27 (R u23 Z934 23) 27),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3680,(R u27 (R u23 Z934 23) 27)⟩,⟨(R (R (R Z1283 u81 81) u91 91) u93 93),Z2459,(R (R Z3909 u8 8) u72 72),(R (R (R Z1283 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u1 Z206 1),(R u34 Z1800 34),Z2904,(R u1 Z206 1)⟩,⟨Z618,Z2019,(R u63 Z3272 63),Z618⟩,⟨(R u82 Z1009 82),(R Z2300 u61 61),Z3749,(R u82 Z1009 82)⟩,⟨(R u27 Z1344 27),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3939,(R u27 Z1344 27)⟩⟩,⟨⟨Z293,(R Z1875 u33 33),(R (R Z2961 u123 123) u125 125),Z293⟩,⟨Z715,Z2077,Z3464,Z715⟩,⟨(R u18 Z1089 18),Z2358,Z3813,(R u18 Z1089 18)⟩,⟨(R u29 Z1453 29),Z2679,Z4113,(R u29 Z1453 29)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1906 34),(R Z3015 u114 114),(R u65 Z447 65)⟩,⟨Z777,(R u34 Z2122 34),Z3589,Z777⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2380,Z3874,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨(R u96 Z1542 96),(R (R Z2726 u55 55) u61 61),Z4153,(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1777,Z2795,(R u65 Z118 65)⟩,⟨(R (R Z561 u79 79) u91 91),(R Z1983 u55 55),Z3221,(R (R Z561 u79 79) u91 91)⟩,⟨Z970,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3686,Z970⟩,⟨(R u18 Z1299 18),(R (R Z2483 u108 108) u111 111),(R (R Z3915 u8 8) u72 72),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),(R u65 Z225 65)⟩,⟨(R u29 (R u15 Z630 15) 29),Z2042,Z3321,(R u29 (R u15 Z630 15) 29)⟩,⟨Z1021,(R Z2324 u111 111),Z3763,Z1021⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3955,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z1882,Z2969,(R u23 (R u15 Z317 15) 23)⟩,⟨Z720,Z2091,Z3495,Z720⟩,⟨(R u82 Z1109 82),Z2363,Z3835,(R u82 Z1109 82)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z2683,Z4124,(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨Z486,(R u34 Z1922 34),Z3086,Z486⟩,⟨(R u96 Z815 96),(R u98 Z2148 98),Z3596,(R u96 Z815 96)⟩,⟨(R u23 Z1186 23),(R u63 (R u15 Z2392 15) 63),Z3880,(R u23 Z1186 23)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z2749 u119 119),Z4158,(R u96 (R u95 Z1635 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1781,Z2859,(R u65 Z128 65)⟩,⟨Z594,(R (R Z2005 u111 111) u119 119),(R (R Z3226 u125 125) u128 128),Z594⟩,⟨(R u18 Z983 18),Z2230,Z3706,(R u18 Z983 18)⟩,⟨(R u82 Z1319 82),Z2488,Z3928,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),(R u65 Z232 65)⟩,⟨Z651,Z2054,Z3333,Z651⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2329,Z3774,(R u29 (R u23 Z1037 23) 29)⟩,⟨(R u27 Z1403 27),(R (R Z2642 u119 119) u123 123),Z4103,(R u27 Z1403 27)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z1892,Z2995,(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u15 Z725 15),Z2102,Z3543,(R u15 Z725 15)⟩,⟨(R u82 Z1120 82),Z2368,Z3854,(R u82 Z1120 82)⟩,⟨(R u29 Z1507 29),(R Z2695 u114 114),Z4131,(R u29 Z1507 29)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z1938 98),(R Z3096 u59 59),(R Z510 u66 66)⟩,⟨(R u18 Z891 18),(R u98 Z2161 98),Z3620,(R u18 Z891 18)⟩,⟨(R u96 Z1226 96),(R u63 Z2399 63),Z3884,(R u96 Z1226 96)⟩,⟨(R (R u96 Z1658 96) u128 128),Z2753,Z4164,(R (R u96 Z1658 96) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1739 98),Z2781,(R u65 Z28 65)⟩,⟨(R u27 (R u15 Z524 15) 27),(R u98 Z1949 98),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u27 (R u15 Z524 15) 27)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2195 u59 59),Z3651,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u29 (R u27 Z1248 27) 29),Z2450,(R (R Z3906 u8 8) u72 72),(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨Z187,(R Z1794 u97 97),Z2897,Z187⟩,⟨(R Z615 u108 108),Z2011,(R u63 Z3267 63),(R Z615 u108 108)⟩,⟨(R u82 Z1000 82),Z2276,Z3738,(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),Z2525,Z3935,(R u82 Z1329 82)⟩⟩,⟨⟨Z244,Z1860,Z2958,Z244⟩,⟨Z671,(R Z2063 u72 72),Z3460,Z671⟩,⟨(R (R (R Z1075 u81 81) u87 87) u93 93),Z2354,Z3803,(R (R (R Z1075 u81 81) u87 87) u93 93)⟩,⟨(R u96 Z1437 96),Z2652,Z4110,(R u96 Z1437 96)⟩⟩,⟨⟨(R u65 Z440 65),(R Z1901 u97 97),Z3010,(R u65 Z440 65)⟩,⟨(R (R u15 Z748 15) u31 31),(R Z2114 u97 97),Z3579,(R (R u15 Z748 15) u31 31)⟩,⟨(R u23 Z1135 23),Z2375,Z3866,(R u23 Z1135 23)⟩,⟨(R u96 Z1539 96),Z2719,Z4138,(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1763,Z2788,(R u1 Z101 1)⟩,⟨Z542,Z1965,(R Z3200 u61 61),Z542⟩,⟨(R u27 (R u23 Z935 23) 27),(R (R Z2218 u108 108) u111 111),Z3682,(R u27 (R u23 Z935 23) 27)⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),Z2460,(R (R Z3912 u8 8) u72 72),(R (R (R Z1287 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1802 34),(R (R Z2906 u119 119) u128 128),(R u1 Z207 1)⟩,⟨(R u29 (R u15 Z621 15) 29),Z2025,Z3317,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u82 Z1010 82),(R Z2302 u61 61),Z3756,(R u82 Z1010 82)⟩,⟨(R u27 Z1355 27),Z2594,Z3949,(R u27 Z1355 27)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R Z1877 u33 33),(R (R Z2964 u123 123) u125 125),(R (R Z296 u66 66) u72 72)⟩,⟨Z716,(R Z2086 u33 33),Z3465,Z716⟩,⟨(R u82 Z1103 82),Z2359,Z3823,(R u82 Z1103 82)⟩,⟨(R u29 Z1455 29),Z2680,Z4115,(R u29 Z1455 29)⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1910 34),(R Z3016 u114 114),(R u65 Z449 65)⟩,⟨(R u15 Z778 15),(R u34 Z2125 34),Z3591,(R u15 Z778 15)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2381,Z3875,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨Z1545,Z2736,Z4154,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1778,(R Z2802 u114 114),(R u65 Z125 65)⟩,⟨(R (R Z563 u79 79) u91 91),(R Z1984 u55 55),Z3222,(R (R Z563 u79 79) u91 91)⟩,⟨(R u18 Z971 18),Z2224,Z3688,(R u18 Z971 18)⟩,⟨(R u18 Z1303 18),(R (R (R Z2484 u108 108) u111 111) u128 128),(R (R Z3916 u8 8) u72 72),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1829 98),Z2912,(R u65 Z226 65)⟩,⟨(R u15 Z631 15),Z2043,Z3323,(R u15 Z631 15)⟩,⟨Z1023,(R (R Z2325 u111 111) u125 125),Z3764,Z1023⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z3956,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z1886,(R Z2990 u50 50),(R u23 (R u15 Z320 15) 23)⟩,⟨Z721,Z2093,Z3538,Z721⟩,⟨(R u82 Z1114 82),Z2364,Z3837,(R u82 Z1114 82)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z2690,Z4127,(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨Z497,(R u98 Z1932 98),(R Z3092 u59 59),Z497⟩,⟨Z816,(R u98 Z2151 98),Z3598,Z816⟩,⟨(R u23 Z1189 23),(R u63 Z2394 63),Z3881,(R u23 Z1189 23)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z2750 u119 119) u125 125),Z4160,(R u96 (R u95 Z1637 95) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1789,Z2879,(R u65 Z129 65)⟩,⟨Z599,(R Z2006 u111 111),(R (R Z3227 u125 125) u128 128),Z599⟩,⟨(R u18 Z985 18),Z2233,Z3719,(R u18 Z985 18)⟩,⟨(R u82 Z1322 82),Z2499,Z3929,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1850 u108 108),(R (R Z2938 u59 59) u61 61),(R u65 Z233 65)⟩,⟨Z653,(R Z2059 u72 72),Z3335,Z653⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2331,Z3787,(R u29 (R u23 Z1038 23) 29)⟩,⟨(R u27 Z1404 27),(R Z2644 u123 123),Z4104,(R u27 Z1404 27)⟩⟩,⟨⟨(R u1 Z421 1),Z1893,Z2997,(R u1 Z421 1)⟩,⟨(R u15 Z726 15),Z2103,Z3545,(R u15 Z726 15)⟩,⟨(R u82 Z1121 82),Z2369,Z3858,(R u82 Z1121 82)⟩,⟨(R u29 Z1509 29),(R Z2696 u114 114),Z4132,(R u29 Z1509 29)⟩⟩,⟨⟨Z512,(R u98 Z1942 98),Z3112,Z512⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2166 u108 108),Z3632,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1231 u72 72) u87 87),(R u63 (R u15 Z2401 15) 63),Z3885,(R (R Z1231 u72 72) u87 87)⟩,⟨(R u34 Z1719 34),Z2755,Z4165,(R u34 Z1719 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
