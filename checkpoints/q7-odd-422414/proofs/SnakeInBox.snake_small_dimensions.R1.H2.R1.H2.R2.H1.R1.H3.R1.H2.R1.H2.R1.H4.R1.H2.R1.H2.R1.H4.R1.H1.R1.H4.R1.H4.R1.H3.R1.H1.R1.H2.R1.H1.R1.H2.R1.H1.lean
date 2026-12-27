import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 62126769446957) (lf 6510338127) (lf 3211631)) (node (lf 113259295359110) (lf 138551150149804) (lf 130307900334283) (lf 13825064990)) (node (lf 85772310036618) (lf 15906480331) (lf 133605831098546) (lf 14630469696)) (node (lf 1417385) (lf 14832803989) (lf 139104664395965) (lf 136355146301546))) (node (node (lf 10134610055) (lf 7852171315) (lf 106994141370980030466244642) (lf 9664225296)) (node (lf 1812127763) (lf 56630687948871) (lf 139104127639725) (lf 13825064995)) (node (lf 121508719730829) (lf 114912858300559) (lf 1135043461982863540) (lf 16241279043)) (node (lf 7046897705) (lf 53332287348761) (lf 909407) (lf 7046897705))) (node (node (lf 1138699) (lf 101167016493206) (lf 127008828350631) (lf 10201071640)) (node (lf 954862087250813074) (lf 13490512009) (lf 7449960495) (lf 16912449571)) (node (lf 53328528793629) (lf 132505178595533) (lf 4722911483303528431672) (lf 15435874390)) (node (lf 94569476931722) (lf 121510733439131) (lf 3326211) (lf 94569476931722))) (node (node (lf 112710479093899) (lf 549472143847866410) (lf 136905372803273) (lf 10469507100)) (node (lf 7969822190145161576596) (lf 129207314784459) (lf 1085497268139327664) (lf 524346)) (node (lf 88521223381137) (lf 133605361344659) (lf 8255332459) (lf 16241279072)) (node (lf 15906349229) (lf 68725987057741) (lf 3342661) (lf 15906349229)))) (node (node (node (lf 1204363) (lf 97318323159184) (lf 6376087583) (lf 3309941)) (node (lf 114908697043081) (lf 576496490189815840) (lf 129758144315562) (lf 15435874334)) (node (lf 1286173) (lf 14027432077) (lf 112434676543674628493180980) (lf 15704342592)) (node (lf 1368103) (lf 65426915254295) (lf 139104597278908) (lf 138554572243056))) (node (node (lf 13355901063) (lf 12685058227) (lf 133056612294818) (lf 9664462864)) (node (lf 10403111059) (lf 113812943986823) (lf 132507057627309) (lf 14631067738)) (node (lf 8117414157133615939724) (lf 114363102445710) (lf 8121147507) (lf 119860592590926)) (node (lf 15637749927) (lf 136903762026649) (lf 8658067553) (lf 15637749927))) (node (node (lf 10403029131) (lf 66524816023593) (lf 127008761233574) (lf 119856968712216)) (node (lf 47830836371475) (lf 15638143177) (lf 110620845065368920025317422) (lf 548910)) (node (lf 35736342749201) (lf 132505178595473) (lf 136905641107641) (lf 16643981398)) (node (lf 1417261) (lf 990912328639266970) (lf 3260709) (lf 1417261))) (node (node (lf 112711552966797) (lf 1548349) (lf 1117024664621465800) (lf 10469769244)) (node (lf 1269787) (lf 120410416439435) (lf 1990771) (lf 14630469690)) (node (lf 319523) (lf 1744981) (lf 8255266875) (lf 15704342629)) (node (lf 61026184060971) (lf 139103053766869) (lf 3195211) (lf 61026184060971)))) (node (node (node (lf 1105927) (lf 1466419) (lf 4722803383716721393744) (lf 3342715)) (node (lf 114910844690577) (lf 811075) (lf 68727060930667) (lf 16643981342)) (node (lf 103914654638235) (lf 1695823) (lf 136905641320629) (lf 16912449600)) (node (lf 11342766215) (lf 3468384250458863616022) (lf 1056891) (lf 11342766215))) (node (node (lf 92918464454791) (lf 16443187381) (lf 958565) (lf 133050571571216)) (node (lf 14161240211) (lf 126457260597382) (lf 1135037413930401964) (lf 15704342563)) (node (lf 17044242358287) (lf 53331750412361) (lf 7986896983) (lf 128656685744206)) (node (lf 15637881001) (lf 1794139) (lf 8658034753) (lf 15637881001))) (node (node (lf 11476787339) (lf 12416524441) (lf 62129453998121) (lf 131951596797976)) (node (lf 83573018345606) (lf 1663051) (lf 4722875450107926020144) (lf 786478)) (node (lf 35736342732825) (lf 941365585509941392) (lf 136905573990584) (lf 128657491050586)) (node (lf 11879686315) (lf 1810525) (lf 3162419) (lf 11879686315))) (node (node (lf 43432789811215) (lf 68723839311931) (lf 1117024664621220008) (lf 133051376877596)) (node (lf 50029859676187) (lf 1053955576194228362) (lf 134706483716307) (lf 15704342586)) (node (lf 1368227) (lf 14564368595) (lf 68727732084829) (lf 16912449637)) (node (lf 495422350444249102) (lf 139103053766813) (lf 3318163) (lf 495422350444249102)))) (node (node (node (lf 4764917767) (lf 16308920467) (lf 1859683) (lf 10939924496)) (node (lf 7674638256168252850316) (lf 1745097) (lf 139104396091627) (lf 475171)) (node (lf 103914654638229) (lf 4058707078566841499662) (lf 139104933028053) (lf 786499)) (node (lf 1035920284480454790) (lf 1777753) (lf 1007727) (lf 1035920284480454790))) (node (node (lf 110511187435657) (lf 12416606375) (lf 4353927054535982596166) (lf 10200793112)) (node (lf 99516339626131) (lf 7047159881) (lf 7584211023) (lf 16241279011)) (node (lf 1318945) (lf 62128917192781) (lf 66528440295513) (lf 138552290541646)) (node (lf 58827026571307) (lf 4501428942933745877018) (lf 3162371) (lf 58827026571307))) (node (node (lf 13624500363) (lf 136901614182553) (lf 132506789404873) (lf 10469228572)) (node (lf 119307817394325) (lf 99740291233316286277107722) (lf 132507057660081) (lf 16107044910)) (node (lf 35736342700049) (lf 63228026216531) (lf 8389615731) (lf 138553095848026)) (node (lf 12685025453) (lf 53332555816989) (lf 3195205) (lf 12685025453))) (node (node (lf 43433863667727) (lf 95509714816837451367415836) (lf 4501501009324950700074) (lf 376862)) (node (lf 32437673615371) (lf 7315497035) (lf 134156727894226) (lf 16912449594)) (node (lf 10773348927599370633250) (lf 14832836821) (lf 4722929499901061201980) (lf 136354877866086)) (node (lf 35737416622121) (lf 995415378645057692) (lf 3309929) (lf 35737416622121))))) (node (node (node (node (lf 1138823) (lf 62126769446929) (lf 6510338079) (lf 3285391)) (node (lf 97316511015053) (lf 576496490458316848) (lf 130307900137643) (lf 704542)) (node (lf 119857237680274) (lf 13758980237) (lf 2007157) (lf 786496)) (node (lf 1482921) (lf 16443416725) (lf 139104127525053) (lf 138554169589866))) (node (node (lf 11208351879) (lf 4094107701) (lf 133606435250403) (lf 113259361976336)) (node (lf 5570256915) (lf 47834057990151) (lf 130307900154029) (lf 13825761358)) (node (lf 6936696433977169445004) (lf 114363102478534) (lf 1117027414004367540) (lf 16643981379)) (node (lf 11879653543) (lf 66526426882073) (lf 576527830432464990) (lf 11879653543))) (node (node (lf 2885902347) (lf 1515577) (lf 127558852821190) (lf 10201096216)) (node (lf 954862087519248530) (lf 14564335817) (lf 7449927759) (lf 16912769148)) (node (lf 18144022437905) (lf 114912858316945) (lf 4722911483302723125304) (lf 15704342614)) (node (lf 128654404575394) (lf 121510733373595) (lf 3350935) (lf 128654404575394))) (node (node (lf 112711552835723) (lf 549472143847866394) (lf 136905372803241) (lf 113260167282716)) (node (lf 7969822186296669536392) (lf 120410282221707) (lf 132506990543024) (lf 548922)) (node (lf 10805805208) (lf 119860996235410) (lf 8255332443) (lf 16643981408)) (node (lf 15906218125) (lf 53332555702301) (lf 3162439) (lf 15906218125)))) (node (node (node (lf 1335435) (lf 131953275011240) (lf 6376054863) (lf 3252619)) (node (lf 114910844559501) (lf 581699) (lf 1062978719843958954) (lf 15704342558)) (node (lf 33537319477275) (lf 15906611405) (lf 112434676557187076642734132) (lf 16107044928)) (node (lf 56628003282983) (lf 65426781003799) (lf 139104060407996) (lf 136355683172466))) (node (node (lf 13356032135) (lf 16443154611) (lf 827491) (lf 126453501706256)) (node (lf 12013723795) (lf 127007083520135) (lf 139104127393965) (lf 1335392)) (node (lf 8117414155484147122316) (lf 113813011087502) (lf 8121147495) (lf 13825212494)) (node (lf 12416589993) (lf 136903761928345) (lf 8658067521) (lf 12416589993))) (node (node (lf 11476770955) (lf 66524816023577) (lf 1908841) (lf 10201333784)) (node (lf 47830836371463) (lf 14564270217) (lf 1974385) (lf 13825065006)) (node (lf 53328528793617) (lf 132505178579089) (lf 136904835801273) (lf 16912449622)) (node (lf 4094009387) (lf 120960977617050) (lf 3309861) (lf 4094009387))) (node (node (lf 918828891648401546) (lf 35738222026805) (lf 1117024664621465768) (lf 126454307012636)) (node (lf 17044376608787) (lf 129206509461643) (lf 65428660183123) (lf 786490)) (node (lf 352291) (lf 6241820755) (lf 8255135803) (lf 16107044965)) (node (lf 61026184060943) (lf 121510733455517) (lf 3244363) (lf 61026184060943)))) (node (node (node (lf 1543626759) (lf 11289920812058490978322) (lf 4722803383716721393696) (lf 83572547584016)) (node (lf 6493974569610265067656) (lf 630857) (lf 62129722712141) (lf 16912449566)) (node (lf 86322065875085) (lf 61028331806795) (lf 139104664576213) (lf 13825065027)) (node (lf 15503532199) (lf 4353854988144777773078) (lf 1056887) (lf 15503532199))) (node (node (lf 92919001325703) (lf 16443220149) (lf 1892455) (lf 136349106503696)) (node (lf 14161436819) (lf 126457663250566) (lf 1135039063399170220) (lf 15704809578)) (node (lf 423355959239458838) (lf 62128917192783) (lf 7986798679) (lf 131955220676686)) (node (lf 15637749897) (lf 67626206978123) (lf 8657969249) (lf 15637749897))) (node (node (lf 13624270987) (lf 16711622825) (lf 108807456308923179341512744) (lf 133051108442136)) (node (lf 119307280507029) (lf 58829979639883) (lf 4722875450107657584688) (lf 827438)) (node (lf 35736342732817) (lf 1080978823225868432) (lf 1121530463204868280) (lf 131956025983066)) (node (lf 12684992683) (lf 53332555817045) (lf 3277117) (lf 12684992683))) (node (node (lf 43433863553039) (lf 68723570860061) (lf 1925227) (lf 136349911810076)) (node (lf 32437539397651) (lf 1053962173263995018) (lf 134706483716275) (lf 16107044922)) (node (lf 1400995) (lf 14832804051) (lf 68727732019293) (lf 128658296356966)) (node (lf 495421800352890894) (lf 139103053717661) (lf 3228003) (lf 495421800352890894)))) (node (node (node (lf 9597689991) (lf 1089970077883973778) (lf 63229100089443) (lf 9664053264)) (node (lf 7674638256168252850312) (lf 1745101) (lf 132507057873101) (lf 1335354)) (node (lf 121506840682645) (lf 4058707078566841466894) (lf 139104933028021) (lf 15435874371)) (node (lf 1384489) (lf 53332287348821) (lf 1007711) (lf 1384489))) (node (node (lf 110512261243017) (lf 1515687) (lf 128108608643271) (lf 10939990040)) (node (lf 99516339658901) (lf 14027399367) (lf 7584210991) (lf 16241680498)) (node (lf 18144022470681) (lf 53331750395921) (lf 66528305946681) (lf 14630469718)) (node (lf 58827831894059) (lf 4501428942933745811482) (lf 3187075) (lf 58827831894059))) (node (node (lf 7453250302387237781643) (lf 67624059232299) (lf 132506789404841) (lf 10940022812)) (node (lf 119307280490633) (lf 120410416455883) (lf 132506789224625) (lf 16241279022)) (node (lf 53328528744465) (lf 133605361361107) (lf 8389615723) (lf 15435874400)) (node (lf 11879686285) (lf 68725718605853) (lf 3227973) (lf 11879686285))) (node (node (lf 113809185431691) (lf 139100905971869) (lf 4058770143806306730026) (lf 475166)) (node (lf 50031738740763) (lf 6241787981) (lf 134156727894194) (lf 548928)) (node (lf 1384611) (lf 16443449557) (lf 4722929499900524331068) (lf 138553901154406)) (node (lf 35737416622097) (lf 1135028616360984732) (lf 3342697) (lf 35737416622097))))) (node (node (node (node (lf 1204359) (lf 132503030833297) (lf 6376087639) (lf 3178869)) (node (lf 97316511015049) (lf 576496490458316832) (lf 129758144512202) (lf 14630469662)) (node (lf 119857237680266) (lf 14832771277) (lf 68727597867123) (lf 827456)) (node (lf 1482925) (lf 65426915254355) (lf 139104597410012) (lf 133057014022256))) (node (node (lf 13355835527) (lf 7852204085) (lf 128658297348258) (lf 9664380944)) (node (lf 10403094675) (lf 98531217785703672605851654) (lf 139104396091597) (lf 704547)) (node (lf 8117288054694580748428) (lf 936862535504150670) (lf 1135041812513849524) (lf 16912449603)) (node (lf 12416524455) (lf 66526963769417) (lf 8658067577) (lf 12416524455))) (node (node (lf 5033385995) (lf 66524816023605) (lf 127558852821158) (lf 113259898847256)) (node (lf 1237015) (lf 15638077641) (lf 7449927727) (lf 475182)) (node (lf 35736342749209) (lf 132505178595529) (lf 136905641238745) (lf 16107044950)) (node (lf 1053936882281627786) (lf 120410684874907) (lf 3178789) (lf 1053936882281627786))) (node (node (lf 95118293082253) (lf 549472143847800858) (lf 132506789159081) (lf 10469687324)) (node (lf 7969822190145161576584) (lf 129206375243915) (lf 132506722107568) (lf 13825065018)) (node (lf 10805805200) (lf 133055135768722) (lf 8255332411) (lf 16912449632)) (node (lf 8707709976289488486540) (lf 68725987057693) (lf 3342663) (lf 8707709976289488486540)))) (node (node (node (lf 1335443) (lf 131953275011216) (lf 6376054815) (lf 3187075)) (node (lf 97317584773257) (lf 614467) (lf 129207784521898) (lf 16107044894)) (node (lf 51131384569883) (lf 15906480269) (lf 139104933028083) (lf 16241279040)) (node (lf 56628003266567) (lf 65426780905495) (lf 1139544861982818492) (lf 138554706460786))) (node (node (lf 7305658333200028598407) (lf 12685090997) (lf 860261) (lf 128652524994576)) (node (lf 14161207443) (lf 127007486173319) (lf 1135039063399416012) (lf 15435874339)) (node (lf 8117414157133615890572) (lf 1712209) (lf 8121147479) (lf 13825253454)) (node (lf 11879653513) (lf 136354006204616) (lf 8658034801) (lf 11879653513))) (node (node (lf 13624254603) (lf 12416622745) (lf 66528037642343) (lf 126454038577176)) (node (lf 10268893331) (lf 15638012041) (lf 4722875450107926216784) (lf 704558)) (node (lf 53330676293663) (lf 132505178546321) (lf 136905574121688) (lf 14630518874)) (node (lf 7315234859) (lf 120960977551514) (lf 3326245) (lf 7315234859))) (node (node (lf 1171471) (lf 35738222026797) (lf 1080992019110232232) (lf 128653330300956)) (node (lf 17044376608779) (lf 129207314768011) (lf 4501537042520553046098) (lf 827450)) (node (lf 417827) (lf 6241853525) (lf 114248065300118170422165562) (lf 16241279077)) (node (lf 495422350444281894) (lf 139103053766861) (lf 3342667) (lf 495422350444281894)))) (node (node (node (lf 2617368583) (lf 16308936883) (lf 4722803383716721328160) (lf 85771570872336)) (node (lf 7674566190327676371080) (lf 11953940565911115726914) (lf 110016382146554406048989228) (lf 376867)) (node (lf 103914386186389) (lf 61028331806735) (lf 139104664576181) (lf 704579)) (node (lf 127004935774343) (lf 4353854988144777674774) (lf 1056879) (lf 127004935774343))) (node (node (lf 110511187370119) (lf 16443154581) (lf 57731273482311) (lf 138548129792016)) (node (lf 7748434236364146507923) (lf 1646665) (lf 7584211051) (lf 16107044899)) (node (lf 423355959239458830) (lf 53331750412305) (lf 2039929) (lf 133054732320846)) (node (lf 8560118009301034123400) (lf 67626206978075) (lf 8657969217) (lf 8560118009301034123400))) (node (node (lf 11476885643) (lf 16711622809) (lf 108807751456828358694338600) (lf 136349643374616)) (node (lf 119307817394327) (lf 99739700883462732043010058) (lf 132507057856721) (lf 15435874350)) (node (lf 53328528777233) (lf 1728595) (lf 136904768684216) (lf 133055537627226)) (node (lf 11611234445) (lf 53332555817037) (lf 3350935) (lf 11611234445))) (node (node (lf 25840603750411) (lf 68723839311925) (lf 67627280850987) (lf 138548935098396)) (node (lf 50031738724379) (lf 1679437) (lf 134706483585203) (lf 16241279034)) (node (lf 1466531) (lf 16443416787) (lf 4722929499901061333084) (lf 131956831289446)) (node (lf 1450033) (lf 139103053652125) (lf 3309923) (lf 1450033)))) (node (node (node (lf 11208302727) (lf 1482805) (lf 106993846205060452603936802) (lf 9664151568)) (node (lf 7674638256168252833928) (lf 14228750536) (lf 132507057873069) (lf 524323)) (node (lf 121508719763613) (lf 4058707078016750108686) (lf 136905641074869) (lf 15704342595)) (node (lf 3825541159) (lf 53332287348809) (lf 974959) (lf 3825541159))) (node (node (lf 900812294115631238) (lf 1466535) (lf 128108608643239) (lf 10200924184)) (node (lf 117108525703317) (lf 14564270279) (lf 7449960551) (lf 16643981347)) (node (lf 18144022470673) (lf 62128917192777) (lf 4722911483303528562776) (lf 786518)) (node (lf 58827026554891) (lf 4501428942383386017818) (lf 3227907) (lf 58827026554891))) (node (node (lf 86321394720907) (lf 67624059232283) (lf 136904835915977) (lf 10469359644)) (node (lf 6789122479188201341064) (lf 129206509478091) (lf 132506990739664) (lf 16643981358)) (node (lf 53330676293657) (lf 120410819158163) (lf 8389615707) (lf 15704342624)) (node (lf 15906250925) (lf 68725987057749) (lf 3260741) (lf 15906250925))) (node (node (lf 113809185431687) (lf 139100905906333) (lf 4501501009324950503466) (lf 524318)) (node (lf 120407060603027) (lf 14027432139) (lf 134156727763122) (lf 13825065024)) (node (lf 1417379) (lf 14564368533) (lf 139104664527069) (lf 131957099724906)) (node (lf 62126769446959) (lf 6510338139) (lf 3244397) (lf 62126769446959))))) (node (node (node (node (lf 1335431) (lf 132503030800529) (lf 6376087631) (lf 3277173)) (node (lf 97317584773263) (lf 576496490458251296) (lf 129758144512170) (lf 786462)) (node (lf 119857170497674) (lf 15906513101) (lf 68727329415253) (lf 15435874368)) (node (lf 98967590600866) (lf 65426915254343) (lf 139104597409980) (lf 136355548954736))) (node (node (lf 11208417415) (lf 12416622771) (lf 133056343859362) (lf 119856431841296)) (node (lf 14161191059) (lf 127007486189767) (lf 139104396091565) (lf 1335382)) (node (lf 8117414157133615939732) (lf 114363102478478) (lf 1135043461982617780) (lf 13825130574)) (node (lf 11342766217) (lf 66526963769369) (lf 8658067569) (lf 11342766217))) (node (node (lf 5033517067) (lf 35737953443865) (lf 127558852591782) (lf 10201251864)) (node (lf 47830836387863) (lf 14027399305) (lf 7449731119) (lf 524334)) (node (lf 53328528793625) (lf 114912858284177) (lf 136905641238713) (lf 16241279062)) (node (lf 128654337392778) (lf 120960977617098) (lf 3195173) (lf 128654337392778))) (node (node (lf 112710479126669) (lf 549471593488007194) (lf 136904835670185) (lf 119857237147676)) (node (lf 7969822190145161560200) (lf 129207314800843) (lf 1085497268139327664) (lf 704570)) (node (lf 10805772432) (lf 133055538421906) (lf 8255266907) (lf 15435874405)) (node (lf 26941189349391) (lf 105181121517887267174711324) (lf 3162443) (lf 26941189349391)))) (node (node (node (lf 89070240874630) (lf 131953274978448) (lf 6375989279) (lf 3219847)) (node (lf 114910844559497) (lf 680003) (lf 1941613) (lf 16241279006)) (node (lf 88521223397525) (lf 8707854109071898132620) (lf 136905641320661) (lf 16643981376)) (node (lf 10847144904496058220550) (lf 4353854988144777773126) (lf 1139544861982818492) (lf 138555109113976))) (node (node (lf 84122371432583) (lf 12416622741) (lf 893029) (lf 131951059927056)) (node (lf 12013756563) (lf 113263121064070) (lf 1080994218401956012) (lf 15436374118)) (node (lf 18144022421519) (lf 53331750412365) (lf 7986896999) (lf 126457662455886)) (node (lf 15637815465) (lf 119311240331416) (lf 8658034785) (lf 15637815465))) (node (node (lf 10403045515) (lf 16711622837) (lf 66527500755017) (lf 128653061865496)) (node (lf 10268893319) (lf 8560262142083443769480) (lf 4722875450107926216752) (lf 14630469678)) (node (lf 18143888220177) (lf 1080978823360118984) (lf 136905574121656) (lf 126458467762266)) (node (lf 7315365933) (lf 120410617757850) (lf 3162407) (lf 7315365933))) (node (node (lf 25840603766799) (lf 35738222026781) (lf 1117020816129196200) (lf 131951865233436)) (node (lf 32437673631771) (lf 981897982156300426) (lf 4501537041969656250418) (lf 15435874362)) (node (lf 811043) (lf 7852499029) (lf 2072701) (lf 16643981413)) (node (lf 495422350444281870) (lf 121510733389981) (lf 3244381) (lf 495422350444281870)))) (node (node (node (lf 2617434119) (lf 133602810945683) (lf 4722803383716452892704) (lf 9663922192)) (node (lf 7674638247921714299016) (lf 1679561) (lf 110016824881924623227781164) (lf 1335342)) (node (lf 103914386186381) (lf 4058707078566841499718) (lf 134706483601589) (lf 14630469699)) (node (lf 15503515783) (lf 4353854987594686316566) (lf 1007735) (lf 15503515783))) (node (node (lf 92919001391241) (lf 1515699) (lf 65427989127207) (lf 85772107743256)) (node (lf 86321931657363) (lf 7047094345) (lf 7584211047) (lf 16107462768)) (node (lf 423355959239426062) (lf 62127843434513) (lf 66528440393785) (lf 136353267253326)) (node (lf 1400875) (lf 4501428942933745877066) (lf 8657838145) (lf 1400875))) (node (node (lf 13624369291) (lf 136901614280857) (lf 136905372803303) (lf 138548666662936)) (node (lf 119307280507017) (lf 99740291179273090748661770) (lf 132507057856689) (lf 15704342574)) (node (lf 53330676293661) (lf 63228026200147) (lf 1121530463204868280) (lf 136354072559706)) (node (lf 15906218155) (lf 68725987057755) (lf 3178821) (lf 15906218155))) (node (node (lf 25840603750407) (lf 68723839311901) (lf 4501501009324950700106) (lf 1335326)) (node (lf 32437673615379) (lf 5436448843) (lf 133605898215603) (lf 16643981370)) (node (lf 1859747) (lf 14295916693) (lf 4722929499901061333052) (lf 133056342933606)) (node (lf 35737416622125) (lf 1135028616763703500) (lf 3211625) (lf 35737416622125)))) (node (node (node (lf 13355786375) (lf 3825639475) (lf 106994141352965631956762658) (lf 9664200720)) (node (lf 1204243) (lf 1630279) (lf 139104127639757) (lf 1335360)) (node (lf 121506572181645) (lf 114912858300615) (lf 139104664330421) (lf 16107044931)) (node (lf 7046766631) (lf 66526963769431) (lf 974943) (lf 7046766631))) (node (node (lf 900812294652502150) (lf 1466519) (lf 128108608413863) (lf 10201022488)) (node (lf 117110136316053) (lf 15638012103) (lf 7449960527) (lf 16644333688)) (node (lf 35736342749213) (lf 62128917192721) (lf 4722911483303528562744) (lf 827478)) (node (lf 129204227498123) (lf 121510733439179) (lf 3293443) (lf 129204227498123))) (node (node (lf 112709673787531) (lf 67623924883483) (lf 136904835915945) (lf 10469457948)) (node (lf 7969714099905612644488) (lf 113813212455051) (lf 132506990739632) (lf 16912449582)) (node (lf 53330676293649) (lf 133604958691475) (lf 8389615675) (lf 16107044960)) (node (lf 12684992653) (lf 53332555767837) (lf 3293509) (lf 12684992653))) (node (node (lf 79174434898054) (lf 103915929829532) (lf 4501501008774590709802) (lf 548894)) (node (lf 120407060603019) (lf 14832738507) (lf 1099011914909499570) (lf 704576)) (node (lf 1482915) (lf 16443482325) (lf 139104664527037) (lf 133056611369066)) (node (lf 62125695688721) (lf 6510338135) (lf 3342701) (lf 62125695688721))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e460ff82030d8d 0x1e4430d81fd0c3d 0x12e420083168f23 0x12e439747938666) (w 0xb0c14e4795896e 0xcac15d83268f2f 0x1e6e29584388f33 0x1b523cec79109a5)) (q (w 0x1b623cfc7750976 0x1e7e3cf84b7098a 0xa223d0c06f03dd 0x11343b147a383f6) (w 0x3ec09947a58eb6 0x1ea61fe814d0f4f 0x1eae3ab86910dee 0xc9a3d6c05100fd))) (q (q (w 0x3ec37547af8686 0x1ece21184428f63 0x1ed6226852b0a79 0x1ede0a68403082d) (w 0x1ee63a780fb0ddd 0x18aa3ddc56b0b45 0x185a3dec775067e 0x168a3dfc68d067e)) (q (w 0xb9c1e347c1896e 0x1f160d484708f87 0xca43e3c2fd0f2d 0xd0c1a3829c8f93) (w 0x1f3614f838e8f97 0x12123e7c32d082d 0x1f4e1e387d189e2 0xa223eac32d09a5)))) (q (q (q (w 0x9bc33747d783fa 0x1f6e14f83288fb3 0xc8a3eec44b0a79 0x15a437447df8f96) (w 0x14b43a047e18ace 0x12f43ba47e38a56 0x14cc3a447e5896a 0x4d23f3c7e30ef2)) (q (w 0x1fae0a687e981f6 0x1fb636e852d0d99 0xf323e4c7c90655 0x11343ce47ef809e) (w 0xff420186848f3b 0x1d3420486868fe3 0x6ec0f747f18fe2 0x18a23fac67b0fe7))) (q (q (w 0x105a3fbc14d0292 0x1bac37b87f9873e 0x18342e847fb8dce 0x84e0bc82130b8a) (w 0x10fe15f843f08dd 0x149a2e8c2710505 0x7f40f647fd8462 0x200612d81f28fff)) (q (w 0x200e0e981d70b0d 0x16a40a682710509 0x201e24c84dc900b 0x13f2404c4990911) (w 0x11842a6480b8a1a 0x203e353800e901b 0x19f2408c25101b9 0x192a409c6870b6e))))) (q (q (q (q (w 0x3a40ac6410b6e 0x1be240bc0fd01fe 0x1baa40cc6e90aba 0x1d9240dc6e10b6e) (w 0x16dc380481d8b56 0x205c374481f8e9a 0x1aa400748218d36 0x208e361800e8d53)) (q (w 0x3a34fc69f001d 0x1a6c00746ab8d56 0xfb416d83cc8d37 0x4140048102904b) (w 0x1a0420687268207 0x103c2058682820b 0x8441314105820a 0x1d2c296878e904f))) (q (q (w 0x20ae1f6829c9053 0x20b639e852d0ec5 0x61a417c5590af1 0x175c14a46a78d4e) (w 0x1b0e36181869063 0x20ce373852d0ded 0x20d6341852d0d21 0x20de34684b90d01)) (q (w 0x20e625d84c508a5 0x170e0bc85c30b99 0x15422e6c2e90799 0xffc343483b8a1a) (w 0xffc373483d881a 0x14a4386483f8dd6 0x14c438648418e1e 0x2bc00748438dfe)))) (q (q (q (w 0x211e28684fa908b 0x121a424c055001d 0xffc20a484b8846 0x1dec22b8788909b) (w 0x2146286854c909f 0x214e2d685b50e1d 0x21563a284570e81 0x215e38185af0e1d)) (q (w 0x215c2db85b10ec5 0x216622d844690af 0x216e36a84570db1 0xca4191805300fd) (w 0x1bc42b5875090bb 0x103c33c47e18fc2 0xba41e3485f8d96 0x1a24261868090c3))) (q (q (w 0x1a0425f868a90c7 0x1a4c2af867a90cb 0x9c4137867490cf 0x1bbc137866a90d3) (w 0x19c413786f490d7 0x197413b86de90db 0x1b1c26386fc90df 0x21ce34b800e90e3)) (q (w 0x1a0a351c6a3001d 0x20f641e873d0806 0x21d6347841b0d15 0x13920ccc1710331) (w 0x11ba43bc1a30352 0x21e627184df058a 0x21ee25e84b70ef9 0x21f6299852f0e8d)))))) (q (q (q (q (q (w 0x1bbc34480ef0cd5 0x1d7c2d7878690ff 0xb24272485390a6 0xbf41a948818586) (w 0x220e194832b0586 0x22163be84c10db1 0x221425d84b50dad 0x15c2448428910b)) (q (w 0x1b341cf86dc910f 0x222e260875c9113 0xf6c3a6488d8da2 0xb3a447c6690eca) (w 0x1222448c34508b2 0x12ca449c1d303c2 0xa6c1a94895860e 0xab419448978532))) (q (q (w 0x226e13b82849133 0x227613981bb04c9 0x82244fc44d0999 0x18342dc48a18356) (w 0x5e400085c51147 0x6e60dc81bd114b 0x7ba0dec37d0185 0x16e400048a783f6)) (q (w 0xaec15845b98b76 0x22a6248857a8b77 0x1342455c0290651 0x16ec19348ad865a) (w 0xdcc1fd45bb8656 0x22c60fa8286915f 0xa22459c2690509 0x106c23f48b583ea)))) (q (q (q (w 0x1bdc0dd86dc916f 0x22ee1f285789173 0x15e245ec3450539 0x5dc21348bf84e6) (w 0x15402b848c884f 0x230e173832a9183 0x231602880530919 0xa12463c499090d)) (q (w 0x7f426848c984de 0x233624c85849197 0x1342467c06d03dd 0xfa441548d1891e) (w 0x19e2469c3c71057 0x161246ac6d10806 0xd9246bc58b0466 0xd1419448d986ea))) (q (q (w 0x237626c84ae91b7 0x137246fc48f0b15 0x9a414348e188b2 0x23961bf858a91c7) (w 0xf3a2f3c60d0bcd 0x112c2a148e785ce 0x23ae28c858891d3 0x23b636c81fb0c5d)) (q (w 0x1e4447648ef83fa 0x23c6153832891db 0xc9a479c49109a1 0x9cc33048f5809e) (w 0x23e61bc829c91ef 0x11ba45fc505117d 0x23ee26e84e3035e 0x9fa47ec37b0539))))) (q (q (q (q (w 0xaf414e48ff83b2 0x240e17f83ca9203 0x1492482c3730539 0x241e2a685550462) (w 0x83610781810419 0x133a107c07303dd 0x6c42364909889a 0x1332485c54d0aa2)) (q (w 0x18ec007490d8922 0x445185d68c77 0x5ec00745d7852a 0x228e225854e82f7) (w 0x1612487c1ff03e1 0x3d4332491186f6 0x101436749138e76 0xf6c2bd49158d9a))) (q (q (w 0x16a42db8710922f 0x246e15e82ae9233 0xcaa48ec33f082d 0xb841e6491f80ae) (w 0xdfc27c492187da 0x24961ad83cb1247 0xa12493c26f050d 0xb9c19149298b22)) (q (w 0x16441d084129257 0x6c42a8492d8b36 0x166c099492f8a9a 0x240e48183ce9263) (w 0x24ce20680c70265 0x98a49ac441084d 0x14a42d1493784e2 0xff42d485a29273)))) (q (q (q (w 0x15ac1ac83b89277 0xb1415d8446927b 0x250621184f8927f 0xbc24a1c1e10b09) (w 0x25161e583c700ae 0x161411681e1030d 0x226a4a3c551125e 0x13d4291489b8b56)) (q (w 0x16c414249498456 0x253618584b09297 0x14f24a7c5b50b45 0xccc18c49518a06) (w 0x124423b49538972 0xfa4aac55b096a 0x139201fc01f0582 0xe24209495788ae))) (q (q (w 0x3ec1dd49598b26 0x13740ee894c92b7 0xb4c23f494d89ca 0x137c254829c92bb) (w 0x1c409a495f9102 0x258e077813292c3 0x2596309813d0c6d 0x259e2ae83d70775)) (q (w 0x25a6194802310b9 0x168a47ac05711e9 0x17542f6496b898e 0x17b600082d70b82) (w 0x168a4b6c24b0a85 0x1e7c36a896f8a56 0x25ce24f848492e3 0x1274238497585ba))))))) (q (q (q (q (q (q (w 0x25de28b850f030e 0x15d24bcc3330999 0xc5a4bdc3d70aba 0x126436f497d865a) (w 0x260624e818692ff 0x16b42d2897f0db1 0x260e0a3893292ff 0x1b7a4c2c3d90825)) (q (w 0x116c22249878aba 0x105a4c5c1931313 0xf5c209498d8662 0x26461e88412931f) (w 0x18f24c9c1a30331 0xf5c2ba4995828e 0x26661f28412932f 0x1b544cdc4c30b45))) (q (q (w 0x19e43d386c4933b 0x26860748932933f 0x1b7a4d1c2431295 0x261c2818513132e) (w 0x178414a49878a26 0x26962af85a28bc3 0x26224c3c9870da1 0x26260c384b3032a)) (q (w 0x25dc221802b0889 0x145c28989890302 0x25de14d842309f2 0x19e42048147133d) (w 0x1ed63da86d8933f 0x1e7c4d3c44d0f35 0x260448549a98db2 0x123c4cb4981925e)))) (q (q (q (w 0x144c36f855d0a06 0x26a64d486d4932f 0x9c44d5c15d0509 0xcb420a49ad8d8a) (w 0x26c626a854c935f 0xd4c26a82370a9d 0x13f410c800f00f6 0xcac14d86970a1e)) (q (w 0x10424d9c2b10646 0x26de36f89b587ae 0x1b5436c879f113d 0x9c4362489f865a) (w 0x227c24c89b69373 0x222436e832d091e 0x1b444d982b10646 0x25e244fc6cf122a))) (q (q (w 0x168a4d9c4c3089a 0x1eec36249b78aba 0x1b5426187ba9377 0x1b5429986c5080e) (w 0x26fe203899a937b 0x1b6424c86df0aba 0x270624785331366 0x227c36589bd0d99)) (q (w 0x9cc131489f8d9e 0x3a410886c50abe 0x13f434b88170cba 0xf1c1f4837f0dbe) (w 0x13e240bc89f079e 0x1b2a44fc481132e 0x227c36849979336 0x1e7c2d1489f8d9e))))) (q (q (q (q (w 0xbb442283ca937b 0x13e4280837f113e 0x205e40b84810d2e 0x98a3dac7b50da9) (w 0x3c433c489f81ea 0x27160ae84129387 0x271e36685330b45 0x1b3c2ae89150daa)) (q (w 0xc9c01283229393 0x273619684109397 0x143c4d849cf9396 0x1b444da83991112) (w 0x130c36589cb065a 0x1b544e485a10f3e 0x1b722d0c6cf102e 0x31c4cf49b39366))) (q (q (w 0x26041d4863d0cf2 0xa7c3cd49818d2e 0x272c1a9807d0656 0x2704365479b889a) (w 0x8544c086dd0f36 0x13f43cf829b0da2 0x144c27c84190d9a 0x1b5440b84990db2)) (q (w 0x168636785a10dbe 0x1684240898709f1 0x1b122d0c48f0d9e 0x14cc36f879b934a) (w 0x267e36883ff1303 0x267c26189cf0d95 0x267e36883ff0daa 0x26061ff89810da9)))) (q (q (q (w 0x130c4d889cb0d95 0x267c44489810f3e 0xde41bf86d10d9a 0x1b541e383d107d2) (w 0x1e6a40bc5a1102e 0x130c3f386df10be 0x13e4365850f0a26 0x168440b848105ce)) (q (w 0x10844d445a18daa 0xca42f8829f0bea 0x186c14a807d0bbe 0xcb419e833f0672) (w 0x108636986950d92 0x1b3a40bc32d0999 0x108c27c848f130e 0x15c42249818b42))) (q (q (w 0xdfc4c08925078e 0x108c4bb84f90a02 0x1b422d0c6970b42 0x25de36c88458b66) (w 0x1b7c4c0c5a90da1 0x16844bb8499130f 0x267e28185748b43 0x26a636f85a709f2)) (q (w 0x26d619189cb0561 0x186c19f814b0829 0x272c007807b0cf2 0x27061fe8697064e) (w 0xccc12988a30999 0x1b2c36a89b30d96 0x86410a81871382 0x1b642d3869709e6)))))) (q (q (q (q (q (w 0x13f2451c3d70f3e 0x123c4d488a3133e 0x169c25183070602 0xf5c2ae849b0db2) (w 0x168414e849f0dbe 0x267e19984d09147 0x13324d4c3990821 0x1440e049b38896)) (q (w 0x228e45186d09383 0x1b3a4e4c0550381 0xc2c18088a3078e 0x1112451c5a1053a) (w 0x274622f89cf8326 0x140411581870a4e 0x128c451842309f2 0x1a5c2d0829d093e))) (q (q (w 0x19e407d83b88b43 0x274e1fe88a38d8a 0x274a4eac2550c79 0x127c36f855d07ae) (w 0x242a4ebc5a106aa 0xa744ecc37106ea 0x25e24ebc5a113ae 0x205c4da49798b66)) (q (w 0x1b7422689790d96 0x1b643cf85b313ae 0x205e36886d5091e 0x26c44da89bf0d95) (w 0x126436f855d0b52 0x26fe36a86cd0a66 0xf5c2d483fd1399 0x42c093865c93af)))) (q (q (q (w 0x276e09c826901d2 0x1b2c4eec2a1071d 0x26fc44489d7136a 0xdc41ba86cd0a66) (w 0x126424d86df053a 0x1b542d08355102e 0x168240bc6d107fa 0x108436c49bf93b2)) (q (w 0x1b2c175800f099a 0x26fc36e844d12f2 0x1a5c36c879f0b66 0xda4247847309d2) (w 0x1684180829d06be 0x52c33c44218daa 0x15741eb83b6937f 0xb4421084990dbe))) (q (q (w 0x16841aa83fd102e 0xffc1c744218da2 0x13c44e4848c902f 0x128c18583cd0d2e) (w 0x1b3c1ad829d0602 0xe6448585a10842 0x26d436582a1102e 0x1b5429983070602)) (q (w 0x126c1aa86d10d9a 0x1084367835b053a 0x50420a49d98b42 0x27862af86c493bf) (w 0x11344bc89b50d95 0x1b643cf89d90dba 0xa74180849b060e 0x1b4421086cf06b6))))) (q (q (q (q (w 0x108636a85a1091e 0xe3a4ecc3370999 0xb441db49e38746 0x1b1c1d089c493cb) (w 0x222420949c58c7a 0x27a6199841093cf 0x228e2cf85971145 0xedc0eb82d10919)) (q (w 0x15424f5c29b0966 0x6942aa49ed846e 0x61a4f7c45f088a 0xdd4288829d0946) (w 0x27ce11b84fa93e3 0x95436389ad0c79 0x85427d49ad8486 0x251c2c449f58a22))) (q (q (w 0x143414e837106e6 0xe844ea4947893e 0xd8442483cc93ab 0x12340ca897b0d9e) (w 0x117c180830b088a 0x14344f8829d0dbe 0x123c34b850306ea 0x65621084230b42)) (q (w 0x13ec424c0b306c5 0x1084211819512f7 0x15741eb89eb0b42 0x16841aa83b107fa) (w 0x6562b784210846 0x128c24689c90799 0xd6c14e83010616 0x10840ca86cf0846)))) (q (q (q (w 0x1a5c2d089470dbe 0x176c14a41958da2 0x272610a81868bb7 0x27ae222802b055d) (w 0xab422449f18886 0x110c3e2844893ef 0x27e607d82648f8b 0x1b343f68889102d)) (q (w 0x1f1414f85a106aa 0x1b442108423032a 0x205e22b854c832b 0xbac24689c1064d) (w 0xca24fdc423001e 0xab422489fd8046 0x27224fdc42313f6 0x272621189f108b6))) (q (q (w 0x27ec368888913ad 0x126436f849d0d2e 0x1b3c27d88171392 0xd7c1ad837106ea) (w 0x65424e849b053a 0x108421185a10d2e 0x1b744a38986832b 0x168434b819512fe)) (q (w 0x108619989a8832b 0x105a2d0c1330cf1 0x25fe363894782ba 0x19e24c3c50d0b09) (w 0x3ec1334995932a 0x186a4ebc6c51393 0xffc20849fb82be 0xb744da49ff8666)))))))) (q (q (q (q (q (q (q (w 0x280e0d4846c9403 0x14cc3cf83ff0f35 0x1b5436c88450d9a 0x144410a84fc940b) (w 0x281650286d0940f 0x26d436889ff0d95 0xf4417f83050732 0x1b7c28689871216)) (q (w 0x2114366829d140a 0xeba422c1950db2 0x28162a789ff84aa 0x10422efc5df0529) (w 0x13e2504c3330b5a 0x149a505c5030832 0x283627c85010456 0x1b2c16e89cd1369))) (q (q (w 0x16b444483d71412 0x1b4436684050dba 0x283e42286d9053a 0x1b2c42f88891411) (w 0xf4418289b50da2 0x283c36782e1078e 0x211436e86d9053a 0x283e2b586c49413)) (q (w 0x1e7c36883fd1375 0x211436e852b0b5a 0x234a422c6d50db2 0x16b429e4a1185c2) (w 0x1b3a509c44d0a56 0x282436f8a11108a 0x7444e04845853a 0xd04244832709c6)))) (q (q (q (w 0x57436349c185ba 0x284631e8a098826 0x130c2ae85a9138d 0x270436584070daa) (w 0x1a5c0ca829d108a 0x118c0c349c18da2 0xc14114889309ba 0x261c27e858705fe)) (q (w 0x16bc4dd4a158a1a 0x1b2c368885f0986 0x1b7447d852b0682 0x1a5c4e086df142a) (w 0x211414e86d5032a 0x27062d784109377 0xc140e081d109c5 0x1a5c48183c700aa))) (q (q (w 0x104a50ac2e10912 0x28543674a178732 0x65414e88451376 0x1b7c1eb8a08908b) (w 0xde41d489870c7a 0x143c4bb890b0732 0x26ee14386c692ef 0x19e4504c14d0d8d)) (q (w 0x90c14486c6942b 0x28544c783990aa2 0x25dc28784e303ea 0x28660ca83b1122a) (w 0x105250dc3a90aa1 0xd244dfc61b137e 0x25dc50c8a1d865a 0xf5c0ca83b1122a))))) (q (q (q (q (w 0x1b34299855d132e 0x25de1d889150daa 0x1974362856b113d 0x227e2c383f304d2) (w 0x265e108850f130e 0x265c36f85a912ed 0x143c27e86d1032a 0xde44f64977908a)) (q (w 0x14cc3cd4997878e 0x287e1f489869433 0x130c42f89811431 0x1b344cb82e70d96) (w 0xa843c949818daa 0x287c4c086de932f 0x13f40ca89770d9e 0x256a4bbc8450a1e))) (q (q (w 0x273447d495b8ad6 0x65444487b51303 0xf5c28189770dba 0x1ed642285130dbe) (w 0x1e4c36c897d11f5 0x1b2c26186cd0542 0x1b3c1e382d105ce 0x1b544bb81950f6a)) (q (w 0x2354368884506fe 0x8440db89d68f6b 0x25f629589bc91ab 0x19e24b8c55d12e1) (w 0x25c246ac55d11aa 0x1b740ca83d71302 0x1e6e261879a92e3 0x25dc368888912e1)))) (q (q (q (w 0x1b7c44f858492e3 0x844422819512e2 0x1e6a44fc7b509fa 0x1e6e36a86dd0a56) (w 0xf3c02a80af0201 0x1f0c17383eb0912 0x26061f4858492e3 0x25c4365879b0dbe)) (q (w 0x21140ca889f0d9e 0x1e6e3da84fd12ee 0x1e6c42f89711229 0x21140ca87b509fa) (w 0x121402c82ee8f37 0x276c2bc47b5890e 0xf5c2ae841312ce 0x217e2d786d0908b))) (q (q (w 0xf5c44fc5850dbd 0x25c64e0891587a2 0x10524e0c9df0cb9 0x217c3cd49d787a2) (w 0x4ca3cdc9770dba 0xcb44b8485f8282 0x74c0e0497191f6 0x27c444487dc92ef)) (q (w 0x143c28186dd0fda 0x21123eec6d109f2 0xff427c85031112 0x1b7c3ee82e70d9e) (w 0x144c1c1837f0a1e 0x108c24282d109f2 0x1f76368879b032a 0x1b3c2c588d50dbd)))))) (q (q (q (q (q (w 0x1f7414e82e105fe 0x1404242805912ee 0x6543cd884b0846 0x115c26e46978d2e) (w 0x1b7428686de8fbb 0x1a5c36885af0b52 0x1a5e3cd842309f2 0x86a212c1770849)) (q (w 0x5dc214421b82ea 0x7060b981c08853 0x7120e1c1730385 0x5cc0e341c582e6) (w 0x1e6e0ba8976838f 0x1422229c42d08a5 0x16dc3db45098862 0xb6614682d88f6f))) (q (q (w 0xb5216bc28d05ad 0x10b422a42d5851a 0x142e218850a88ab 0x125224bc42f092d) (w 0x5a40c74495885e 0xa9614582a4831f 0x107220fc16f083d 0x10b441c416f82de)) (q (w 0x20e61538890883b 0x259a3d3c4090f4d 0x16cc48e484587fa 0x23561ff89589123) (w 0x84a3f5c4030fd5 0x157c44e416d82da 0x22762ae893a8427 0x1e722f6c28d0bd9)))) (q (q (q (w 0x5dc443479d896e 0x5ae0b581b8910f 0xeda0dcc3ff0729 0x16dc20943ff8aba) (w 0x24de2af8936923b 0x258249dc401082d 0xff44c74959881e 0x259e201813292c3)) (q (w 0x13324bbc5b30999 0xff41dc49db896e 0x2626003898893bf 0x22dfc5bf0001) (w 0x16f400045c18b82 0x16f62e281788003 0x5e22e2c5c702f1 0x172c0bc45c78b92))) (q (q (w 0x17262ec829482f3 0x132214ac5dd0529 0x18442b644c98c02 0x172e30685e28adb) (w 0x17a22e7c60d0b9d 0x183c2e245d98c1e 0x172630785c88b8b 0x22eec60b0be5)) (q (w 0x182c2ed40018c16 0x171e30185c68bb7 0x16fa14ac6030529 0x17c42ef45bf8be2) (w 0x17062ea85c08bbf 0x3a0b8c171001d 0x5dc007417f82fe 0x5ce0b9800e82ef))))) (q (q (q (q (w 0x3a0bac175001d 0x19dc007417d82fa 0x178e357800e8bab 0x3a2f4c6bb001d) (w 0x196c00745f18d6e 0x180635f800e8be7 0x3a301c6b3001d 0x1c0c3400f8c32)) (q (w 0x2e0058186800f 0x107a006c00d030d 0xa440b741878522 0x61e215818682df) (w 0x10fa0b7c42b02dd 0xdd44a4441f8352 0x10fe18388dc8857 0x254a2e8c5ab0ba1))) (q (q (w 0x10244ad460b8802 0x183e2d6879c8c1b 0x221a308c4bb0ffd 0x52c4ac461980aa) (w 0x19de2d489608cb7 0x24f2357c5991001 0x20fc3fd46b3880a 0x1aee14f83228d6f)) (q (w 0x139235fc4bd0b45 0x12c40ee818108de 0x2c00381748f3b 0x1ffe2b385a28ff7) (w 0xa1a400c30b09c5 0xb8c1e6483f84e2 0x237616d89b4910f 0x1402491c3731245)))) (q (q (q (w 0x255249ec4fb06ea 0x12fc3ff494985a6 0x256644285a292a7 0x19e24adc4bf0b45) (w 0x14c1794a19826a 0x168a50fc3290646 0x7742584a218fda 0xa12511c4dd09ca)) (q (w 0x1ffc36b4a258496 0x7842574a27910a 0x9cc48b4a298b12 0x28ae4ad86d6922f) (w 0x5c2516c50f102d 0x2b41b14a2f832e 0x28ce45a84e29463 0x2c006800710e5))) (q (q (w 0x28de1aa84fc946b 0x24ca51cc0f11265 0x115c4a64a3b828a 0x115c45884e4947b) (w 0x29062b485a2947f 0x156c2d14a438d8a 0x116c0ec8208948b 0x129426e84e30b16)) (q (w 0x162c134894a948f 0x11e402382d49493 0xb562ad8958808f 0x168a525c41b09d9) (w 0x293e2948a4d8ac6 0x138a528c4b90b45 0xca2529c57b091e 0x295602980030562))))))) (q (q (q (q (q (q (w 0x133252bc9b505e6 0x123c2664a598972 0x296e1ba8588899b 0x123452ec1d70965) (w 0x1b72530c48514bf 0x13342c24a639272 0x299e28184ec94cb 0x277436a4a698832)) (q (w 0x29b624c87b494d7 0x2772537c0c70cf1 0xd541c74a7186b2 0x29d620d847694e7) (w 0xa2253bc5610b45 0x272c4394a798486 0x168a53dc3c511ea 0x9c44a54a7d8aca))) (q (q (w 0x2a0652886d894ff 0x1284541c22d1469 0x24bc2a885850b12 0x31c09b4a858a32) (w 0x1b3429885a2950f 0x28a651485849513 0x3a41e64a8b8a32 0x1612547c2d1151b)) (q (w 0xb9c5304a918a32 0x3c41ed83b894c3 0x140c282889e9527 0x14a42b18a50913f) (w 0x2a5e119858a952b 0x30254cc2330a45 0x3060968129014a 0x2a662c28a990b15)))) (q (q (q (w 0xccc36387b70cf1 0x2a763658a9b8db2 0xa1a54fc2ff0909 0x13740fa834b13f6) (w 0x28ac36549fb89be 0x9f40e084869543 0x24542c5865d09e2 0x25c2551c3d107b2)) (q (w 0x65436e842309e2 0x2a8c4f249718d2e 0x25c43da848505ca 0x2a840ca869706aa) (w 0xb963f686db0d9e 0x73623b81cd092d 0x13e2172c2e50dbd 0x116c4fd49718a26))) (q (q (w 0x9a413e86c7146a 0x129448a858b0a2a 0x27ee1ec865d07a2 0x1b1c550c1571239) (w 0x16141fa8aa38cba 0x27942424aa5894a 0xb961728a9c954f 0xb924f4c9e90db1)) (q (w 0xd42172c6cf141e 0x116c26f84dd040e 0xedc1898410953b 0x2a5436e4aa98b46) (w 0x298e2b18a62952b 0xa6c13e8a9d1469 0x2a642c58a9d8a3e 0x1b5436b8499119a))))) (q (q (q (q (w 0x1b6453184c3097e 0xf441ec865d152a 0x2aae27486cb0da2 0x104a0d0c1a108a5) (w 0x1b445558453942a 0xd645544aab8dbe 0x1b4455582e49553 0xfd414e42e58d9e)) (q (w 0x2ab62c58aab87e6 0x2a9a557c355076d 0x2a9e34b842306aa 0x2ac627181d90b15) (w 0xb96368888905c9 0xeb4488c3791221 0x228e1aa88a29567 0x81c55ac2051469))) (q (q (w 0x20bc0e78494956f 0x116422141cf8aea 0x137422c82e4892b 0x285420a42e5865a) (w 0x126417284109573 0x1b641d883110dbe 0x1b5c26186d5152a 0xb964448a63097e)) (q (w 0x17f42ed8357076d 0xc4c198832f039e 0xb942088505097e 0x2a5436e86c90da6) (w 0x2a720e7c88914c6 0x2a642c2858b0532 0x12fc36a86d70932 0x1b7c32e8a630986)))) (q (q (q (w 0x73c1e883d707b2 0xc442748a950db2 0xafc15d84dc839f 0x138c16284de85cb) (w 0xd5e0e881c08627 0x114a531c4231419 0x108c2424a959112 0x150c1128508953b)) (q (w 0x14260c98446844b 0x29b2112c2250a79 0x168c25f86d70846 0xec418886d513f6) (w 0x73c52886d90db6 0x266c54a83d70dbe 0x85428a84fa839f 0x73e3f681ce9577))) (q (q (w 0x137426f8ab706a1 0x112c54c82990536 0x161428182330a7a 0x266a55bc6dd0b16) (w 0x55c3634abd8fda 0x65422c87b2957f 0x116c17287b29583 0x144c1708a35053a)) (q (w 0x212c54e81d30466 0x2b0e24c858b0b0a 0xa6414f8a731419 0x1fb436681951582) (w 0x1b5c56184231112 0xd6c34b4ac5897e 0xaac4394ac7853a 0x116450687b306c2)))))) (q (q (q (q (q (w 0x1641708ac70532 0x2b0c562884b153a 0x12fc36b83d10846 0x1b7c24c8ab6958b) (w 0x22243f683d10622 0x14f40d08540956f 0x1b4c2e485f70343 0x14141f084cb0d92)) (q (w 0x222450a84169593 0x22243f68ac90662 0x2b1455b86dd0db6 0x288425f86d70d9e) (w 0x2ade0e78abd0daa 0x1b7c24c8ac31531 0x1b5c55b836907ba 0x2af436a8a21097e))) (q (q (w 0x73e1e881cf0d9e 0x21ca510c27b1469 0x17bc1f34ab781fa 0x106422143e78bb6) (w 0x73c54045ef89da 0xb8424241cf8fda 0x170c2fd4abd8936 0x2b161708ac68bf7)) (q (w 0x1ecc5608459153a 0x2b2e14f8a729593 0x15e20e7c1cf08a5 0x2b3636386c504e2) (w 0x1a5a567c14d0509 0x702568ca630532 0x22240e74ad383a6 0x2b562b286c4839f)))) (q (q (q (w 0x6d256bc1cf0db6 0x140c5094ad9806e 0x2b764f086de95b7 0xa5c2594ac39586) (w 0x2a74246819503ae 0xaac2244adf8846 0x2b8e4398ae1832e 0x2a6a572c4230432)) (q (w 0x2b5c44481cf1586 0x2a745608ade9537 0x1b3456883bf1596 0xafc2224ac19112) (w 0xbb45724ac38892 0x140427c857d153a 0x1b62568c4231056 0x2b24247844b12f2))) (q (q (w 0xefc5658a9d0f66 0x166454d8ac115a2 0x222436681cf0b2e 0xccc20b4a9b95ae) (w 0x1b5c2b486c49583 0xa1254dc1cf1536 0x119455a4ac98486 0x233440383130a2a)) (q (w 0xcb419986d90932 0x53432d893b0c36 0x3a434b86790d8e 0x15a436f86d70796) (w 0x222456b86c50abe 0xfc4551493b839e 0x222449d83d115ba 0x1f44466493b839e))))) (q (q (q (q (w 0x29cc49d47d18932 0x165c54d86d50542 0x24ee44486cd039e 0x73c49d8a0f0d9d) (w 0x2a7417f87b4839f 0x3bc42f493b8846 0xb0c164880690bf 0x2a8e05b80b49537)) (q (w 0x2b2e1e680b106c9 0x1b1c33c813f050d 0xbbc004836295a3 0x14ee29d857895af) (w 0x2b9614b84591445 0xf32573c4a51531 0x240588ae985e2 0x1b42575c94506ca))) (q (q (w 0xf9420a41cf839e 0xfbc1f5829c95db 0xfbc22e890687df 0x55c577c65d07d6) (w 0xc2c52e4af18d8e 0x28fa52ec485091a 0xccc20a4a3f935e 0x1b54297899a95e7)) (q (w 0x1b542978a509337 0x1b64230880695eb 0x161257bc32d0666 0x246c2aa4af9894a) (w 0x110c222823b032e 0x2bf61e6848115f7 0x282457e80e90269 0xc44196831509ba)))) (q (q (q (w 0x73c25c86d908ae 0x241a18ac4c30daa 0x2bf622b881706ea 0x111457fc23b0aa9) (w 0x6ac55a83509603 0x120455ac4df09ba 0xa6414d851d078e 0x205c483855515fa)) (q (w 0x105a581c45715f6 0xc5458183991412 0x130c25c86d50db2 0xc5636881cf0622) (w 0xa72581c49b0909 0xc542d14b0588c2 0x70218ac6cf0cf2 0x12342518b0780aa))) (q (q (w 0xe643db4b09890a 0x2c2e29886cc8f6f 0x110a18ac6db062a 0xe6c2084b0d88ba) (w 0xaf44f84b0f87ba 0xea414e4b118886 0x31c4b34b138756 0xfac50b8906962b)) (q (w 0x28243638a3f10de 0x21be0e7845707a2 0x115c40b837f120d 0xde41828796962f) (w 0xa6423089068f2f 0x2c2c437899c9633 0x504577486f8db6 0x1b6419983d1082a))))))))) (q (q (q (q (q (q (q (q (w 0xf444d481cf10de 0x1b4443786d90666 0x1b6c43786d915ea 0x1b3c33c83150da2) (w 0x21be0d58a34862b 0x137c28d855503b2 0x126446684570b16 0x2b2e56583c69353)) (q (w 0x2bbe25088930b15 0x2c2c0e789a91501 0x28243e74a818db6 0xe6424c845709ba) (w 0x1b645858a509413 0x73c36d8a811412 0x2bbc583848c9503 0x1b6c540899a95eb))) (q (q (w 0x2a0618a86790da2 0x20ac1f88af71381 0x73c18a8a8107a2 0xc5633c86d10d9e) (w 0x2c424e0c0fd0795 0x2a2436d4a8188ae 0xc5618a86d7097e 0x299258dc4571601)) (q (w 0x153a532c44b0a8a 0x25ca58ec51b049e 0x2bd41e6497385c2 0x2c7e1298a3495eb) (w 0xc52590c0c70371 0x241a18ac6db15aa 0x28d256ac299058a 0x147455a8259093a)))) (q (q (q (w 0x205c58c89070aaa 0x12e436a86d908ae 0x241a591c3110986 0x1b5436c829b08ae) (w 0x168c26184b91646 0x2aa41d0863d039e 0x158c29886df07ae 0x2c8e36886db062a)) (q (w 0xc54526ca4d0db5 0x2c8e59186cc964b 0x162a593c24f0aa1 0x2cae2508b2984fa) (w 0xc1455a834d137d 0xf442aa851b065a 0x26a422b881709ba 0x73c36883110932))) (q (q (w 0x16244978a209353 0x28861298554937f 0x146c51a8ab588be 0xf6432e8b2b137e) (w 0x1b641998ab907a2 0x73c36883151352 0x6ac2aa49a99646 0x26fe24c846309be)) (q (w 0x28d2591c03701c9 0x26a44cd4b2d8a36 0x26a636d83150ac6 0x216e26184b910b5) (w 0x256a592c4b91649 0xc5436b86db0ac6 0x1b64199890c965f 0x26a4597490d88ae))))) (q (q (q (q (w 0x9ec13e8a349353 0x1b6c58589a8965f 0x158c55486cc9353 0xf5c4d483990db6) (w 0x115c4f44aa9862a 0x1b6c5858aa893d3 0x2cc658586da9553 0xf441ec8b2b0cb9)) (q (w 0x2cd642d85a29667 0x73c5928a090db1 0x19e455486df1352 0x1b6c18a85631456) (w 0x29c24d4c6d11662 0x26a44cd4a098a5e 0xc5636d83150ac6 0x228a4cdc195154d))) (q (q (w 0x26a6164869707ae 0x1b342998a9d0da9 0xa744d486cf05c2 0xb2434b819506e2) (w 0x29c62118b109353 0x2a9e36a85330d99 0xc444d48aa994e2 0x11744cd49a9862a)) (q (w 0x1b7c1eb85971337 0x2cde2888b26964b 0xcd427182050c35 0x2c945534b39865a) (w 0x2b32592c315039e 0x165c2a68acd8a06 0x73c1eb8b251677 0x2b7a592c6df1352)))) (q (q (q (w 0x1b5422b845d158a 0x1402562c6cd0a66 0x108c5804b3d86c2 0x1b3429986d5167f) (w 0x26a459286cf158a 0xc5436881cf0dbe 0x65448a88a29353 0xc4455482c90d2e)) (q (w 0x24ec4c34aa98a1a 0x2a9c562c45d032a 0xc441d88aa90a9a 0x261a554c50d0da2) (w 0x2d060ca8b259056 0xaf416487b3154d 0x153422e8aa69687 0x2aa43678b411686))) (q (q (w 0x73c18a89a90a1a 0x27a64f486d49353 0x2aa6199849112ed 0x13e2451c8a309f1) (w 0x10944514aaf955e 0x151418a89e90866 0x228e0e7839907ae 0x139a5a1c15d1239)) (q (w 0x28fa5a2c4a9040a 0x9545084b4784e2 0xf5c0e78a118a9e 0x2d2e1618ae49693) (w 0xe641eb8acd1691 0x26a436f88a30b2e 0x2cbc32e48a38da2 0x2d261e883d90b12)))))) (q (q (q (q (q (w 0x14cc36a89e908be 0x14341cc8a1113d3 0x228c36681cf062a 0x7842c44b4d8da2) (w 0x2d341e88915169f 0x153c58e8253146a 0x228c28686cd13d2 0x1b440e783150732)) (q (w 0x211607d88449147 0x186a48ac4a91469 0xcb419a8a23168a 0xccc2488a5893d3) (w 0x1b5422584570db2 0x9544e24a598a66 0x29641eb81cf0aaa 0x1b5c0e786df0d9a))) (q (q (w 0x2cbc55f865c94b3 0x13362668586957f 0x16741998415157e 0x14342a6844b125e) (w 0x2aba5a6c1cf062a 0x2d3436c8457084a 0x153436b82d30b2e 0x73c18a8a590a1a)) (q (w 0x2964286892f1692 0x1b440e783151146 0x115c21248a39352 0x2abe11b84fc94b3) (w 0x2d361858301078d 0x112c22b8aa90db1 0x5744dc8a3e9553 0x73c12a863d0d8e)))) (q (q (q (w 0x2b342a749b98dbe 0x165c21086d91372 0x14cc36a86df1552 0x16744d486d70d9a) (w 0x25da210c1cf0da2 0x1b644c38333091e 0x112c16484571056 0x108428689779422)) (q (w 0x73c36685330daa 0x228c367859d0da2 0x26ca210c399062a 0x124436883330b3a) (w 0x153a4d9c9a90dae 0x2bea4d6c1cf135a 0x33c0cb824109e6 0x3fc07e83af10e6))) (q (q (w 0x143c4a283cb052e 0xc444d6c9ad0a92 0x197436685330daa 0x1b3c21083d107ca) (w 0x73c18a89a91146 0x18f24dcc9b30da2 0x73c1cc825512fe 0x2c424bfc6d10666)) (q (w 0x26e44bf854f09e2 0x1b3429986d50622 0x25fe4d981cf062a 0x25fc36c84571359) (w 0x197436685330daa 0x1b3c21083d107ca 0xc5436889a91146 0x26b636f8311039e))))) (q (q (q (q (w 0x26b41b884f11409 0x1b6422b8b111696 0x1b3429986d512fe 0x73c18a83110dbe) (w 0xccc532497f9352 0x153a4d6c4570db2 0x1b544d68b1d163e 0x16240f086cd0a66)) (q (w 0xf444bf850d130e 0x167436881cf0842 0xc1414e4421862a 0x1b1c1d0894692ff) (w 0x24324d9c2550c7a 0x243636a81cf0896 0x15544d9c9b3039d 0x1b34299890d0666))) (q (q (w 0x167436b86df039e 0x26cc4f48a349373 0x1b642aa8ab5166e 0x14cc36a890d1372) (w 0x73c18a86df0d9a 0x261a486c6d70b3a 0x117451a882b169e 0x1b3429986d5166e)) (q (w 0x2434286854d125e 0x26a445186cf0842 0x108636881cf062a 0x10842ae8b35039d) (w 0xc44538899c9147 0x28ac486c421062a 0x228e210855d1146 0x256e36b855b12b5)))) (q (q (q (w 0xd541708a9d14d5 0x1b3c34b8195158e 0x65452286d6832b 0x10840e782c910b6) (w 0x1b3418a88a30732 0xeac537863c832b 0xe3c1ca83550d2e 0x29c436a82a10732)) (q (w 0xc5421081cf0622 0x1b7c4ad81950d9a 0xd544ee41958842 0xb2456286970daa) (w 0x228e36683990622 0x24324adc4210b45 0x73c21088a3141e 0x228e1d88315032a))) (q (q (w 0x1624250822d163d 0x153c20883d1130e 0x1b3c5a082c915ee 0x14341cc86d11146) (w 0x228e18a8195039e 0x1b5c25f84210ffd 0x25dc368490d9146 0xc540ca850d0732)) (q (w 0x228c36b84bf039e 0x18f2486c90d0d9e 0x28d436382591356 0x26b42a78243045a) (w 0x261c2c4826903c2 0x1434368890d07a2 0x65445186d7097e 0x13e2486c1cf062a))))))) (q (q (q (q (q (q (w 0x1b5421282a114e6 0x143445186cd121a 0x73c18a8399032a 0x95c4ca41958842) (w 0x2cfc36b48a3946a 0x130c25f885b0daa 0x73c18a819512b6 0x256e0328092921b)) (q (w 0x1374272849d10dd 0x243656e890c90df 0x90c1348abf0509 0x1b4419986c7099a) (w 0x216c2258551125e 0xc540ca850d0a9a 0x161a266c1cf121a 0x228c55f885b894e))) (q (q (w 0x10862108a2a92ef 0x12642c38b391505 0xa742528986932b 0x26a61ad882b133b) (w 0x26a436785670841 0x265436b842509f2 0x115c2308977082a 0x24bc36884cd0db2)) (q (w 0x243428685510a9a 0x10860e78315032a 0x261c2c481e11505 0x24bc2a8842107a2) (w 0xc540ca890d0a1a 0x25ec27c4195839e 0xedc16886ba839f 0xa6c5654315871e)))) (q (q (q (w 0x10ec210ca6114ba 0xb9c4da832308ae 0x221422b86d4899b 0xa7235dc6d7097a) (w 0xe64229490d8936 0x26561ac838e92f7 0x26d24bdc97b0da1 0x1f0a4d6c323057a)) (q (w 0x1b450c49b386e2 0x27a616d8aca9373 0x17b42f282930549 0x702149c0a10b82) (w 0x106c21c45e583ae 0x284628c890a940b 0xa7450cc3f31509 0x284614c8a109457))) (q (q (w 0xa72522c07b0655 0xdcc5424a6586ea 0x1f403d887294d7 0x20c42f382d694df) (w 0x57c032861a94e3 0x228c05e86c70246 0x42c2a8892f0cba 0x15ec14e850304d2)) (q (w 0x3a436f8ad50aea 0x884285410b8272 0xa72110c4ed09de 0x141c27644ef8a32) (w 0x13240b7833d0bb6 0xb5c2f585d90bba 0xedc1dc82f7008a 0x2ae42b186c90da6))))) (q (q (q (q (w 0x10cc2398359032a 0xa9c17a8a2a85af 0x270c1918a710cba 0xe741cd82d1008a) (w 0x1b4c18a83b70772 0x132623986cb0d92 0x181c2fa816f0441 0x1b7a0b7c2950bbe)) (q (w 0x158c0ca82d70992 0x64149429586b2 0xa4e022838f0726 0x29c417a82f90215) (w 0xedc1dc863d008a 0x1054208839d0742 0x1b2436986df161e 0x1b6c1ac85630da2))) (q (q (w 0x29a4580410b865a 0x286414e845d0a9a 0xe6c32e816f05ea 0xee414989c3073a) (w 0x1a5436486d3076e 0x11cc1ac85630a6a 0xa54085856f0866 0x2cc43668a4d0db6)) (q (w 0x11cc368897b032a 0x2c644f289b48217 0xd642b181950d96 0x1b34526879f0db6) (w 0xa4e17581c082df 0x121c24284e303a2 0x654365816f0932 0x2874526879f084e)))) (q (q (q (w 0x2cc4526810b0f3e 0x1b444bd81950d96 0x18f41d0838e8217 0x1b54221829f04aa) (w 0x10a435d84bd0aaa 0xd64526810b0dae 0x1b6c3688b310d9a 0x2a14565410b92f6)) (q (w 0xdd43e1416f9056 0x1534483829586fe 0xc8c153816f099a 0x10ec19542d785ce) (w 0x225c530854d14de 0x2bf414d837506ba 0xbd657887c31596 0xede49f845d15fd))) (q (q (w 0xedc0b782f50829 0x1b2c17382d7065a 0x25ec08586cf032a 0x9542aa42d78da2) (w 0x1b5c2b08a8885eb 0x1326545829c876f 0x1324266c29b13d1 0x2c0422e84571056)) (q (w 0x1aec58044ed8852 0x1b6c16b8429076e 0xb142a642d792f6 0x15f448343b78afa) (w 0xa6415f8acb0a9a 0xb9c24289b50646 0xa544d84507884e 0xc1c56a8895053a)))))) (q (q (q (q (q (w 0x2bd41db816e8a17 0x12340eb85070a16 0x5be21382e7090a 0xede4158a910539) (w 0x141e36b85610d7d 0x2c2c16b86d502de 0x654365810b0d9e 0x1082085c97b0db6)) (q (w 0x3a44dc416f85ce 0x10861f783cc85af 0xe4c1c780190549 0xa961ac83148033) (w 0x123418ac051064d 0x2a6c559450b85d6 0xde44d945d98932 0x42c54a86d08bbb))) (q (q (w 0x181e16e8b028217 0x29ea152c5630549 0x1f0c1e686958162 0x20ac36f46bb85ce) (w 0x135429e8505113e 0x20ba44fc5290896 0x1afc36a482f8a0a 0x241e14c83f89147)) (q (w 0x17be1c7829f0bdd 0x1a5c4bdc35f0539 0x26ce15682a710e6 0x1a52229c4530da1) (w 0xbfc47c49c3860e 0x28661738ade93cb 0xc8a16ac2d50dad 0x2b1c15387b3058a)))) (q (q (q (w 0x28ae21182e712e6 0x1b3a526c0af0795 0x156c2ae86d71432 0x65c4394a718dbe) (w 0x117434b829d06be 0xbac4d987b30892 0x29ce2118adf05ba 0x179c0c3804712a9)) (q (w 0xce42ef88310bea 0xe144e98a15082a 0x10cc27486c90da6 0x654366839b073a) (w 0x1b5c4ac86df0922 0x1b7453886d914e6 0x1eca023c1950d96 0xbac36789b31336))) (q (q (w 0x221456f8a1905ba 0x6543658a71008e 0xafc19140478dba 0x179e1758326870b) (w 0x26f24cdc50f09f1 0x1b7c02389e1154e 0x11e368810b08a6 0x154436889d50d99)) (q (w 0xe6408580470a1a 0x1b5a023c6dd08a6 0xb743d749b39486 0x11c29a88888f5f) (w 0x1372023c6d108a6 0xb7419149d38602 0x22f61a088bc93ab 0xa741a284611445))))) (q (q (q (q (w 0x1b5c2ad86be93c3 0x1b5422b8b3a8d7f 0x2cfa521c6df0a66 0xa5c5004a7188ae) (w 0x1554288886e9403 0x6ac48a486f8a9a 0x13742728a230a22 0x245622b88170aaa)) (q (w 0x228a539c35b09f1 0x29ee36b855b122a 0xd5436782d107fd 0x118434b8ac7136a) (w 0x1b2c5388a0110de 0x290c36f8a7b032a 0x287436e83990d9a 0x1b2c08586d108a6))) (q (q (w 0xa721ffc047032a 0x114e24c8a9b1222 0x1392437c3ab1389 0x115c2a789c58356) (w 0x129c1148425146a 0x24442c484fd09f2 0x114c14e837906e2 0x27342868399154a)) (q (w 0x21be1cc86cd10de 0x273646683730d2d 0x261c4e684251245 0x205c1a089b1053a) (w 0x2736286854d08c2 0x154449789770825 0x161a4bbc86f0a1a 0x28d425384e303b2)))) (q (q (q (w 0x1b341d0863d04ae 0x154449789cd12ee 0x1b741ff850d10de 0x1b2c023810b0da2) (w 0xa6c1d64047832a 0xb241d6410b852e 0x1e76180879c87ff 0x23ea437c9d31445)) (q (w 0x14d44f3479d8f3a 0x11e02386d1142a 0x21cc28a821709f9 0x129c43b8023146a) (w 0x85e22c84dd088e 0x24124bbc4990625 0xd044f049cd85fe 0x256248aca2d122a))) (q (q (w 0xdc453549d38a62 0x1b5421184f9039e 0x1b343f685330a1a 0x29bc156832a93cf) (w 0x2c407f889710e6 0x5bc1e68acb084e 0x256435d87c305ce 0x65436586cd0a62)) (q (w 0x19741eb86cf07a2 0x1564368804707ca 0x1b420b7c6df0db6 0xf4435d832d082e) (w 0x28760ca86cb008e 0x1214246849d0381 0x28744448817084e 0xa7407f82950bba)))))))) (q (q (q (q (q (q (q (w 0xb9c1a08345079a 0xf9432e83d10d76 0x1b4402383d70d9e 0x27a2521c1950d96) (w 0x31c31e8b130752 0x110c580829f0372 0x1b6c298842908ae 0x218455b83ca93d3)) (q (w 0x110c2f782ad06aa 0x17be298853d0896 0x21cc074835d0795 0x1b4011829d026a) (w 0x110c194844908b2 0x19741e885ee94d7 0x15641eb86cf07ca 0x11c28281950d96))) (q (q (w 0xf444f486dd0da2 0x1b4402383d70d9e 0x10a436681950d96 0x1b6c0b786df1486) (w 0x14c436b85591146 0x5bc36f8a430d9a 0x2c6c45145ef8db6 0x14c42f783991112)) (q (w 0x290c36b84290d9a 0x1b6c2ac86d102de 0x1b3a0b7c6790dbe 0x11c36f83d7143a) (w 0x2b8c14e45ef8da2 0x249417482db06c2 0x27da4f4c3cd0796 0x3f443989f7832e)))) (q (q (q (w 0x111a4f4c9e901fe 0x21cc22e82a9032e 0xb6c1ad8361053a 0x290e1e683cb05d2) (w 0x255416889b90655 0x3fc07e8873055a 0x27a420c8a4301d2 0xf443f685330daa)) (q (w 0xf5c36783e50cba 0x1b2c36880470dbe 0x1b64366816f032a 0x27022f7c5ef0dae) (w 0xab422349c186c2 0x3fc43989e9832e 0x1fb42f784571486 0x1b3c1f2865d1382))) (q (q (w 0xf4436886df07ae 0x5bc0ca86cb008e 0x11644fe84468bdf 0x21cc14e82ad068a) (w 0xf2c17482db06b6 0x26e41944a7b879a 0x3fc43982ad01d2 0x17bc50e82d514f6)) (q (w 0xf9432e816f1382 0x1b4436f83d70d9e 0x654365804707a2 0x1afa16ac6d10f9e) (w 0xb5436a8533143a 0x1b7c1eb86cf0d9a 0x168216ac0470da2 0xe2436a8a4301d2))))) (q (q (q (q (w 0x16860ca86cb0a66 0x6543658a1912b1 0x17bc53889148bdf 0x65436586c50abe) (w 0x1b4436f83d70d9e 0xd1456345ef808e 0x12f436b86bb0682 0x1b5436289a50f3e)) (q (w 0xe6444485a10bde 0x1b3c0b786cd05aa 0x65436586df07ae 0x5be02383d10da2) (w 0x121a16ac1a3088d 0x126459984850526 0x109c2d0c9bd0527 0x20c42e580188bdf))) (q (q (w 0x65436486d30033 0x105a2e5c3590a62 0xf4c1ea85cb067a 0x1b3c36686d90866) (w 0x172e36880470db6 0x6235dc2691375 0x233200cc417067a 0xf442e5829314d2)) (q (w 0x14c436880470ac6 0x1b3c36d86cd06b2 0x17bc0b781950d96 0x158c0b781950d96) (w 0x1b3429886d1008e 0x110a2e5c6cf0db6 0x2b9a2f7c4570f9a 0x1f3450f46bf8536)))) (q (q (q (w 0x25642f783d10d7e 0x172c21480470ac6 0x1b6c29886cf06b2 0x654365816f0d9a) (w 0x147c2538a348bdf 0x2cbc5a4829d0b16 0x19741e8845b08b2 0x1f3c2f746df87b2)) (q (w 0x172c36b88a30da2 0x1b6c36685310ac6 0x9642aa45cb8d9e 0x2cb45a445ef88be) (w 0x158c4ac48a39666 0x17bc45182f508ae 0x228e36880470db6 0x158c0ca85a10d95))) (q (q (w 0x11c368816f0a62 0x1b5c20d82208b43 0x228c36a84270b42 0xe842ef863d0c12) (w 0xe641cf8889073a 0x1b3429883590b96 0x1b3c1ea83d30ac6 0x11c36886c90da6)) (q (w 0x88636d816f0ade 0x2b2c1cc8a851111 0xf4436882e7143a 0x8840ca86cb008e) (w 0xa9c58645a182de 0x111411d854e8b97 0x132414e84570a32 0x15844e946098b96)))))) (q (q (q (q (q (w 0x1b6c36685a10dae 0xb5e16b83ca9147 0x88402383d106aa 0x245444f8328922b) (w 0x1b7436d844308b2 0xd541e382db0c12 0x11c1e885a10852 0x1b2c110816f1146)) (q (w 0x268c120489f832a 0x107c36286c704de 0x10a416d86090dba 0x2bc05483c70b42) (w 0xab443980fd0cba 0xd541e58861113e 0x5bc0ca86cb07a2 0x2b4220fc0470442))) (q (q (w 0x13940fa86c704de 0x197436288a3083e 0xab4430887301fa 0xf2c1e3889f063e) (w 0x88402383d106aa 0x256220fc1950d96 0x11c1e8867914d6 0x158421486cd0a62)) (q (w 0xba436d85a10dae 0x654365832305b6 0x1b3429887cd0442 0x1b443e7841f0db6) (w 0xe642768888883f 0x5bc36885a1083e 0x8860ca86cb0442 0x141a20fc3070539)))) (q (q (q (w 0x88436a852f0b42 0x6a451a42218db6 0xa9c561822b0886 0x108c34b850109f2) (w 0x13b41aa801889db 0xa4c36c86cd13ce 0x1b2436984330846 0xf4c1ea81950d96)) (q (w 0x1b4436780471666 0x201a00cc16f0442 0x2cbc34b8465068a 0x1264466858b09e2) (w 0xf6432e83d10526 0x1e7c4f385a28527 0x1b3c1498019141e 0x1b44023816f0442))) (q (q (w 0x153a00cc1950d96 0x2d24149c45f04a6 0x11c36887ed0a1a 0x13b6367816f0442) (w 0xa7428986bb0b11 0x287c27282a703ea 0x1b7c1e881950d96 0x642768a2713f6)) (q (w 0x11c0b786cf0442 0x13b636887cf0da2 0x13b436a84bd138d 0x1b3c00c86d70ace) (w 0x14344978b488033 0x1b3c110816f1112 0x641cc86d1008e 0x20944e18b4c8033))))) (q (q (q (q (w 0x13b62c481e1095e 0x141e515850d130e 0x13b651584ed0b09 0xb6c4128695078d) (w 0x29bc1b082d68b43 0xa9c19488910c36 0xf4436885a1053a 0x64110816f008e)) (q (w 0x144c3e781950d96 0xf4436886d909da 0x64110816f008e 0x216216bc1950d96) (w 0x28d4276c2ad032e 0x13f4057822910e6 0x1a52304c8610796 0xd8414e8a7b068a))) (q (q (w 0x129c252860906b6 0x85a304c5850b12 0xca422182e909e2 0xa7415384590646) (w 0x144c45e85130b42 0x11c1e882d70c12 0x654365801902de 0x205c28342178442)) (q (w 0x85c1cc88890a1a 0xf4436881950d96 0x64110816f008e 0x1b5c25e89b2832b) (w 0x643668533143a 0xca200cc1950daa 0x78413f41958552 0x18f42c48b2f04ae)))) (q (q (q (w 0x14344c3892f0aa2 0x1b341cc88890742 0x1b440b782210032 0x1b4450a804707a2) (w 0x11e1ac83928033 0x11a0b7c7e70b45 0x2c6210bc531018e 0x2a6c50f422189d2)) (q (w 0x154216bc297057a 0xc2c2c345078a36 0x1b442db86c68b43 0x16143cb854c8c13) (w 0x197607a86b28c7b 0x153234ac5450b09 0x118426e86978afa 0x1aee28a85868d67))) (q (q (w 0x137200cc6090031 0x1372304c29d0616 0x251234ac4a50d2a 0x1492362c29d06e2) (w 0x2b40b8452586f6 0x26441e54027804e 0x1b464c883cc8d9f 0x7ba369c3d71239)) (q (w 0xd841e746d5836e 0xf9448e46d785ce 0x1b7e1ec84148db3 0x12323e6c399082d) (w 0x12d447947cf8846 0x21662ad88a88fdb 0xa1a439c0790269 0x3e42e0488983fa))))))) (q (q (q (q (q (q (w 0x9d4142489f81ee 0x7e42de4275848a 0xf6455048a383ee 0x7dc0fc81789153) (w 0x24562978a7c91e7 0x25661bd837109f1 0x57c4d1c1fb107d 0x26e621189589367)) (q (w 0x16224ddc37106c5 0x13a449a49bd8452 0xf3405883c6926b 0x271e13d85889387) (w 0x168a4e9c3711461 0x29409649e78b6e 0x7742c540a58252 0x108c52f49fb83b2))) (q (q (w 0xb2414e4a0f953a 0x285621189b91622 0x11a50cc1d909c5 0xb4c1dd40478a62) (w 0x3c42048134943b 0x28ae153829c944f 0x55432c4a31904a 0x28d603f832682ab)) (q (w 0xf2a521c1bb08f1 0xd141914a5f9056 0x29ae0dd847e94d3 0x5d2537c2fd06a1) (w 0xdcc4bf40ab8156 0x249a4bfc3cf079a 0x2dc0704a7b82a6 0x2a16168847e9507)))) (q (q (q (w 0x2a2624685e50909 0x1992545c2c9088d 0x11b42a74a9187e2 0xc9c15d897e952b) (w 0xb9c2464aa58656 0x2aa60ff81ec954f 0x62e0c6818b1149 0x16242c3830b07f1)) (q (w 0x86c115854e831b 0x2ace22584ce914b 0x98255bc30506a5 0x6b40714ab98376) (w 0x8c0128448957f 0x2b1e0fe81ee958b 0x199236ac6d50911 0x6240f64acd924e))) (q (q (w 0x297458483cc95a3 0xdcc1b24a6194c2 0x236e15488da95ab 0x2b7614e835b14bd) (w 0x111256fc4570889 0x7ec1434ae39566 0x2436440890c95cf 0xac2578c2ff05e5)) (q (w 0xaf41584af5857e 0x2bee23084dc95ef 0x2bfe24383010919 0x185a580c5a71349) (w 0x188a581c07300f2 0x2c2e581868100de 0x2b02586c079026d 0x52c30f4b0f8b66))))) (q (q (q (q (w 0x198a58cc7030cfa 0x2c7e372868101de 0x19ba4bcc4b912f1 0x2cb6379868d01de) (w 0x2272597c49d090d 0x1fdc58c489d8976 0x73a598c139013a 0x12141e684b30536)) (q (w 0x2cce02c805514ba 0x2cd637e80790cf9 0x2ce600580070bd1 0x3400580070d35) (w 0x1c00585d49677 0x3434f4b3f801a 0x15d25a0c0070016 0xc1c25843db87b6))) (q (q (w 0x1052258c4df09ca 0xab40164b49866a 0x2d4656182ae969f 0x1bfa5a9c4230891) (w 0x11125aac7070542 0xdcc1b14b578846 0x2396472852296b3 0x14825adc4a1090d)) (q (w 0xcfc399452191ca 0xf6433a48e5866a 0x26143744b5d87ae 0x126426f49858cbe) (w 0xf3c48182f096bf 0x2d861eb89de85e3 0x2d7433383e50eb1 0x2d8e286858696bb)))) (q (q (q (w 0x6f607281bd01b9 0x223a51bc503146d 0x261c347488f96ba 0x2d7634188350a62) (w 0xfe25b2c1d7167d 0xdfc55583051056 0x15441648a0296cf 0x3fc1e64a038a9e)) (q (w 0xf5c2bc4b6985da 0x2db625d84d296d7 0x137a5b7c29b06a1 0x1f42ea4b718356) (w 0x2d8c3484b7380f6 0x2dd6297852b0d1e 0x2dde26281fd1211 0x2de61028207167d))) (q (q (w 0x37a5bdc4f3084d 0x164420b4b7d8072 0x68c59f459b8b36 0x2dfe26e84e5094e) (w 0x1a0458584c703e1 0xa6422c8b7f117a 0x24f414e4b818312 0x126454b88cc9707)) (q (w 0x1a2c2b4867a952f 0x76423084e6970b 0x1a242958b750d22 0x18f25c3c4a711c2) (w 0x14bc348868f0a1a 0x2e0433c4b898a56 0x1a24223831303ea 0xb1415d834d1712)))))) (q (q (q (q (q (w 0x2e062538185170e 0x2d9e2c38b670b15 0x55c2cf85930dbd 0x137a2cfc67d0d0e) (w 0x167c3424b8788ae 0x2d9c2c08b5c8b3f 0x1614415859e8b03 0x2d9c13e86590b02)) (q (w 0x28622c0c4a7065a 0x28662c0859f894e 0x2dd434487dd1069 0x2e0425385811432) (w 0x57c2db84148b03 0x1a1c41e832d0cfa 0x162c1e8834d0c2e 0x7641894a19894e))) (q (q (w 0x290250cc4a71432 0xc14577868b10ca 0x1a1c1a88a6f0b6e 0x19f433d8581107a) (w 0x1fe434145819432 0xcb43fcc3b70d22 0x2196343883d0682 0x16dc43286df0d09)) (q (w 0x54c2c0883d0d0e 0x9f432c832d0c2e 0x129c50c8b670cfa 0x16dc0ab86de8b03) (w 0x290602b810090cb 0x16dc43287f90d09 0xd2c41e868702ae 0x9f432c867d0b02)))) (q (q (q (w 0x129c1968a1916ce 0x1fe64f3867c8b03 0x19f2432c83d1685 0x2dc250cc6391686) (w 0x118c49785550afa 0xf4412c8a1895df 0x28661cc8687107a 0x13725a1c5b7082d)) (q (w 0x1e5c50c854f0afa 0x26aa50cc46315de 0x118c51049ab8b6e 0x2d7628c892e95df) (w 0x19625b8c51b0a99 0x5742c48aab1192 0x19f431c86870b6e 0x146c121822d04ae))) (q (q (w 0x12642c34b7588c2 0x2dc45ba85509703 0x19ec5778b3f0a36 0x2dd60dd8a8496e3) (w 0x1fe25c4c8a90cf9 0x1a1c41e86830a66 0x233434584bd0ad2 0x1fe622b86890a8a)) (q (w 0x2aac3428b890cb1 0x20f434387f91056 0x2dc41cc867b08c2 0xe6443286868ff3) (w 0x95c31c867d07a2 0x2cfa432c51b0a9e 0x1fe45b888651432 0x90c4d5867c90cb))))) (w 0x2c4c31c86870a9e 0x16242c28269094a 0x1357 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,770094),(19,116009685147786),(31,109412682498185),(35,4243174525351855054870),(82,8117414157133615882380),(85,98416425255046),(96,544757697290793403921059741836),(129,14631010459),(130,1687647),(133,16644776141),(170,702614870398582801),(181,2170465435547780508135207559380998),(182,34458075442046894512341010),(183,9150620958851165175902),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(188,14905419600110310195234),(189,92918531571846),(190,95117554827398),(191,99515601338502),(195,194621209362531),(197,17115838850114959986196219847254360074),(198,9335151499467107565724),(199,1324114368224616454),(202,936862535436583047),(204,126455112851590),(208,7301984406539018407394448899768392),(220,4353868498943659786262),(222,455616342022563348727372857480),(224,11544125578),(225,15704883371),(226,128654404575370),(227,15704875146),(230,60482389129095748591603422651593867307),(231,1099011914909565140),(262,16107577488),(263,4058639506978097152017),(265,4612167936026263920666),(267,34760085711682396609568793),(269,133052988022930),(272,9298280541962477576307),(274,7545373322689643506665528954126420),(314,4722929499347882516512),(329,136905574113449),(330,1103511116020621519),(338,4219253740403366448772298970955863),(362,1044962120431968425),(363,76473450403172853042766025),(364,12175328519691929477130),(370,132506990485703),(376,8634062630277010899082),(378,136904768684185),(393,132506990485680),(394,936862535503929483),(427,11879669898),(450,1049453076279804105),(475,9335174027361318961352),(493,38690238463189494440615965),(499,2515266406971510306941989988876316),(503,121510733349021),(511,136355079987412),(526,13282155690358707970088),(527,130306356682952),(528,986399382491603098),(530,15705358563),(531,16242229475),(532,16242262243),(533,136355885244595),(543,1067481768574460076),(553,1139543212648243404),(554,13282196222757367775272),(586,1085494518957547718),(587,13429788193594314162220),(600,9298244509318241452204),(612,76473745650166570851860680),(614,1089992070801252557),(630,1085494517682217095),(631,1139547611365736648),(643,1139547609419415733),(644,127558852591785),(645,1058470171206344843),(656,9150688575525389566132),(658,1135041812513890484),(669,316950433490470847659435851833),(694,123315008947227889232461882),(704,1139543210903052318),(717,553996086386753568),(719,1139543210836074669),(720,1139544860976062652),(732,14351864145614343323654),(733,1035941727305842822),(734,14315123789751604543522),(735,14942159955973048975366),(736,15089733908562725388294),(737,15089887040847405711394),(738,14499591230488700059682),(739,14794739135668052885538),(740,14499591248083033849922),(741,1121523315976560841),(742,990912328437547147),(743,3186983),(744,562985691509096496),(746,80273610948638),(747,2028448957264014187361744988487686),(748,1139547061341741273),(749,14647165200672710262850),(750,1058466323519676623),(751,14942313105852063088706),(752,15052993570294320398402),(753,1035908187906162790),(754,15906201738),(755,1058460275534053515),(756,1089951383434608754),(758,262466865186225991416331452422),(759,1121523315305160857),(760,1080944184179867760),(761,702641815480746012),(765,13318999609771288756258),(768,1116972981198831736),(769,1053922586415644778),(771,1085496717980852429),(772,8892375600151817486536),(773,508960089509019662),(774,414381198463688735),(775,648584874378977360),(776,508942495175229478),(780,1090000867430719627),(797,684627416971264024),(798,9335174031760506552529),(813,436892596644823057),(814,4243165518152532975645),(827,563003285842886688),(842,76473745654662473696542925),(843,9335174027911947329752),(845,80273610948666),(847,80273610948672),(849,927821796849270862),(851,98967590600790),(852,981864992377716826),(853,80273610948704),(855,4538173794148566745102),(857,76473745654663023385247945),(859,1116963081701244960),(861,1139544312226742453),(863,9335169527061703000269),(865,1135006073687965820),(866,70730278001255868154872008),(871,542281211494700017224956706848),(872,542278793643060787966607294496),(873,37782510954695860020584480),(874,71335294236765365886902286),(875,8966176086145690189971),(876,37782510954694209209368605),(879,38689205319406831364472861),(968,9664602161),(969,508960089509019718),(970,126457662546031),(971,14832836817),(972,113813011112078),(973,103915862712458),(974,623996742093032377856596467912),(975,16108011631),(976,4058499894839557218321),(977,4722659247634904252433),(978,1117019159009239136),(979,409860003831472150),(980,3579078213603831308310),(981,9150566911255912128534),(982,94017909022854),(983,1058459725644046478),(984,52782665293851),(985,1094503917638443206),(986,8707921672962785788108),(987,977334450822586399),(988,1035947767907999771),(989,4722897968105123438651),(990,8855473062466563088465),(991,1080943081916342302),(992,4722915986902954598494),(993,1058466873409683663),(994,9150666051479267770566),(995,119311240405195),(996,977397681265098894),(997,116562259992721),(998,8006463442074871660576),(999,1094503917571096746),(1000,76473524293741835720483018),(1001,74055672631994579234283722),(1002,7711315545692685795376),(1003,4722875425365424463904),(1004,8855139778499468304443),(1005,114363101986887),(1006,1121528814205984976),(1007,954876934013632657),(1008,15705260155),(1009,15436030071),(1010,131956831281259),(1011,16644882551),(1012,3468397745861227175950),(1013,3579078213603831308302),(1014,4722929494952654798896),(1015,990912328101912715),(1016,1785951),(1017,4058765613815044628494),(1018,4058765607767663427598),(1019,79169199546399),(1020,9335174030111037292574),(1021,810746350761476242),(1022,1135043461982617785),(1023,4722897968105995878491),(1024,1085489020191482032),(1025,139104596893867),(1026,4612122903329330626591),(1027,1139543212648366288),(1028,1139543212648120490),(1029,1139547611231568050),(1030,1121530463808848073),(1031,80273610948694),(1032,6235720156976914792584),(1033,1056798),(1034,10201604120),(1035,1121530463808970968),(1036,138553095839802),(1037,1056826),(1038,138547122929729),(1039,14630789210),(1040,707150362641645626),(1041,1134987379708313724),(1042,1139531116141191322),(1043,806211407535628314),(1044,138555109113975),(1045,139103053766856),(1046,16643973216),(1047,4722929499351238279228),(1048,14315123807345938333762),(1049,16643973178),(1050,16643973150),(1051,131955220668446),(1052,8892371093803075444872),(1053,1139547611231617208),(1054,95),(1055,4722929468561154244640),(1056,136355683164224),(1057,16241320000),(1058,4612122917623988445215),(1059,1139547611231699122),(1060,119860996235443),(1061,1094504467595583658),(1062,4722803382616874156064),(1063,9298280537558256320614),(1064,1139547611231748312),(1065,16644964481),(1066,1121524407836917846),(1067,2031745),(1068,4722929494952654897212),(1069,1139544862318100653),(1070,936862535235272838),(1071,3579091721102299471894),(1072,990912328639307915),(1073,126457662529566),(1074,9335174030110231986206),(1075,16912441374),(1076,1134992872366907451),(1077,1035913683047817277),(1078,1089956879381569597),(1079,9298244509318241714379),(1080,13825335360),(1081,3468343696068628963354),(1082,1089999759597133854),(1083,132505111175335),(1084,9150670557827942449320),(1085,131957099716711),(1086,16241320039),(1087,126454307012635),(1088,132505715417264),(1089,8855414550312466382990),(1090,16108044399),(1091,990912328303329419),(1092,4722875425365692899360),(1093,128650310320175),(1094,15704383584),(1095,138553096110173),(1096,4169401061505165950993),(1097,129206173802669),(1098,1135039063399211180),(1099,131955691233424),(1100,1040445877024571527),(1101,562985691307573277),(1102,4612217505312334897199),(1103,123615100291544634567647238),(1104,101716705247376),(1105,117269494144196338226946082),(1106,9187568547372878684306),(1107,4058576456033222402062),(1108,3579091738698311016477),(1109,936862532081139847),(1110,7711315545692685828144),(1111,1135028616293875868),(1112,797207507151323168),(1113,851250702679736352),(1114,797207507151290400),(1115,36876480744837932821069866),(1116,136347495784491),(1117,38690238463189493702164509),(1118,132505379938511),(1119,316950433490470860304020889629),(1120,129207784136843),(1121,1058466322848465038),(1122,129207784038539),(1123,1139543212648317098),(1124,4722659249284775673885),(1125,38689795687284129957158959),(1126,1139544862318485724),(1127,644075223075119146),(1128,8744333213820420489264),(1129,1139531116342493384),(1130,4390761989290101833751),(1131,139104060407989),(1132,134706416476306),(1133,1085481323139809415),(1134,8486488676587890385096),(1135,139102986403949),(1136,1085497268072218825),(1137,851250702679670816),(1138,1080977166776803345),(1139,1058466323049865370),(1140,8596759265629327523896),(1141,1139547609688088764),(1142,131951059542065),(1143,1080943079768596527),(1144,1040445877025054862),(1145,122105197422654854925770786),(1146,114363102093451),(1147,702630265642000443),(1148,121510599164104),(1149,9150670557827942711496),(1150,134704738697416),(1151,103915929870492),(1152,119311240364231),(1153,120410617782426),(1154,121510196510920),(1155,995415378108162204),(1156,38690090848701209583083568),(1157,9187577558973267247304),(1158,8892398125846871310512),(1159,4169459582458442948622),(1160,139104060383445),(1161,981870486445580315),(1162,4722884457306845331515),(1163,38690238463185095252992029),(1164,16912490593),(1165,119310837670022),(1166,3579091739248066830368),(1167,932353984919879819),(1168,1139539913039519898),(1169,133605831188693),(1170,1094498968963555482),(1171,4722659249284238802973),(1172,553978492321464352),(1173,1058466322915647686),(1174,4538335941879778246681),(1175,136905573990569),(1176,553960348433203222),(1177,391830761847865369),(1178,124807925784691),(1179,562985691509047322),(1180,4722915988552356315230),(1181,73450951463264434129682638),(1182,133605831123122),(1183,127007620407462),(1184,1099011915513651410),(1185,1139544860908822701),(1186,8634067138824709456076),(1187,38689205319405182097301529),(1188,4612194984015730270287),(1189,544971293066723360),(1190,9298244509318241820880),(1191,4501537040870950027329),(1192,9039481123398356893784),(1193,4722897966455855997007),(1194,563012083009732682),(1195,1121528813870252208),(1196,133605831155925),(1197,53199119357155448965939336),(1198,36876296263881448235851818),(1199,8892375597952793968813),(1200,4722929486155488100384),(1201,3468253615829677219862),(1202,5756068777307792465944),(1203,436866758121570326),(1204,936862535235461264),(1205,4722915986901679333423),(1206,38690090871215907842564121),(1207,4722915988552020713566),(1208,1139544311555858642),(1209,1139539913509396685),(1210,1139539913509298381),(1211,1139543212648112304),(1212,508966138500882511),(1213,1094490721619607699),(1214,72544035255679487509848158),(1215,986403230916870298),(1216,1139544861982810325),(1217,436896994691334169),(1218,539789009958194154110284415008),(1219,1139547611231781084),(1220,623993417178057513059625566343),(1221,132506655146153),(1222,38689205319405182030258208),(1223,38690238350587407987572768),(1224,8154037394664548139040),(1225,126455716831366),(1226,35667554853156912508887110),(1227,4169428084752130891850),(1228,38690238350587407785787421),(1229,1121529913046376658),(1230,76473745663681218024734920),(1231,38689795687284131098124336),(1232,698105773145972761),(1233,38690238206452975504982033),(1234,4722929497701635309627),(1235,4464621033075656900678),(1236,76473745663681217957617864),(1237,626472924513770032803654344734),(1238,1035947225267167434),(1239,7711315536895518933024),(1240,9187577559523492823249),(1241,38690238350571462921150481),(1242,1035942277397692616),(1243,4722929497701635309659),(1244,1094503917571219669),(1245,119861331779730),(1246,1139544860908757171),(1247,9335174030111171870889),(1248,1094495670428213395),(1249,120960977551507),(1250,1085495067505270953),(1251,1139544860908757149),(1252,4501415413990170116127),(1253,114363102478471),(1254,121510196502728),(1255,127558852821161),(1256,136904701657257),(1257,119861331779735),(1258,1058460275534569670),(1259,8154037394664548073504),(1260,38689795687284131567886353),(1261,4722875449008146145360),(1262,35667112131297494145056847),(1263,4501442453732627988506),(1264,76171514199766512648708300),(1265,36574359898330127221178393),(1266,121510599155912),(1267,4501537039220810170433),(1268,127558852665479),(1269,8560329705973794537671),(1270,136905573990579),(1271,1121523315976634537),(1272,1044962122311254216),(1273,134156727894201),(1274,136905506963637),(1275,127008761307271),(1276,4501415414540529909791),(1277,139102986313901),(1278,936862535235461255),(1279,1121515618455584953),(1280,1058472370229600461),(1281,9187577558973266985127),(1282,35667554925223303713710150),(1283,136905506832565),(1284,34760417766588171598618703),(1285,133604756594787),(1286,9298276039463033012434),(1287,76171292834334579537576138),(1288,9335174029561080512725),(1289,544999334170386520),(1290,8966176092743431471308),(1291,8006463442074871758880),(1293,1121530461929537689),(1294,36876185524866912287842330),(1295,8634058125577939419334),(1296,136904768684201),(1297,9298244509318241714380),(1298,4722911454162711740441),(1299,409845160357371918),(1300,9335151511563212128460),(1301,1040448076048335047),(1302,9187573055923462799573),(1303,127004801384586),(1304,76473081472792229632860314),(1305,72846488431803294284185632),(1306,7674777890846378377350),(1307,133602609111123),(1308,3357699252176986284057),(1309,391848903789723673),(1310,76171514199766513923891408),(1311,41377110001486973951868260422294929440),(1312,111610900471954),(1313,36876296268389996135145519),(1314,932356186828841099),(1315,76473450461721297466007696),(1316,76473265944686529046052896),(1317,36876591452328371157786706),(1318,990912328639078547),(1319,4722911481653858386011),(1320,4722915986902954524751),(1321,596749969572003696644192960572),(1322,8486439136441965019275),(1323,70730646931628794983317704),(1324,1121528814071783651),(1325,1139531666299707580),(1326,9298240006267967611082),(1327,1139531116342476954),(1328,76171182131347190535807178),(1329,76171477315286115515269330),(1330,134704336044232),(1331,9039454100151123853394),(1332,1085481323207401670),(1333,36876296263881447094837295),(1334,76473450479738995181469900),(1335,941365585442832528),(1336,9187573055923731357912),(1337,1099011914909573333),(1338,36876480744838482845556810),(1339,4722897970854976381022),(1340,833236304170188832),(1341,4722659249284238778385),(1342,4722897970854976274491),(1343,4612230989720387518496),(1344,9187564043226314383566),(1345,65288783381671362860073107),(1346,7489927593560938135594),(1347,3468379716619243560974),(1348,129207784521866),(1349,1040450824424702118),(1350,120960977551387),(1351,120960976511003),(1352,1139532216457150492),(1353,37783433291899545095233565),(1354,75264635363109004216041640),(1355,1139543212648267957),(1356,9335169527061367455956),(1357,1139543212648243401),(1358,1094504467595583690),(1359,1062978719844114637),(1360,3579091739248066830365),(1361,63475173277808086433841299),(1362,986402131404865678),(1363,1058470171944542378),(1364,4169459582458711556113),(1365,139103053611165),(1366,1139540461520126109),(1367,134156727763129),(1368,9335137998564367138989),(1369,8596759261230744305712),(1370,136904701575337),(1371,1080985420631179408),(1372,4501487472134567903279),(1373,139104530219189),(1374,1085496717980950733),(1375,65288783458239153595138196),(1376,38689795628729638756933664),(1377,127008761258150),(1378,127008760782983),(1379,4169459592354651783182),(1380,833236304170287136),(1381,1089992070801293514),(1382,47152829718798713500336160),(1383,4722803367771655045151),(1384,752161614132011050),(1385,12684976266),(1386,133055739748498),(1387,8043735295270669877451),(1388,70124486732194071539032209),(1389,1103448436743397464),(1390,9335146996416699236506),(1391,1121528813870399654),(1392,127008761258119),(1393,571996608583549468905430679600),(1394,9298244509318174605513),(1395,4722659249833927507985),(1396,70730278001249820706291850),(1397,73148646153823889913397452),(1398,38690238350587407248916509),(1399,136905372663977),(1400,1053963823470960778),(1401,38689795628729639025369120),(1402,128108541304966),(1403,126458401448070),(1404,1139544862318362829),(1405,1121528814205796553),(1406,76171514204273961841918163),(1407,129207784546474),(1408,4612217505313207337019),(1409,79170139185167),(1410,1121528814004502732),(1411,11544125595),(1412,1058470171004977307),(1413,113259361722383),(1414,3468343696068628963350),(1415,4169401061505166336032),(1416,1044962122311344334),(1417,136903761952921),(1418,3579060181061500878873),(1419,76171514204273961841959128),(1420,9664200737),(1421,1121528813870399704),(1422,139104932921525),(1423,113260167282715),(1424,35666890743346460969132057),(1425,65288783422205408773849233),(1426,9335174031210750632136),(1427,136905573990581),(1428,1139540462862180509),(1429,1139539913106366621),(1430,131951865233435),(1431,1085496717980573866),(1432,7674638245172531699743),(1433,5111771408310491249623129835004043),(1434,113253993013263),(1435,136905506881717),(1436,8929034874177625145458),(1437,98967590600762),(1438,1094498968963268755),(1439,98967590600734),(1440,98967590600768),(1441,3579091737048506703904),(1442,8892375593004521857169),(1443,338961285132181299076296216168329539706912),(1444,38689205319407381053177873),(1445,9298244509318174679241),(1446,130306826453197),(1447,69823103782471361639809159),(1448,8523413688832652263558),(1449,1094503917571063974),(1450,126449139376192),(1451,1094503917638443174),(1452,121510666330258),(1453,1139539913509019818),(1454,1139547609419653289),(1455,1139543212648366256),(1456,4612235510914348630042),(1457,1139547611231781052),(1458,1067452079210299422),(1459,1139540462124204220),(1460,1058466873409249419),(1461,38690238463189493702418492),(1462,4722875446807511826479),(1463,959381633421082768),(1464,9335174030109896441886),(1465,932325396946477086),(1466,61357486846451205206925359),(1467,38690090848700109735600175),(1468,1085466478122246174),(1469,134705611301043),(1470,65289410570967669760229521),(1471,76473450466218298144251934),(1472,1139544862318485692),(1473,1094498967956816050),(1474,15704481822),(1475,1121528814205984944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e425e88751485 0x2dfc222848f0d12 0x26ac286842909ba 0x19ec403868b0ad2) (w 0x1a1c0af8b4290eb 0x19f41968399107a 0x26ae43a8b790c2e 0x1a1c33e85b7128d)) (q (w 0x12945898639107a 0xcb41cc89ab09be 0x21943fc8b7110ea 0x251e28d858490eb) (w 0x146c2c4822d0a9d 0x1fe63fc886510ea 0xa72432c15d1259 0x20f43694875869a))) (q (q (w 0x8dc4dd85508da7 0x26ae24084fb0166 0x11c24f9c42313e5 0x22a432c4a198592) (w 0x2aac342883d0d0e 0x2d0e33e89871056 0x2a9441e8a510d01 0x12240e0805500a2)) (q (w 0x1a0c1b1853305c2 0xa740c08241015a 0x157c344846d1406 0x13f4349842306e2) (w 0x15142a58b4309f6 0x19f42da867b0732 0x108c485454b8d1a 0x1f541874a5189f6)))) (q (q (q (w 0x11b40c081c10096 0x7f425d8a9d0912 0x1a3433e85b50cf2 0x2dac34347d58896) (w 0x16d43ea82e10d0a 0x157c33e82710d1a 0xf442bc47d58cf6 0xa74138855f0faa)) (q (w 0x140c286850f0d26 0x16d433d854b14a2 0x1a122a5c68d0cfa 0xaf43d947d587ae) (w 0x64c59f4a518592 0x108c27c8b438a22 0x13d459985d496d7 0x20f41c74b338166))) (q (q (w 0x2ccc5a184fa96e3 0x128c2118aff16d6 0xa7416e8a9d093e 0x2ccc27d4b439372) (w 0x2d0c2224b3389f2 0x2a7424f8b330a8a 0x26e414e860705ba 0x2cce15382ad0846)) (q (w 0x14445a1c9ef167d 0x274459f4b7f8846 0x2ccc5bf84fb042a 0xb744bd4b338846) (w 0x75c0df8a9d0baa 0x25ee15382ad1666 0xbac14e835f0ba9 0x108c4bd848d15fe))))) (q (q (q (q (w 0x11124bdc2a7055a 0x2cce5b58b3f08be 0xa7416e8a9d0946 0x25ec27c850f0a22) (w 0x19624bdc2a70846 0x1a14095855d07b6 0x17521edc3610162 0x8cc1ed4b6b8a16)) (q (w 0x29c0e785030a4e 0x1a4c5068b6b06c2 0xc2c1868307093e 0x1a3454e85ad091e) (w 0x108c14d860705ba 0xe7c1c743db8d22 0x12ec2d14b6b8d0e 0x2daa5bfc68d0b5a))) (q (q (w 0x1a0c1aa835b0fe2 0x75c4c58b3e96d7 0x108c54e848d141e 0x78409586589713) (w 0x123c259891703c6 0x175248bc6930aba 0x2e241758b8b8432 0x2dac27c85170a26)) (q (w 0x20d41ed829d127a 0xab4153897b0d22 0x2cfa1edc29f0846 0x116c2c584e303b2) (w 0x11c40c081c092f7 0x28340e7851512f6 0xbbc14d82fd1092 0xaac4f884831276)))) (q (q (q (w 0xf6c02c82190baa 0x25ac33c48498846 0x144c34988670b4a 0xb8414e835b09f2) (w 0xaac08288351092 0x1a0421182190baa 0x212602c869107b6 0x25ae157800506c5)) (q (w 0x17524bdc29d05c2 0xa5c15587b506c2 0x2124280893d12f6 0xf6c211848300b2) (w 0xd8417685d48907 0x2c0c18e484995ae 0xb44462804d012e 0xbbc52685d495af))) (q (q (w 0x2cfc0d1867915ae 0x1264250857d106e 0x13e42808a0d0456 0xb0456181051092) (w 0xa7c14c82bb0556 0x2bfc24383db0d02 0xaba082c4230906 0x2cbc2384a4d800a)) (q (w 0x17544c489f10302 0x13e428b8513149a 0x121c1ed82ed06b6 0x120c57f8105053a) (w 0xc1574a4d8846 0x2bfc0828a4d05de 0x4161ed84230906 0xa744b5849f1419)))))) (q (q (q (q (q (w 0x8544c442ef8846 0xa6c2468a9d03ae 0x18e2241c423127a 0xd541bb80e313c6) (w 0x144c23884f90362 0xbbc4dc84830932 0x27c4157801f0052 0x1a142038683106a)) (q (w 0xf6c340829f0846 0xbbe0828a9d0d22 0x13e428b85131311 0x185a241c29b06b6) (w 0x16b40d7809713b2 0xc1c346883708e2 0x120c14e8abd061a 0xabc2258ac5003e))) (q (q (w 0x1a441ed868113e2 0x123454e81d7091e 0xabe1778423020a 0x7b458581f5012d) (w 0x139434642ef83e6 0x185c581831b066e 0xbba19bc4c7012e 0x23140258679098e)) (q (w 0x41424681b70d02 0x6241ed82c10576 0x2a2421182af1586 0x2d0a082c423020a) (w 0x212454e848d03ae 0x108c14b82bd0556 0x414288850f07b6 0x2a7422f8b64855f)))) (q (q (q (w 0xa744bd89f115fe 0x143c1ed8423055e 0x2cca157c1050a22 0x4142118a9d03ae) (w 0xa7c3c9868685df 0xc043ee868d0d02 0x2bfc17782d105fa 0x144428783db053a)) (q (w 0x2e2a177c423020a 0xabc28082ef0556 0x26e44bd42af8846 0x13ec11b85511512) (w 0x1754155842309f2 0xabc27c84fb0166 0xaae08283db0846 0x2cfc25088031095))) (q (q (w 0x143427d821513a2 0x26ac27c42af8846 0x6fc243848d05da 0xbbe21181050556) (w 0x117456182390aa9 0xbbc287829d057a 0x274459f81bf15fe 0x108c08282ab042a)) (q (w 0x68c0d383368473 0x12c59f88950cf2 0x2122025c68103ae 0xc1ed848d15fe) (w 0x8e449e85010556 0x20f402542ef8846 0x2a7446283db053e 0x2cfc22f844500b2))))) (q (q (q (q (w 0xabc15582ef037e 0x41411c84fb0a22 0x22044f7404b8846 0x68c025849b053a) (w 0x2a7459f845f088a 0x14441778059037e 0xaac11c84fb127a 0xa72025c423020a)) (q (w 0x283a082c49b08b2 0x14540828471052e 0x85427d893d0a22 0x1640df8a9d167e) (w 0x1ecc21184490352 0xaae2f282398096 0x8e4157c1850381 0x117422b854a85df))) (q (q (w 0xaac1ba84f50a4e 0xcde02587b305de 0x2cc1edc1970ba9 0x120c19b84fa8907) (w 0x108c224856f0472 0x8641ed43378096 0x2dfc33c43db8892 0x143441a87f10d22)) (q (w 0x15ac27d83370d26 0xf6c28083610d0a 0x12c211867b0472 0x152e2c084e28907) (w 0x2b1404b8aa90c2d 0x12ec16282cd0baa 0x152c34684710906 0x140419b86930a1a)))) (q (q (q (w 0x75433c83db09f6 0xaac1778b3f03a2 0x6a40c481b70472 0x12c3d984230892) (w 0x128455d8b3e8473 0x12c3d984490352 0xaae2118239090e 0x25c30b8b0b121d)) (q (w 0x6241ed88c505d6 0x8e4246804b0892 0x13ec33c84bb0846 0xa6416282cd0a4e) (w 0x1ecc22481a908e2 0x7740c2868d0096 0xaac57f84b303c6 0xbbe2118239090e))) (q (q (w 0x19ec1ed8057122d 0x13e41ad83770d0a 0xa742878923127a 0x1a342d382ef08ba) (w 0x2bfc243804b0f66 0x1a4c2118239091a 0x85449e42ab8556 0xaac5978105167e)) (q (w 0x12c3d984490352 0x12e2118239090e 0xc9a082c057020d 0x2074381423985ce) (w 0x9f42c742ab9232 0xe8c31f42ef9556 0xb1423843378dee 0xe7c1d1864a87b7))))))) (q (q (q (q (q (q (w 0x19541d087628907 0xe9c32344838906 0x2cc10d454b8e7a 0x1d22059c22b09ea) (w 0x1c9a2a5c4830a96 0x1d822c0c6450742 0x1a3a2f2c6530742 0x14a434486798096)) (q (w 0x16a44d947f18a56 0x153c1bd890c903b 0x1e62424c5550962 0x12c244ac29705e6) (w 0x57c343490d88c6 0x271a3fbc7f70c2e 0x127c2c5490f8a2a 0x24660778134922f))) (q (q (w 0x29f24b5c5b316d9 0xc1c244497b8a52 0x3bc131498985fa 0x39a139c55f04e6) (w 0x13042d149ab8176 0x147e28f829c9367 0x23f23f9c4c10fe5 0x1e5c5b38589060e)) (q (w 0x55c14348fd8586 0x95c4d549c784de 0xb3407349d99626 0xeba4f1c46f0592) (w 0x10fa526c2970536 0x1fdc58c443f83ba 0x260628989809553 0x2d1241fc5ab107d)))) (q (q (q (w 0x169c3f64ad78696 0x1fee00687fa8fdb 0x20ba581c34515f5 0x169c42c482f8b4a) (w 0x2c66202804690b3 0x1fa2549c4091525 0x101c50447e98812 0x265629889949413)) (q (w 0xb5a51cc13b1471 0x20f400c42d78586 0x9d62d28274965f 0x2bca201c40313cd) (w 0x15a452145a58b66 0x2bce2d68b769487 0x1b62590c3a11641 0x60448646d982ae))) (q (q (w 0x237614b88dc921b 0x2892599c5ab0af1 0x10141de4a258b5e 0x2d0e1fe8414967f) (w 0x62a10bc409042d 0x1034543416982d2 0x1036205838e8317 0x1ada543c5af082d)) (q (w 0x16c451946b790a6 0x214e1fe84128b63 0x2652519c55d1525 0x10042d24995880a) (w 0x290e2608a428b4b 0x2c3a454c3fd1151 0x16ac4d14a938802 0x2c3e25d8ac69347))))) (q (q (q (q (w 0x254a4aec4bf12b9 0x16a45764953880e 0x28960ae8a2495db 0xa923ebc5b50fad) (w 0x16dc5a342a5880a 0x28fe2db8a3e880b 0x13ea53bc53114ed 0x4025a2c93d0a4e)) (q (w 0x269a5a3c003000a 0xa422349a7896e 0x1ecc21189ea96cb 0x2dae1738aa493d7) (w 0x10325bbc2d108ed 0xa843bd4b7f8542 0xb4459f4b898e72 0x2b0c2384b8b864e))) (q (q (w 0x20ac4434b8d888a 0x1640e0488795ba 0x2e462438b8f890a 0x212c54e805906ad) (w 0x17ee2fd845486af 0x153a5c9c3d1105d 0xd6459f4b958466 0x121c57f84b2972f)) (q (w 0x2c00686009733 0x2d442244b9b800e 0xc17585ba96a3 0x2e7e14f81b8973b) (w 0x2e8626e830d1445 0x216a27fc51709fd 0x5da28bc4a70a42 0x2e8e003800b001a)))) (q (q (q (w 0x174a5d2c00d02e1 0xb141c245c78b8e 0x3ac2e0438588da 0x9a442c40eb81da) (w 0x174e02785d481db 0x2e9e28c83790aa1 0x2ea616282c30aa9 0x174a5d5c2a90649)) (q (w 0x123c26745d38042 0xee451b8578975b 0x28de17389b48773 0x2ebe347804b0d15) (w 0x14962a785250aa9 0x2ec612782531745 0x180a4a1c9430b11 0x2ece006800b000e))) (q (q (w 0x2ed6006800702e5 0x3400580070d45 0x13142608772976f 0x2eee07786669773) (w 0x7c25dec41b1485 0x14342a74bbf80de 0x6ec260847c9783 0xb4c3a6447d8ad2)) (q (w 0x15a41324bc38e56 0x2eee07d8bba978b 0x18325e3c5470b0d 0x1584378460d85a6) (w 0x16bc2d14bc98aca 0x1aac1ec86a89797 0x2c00680070be6 0x3400386aa8be7)))))) (q (q (q (q (q (w 0x3ec32c4bcd8016 0x3c432f4bcf81ea 0x19ec06386e697a3 0x51c3144bd38c7e) (w 0x1c2f14bd58286 0x2ce25ebc00b001a 0x1bc3f94b39801a 0x2f6e41e85a297b3)) (q (w 0xc725eec34909c9 0x9c442c4bdf881e 0x2f8e0fe828297c3 0x2f9612581450fad) (w 0x2f8a5f3c1b703d9 0xd242704be384d2 0x10dc0cf845497d3 0xaac28d885688ab))) (q (q (w 0x2fb603c872a97d7 0x2fbe263807903e1 0x49c091806707ed 0x2fce26285a297e3) (w 0xa725fac06f026d 0xfc42c44bf78b96 0x23bc3c8870a97f3 0x131c260873097f7)) (q (w 0x2ffe2488a4297fb 0x26404a81ad0415 0xa84261831a9803 0xeee2b583ba9807) (w 0x164c13582450505 0x301e4e38664980b 0x238a604c5b713ad 0x1cf40af8c0b8b6e)))) (q (q (q (w 0x1fa2606c3490c4a 0xf742ef4c0f80da 0xf841ee85e09823 0xe961d2898c87bb) (w 0x63a1f0c3e11821 0x560f681ef002a 0x520c7cac30539 0x2e8a00ac5bd0b9e)) (q (w 0x9a414145cf84a2 0x263612187d68507 0x1f9c29484230e8d 0x1f444c4c118e92) (w 0x1cec4e086649827 0x30561e883d707ca 0x203a60bc2e71385 0xb443054c199396))) (q (q (w 0x306e45e89ca8c17 0xa1260ec2e71395 0x165c2bc45378a6e 0x2a3c23f45378a6e) (w 0xba41934a8f84ca 0x157c4fc4c1f80f6 0x3e42dc49f984e2 0x308e0fa883e9843)) (q (w 0xa12612c4570a9d 0x2782613c2710b56 0x1540804c2991ba 0xb9c422873a9857) (w 0x3fc60c484585a2 0x1cec1e88c15079a 0x201439e4c1987ae 0x30b616e8488900b))))) (q (q (q (q (w 0x157c5ed4c2f8936 0x126c17084889863 0x30d60a6873c9867 0x30de60982e9101d) (w 0xd8a604cc090f85 0xa1a61cc501127a 0x9c42d581f5186a 0x9ec13e86a6986b)) (q (w 0x1cf42db88b09877 0x30f622d8b5e9163 0x129c2c583131555 0xb3416384e4987f) (w 0x310e2db82869883 0xa72622c3131055 0xf3439d4917922e 0xa22623c0e901f6))) (q (q (w 0x16dc4e34c498b6a 0x31361be812c9897 0x1622627c5690e85 0x2adc1934c518a1a) (w 0x2a4439d4ab78f32 0x314e2b287469523 0x2b2262ac1fd107d 0x257a62bc2710b56)) (q (w 0x21242aa8c5986f6 0x1d1442a8b87184a 0x106452148498e82 0x1244169847c98b7) (w 0x2204185829c88fb 0x21143e74c5d89c6 0x308607b8c20908b 0x2f6a62fc5b7159d)))) (q (q (q (w 0x29ca630c73d0b6e 0x129414e4c638a26 0x319e28c88bc98cb 0x1c9c24c87dd0c7a) (w 0x12ec263874510aa 0x290c3a148558e82 0xfc40e784190846 0x2d8c628848f07e6)) (q (w 0x1d0a634c7410a1a 0x238242ac4c110aa 0x1545444c6b927e 0x1c9c17387cf154a) (w 0x108c366806d00f2 0x31be2478a4298db 0xa6414d89230991 0x2ace2478ab298e3))) (q (q (w 0x31ce03b80750b7d 0x138a63ac5130b11 0x144c0c74c778932 0xde462e418f8846) (w 0xf5c07d83b898bb 0x201437343b98abe 0x31ee62a874498f3 0xbb414e8ae1101d)) (q (w 0x3a4623892505c2 0x1b9c6088c6d026a 0x31e43a54ae18fce 0xeee16983ba9823) (w 0x1a0a623c55f13cd 0xf5c4174c119822 0x31e629b85a298db 0x13043a181b71089)))))))) (q (q (q (q (q (q (q (w 0x131c39384c50e82 0x231402a8aa4908b 0xb9c5448c7d891a 0x21144fc873b18ff) (w 0x1d0c3a087270846 0x1b9c26084c5098e 0x28dc3ce48458d9a 0xf841a482b51832)) (q (w 0x7ec47987450c4a 0x1cfc38a883f03fa 0x1cec1f286650d4a 0x20f42af8c7907ae) (w 0x1cf42db82710e92 0x30dc60c4c818e96 0x7ec3a286250692 0x1cec1f2866503fa))) (q (q (w 0x320441f8c1507ae 0x211463c86cd048a 0x1a0c0a6883d0abe 0x1b9c2db82710e92) (w 0x30663a58c110e7a 0x5b261bc3e111e5 0x6ec3f9826103ee 0x4dc09a87430142)) (q (w 0x1c9c03c8c4715c2 0x92439f8c151832 0xf4436684e9048a 0x211463c83d70e76) (w 0x53441e855f1822 0x16dc13887490d06 0x2b863a5873d0dce 0x311a60ac27118d9)))) (q (q (q (w 0x7a41434c198a52 0x53413885b713f2 0x230c00d80e283d3 0x3fc40782ad019e) (w 0xf344e185dd017a 0xf9433282e71596 0x7a439d882f07a2 0x131c3a187410e4e)) (q (w 0x306436684c1098a 0x1b9c138873d107a 0x2b8434187470e92 0x3044121824b0c8e) (w 0xee20f4c74b0e92 0xee62af80fb104e 0x1d2c39e88450d05 0x93c12986a68c8f))) (q (q (w 0x1a9c1ad8a06904f 0x126c2318461053a 0x211627184e5093a 0x27e628789590aa1) (w 0x7d4312834914a5 0x16dc1eb883f1346 0x1cf40a682710abe 0x1d2c61a868294a7)) (q (w 0xd6c6044ae18dce 0x20f4422832d117a 0x7e40f64c098e7a 0x3e407b816d02d2) (w 0x157c1308bc5043e 0x29ca0b4c1bb04e2 0x7240b4421f8a1e 0x10cc21289f50d4e))))) (q (q (q (q (w 0x243440282431092 0x1cec5708c090e86 0x1cfc38a84cb14a6 0x13a40f4874b0dce) (w 0x1cf4341814d0c8e 0x77424441698d9a 0x9c444441c983a2 0x5a463d48058b6e)) (q (w 0x1a0c0a686e70e96 0x20fa0b4c6cd0e7a 0x1cf43a58683029a 0x1f342a84a538dce) (w 0x143c1ad84fd046e 0xcb41a5834d053a 0x7d40fd88450c4a 0x1e43f4873b14a6))) (q (q (w 0x53436681690e4e 0x1cf42db81e90d06 0x2b3a3e6c6e7107a 0x1d2c13886830486) (w 0x2116373873d0b6e 0x138c27284a91609 0x21d61a588748953 0x1a9c4fc84a98952)) (q (w 0x2124219842513ea 0x132c0f4890d108a 0x229c31281ef03ea 0x191c3e687430376) (w 0x5a439380790dce 0x1d120b4c6cd0d06 0x53436681691112 0x16dc3a582710d06)))) (q (q (q (w 0x2b220b4c6e70e7a 0x1d2c138873d0b6e 0x81435346478dce 0x7bc0398625040e) (w 0x9c445847cd83ea 0x262422c6e70e96 0x211437f48a780ca 0x21242628914908b)) (q (w 0x16dc41e88450c8e 0x1d1c0f486e70e7a 0x222437f86cd02d2 0x1d2c138873d0b6e) (w 0x5a637f86cd0dce 0x1a0a0f4c87d1365 0x1bfc0b48647829a 0x8b42c341698e7a))) (q (q (w 0x24e43a348458462 0x22c655e83b69093 0xd8a486c87d0b45 0x256410c88811352) (w 0x143427d883b09f2 0x26ce29487469273 0x2aaa4fcc0cd101d 0x20ec5e08c510592)) (q (w 0x29ce48a874694a7 0x145a567c2c90aa1 0x273a570c6a703b2 0xe407149cf8362) (w 0x145447185869813 0x2e3c4634c118b6e 0x21e40fa8c11084e 0x1bfc39e8183030a)))))) (q (q (q (q (q (w 0x1cf25c7c1690932 0x306637f8c119816 0x2f2c4e3856b1521 0x20f43738c190b16) (w 0x126437f873d0b6e 0x301a4e3c1f502d2 0x13144e34a9187e2 0x30624e3c6cd0e82)) (q (w 0xa741a5862503f6 0x9fc55588cd0a26 0x21e4189818116ce 0x1bfc3a489c718ee) (w 0x1b343f381690932 0x74c28b49c7971e 0x231c24280590382 0x12645c789c7084e))) (q (q (w 0x108c55d49c782d2 0x2b365558acc971f 0x2b34603c34d11c1 0x126437f81f50412) (w 0x30644d78c769833 0x60c0c28a9707a2 0x1cf42db883d0dce 0x2d9a4d7c1690dfe)) (q (w 0x30f418986a703a6 0x12641ab884b18ee 0x24fc4718b6686af 0x16dc22d81a3100e) (w 0x2b840fa84990e7a 0x131c3934ae186ae 0x20f46068c198b46 0x3062606c73d0b6e)))) (q (q (q (w 0x30340fd86250692 0x2b8463b831316ce 0xd5c3a385290aca 0x1b9c24c89c7135e) (w 0x1d2439e85b7107a 0xd5e37f81690d9a 0x1bfc4d7c1fd1821 0x2a442c549c78d9a)) (q (w 0x2bca548c73d0b6e 0x1cec4e38a91091e 0x1f9c0fe89e70ad6 0x1d243a086e70976) (w 0x20f439e81690e8a 0x271e1ab86cd0dfe 0x16240c7c49f031d 0x9bc3328aab0b16))) (q (q (w 0x64c561828704d2 0x7f42db86e70d4e 0x2f9a4f3cb8f0846 0x12845c6884b0312) (w 0x12ec21189e70302 0x1d1a4f3c74503fa 0x12ec4e389e712f6 0x20f437383570e8a)) (q (w 0x5a437f873d0b6e 0x1a0a1abc7490d9a 0x20f40b7497b80de 0x1b9c2b4873d0b6e) (w 0x31824e3c7430982 0x279e26086e70ad2 0x10646058c6f0b0d 0x2a4637385151576))))) (q (q (q (q (w 0x290c23f82f9092d 0x310c136801485f3 0x301454886a70336 0x1cf4352873f13ce) (w 0x1b9c0dd84c10e92 0x25ec0f744978866 0x199461f82050c4a 0x125c143826904de)) (q (w 0x6ec260873d0b6e 0x16dc41e88490dce 0x13042b487490e7a 0x3cc0b644978dce) (w 0x9ec332826104ca 0x6ec2b4873f043a 0x316a079c4e90dce 0x64c26f8445091e))) (q (q (w 0xd34272416d88b6 0x1294482426188b2 0x3cc27e85870b12 0x5b435382150a2a) (w 0xa72079c2610dce 0x162c2c484a50a26 0x9a413786651556 0x244c1e883ba920b)) (q (w 0x144c4c085850e76 0xd2c13e8727053a 0x129c2718b670692 0x984373890501e6) (w 0x7e40fb86251092 0x20f424b81f503f6 0x15a43a4873d0b6e 0x271c37387430982)))) (q (q (q (w 0x6ec260801481e7 0xeec12482888777 0x2224135826d03fa 0x1d243a285b70866) (w 0x3cc39f86a50dce 0x1bfc1ab8743138e 0x3ce36681690e7a 0x12642db88e316c5)) (q (w 0x1d042db86e714e6 0x1cec36f866486af 0x118c5b383b71876 0xc4c312832d0696) (w 0x7d40fd8c7716be 0x13142db849906ae 0x216c41343578e82 0x24341ddc50d14a6))) (q (q (w 0xa1c134826f0cca 0x125e3738569098a 0x15a40f48ac91271 0x7a624b81f50dce) (w 0x17fc3a3841b05f1 0x9ac33285c30776 0x7dc0f4826904de 0x15a40dd849703f2)) (q (w 0x13141ab8743084a 0x1b9c352873f0e82 0x7a6265856f0b6e 0x6dc2aa87c70911) (w 0x1c9c0ec87cd104e 0x275c2c542f9917a 0xcb431e851905f2 0x16dc24c880716be))))))) (q (q (q (q (q (q (w 0x115c58e843310aa 0x5b435342f983d2 0xa1c0fa8b87094e 0x1d0c22b8b1d0dce) (w 0x27c463382ee82db 0x1a9c25387dd05ca 0x31a421489d10886 0x5b4134826f0cca)) (q (w 0x10cc22b8b1d05f2 0x16dc41e86e703d2 0x26bc3a2416d8e7a 0x1b3437f80f302da) (w 0x294c53941e982d2 0x209c621826f0cca 0x1cf42db883d0dce 0x2d8c53942f98e82))) (q (q (w 0x1b9c3a082f90942 0x12ec39e85b7107a 0xbe60b6874503fa 0x2ad41abc2bd088d) (w 0x2b34353845d0326 0x1b9c2c3858b0a36 0x64c1ab83ae8777 0x155435385191626)) (q (w 0xd5e4138b1d0a9e 0x117414e8aab11d5 0x19941dd849f06ae 0x16dc373828704de) (w 0x7f462143578e7a 0x7f42db8a788777 0x125c50b8554892f 0x162c1e88acd08ba)))) (q (q (q (w 0x7a417c83570942 0x1cf42db883d0dce 0x3cc0b6874503fa 0x7a636686ff02d2) (w 0x73a17cc1fd1815 0x14346388c5107e2 0xa1c137866514e6 0x7f425d8741084a)) (q (w 0x2b4422243578e8a 0x5b43a281fd0976 0x111422e8aac888b 0x7b40c48ae2888b) (w 0x31a42148445091e 0x10cc1dd826f0cca 0x1d0c0dd82f906ae 0x1d1425d81fd03d2))) (q (q (w 0x1b9c36680f302da 0x1bfc39e85b7107a 0x11345b640f382d2 0x5b66038aac82d3) (w 0x95422e83ab0aa9 0x1cf432380f283d3 0xf442d240f38dfe 0xd5e03c87e885f3)) (q (w 0x26b21ddc2191679 0x9344d5444596ee 0x17fe16380de892f 0x191e33885050ce9) (w 0x1a963f2887b0ee5 0x1b3629685310f15 0x22d236fc0c51631 0x116c5ee473f8486))))) (q (q (q (q (w 0x1f962608a768f9b 0x209e20983890265 0x15e213cc5c704f1 0x2bfa2e3c3d70aba) (w 0x15643bf48498846 0x140c59948558ab6 0x7840ec8b8690f7 0x12fc25a8732916b)) (q (w 0x188c199862e91c7 0x131439748e591ca 0xeba482c4c711d7 0x153c1bc890d8592) (w 0x81c27249138aa2 0x25ee1a484631273 0x1bf24d7c06d0315 0x31c58649c79526))) (q (q (w 0x279e0058bb493af 0x285e28d82570aa1 0x30b2539c50d039d 0x159c3bf4a77893e) (w 0x2ee42d14a918ac6 0x81410387fa9593 0x1e1c24c8780959b 0x18bc24c862c95a3)) (q (w 0x209e41385a295c3 0x1d7a571c5670eb9 0x2b043464b3383fa 0x2dde0fe899e967b) (w 0x1cca107c1fb041d 0x166a5dac4c70976 0x11942724be78666 0x1bf4039861e980b)))) (q (q (q (w 0x1cbc1038c3c9817 0x2ff42628bb5176e 0xa145a04c0d898e 0x30664a9868a9823) (w 0x189a5a1c3d71685 0x1a4a616c63507ae 0xf7c2f047d58faa 0x16dc37f43e387c6)) (q (w 0x15ac4134c358e7a 0x1e448c482781f6 0x30ee49386629233 0x1d6261fcbaf0d11) (w 0x1bc3f44c478abe 0x31a61cf88a898c3 0x20fa493c9270ccd 0x168c636c7e903d6))) (q (q (w 0x10b429e4c6f8ad6 0xd5c3a644318862 0x992638c6eb0e56 0x1fa438041e783ce) (w 0x31e6370867d166a 0x155263dc14d0269 0x5346214c8188ae 0x320e1da89309887)) (q (w 0x104a453c205114d 0x15843aa4c839906 0x2d3a548ca910ea2 0xbc067807d032e) (w 0x32160328128969f 0x41a643c39f0ced 0x2212644c003000a 0x1e22645c79f0846)))))) (q (q (q (q (q (w 0x1bca646c6f3107e 0x1542647c7890abe 0x159439a4c918a32 0x321613e8c849927) (w 0x1e244d2c9a50de5 0x325e05e8124992b 0x2ec06e4c9987d6 0x32760fd8bd89937)) (q (w 0x2a5a623c56b188d 0x22e43c04c9f87a2 0x328622d84e49173 0x2c8a651c5290e69) (w 0x9f45b14b2384a2 0x7ac6214ca58942 0x81c3e64c4398f6 0x81c2328bdc8f9b))) (q (q (w 0x329e10e88f298f7 0x252637c5ab18dd 0x16d44444ca980ba 0x1ffe26087fe9957) (w 0x32b60ab815f0c29 0x1d22657c37901bd 0x17524d9c6cd1366 0x65c0bb4cb1819a)) (q (w 0x9ec59d4cb3884a 0x14c43bb4cb584fa 0x1a223a0c87d0e82 0x38243ec6910a56) (w 0x1f7265bc3a9017a 0x342f84cb98936 0x32a265dc00b000e 0xccc0b44cbd8072)))) (q (q (q (w 0x137c0f084b0997f 0x1e0c1eb87509983 0xa040ef81249987 0x2c4c02f8092998b) (w 0x14442a740d781ae 0x3326262896e998f 0x1982112c44f0449 0x6ec4e4444f8282)) (q (w 0x332e1ec86609393 0x32e2666c4a50fb9 0x15541d48b13117a 0x1b8265cc25508ae) (w 0x7444f34ccf8aca 0x2eca669c1af19a3 0x1dfa66acb3b0ad2 0x335e5e486f50ad2))) (q (q (w 0x15843c14cd98b46 0x1b942b4873099b7 0xa841cf81b899bb 0x1bdc2b487808373) (w 0x5040a5861499bf 0x338e3fd8c3899c3 0x1be2672c55f0de1 0x1df2673c5690ab6)) (q (w 0x185a674c6f30376 0x19ea0aacce102aa 0x1dca670c6e500f2 0x15943474ceb8a5e) (w 0x2066623881899db 0x15ac3424c478b46 0x157c3614cef8cf6 0x157c3c64cf19676))))) (q (q (q (q (w 0x156437a4cf38aca 0xd3a2acccf30df2 0x26404982fd0072 0x33de09e866899eb) (w 0x1c2a67cc52d0e6d 0x1bd267dc65102ba 0x190267ec5630ad6 0x1d5267fc14d028e)) (q (w 0x340667e86e90aca 0x340e0a6815d0c71 0x3416324856b0c7d 0x31c2d183a11905) (w 0x341e13d8b409907 0x338e0068ba319c5 0x3400580070d51 0x1b9442f86629a13))) (q (q (w 0x18fa42fc0c713ae 0x217c31b86451232 0x246603c818a90bf 0x1a024ebc5671439) (w 0xe9c37b4a1d967a 0x2cf61278506874f 0x342e3e781d71539 0x1ce21d3c3a70c7d)) (q (w 0x1d2a686c66307ca 0x1a9a687c6570742 0x56c31c46a78a5a 0x51c309415b8296) (w 0x1c9a0adc15b0c2e 0x14cc3a7472799f2 0x14cc3bd4cf98e76 0xe843264d118e96)))) (q (q (q (w 0x1d5c296873a9a27 0x19cc29686648e77 0x1d1429687869a2b 0x34663d387009a2f) (w 0x339268dc51d075d 0xb9c5444ce599ce 0x1b943d387289a3b 0x34863fd88469a3f)) (q (w 0x20ec4ac8467075d 0x2c3468f4d239782 0x1d4c3d386f29a3f 0x349e2b486f29a4b) (w 0x12645c84d298efa 0x34b64628b9c9a57 0x51c58688eb0b45 0x336c3c648eb818e))) (q (q (w 0xcb4609485590aa 0x339c672878299b7 0x1bbc2b4877299cb 0x1ff614a87fc8ee7) (w 0x1d62293c2950a4d 0x1bda673c6f901f6 0x1872697c6ef0a56 0x4cc037862701f6)) (q (w 0x14ac3bb4d31826e 0x14bc3c54d338a52 0x1cd419a86309a6b 0x1e3c13986729a6f) (w 0xccc68642738dee 0x2982686c413082e 0x34d43bc4a6185ce 0x328c39b4d339a66))))))))) (q (q (q (q (q (q (q (q (w 0x34d629787749947 0x34e6397852f0e69 0x2e92627cc4f0dcd 0x2b225d2c00b000e) (w 0x15ac3944d3b9a66 0x14345014d3d8dca 0x33666998cd89407 0x1a2269fc8910c2d)) (q (w 0x26442c54d4192de 0x246e014891a9a87 0x9ca6a2c5590b45 0x32fc3bd4d478422) (w 0x157c3c4878f0e72 0x35260158198997f 0x352e4b187a70ccd 0x12326a6cc530dcd))) (q (q (w 0xddc0714d4f82e6 0x354e29886829aa3 0x355632883a10e89 0x355e3ba85330e89) (w 0x199633585330cc9 0x356631f83a10dcd 0x356e30e88910de5 0x357631a88910f11)) (q (w 0x2572205c40b1805 0x10041d2495d8ace 0x10062d68908874b 0x17ea484c5691571) (w 0x61428b442d885a 0x17ee2638b768a2f 0x2b9a107c4c7041d 0x5245fa4ab98292)))) (q (q (q (w 0x27262b389c896ef 0x2c325fac5af0a81 0xff4023440f881e 0xa9629882a4808f) (w 0x22da29bc5930a6d 0x15a454748b7897a 0xee61fe83b8951f 0xe921fec0a90ba5)) (q (w 0x12dc20043a58b5e 0x171e2d485c68803 0x17ea203c40713ad 0x81425445d38b6a) (w 0x17ee0a08a268953 0x22da06bc0d501ad 0x16a41dc48b78ac2 0x102620487fe8773))) (q (q (w 0x279a2d4c29916dd 0x14b431941d783ae 0x1a9c5cd46258c4a 0x1bbc15086e48d4f) (w 0x275e2b2861c8fff 0x159431f4a278c62 0x15a431f4b0d8ca6 0x15ac3134b6f8c9e)) (q (w 0xcdc3734b9b8c3a 0x50e0a18614866f 0x50a4b2c9650c71 0x1bba09dc9650276) (w 0x2b428041438886 0x1be442c86f09807 0x340b88b5090b3 0x193a5a8c0070016))))) (q (q (q (q (w 0x1baa327c7430746 0x1cca373c6e7073e 0x1d0e3ca87750986 0x1dea139c2730d21) (w 0x1ce23cac783097a 0x310401e4d5f8986 0x62e038818a807b 0x5543148cf70d0d)) (q (w 0x284e1cf8a1282ab 0x1d2e3b2839f0e95 0x31063ba81ff0c55 0x1e8267bc52b1601) (w 0x2b2400c4d6183fe 0x357e6af877a9593 0x358e377856b0e9d 0x259432c814f0c2d))) (q (q (w 0x12dc3ad413b8276 0x33b433d414f8ebe 0x2cec2b28b3892cb 0x1ddc2b286ee99db) (w 0x1bac2b287609acb 0x35a61e887c29acf 0x1bca69fcd3f0d0d 0x35b63c28d6b8aca)) (q (w 0x1e1c3a2839f0ebd 0x1e2c2b286f69adf 0xe7c62986e69ae3 0x1bda629cd671ae2) (w 0x15a432746e78dce 0x1d7219bc33719be 0x35ce375864f8ad2 0x2e6207ac0f5080d)))) (q (q (q (w 0x92c3eb440782e6 0x1a7c2f8863b1733 0x1a7c125863a9aeb 0x33fc681867c8c77) (w 0x69e0d3819899ff 0x340e3f3879f1a89 0x18fa5fac24b17e9 0x187a6bbc6e102ba)) (q (w 0x356c41f8a87067e 0x357600c8d5d17f6 0x191264ac79f1929 0xf341748a1d11d6) (w 0x1f9c2098ac107a2 0xbb436848eb8a96 0x311c07988eb19ca 0x152c3cf8019192a))) (q (q (w 0x217c50e48eb8fce 0x13c02b80ff0b76 0x6462380f311d6 0x217e3f3854b0f3e) (w 0x662367c3610d9d 0x1ff429382410306 0x2a407e8d0d0ffb 0x13f428084250d9e)) (q (w 0x217c6ba821906c2 0x1e7c00c8c95188e 0x33fc3f3854b1a06 0x1c4467b86e08a97) (w 0x20143bd46cf8e0e 0x1b3c2d18d2f0a56 0x20140a68d40900b 0x2472402c0190d9e)))))) (q (q (q (q (q (w 0x157c37784010ae6 0x15ce03d8b9c8803 0x33940668823197e 0x1ff427e485f8df2) (w 0x1ec0bb821906c2 0x32fc1738a610b76 0x23ae40c8ce50032 0x23aa530c3d11239)) (q (w 0x357420086f910be 0x201400c86cf03fa 0x10062a58d030f3e 0x10042a5c14d10cd) (w 0x10063cf86cf100a 0x1082367c96f0e0d 0x1e7c4d2480581fe 0x10043c487750a56))) (q (q (w 0x217e1cf80f28803 0x159c38044018802 0x26965cc864c91d7 0x1c1c5ccc56b12dd) (w 0xf442e64c958f3e 0x173656084130dfa 0x1f5c1258d0512dd 0x32fe00480d09583)) (q (w 0x33de5cd85730fc1 0x34fc50e85731709 0x1b845cc8700943b 0x625ccc79f0e0e) (w 0x269600c89a51582 0x34f42f3c07b0bcd 0x1f845b6832d0666 0x7f4448894f1736)))) (q (q (q (w 0x2b0642f844d0a56 0x300401c8aab1909 0x58402e8c01812a 0x1cbc19687bd00f6) (w 0x22a433584170666 0x168c29c8b6c9a07 0x217c6814d0d83fa 0x2e644d28ac10e9e)) (q (w 0x269620080190f3e 0x173253eca7d0e19 0xba436845cd90be 0xfc455086629a07) (w 0x1cc417683cd07a2 0xccc68186e50ad2 0x14ac0fe894f16da 0x324c3724d03889a))) (q (q (w 0x6442f8d029927 0x34fe549872e9a07 0x217c53083cd05d2 0x10044d285cd1a06) (w 0x325c14e45cd8f3e 0x30041a383431556 0x1a224d2c05d00f6 0x2694340833302d2)) (q (w 0x53467f8aa90cb2 0x2e64600c1fd02ae 0x5a25ccc1390032 0x14c67a833303ea) (w 0x1744d283cd0dfa 0x19f40a0866107e2 0x643838cff1552 0x4e46008b990272))))) (q (q (q (q (w 0x173600c84010b9a 0x159438486d70e19 0x217c4e3896f0ad2 0x14ac37087bb0e02) (w 0x341c09349a58d3e 0xdc01c8aab190a 0x19413e8122806f 0x3741268251001a)) (q (w 0x50433080b7006e 0x33fc554867d019a 0x1c1c34f89a50272 0xde2e6879f0802) (w 0x269634d856b0d51 0x2dc4e3c16101b9 0x26142b589269733 0x33412081a71732))) (q (q (w 0x2e6c68289a50432 0x1b5c5b749279a02 0x18ee31d8645161a 0x1b442b482e71765) (w 0x1a8c0bd817d02fe 0x90236bc0cd0d36 0x335a4c2c17502e2 0x1092600c4271a3a)) (q (w 0x8641b0850111ce 0x36404d4c859802 0x6640d48993059e 0x90415980b50072) (w 0x248410c836115ba 0x15a42b287310e6a 0x321404086e50c46 0x249c31d86d7130a)))) (q (q (q (w 0x90c125832d0666 0x7f43eb889116da 0x217c00c896f089a 0x3663f1894e816b) (w 0xd841e5885f14c1 0x15ac2b2874f0eee 0x2d437785e301b2 0xdc2e6879f0802)) (q (w 0x25941f889c0816b 0x175432c8d4119de 0xdc05a8157029a 0xde3cf84010b9a) (w 0xcb419985e70df9 0x217c448861f082e 0x1b8436785690e12 0xace56d84fc816b))) (q (q (w 0x217c4b785650e1a 0x2d434f80af0162 0x1c0205ac7070dc2 0x50433080ff192a) (w 0x1e7c05a86e10cfa 0x113e227867c8b9b 0x1eec380463b81fa 0x2d42e6869f0c76)) (q (w 0x1e7c38386e10a56 0x1e7c3f185a2816b 0x99e10882668b9b 0x287231dcac11ac5) (w 0x18b2367c0c51262 0x356c31185690472 0x264c0d380968daf 0xf1c27b8240834f))))))) (q (q (q (q (q (q (w 0x1cc439a83d1091a 0x198c2b485651542 0x1b5c0d383270dca 0x90c19683330d9e) (w 0x11343eb889116da 0x12402b81fd01d2 0x173431d80ff00aa 0x1e7c00c80b5009e)) (q (w 0x21ac14341a7806e 0x3fc0fe81a70d9f 0x6405a85cd0c76 0x69e42f80370f3e) (w 0xdc05a879f01b1 0x90c125892681b3 0x7f442f88910fae 0x24c42ea45cd8032))) (q (q (w 0x18ee07480c50152 0x1b92159c2b31801 0x2bc05882b31876 0x3f44c242b38202) (w 0x90c199863b0566 0x7f422687d716da 0x2c43e18d3e8567 0xacc2f1877314c2)) (q (w 0x3642e6885f0032 0x69e01b80b5034e 0xace67780ff0cb1 0x33bc2ea80fd0cb1) (w 0x55c0a680d90566 0xde01b80b5034e 0xbb41e68d6f1321 0x15ac2b487530efa)))) (q (q (q (w 0x1dd4379879f12de 0x25f43ba40b5806e 0x15a45ce877c81b3 0x21cc39941a78de6) (w 0x13c06c868d034e 0xdc00c80b501d2 0x2f7c15080f2816b 0xb9c399868d00f2)) (q (w 0x1e141b083cf05a2 0x15a42b287530efa 0x17c4379896f0ad6 0xf1c240858a81b3) (w 0x60413f841307a2 0x252c12182410332 0x13f4337851504de 0x1df43c280fd0a02))) (q (q (w 0x15ac2b485650ea6 0x2a4058885f12de 0x2d42f880d9015e 0x1c2c00c879f0802) (w 0x2d601b87750de6 0x1c2c05a814d0d19 0x15843864037806e 0x15ac38040b58e12)) (q (w 0xeec66b40d98dc2 0x159437241a7884a 0x100666587008567 0x17360ab814d0cb1) (w 0x534340444f889e 0xfc41e5463b8dfa 0x1c1c0a686888daf 0x1a7c0a685d4924f))))) (q (q (q (q (w 0x25f60a680d8929f 0x2616379856b0ea5 0x1e1a50ec9910f85 0x22e413247c18f82) (w 0x1b740fe8c4a94c3 0x10de21b81f09583 0xdc3bc87e70f81 0x30062b586f68f83)) (q (w 0x19ca61dc1fd0db9 0x1e3c1e683f11582 0x1bdc66f855f05da 0x2b063878c010eae) (w 0x1cda600cc010ead 0xf3c1e882e70b4a 0x337c6b883610796 0x1e1c56086011802))) (q (q (w 0x102a560c7c1006e 0x1cdc19986dd00f2 0x1a443bc8749173a 0x1b723a4c787009e) (w 0x19cc137870f1112 0x1d5c3a4860101fa 0x1f0437b8cdf0ad6 0xdc38787871582)) (q (w 0x1d260a686908dbb 0xde01b870f0dba 0x1b7638384bd0e11 0x180a02cc0590629) (w 0x6218ac5e3097a 0x17b459f47c19a76 0x181411288309583 0x19ec06580c90b72)))) (q (q (q (w 0x89621886e30d32 0x5be00c8bb902dd 0x646978bf30ddd 0x1c1c63786888863) (w 0x10c400c85a3098a 0x645f9877a8c0b 0x1e645b346058c0a 0x1224134805100b2)) (q (w 0x1cbc07d82eb1886 0x131426387070d12 0xdc30284990b46 0x1f8c0b784310032) (w 0x18163f18ac88863 0x34ac46381d30a2d 0x1ddc60a877a8fc7 0x168c26287070dde))) (q (q (w 0x109c69987e30032 0x1dea3bbc0370c0a 0x642d184c50cee 0x81c0064ac9873e) (w 0xb94189885d040a 0x14542898aab117a 0x9a443585870b16 0x1bbc39780fb1886)) (q (w 0x131c34487070bc6 0x2b2424c85a3098a 0x231c5a2486b8032 0x5dc0b9817f02ea) (w 0x1f9c43580f29593 0x1ddc3028431006e 0xa5c18088fa8863 0x1be2302ca1f0646)))))) (q (q (q (q (q (w 0x263c38847778cee 0x64664874e90d7 0x350a218c431131f 0x8944984b3f8932) (w 0x104c1e983b507aa 0x158c2ae85970082 0x1062b5867b1ac6 0x21e40d481b10481)) (q (w 0x173a0d4c49916be 0x7641208d2b108a 0x33459f81a91326 0x341402089a50432) (w 0x165c2cc80f31906 0x20643f0867b0932 0x6a2020c56b006e 0x102112c2411326))) (q (q (w 0x10c42b58cfd0dce 0x15761348d428083 0x31455c8cf71a3d 0x74c69545cf99de) (w 0x173c4d24b3f918e 0x2cfc5bd8225019a 0x23342c582850486 0x2894682891d07a2)) (q (w 0x6424c87010aba 0x217c01b88190fc2 0x3112020c4310082 0x9d461b44318b06) (w 0xb9c6968a888abb 0x168c26284c70e5e 0x34cc3e08019084e 0x8ac4de45cf8082)))) (q (q (q (w 0xaf416080e2937b 0x2ee417685e2944b 0x2fce00c85a3098a 0x2fca5aacb550df9) (w 0xf2c1e683610fce 0x26422e7c0410b9e 0xe7c368499190be 0x173e4c885ce97e7)) (q (w 0x1f8c66b4c158ab2 0x305421385cf006e 0x26464c883ca982b 0x165c17489dd19b9) (w 0x1dcc1aa80f30da2 0x5f40bd8cd493bb 0x2644079839f13ba 0x173c6728abb034e))) (q (q (w 0x69e2128c150082 0xc8a2e7c9910081 0x157c3ff4991917a 0xbb45f947ff9712) (w 0x173c1b08ac901e6 0x69c60a8041006e 0x173e42a87c0834f 0x1f0638883e50cc1)) (q (w 0x6242ac35916c1 0x21ac369877b098a 0x15644c78d331a8a 0xb9c6a7486b90be) (w 0x178c4b784c30d46 0x22fa4c7c559084e 0x1c3438886610f82 0x22ea3e0c5590dc2))))) (q (q (q (q (w 0x35a42bc48bb84ee 0x197c26188690cc6 0x191a45dc8bb0cd6 0x191e2ac88bb1332) (w 0x1dec2618a1d0e71 0x3f46a287c10c8e 0x109c460898f0162 0x69c2e7886b10be)) (q (w 0x2ee400c45cf9a66 0x15c02785ba8c8f 0x21ae51282b08f83 0x1c32323c64719b1) (w 0x1c2438386e1177a 0x22fe116827e9177 0x109c2e787e30c8d 0x21cc5c245cf806e))) (q (q (w 0x15a434d464781d2 0x191c66e48738c06 0x640b788730f82 0x2c4280416f834e) (w 0x10940b78647815e 0x1ce20b7c1a70b9e 0x338403c88738abe 0x219c09a898f90ce)) (q (w 0x2e744ccc9050b46 0x15424484990fce 0x645648057009e 0x5bc01b81a701d2) (w 0x1ff44cc49dd8b9e 0xf0c0e449998032 0x6a40d58ba313f6 0x26620d4c515044a)))) (q (q (q (w 0x191c27e81a90fce 0x277405780a90162 0x5bc0d380e9006e 0x184a020c0410b9e) (w 0x33ba0b7c15f02ba 0x6a62d181a792fa 0x6a2112c3490bcd 0x64493852b098a)) (q (w 0xba419141a98082 0x29f437043c38692 0x6449384c50a56 0xf0c34045cf8082) (w 0x19ea1e1c29f0542 0x173c0a6868f122a 0x10400c8927098a 0xbb43e883ca8b9f))) (q (q (w 0x15a4388870907e2 0x109450647d18abe 0xf2c1e783f105da 0x1b843e885a2922b) (w 0x5341e1838e8b47 0xd54079839f0b46 0x4e402e8c99122a 0x14ac2278aa919fe)) (q (w 0x334551438f924e 0xe3c4a783610432 0x113c67f80370b9e 0x6a400c8927098a) (w 0x3f44a7438f8082 0x6a4227838f01fe 0xdc414e40418082 0xe3e1a48c1e8353)))))))) (q (q (q (q (q (q (q (w 0x16221e1c2d117bd 0x24aa2d1c94304fe 0x109a2e7c2e712fe 0xb9c4618a89055a) (w 0x7240e047d18006 0x13fa48ac4e30912 0xb2443744ff842a 0x1e764d682e70f3a)) (q (w 0xf324bec7f30cf5 0x133a4ccc2e911ea 0xd6c4a249dd83fa 0x5f42034a1d8536) (w 0x29f600182f2880f 0x1532203c177080d 0x1204191487b90f6 0x2e26179832a96c3))) (q (q (w 0x37c072822f0185 0x238c25c877c977b 0x305641e8d4a97e7 0x307e0a4813f0c29) (w 0x30663428c190d01 0x56c3258bd50d0d 0x18ee31d872a82b7 0x2f563ae814d0e11)) (q (w 0x188a61bc14d0e01 0x57e39586fd02be 0x1a2a61bcc370d09 0x20f45804c4397aa) (w 0x311641e84129603 0x26da642c14d0b49 0xa641fb49b7907a 0x20f45a443f7852e)))) (q (q (q (w 0x325628888169693 0x5bc32581590c51 0x5be61184e282b3 0x325e37e84bf0e11) (w 0x20f4209853b18bd 0x14ee61b874c8827 0x30de10382051a11 0x1c1a400c3051001)) (q (w 0x200264cc6fd0986 0x1c1a664c2ff0392 0x1cc2665c70f0a56 0x13e2471c8e317e6) (w 0x311a5f9c54d0876 0x1d4a623c83d0556 0x1a1a66cc7290666 0x2f1267ac74d06ae))) (q (q (w 0xd5c00c4cf78376 0x3d43344d03907a 0x341e18284dc81eb 0x1c0c334813f0d0d) (w 0x12fc3ae444f889e 0x20f40994d1f8e56 0x1eee41e87ba8267 0x1a32483c297120d)) (q (w 0x62696c6810666 0x1caa00cc83d120a 0x3d63ae874d01ea 0x16ce2d985b70e15) (w 0x33ea3ecc7d90e15 0x2fec0f74cfb8666 0x169c2ba4d3b9616 0x20f409a45758922))))) (q (q (q (q (w 0x1ce45a48634826b 0x8141038b3a8b4f 0x1bac0a6867a9a7f 0x1e8c3144d418dc2) (w 0x105641e84149a87 0x10526a2c0e90269 0x1e409a48e591ca 0x2f2e41e8bca9a97)) (q (w 0x54e32c81530c2d 0x34823a4c7490ec5 0x55c2d24d219746 0x54e60f81529ab7) (w 0x307e39b84bf0f01 0x105a09bc83d026d 0x20f42084417907a 0xe5641e83948823))) (q (q (w 0xe4a1cbc83d072d 0x20f41de4393907a 0xe4641e8390877b 0xc6a18cc83d0631) (w 0x20f418b431b907a 0xc7641e831c862f 0x224248ec83d1239 0x20f44b14891907a)) (q (w 0x293e41e8a4e92c7 0x2bb2202c83d0809 0x20f451f4aed907a 0x1b6641e86d8947f) (w 0x2a82543c83d150d 0x20f43f24aa1907a 0x209e41e88268fcb 0x31ba5bbc83d16ed)))) (q (q (q (w 0x20f46414c6f907a 0x25be41e896e9907 0x102698c83d1a61 0x20f401b4041907a) (w 0x343641e8d0c806f 0x4d2368c83d0da1 0x357609e883d81de 0xe4a6b4c35516e1)) (q (w 0x20344ce4d7586aa 0xd541cb4d798a1a 0x12740e484e29af7 0x35fe16883169afb) (w 0xb3a6c0c0c5026d 0xc626c1c0250036 0x361e1e38d8585a2 0x2f4609987a717a1))) (q (q (w 0x10526c4c06f026d 0x1740924d8b87a2 0x363e2c984169b1b 0x4da6c8c2d30631) (w 0x22245974d9380da 0x365e03d83289b2b 0x17a26ccc1fd0e19 0x366e193889905d2)) (q (w 0x2cba6cec14b026d 0x1d843188d9d00de 0x368603c8b2e9b3f 0xdfc4304da38e6a) (w 0xd1c14e855111b2 0x21863a08d9b0686 0x1d8438687a90de9 0x17a443087550712)))))) (q (q (q (q (q (w 0x367c3a08255169e 0x1a3c36685e50712 0x53438645e98732 0x368a3d4c1370ec2) (w 0x1a3c3d4806d0bd2 0x58454145e98712 0x53437a89630ce2 0x1d8412a80cd0e1a)) (q (w 0x18c40378d9c8f53 0xe242f486db0f52 0xe643b086cd0bca 0x118453245e58d1e) (w 0xc6a2f4c5550aa2 0x2cc12046cd80f2 0x312c33840b38aa2 0x2186611878c8f53))) (q (q (w 0x32fa46cc32d082d 0x53434749638006 0x2a0e386876114cb 0x1d842c988d909c9) (w 0xc2c0964c239506 0xebc14e80d5061a 0x1b41928734861b 0x12040c481f117de)) (q (w 0xaf45728443088e 0x19c443a87dd061a 0x8cc28e82350db2 0x2c746128c810f1a) (w 0x8141038b39049e 0x167422b8c2303ea 0x1d0436d870d0ec2 0x1a3c3a385e51366)))) (q (q (q (w 0xdac05185d68467 0xc363ed87348147 0xe420cec19d03d9 0x1dc03a80a3061a) (w 0x1db4099813700da 0x31420786b90e42 0xce419e8c450db6 0x1a3c2f28593082e)) (q (w 0x1e1446c87611506 0x164c3a385e50466 0x18c2051ca830ec2 0x2a0c34780a31b12) (w 0x2f72051c6db018a 0x7d43a089b308ae 0x1c3436d81fb0c62 0xc366c787608467))) (q (q (w 0xce60fa89570e81 0xda459c85df194d 0x129c252829d08b6 0x1e34271826109ca) (w 0xce4699878b0aba 0x1ae4390876d188a 0xcb436d870d0b26 0x1cd419783311a6e)) (q (w 0xce60fa8761061a 0x170c1f187f304f1 0xa1c111856f0ec2 0x1b6c38685930512) (w 0x88e3b687210d72 0x194c3c58b13142d 0x66c12382491672 0x72c0f742478e1a))))) (q (q (q (q (w 0xa2414382470446 0x1e4386859d0b26 0x129c252877f0db6 0x10c2e041cb8932) (w 0x7c40f780a1002e 0xf7403c840f026a 0x1c843b681cb0f1a 0xcc436d859d0d72)) (q (w 0xce43b0830d0e6a 0x1c3441f86f4802f 0xa1c134858b0f1a 0x5c1e8870d0b26) (w 0x1d842c98c450672 0x12942148bf6802f 0x1bd441f878d0932 0x1f746128c8106f6))) (q (q (w 0x1c342c982890486 0x5c186832d1366 0x5c11987410d1e 0x17943a340178d1e) (w 0x139200bc0170087 0x94456c41cb88c2 0x205a111c19308b6 0x7744ab42338a32)) (q (w 0x343420b42478fba 0x133c0cd842c84f3 0x162c28d848f1672 0x16742c986b90b12) (w 0x1e2c21986db1b32 0x67c46f84ce8673 0x1dfc0dd801503da 0x1ae43b683391656)))) (q (q (q (w 0x1b6c6cc859d0b26 0xc3419e86f50866 0x9a400b87850ec2 0x1e34135826d10da) (w 0xf4438686f504e2 0x560ce8014833f 0x1d842c9819f1889 0x1e1438685931112)) (q (w 0x26ca00bc6db002e 0x1d0402180170a6a 0x5e3b0870d14ca 0x2f6a021c32d0821) (w 0x131c5ed419d8976 0x22e045812c833f 0x32a20f6c4b917b5 0x36c04e430d80f6))) (q (q (w 0x67206dc067024a 0x2da468043398b6a 0xf0e1e183c687c7 0x105a216c07917bd) (w 0x2f6a2aec3330b6a 0x10ec19145d79522 0xaf449545e58f2e 0x12ec6b046538586)) (q (w 0x1c8619683168d73 0xc723a3c0410e1d 0xcb4543476d85a2 0x1f6e6c583cc8f17) (w 0xeda2b1c56317b5 0x154246fc34d0696 0x77c04e4a65908a 0x85c3284a9183b2))))))) (q (q (q (q (q (q (w 0x2b666a58b2e842f 0xf1a5efc2d30779 0x16dc5e64bef9afe 0x2f643434c239682) (w 0x19f2653c6290eba 0x16dc30f870917b2 0x2fac6114ca9994e 0x118465fc4a70a9a)) (q (w 0x1c0a686c2ab1606 0x16ce2d9875f0b6a 0x153269bc59f0411 0x136e26d88bd0a32) (w 0x7160e880590389 0x71410684db0555 0x74c4f341c590ae 0x136e2a8822d125e))) (q (q (w 0x16dc3b0865d0cd1 0x198432e870c9ac3 0x74c5b1881b1ac2 0x70c1e882ab094e) (w 0x207c61a83451556 0x197642b85b30556 0x35fe3ad85b70e0d 0x70c25381d30b1d)) (q (w 0x16cc45e85190cba 0x26d232ec8570556 0x164252846105e6 0x363e4ab84e309ca) (w 0x36662a8822d13cd 0x71432e8d8f0b65 0x36620e2c8570556 0x19764018587125e)))) (q (q (q (w 0x22f414e87dd1401 0x146432e4d8f9606 0x16cc24c88571b1e 0x1c220e2c1c50556) (w 0x198232ec75d0b6e 0x190451cc67d1472 0x2e9c49182551ac2 0x30d42c283d11556)) (q (w 0x146440d8425103e 0xd0414e82330556 0x26c442b83450556 0xd141a0829d0a32) (w 0x2e9a6b0c2ab10ae 0x23342138373155e 0x14641198d61118e 0xaac1a28341053a))) (q (q (w 0x27125d3c1c510ae 0x118452b49c588c6 0x138c4ab84e5094a 0x8b46114a5798ee) (w 0x3666155859f1ac3 0x2f1e52b84d7178d 0x36645e38cbf09b9 0x215c5d389c50556)) (q (w 0x2c0c2308696978f 0x106c2db87608d2f 0x16542c884791176 0x206c32e81bb1afe) (w 0x135e26b855488f3 0x162c46b859f1845 0xbcc17f88bb8556 0x109c2318a55118e))))) (q (q (q (q (w 0x2c0c3ee84dd136a 0x295c5e3883b09ae 0x71442b82ab174e 0x250c6b041c58b66) (w 0xfa42c4892f0aa2 0x20aa26bc2ab0a32 0x27142aa46978d2e 0xa742308d0d174f)) (q (w 0x1a5c6bc8acb05b6 0x16cc26b82ab117a 0x2fac12b855689af 0x1d842db870c8aaf) (w 0x32fe6c188da978f 0x71642b84d70389 0x2f1c2e58a751afd 0x16542c88c510852))) (q (q (w 0xaac16484dd091e 0x24ac32e82d10b66 0x71442b82bd0586 0x15f4450854e89af) (w 0x1374253888109ae 0xaac2d982c30592 0x366226bc1c510ae 0x153c440c857138a)) (q (w 0x137442b84d70afe 0xb0c15585b30592 0x16cc4c882d7038a 0x7141558299057a) (w 0x204c499881489af 0x215c5898c351552 0xa741b88a5f01d2 0xb6c15584d7038a)))) (q (q (q (w 0xdc44d4836494eb 0x71441588d31386 0x16cc53a82ab09ae 0x22846124a7590ae) (w 0x91c252829d06f6 0x29d44da8a570fba 0xaac0e284d710ae 0x22d41148ce29a1b)) (q (w 0x10a40d28c5109fa 0x309422b8443088e 0x35865578c24834b 0xa7c6b08995178d) (w 0x207c61a8399034a 0xd04229879714ea 0x22f41b8837b0556 0x129c48841a5838a))) (q (q (w 0x308a6c1c1c50556 0x153c23184d511ae 0x94c6114d998556 0x360c6cc8589045a) (w 0x343445e837b0f2e 0x16cc42b82ab038a 0x118c69b858e9a1b 0x129452b84dd0a8a)) (q (w 0x29d40e282ab0682 0xaac26c858494af 0xdec53a82f314aa 0x135c4f28a57053a) (w 0x11e269bc1c51a1a 0x34dc26f848f09f2 0x9ec13e800b08c6 0x13421282ab0256)))))) (q (q (q (w 0x29d417980030f82 0xa741be837106f6 0x343426b89e514ae 0x2c4c3208a39038a) (w 0x1c0437f85b314ae 0x71468689e514ea 0x11e642b847309ae 0xaac16e84530b65)) (q (w 0xbca51ccd0d038a 0x2cba52aca550d2a 0x11e651c870908f2 0x106c23b848f1221) (w 0xdec1b884f9178e 0xaac2ca85910f8e 0x7146868d7f05a2 0x16dc51c875d084a))) (w 0x279451c8a5508f2 0x71415588570b66 0x11de6868a7509ae 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(10,18278953995427402691493735433433858082),(11,16241320050),(12,15436726383),(19,116009685147786),(27,9150666050923337351265),(30,8892123369431062618246),(31,109412682498185),(32,9150620962150102802529),(33,941322697374924888),(35,4243188036150737166358),(37,133606435250206),(44,114363102224523),(69,544756790596415182150296567953),(81,133051041374322),(82,8117414157133615882380),(85,98416425255046),(89,9187451442237694853270),(90,133056611442752),(96,544757697290793403921059741836),(107,616559730283776518244101374091),(108,14630740032),(109,36558171682014199202284711022618157201),(117,123615100178952994481725446),(118,851249056633938012),(121,86),(122,70730204155699235673309243),(129,14631010459),(130,119860391796882),(133,16644776141),(153,17594266632214),(154,17594266632206),(155,17594266599438),(157,85772108693537),(161,1044959371652284474),(167,131956831281248),(169,85771571175457),(170,10470162465),(172,83572547919905),(173,10201727009),(175,113259361976353),(180,38690090848697359412887599),(181,2170465435547780508135207559380998),(182,76473450484245341574242449),(183,72846488431801645016768544),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(188,14905419600110310195234),(189,92918531571846),(190,95117554827398),(191,99515601338502),(195,194621209362531),(197,3210089270790290874385),(198,9335151499467107565724),(199,76473598089726430331855014),(202,936862535436583047),(204,126455112851590),(206,576527830432489519),(207,576527830432210991),(208,7301984406539018407394448899768392),(210,75264524642100620909740161),(211,119855022612513),(212,119311173255368),(220,36574359938868021761269782),(222,455616342022563348727372857480),(224,11544125578),(225,15704883371),(226,118761148514433),(227,15704875146),(228,129206173704365),(229,1121528812326690992),(230,60482389129095748591603422651593867307),(231,1099011914909565140),(235,130304208887976),(243,36874451373274354178801679),(244,136904701452441),(246,576527830432489551),(262,16107577488),(263,355820107844632593),(265,4612167936026263920666),(267,594257162281383478005366186015),(269,133052988022930),(271,1121529913046425813),(272,9298280541962477576307),(273,8892371071810292359313),(274,1085496716705276043),(281,9335174030110903435477),(284,1058466322915647630),(291,1121528813870252205),(304,1085494517279621265),(307,806211407468380186),(313,1135043456009175090),(314,563016478237302816),(316,21270122686145945190439363693699784736),(321,851250702679736368),(329,136905574113449),(330,1103511116020621519),(338,62871780089971773629202519),(341,2064513),(343,12148105354),(345,113257952993358),(362,1044962120431968425),(363,9335137988668561154249),(364,12175328519691929477130),(370,132506990485703),(375,9335151509361906786461),(376,8634062630277010899082),(378,136904768684185),(380,995357646566055968),(390,62871780292669494613074056),(393,132506990485680),(394,8634112134683976319087),(395,495439944778072134),(396,495439944778072078),(397,495439944778039310),(398,495439394686681102),(411,1117021360649887833),(412,549504033309073455),(427,3357663238224448061471),(450,8855486620551492485288),(455,1085487920612253835),(456,396364601467912214),(457,531473140380483606),(458,531473140380385302),(459,531472590289027094),(466,544988886527975456),(467,1116976276981882938),(475,9335174027361318961352),(476,73446855664506345412321311),(477,133605831172243),(478,549489187821797402),(481,544759813722319172255359426574),(493,1117024664621293736),(494,123315045737123898500644930),(496,122408351372412926619615298),(497,8929282598544671334523),(499,2515266406971510306941989988876316),(503,121510733349021),(507,138553297944777),(510,85222285762590),(511,136355079987412),(512,981870487184056384),(513,4501537039220809932831),(514,5050916748228279694518374927654944),(515,9298240006262598221958),(516,4722897966455654309919),(517,463918595744325646),(518,4353827965996922167366),(519,355810211233259542),(520,576514084792107088),(521,21270183535853053596022753182343233567),(522,576514084792041504),(523,576514084523606048),(526,13282155690358707970088),(527,130306356682952),(528,986399382491603098),(530,15705358563),(531,16242229475),(532,16242262243),(533,136355885244595),(534,4058639521273291857951),(536,9335137990317962666160),(539,35969601890166022993207310),(543,130307833077937),(546,4665491537688714174054041782149218),(551,1277985),(553,1139543212648243404),(554,13282196230454150496295),(571,126457729908865),(574,37783101309053013278023727),(577,136349643120727),(586,1085494518957547718),(587,7969808679346547925128),(596,1121528812594897041),(600,9298244509318241452204),(612,76473745650166570851860680),(614,1089992070801252557),(619,113812943536257),(621,1121530462130905259),(630,1085494517682217095),(631,1139547611365736648),(639,1094498968560877749),(643,1139547609419415733),(644,127558852591785),(645,1058470171206344843),(651,9335169527061702738093),(655,1139545409590984885),(656,9150688575525389566132),(658,9298280542513306992820),(659,76171477324293313964662964),(667,37783396511001936975593504),(669,14630469665),(677,1134974732572565537),(683,9187523502580310417537),(684,16913416315),(686,4169401058206027358240),(689,576525631207882843),(694,123315008947227889232461882),(697,1058472370161983627),(698,4612235521361185693788),(704,927825092632322126),(717,553996086386753568),(719,1139543210836074669),(720,1139544860976062652),(721,1139544860908748956),(722,508960090381475872),(723,623984044792780634108541501472),(724,117112015798416),(728,72846488431799445993488416),(729,1966209),(732,14351864145614343323654),(733,1035941727305842822),(734,14315123789751604543522),(735,14942159955973048975366),(736,15089733908562725388294),(737,15089887040847405711394),(738,14499591230488700059682),(739,563013731606028348),(740,14499591248083033849922),(741,1121523315976560841),(742,85768417058849),(743,8670956116774760267930),(744,562985691509096496),(745,4169450602749730758703),(746,80273610948638),(747,8929278093843586007150),(748,1139547061341741273),(749,14647165200672710262850),(750,1058466323519676623),(751,14942313105852063088706),(752,15052993570294320398402),(753,1035908187906162790),(754,70428452410752829251772618),(755,1058460275534078091),(756,9187564034978970435768),(758,262466865186225991416331452422),(759,1121523315305160857),(760,1080944184179867760),(761,8043591158639566749789),(765,436899193714614286),(767,65289705903524282327285908),(768,1116972981198831736),(769,1053922586415644778),(770,614091105900292572028834799814),(771,1085496717980852429),(772,8892375600151817486536),(773,914292853273387022),(774,3948017612972643278879),(775,648584874378977360),(776,508942495175229478),(780,1090000867430719627),(786,136349106495504),(797,13825064993),(798,9335174031760506552529),(803,133605830647955),(807,128651115626555),(809,1058466323519627465),(813,436892596644823057),(814,15704531050),(818,126454307151900),(827,563003285842886688),(828,129208119345182),(842,76473745654662473696542925),(843,76473745654663023586640079),(845,80273610948666),(847,80273610948672),(849,927821796849270862),(850,131957100691567),(851,1116991675178483831),(852,981864992377716826),(853,80273610948704),(855,4538173794148566745102),(857,76473745654663023385247945),(859,1117024654352400416),(860,508932599234945041),(861,1139544312226742453),(863,9335169527061703000269),(865,1135006073687965820),(866,70730278001255868154872008),(870,4058644027621698297887),(871,69518990588509006684618784),(872,66196141802131443843530784),(873,4612122917624928018464),(874,71335294236765365886902286),(875,1139531116342124698),(876,563003285641371677),(878,128658296397888),(879,680106771759169623),(883,16643727418),(912,941312800562167878),(915,136353267245134),(925,136354072551514),(927,833263246433067040),(928,16242229367),(929,131956832059503),(931,9150620962150102605888),(932,136347495440417),(933,138546787590233),(950,914291202797912078),(953,128658296496230),(955,9297595912347154071584),(965,941318849084194848),(968,9664602161),(969,508960089509019718),(970,1135035764393869423),(971,14832836817),(972,113813011112078),(973,103915862712458),(974,623996742093014357411377053903),(975,16108011631),(976,4058499894839557218321),(977,4722659247634904252433),(978,1117019159009239136),(979,409860003831472150),(980,73145767984299750646571056),(981,9150566911255912128534),(982,94017909022854),(983,1058459725644046478),(984,52782665293851),(985,1094503917638443206),(986,8707921672962785788108),(987,977334450822586399),(988,1035947767907999771),(989,576525630872182843),(990,8855473062466563088465),(991,1080943081916342302),(992,1035941724151701638),(993,1058466873409683663),(994,9150666051479267770566),(995,119311240405195),(996,977397681265098894),(997,116562259992721),(998,1085494517682217105),(999,1094503917571096746),(1000,8929282597998270988423),(1001,74055672631994579234283722),(1002,1135026959375114270),(1003,508942495779250208),(1004,1080949679992578107),(1005,66196141802131443843465248),(1006,1121528814205984976),(1007,954876934013632657),(1008,15705260155),(1009,9335169527061703123170),(1010,576523981403381807),(1011,16644882551),(1012,409860003831472142),(1013,3579078213603831308302),(1014,563012083009585200),(1015,990912328101912715),(1016,129200737411102),(1017,481917598943272974),(1018,4058765607767663427598),(1019,9664208929),(1020,1139547611097038878),(1021,98968060395688),(1022,41875712511468207738962431517922607238),(1023,9298194954321861992519),(1024,132505983885488),(1025,139104596893867),(1026,986399382491603083),(1027,1139543212648366288),(1028,1139543212648120490),(1029,1139547611231568050),(1030,1121530463808848073),(1031,80273610948694),(1032,6235720156976914792584),(1033,1056798),(1034,10201604120),(1035,1121530463808970968),(1036,16913219707),(1037,1056826),(1038,4612122903329330552849),(1039,14630789210),(1040,707150362641645626),(1041,1134987379708313724),(1042,1139531116141191322),(1043,2596420805395902334365444822269983),(1044,138555109113975),(1045,139103053766856),(1046,16643973216),(1047,563016481593065532),(1048,14315123807345938333762),(1049,16643973178),(1050,16643973150),(1051,131955220668446),(1052,8892371093803075444872),(1053,1139547611231617208),(1054,265729972281516046),(1055,562985691509030944),(1056,136355683164224),(1057,16241320000),(1058,139104060121269),(1059,1139547611231699122),(1060,1094503917571121322),(1061,1094504467595583658),(1062,4722803382616874156064),(1063,9298280537558256320614),(1064,1139547611231748312),(1065,4722803382617142657056),(1066,37783433386478436409335834),(1067,2031745),(1068,9298212917591000186938),(1069,1139544862318100653),(1070,936862535235272838),(1071,8120967257),(1072,76171255657053123999391776),(1073,126457662529566),(1074,4538335941879778517017),(1075,16912441374),(1076,1134992872366907451),(1077,69520577260728968090386566),(1078,1089956879381569597),(1079,9298244509318241714379),(1080,13825335360),(1081,1135020364050055227),(1082,132505379938449),(1083,132505111175335),(1084,9150670557827942449320),(1085,616564265231213482264228274236),(1086,136354877857822),(1087,126454307012635),(1088,1085481872090669185),(1089,8855414550312466382990),(1090,16108044399),(1091,9335146996416430424203),(1092,4722875425365692899360),(1093,128650310320175),(1094,15704383584),(1095,138553096110173),(1096,508960090112655377),(1097,129206173802669),(1098,8634058125027780444298),(1099,131955691233424),(1100,1040445877024571527),(1101,562985691307573277),(1102,4612217505312334897199),(1103,123615100291544634567647238),(1104,101716705247376),(1105,117269494144196338226946082),(1106,9187568547372878684306),(1107,72845455256526777952116878),(1108,436899197540114461),(1109,936862532081139847),(1110,7711315545692685828144),(1111,1135028616293875868),(1112,626472924403067052012930293960),(1113,851250702679736352),(1114,1121528813870096557),(1115,517972787932512298),(1116,136355146301483),(1117,8892393614000302391425),(1118,132505379938511),(1119,103916265373852),(1120,129207784136843),(1121,1058466322848465038),(1122,129207784038539),(1123,1139543212648317098),(1124,4722659249284775673885),(1125,38689795687284129957158959),(1126,1139544862318485724),(1127,644075223075119146),(1128,8744333213820420489264),(1129,1139531116342493384),(1130,4390761989290101833751),(1131,139104060407989),(1132,941322697374892064),(1133,1085481323139809415),(1134,1035948324778795213),(1135,76473745654671269923790993),(1136,1085497268072218825),(1137,131957100494959),(1138,72543149884024840413478944),(1139,1058466323049865370),(1140,8596759265629327523896),(1141,119855022694464),(1142,131951059542065),(1143,1080943079768596527),(1144,1040445877025054862),(1145,122105197422654854925770786),(1146,114363102093451),(1147,702630265642000443),(1148,121510599164104),(1149,9150670557827942711496),(1150,139102785249468),(1151,103915929870492),(1152,119311240364231),(1153,120410617782426),(1154,126457662529583),(1155,121510666248348),(1156,481918149437308975),(1157,9187577558973267247304),(1158,128107668996248),(1159,1139544311152943261),(1161,1121530462466408600),(1162,8892393622246639878282),(1163,9335110968169972957372),(1164,3210089279036695240729),(1165,119310837670039),(1166,436899747295928352),(1167,932353984919879819),(1168,1139539913039519898),(1169,133605831188693),(1170,1094498968963555482),(1171,126450683093025),(1172,553978492321464352),(1173,1058466322915647686),(1174,4538335941879778246681),(1175,136905573990569),(1176,553960348433203222),(1177,391830761847865369),(1178,124807925784691),(1179,562985691509047322),(1180,1085495067505139857),(1181,73450951463264434129682638),(1182,133605831123122),(1183,127007620407462),(1184,1099011915513651410),(1185,139104597278893),(1186,8634067138824709456076),(1187,1139547610761887925),(1188,4612194984015730270287),(1189,544971293066723360),(1190,9298244509318241820880),(1191,657601420891791393),(1192,9039481123398356893784),(1193,576525630670856271),(1194,563012083009732682),(1195,1121528813870252208),(1196,133605831155925),(1197,53199119357155448965939336),(1198,481939042305957930),(1199,8892375597952793968813),(1200,4722929486155488100384),(1201,10201784459),(1202,16241352734),(1203,436866758121570326),(1204,936862535235461264),(1205,4169432588351288246319),(1206,38690090871215907842564121),(1207,576527830633791591),(1208,1139544311555858642),(1209,1139539913509396685),(1210,1139539913509298381),(1211,1139543212648112304),(1212,508966138500882511),(1213,1121528812259319953),(1214,481911551562072078),(1215,986403230916870298),(1216,1139544312226996437),(1217,436896994691334169),(1218,131956026073200),(1219,1139547611231781084),(1220,129206643695786),(1221,132506655146153),(1222,833228057832972320),(1223,1135020364049801231),(1224,1085484072322023622),(1225,126455716831366),(1226,517963990832963654),(1227,4169428084752130891850),(1228,990912328505090187),(1229,1121529913046376658),(1230,76473745663681218024734920),(1231,38689795687284131098124336),(1232,698105773145972761),(1233,4611978784841914384401),(1234,981864992377716859),(1235,544997684231815238),(1236,76473745663681217957617864),(1237,65288783476248604570755208),(1238,1035947225267167434),(1239,644062577617526809),(1240,9187577559523492823249),(1241,16644980855),(1242,1035942277397692616),(1243,576529479699906651),(1244,1094503917571219669),(1245,119861331779730),(1246,139102986346675),(1247,9335174030111171870889),(1248,1094495670428213395),(1249,120960977551507),(1250,1121528812326559913),(1251,55616380669045303128760456),(1252,3948013091778883608607),(1253,114363102478471),(1254,121510196502728),(1255,127008761127081),(1256,136904701657257),(1257,119861331779735),(1258,1058460275534569670),(1259,79173092532240),(1260,75263159357832243644145800),(1261,4722875449008146145360),(1262,38689795687284131567771695),(1263,4501442453732627988506),(1264,76171514199766512648708300),(1265,614088687900872197106937569428),(1266,121510599155912),(1267,98967590625448),(1268,127558852665479),(1269,8966176093294126809288),(1270,136905573990579),(1271,1121523315976634537),(1272,1044962122311254216),(1273,1099011915513651385),(1274,136905506963637),(1275,127008761307271),(1276,689133765377704022),(1277,139102986313901),(1278,936862535235461255),(1279,1121515618455584953),(1280,1058472370229600461),(1281,76473745663680668939780263),(1282,35667554925223303713710150),(1283,136905506832565),(1284,4243215057748501389391),(1285,133604756594787),(1286,9298276039463033012434),(1287,76171292834334579537576138),(1288,9335174029561080512725),(1289,4464634545523806445655),(1290,8966176092743431471308),(1291,1139547609419391129),(1292,1117024664621359272),(1293,1121530461929537689),(1294,8966171583096624423118),(1295,8634058125577939419334),(1296,136904768684201),(1297,9298244509318241714380),(1298,7416487435122425118868),(1299,133050571644944),(1300,9335151511563212128460),(1301,1040448076048335047),(1302,9187573055923462799573),(1303,127004801384586),(1304,76473081472792229632860314),(1305,562999986703556637),(1306,7674777890846378377350),(1307,8671005662968268054728),(1309,391848903789723673),(1310,76171514199766513923891408),(1311,616566985867583820107105140768),(1312,111610900471954),(1313,486447590205251631),(1314,932356186828841099),(1315,76473450461721297466007696),(1316,76473265944686529046052896),(1317,36876591452328371157786706),(1318,14564303000),(1319,576527280475324507),(1320,1094503917571219657),(1321,9335174031207529119901),(1324,1121528814071783651),(1325,1139531666299707580),(1326,9298240006267967611082),(1327,1139531116342476954),(1328,74962034441838634165821466),(1329,76171477315286115515269330),(1330,9335174031760506421429),(1331,9039454100151123853394),(1332,1085481323207401670),(1333,36876296263881447094837295),(1334,76473450479738995181469900),(1335,941365585442832528),(1336,9187573055923731357912),(1337,9335174031210079535316),(1339,1139539912234213546),(1340,833236304170188832),(1341,4722659249284238778385),(1342,1053962173263995015),(1343,4612230989720387518496),(1344,9187564043226314383566),(1345,16241279009),(1346,7489927593560938135594),(1347,544988887132012576),(1348,129207784521866),(1349,1040450824424702118),(1350,120960977551387),(1351,544759810032956857159256596522),(1352,7674696810111240904840),(1353,508960090113040416),(1354,75264635363109004216041640),(1355,1139543212648267957),(1356,9335169527061367455956),(1357,1139543212648243401),(1358,1094504467595583690),(1359,1062978719844114637),(1360,436899747295928349),(1361,63475173277808086433841299),(1362,986402131404865678),(1363,1058470171944542378),(1364,1179681),(1365,139103053611165),(1366,1139540461520126109),(1367,134156727763129),(1368,9335137998564367138989),(1369,8744806100027833172016),(1370,136904701575337),(1371,8855432564711244300430),(1372,4722659249833927499793),(1373,139104530219189),(1374,1085496717980950733),(1375,65288783458239153595138196),(1376,1360489751955675714276866335415876081542053894),(1377,127008761258150),(1378,127008760782983),(1379,4169459592354651783182),(1380,74962367019223544285446278),(1381,1089992070801293514),(1382,1085466478256726161),(1383,1121530463271854264),(1384,9335169524304802873450),(1385,12684976266),(1386,133055739748498),(1387,1085495067303846033),(1388,43432857034778),(1389,1103448436743397464),(1390,9335146996416699236506),(1391,1121528813870399654),(1392,9335119933581074186256),(1393,128651115626587),(1394,9298244509318174605513),(1395,4722659249833927507985),(1396,70730278001249820706291850),(1397,73148646153823889913397452),(1398,563003285104230429),(1399,136905372663977),(1400,1053963823470960778),(1401,4464621031976145002543),(1402,128108541304966),(1403,126458401448070),(1404,1139544862318362829),(1405,1121528814205796553),(1406,76171514204273961841918163),(1407,129207784546474),(1408,563014832191553595),(1409,1121528814205788361),(1410,1121528814004502732),(1411,11544125595),(1412,1058470171004977307),(1413,113259361722383),(1414,133051108515864),(1415,508942495175229454),(1416,1044962122311344334),(1417,136903761952921),(1418,3579060181061500878873),(1419,76171514204273961841959128),(1420,517963990832963606),(1421,1121528813870399704),(1422,139104932921525),(1423,113260167282715),(1424,4353868498392762802201),(1425,7969754636150751019153),(1426,9335174031210750632136),(1427,136905573990581),(1428,1139540462862180509),(1429,1139539913106366621),(1430,131951865233435),(1431,46),(1432,7674638245172531699743),(1433,1080916691489529903),(1434,113253993013263),(1435,136905506881717),(1436,1089970077414260850),(1437,98967590600762),(1438,139104932790453),(1439,1139543212648317117),(1440,98967590600768),(1441,4722929486155488034848),(1442,9298276039463032750258),(1443,10470252679),(1444,4722803382616336891921),(1445,9298244509318174679241),(1446,130306826453197),(1447,1040445323644903559),(1448,8523413688831377244328),(1449,1094503917571063974),(1450,126457662201920),(1451,1094503917638443174),(1452,121510666330258),(1453,1139539913509019818),(1454,1139547609419653289),(1455,1139543212648366256),(1456,8744815161659289624774),(1457,1139547611231781052),(1458,1044962118284271751),(1459,1139540462124204220),(1460,1058466873409249419),(1461,1058466322848104590),(1462,4722875446807511826479),(1463,128653062004760),(1464,531473140380483654),(1465,932325396946477086),(1466,61357486846451205206925359),(1467,292759816382890001),(1468,1085466478122246174),(1469,134705611301043),(1470,65289410570967669760229521),(1471,4353895520541424107599),(1472,1139544862318485692),(1473,1094498967956816050),(1474,15704481822),(1475,1121528814205984944),(1476,70730204160229230425260170),(1477,515045623493308057539496787994),(1478,9150666051479267508390),(1479,1139544312159985845),(1480,129758144512172),(1481,995364245246730300),(1482,1121523863249158325),(1483,4501523517975896342554),(1484,55616380669045303061651592),(1485,119856432111632),(1486,1058472370161959051),(1487,7342335619424651501590),(1488,9298244509318241714317),(1489,124806650757288),(1490,98967590600871),(1491,9187564043775399035049),(1492,136903225057464),(1493,7674777890850203615367),(1494,8744333213820420685872),(1495,127001244287006),(1496,136904432885932),(1497,1053941280395296874),(1498,131955220668463),(1499,927840490828922958),(1500,128658296397871),(1501,981870484633411611),(1502,534854175943384603354314457224),(1503,4058499894839288782865),(1504,1139547611231748280),(1505,981897975645864011),(1506,481918149437243418),(1507,16241401970),(1508,15704481907),(1509,549505682912428129),(1510,98967590600800),(1511,85768014356507),(1512,702611571796598806),(1513,10201022487),(1514,128649974259743),(1515,1035926881885814886),(1516,3947868970543292342289),(1517,70376932425838),(1518,1085495067438088337),(1519,4501487489178541875226),(1520,4612194984015327404091),(1521,6973445782741283438639),(1522,4464621008332886630425),(1523,4538408002222662737952),(1524,8892393620597305114769),(1525,16443154561),(1526,927794302950825999),(1527,66499000698525289649135686),(1528,5111707026057354508643886771110033),(1529,75264635376620353927921863),(1530,36574359997414816984080409),(1531,9187519004480322003148),(1532,1139544860841705629),(1533,131951059410991),(1534,128656685785135),(1535,4612194984015730008111),(1536,136354072584312),(1537,1094498966211584147),(1538,1085481872895901865),(1539,1085497268072161425),(1540,65289410679054060817121425),(1541,927820692370874383),(1542,76472158959926164293804079),(1543,644064778452729887),(1544,54408008319294779116945440),(1545,1040445877024596103),(1546,8043483010116975058966),(1547,1058466873409659027),(1548,8634058124473125486622),(1549,1085484072322023559),(1550,1058466322915647623),(1551,1117021364273741935),(1552,117570471193471488694116358),(1553,98967590600833),(1554,1121530463808970936),(1555,562985691509096480),(1556,5111783787106199810167835981381839),(1557,94018714427538),(1558,9298140877039728304144),(1559,1085496716705767594),(1560,576529479699906619),(1561,1085496717511073962),(1562,1056854),(1563,8892312527214696603738),(1564,1094498968896159890),(1565,1116958685869383729),(1566,9335137998015349260457),(1567,62679277158430),(1568,8855473062466562695215),(1569,15704342561),(1570,576514084792107040),(1571,138553095798894),(1572,508942495779258400),(1573,436884901942657053),(1574,66498926925102680015872140),(1575,15704481878),(1576,1139547611231649980),(1577,136355683197017),(1578,4612194960923368480800),(1579,833234654902837280),(1580,9039990091185789468845),(1581,1022376496222134319),(1582,1085489020795486384),(1583,436884902009831455),(1584,3357573159633824243729),(1585,1139544311555907797),(1586,1139543212782420168),(1587,9335174032310597722319),(1588,4464548965035184496669),(1589,1085497268072161446),(1590,309518560870439562514044026911),(1591,309520676490623888115099762719),(1592,8043708210440315338783),(1593,122406174417886809864421391),(1594,1139544311153205436),(1595,1139543212648169648),(1596,981897972759781408),(1597,1085481323140030609),(1598,8670987648569691422859),(1599,129207784661199),(1600,1121528813870317752),(1601,2596440616365724281638123309621273),(1602,4169401060405050613791),(1603,4612231007314721300512),(1604,14631002247),(1605,133606770761839),(1606,9298239938637196558368),(1607,138554572234864),(1608,1139547609419653304),(1609,133054732394574),(1610,9187573055923462799541),(1611,128656685785152),(1612,126457662529600),(1613,55617266144289887205113992),(1614,3947895998188370518033),(1615,1139543212647948381),(1616,1085494517749383337),(1617,1117025762320244814),(1618,9335174031210683146397),(1619,8633724797622929457199),(1620,8633724815764871315503),(1621,508942496047685664),(1622,702640713217089569),(1623,66801010567343725257851016),(1624,689133765377703966),(1625,1053967118582825098),(1626,1139514620849135674),(1627,75263491412736369298186390),(1628,9187564045425673101465),(1629,1080962878159519856),(1630,515043810768819082324989821067),(1631,72846340893923491622494343),(1632,9298244509318241558704),(1633,9298212975316300472413),(1634,623988277693590458920372224148),(1635,1121529913448792245),(1636,1085496717645291693),(1637,136354877857856),(1638,9335174030110903369933),(1639,8255332416),(1640,98967926169768),(1641,128105185681579),(1642,1053941280395296891),(1643,16242262139),(1644,8855419053355559501905),(1645,1040445323107950673),(1646,128656685883470),(1647,136355146326136),(1648,113253590360079),(1649,1094494568299462824),(1650,16913350779),(1651,1135026961186545691),(1652,1080992560945946667),(1653,1053968764628787306),(1654,1089970077414260859),(1655,14630739998),(1656,1135006073687965819),(1657,138554706452539),(1658,8043212805136261177376),(1659,481918149437284378),(1660,126458467901530),(1661,8855121755855695503393),(1662,16241352795),(1663,10201341985),(1664,16242131067),(1665,409871000759697439),(1666,119856968982552),(1667,1085497268139434189),(1668,981883686357368922),(1669,1094503917571096749),(1670,113813010645121),(1671,1134990677303369817),(1672,138553901154423),(1673,8486186877131357364311),(1674,136349911801884),(1675,136355548946544),(1676,8043068678951256973334),(1677,9187582049926497345688),(1678,1058470171944542346),(1679,128656685785184),(1680,9335174031206992150696),(1681,76473745663672969271255192),(1682,8855419001674150436886),(1683,131949650641003),(1684,131957099815024),(1685,1139543212648317100),(1686,1080977166776803358),(1687,136354877857850),(1688,8043428960324376846358),(1689,136355684073591),(1690,1080990362393010288),(1692,1089997567486255182),(1693,8855364976076042657834),(1694,119860592861262),(1695,1085466478122246202),(1696,475169),(1697,43526052304990822048587808),(1698,85214298890254),(1699,9298276004273962549279),(1700,126457193234599),(1701,355810211233259546),(1702,16241352790),(1703,8670987639219748421766),(1704,65289853522526062416937096),(1705,7986896926),(1706,1080947480969617497),(1707,131956831346800),(1708,83569393999930),(1709,4169401060405050613789),(1710,265729422391386126),(1711,1135033563760001135),(1712,9187577560623273009362),(1713,126458467934310),(1714,133056343007334),(1715,16241352800),(1716,950324398467506246),(1717,131949650665584),(1718,133057014095984),(1719,136355548889177),(1720,136355683197048),(1721,15704481888),(1722,950324398467506198),(1723,83569393745953),(1724,76473745663681218024767700),(1725,950324398400258070),(1726,1085496716772851885),(1727,15436095590),(1728,83015275634702),(1730,914291202865094670),(1731,66499000698525289649135630),(1732,211686776753012753),(1733,995365892903272480),(1734,66496823744058005491163275),(1735,9187564045975697391823),(1736,4058765631409378418702),(1737,78617229123606),(1738,576522879072960544),(1739,936862535235281035),(1744,5301854223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdec61288810b11 0x1f744f284a5053a 0xaac42b85b3034a 0x11dc68684d7038a) (w 0x16542c88444834b 0x211c5e3841b091e 0x126432e89bd084a 0x16244408c251afe)) (q (w 0x22ec2538c2317d6 0x6942d9897b0556 0x1624440855110ae 0x22ec2538c2317d6) (w 0x69442b85b312f6 0xd242d941c58556 0x2fac532441b834a 0xaac27182051846))) (q (q (w 0x6942d9897b0836 0x2c9c611444590ae 0xaac22284a70afa 0x16cc4bd841b038a) (w 0x206a0d2c857034a 0xaf43e4806d0fe6 0x129424c829d0cba 0x2cbc1bc81f50556)) (q (w 0x106c0e281a518ba 0x27944d644458b66 0x6942228b030fba 0x106c0e288570b66) (w 0x2bdc53e89ac834b 0x16dc39541c5943e 0x30d220dc1a50dfa 0x111620d83991412)))) (q (q (q (w 0x2f1c2868959039d 0x215c155881f088a 0x8dc164854e888b 0x143442384f91352) (w 0x6ac58e8c2288ef 0x1374272854f094e 0x11e615588570b66 0x135e41586950d89)) (q (w 0x2bec575857d08f1 0x135c14b82990592 0xaac212844508ee 0x35fc2d98857034a) (w 0x11de00489ba888b 0x8a40e0842709fa 0x161c13f8489090a 0xfd417f882b1992))) (q (q (w 0x126440386950a8a 0xaac2228a9b08a6 0x2baa222c5b310ae 0x2f0223cc50d0afa) (w 0x201c58884291762 0xaac2228457048e 0x11162d98857034a 0x1cc60585b70c51)) (q (w 0x32a226bc41b034a 0xaac5b3879b0912 0x86c00481a514de 0x251c4c381f51036) (w 0x16cc155879709b2 0x1a5622282c310ae 0x68c362cd810481 0x15244098aa91846))))) (q (q (q (q (w 0x251c5b3858503b2 0x16cc155879709b2 0x215c34a84450586 0x1a566c8865c8a93) (w 0x81c3cdc2051845 0xaac26c89470a92 0x11143cb85b310ae 0x15265408d7e89b3)) (q (w 0x106c2ca8d91103d 0xd2c229865d065a 0x251422285b30556 0x21d41a5837108a6) (w 0x1e5c2d981a50556 0x140c5254881888a 0xf1c2c2865d06aa 0x29bc2c98591157a))) (q (q (w 0x26745e38351060e 0xaac2d981a50b52 0x2d7c34a48bb90ae 0x22ec40f85850a8a) (w 0xc1c5c38d7f084e 0x22042d48351133a 0x694155859509b2 0xcb420d85b310ae)) (q (w 0x136622282c30f2e 0x106c1cc8a090a91 0x114c4a2881f186a 0x2f1c0d287970696) (w 0x21d41b8837b09f2 0xaac42b85b3088a 0x10a46b084248a93 0xdec1b884530a92)))) (q (q (q (w 0x136426b88750696 0x11142d988570556 0x35d45a6434b965e 0xc6226bc0c7088b) (w 0x22ec273407180e2 0x22d40ec84271afe 0xa5c1f68ad70b16 0xaac42b834b10a2)) (q (w 0x152622b89f089b3 0x1a5631485b70c3d 0xa72440cda11025 0x16cc1f683e90d66) (w 0x1ace15588570696 0x30d412a818b1029 0x1acc1a686951752 0xfa4409844f053a))) (q (q (w 0x215c2d983ed07e2 0x27ec4bb418b8556 0x35e458e8aeb1846 0x69414b829908c2) (w 0x215c577818b0556 0xa7234ac5b30696 0x308c28c84a709b2 0x2bbc1558b1d0a9a)) (q (w 0x13662d9834b10ae 0x35fc21388df1175 0x26a426c845709aa 0x16cc2ca86951b0e) (w 0xaac0c5888110ae 0x129423c46b3865a 0x8cc22b87dd100e 0x12644584479902e)))))) (q (q (q (q (q (w 0x22c4502865c9163 0xf0c4d48bc7084e 0xa8434a84d90896 0x164c35984791afe) (w 0x16cc1a581a50b2a 0xaac0c5888110ae 0x2ca20c5cc351026 0x51438141a5894e)) (q (w 0x204c40a83c399fe 0x27bc4df842888f3 0x16ca26cc46310a2 0x165642b834b15de) (w 0xd342ab879b09c9 0xd2c1558aab08c2 0x2aa42ca88570b66 0x308a2abc479089e))) (q (q (w 0x11e42ab81a5142e 0x16cc1a582ab089e 0x206a155c59510ae 0x204c15588810fd2) (w 0x62e20d818b103e 0x188c0af87a30d95 0x62c37e8bb70952 0x205c28d84d90466)) (q (w 0x2fda155cc810486 0x91c3ee8ba3094a 0x136428d82ab117a 0x2f6a119c8170466) (w 0xd2e29782ab8316 0x2f5c18a841b8ac2 0x2c0038bb31672 0x129c4e2851b001a)))) (q (q (q (w 0x201c26e85550a9a 0x14bc5ed447990a2 0x211c59c856109b3 0x1fec5d98bd7062a) (w 0x2e8c006800b000e 0x118c0c584a70932 0x106c59c455788f2 0x180c5d187fb108e)) (q (w 0x279c5eb88c7062a 0x2e8c006800b000e 0x175a18ac47908c6 0x14bc367441b904a) (w 0x86c120841b0146 0xc3c5558aa911ea 0x14642a3829d05be 0x28e5dc8b630316))) (q (q (w 0xa2220dc06f0269 0xbbc12182550276 0x7d40c580a30aa2 0x2cbc4c981db040a) (w 0x7445b18427118e 0xc542cf817d09c6 0x28e23c84610aae 0x1c1c38680b509b1)) (q (w 0x62c5978bb90146 0x167c5b18427118e 0x155c271831503a2 0xa7417f8a348147) (w 0x11842c3858b0a32 0x11e410280a30012 0x155c27183150b3e 0x27ec34b8af08147))))) (q (q (q (q (w 0x109c46380031396 0x138c0e8859f16c6 0x28e2ab83150146 0x2d65978bb917b5) (w 0x28a18ac82b0b11 0x2c0c1db40a3967a 0x28e11980a288f3 0x1c0a26cc53317b5)) (q (w 0xa14554818b082a 0xcb41348aa90316 0x30422a3c0a30692 0x324445e455784fa) (w 0x151e05185470486 0x1c0c37588c90cd1 0x129c5b345618316 0x10545e64587868a))) (q (q (w 0x2aa4196818b0b0e 0x151e05185470692 0x28c2a38b5d1179 0x30545e886e88a8f) (w 0x151e59e85468b0f 0xf442f984a70b09 0x24bc134818b0aae 0x155e11682431552)) (q (w 0xd042ab89b108f1 0x319c2c485510692 0x11e6051854707a2 0x1ed22a3c49916cd) (w 0x216a2abc48505fa 0x191433181511166 0x1184121825505de 0x2edc253854d0aa2)))) (q (q (q (w 0x1b2a0a8caef167a 0x15945ed4595920a 0x1cd469c86e50b67 0x1bf40a8850d0b2a) (w 0x54623c818b0466 0x200c4a183bf0915 0x6c45db8d3d0942 0x214428684f9049e)) (q (w 0x337464982339076 0x175e2cc8bac8b2b 0x7f42eb828316c5 0x90c21386fd0316) (w 0x20ec42886cb0896 0x5443998595084e 0x324c21182328507 0x110a119c28319ba))) (q (q (w 0x4ca141c9f10576 0xd24271438b8716 0x175e1e8891c8b2b 0x17ce01980cf1021) (w 0x311232ec06d0269 0x1a5e2c4869587a2 0x44c359c02101bd 0x44e017809d0136)) (q (w 0x3112365ca7901c9 0x1e6e1cc86cf8316 0x2e52408c3810185 0x2c4c41d4813845a) (w 0xca416d8a2a902b 0x154240dc7cb064e 0xa6428c84c90bba 0x237240fc3e90536))))))) (q (q (q (q (q (q (w 0x215e2c28a29060e 0x139a42dc4c117b5 0x2c41b144e790ea 0x216a058c3730782) (w 0x13145ed48818ab6 0x22ee17f83229167 0xe6e1cd839d0bc1 0x2f6a1cec18b082d)) (q (w 0x157c2bd48c98986 0xaf44f2457b84e2 0x1df246fc3270652 0x4d434649118fe6) (w 0xf1c52083ca928f 0x9341288cba9327 0x26c629682aa9353 0x26fe3a980fb0de5))) (q (q (w 0x21e60c084a710f1 0x2a920a8c45302a1 0x8e466b49c585d2 0x67c5974a059a02) (w 0x282624d8d8e833f 0x1d8251ac39f1889 0x1bd468083f10f52 0x5c0ce8b2e8ec3)) (q (w 0x62c42d419d8316 0x1f8c21d88fa8f53 0x1ebc40382e502a2 0xca43d4877f0932) (w 0x31bc3c683490622 0x1bd40ce8785165e 0x303c00b8a830d1e 0x28e637a868f1506)))) (q (q (q (w 0x10ec5ee880710c1 0x2a0c68e892b084e 0x21861c783490dea 0x1d5443087a90efd) (w 0x1e1400b8b2f1472 0x1ea45974755833a 0x1dfe00b877f1473 0x2c0c47084270fc5)) (q (w 0x12642c58aab068a 0xa1c3c6867104d2 0x2cbc0fd89a314f6 0x1dfc0c586f51506) (w 0x6743c287550c62 0x109c4588556833b 0x31dc4bb8499170e 0x62c00b819e8c63))) (q (q (w 0x676386819d0e6a 0x22f441582951199 0x272c3d6419f868a 0x1c34430819f140a) (w 0x126468082e70912 0x19c60ce855919ae 0xa1a3aac59903dd 0x164403c875504b6)) (q (w 0x2a0c3c6c6db0eff 0x19c439a86f50d1e 0x335c2ac8c7703ea 0x1b6a347c70d033a) (w 0x2a641ba8d8700f2 0x18c44bb882b119a 0x18c619687350932 0x1bd454181f50f19))))) (q (q (q (q (w 0x1cd4386819d12ca 0x33cc2cc86310ce2 0x335c68089650dea 0x18c63478671033a) (w 0x24a2338c8d10909 0x7f43bf468f84ba 0x1cd639a86db0f1b 0x6744b28a830dea)) (q (w 0x1eb631887850e1a 0x1eb2430c2e718f9 0x67466b8d0118fe 0xcb446886188f5b) (w 0x1b43e8823902ee 0xf344e180e9026a 0xb9c36d81fd0ec2 0x33cc2cc85911506))) (q (q (w 0x335c68089650dea 0x18c43c2870d033a 0x18c43c287350f5a 0x67454189650e1a) (w 0xe7c549419d8dea 0x1b6e01a80e28c63 0x2fba37ac16116f9 0x6bc40347358542)) (q (w 0xe9c5fa476198ee 0x232c59743a7961a 0x1f0c4cf86e48f0b 0x34041f885990b22) (w 0x1264379848f03ea 0xfc452d87ad99ae 0x162c0ce85651a02 0x22c66b38d0107e2)))) (q (q (q (w 0x162a465c3f1122d 0x2c32468cd0107e2 0x2a4c09c81470226 0x2594629865b144e) (w 0xd3c07488211ace 0x14641bd83cb0dca 0xfc467e8375052a 0x1264379829b1a02)) (q (w 0x22c4468858919ae 0x34041f88cd71196 0x1bba14ac19d0aca 0x103414f82a10f8a) (w 0x24bc6a68c530dca 0xd541b882e70902 0xfc42cb86d7079a 0xdee66b84991a02))) (q (q (w 0xd3c51380310139 0x126414d87ad0cb6 0xf146b386e519ae 0x20840748cd705ce) (w 0x34041bd896519fa 0x31401980de869f 0x5344998931161a 0xf1c1b88d4d1ace)) (q (w 0x44408b8965069e 0xdec0748821022a 0x34041f88cfd0afe 0x161208bccb50dc2) (w 0x39c586434f86ea 0xdee4a582430496 0x114c206ca930de5 0x196c513803106f6)))))) (q (q (q (q (q (w 0x34043e186e50536 0x35c4629814d19ae 0x4444b2834f1ace 0x33f40748821022a) (w 0xedc65a86e104d2 0xa6c68083f1022e 0xc41a786d68063 0xa5468083f1022e)) (q (w 0x1222018c19d0aca 0x127c17081178382 0xa5413e8031053a 0x1b92018cd0119ae) (w 0xd3e59782959a96 0xb9c4b28d67029a 0xa6466b8d011596 0x34041f8803101d2))) (q (q (w 0xdee0ce85650dc2 0x2b43d6c0a701c5 0xec589825906ca 0x359a01dc299052e) (w 0x28841cc8a9b081a 0x119c01d8b0d028a 0xa642b28cd71532 0x1b5c65a86e10062)) (q (w 0xdec1e682e70dca 0x15946808cd707e2 0xe9a1bdc965033a 0x4ac093806b02c2) (w 0xe9a035cd710b2e 0x162a1d3cd710b2e 0xdee68083f106f6 0x259c51380c5138d)))) (q (q (q (w 0xb0c4e5440d8cb6 0x31437286db05ce 0x335c6808967081a 0x1ac0748821006a) (w 0xa5c4b28cfd029a 0xfc45958d670dc2 0x6742b28cd71a02 0x8c41bd857f0a06)) (q (w 0xc414c8523046a 0x8c6173879880d7 0x6742b283a70dc1 0x1ae6b3806b0a06) (w 0x2c8424082a10285 0x50e15e8d4d1596 0xe9e14c82e71595 0xfc45958a2119d9))) (q (q (w 0x165c0a18cd71a02 0x359c1d386e508ce 0xa64595851b19da 0xc40358d0107e2) (w 0x6742b28cd706f6 0x35320a1c965161a 0x2c4c2f786ef0e6a 0x1b9419981430076)) (q (w 0x146c6768d67074e 0x2cac14b859900d6 0x1bcc68083f10062 0x159466b837b0932) (w 0x2fe4680406b833a 0x4442f9414380d6 0x32d467e8821022a 0x1b946298be68223))))) (q (q (q (q (w 0x1b5c1e6803b05ce 0x32d46b3814d0222 0x34041f881430dc2 0xdec24c86f30062) (w 0xc60ce856519ae 0xee0a28591050d 0x1b8401d81fd165d 0xdec24c86f304d2)) (q (w 0x2c340ce856519ae 0x34041f885890062 0xc62018c96500d6 0x33c4fc403b8766) (w 0x4462c8841480d7 0x151a0a1c8cf064d 0x23e21bdcc7712ee 0xe9e06e80e10596))) (q (q (w 0x1552045c0910115 0x2462a785191202 0x38a1d9c7cb11e1 0xe64549440d817a) (w 0xf3445783ce8a47 0x1cd63cb8c5c8aff 0x2f6a3e2cd0117b5 0x2bec10648af8f3e)) (q (w 0xf0c34348b183ba 0x1fb21e1ccff0c96 0x14c400b464b83fa 0x3423f6cbdb002f) (w 0x35543af48cb9626 0x234625d82aa919f 0x23e63c481fd0e21 0x2aa2480c7d50d0d)))) (q (q (q (w 0x2f6a049c1390126 0xe1c18d49178a52 0x1d741f88b2a870f 0x15ac2b487650e9a) (w 0x36443ae49318abe 0x1bbc2af877a9297 0x271e2b5874c933f 0x1baa4fccca70dd5)) (q (w 0x28ca07ac88f01ea 0x12c21c5c0f10716 0x115c6128c8118b2 0x5c0258d950d1a) (w 0x15bc1c5828703ea 0x12e44d82770486 0x14b4025838b0d21 0x12c1c586888097))) (q (q (w 0xe2c33e404b8a66 0x4aa025c18b0096 0xddc1af8373020a 0x4162118941039e) (w 0x1c0c1c5c3d7104d 0x19f4370859d0316 0x10f46638ba29137 0x2cda502cbb10326)) (q (w 0x854503824113a6 0x154c4e982409467 0x23d2520c4f109ee 0x34c09681230f2e) (w 0x1a6c068806101aa 0x18406683ae80c3 0xa448d82bd053a 0x34e27e850f088e)))))))) (q (q (q (q (q (q (q (w 0xa448d80611195 0x117c0698219088e 0x904279854e80c3 0x3540308ab481ab) (w 0xa04671845f1482 0x1865028bb11466 0x34c13485c70dd5 0x274c27e85030a8a)) (q (w 0x1872069c2410762 0x338403783290f96 0x10ec287813700da 0x2cbc06985550aa2) (w 0x1bbc00b8241018a 0x14b437b867b0a66 0x112c4ee8b2e81a7 0x1bcc2a7859d01ab))) (q (q (w 0x1bbc29686f7184a 0x309437984910a66 0x14b437b80d309e6 0x1bbc00b84230de2) (w 0x356462240d38a66 0x34c12a86eb07ae 0x12c32f852d0dee 0x2132069c18b1136)) (q (w 0x91c19686eb07ae 0x171c3eb86f28b8f 0x18444d818b0486 0x12c32f852d0dee) (w 0x2cbc00b83b10ade 0x192a2e3c5330dde 0x4dc0368329065a 0x2524372484d965e)))) (q (q (q (w 0x1bac1eb88d49197 0x106433d88cb109a 0x1bbc00b84230de2 0x1edc375484d8a66) (w 0x1bcc1238c81065a 0x34c22085c7109a 0x15bc1d8801700c2 0x197c29986ef1136)) (q (w 0x14b437b867b0096 0x2cdc1238b3a80c3 0x262c22b8a810506 0x93c2888c2481a7) (w 0x2c4c6ac88d88b8f 0x22f41a086eb145a 0x34c2e38b3b048e 0x258437540d39316))) (q (q (w 0xbd46ac484d8732 0x1bdc42686eb12c2 0x167426742f58a5a 0x412426c6f303fa) (w 0x7540e9829d0a1e 0x1bc4685848705ba 0x2cba082c48f0922 0x34c3798105109a)) (q (w 0x117c59d845d0896 0x27d429986ef05ea 0x5c1d8852d0dee 0x10b41688d0a820b) (w 0x4dc248838d0de2 0x1b945978ce113ba 0x112c22f8b3b020a 0x34c37989f505ea))))) (q (q (q (q (w 0x197c33d86f700c2 0x5c2ce818b0dde 0x226c025852d0a66 0x164c1c5875a8097) (w 0x18629986890b3a 0x1dea069c0030f81 0x1862998cf900c2 0x41619582fd0651)) (q (w 0xbd630e8bbf0cf5 0x6660cc8d4913f9 0x1b6a1c6c39f082d 0x13323e0c2551626) (w 0x146418a484d87da 0x139c316489b8532 0x139e0fe81fb0efa 0xa7452f83711aa1))) (q (q (w 0x2094019802d0552 0x23565798b2e9197 0x26404b802f02c5 0x252603e88da82c7) (w 0x258637085690e11 0x3cc1cf864f0dcd 0x24b42b0464f8a6a 0x31c2cb83928ac3)) (q (w 0x14342a08cde93a7 0x274c1aa84fd0a06 0x339466b85970b22 0x2dbc07989dd970a) (w 0x117441549fd8486 0x21442128943140b 0xcdc423850d1762 0x339466b89fd0732)))) (q (q (q (w 0x135c07949fd8fc2 0xb244158b251452 0x20ec5e0850d0732 0x1f846728cd70b2e) (w 0x135e4fe8b6f170a 0x313c19b824b13b9 0x27764b08cdf16de 0x296442344d789ae)) (q (w 0x27f426b89dd1782 0x111226bcce519ae 0xa7421e8241018a 0xeac2128c4f164a) (w 0x2f0442383990752 0x335c2cb82551076 0x111626b87e119ca 0x2776289835b09f9))) (q (q (w 0x21724fec5971ae9 0x254427e485d9b2e 0x337c2cb859113fa 0x193c2258cd7088a) (w 0x10f412080c501e6 0x2546212844519be 0x337403c844f0269 0x13c42c283071332)) (q (w 0xb8c07480ff078e 0x20ac5c28cd7110e 0x27f65978ce50fc2 0x32cc0bb8b650481) (w 0x349c2734a33884a 0x113c14344e783fa 0x3413489fb09ce 0x64c28a858b09ba)))))) (q (q (q (q (q (w 0x90427e8b4d05fa 0x3341b089c31382 0x135c59789fd1466 0xa744158951084a) (w 0x335c67287e113ba 0x33a2273c59112c2 0x16640f981f103fa 0x254636b844e83e7)) (q (w 0x2f540a685690dd5 0x15a431649fd92c2 0x337440d8a338c3a 0x1f84036806f00f2) (w 0x9843164a41884a 0x1abc14381f503f6 0x3372357c5910ad2 0x105c196833512d2))) (q (q (w 0x1a5a525c5910c3a 0x34fc143851504d2 0x1abc525826103ea 0x624220864f03e6) (w 0x27f4273896119be 0x29046b98591088a 0x1f844ee8425165e 0x1b145c28cd719ca)) (q (w 0x27745c289fd1482 0x335c59787e119ca 0x13c417e88d283e7 0xa744fd858509c6) (w 0x129c11d8c6b1056 0xa742558a4889cf 0x193c66f46979056 0xefc36846af888a)))) (q (q (q (w 0x140c27e8a290162 0x109427386af0b22 0x27f46b98697052e 0x9441268cd5170a) (w 0x7cc12184d712c2 0x1f842228cdf13ba 0x16442a08cd719ca 0x111466f82430b2e)) (q (w 0x1502058c1f30d5e 0x7ce12185970b22 0x1dcc150864f16e1 0x14041aa8cdf0b2e) (w 0x111466b80b1189e 0x33542538ab089cf 0xc64694832d1316 0x3a41e682d11526))) (q (q (w 0x2aec3f08599026a 0x1a5403c8ce519ae 0x2c466f8d730c9e 0x2cbc5c28591088a) (w 0x6440cc44e789ce 0x23644cc8171032e 0x33743278d730482 0x337c1dd80c509ce)) (q (w 0x111466b87e10162 0x193c28181f30b22 0x335c0588cdf09f6 0x1f7c0b241f3888a) (w 0x150412183a7144a 0x20ac1f883bf1022 0x337432781f307da 0x135c2cb80c509ce))))) (q (q (q (q (w 0x2aec1dd89dd19be 0x13ec28187e119ca 0x111466b80b10a02 0x193c1c941f38b22) (w 0x14041aa8cdf0b2e 0x111466b80b1189e 0x2c65c289fd03e6 0x7ce32f85690cd9)) (q (w 0x1d32222c15712c1 0x33c65844d795c6 0x193e28684f889cf 0x1b3234ac3ed0d7d) (w 0x81c1114697898e 0x10b6263842c8447 0x32fa020c5af0081 0xc4405145af868a))) (q (q (w 0x158e29885628147 0x2f2a357c18b0e8d 0x58408946bf8a5a 0x1b1629988c88227) (w 0x21721d9c2990765 0x51c64146cd8006 0x1d1e2d685428da3 0x36520b4c5ad02d1)) (q (w 0x58406d45ad8b6a 0x104e2db841281b7 0x102143c18b050d 0x16ac2bd40418a6a) (w 0x15ee06787c08a6b 0xa72204c18b0811 0x23ac38445ab8552 0x1c742b486e28b6b)))) (q (q (q (w 0x1f061d189d28b6f 0x6d2087c10f0185 0x3a432e47df8066 0x1a2c2b3868490bb) (w 0x1e6420f83268acf 0x232641e86f6883f 0x19220c7c193031d 0x157c37548d9818e)) (q (w 0x2f0c03848eb8eca 0x208432f40718622 0xec41e883e5079a 0x1a2429986829043) (w 0x18b440e875c93a7 0x1ba240ec9090f06 0x207437586f90da6 0x207620b86ea8da7))) (q (q (w 0x1cac34380710c51 0x18437740718eba 0x14cc15549098a66 0x10e43ff8bda93bb) (w 0x35dc37549fd8a66 0x29062878bf2944b 0x1372524c9bd0ff5 0x126c2ab84e319a6)) (q (w 0x124096455795fe 0x49a024c1070206 0xd5c37c4103998a 0xd5e39c86930eb2) (w 0x1a0439480fb0dc9 0x295607d8bde9497 0x1d4c37987eb0e15 0x2966460810694af))))))) (q (q (q (q (q (q (w 0x239252bca570ebd 0x7843fd48e59552 0x296e4238c51130e 0x299609c8129089d) (w 0x29b253ac7490e1d 0x252c3954a798aae 0xaec1a8494b8e9a 0x137c27284a510ea)) (q (w 0x31440f0898689bf 0x295e52b868c83c3 0x137253ec83f0ec9 0x1a1a558c4e3035e) (w 0x5940de4ab597da 0x2b5e1eb8738837b 0x21a432f82770df1 0x126024812684ef))) (q (q (w 0x174a093cad70e51 0x2b541e745d3891e 0x9c3d64869879a 0x1eb617382eb06c6) (w 0x2b5624281d70919 0xfa402c2e91009 0xfe04c809702c2 0xf441eb88cd0e21)) (q (w 0x74c018827e95af 0x12242c588d700aa 0xb8424f83ed1242 0x2b8e2ac8cd71a02) (w 0x359c3798a251525 0x335c57184531626 0x6742b283990ab2 0xfc41f1803095d7)))) (q (q (q (w 0xc62ac8cd71a02 0xa721f1cad30911 0x324c2ee865315c6 0x2b4e66b8d0115d6) (w 0x35b20a3c1471231 0xafc4958c9312f2 0x2e042478d67058a 0x8b4422844b062a)) (q (w 0x335c68085070a9a 0xc562ac851b15a6 0x226c25088bf0aa1 0x340414e83b70a32) (w 0x2b8c569855919ae 0x2d6c67645078062 0x146e213855919ae 0x1b40398097144d))) (q (q (w 0x33440ea8d4d0816 0x324c1998b2f0a36 0x119c6b2892b19da 0x117416282bf059a) (w 0x335c6808d670a0e 0x1b820eacd6d062a 0x2222283c65f1ab6 0x146e541870d10da)) (q (w 0x164428d85650a0d 0x141e6b383d10062 0x162c5978c931ada 0xc5467684a103a6) (w 0x111a28dc55919ae 0x109c15385550476 0x2b4c0df851b1a3a 0x33b425083b703aa))))) (q (q (q (q (w 0x2b8c2ac8cd7062a 0x159438644479a02 0x2f8c2c5451b8dc2 0x146c2ac85910a0e) (w 0xb9c6498d6d165e 0x33b425084470912 0x340466b8559062a 0x75456985550486)) (q (w 0x7545698a20888f 0x362c2c541d5888e 0x21d46b38cad11fe 0xa6457d8313065a) (w 0x75424c851b076e 0x15645718031062a 0x7562c88d0119ae 0x35cc5b78865189d))) (q (q (w 0x214422983ab12c2 0x118414b83d103aa 0xede24e8cf0862b 0x57a223c9310dd5) (w 0x1ffc2238111062e 0x1374168832d01e6 0x7740e4884b1606 0x6ac6788cd1040a)) (q (w 0x339423081d50b32 0x28942af87108223 0x1cc597415f82b2 0x111e2c885a680e7) (w 0x22f427281110aa9 0x206423082990ca6 0x24e4678450799ca 0x118414c84a9069a)))) (q (q (q (w 0x18745a486e4869b 0x111e2c884470abe 0x44412c83b70625 0x111c0af8b130aaa) (w 0x339423082970a0e 0xf441fd834d11d6 0x44618a8299052e 0x3cc27e87ff1ad1)) (q (w 0x27cc1cc8653044e 0x444288854d0a9e 0x118418a881919ca 0x1822088c1d50b2e) (w 0x341a0afc3790f2e 0xfbc28783fb0616 0x20640ea815f0a9a 0xa746648cf0844f))) (q (q (w 0x33940ea850f0a22 0x3ca189c22708c6 0x704104838f13fa 0x332455e8c330832) (w 0x112c2cc85911002 0x89c22b899f08c6 0xc56088881919ca 0xc5414e835b155d)) (q (w 0x75418988190aa2 0x1ffc5b843138222 0x3cc1dbc597062b 0x16402a890306aa) (w 0xa740e48c330382 0xde439a89e50f2e 0x89c22b83130732 0x89e088881919ca)))))) (q (q (q (q (q (w 0x12244e682371015 0x2e0424c883b09b6 0x11dc0e043138a1a 0x23fc244822909fa) (w 0x1cd40ec8aab13ca 0x1f8424c8b810626 0x754113850d0222 0x44608882271056)) (q (w 0x60c4098b8f08d9 0x89c555827e844f 0x754088882b0fc2 0x242c1cc8aa08627) (w 0x111e401884b01b2 0x15ac3a686670626 0x2aac3f0811107a2 0x160c0ea850d1056))) (q (q (w 0x75428684468627 0x197c375827f0fc2 0xf442c182270626 0x20ac55587e10222) (w 0x2504508431383aa 0xc4c0c6837906e6 0x44441587e11556 0x34820c6c1d50a1a)) (q (w 0x143441d892f049e 0x33ec208431383aa 0x94c6904373988a 0xeac1648913163a) (w 0x75428684a10626 0x24b40794313831a 0x35cc0f9844507a2 0x2dbc0ea8b630626)))) (q (q (q (w 0xc4e0ea8b630626 0xa5c18982551029 0x73a189c1d5031a 0x294c3f084a11762) (w 0x14345b1831307e2 0xc4e0c6829903aa 0x36404e81591251 0x9fc1f8811d0242)) (q (w 0x9a40ea8d210356 0x4762c188450486 0x48607982430ac1 0x4ee09c8a910275) (w 0x4ec09082850c81 0xb0c165811d04fa 0x6341e885910756 0x476189824304d2))) (q (q (w 0x258449585a50465 0xa141e8870b0e06 0x2a440aa41218b22 0x9a408881210272) (w 0xb3415f82c50486 0x24bc690827d10a2 0x160c422850d023a 0x241c18981d5031a)) (q (w 0x4744978d2104fa 0x6340ea850d108a 0x20ea08ec3130b06 0x4745e081218592) (w 0x18fa08ec1d5031a 0x1bf209dc6570abe 0x1644496815d06e6 0x24ac08883d10742))))) (q (q (q (q (w 0x3cc15f8ce5058a 0x23ac08e813b1032 0x16444724159823a 0x5f4176848a831b) (w 0x27406781dd19a2 0x6340b0806501ca 0x166421c84190776 0x33c467288190b2e)) (q (w 0x4441e883fb11d6 0xb242258299052e 0x1ffc4cf8467059a 0xafc67282c51256) (w 0x117408e881901e6 0x56456781d50a22 0x1dc42af86ec82b3 0x108c21c899e831b))) (q (q (w 0x33942cb85990832 0x1c2c19986fc8467 0xb2e3ff80f284fb 0x33940ea829f0f66) (w 0x104643986e48627 0x16441cc83ab06e5 0x4441e888eb0aaa 0xdce08e841102b2)) (q (w 0x5641b986530aa9 0x56608e8ce51032 0x6042598c2b0911 0x154c27e846d015e) (w 0xa742bf835b06fe 0xb9c52e83ef0846 0x2bc1828a00815f 0x2be1738a5d0846)))) (q (q (q (w 0x108c05787971359 0x4440ea82e714ba 0x4740ac8ce51032 0x1c4447c8c4a815f) (w 0x2cbc2af867511d6 0x4440ac881907de 0x16946474373823a 0x1b8221cc41111d6)) (q (w 0xfbc32f843902ae 0xf4447580af06e6 0x56408e88190222 0xdfc4a0890a815f) (w 0x7541fd835b06f2 0x20641f7811119ca 0x2a7451b4373823a 0x16940ab87108873))) (q (q (w 0xc2c18284390822 0x19d4475837305c2 0x20641e881d507de 0x157c0888c8f19ca) (w 0x152c388430b823a 0x1f5c597437391d6 0xdcc121855f0e22 0x323c2af830b02b2)) (q (w 0x1b820acc111023a 0xcb411c430b829a 0x1b42d284150dca 0x4dc12a8bd286e7) (w 0x2bc433830b0873 0xdcc08e815911d6 0x164447588670616 0x323c672881907a2))))))))) (q (q (q (q (q (q (q (q (w 0x2be08e81590222 0x11841a685110a99 0x224c5b1411183aa 0xccc379411d8942) (w 0x1c442af86e082b3 0x402185c8eb029a 0xcb4187806900c6 0x128c475830b0b36)) (q (w 0xb8405783cd1386 0xe64433881919ca 0x2dfc20840639626 0x7043e7899f1402) (w 0xb8407985970006 0xc52034c81919ca 0x15402787cf0472 0x7542cb806902f6))) (q (q (w 0xd541e689c301e6 0x2bc67282e1078e 0x122467240699032 0xf340348307160e) (w 0xe64057806319e2 0x20646728b1305c2 0xedc45e8a9480c7 0x60c05783c706aa)) (q (w 0xc1c0ea8a9d0a22 0x339440c82e104ae 0x8ce225823280d3 0xd542cb8b7f133d) (w 0x2bc67282e1078e 0x27d2185c4111032 0x75418583158846 0x2c4c1cc80f300c6)))) (q (q (q (w 0x26640bf430b99ca 0x1a44e1830b1396 0x2c4c07982e100c6 0x206405783ab0752) (w 0xeba031c39919ca 0x219a034c6530bba 0x4ec4758b2f028e 0x339403180690822)) (q (w 0xccc64740639032 0x18742af863480d3 0x18e03180f2828f 0xb44079899711d5) (w 0x3394173899f0822 0x43c072430b9032 0x108c1854035806a 0x2bea087cce503aa))) (q (q (w 0xa740878c8f0e42 0xb442cc84fd0a1e 0xb2c240841105c2 0x206467282e70846) (w 0x18c2a6410f83aa 0xb2c08784f30466 0x339417381d50846 0x444034410f9032)) (q (w 0xc74039814711d6 0xb440318599062e 0x206467282e70822 0x33c12a803480d3) (w 0x117418940358af6 0xa7403480f30ffe 0x754087899b00d3 0x206467282e705c2))))) (q (q (q (q (w 0x1cc1ad806880e7 0x339417382e103aa 0x35a41e340699032 0x23ac1d080690b2e) (w 0x4ec057881901e6 0x115c5848a0e80e7 0x219a087c4230f66 0x1f2c036815b026a)) (q (w 0x43c165892b0656 0xf341e380e906b6 0x3394039829f00d2 0x1ce0ea80af1032) (w 0x2cbc433814b0835 0x24ac3e58111828e 0x3a41ad810f0596 0xa7c47583cd078e))) (q (q (w 0x754057881919ca 0x444475410f80d2 0x339440c892b0f96 0x1a45448ce48223) (w 0x18c11985528277 0x1a41e384f1021e 0x9540ea8819015e 0x43e039813b00c7)) (q (w 0x43c02a848d19c9 0x206403480af079a 0x3372031c07300c6 0x112c22f897910ae) (w 0x26746b98bc11a52 0x123c1d583a904b2 0x26f43fd892f130e 0x2bc3f081e10162)))) (q (q (q (w 0x1a60ea80630a1a 0x2f0422f84251a45 0x78405889bd0ff6 0x1a40ea8063015e) (w 0x2c44de87fb04a6 0x18c05781d503c2 0x5744e38a2480d3 0x3492039c0d91a0a)) (q (w 0x34f44d6832d13b6 0x2cbc6778919018e 0xf1c6828d6300e6 0x117c240829d06e2) (w 0x2f04691844b0592 0x24bc58980f304a6 0x1264286848f0b22 0x18c4c38069093e))) (q (q (w 0x89a039c0af03aa 0x348411688130242 0x3144034849900e6 0x2bc03181e1130e) (w 0x6a427e406383aa 0x2e0a034c515137a 0x1a603487fb1746 0x2692039c0631801)) (q (w 0x2e0058007001a 0x2be28a89bd09f9 0x2bc3fd8ba30a01 0xcc41ee40af8942) (w 0x21ea087cc45082e 0x245a090c2710abe 0x62c573413b99ae 0x115c0af8b168297)))))) (q (q (q (q (q (w 0x6a625d8b2e82bb 0x2cba0eac4c1165d 0x12d437842278672 0x8bc06f42338de6) (w 0x2f3c32f422f81ca 0x3c65dd86e901e2 0x1bf2165c50d125d 0x2f6a185c66304de)) (q (w 0x262c3f3431380c6 0x1a3409f866e869b 0x76c04a820c86e7 0x1a441d18638876f) (w 0x18dc12586608747 0x18b451987a887bb 0x1f2458544458c36 0x2124316444780da))) (q (q (w 0x186c30e81b70376 0x255a233c61b03de 0x282223bcb87060e 0x22f40e5448b8536) (w 0x27b427e41cb853a 0x22f4287835b0bba 0x136e037883c8947 0x134a22ac53908a9)) (q (w 0x8b469042b98572 0xb2e628883b0596 0x2d5a269cc3b0e1d 0x6dc45c884b1566) (w 0x164c597807903de 0x14b44d987e70b3a 0x108c323450781e6 0x1e1c26985068a73)))) (q (q (q (w 0x112441a82ad0e4e 0x108c4608601032e 0x134e3f389b30a72 0x2b54168842d165d) (w 0x2af414e835b09fe 0x20d452c84d3069a 0x112414f82ad0e4e 0x14e430081971586)) (q (w 0x26cc3f384231182 0x134e1f98c74869b 0x289227fcabd0aad 0x141e0c582890ba2) (w 0x2aec0f0827f18a1 0x1774329829c84ff 0x31dc3b082088a97 0x15861cf83928aaf))) (q (q (w 0x1c1a2c8caf915d1 0x164e37f818b09b2 0x2cbc26280d917b5 0x1c1c37f85330316) (w 0x166e011802516a6 0x1c1c2d3c4c5165d 0x177632e867c8ba3 0x1f6a304cccb17b5)) (q (w 0x1c0c495832d05ce 0x19f40368d450316 0x2dfa30dc59b004a 0x102a31bc5330736) (w 0x1b8444f8637065e 0x18de34e86fb0e0a 0x18dc1aa876d079d 0x4403685dd01d2))))) (q (q (q (q (w 0x1c1c37f85d10cfa 0x2d4c2cd8b550dfa 0x177630d8023004a 0x1c0a30dc53316fd) (w 0x282c4d345dd8bba 0x1c44229870b1426 0x164c589855f0e1e 0x2dfc1aa83c705c2)) (q (w 0x1bfc29983990dc2 0x2d5437e87030e0e 0x454057858a88a7 0x2dfc1aa83cb1646) (w 0x2be09c8533073e 0x2bc3878ca50595 0x1b842af8592815f 0x1bfc05786378e22))) (q (q (w 0x1bf422787030e0e 0x2aa403e845301be 0x17442cd83c30272 0x8c00d802516a6) (w 0x18da00dc5dd0042 0x1774227801b07e2 0x945a985d10b36 0xc4c357401b8046)) (q (w 0x62c3818b2f098a 0x2be29984330036 0x108c46283bb0d3d 0x1bfc00d80af0e0e) (w 0xc4e0c58608815f 0x14403d880917f5 0x3ec370445380a6 0xb2e0f082ca8b37)))) (q (q (q (w 0xc4464c85b50b25 0x126454f8a6c8b27 0x62c28d8bda8ba3 0x143440a89128bbb) (w 0x26e4528829c8c13 0x62c1c6870e8c6f 0x18e61cf878a871b 0x1b84597879117b1)) (q (w 0x65c5a987090c3e 0x27a422b870b055a 0x14b438785330e0e 0x1b845ba8b2e8caf) (w 0x65c22484190656 0x19f432b807d055a 0x65c1568b530e12 0x165c42185330e0e))) (q (q (w 0x195e34f86ff0b3a 0x216a32ec96117b5 0x1f0a333c70912c2 0x1024380467587de) (w 0xa7416e82db0e12 0x1f43e581951396 0x199a204cb2f0cfa 0x2d1a34ecb2f0316)) (q (w 0xa645b5835b0cea 0x9340ef8b408ceb 0x3742f981250092 0x33c0178161017a) (w 0x260c32041df9912 0x32bc0ef46af8cfa 0x33c0178161017a 0x1c0407d87030d5e))))))) (q (q (q (q (q (q (w 0x1c1a0efc67d0dc2 0x1c160c58b4f1166 0x1c14357c6af0e05 0x19d438080d901f6) (w 0x1f437f84090d3a 0x102659786e10cfa 0x19f433080ef0d5d 0x2cbc37086ff0e0a)) (q (w 0x1c2234ec4090a36 0x62c0ef87d110b6 0x146c597807d0dfe 0x22da0efc69d0812) (w 0xb4416e87090376 0x22644e5829d0e0e 0x1c340ef87cb032a 0x1f43708b2f0812))) (q (q (w 0xef20efc6570d3e 0xb441ac83bd81f6 0x1772204c2e70e02 0x19722eecb2f098a) (w 0x2aa43f4465d8316 0x1bc37082e70e02 0x131432e867d0c3e 0x2fec36a469d965e)) (q (w 0x1c0433a88bd083e 0x1a744e58aa90fd2 0x13142ee865d0036 0x187c597806f0dc2) (w 0xe7c543401b8cfa 0x1c0c554838c8bbb 0xaac25d870b08ae 0x2cbc37f89cb065a)))) (q (q (q (w 0x1124211851b13d2 0x6c38382ad032e 0x102434f865703be 0x1bfc211870d0a36) (w 0x65c224867d0dc2 0x77c00d8707055a 0x2cbc333869f0cae 0x37a00dc6570316)) (q (w 0xe7c5b841df86e2 0x18bc037868c8813 0x42c1be85aa8caf 0x68c2f98b23005a) (w 0x33c04d83b70416 0x1e921dbc07d005e 0x7f45b68169124e 0x1d7a0b4c7490316))) (q (q (w 0x5a42d5c68d029a 0x26f42d08b1282d3 0x168650b822b0452 0x1e5c333c2ff1395) (w 0xc1c18089ca8d3b 0x20ec286869d0b0a 0x142d0821b102a 0x119c44889f88b43)) (q (w 0x2aa4476888514ae 0x10ec5a78c25088e 0x6c2a781cf084a 0x9540018b2f000a) (w 0xb7416d83990536 0x111e53e86ea839f 0x2ee4079806117b5 0x119c3bb86e888cf))))) (q (q (q (q (w 0x36c0b1469d888e 0x36e0fa88ef00fa 0x29940178a910501 0x36c34e81390fee) (w 0x13cc2a289f709ba 0xc041818c89039e 0x62c4e582db05ba 0x2cbc03180050036)) (q (w 0x90410a85a10006 0x36e1cc80cf04aa 0x27a422f81e5000d 0x62c369869d04d2) (w 0x2cbc03180050036 0x58e00181c71552 0x207441f84d90ef5 0x58c1e384f713ee))) (q (q (w 0x18c079818b110a 0x90410a85a10422 0x954554832d019e 0x1400d88ed041a) (w 0x6041c241638006 0x2a745bd81c10a9e 0xc1c0b18a890912 0xd0c17e88bd0612)) (q (w 0x904001839901b6 0x36e14d8255019e 0x1bba0b1c2dd1511 0x2aa40e7c46709b2) (w 0x3cc0c584e3159a 0x277437743079772 0xa0453281ce8613 0x3224183846d0302)))) (q (q (q (w 0xb6c18082fd0606 0x2ee414b80f30316 0x2db437941cf965e 0x22f455488ed08ce) (w 0x272c1e3832d0686 0x13cc4fb8163039e 0x15542a880b30896 0x6c0c5821501b6)) (q (w 0xc5978063000a 0x95406782410b42 0x7d434e40db8536 0xc0418184e314ca) (w 0x27dc23683411396 0x1400d818b0852 0x73e64482970006 0x73c16e89891395))) (q (q (w 0x7042a785510732 0x60c0c2822b0452 0x1406d821b099a 0x16840018b2f00c6) (w 0x36e12a80cf0482 0xf2c09c89090555 0x118401a80e50f3e 0x143c4fb829d059a)) (q (w 0x2cc115821b09e6 0x36c58985550aa2 0x168403180f3000a 0xd612a80cf0482) (w 0x392059c3050ccd 0xfec166857b0236 0x2c4c12a80cf053a 0x2c4c2aa855106fe)))))) (q (q (q (q (q (w 0x9042d080350166 0xa7201ac255019e 0x38c5d485510706 0x33c0cc81051626) (w 0x6440cb802304aa 0x7601a801d0056 0x14cc3778c550ef5 0x1942011c0f31aae)) (q (w 0xd634689bf1476 0x27a206dc0630555 0x1bcc377819988ae 0x22620e7c4bb098a) (w 0x27a4225896b065a 0x1400d822b83fa 0x33e217ecb2f0006 0x207c48643078f4e))) (q (q (w 0xc1c011883b1782 0x1400d84cb05fa 0x2cbc00e80170006 0xd217ec0f3018e) (w 0xc002801b003a 0x13f2183c19901e6 0x41414e835b0a1e 0x11741568021047e)) (q (w 0x2c54328446793d2 0x2224236c68d0ebe 0x22407481e504d2 0x220c1e183cb011e) (w 0x154425683a90f2e 0x13f40038237103e 0xa741ad850f140e 0x414016801b01e6)))) (q (q (q (w 0x11740c580051132 0x71c59789e908be 0xc156819716a6 0x1d92044c4670332) (w 0x18d2047c6eb126e 0x224430e81c798aa 0xf2c074808f191a 0xe641d483790786)) (q (w 0x84411b881f0aa2 0xa741ad850f09fa 0x3124236408f97f6 0x741e182410486) (w 0xf341e380e909ee 0x3cc04780b305b6 0x22403e8bfb0036 0x140018b2f08ce))) (q (q (w 0x65c0cc845d13ee 0x7f45b6408993d2 0x24ac2668352811f 0x2d1c1f7807d0332) (w 0x117415688c30b9e 0x27dc044842913d2 0xd4c03e832a8113 0xebc14d82f3143e)) (q (w 0x11741568003003a 0x2d4c0cc808913d2 0x23a059c2ad032e 0x6c4f4844b0316) (w 0x23e5978003000a 0x9020f2c2431891 0x22642a8802109e6 0x263405989f7032e))))) (q (q (q (q (w 0x1400d808f065a 0x741e18b2f0006 0x89a047c089060e 0x18c04780f3002e) (w 0xd400180050036 0xc002801b003a 0xd60cc808901e6 0x2292044c06f0c69)) (q (w 0x82445082411a46 0x252445889690042 0x72c154846111b6 0x7400289e1053a) (w 0x272c173842511ba 0x84455408f806a 0x36c10f80168167 0x2ee421280f3011e))) (q (q (w 0x2cbc01a89cb05ce 0x1d6426287ba811f 0x31bc3a741998ef6 0xc1e48480f2843f) (w 0x71210fc21f0d11 0xb5c1d7829b02a2 0x1ba20e2c31108f2 0x1bac33d81cf0da2)) (q (w 0x87a0e7c18b0c7e 0xc1c0e781991166 0x2cbc1e1808f038a 0x6c079801d00c6) (w 0xd40c580050006 0xe843d18612811f 0xcb40c58d43082e 0x1400d808f0692)))) (q (q (q (w 0xf0c59780f30006 0x22cc32641c5803a 0x1d6a0e7c0f30742 0x143c3a081cf1166) (w 0x18c0c583990aa2 0x1d6c29988b2839f 0x90c0e7841700c6 0x2cbc1e188bd038a)) (q (w 0x23c19680f3003a 0x344a047c0350316 0x105c01a80f3003a 0xd404787bd0316) (w 0x73e29980f2838b 0x23c3cf80db038a 0x1f5c6ab41c5806a 0xd4047879f01b6))) (q (q (w 0xbf434443538486 0x3cc299864d0dde 0xd400e80db1aae 0x23c3cf807d011e) (w 0x7160e28353006a 0x1d6c39e853301b5 0x1e7c59781c505fb 0xc00d8035011e)) (q (w 0x741e14035800a 0x93464d401d806a 0x37c1bc808a806b 0x76404a87cb017a) (w 0xeb2045c95b00ca 0x2c8c01680bd0552 0x22c00381910be6 0x1f4017844f006a)))))))) (q (q (q (q (q (w 0x33c00e81391552 0x1d34329875c811f 0x1a1c37587e90fe6 0xd4e12f841a838b) (w 0x119e5ed845f8eaa 0x10d4122816b08f5 0x2dc429e85410192 0xf9c1b5836f0726)) (q (w 0x1bbc37884170676 0x119c37686f70dc6 0x194c3ce84450ade 0x3cc1cc818b0762) (w 0x2cbc3f382c3056a 0xb5c2408a0c82d7 0x1400182f31376 0xdae4be868a8677))) (q (q (w 0x194c1b58bb902d5 0x123c0e2879b0676 0xb4410d820d09ba 0x904597806d00fa) (w 0xb0c0ca81f51396 0xffc1d689e9036a 0x14001801b0216 0x60c047801d0022)) (q (w 0x94406781910336 0x65645e860482d7 0xdf4061810902d5 0x60c12885f301ca) (w 0x4a20cdc0cf000a 0x2ef400381c583b2 0x42c17f8303045e 0x76c0e24303800a)))) (q (q (q (w 0x7160678035000e 0x223c121891d1a85 0x8340c282d7037a 0x1f2403e8b2f0412) (w 0x62c0028bbd0732 0x1f410641858552 0x743e485d903b7 0xb3c3e5820c8677)) (q (w 0xb3e154801d08d6 0x7141fb833b0d95 0xa7417982a9030a 0x33c0c58c890606) (w 0x1400d819b011e 0x6160fa801d0006 0x77405a85b119bd 0xb3c0038243117a))) (q (q (w 0x33c0c5822f01ca 0x1400d819b011e 0xb9c00e87e70006 0x2d60c282db053a) (w 0x252410481dd09b9 0x7140ed87c8838b 0xaa405a83ff0f8e 0x66c0c282db053a)) (q (w 0x76c5d540b5803a 0xeb416182a914d2 0x22c1064185803a 0x1c60d80cf03b6) (w 0x2d40c2822f177a 0x1e0cd80cf000a 0x33c0c5873f01c9 0xc002801b011e))))) (q (q (q (q (w 0xdf439f80dc8117 0x33c0c580070116 0xc002801b011e 0x22e1bb81de800f) (w 0x1d5405ac25f0269 0x1b9a0c2c6870dd6 0x1a3205acc45016a 0x1a4434487bf0c1e)) (q (w 0x23b40c2818b016a 0x1a4205acb2f00da 0x61631986f706a6 0x1d540c2839f1239) (w 0x2e6c0cf8c768337 0x7d40fd81471466 0x18a422f86ea838b 0xb6c3f041dd8d0e))) (q (q (w 0x268452f41df85ba 0xd545bb8a331292 0x339407987c1018e 0x2dbc5978b85028a) (w 0x743f0896119be 0xd6c6c587c2828b 0x67c45e88eb0ab2 0x272c19683491552)) (q (w 0xf8a167c18b05ce 0x20641a285470932 0xb6e16780031396 0x233420d83f301e1) (w 0xd242898aa91736 0x340400e88fb053a 0x206424c8b2f19de 0xc0e16782db03be)))) (q (q (q (w 0xc0c1a289490aad 0x340400181c11096 0xcee16788190932 0x144c401884b0605) (w 0x206424c8d01053a 0xcec16782db03be 0x7741e8819a85b7 0x71403689fb0292)) (q (w 0x252446d89771736 0x2cbc079833b05b6 0x7440c80d919de 0x66c6b941c5859e) (w 0x28cc1e8814900de 0x138c0fa8acd13f6 0x129c4c080f3117a 0x2e1467280b119ae))) (q (q (w 0x260445e8ab0859f 0x5ac08481bc85b7 0x33c002829d0b5e 0x318c10381af0066) (w 0x12940d789e9084a 0xf144b8410985b6 0x11942128add053a 0x12944e584e51942)) (w 0x16b85b6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(3,69520872377112798543544455),(5,981883686357368955),(6,98967590600851),(7,657604719695413264),(10,18278953995427402691493735433433858082),(11,16241320023),(12,15436726383),(13,113809252499520),(14,16711803015),(17,76171182108770358190792736),(19,116009685147786),(24,16241631355),(26,6678442016945168629896),(27,9150666050923337351265),(29,37178527655730861717446670),(30,8892123369431062618246),(31,515043206896254627164032450700),(32,126452830773345),(33,941322697374924888),(35,4243188036150737166358),(36,66498963705985443386523794),(37,4612221996816663003168),(44,114363102224523),(48,76170813119845689947807776),(49,2039931),(52,626471110239488793536271581352),(53,84122774093910),(56,70730204155692639543099472),(57,14630740088),(68,9297807599668830658575),(69,7859263322892843270280),(71,113809722236961),(72,9335174025161289031864),(73,792711609139134497),(81,9335174030109896736975),(82,8117414157133615882380),(85,98416425255046),(87,1094503916765306944),(88,15704932475),(89,114363102060679),(90,41210936217133213138023617729881530400),(96,544757697290793403921059741836),(105,126457729998987),(106,8596759261230744305729),(107,616559730283776518244101374091),(108,14630740032),(109,16711073902),(117,123615100178952994481725446),(118,851249056633938012),(120,119857236664347),(121,86),(122,9298212975323011842144),(129,76170444013849974603464852),(130,113813212414094),(132,2821375062122510978738905831089014598725214343),(133,16644776141),(135,8275540068722560238990303989088288),(136,9298113890083358597146),(137,534852967607865303783185719431),(139,1062978718233100426),(142,9335174031210683383981),(144,75264192533107112520720443),(147,9298140911124588765262),(153,17594266632214),(154,17594266632206),(155,17594266599438),(157,8929278044365092970606),(161,62871780481794833929068586),(162,8892384599650463703163),(163,138548129783824),(165,292766964282294289),(167,131956831281248),(168,9335174030111171772494),(169,85771571175457),(170,10470162465),(172,1080917242319331386),(173,10201727009),(174,76171514204273961841959112),(175,1085495068377948360),(177,1058470171139219594),(180,74962256289134288539344929),(181,42041764588989481013107432590069276807),(182,76473450484245341574242449),(183,72846488431801645016768544),(184,91819019944070),(185,94018043199622),(186,98416089710726),(187,124804368777350),(188,14905419600110310195234),(189,92918531571846),(190,95117554827398),(191,99515601338502),(194,74958714032408965201354784),(195,194621209362531),(197,129),(198,16912441445),(199,76473598089726430331855017),(202,614091105900292572029103235270),(204,623991301077816444794012393519),(205,337584036584471653666660582383905142997006),(206,1982578),(207,9335137998014544224463),(208,7301984406539018407394448899768392),(210,1139543211641249949),(211,119855022612513),(212,925807),(220,36574359938868021761269782),(224,11544125578),(225,15704883371),(226,1085496716705194107),(227,623965305298594712272333176848),(228,129206173704365),(229,9187564032779678744752),(230,60482389129095748591603422651593867307),(231,974951),(234,909419),(235,130304208887976),(237,1080977721901834375),(238,43525867837540738500132878),(239,113813212455035),(240,1139547611231649965),(242,833228057832980512),(243,36874451373274354178801679),(244,136904701452441),(246,576527830432489551),(249,128653330440220),(262,16107577488),(263,355820107844632593),(265,4612167936026263920666),(267,594257162281383478005366186015),(269,133052988022930),(271,4665493988480298377269181057196064),(272,9298280541962477576307),(273,1085494515131949201),(274,1085496716705276043),(275,67078129066049),(277,571990865300494109075311173679),(279,7969808679346279465096),(280,1058466322848489614),(281,131957099716666),(284,1058466322915647630),(291,1121528813870252205),(304,1085494517279621265),(307,806211407468380186),(313,1135043456009175090),(314,563016478237302816),(315,138548934615101),(316,21270122686145945190439363693699784736),(318,1080977166776803392),(319,9335174031210079551644),(321,1044962122311278798),(323,35738154827808),(329,136905574113449),(330,7600319792987393744922),(338,62871780089971773629202519),(341,8188248174),(343,12148105354),(345,113257952993358),(348,38689795687273684596760624),(357,1139547611231650008),(359,41210956509469006824534849321047695407),(362,1044962120431968425),(363,9335137988668561154249),(364,12175328519691929477130),(365,76473524293742385409155241),(370,132506990485703),(375,9335151509361906786461),(376,8634062630277010899082),(378,5313157721076420436006),(380,995357646566055968),(382,136904633598048),(387,1135033564565266464),(388,1035894991887196218),(389,927827290380279867),(390,62871780292669494613074056),(393,1117019159613259840),(394,1121529913650503861),(395,495439944778072134),(396,495439944778072078),(397,495439944778039310),(398,495439394686681102),(411,1117021360649887833),(412,549504033309073455),(421,67077927714919),(422,1117021910607003767),(423,927773411223265306),(427,9298140911126400327712),(441,1080949679992610849),(445,1139543212648005808),(450,8855486620551492485288),(451,35969601818099635010002958),(453,2596457947526274276961973709307935),(454,9150021957557917581344),(455,1085487920612253835),(456,396364601467912214),(457,531473140380483606),(458,531473140380385302),(459,531472590289027094),(461,123314123386405015691821122),(462,53332220182560),(465,1116976276444995614),(466,544988886527975456),(467,66800678634040638034854036),(473,1040445326866129038),(475,614090802709503361857686216839),(476,73446855664506345412321311),(477,133605831172243),(478,4501415426636164587551),(481,1245217),(493,1117024664621293736),(494,702645112874147868),(496,122408351372412926619615298),(499,2515266406971510306941989988876316),(503,121510733349021),(510,85222285762590),(512,981870487184056384),(513,4501537039220809932831),(514,5050916748228279694518374927654944),(515,9298240006262598221958),(516,4464643543925894299718),(517,463918595744325646),(518,65289853400914029070958728),(519,355810211233259542),(520,138552290533454),(521,2535603294399629561840217857720351),(522,576514084792041504),(523,576514084523606048),(525,211686776753045521),(526,13282155690358707970088),(527,1067469673812541582),(528,986399382491603098),(530,15705358563),(531,16242229475),(532,16242262243),(533,136355885244595),(534,355825057190502431),(536,9335137990317962666160),(539,35969601890166022993207310),(540,9187311746526405189646),(543,130307833077937),(547,1134959887017967648),(551,1277985),(553,76473228992663686065037359),(554,13282191719156867989543),(571,1121528813870227632),(572,9335174030109896728654),(574,37783101309053013278023727),(577,136349643120727),(581,1121528814138679501),(586,1085494518957547718),(587,7969808679346547925128),(593,75264598474127206478651599),(596,1121528812594897041),(600,9298244509318241452204),(612,76473745650166570851860680),(617,1139544310683238557),(619,128657491189856),(621,2176927487474480160785),(623,76473450466220498912600240),(627,84122774093854),(630,1085494517682217095),(631,1139547611365736648),(639,8892389113699075989684),(643,684615867199586352),(644,127558852591785),(645,1058470171206344843),(651,9335169527061702738093),(653,16241352768),(655,1139545409590984885),(656,9150688575525389566132),(657,977343248056573984),(658,9298280542513306992820),(659,76171477324293313964662964),(666,563009333223759931),(667,37783396511001936975593504),(668,1094503917570711699),(669,14630469665),(675,9335137998013873062076),(676,9187564043226314293448),(677,1058466323519627468),(683,9335137998013805723792),(684,16913416315),(686,4169401058206027358240),(688,4464643543925894299670),(689,576523981604741207),(691,128657491189790),(694,123315008947227889232461882),(697,1058472370161983627),(698,4612235521361185693788),(703,9298145413631751454874),(704,927825092632322126),(707,981870482821472278),(712,5132053817309458581753037564625034),(713,1053968771272269888),(714,1085497266461343889),(717,50032074285083),(719,1139543210836074669),(721,1139544860908748956),(722,508960090381475872),(723,909415),(724,117112015798416),(725,131948912058401),(726,62126769537056),(728,72846488431799445993488416),(729,576525631207882811),(730,128657491189824),(731,15704481859),(732,14351864145614343323654),(733,1035941727305842822),(734,14315123789751604543522),(735,14942159955973048975366),(736,15089733908562725388294),(737,15089887040847405711394),(738,14499591230488700059682),(739,1121529914053157045),(740,14499591248083033849922),(741,1121523315976560841),(742,85768417058849),(744,76473450479738995382894798),(745,8744265651027836411951),(746,80273610948638),(747,995348849868939296),(748,1139547061341741273),(749,14647165200672710262850),(750,544988887064903712),(751,14942313105852063088706),(752,15052993570294320398402),(753,1035908187906162790),(754,70428452410752829251772618),(755,1058460275534078091),(756,9187564034978970435768),(758,262466865186225991416331452422),(759,1121523315305160857),(760,1080944184179867760),(761,761196308224704647),(765,436899193714614286),(767,65289705903524282327285908),(768,1116972981198831736),(769,1053922586415644778),(771,1085496717980852429),(772,9335174031209743876280),(773,914292853273387022),(774,3948017612972643278879),(776,508942495175229478),(780,1090000867430719627),(781,463919145969926223),(786,136349106495504),(792,4464621025927757422624),(795,1094503917571219660),(796,941318849084186656),(797,13825064993),(798,9335174031760506552529),(803,133605830647955),(805,4612194984014522097711),(807,1139547611231699154),(809,1058466323519627465),(811,1080943082922696719),(813,436892596644823057),(814,128650780196928),(818,126454307151900),(824,581900130225998084411711160368),(826,73450914497708796127854727),(827,563003285842886688),(828,129208119345182),(839,4538191808547680157723),(842,9335169527061702992077),(843,360331405596942367),(845,80273610948666),(847,80273610948672),(849,927821796849270862),(850,131957100691567),(851,1116991675178483831),(852,981864992377716826),(853,80273610948704),(857,65287897906425678936473735),(859,1117024654352400416),(860,508932599234945041),(861,1139544312226742453),(863,549505682375450711),(865,1135006073687965820),(866,576527829425643599),(870,114363102445707),(871,53332488683552),(872,316948317427456577348403716121),(875,1139531116342124698),(876,563003285641371677),(877,65289410679054060817121415),(878,128658296397888),(879,680106771759169623),(883,16643727418),(890,65289410557456870878118033),(915,136353267245134),(925,136354072551514),(928,16242229367),(929,131956832059503),(931,4464643552723128221752),(933,138546787590233),(938,553969145600098318),(944,1139543212648169641),(953,128658296496230),(959,304557128347483404903075020831),(962,4722875450107926020161),(965,941318849084194848),(966,304567404733485990960005644319),(969,508960089509019718),(970,1135035764393869423),(971,14832836817),(972,113813011112078),(975,16108011631),(976,4058499894839557218321),(980,67078129016879),(981,9150566911255912128534),(982,39050453901606647659213191654596092040),(983,1058459725644046478),(984,52782665293851),(985,1094503917638443206),(986,8707921672962785788108),(987,977334450822586399),(988,1035947767907999771),(989,576525630872182843),(992,4538444025521720516633),(993,1058466873409683663),(994,1089990965181988974),(997,116562259992721),(998,1085494517682217105),(999,1094503917571096746),(1000,8929282597998270988423),(1001,74055672631994579234283722),(1002,1135026959375114270),(1003,508942495779250208),(1004,1080949679992578107),(1006,1121528814205984976),(1007,70124486732194071539032199),(1008,15705260155),(1009,9335169527061703123170),(1010,576523981403381807),(1011,16644882551),(1012,409860003831472142),(1013,3579078213603831308302),(1014,1089941486756020311),(1015,990912328101912715),(1016,129200737411102),(1017,481917598943272974),(1018,4058765607767663427598),(1019,9664208929),(1020,1139547611097038878),(1021,98968060395688),(1022,41875712511468207738962431517922607238),(1023,9298194954321861992519),(1025,139104596893867),(1026,986402131270672523),(1027,1139543212648366288),(1029,1139547611231568050),(1030,1121530463808848073),(1031,80273610948694),(1032,995394484165582994),(1033,136904768463029),(1034,9335174031208602861721),(1035,1121530463808970968),(1036,16913219707),(1037,8523382166934332252302),(1039,76473745650158324044914872),(1040,66196141712057802028720186),(1041,1134987379708313724),(1042,1139531116141191322),(1043,2596420805395902334365444822269983),(1044,138555109113975),(1045,139103053766856),(1046,16643973216),(1047,563016481593065532),(1048,14315123807345938333762),(1049,16643973178),(1050,16643973150),(1051,131955220668446),(1052,8892371093803075444872),(1053,1139547611231617208),(1054,265729972281516046),(1055,562985691509030944),(1056,136355683164224),(1057,16241320000),(1058,139104060121269),(1059,1139547611231699122),(1062,1139543761330233549),(1063,9298280537558256320614),(1064,1139547611231748312),(1065,4722803382617142657056),(1066,37783433386478436409335834),(1068,9298212917591000186938),(1070,85221747982367),(1071,8120967257),(1072,1058470171944542347),(1073,126457662529566),(1075,16912441374),(1076,1089991519904153746),(1077,69520577260728968090386566),(1079,9298244509318241714379),(1080,13825335360),(1082,132505379938449),(1083,132505111175335),(1084,9335169526511208628397),(1086,136354877857822),(1087,126454307012635),(1088,576529479699882031),(1090,16108044399),(1091,9335146996416430424203),(1093,128650310320175),(1094,15704383584),(1095,138553096110173),(1096,508960090112655377),(1097,129206173802669),(1098,8634058125027780444298),(1099,131955691233424),(1102,4612217505312334897199),(1103,123615100291544634567647238),(1104,101716705247376),(1105,117269494144196338226946082),(1107,72845455256526777952116878),(1108,436899197540114461),(1110,7711315545692685828144),(1111,1080990362997047414),(1114,1121528813870096557),(1116,136355146301483),(1117,995409880751382726),(1118,132505379938511),(1121,1058466322848465038),(1122,129207784038539),(1123,1139543212648317098),(1124,9150125510109488717838),(1125,344402147139288738070549533526488022892679),(1126,1139544862318485724),(1127,131951596798041),(1128,67078129066031),(1129,1139531116342493384),(1130,544997684567400513),(1131,139104060407989),(1132,8043465012764586795031),(1133,1085481323139809415),(1134,1035948324778795213),(1135,995414828620832910),(1136,1085497268072218825),(1137,131957100494959),(1139,1058466323049865370),(1140,8596759265629327523896),(1141,16912441440),(1142,131951059542065),(1144,1040445877025054862),(1145,122105197422654854925770786),(1146,114363102093451),(1147,702630265642000443),(1149,9150670557827942711496),(1150,139102785249468),(1152,138553095594014),(1154,126457662529583),(1159,1139544311152943261),(1160,72544182757539843632652302),(1162,8892393622246639878282),(1164,3210089279036695240729),(1165,119310837670039),(1166,436899747295928352),(1167,932353984919879819),(1168,1139539913039519898),(1169,133605831188693),(1170,1094498968963555482),(1171,126450683093025),(1173,1058466322915647686),(1177,391830761847865369),(1178,124807925784691),(1181,73450951463264434129682638),(1182,133605831123122),(1183,127007620407462),(1184,1099011915513651410),(1185,139104597278893),(1186,8634067138824709456076),(1187,1080925485367771150),(1189,70730204155673946905772046),(1190,9298244509318241820880),(1191,657601420891791393),(1192,1139531116342100001),(1193,576525630670856271),(1194,563012083009732682),(1195,1121528813870252208),(1196,133605831155925),(1197,53199119357155448965939336),(1198,481939042305957930),(1199,8892375597952793968813),(1200,15704481856),(1201,10201784459),(1202,16241352734),(1203,436866758121570326),(1205,4169432588351288246319),(1206,38690090871215907842564121),(1207,576527830633791591),(1209,1139539913509396685),(1210,1139539913509298381),(1211,1139543212648112304),(1213,1121528812259319953),(1215,986403230916870298),(1216,1139544312226996437),(1217,436896994691334169),(1218,131956026073200),(1219,1139547611231781084),(1221,132506655146153),(1222,833228057832972320),(1223,1135020364049801231),(1224,1085484072322023622),(1225,990912328638890130),(1226,517963990832963654),(1228,990912328505090187),(1229,1121529913046376658),(1230,76473745663681218024734920),(1233,4611978784841914384401),(1234,981864992377716859),(1236,1080965626938466416),(1237,65288783476248604570755208),(1238,1035947225267167434),(1239,644062577617526809),(1240,67078330368087),(1241,16644980855),(1242,1035942277397692616),(1243,576529479699906651),(1244,1094503917571219669),(1245,119861331779730),(1247,1080983764852793371),(1248,1094495670428213395),(1249,120960977551507),(1250,986402128183541899),(1251,119855022604347),(1252,3948013091778883608607),(1253,114363102478471),(1255,127008761127081),(1256,136904701657257),(1257,15436013598),(1258,1058460275534569670),(1259,79173092532240),(1260,75263159357832243644145800),(1262,67077592113239),(1263,4501442453732627988506),(1264,76171514199766512648708300),(1265,614088687900872197106937569428),(1266,121510599155912),(1267,98967590625448),(1268,127558852665479),(1269,8966176093294126809288),(1271,1121523315976634537),(1272,1044962122311254216),(1274,136905506963637),(1275,127008761307271),(1279,1121515618455584953),(1280,1058472370229600461),(1281,76473745663680668939780263),(1282,9335174025712856965339),(1283,136905506832565),(1287,76171292834334579537576138),(1288,9335174029561080512725),(1289,4464634545523806445655),(1290,8966176092743431471308),(1292,1117024664621359272),(1293,1121530461929537689),(1294,8966171583096624423118),(1295,8634058125577939419334),(1297,9298244509318241714380),(1300,9335151511563212128460),(1301,1040448076048335047),(1302,9187573055923462799573),(1303,127004801384586),(1304,76473081472792229632860314),(1305,128652525133840),(1306,4722911471757045719072),(1308,8188248171),(1309,391848903789723673),(1310,76171514199766513923891408),(1311,616566985867583820107105140768),(1312,75264598429080764441837767),(1313,486447590205251631),(1314,932356186828841099),(1315,76473450461721297466007696),(1316,1139531664017686696),(1317,119860592492571),(1318,14564303000),(1319,576527280475324507),(1320,1094503917571219657),(1321,9335174031207529119901),(1322,36876185511350615042121759),(1325,76473745663672971687264424),(1327,1139531116342476954),(1328,74962034441838634165821466),(1329,76171477315286115515269330),(1331,9039454100151123853394),(1332,1085481323207401670),(1333,36876296263881447094837295),(1335,941365585442832528),(1336,9187573055923731357912),(1337,9335174031210079535316),(1338,16643981345),(1339,1139539912234213546),(1340,76473450479738995181469876),(1341,4722659249284238778385),(1342,9297591394451929301024),(1343,4612230989720387518496),(1344,9187564043226314383566),(1346,7489927593560938135594),(1348,129207784521866),(1349,1040450824424702118),(1350,120960977551387),(1351,544759810032956857159256596522),(1353,508960090113040416),(1355,1139543212648267957),(1356,9335169527061367455956),(1357,1139543212648243401),(1358,1094504467595583690),(1360,436899747295928349),(1361,63475173277808086433841299),(1362,986402131404865678),(1363,1058470171944542378),(1364,1179681),(1365,139103053611165),(1366,1139540461520126109),(1370,113256140496911),(1371,8855432564711244300430),(1372,4722659249833927499793),(1373,139104530219189),(1374,1085496717980950733),(1375,65288783458239153595138196),(1376,1360489751955675714276866335415876081542053894),(1377,127008761258150),(1378,127008760782983),(1379,4169459592354651783182),(1380,74962367019223544285446278),(1381,1089992070801293514),(1382,1085466478256726161),(1384,9335169524304802873450),(1386,1058470170803470504),(1387,73753367385535152648839232),(1388,43432857034778),(1389,1103448436743397464),(1390,9335146996416699236506),(1391,1121528813870399654),(1392,9335119933581074186256),(1394,9298244509318174605513),(1398,563003285104230429),(1399,136905372663977),(1402,128108541304966),(1403,126458401448070),(1406,76171514204273961841918163),(1407,129207784546474),(1408,563014832191553595),(1409,1121528814205788361),(1410,1121528814004502732),(1413,113259361722383),(1415,508942495175229454),(1417,136903761952921),(1418,3579060181061500878873),(1420,517963990832963606),(1421,1121528813870399704),(1422,139104932921525),(1423,113260167282715),(1425,7969754636150751019153),(1426,9335174031210750632136),(1429,1139539913106366621),(1430,131951865233435),(1431,46),(1432,7674638245172531699743),(1433,1080916691489529903),(1434,113253993013263),(1435,136905506881717),(1437,98967590600762),(1438,139104932790453),(1439,1139543212648317117),(1440,98967590600768),(1441,4722929486155488034848),(1442,9298276039463032750258),(1443,10470252679),(1445,9298244509318174679241),(1446,130306826453197),(1447,1040445323644903559),(1448,8523413688831377244328),(1449,1094503917571063974),(1450,126457662201920),(1451,1094503917638443174),(1452,121510666330258),(1456,8744815161659289624774),(1457,1139547611231781052),(1460,1058466873409249419),(1461,1058466322848104590),(1462,4722875446807511826479),(1463,128653062004760),(1464,531473140380483654),(1465,932325396946477086),(1467,292759816382890001),(1468,1085466478122246174),(1472,1139544862318485692),(1474,15704481822),(1475,1121528814205984944),(1476,70730204160229230425260170),(1477,515045623493308057539496787994),(1478,9150666051479267508390),(1479,1139544312159985845),(1480,129758144512172),(1481,995364245246730300),(1483,4501523517975896342554),(1484,55616380669045303061651592),(1485,119856432111632),(1486,1058472370161959051),(1487,7342335619424651501590),(1488,9298244509318241714317),(1489,124806650757288),(1490,98967590600871),(1491,9187564043775399035049),(1495,127001244287006),(1496,136904432885932),(1497,1053941280395296874),(1498,131955220668463),(1499,927840490828922958),(1500,128658296397871),(1502,534854175943384603354314457224),(1504,1139547611231748280),(1506,481918149437243418),(1508,15704481907),(1510,98967590600800),(1513,10201022487),(1514,128649974259743),(1515,1035926881885814886),(1518,1085495067438088337),(1520,4612194984015327404091),(1522,4464621008332886630425),(1524,8892393620597305114769),(1528,5111707026057354508643886771110033),(1533,131951059410991),(1534,128656685785135),(1535,4612194984015730008111),(1537,1094498966211584147),(1538,1085481872895901865),(1539,1085497268072161425),(1540,65289410679054060817121425),(1542,76472158959926164293804079),(1545,1040445877024596103),(1547,1058466873409659027),(1548,8634058124473125486622),(1550,1058466322915647623),(1551,1117021364273741935),(1552,117570471193471488694116358),(1554,1121530463808970936),(1555,562985691509096480),(1556,5111783787106199810167835981381839),(1558,9298140877039728304144),(1559,1085496716705767594),(1560,576529479699906619),(1563,8892312527214696603738),(1564,1094498968896159890),(1566,9335137998015349260457),(1567,62679277158430),(1568,8855473062466562695215),(1569,15704342561),(1571,138553095798894),(1574,66498926925102680015872140),(1576,1139547611231649980),(1577,136355683197017),(1578,4612194960923368480800),(1579,833234654902837280),(1581,1022376496222134319),(1583,436884902009831455),(1584,3357573159633824243729),(1586,1139543212782420168),(1587,9335174032310597722319),(1588,4464548965035184496669),(1590,309518560870439562514044026911),(1591,309520676490623888115099762719),(1592,8043708210440315338783),(1593,122406174417886809864421391),(1595,1139543212648169648),(1596,981897972759781408),(1597,1085481323140030609),(1599,129207784661199),(1600,1121528813870317752),(1602,4169401060405050613791),(1603,4612231007314721300512),(1605,133606770761839),(1607,138554572234864),(1610,9187573055923462799541),(1611,128656685785152),(1612,126457662529600),(1614,3947895998188370518033),(1615,1139543212647948381),(1616,1085494517749383337),(1617,1117025762320244814),(1621,508942496047685664),(1626,1139514620849135674),(1627,75263491412736369298186390),(1628,9187564045425673101465),(1630,515043810768819082324989821067),(1632,9298244509318241558704),(1633,9298212975316300472413),(1637,136354877857856),(1638,9335174030110903369933),(1639,8255332416),(1640,98967926169768),(1642,1053941280395296891),(1643,16242262139),(1644,8855419053355559501905),(1645,1040445323107950673),(1646,128656685883470),(1647,136355146326136),(1648,113253590360079),(1649,1094494568299462824),(1650,16913350779),(1651,1135026961186545691),(1652,1080992560945946667),(1653,1053968764628787306),(1655,14630739998),(1658,8043212805136261177376),(1659,481918149437284378),(1660,126458467901530),(1664,16242131067),(1665,409871000759697439),(1666,119856968982552),(1668,981883686357368922),(1669,1094503917571096749),(1671,1134990677303369817),(1672,138553901154423),(1674,136349911801884),(1675,136355548946544),(1676,8043068678951256973334),(1677,9187582049926497345688),(1678,1058470171944542346),(1679,128656685785184),(1680,9335174031206992150696),(1684,131957099815024),(1685,1139543212648317100),(1686,1080977166776803358),(1687,136354877857850),(1688,8043428960324376846358),(1689,136355684073591),(1690,1080990362393010288),(1692,1089997567486255182),(1693,8855364976076042657834),(1694,119860592861262),(1695,1085466478122246202),(1696,475169),(1698,85214298890254),(1699,9298276004273962549279),(1703,8670987639219748421766),(1704,65289853522526062416937096),(1705,7986896926),(1707,131956831346800),(1708,83569393999930),(1710,265729422391386126),(1711,1135033563760001135),(1713,126458467934310),(1715,16241352800),(1717,131949650665584),(1718,133057014095984),(1719,136355548889177),(1720,136355683197048),(1721,15704481888),(1725,950324398400258070),(1726,1085496716772851885),(1730,914291202865094670),(1732,211686776753012753),(1734,66496823744058005491163275),(1737,78617229123606),(1744,5301854223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4240b584d50369 0xb3c66a803305b6 0x3394597823d046e 0x2c40a2821512c2) (w 0x740e287e119ae 0x13dc19083c68067 0x20ac15689f7005a 0x64400e82c508d2)) (q (w 0x4642c5402d8366 0x1b6c07280c30236 0x12bc4c0829d0592 0x33c01689cb03be) (w 0x33943f08033000a 0x85466a81b10366 0x2dba016ccd70162 0x25845c2802d17ca))) (q (q (w 0xcc694801d19be 0x42600e8336805b 0x165c5b7824b0e8e 0x7466f844d12c2) (w 0x1f7a08cc0331a52 0x27a43b9811904a2 0x33540c88b2f005a 0xb666b80b1042a)) (q (w 0x2d1c1068161000d 0x76c0c880cf1196 0x6bc4f481ad0356 0x6bc4f487730232) (w 0x1f840198cd5005a 0x335c0588ce5042a 0x1dcc47489e8800f 0x2dbc084824b0232)))) (q (q (q (w 0x337c4b085970316 0xfc4061402d803a 0x33c00286db1286 0x2e140a481e50532) (w 0x11c450c84f31466 0x1f844f489f7169e 0x60400e8ce5042a 0x258459781fd000e)) (q (w 0xcc66b80b11a52 0x25ac6b9402d805a 0xefc4a140c3865a 0x140c509410989f2) (w 0x272c6b980f30212 0x7466f87730fc2 0x339400380331a52 0x30c016842519ae))) (q (q (w 0x7f40168773089a 0x258466f8d29165e 0x25aa003c033003a 0x271c375402d83fa) (w 0x11344f48d628187 0x1cc01989850896 0x23e04783c28213 0x3cc03985dd0185)) (q (w 0x127c08b4119811e 0xc469835b053a 0x23b40c28754822f 0x8c41a3806d165e) (w 0xcc00e885f022e 0x23c00180050036 0x1c196811905ce 0x13c42c24117882e))))) (q (q (q (q (w 0xd6c14e8973093e 0x77208dc82b11a6 0xd1c0368b2f11da 0x46e173811b0462) (w 0x23c1968119022e 0x1c00180050036 0x163208bc18b0066 0x23b40cd41458fa6)) (q (w 0x20ac118834700da 0x1284597814507a2 0xb9c08d81171126 0xcc00e808f0232) (w 0x1400d832d000e 0xe7208bc0f30006 0x359c047801d18a6 0x46208bc32d022e))) (q (q (w 0x4660038117183a 0x168c4f2838101c5 0x5841218241042a 0x7459783b70fae) (w 0x25b4682411b8a26 0x7c1cf829d0236 0xca407982a90056 0x30c19f8b9b00fa)) (q (w 0x272c0ef8119011e 0x34042cb818b0166 0x3640398033130a 0x1c08b8c1d0212) (w 0xf4454681108213 0x5240ee819b112e 0x51c4768867165e 0xb9c036807d004a)))) (q (q (q (w 0x219a012c819183a 0x80c0db8b2f0f42 0x1f2c20f81470912 0x30741738c8f0b32) (w 0x1400d80f3004a 0xcc40c801d0006 0x9433a80070212 0x156440c801b01e6)) (q (w 0x7400280030212 0x24aa003c0070066 0x1041538c530086 0x270c1e8882b1ace) (w 0x34046b882e702e6 0x1c0c58cd70ab2 0x2ccc0f7402580c6 0x2bc0e48879006e))) (q (q (w 0x8c459781c100da 0x1c2cc818b11a6 0xeec21181b700c6 0x8641b080b105ce) (w 0xabc2934033804a 0x18c1b084fd0066 0xce01282190162 0x2b0c4c281890c21)) (q (w 0x108c0ef829d12ee 0x36410c80b11a16 0x10406140439032 0x200c28980430213) (w 0x206459781c103a2 0x6dc003803300e6 0x960038173004a 0x1a6c2b48aa70c05)))))) (q (q (q (q (q (w 0x1ff2019c9a502ee 0x13f421184890afa 0xd841dd82e70f86 0xcc10c80b100c6) (w 0x422021c007004a 0x108c084c073000e 0x108c02181088223 0x9401982190162)) (q (w 0x63c0204117800e 0x2aec250800d0186 0x206408b84fb090e 0x864058804300e6) (w 0x10e00380250066 0x107c49587cb00fd 0x109c1f4882b054e 0xb9c244848d1386))) (q (q (w 0x10c66b85591a02 0x9600380250066 0x24118804f10d1 0x1e146b6403385d2) (w 0x1864196819f091e 0x20ac1e689990087 0x156428d88610066 0xba42cc818b19ae)) (q (w 0x1f3c5ce4033804a 0x85421585a2822f 0x13c08b80b119ca 0xf1c1e680ff00aa) (w 0x3ca08bc2e900c6 0x1ec59788ed0336 0xa9c3cc899100da 0x7cc6b981570082)))) (q (q (q (w 0x337c1f4882b07e2 0x18c003896119ca 0xcc08b83d105d2 0x2d43aa4119804a) (w 0xfc4229849902a6 0x1ec03683d100c6 0xba40288489165e 0x5240cd88ea816b)) (q (w 0x2d4433814703f6 0x1ec0578b2f01e6 0x108c1e8806300da 0x21842118b9d10c2) (w 0xcc01281170232 0x7f4456850a8067 0x2cbc2478499130a 0x3642cc818b090a))) (q (q (w 0xcc3f082eb1032 0x1f846808111004a 0x3545ab40258066 0x62c5c7800b0326) (w 0x123c68080d90b32 0x1f8424c89850942 0x23546b1400b9032 0x123c24c89850016)) (q (w 0x1f8440c80d900e6 0xbac02c84888017 0x26940558c028067 0x4242118a9d05d6) (w 0x1c68087e10016 0x2a4473400b804a 0x5dc54440d5815a 0x2c06a82e7000e))))) (q (q (q (q (w 0x2d40574007804a 0x2184211882b0462 0x2bc5bb8866816b 0x15cc5ce8b2f028e) (w 0x45c05a88610846 0x1c0058025018a 0x21a402188f4816b 0x218405a85590a36)) (q (w 0x62c17380d5000e 0x1e00580250b32 0x1c058823f0049 0x17c02c805a800f) (w 0x2e03d88f505be 0x11c2012c4c70555 0x2b7a021c2cd0366 0x70202fcba51746))) (q (q (w 0xd0461782dd1afa 0x4262318ba6816b 0x208c2f88c550d3d 0x45e10a8c388223) (w 0x46666b88e71a01 0x106a08dc13d0835 0xf3a09ec97f01d2 0x145a0a2cd451b0a)) (q (w 0x23320a3c5570b3e 0x115c14141498862 0xa9c5344153848e 0x5ae0d782d482af) (w 0x1b1a0c2c8b50501 0x4ec0ce418f8976 0x64613885ac8277 0x28520cdc26f0b59)))) (q (q (q (w 0x6720d6c423157a 0xf5441841af96a6 0xee40ce41b387a6 0x6de09a8680836b) (w 0x6720dec06f1ab9 0xafc0ca41c58a02 0x6720cac46f0532 0x202c0ce41c99276)) (q (w 0x7760c58c3083b7 0x77e1238c9500bd 0x10c23881b101cd 0x7960c589b681cf) (w 0x1ce43948c6f0dc9 0x7b2101c819004a 0x131c59741ed8316 0x1ec00185ba841b))) (q (q (w 0x5a128c72f05d2 0x16ca00bc7e714e6 0x13a410d42818316 0x85610a819c8437) (w 0x672154c5110339 0x13ec0ce42ad8a2a 0xafe27e819c855f 0x10a2164c4230339)) (q (w 0x13cc0ce42cd89d2 0xb56278819c859f 0x672144c18b0511 0x144c0ce42db8a1a) (w 0xb7e0c5854085bb 0x14f2181c18b0a85 0x62c29f43218316 0xcee1ad819c866f))))))) (q (q (q (q (q (q (w 0xd921a9c35f0339 0x13a41b3435b89d2 0xd861b0819c86bf 0x13421b2c4f50339) (w 0x62c26743678316 0xdbe0c5857686d7 0x15e21dbc18b0829 0x143c0ce43b98316)) (q (w 0x86610c819c878b 0x210a142c18b0509 0x13a442043e389d2 0xffe274842687ef) (w 0x67220ac9250339 0x281c0ce4417930e 0x109e531819c8847 0x672214c4e91531))) (q (q (w 0x1ecc0ce442b945a 0x6860c581a0886b 0x672222c18b12a5 0x24f40ce44539246) (w 0x118e4c0819c88bf 0x672232c18b149d 0x2a740ce446794e2 0x11ae2748aca88d3)) (q (w 0x672236cb370339 0x26e40ce446f92b2 0x12164e0819c88f7 0x672243c18b10a5) (w 0x2b740ce448d941e 0x12b60c58a7a8943 0x1eea257c4e90a41 0x62c5b644cd8316)))) (q (q (q (w 0x1346528819c899f 0x67226ac8470339 0x27ac0ce44d9968a 0x13ce443819c89e3) (w 0x67227ac4e90a2d 0x2f040ce44f796c6 0x13ee592819c89f3 0x67227ecc510339)) (q (w 0x294c0ce45019076 0x14365c7819c8a17 0x672287cabb0339 0x30e40ce451193ea) (w 0x14563e7819c8a27 0x209a28bc18b0fc9 0x322c0ce451b8316 0x149e0c58ab88a43))) (q (q (w 0x1b4229ec4e91365 0x13a43a0453f8316 0x150e685819c8a83 0x34ca2a2c18b12dd) (w 0x13a469c455789d2 0x15e62748ca28aef 0x15622bdc9410339 0x280c0ce455989d2)) (q (w 0x16362748d668afb 0x67201bc18b006d 0x13a43f143bb8776 0x168627486948b33) (w 0x25922d7cac90339 0x13a43e845b389d2 0x1816323819c8b9f 0x3062307ca1d0339))))) (q (q (q (q (w 0x13a457e46118316 0x158e0c585628c27 0x67230ccce30339 0x193c0ce463f94e6) (w 0x1936428819c8c8f 0x672327c99d0339 0x2d5c0ce4667902a 0x1a760c586c48d2b)) (q (w 0x28d2357c18b1101 0x62c3f646c58316 0x62c1c546cb89d2 0x171e2e3819c8717) (w 0x2132292c4e90a49 0x13a468046d189d2 0x1b56520819c8da7 0x21a236dc99b0339))) (q (q (w 0x7840ce46ff89d2 0x47608e819c83c3 0x672382cd210339 0x296c0ce470d921e) (w 0x43e0c5810e8e43 0x672018c4e90061 0x1a40ce44a38946 0xae60c582b880d3)) (q (w 0x6720ccc18b0331 0x62c5a144d389a6 0x1826304819c8e6b 0x6720aec4e902b9) (w 0x14e40ce4117822e 0x18de31b819c8a73 0x22ba057c0af0339 0x13a40a3473d8316)))) (q (q (q (w 0x9e60c58278828f 0x19c2165c2cb0339 0x13a408c46718316 0x9fe13f819c8233) (w 0x1f1233ac6750339 0x4ea39fc18b09d2 0x67209dc4e90316 0x1aec0ce418b835a)) (q (w 0x77e0ef819c835b 0x1bca0cec3150339 0xeac60443158fb2 0x1aee5da82aa89d3) (w 0x19f437089c90e11 0x238c15547418e02 0x1d2628183b88e8f 0x1bc23b6c32d076d))) (q (q (w 0x147a3b9c6e5097e 0x147e2c58589094a 0x1dde3a6839f0ead 0x144205cc0b90255) (w 0x4a23c2c5c7084a 0xaaa052c0a5020e 0xf4436741078d4a 0xbbe25582ee8253)) (q (w 0xaaa255c52f0999 0x123c1b74791910a 0xb841f6846a86df 0xdc4235479b8536) (w 0xe041d3479d878e 0x130c15543818536 0x1e8668f82aa8987 0x10c23d1c88d0555)))))) (q (q (q (q (q (w 0x129c0f084f703b2 0x10c65dc82aa83b3 0x12523d2c4c50555 0x1f8415547a785ca) (w 0xa260fa82888f67 0x1b7a3ddc269050d 0x26ac5cc80f30732 0xe409c8845035a)) (q (w 0x11145ea41ad84f6 0x5c222c63b0c22 0x14ec0d68499084a 0x2aac07983f307e2) (w 0x139200bc3c31552 0x48c2dd81950106 0xb5c11788390152 0x160c179800d13b2))) (q (q (w 0x240028499094e 0x2dc1f9887507e2 0x2aac63d83f50072 0x278c422800c8107) (w 0x165426e8b03040a 0x4e463d8083180e 0xfcc55488751556 0x1112041c3c3016e)) (q (w 0x29d40b6852d0932 0x14ec13d89d9002e 0x2aac01c80f307e2 0x4e41fa83c31552) (w 0x19404e40178106 0x81c6024083840a 0xe400b8083001a 0x2aa41e18aab10ea)))) (q (q (q (w 0x5e22783f30272 0x253c03e85930c75 0x25dc598809b00ba 0xfc400b813904c2) (w 0x2aa41e18039089e 0x2ff435f407d829a 0x2a6c16b85b501e6 0x276453a8497029a)) (q (w 0x1f41038b2f1682 0x20c1f883f5029a 0x113c55483c30072 0x125c5e6407d8272) (w 0x113c01c8083040e 0x8435540a98272 0x26c08f805d01be 0xe409c80a91662))) (q (q (w 0x2aa443a807d0786 0xfcc1fa8017053a 0x20b43d140a9889e 0x2a6c1d584d701bf) (w 0xa7443a807d0152 0xfc41f98aa90786 0x28e203ec44f07ea 0x20d454d868b0ace)) (q (w 0xe404187f907e2 0x21d41fa829d0786 0x4e42278aa907e6 0x1acc04040a980fa) (w 0x26c08f805d16e6 0x125c5bc409b813a 0x21d401c80a90136 0x5c09c8aa90786))))) (q (q (q (q (w 0xfcc1fa807d053a 0xaf45454017889e 0x26e468875e80fb 0x2cba054c6bb165d) (w 0xf441dc411f91a2 0x118c3d3829c832b 0x6b61648abd0932 0x13ec16d8a9b1019)) (q (w 0x17e40d0422f8932 0xbce196839c8343 0x2fc1d643ab8fba 0x2d4205fc0dd01ca) (w 0xee6129824f1762 0x8821f9c4b50555 0x1c42110c5491502 0xaaa222c27711ee))) (q (q (w 0x14a415544b7896e 0x13764e982aa89af 0x1ec2b3c94f0d55 0x131426e45839552) (w 0x164e59780070d12 0xaac6a987f5175d 0x165633e861703f6 0x7545d786ff06bd)) (q (w 0x14c1fe806d0b2a 0x2cbc01080ad0baa 0xe8a029c0070b26 0xe8e2ea84e7003a) (w 0xe8c00e88350725 0xd54062896301a2 0x15821c9c0ad0d06 0xe8e3418691106a)))) (q (q (q (w 0x112c24881fd06d5 0x10ac2a986930d1a 0x7541d182550596 0xdd45d7867d165e) (w 0x26ec5ac836306be 0x2b42c98355018a 0x1c15543a38d0e 0xcac1cf8b9e87fb)) (q (w 0x89465c80530d22 0x75425d868b0d1a 0x1a1c2c98683018a 0x139c1d182e9165e) (w 0x158600382ab0726 0x1b3419587cb00a5 0xe8c19d84e705d2 0x14e2b08d530726))) (q (q (w 0x1734597814b0c2d 0x201432c826f0d0e 0xe8c2c98053054e 0xe4c273867b0cfa) (w 0x14c03d881a80a7 0x139c2c983a30676 0x14e2b08d530726 0x52e03d87cb0649)) (q (w 0x1bcc377852f11a1 0xe4e2188b2e864b 0x7401087e71186 0xe8e00380ad01a2) (w 0x14cc218c0070f49 0x33c0358b2f0bc6 0x662035c0ad0746 0x1e7c377821f119a)))))))) (q (q (q (q (q (q (q (w 0x2cbc15584c51772 0x1c068801d0fce 0xd8c1ba8b590036 0x144a0ccc06b015a) (w 0x66406781770156 0x1ae056806b06be 0xd7c14d81af1711 0xcec14e40ab86c6)) (q (w 0x2cc08282cd127e 0x2ac01084491186 0x1ac22481770042 0x1aaa010c027015a) (w 0x840a683c3019e 0x8602980ad0036 0xc17485830655 0x17448f812480d7))) (q (q (w 0x4e400185831552 0x15c09240ab889e 0xddc055404d809a 0x15e0358b5906c6) (w 0x161c02681611a61 0x258c02b80c5165e 0xd8c1bb8b5900a6 0x34c2035c0ad0042)) (q (w 0xcaa055cb2f148a 0x1ac05540b39b26 0x14c0108057018a 0x314059406b815a) (w 0xba4056805300ae 0x2a92010c02100d6 0x1ae1e082e91b26 0xaec160830d1551)))) (q (q (q (w 0x1ac09c844f100a 0x3fc227813280d7 0xba403583cd01d2 0x1ae0108053018a) (w 0x161c055c1611b19 0x20ca059c13301d2 0x534375412594c2 0x144c108874104c6)) (q (w 0x9a4074843b165e 0x14042f48553091a 0x13402480ab04aa 0x2cc09c844f14ea) (w 0xdd41bb80070a5a 0xa64158829b01e6 0x26ec5ac835f06c6 0x3cc1aa829f072e))) (q (q (w 0x2ae0a6870a809b 0x2ce5548d31165d 0x2ca0ccc8ed050d 0x14c062806b009a) (w 0x84056802901a2 0x5ec1af8618809b 0xa4026817f02fa 0xe5a035c0ad0042)) (q (w 0x5f4407817b0d4e 0x207c1ad40b382fe 0x5f40bd81110e0a 0x28c511417b82fe) (w 0xd2457a8af711ba 0x3624007817b15be 0x95434d8d1d165e 0xd54355814d0166))))) (q (q (q (q (w 0x1ac0bb801b053e 0xa4068804d004e 0x31405680530042 0x8667282aa801f) (w 0x1c0a013c74b0f1d 0x9dc3704029871a 0x1eac387404d888a 0x1ae3b6832280a7)) (q (w 0xaaa051cbc9020d 0x141401340ad8062 0x13fa013c3370606 0x35cc15540b38c0e) (w 0x7542628c3e81a3 0x11d41554107965e 0x17dc0f886b908aa 0x133c21784930b92))) (q (q (w 0x7fc15c836d06ce 0x1b8a0bdc891076e 0x754535417d8fe6 0x16dc148828d165e) (w 0x1b220bfc6e308e6 0x181c31b41f1885a 0xa341de41ff8592 0xa2c21642b1851e)) (q (w 0xa2c20442b9851a 0x15ac15842bb851e 0x2552158c6e30cfe 0xa4638f8291051a) (w 0xa3414587930e31 0xa341458792861b 0xd6e1648c7e866f 0xd7e234848f0a69)))) (q (q (q (w 0xce21b3c26f050d 0x1e34389436d80c6 0x19fc0a684b7000e 0x1b8c38c86fb0d92) (w 0x5fc1ad871c871b 0xe8c19b87128747 0xcde1c6871b0e32 0x14541dd886102e5)) (q (w 0x13220b9c2c905ce 0x206c1d9829b07d2 0x5f4036806f0c42 0x1c9433f86c903fa) (w 0x740b9871d0522 0x14b439186fb0e26 0x1c7c19b85330e36 0x5ce38f830d0e2a))) (q (q (w 0x1c6438a852d0575 0x2bbc2368ba282fb 0x26b463f82919afa 0x1c4c25182e70746) (w 0x19fc0bf82b90e3a 0x5f439186c902e6 0x5f60ff818a82e7 0xf5c209417f88ce)) (q (w 0x231c6688c768317 0xae6164898b0a1a 0x5ce0b982b10e2d 0x320436484bb0e3d) (w 0xe84391864304aa 0x1c545b882bb0732 0xa3e2ce828f0516 0xac638d84c50d91)))))) (q (q (q (q (q (w 0xaac0b985650dc5 0x5cc38d852f0562 0xaac29887148563 0x3a4473417382e6) (w 0xaee062800f0266 0xac438c828f02e5 0x1c0f8871282e7 0xa34145867f02e6)) (q (w 0x7c61a986da82e7 0xa2e22f821902e1 0xac0b882eb09e1 0x12cc0c08b8d08e2) (w 0x21d4271402b8592 0x1c2b28294851b 0x270c080428f965e 0x11bc31f4101879a))) (q (q (w 0xac616484d8852b 0x4d2186c5d1152d 0x196c317433790fe 0x2a5c5db438d965a) (w 0xe1c1ce43a18ec2 0xc3453c43878556 0xe8e3e585e6861b 0x14e43be8ce91789)) (q (w 0x3f418a86f301d2 0x14c43a243b3965e 0xfa60f58286877b 0xa3c1de82ab107a) (w 0x19bc379868d01d2 0x3f43858373062a 0x1d7a1d9cb2f0766 0x355c1558063006e)))) (q (q (q (w 0x1d7a204c79f000a 0x506337868d0282 0x2cba1d9c3b30811 0x1e24138826519d2) (w 0xafc68b82c905b6 0x165c1b082190776 0x9961de870b0de6 0x140c2cb81950909)) (q (w 0xafc16d878904e2 0x1c2c68b83610432 0x99459683bd0de6 0xf4436241959aae) (w 0xafc138874884cb 0x1e241b082190e16 0x1b3a1dec6f3191e 0xef40ed875f1ade))) (q (q (w 0x8641d983cb07a2 0xef638585ab06c2 0x2cba204c5ab0e15 0x2444597442d8cae) (w 0x10bc03f8b6a885f 0xecc004800517f6 0x10b621686f3165e 0xef46b581950f21)) (q (w 0x5045968946885f 0x1b41ff82a70842 0xb9c5b58d1d1256 0xd7421687cb085e) (w 0x5061de83b30012 0x50408c88e70f21 0x4660ca83bd0766 0x2a20a0c40f165d))))) (q (q (q (q (w 0xef46b58119032a 0x65637a829c8153 0xece38582710de5 0x4d21decc6f165d) (w 0x1a34597842d8cae 0xb4c0e6895c885f 0xa7401c87ac839b 0x71422f8a890c6e)) (q (w 0x24290888502c6 0xaac06682190482 0x943998c5f0486 0x2a44c28005006e) (w 0x534597841b0c5e 0x345c346870b0ebe 0x135421e84f8838b 0x534636838a887b))) (q (q (w 0x112621e857c888b 0x11243c484450e89 0x95412086f3165e 0x1d7c34680a90ea6) (w 0x1156066870b0432 0x287a1d9c3b30f11 0x42c47e82bd09a2 0x584216410b875a)) (q (w 0x94399810b01c2 0x134c01b8b2f1a2e 0x1d7c346870b029a 0x261405b83b3019a) (w 0x11540e28269000a 0x148428d40378152 0x29409183d10c0a 0x24217816100ca)))) (q (q (q (w 0x1c2c0a680a90ea6 0x1bcc05b875f0d1a 0x26a422a81c504d2 0x71418a8745006e) (w 0x1124120403788aa 0x194451d87448217 0xde346870b006e 0x16fa000c1730001)) (q (w 0x5cc2e0412382e6 0xaf60b983e6838b 0x177a1d6c1730bb5 0x5cc2f043b382e6) (w 0x10b60b985b887cf 0x3aa217c173113d 0x5cc1f040eb82e6 0x11260b98c7287c3))) (q (q (w 0xe6a22ac1731841 0x5cc087439b82e6 0x6ce0b981b2821f 0xd2a0b9c17302f5) (w 0x14ac0dc417b897a 0x18603080f28373 0x9a18dc4b90635 0x347c4a540278a7a)) (q (w 0x1c365874488db 0x6c410d824088e3 0x27a460e83db0306 0x743cf8885032e) (w 0x6c63a9811908e2 0xc5410dc3e90269 0x1a3407480ff06e6 0xba438586ff165e))))))) (q (q (q (q (q (q (w 0x1d4c08c81b10be2 0x18bc3e588f48233 0x2cbc074868d0836 0x3104256862a8363) (w 0x1bbc383866b04a2 0x94659780ff0622 0x16b4134858b04ed 0x1c0c037817284ef)) (q (w 0x5ce30f87090cfa 0x107c40d832d04ee 0x14cc1288515064e 0x13c02a80f305d2) (w 0x113c0d884bb0782 0x946597833b01fe 0xaaa0b9c4bb02e5 0x113c0d884bb04a2))) (q (q (w 0x1c597833b01fe 0x6c445e83268363 0x6c619d82e9009e 0x20d431284db1065) (w 0x7ec25642519a2a 0x754378866d0c5a 0x94659782510556 0x19f437081bd0cc1)) (q (w 0x201422782510c3e 0x14545188a3d054e 0x1641c783cd000e 0xf3c19d8991117a) (w 0x19aa02cc2e9165e 0x27720dec6650f4a 0x20f4128c6ef098a 0x13720dec0f3037a)))) (q (q (q (w 0x2cbc22781bd020e 0x18a40208632820f 0xc0fa81fb0396 0x1f9c090877a837b) (w 0x20fc3bd41218a66 0x94409082ab098a 0x2cbc0798007037a 0x264457a88bd135a)) (q (w 0x2bc4a641218006 0x41c1f885830242 0x1b402c88dd15ea 0xe3c45e8991154a) (w 0xcec00380090006 0xba41e683d1079e 0x187c19f817280b3 0x1b1c552807b015e))) (q (q (w 0x16438582e90e06 0x17416080948243 0x15c2c187cb100a 0x48409c8aa9089e) (w 0xf3c19d80090006 0x1f2c65e405785d2 0x20143fb83c30b06 0x240018139089e)) (q (w 0x25c0e881c2812b 0x52c02e82c100b6 0xba403d87cb0746 0x8c153806a80b7) (w 0x221422380070556 0x1cf2011c8ed165e 0x6041c2854d0fce 0x122424682d50966))))) (q (q (q (q (w 0x1440118c7f0a96 0x1c1f8805b138a 0x15c04a805907a2 0xba41e683cf0676) (w 0xf743394023852e 0xa1c3ec826f0fae 0x19345de818905ea 0x1e5c16282c7127e)) (q (w 0xa9c28a8323110a 0x144597810711da 0x594003800900da 0x8c1fd89c500f6) (w 0x25402c800f052e 0xf341e7833b00ae 0x1ec0cc402385d2 0x13cc402804d154a))) (q (q (w 0x15c04a80590046 0x8e17483cf0676 0x8c02782e90f31 0x98c42c86f280a3) (w 0x264c18288f480af 0x8c07f81b10012 0x114c5ce842480b3 0x1440278059053a)) (q (w 0x6c400480ff1326 0x1c02b40598046 0x234c02683d101d2 0xafc10880550a2a) (w 0xc9c182829d06fe 0x144174804f00b2 0x6c400480ff1326 0x106c31640578046)))) (q (q (q (w 0x14b43d4805b8d16 0x15c1c7881704e6 0xa741bf82bf0422 0x2cbc0798797060a) (w 0x234c02c8515064e 0x6c44c9844f00a2 0x3a402a80ff009e 0x1c17480090046)) (q (w 0x14629880f28047 0xff202ac2551901 0x2ee459740579772 0x18a420d868680b3) (w 0x18d420d869280d7 0x25e5768614812b 0x25c20d8aed0cb1 0xcb4597806b012a))) (q (q (w 0x3a407f88f502aa 0xba4004838f0dfe 0xaec08c40958046 0xce434682ab110a) (w 0x8c00383b100a2 0x2c0204bcb2f012a 0x1b8438883e3031e 0x25401180970e16)) (q (w 0x1b2c0794095889e 0x41e2a082aa812f 0x1bfa08cc0070f3e 0x48601182e90012) (w 0xe7204ac09501fe 0x59403580bf0906 0x10fc1c7844f007a 0x9042208c7f1452)))))) (q (q (q (q (q (w 0x60c1148b3d045a 0xc2c285890b46 0x1b4407f80e9165e 0xdd414c879d01e6) (w 0x3c069832b08d6 0xba40118095078e 0x23d41968121009e 0x1e6441540238242)) (q (w 0xba4090804f0046 0x155c1554023812a 0xf1c3ce8612807b 0x2fe5c282aa812b) (w 0x34e5978c7f1771 0x5dc0118c171a9d 0x1c42090c9c30046 0x52e3498765029a))) (q (q (w 0x2d20aac6d30695 0xce1a0849b0066 0x1d6205ac437099d 0x213c5114173899a) (w 0x6263c184b50f12 0x152c31b89950eb1 0x1b0a0ccc29f0732 0x66440b81090a3a)) (q (w 0x66612382a7053a 0x1f740cc8b610885 0x10cc0c48789109e 0x66653489b48313) (w 0xaaa0d8c7e70555 0xb9c09041bd9066 0x253a0e5cc1d0387 0x84611283491826)))) (q (q (q (w 0x8440d480ab0d19 0x83431d40ab9552 0x2e8c56a40ab8156 0x8a629781e48423) (w 0x8b639484b90ea5 0x94613d8aab0a3d 0x3282131c1550e5d 0x23cc5974273840e)) (q (w 0x93c1298d0884ef 0xa662cd8700849f 0xa7215dccf5165d 0x12ec14040bd817a) (w 0xb1617184208583 0x1d6a163cd2f0555 0x69c06142e3924e 0x69e10682808187))) (q (q (w 0x4fc33d42e99a82 0x12e423242f58cbe 0x2ae0558c968657 0xb8a19fc3c5057d) (w 0xbd466743738986 0x105a17ac0310aca 0x2ad42364385893e 0x7f45ee877c871f)) (q (w 0x17ac16c43a383ea 0x12c0f240018002 0xb2c502864c83cb 0xf062b1870085b3) (w 0xaaa1e7ccf90555 0xa6449943db8a7a 0x15ec28182de87bb 0x92c29687c106aa))))) (q (q (q (q (w 0x10de1f88668882f 0xb7a21fc2c90619 0xcec36d42df8486 0x12e1c5804a888f) (w 0x21c2023c0470dd1 0x114e2ce8b2f0406 0x11b66128d1b1901 0x3132238c1910ebd)) (q (w 0x12a445a842b06f2 0x1ec43a6406580ca 0x120e05485f088eb 0x12263a88cc30a35) (w 0x1d5c33983d90a35 0x14b42ce882d0dee 0x90c144448d81e6 0x52c4808be08513))) (q (q (w 0x35cc3d044938cfa 0x33407e8aa28937 0xb8a259c3610432 0x277417144b58d3a) (w 0xe761c4839c896f 0x82225ecd030ded 0x2e040b684af0306 0x5b624c84f506f6)) (q (w 0x14a43ab8a750979 0x69446b8ba28307 0x1b4c0c182aa895f 0x4d407d88328307) (w 0x1eca25ecb2f00f2 0x60c261c311087e 0x12f625e8c47097a 0x3cc06189b114e9)))) (q (q (q (w 0x1cec26144bd897a 0x1cec6238183097a 0x119437b4183897a 0x74e0e980a4897b) (w 0x1bda0c1c20d0305 0x14f426644c389ae 0x5b2261c6d30986 0x22a4143866304d2)) (q (w 0x1cac37e81b703d6 0x292c261885f165e 0x133e0c1872b0e6e 0x133c268cbfd165d) (w 0x299c46644cf8986 0x1b9c26bc48707a2 0xd6420c86d30dd6 0x1ebc1fc44d981e6))) (q (q (w 0x2e042c5861506fe 0xa1c134826f02da 0x1fa403681eb00de 0x2afa0b6cb2f0932) (w 0xe0c2578c3d0356 0x2b5c20080c50852 0xe7c2438b1907a2 0x1c0c38783dd0c82)) (q (w 0x3cc2ec84d902da 0x130c2ce84990b32 0x754378416d899e 0x1fa403a8ac086ff) (w 0x277c06480cb07aa 0x1e04358839f1632 0xd64597888d03aa 0x5b41bf80fb01e6))))))))) (q (q (q (q (q (q (q (q (w 0x5b626186d30306 0x1be437586e70ced 0xef43c7438382da 0x22409a43dd8e1e) (w 0xfe659780898692 0x1fa4643806d1716 0x1d92267c35901f6 0x133c381859d077a)) (q (w 0x1e0a267c6d301e6 0xf7226cc709077a 0x114c2ce8383099e 0x2e8a0b6c4c302da) (w 0x13321c1c1a50e1a 0x13440c186e50e4e 0x14221eec16d087e 0x1c3459d443f88b6))) (q (q (w 0x1c0de44c3834a 0x133e59f8546837b 0x126415c82c90f4e 0x2cbc0de84c10de2) (w 0x133a0dec3dd02da 0xae615c82c9068a 0x19b2267c8bb143d 0x1304446878118d2)) (q (w 0x2aac246c48d099a 0x3cc59784cf054e 0x235c102861889b7 0x287c2528a4709c6) (w 0x123459744e7887e 0xf740de82b901e6 0x1eec269448d82da 0x328452381f5053a)))) (q (q (q (w 0x9440d286190f9a 0x136c27382a7091a 0x5b41ee82b9037a 0x16c3128a38891b) (w 0x15ac24683490836 0xae40de8b2f01f6 0x1ea202dc16d07ba 0x16c38787090a5a)) (q (w 0x5b459780f30572 0x16e0de856b07ba 0x1cac39c81270a6d 0x1ce41388737077a) (w 0x16c0c186e50dfa 0x45c2a18210824f 0x45e164800905d6 0xa7415384590869))) (q (q (w 0x45c2d7821908be 0xb244c589f70c0e 0x20cc3578b2e837b 0x49c0de86f90de2) (w 0x13621eec16d00b6 0x1ea222fc7810a5a 0x1114416448d9052 0x1902246c48d077a)) (q (w 0x14b426644d3818e 0x754246870f09b7 0xf740798b2f08be 0x16c09381bd1032) (w 0x3341c0405b82da 0x2a5c324829d010e 0x90c12589d50652 0x10ec61b8c130d52))))) (q (q (q (q (w 0x51c2f388e10b62 0x1d5c380880718ee 0x1d5c3a686390932 0x1d42093c599010f) (w 0x3cc59781270a2e 0x49e0c1805b0e52 0x5b639d8a390ea1 0x1ca400381270572)) (q (w 0xdba093c18300b6 0x1c0b782b98a0a 0x18e4374875704e2 0x1d6407987570e9a) (w 0x5bc0de816c82df 0x60c3948007024e 0x166202dc05b0e02 0x1192093c499095e))) (q (q (w 0x29d400b8127111a 0x60c31d844f0f9a 0x16c0a6853b1552 0x2fa4225802682db) (w 0x934006849d040a 0x3341cc80e10486 0x21415c84e2804f 0x2dc066834901ba)) (q (w 0x2dc0138b8b05be 0x304c09c82250ace 0x3cc1ac853d0692 0x52c28283c30446) (w 0x52c13887a314ea 0x5b46a080fb0a7a 0x113c554853b029a 0x1b4c02d81830c76)))) (q (q (q (w 0x49c3d48c42804f 0x1b4c59787cd002e 0x215438140858a7a 0xa64042871101e6) (w 0x2aa429d86d3004e 0x16c0c1863b089e 0x5340de80de804f 0x16c31d8007004e)) (q (w 0x1ea438440858306 0x214387852d037a 0x3cc5978027000e 0x9e0c1805b0c76) (w 0x1b9437b832b0de5 0x2ed413c405b8dd2 0x47a06ecb2f010b 0x37e68187330af2))) (q (q (w 0x372070c52903d9 0x1d4c3a6816d8666 0x37c36987290eae 0x16e369802700b6) (w 0x2cba06fc22d0555 0x6a425e416f804a 0x60e01386e90de6 0xf5406485ed172d)) (q (w 0x121c58c807500ee 0x7540798d6f0fd2 0x1d7c35a84cd165e 0x6f636980fb0622) (w 0x9c0de81a90e7d 0x16e29e818300b6 0x1d4c0d4853d0e7d 0x3ca02dc02700b6)))))) (q (q (q (q (q (w 0x6a41ed41838bba 0x9c0a6875f037b 0x1bf202dc05b0da6 0x63c266422583da) (w 0xaaa116c6e10e02 0x9c38586d3031e 0x1c2a02dc05b07ee 0x340c379422d845a)) (q (w 0x1ccc0138753049b 0x5b43754279804e 0x5b62cb86e50dee 0x3ca14ccd030e6d) (w 0x5b414c82b98a5a 0x1d3466c80dc82db 0x3762cb816d0eae 0x2cbc670803b1909))) (q (q (w 0x374375833302de 0x37425c84cd0972 0xec69e811e8077 0x1e34597403b81ba) (w 0x1ca437480df02db 0x9e401380dd0076 0xcf4228802c8077 0x9ac0d985bd005b)) (q (w 0x1d4143842d04da 0x2cbc28d80c903fa 0x14c3f5801301e6 0x16743b786bd0ec6) (w 0xae40138d171066 0x354432840138e76 0x260c2bd8043018a 0x11ec16e869512ce)))) (q (q (q (w 0x107c0c989cf01e6 0x23142a184690422 0x14344fb85f105d6 0x10e3af80370592) (w 0x1e240218a390ef9 0x1c37989bf077a 0x14e003811e8087 0x16c013811f0085)) (q (w 0x10e009803b000e 0x4c01d80530ea5 0x1c42009c0270086 0x136c079403b97fe) (w 0x1c3c3708701031e 0x4e01380130e16 0x20b40f640439a82 0x15ac0a6863b0ebe))) (q (q (w 0x14ec00980270086 0x2f407340438026 0x18dc16486951586 0xd0c0058162817b) (w 0x1d7c416811e81bb 0x1c009814d004e 0x36411240438086 0x1c3c29680270e16)) (q (w 0x65206fc0f30086 0x253c14580cd016e 0x18dc05e8193022e 0x113c09c808f01ba) (w 0x1c0c55483c30592 0x4c021802700b6 0xfcc384401381be 0x1c3c385852d0026))))) (q (q (q (q (w 0x9c079804301b2 0x5241ba8a5e8027 0x16841bd8977053a 0xedc1e88428804f) (w 0x275c0a383350b52 0x156424c82b30b1a 0x34fc4158a968087 0x3a40138043180e)) (q (w 0x15942ac828f0932 0x83437240278026 0x10a2021c02707b6 0x12640a383f10b52) (w 0x16c4d1873880b7 0x188c0fd84ad0cc6 0xf6c0098b2f098e 0x60a02dc043004e))) (q (q (w 0x162c606859f065a 0x1264603882b152e 0x3ca06cc4c70e6e 0x9d447981230196) (w 0x3dc350872d165e 0x7ac09a813701f2 0x1cac06c8739107e 0x16c59784c70e6e)) (q (w 0x4c01383db0086 0x1b9407086f6804f 0x4342d240438de6 0x1bcc14780310cbe) (w 0x1b9437580430b5a 0xa02018c0270de6 0x10e3c384b90a7a 0x10c29481a70061)))) (q (q (q (w 0x2cba021c031004e 0x10c39985790582 0x682013c031004e 0xe94362857107c2) (w 0x1bb42198b2f004a 0x20cc37c84cb0dee 0x4c0d680f30dce 0x19c2018c6eb004e)) (q (w 0x3384021c1fd0c16 0x16e59784b90666 0xb2437580310de6 0x17401f4031804e) (w 0xbb446286330afe 0xa1c2d781f503f6 0x2b0c21a8283032e 0x2af420a829d08b2))) (q (q (w 0x6b4164898b0776 0xfc1a682aa807f 0x2cbc2af8271098e 0x9201fc1ad0f1e) (w 0x32c09b40d98a5a 0x228c09a80dd88aa 0x4d206fc079048a 0x1dfc36080df0d1e)) (q (w 0x1e406c818d0abe 0x3cc018803f165e 0xfe0138013035a 0x1e43c383330085) (w 0x2b0c5b48a2e8087 0x3a459684a107e2 0x4d416489730776 0x4c07980d90f1a))))))) (q (q (q (q (q (q (w 0x323a06fcb2f00f2 0x37c07980d90f1a 0xb245978bb50086 0x10e01f8031004e) (w 0x2cbc3c6882d11a1 0xc4021803f0ebe 0x228c06e81328063 0xa7201fc28703d6)) (q (w 0x6bc561801f081a 0xf445b486a3032e 0x18dc36c891d0cc6 0xfc06282c90776) (w 0x90c12582450c8a 0x1ce4201839f04e2 0x2cbc39686a10e6e 0x1ce40798727184e))) (q (q (w 0x4c55e81ad0822 0x1cca00fc6e50592 0x1a8a01fc727023e 0x5845b480bd032e) (w 0x96c1858d3b07e2 0x2cbc39981a90776 0x1ccc2d682c912e6 0x1cac00f803f0822)) (q (w 0x9c01880130dca 0x10c20b86448087 0x1cdc079839f007e 0x9c018872b003e) (w 0x12640cf8914803f 0x902013c02305ce 0x24d406a83ef1a8e 0xc8c0e58601054e)))) (q (q (q (w 0x9c1738349169e 0x1fa018c02318fe 0x3a45b586ff000a 0x8c17386330836) (w 0x26bc32a4005965e 0x141a480310472 0x9c3c78c5701e6 0x1e2c0e540058dee)) (q (w 0xfbc026882e8063 0xfe2018c03107a2 0xfbc21081cb01d2 0x40201fc02705ce) (w 0xe7c018803f0252 0x55c011802701e6 0x2e4c080403f85ce 0x1aa021c6eb04e2))) (q (q (w 0x10840e580e90692 0x1d94597804307de 0x140ab8027007e 0x7c009802305ce) (w 0x1c0de8786800b 0x1bca01fc005003e 0x21742e7404391a2 0xb9c05484830dfe)) (q (w 0x14a400388d10046 0x7c0028b2f007e 0x20ac0e540058026 0x1b14079403f833e) (w 0x7c002835a8153 0x9437e40058026 0x2cbc1fb8ccf003f 0x7a06fc00501bb))))) (q (q (q (q (w 0x3cc29686c70abe 0x4c06f81ad0e22 0x37e002870f0dc2 0x1c0c13e802901e5) (w 0x305a014c00501be 0x3cc00d839f0252 0xa401187030e1e 0x2e42002c0050026)) (q (w 0x2b0c5c6802b0302 0x101c1708197035e 0xa616483bb1512 0xae0d681dd0e21) (w 0x18ec0a6882d05d1 0xfbc0e540df800a 0x386173834902ae 0x39e15383470645))) (q (q (w 0x11ac007802f0115 0x39c1f787c30242 0x4c06f808b85ce 0x2aa422783c30272) (w 0xefc1af40df800a 0xfac1f884270296 0x256a086c44f07a2 0x125c1588bcd159a)) (q (w 0xb24562802f0446 0x2f208fc1ad02fa 0xb24014819712e6 0x1214355811f0053) (w 0x4e4009810d16d2 0x2aa42278d410786 0x2f606f8005029a 0x4e4009808b01ba)))) (q (q (q (w 0x1455483c3089e 0x157c05582aa8117 0xfc4213871106c2 0x1c3c079852d07d6) (w 0x3cc296802a81bb 0x37424280ab0e1e 0x2f422786e10e06 0xa400280130116)) (q (w 0x3745b48485129e 0x113c37081390026 0x2f400287030786 0x22c1648c7f0116) (w 0x2ff41ed40058026 0xa60028bc9165e 0xae0028bc907b5 0x1bda045c39b021d))) (q (q (w 0x1e456340ab8336 0x2cbc39b87871172 0x14f4056844e817b 0x3760ea8780815b) (w 0x94419082b50839 0x19b45d985030bee 0x9bc27a85890b8a 0x37e2ce826904da)) (q (w 0xda414e8a310929 0xec433682bd01fa 0x9dc143410d8ade 0x180c08683df0766) (w 0x86a08fc02313ee 0xa741ae8a5f01d2 0xbec06f811f056a 0x262c36285dd07a2)))))) (q (q (q (q (q (w 0xb344fb8603073e 0x107206fc5a10046 0xc8415b83e10bf2 0x20bc1cf859d0bba) (w 0x37c3c182710a0a 0x9241228b2f03aa 0x7d41b340df81e6 0x112c15b84e5021a)) (q (w 0x1774181832d05f6 0x16841cf859d0d8a 0x29fc0ea86030f06 0xdfc4fb802301be) (w 0x37606e82cd01e6 0x1ac206fc1d50ed1 0x223406f80dd03aa 0xa4002802b110a))) (q (q (w 0x75405640298026 0xa601480051886 0x1c2436384c10275 0xa601480050e1e) (w 0x183c14e8067061d 0xb44270845907de 0x290c23f832d091e 0x189433981f5070e)) (q (w 0x1e410788c903de 0x337c37b8b2f1172 0x307c39b87810ec6 0x337c155841901e6) (w 0x140148a75183e 0x694339402b8026 0x1e43d388c91056 0x143c3538b2f094e)))) (q (q (q (w 0xe2409b40ad9316 0xbc3f7808081bb 0x11fc04188a705a2 0x17d410e81870d4e) (w 0xf441f085c302c2 0x2464367810f0caa 0xe1c196833101ba 0x7bc33981f703f2)) (q (w 0x83c03c86251192 0x2b43c78b2f1172 0x337c35e876f0866 0x262c60f87370f02) (w 0xa4079802b0556 0x1d8c66f8a750026 0x307c05e8005183e 0x9bc092402b800a))) (q (q (w 0x337c37b867301de 0xe0c27686008107 0x8c04183f1090a 0x2f65428156815b) (w 0x20c05e83ef151d 0x1674056878f04e2 0x10643c08cdf0dee 0x337c00988b91472)) (q (w 0x1802041c0050f02 0x2b601183bb13ee 0x1804115806d161d 0x31543c783f1090a) (w 0x2ac3398b2f1172 0x8c05680830f0e 0x29d401480130056 0xae00287630dee))))) (q (q (q (q (w 0x1be402683e50825 0x1392041c65f19ca 0x1f40718165011a 0x20441d38459127e) (w 0x168a046c3ed1056 0x2f4c046899306ca 0x8f411f8237026e 0xaac05882150432)) (q (w 0x20cc0418b2f00f2 0x1b9401580290026 0x20e00287730dd6 0xaac51983350d2d) (w 0x10fc14f84df1a7e 0x1c3430784c308b6 0x1bac37283f1165e 0x20c41980210ee6))) (q (q (w 0x143b980130052 0x1bcc19986b68043 0x8637286eb0042 0x2cba041ccdd0555) (w 0x23633480ef0426 0x36403c883d03e5 0x140418005165e 0x2ae00284d10a5a)) (q (w 0x7d422d84df087d 0x1c3406c877f19aa 0xfc40d280050c1e 0x8407980ab0026) (w 0x14b404180290056 0x1401580f3165e 0x20c67284028107 0xac079852d000a)))) (q (q (q (w 0x14b424d800509a2 0x20e015800501e6 0x34a2055c52d0e8d 0x3cc0558cdd0f1a) (w 0x840158005165e 0x6ec56340218106 0x342041cb2f156a 0x18ec0a6882d097e)) (q (w 0x8600280211886 0x3cc055c52d07f9 0x2f637881d5015b 0xa1c08d83a315c1) (w 0xd1447080ef04de 0xfc4415866d08b2 0x27a430140d18996 0xf2c250836108b2))) (q (q (w 0x10fa06cc023104a 0xb7414e8bb3054e 0x162425284a7055a 0x9a410d40df8b16) (w 0x34406c80e901be 0x18b2068cb2f03aa 0x2cbc29385dd19b6 0x19b4242860303aa)) (q (w 0x9c436283d107ca 0x2ac06881d50f06 0x3cc0118005017a 0x2b401040ab8026) (w 0x14055888d0056 0x2ae010802b0052 0x2b205ec9b101e5 0xac0108005110a)))))))) (q (q (q (q (q (q (w 0x12cc2b3402b8156 0xf0c227808f0157 0x8401180290056 0x2f438740138026) (w 0x1438484c112c2 0x2a3a002c0130d8e 0xffc2cc40138832 0x155c1c94021800a)) (q (w 0x860108bc9000a 0x1b4c014c0050079 0xae01080050f3e 0x1bcc37283ff00b5) (w 0xffc63f80050042 0x155c14080050056 0xa04375402b800a 0x1e7c00285570056))) (q (q (w 0x840518021000a 0xa2010c0050aae 0x64014c0210ab2 0x169c3bc402b800a) (w 0x1bba051c005011f 0x1dea056c0050b4e 0xa400280bd8b4e 0x169c3a740218042)) (q (w 0x1401080f3190e 0xffc06980290146 0x86014802b000a 0xa401085a70eb5) (w 0x333c01e4021800a 0x1c1c2d38021000a 0xb1a010c0050042 0x15143a74029800a)))) (q (q (q (w 0xf636b86688057 0x1ca051c0050361 0x1ba41da86eb0152 0x1ddc17940738146) (w 0x1d540fa8c7708ea 0x1c5258b2f00f2 0x1f84079856b04be 0x5b43a940d19032)) (q (w 0x15ac00380d11496 0x186a039c0a300e6 0x11cc17880d186aa 0x3a432f80eb0ada) (w 0x1b9437786990762 0xc079839f000e 0x1b5a069c0410022 0x3a41cf80d301a2))) (q (q (w 0x1bbc07980070dca 0x1cc37b86eb0df2 0x34e00280210146 0x6942c282d51721) (w 0x19cc56883f10dae 0x128206cc4cb19be 0x164206fc92112ee 0x2c417883f106ca)) (q (w 0xa1c0fa80df0cda 0x15a407480410006 0xe003825d01de 0x23342c582d5167d) (w 0x10dc6b980b18932 0x3a406c8003007a 0xf2a001c0ef0ad2 0x217c079826501a2))))) (q (q (q (q (w 0x1c208877b01d2 0xe001878f0eca 0x1c39b816d0f0d 0x2c7c318866e807b) (w 0x2a4c30d877481a3 0x5e4100828681b3 0x48c14282450492 0x364399872d0d42)) (q (w 0x3cc06886d706aa 0x3a4020885f0022 0x4607b80f901de 0x1cac597878d0ebd) (w 0x1c12e803d0022 0x1e240b684108023 0x1400380030022 0x34c03980a30042))) (q (q (w 0x46003834e8007 0x28c0038ad91a79 0x2c41e3403d8006 0x31dc146882b14de) (w 0x1ce24c846312ee 0xf4455a885f1239 0x118c10288750742 0x1cdc66e849900e6)) (q (w 0x2cbc09a80791616 0xc01e80a3000e 0x9b4655403d8042 0x4cc064844902f2) (w 0x2cbc3eb82450492 0x1cdc399872d0d42 0x1c07981351b42 0x28c001803d0022)))) (q (q (q (w 0x4d44c78b2e8023 0xc0088007007b 0xcb40e540038146 0x4636285dd07a2) (w 0x843ab81b50ec5 0x32600186f704e2 0x3462b78819058d 0x9c40c585450eb5)) (q (w 0x206400280d10056 0xae06480030ade 0x32600381410dc9 0xc7417b80450001) (w 0x28409880cb0816 0x15bc07987ff0192 0x156c37786990762 0x1c01e80070dca))) (q (q (w 0xc2b780050052 0x157c05140018056 0x2b4000c0030002 0x236c1a488fa8007) (w 0x4d4630806d0c56 0x1d3c3ad80fb0082 0x2cbc5dc84c50932 0xc047879f0032)) (q (w 0x405e80050002 0x640004029800a 0xb940cc4019800a 0xb9c24c803f033e) (w 0x14000801900b2 0x440a740198052 0x643a186a501e6 0xa40028001011e)))))) (q (q (q (q (q (w 0x3cc00887648033 0xa400c8d5f0f2a 0x460008005011e 0x662ce84c5043d) (w 0x40018011165e 0x4f43154003800a 0x2a2008c349068a 0x1d6c00881cb07a2)) (q (w 0x2cbc48284c505ce 0x140008003011e 0x1e7c000800500b2 0x1332000c001000a) (w 0x1c0438386e10b4e 0xe00080051996 0x4636b83f10161 0xa600080050625))) (q (q (w 0x3a407780110cc1 0x157c3888ad90dc2 0xc37086fd0052 0x60a008c0210002) (w 0x1c0c387801104fa 0x19d42dd40118002 0x6a014c0af05ce 0x22f43e58ab7182e)) (q (w 0x8c17382390052 0x3264008401b815e 0x1400080210036 0x1a7407940038006) (w 0xc36e865c8023 0x600280011996 0xe00080c30145 0x400282e30b4e)))) (q (q (q (w 0x1d8423188748037 0x33c07240218932 0xd544a881130356 0x4e41ca83970732) (w 0xa8455483c3005e 0x1622015c0f305c6 0xd544a8811515b6 0x17cc59183990c36)) (q (w 0x2aa41e18139018a 0x113c2428b690ace 0x35ec1e3403d81e6 0xac196831705a2) (w 0x3cc39582a1007a 0x159c53a82e30fce 0x843af848516d2 0x10dc3868b2b179a))) (q (q (w 0x35cc554844f027e 0x6c05182f511d6 0xae0028001029a 0x1f0c0e5833b0f95) (w 0x35cc55484370056 0x6c0a6813f11d6 0x6e00080a305ea 0x1400d85a705c5)) (q (w 0x845a0401b8002 0xae1f881a50e1a 0xf637e81b90e0d 0x9f401e812f0635) (w 0x157c0a5802b0e16 0x2d540d882f512c2 0x1422786e10dfa 0x6c38787031552))))) (q (q (q (w 0xae001800101e6 0x2bc01487cb0471 0xac05182f512c2 0x40028aa90006) (w 0x6c38385a70036 0x22846404001800a 0x18d4673865a8007 0x25a002c7650e72)) (q (w 0xa6000801b80c6 0x201c31e851910e9 0xc4ab402b8932 0x115c14181531502) (w 0x255c43b82088007 0x2c7402f403d848e 0xa0c22b824704e6 0x247407a403f88ae))) (w 0x12745d24045911e 0x2cc31b87b513de 0x115c0ce82c90d2a 0xb3))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031647),(1,9187564043226314293392),(2,9298140911127743135775),(3,1695867),(5,936862535705043083),(6,98967590600851),(7,14161666199),(8,8188125263),(9,562091276835810808480504700970),(10,18278953995427402691493735433433858082),(11,139104395960353),(12,569518309140629877467732369440),(13,16711049326),(14,16711803015),(15,927808601366986799),(16,76473450479735143601938546),(17,14698537099),(18,67078128787503),(19,1139543212648259791),(20,7718420511),(21,9335174030111172001937),(22,4169401049958750478377),(24,343043676371042423901731335650543825256480),(25,132506923425997),(26,6678442016945168629896),(27,1080944732324888602),(29,76166496081821336859009071),(30,9187564043225106014352),(31,76473745654668521614459025),(32,126452830773345),(33,1080930988697534511),(34,623992510003987357784294826016),(35,65890700357031791423864854),(36,66498963705985443386523794),(37,309520979423199199356302655519),(38,16912711741),(40,974963),(41,13892501617),(42,1121528813870317721),(43,1053968770534391855),(44,75264524660127114785833074),(45,581900130373504474208803495994),(47,9187564043223227007144),(48,9298194960918663094304),(49,2039931),(50,616566985867926131068355354738),(52,626464158805286995980201558130),(53,648571126053863450),(56,70730204155692639543099472),(57,76473450479735146085220466),(62,127008157278374),(65,62263849169768850181857339),(66,39881018352019772192298728357137604640),(67,2821381867769869709634385576698947036819152928),(68,5111763970393168085510293299650586),(69,1010196854678518973219218227232),(70,5755947159781116436511),(72,9335174025161289031864),(73,792711609139134497),(74,623997044324473765218188083315),(75,8188223598),(77,1080930988697845807),(82,66498963705985443386458250),(85,66194481590666710397894689),(87,1058466318552809536),(90,294663885563072229661584252942),(92,66497856869814173953056908),(95,128650780196894),(96,544757697290793403921059741836),(106,1058466322848080019),(107,616559730283776518244101374091),(109,16711073902),(110,4390725957740612804622),(112,72846451641947975603953809),(115,1040445326933696657),(118,851249056633938012),(120,119857236664347),(121,86),(122,9298212975323011842144),(128,990912328102019210),(129,76170444013849974603464852),(130,113813212414094),(131,126452025417838),(132,1121528812863619241),(133,76473745650139080242151538),(136,623994320736079376242646048800),(139,71032915280020047322505330),(140,131956832067699),(142,9335174026810422042738),(144,8670960626971927199878),(147,626472622171607636505779216499),(154,17594266632206),(155,17594266599438),(161,62871780481794833929068586),(162,542281209871170356056636514318),(165,16912449569),(168,9335174030111171772494),(170,119854485848167),(171,1085494517682487497),(172,1080917242319331386),(173,10201727009),(174,76171514199764863985188979),(175,1085495068377948360),(177,1058470171139219594),(180,74962256289134288539344929),(181,127006882013353),(184,91819019944070),(185,9298140866046021451835),(186,98416089710726),(187,124804368777350),(188,14905419600110310195234),(189,67077927690343),(191,9187564045425673199730),(193,66526963695648),(194,9298280541963484111028),(195,194621209362531),(196,41875732759207329192741982001857159255),(199,7584211008),(200,563012080190840864),(206,1121525515335147634),(215,1058472919313989746),(219,927784406339502094),(224,11544125578),(225,1058466873409659014),(226,1841990940500246534),(227,623965305298594712272333176848),(228,71335294367430789385797746),(230,60482389129095748591603422652600541260),(231,974951),(233,544759510126079971256888819850),(235,130304208887976),(236,9335174030110097776754),(237,1139547609016713330),(238,68727396483131),(239,75264524642104469267742834),(240,1139547609687761010),(242,4612181464420016668704),(243,36874451373274354178801679),(244,136904701452441),(248,1121520566324584562),(255,8892389116448593272946),(257,623987673857590674700827361311),(263,355820107844632593),(267,594257162281383478005366186015),(268,12013690994),(272,76171514199764864320782451),(273,1085494515131949201),(275,67078129066049),(276,563013182722728027),(278,131956026032192),(279,9335174030111171895410),(280,1058466322848489614),(281,131957099716666),(291,1121528813870252205),(294,8854941608571931197471),(295,1121516166399230042),(304,1085494517279621265),(305,8486484171882576592974),(307,806211407468380186),(313,1085494517749325969),(318,1080977166776803392),(319,9335174021863827538034),(320,64878904459323),(321,1044962122311278798),(323,35738154827808),(324,101716704370720),(328,616566986015743308827658371186),(329,136905574113449),(330,9335174021863693820018),(338,62871780089971773629202519),(340,136905640812658),(341,8188248174),(343,134155586650226),(349,981837500626984992),(351,134154512908402),(354,8080597252170094690443),(356,129208120270962),(357,1139547609688113266),(358,15705333875),(359,134705409581170),(362,134705409843314),(363,9335137988668561154249),(364,9335174024612539990130),(365,139104933027954),(369,15435874337),(375,9335151492319476555933),(377,114905475383328),(378,8255332385),(380,995357646566055968),(382,136904633598048),(387,1135033564565266464),(388,1035894991887196218),(390,9335137998015014060238),(394,131951865233469),(396,495439944778072078),(402,8855473050372807278639),(411,8486204891525504294926),(412,549504033309073455),(413,120410819158130),(415,1121513419297931378),(421,67077927714919),(425,117112149532786),(427,9298140911126400327712),(429,1058472920723611762),(432,120410684416114),(437,508967238281003056),(438,1121461185985126447),(441,1035894992424001569),(445,1139543212648005808),(449,76473450443706896271777906),(450,9335174026811630264434),(451,302090618624732396830691950606),(453,309518258860462696725544697887),(454,72541305209608673365188639),(455,8634058124470977691695),(456,396364601467912214),(462,4390761986540853002263),(469,75264524664630706292064288),(470,1787984033285242952),(475,53332488618016),(476,1121523314634203308),(477,124259511984242),(478,37783285704421861342052383),(480,981847948068053056),(481,1245217),(482,136905641074802),(487,1035947769250824282),(496,14942425704640249831496),(497,7986896960),(499,1837523629186318408),(500,4095469951327802753039),(503,121510733349021),(510,13892501614),(511,15436898419),(512,981870487184056384),(514,5050916748228279694518374927654944),(515,9298240006262598221958),(516,16107044897),(519,355810211233259542),(529,136903292002418),(530,15705358563),(533,9187564043225643262066),(535,15089702383366206349318),(536,113807373164591),(540,9187311746526405189646),(542,76473745609606683595956338),(546,309514329630169993803075018783),(547,1121520566727778418),(548,14942074387581001416719),(551,1277985),(553,9298140911125527789599),(563,9187564045425673175154),(566,75264524642095671564214424),(567,124259378307186),(568,8855000158114926780448),(571,1121528813870227632),(572,9335174030109896728654),(574,37783101309053013278023727),(577,1080984316354281584),(580,41875428490847210986960968836949737503),(581,1121528814138679501),(585,76170369925103361095639070),(593,75264524660120517112094834),(596,1121528812594897041),(597,517974437200093243),(600,9298244509318241452204),(602,1035894990343626785),(603,1035894991887196193),(612,76473745650166570851860680),(614,64878568759355),(615,8634071641874446803142),(617,684594976411344919),(618,1139547610090455154),(619,2821372338864382734425205829615039025032871968),(620,623992506314188147343573123103),(622,126452025376798),(628,75263048690874751508447377),(631,1139547611365736648),(635,1139547610761625714),(636,1139547610493157490),(637,9335174027361318928498),(638,1139547609687883890),(640,1139547609419415666),(643,684615867199586352),(645,9335174000970690699378),(648,136904365744242),(649,1017933374499733618),(653,272376128488520100196657659935),(657,977343248056573984),(658,9298280537012527595635),(659,292766964282286097),(669,14630469665),(671,35667370399226974227914777),(672,15436013683),(676,9187564043226314293448),(677,1058466323519627468),(686,4169401058206027358240),(691,80273610948641),(697,1058472370161983627),(698,4612235521361185693788),(699,1035941171979771982),(704,927825092632322126),(713,15436734494),(722,508960090381475872),(724,117112015798416),(729,8255332382),(739,1121528813870030962),(741,1121523315976560841),(745,8744265651027836411951),(747,995348849868939296),(753,1035908187906162790),(754,70428452410752829251772618),(759,1121523315305160857),(760,1080944184179867760),(765,436899193714614286),(767,65289705903524282327285908),(770,124255217016946),(772,9335174019113974956146),(774,3948017612972643278879),(775,8634067138824910782578),(777,76171514199764863649734771),(795,1058472920589369458),(797,13825064993),(798,9335174031760506552529),(799,9335174021863693779058),(803,1139547610090717298),(805,4612194984014522097711),(806,1139547610493419634),(807,76473745654662473360932978),(809,1058466323519627465),(819,9335174009766783688818),(827,563003285842886688),(828,129208119345182),(845,80273610948666),(847,80273610948672),(869,67077927714903),(871,53332488683552),(872,1139531116141191283),(874,75264155639667351533183090),(898,9335173996571838972018),(902,1139531664151781490),(912,76473745587108476802629746),(922,563003285842821152),(929,131956832059503),(962,1121528814071357554),(971,14832836817),(973,1139539913039519859),(975,16108011631),(980,67078129016879),(987,977334450822586399),(988,1035947767907999771),(989,103908211294240),(993,1058466873409683663),(997,116562259992721),(1002,1135026959375114270),(1003,508942495779250208),(1006,1121528814205984976),(1011,16644882551),(1012,409860003831472142),(1016,129200737411102),(1020,1139547611097038878),(1021,98968060395688),(1033,136904768463029),(1035,1121530463808970968),(1037,8523382166934332252302),(1040,66196141712057802028720186),(1045,139103053766856),(1047,563016481593065532),(1050,16643973150),(1051,131955220668446),(1055,562985691509030944),(1071,8120967257),(1073,126457662529566),(1075,16912441374),(1077,69520577260728968090386566),(1079,9298244509318241714379),(1082,132505379938449),(1086,136354877857822),(1090,16108044399),(1093,128650310320175),(1095,138553096110173),(1098,8634058125027780444298),(1102,4612217505312334897199),(1114,1121528813870096557),(1118,132505379938511),(1123,1139543212648317098),(1126,1139544862318485724),(1127,131951596798041),(1128,67078129066031),(1132,8043465012764586795031),(1135,995414828620832910),(1137,131957100494959),(1139,1058466323049865370),(1144,1040445877025054862),(1146,114363102093451),(1150,139102785249468),(1152,138553095594014),(1154,126457662529583),(1164,3210089279036695240729),(1165,119310837670039),(1173,1058466322915647686),(1183,127007620407462),(1185,139104597278893),(1186,8634067138824709456076),(1190,9298244509318241820880),(1194,563012083009732682),(1195,1121528813870252208),(1199,8892375597952793968813),(1203,436866758121570326),(1205,4169432588351288246319),(1210,1139539913509298381),(1213,1121528812259319953),(1222,833228057832972320),(1245,119861331779730),(1247,1080983764852793371),(1256,136904701657257),(1257,15436013598),(1258,1058460275534569670),(1262,67077592113239),(1264,76171514199766512648708300),(1267,98967590625448),(1268,127558852665479),(1272,1044962122311254216),(1279,1121515618455584953),(1280,1058472370229600461),(1288,9335174029561080512725),(1293,1121530461929537689),(1297,9298244509318241714380),(1300,9335151511563212128460),(1301,1040448076048335047),(1310,76171514199766513923891408),(1311,616566985867583820107105140768),(1316,1139531664017686696),(1317,119860592492571),(1318,14564303000),(1322,36876185511350615042121759),(1339,1139539912234213546),(1342,9297591394451929301024),(1351,544759810032956857159256596522),(1360,436899747295928349),(1364,1179681),(1366,1139540461520126109),(1370,113256140496911),(1377,127008761258150),(1378,127008760782983),(1386,1058470170803470504),(1391,1121528813870399654),(1394,9298244509318174605513),(1403,126458401448070),(1407,129207784546474),(1410,1121528814004502732),(1413,113259361722383),(1417,136903761952921),(1418,3579060181061500878873),(1421,1121528813870399704),(1422,139104932921525),(1429,1139539913106366621),(1430,131951865233435),(1431,46),(1434,113253993013263),(1439,1139543212648317117),(1440,98967590600768),(1445,9298244509318174679241),(1446,130306826453197),(1452,121510666330258),(1468,1085466478122246174),(1474,15704481822),(1475,1121528814205984944),(1484,55616380669045303061651592),(1488,9298244509318241714317),(1490,98967590600871),(1495,127001244287006),(1496,136904432885932),(1498,131955220668463),(1500,128658296397871),(1513,10201022487),(1515,1035926881885814886),(1518,1085495067438088337),(1528,5111707026057354508643886771110033),(1534,128656685785135),(1535,4612194984015730008111),(1547,1058466873409659027),(1554,1121530463808970936),(1556,5111783787106199810167835981381839),(1558,9298140877039728304144),(1563,8892312527214696603738),(1569,15704342561),(1578,4612194960923368480800),(1581,1022376496222134319),(1586,1139543212782420168),(1587,9335174032310597722319),(1591,309520676490623888115099762719),(1592,8043708210440315338783),(1596,981897972759781408),(1599,129207784661199),(1600,1121528813870317752),(1614,3947895998188370518033),(1615,1139543212647948381),(1621,508942496047685664),(1626,1139514620849135674),(1627,75263491412736369298186390),(1628,9187564045425673101465),(1632,9298244509318241558704),(1638,9335174030110903369933),(1644,8855419053355559501905),(1648,113253590360079),(1651,1135026961186545691),(1652,1080992560945946667),(1653,1053968764628787306),(1655,14630739998),(1659,481918149437284378),(1660,126458467901530),(1665,409871000759697439),(1671,1134990677303369817),(1672,138553901154423),(1676,8043068678951256973334),(1685,1139543212648317100),(1686,1080977166776803358),(1690,1080990362393010288),(1695,1085466478122246202),(1696,475169),(1698,85214298890254),(1705,7986896926),(1707,131956831346800),(1708,83569393999930),(1744,5301854223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387281 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6ac03e815f00d1 0x91c4ab8ccd007a 0xf622b84f90c9a 0x16a431e82c318c9) (w 0x115c16d864d007a 0x1a608481de807b 0xaa42a782430a0d 0x614060804480fb)) (q (w 0x2e8451e816700fa 0x288c14d895703ea 0xe6422b803d00b2 0x95c2a7404580d2) (w 0xb3c120407d8552 0x68c612891b0a92 0x1f402f825902d6 0x255c0348005008a))) (q (q (w 0x16422b824715ca 0x3202002c001007a 0x8ec49f403d8512 0x320401e847706a2) (w 0x1edc0008029000a 0x164002832d00e2 0x17a002c0010052 0xa412382730b8e)) (q (w 0xee201ec0050002 0x11622b854f1286 0x3d2038c2050771 0x1f6447804d147e) (w 0xe3c4b3804b11b1 0x1f409580e90406 0x33040f18b2f06ae 0x1140388b870962)))) (q (q (q (w 0xea41be854f01e6 0x21d41e2842b06f2 0x164002803d065a 0x1600084570052) (w 0xf61348aad0629 0x11639582bb0dd5 0x1ce2038c3330499 0x1ccc372807d8322)) (q (w 0x1c666c8071011f 0x28637584710ec9 0x28e37487350df1 0x1d62054cd030ea5) (w 0x28c0548d030322 0x1c60508071011e 0x1cca047c1590dc9 0x9a465540a19a06))) (q (q (w 0x198c38687048147 0x146c1e883d903c2 0x28419980f30153 0xb6c1498cd9011e) (w 0xedc1e884fc8143 0x33842fd865f196a 0x9ec38240ad8dd2 0xa4c68180a88163)) (q (w 0xe7420740a985b6 0x3cc05487290556 0x2cbc63880a1015a 0x1c416d80630526) (w 0x1600080050052 0x732038c1550ddd 0xeb42fe8a5509d6 0x33ac3b3860d07a6))))) (q (q (q (q (w 0xaac26580630a5e 0x286031832f0662 0x403185770555 0xb4c6d083188153) (w 0x2a405084cd19d6 0x42b7830d00e2 0xd2c377407187fe 0x12ac3bd40a180c6)) (q (w 0x36842bb40a98142 0x28405487e903ba 0xa52038c00100e2 0xf4416588cd084a) (w 0xb6c07983090a36 0x18c155830700c6 0x1c6000800500e2 0x3c2050c1550e9d))) (q (q (w 0xf3a054c0e90206 0x4002806300e2 0x2b60218b2e80e3 0x340c03186ef0a5e) (w 0x1c4000800504c6 0x10a050c0050142 0x1bcc67081fd016a 0x18c377808f165e)) (q (w 0xaaa059c0010087 0x355a05ec38b1a22 0x2cbc1cc80250aba 0x146c1e880bd0596) (w 0x14fc58986448183 0x1ce429983850596 0x146c1e880c10e5e 0x18c05980f30716)))) (q (q (q (w 0x28403880050002 0x2f414a82ca8167 0x10c079851b07a2 0x1403180b3084a) (w 0x10e05080710002 0x1e446881fd0169 0x33643948753165e 0x10c00080630e9e)) (q (w 0x16022800500e2 0x10e000802902fd 0x5141e3832d10dd 0x88401f8002808b) (w 0xe0218001059a 0xb6c0ec829300bd 0xb5440b40718b8e 0xa0c3cb81450143))) (q (q (w 0x2ce22b894d065a 0x1a416a832d0289 0xcd41c34069902e 0x1a205acd3f0c3a) (w 0x255c258828312be 0x1c4059860f016a 0x171c5978ce101e6 0x18c22b80430006)) (q (w 0x2cba001c6e50002 0x16a021c6f90c96 0xb6202dc6e50592 0x1bc402186e50a46) (w 0x1bcc047802900b6 0xe00280010006 0xfc4021cb2d0269 0x23e1f7804280b7)))))) (q (q (q (q (q (w 0x2b0c14e833b0da9 0x119c2038197035e 0xb84176863705b2 0x27441dd851115aa) (w 0x95461240b58592 0xa7403482d5149a 0x2cc022860f13e2 0x115c0388b2f00f2)) (q (w 0x1a458d4045816a 0x2cbc03c80451696 0x35a022c0b500e2 0x4041c68241009e) (w 0x954386843d079a 0x1c141058a490602 0x784264855d075e 0x2d427d882b0c1e))) (q (q (w 0xb641cc82db0526 0x169402d404f8002 0x13c14b8a2907a2 0x2d416d8b2f00f2) (w 0xbe4047404f8002 0x1a607f82c480b7 0x27404c802f0102 0xcb448c865102c2)) (q (w 0x18bc0fa8067070e 0x33a4021820f03de 0xe1a021cb2f00f2 0xa7402180818666) (w 0x2cbc03c805b0c1e 0x11405a80f300c6 0x10e00280290002 0x1e415580dd0d9d)))) (q (q (q (w 0x17d40c38a8e80b7 0x1e24674827107c2 0x16c1e8876b0efa 0xad459780790102) (w 0x2d4022804f0086 0x3cc219800100c6 0x10e00280030052 0x4e13880130a91)) (q (w 0x2d2c4a280a11635 0x6ec1e88013052e 0x1c439c8b2f080a 0x13f2009c0b50e62) (w 0xe6459785d70146 0x4c399807d05b2 0x400180290086 0x7441bd4003800a))) (q (q (w 0x4e59f88c71a56 0x10e3b3808b0ef5 0xc0008063020d 0x16e1f88336809f) (w 0x1bba03ec39d026d 0x13e2008c0630022 0x9ec230872104a6 0x1094307827f0c9e)) (q (w 0xb6c117805b0b12 0x12a41038bd680b7 0xfac1f7846109ca 0xf2a040c32d0a66) (w 0x18ac21180811a8a 0x14cc03c807d066a 0xa8c06583908103 0x1ab406e8043085e))))) (q (q (q (q (w 0x14cc03c807d065e 0xcdc0408355026a 0x1f41998d5700b6 0x3cc00880790a66) (w 0x459780630556 0x46002804f0006 0x4439789dd01e5 0xe00080630006)) (q (w 0x98443a83ef0c1d 0x83c0fa862912ae 0x23455a81bb03de 0x1cac0388765165e) (w 0x1d72008c0b50eba 0x443af80b50106 0x1401482fd0dd6 0xfa001c0030002))) (q (q (w 0x1622b802b059a 0x1f0a008c3c51435 0x122c0ae854b0c26 0x162014c2e702ae) (w 0xae5978bfd02fe 0x24ac0ad80a70bfd 0xa9c32980e711ce 0xb9c09c83ef01fa)) (q (w 0xf44514403f81aa 0x117427785508087 0x1663cb88de809f 0x16e50083050709) (w 0x1e63468c550d25 0x20662a8c6f0ea5 0x20e188897502a1 0x2c4c0088b050aa9)))) (q (q (q (w 0x131400c87068117 0xfe01f8c168033 0x13e589804f0aa9 0x350437080030cf5) (w 0x23e1eb8404811b 0x32042f7825700bd 0x131c04640999626 0x58c14e408d8dca)) (q (w 0x13da04ec00903e2 0x28665582690ba6 0x28e0f0870d1681 0x1a1c34680a10d01) (w 0x22f461440a18cfa 0xc7c1e440a7888e 0x2b7a059c8bd06ba 0x1ba205ec17702e2))) (q (q (w 0x30611986f903ca 0x1a22061c353067d 0x4597887d0862 0x21c1ac84d6818b) (w 0x3cc00980270832 0xce4346868710be 0x2cbc00386790fe2 0x406286910cfa)) (q (w 0x1a141e881c2810f 0x1a4c1388677105e 0x19e4343885f010e 0x314348867b0cfa) (w 0xc43ea40c98002 0x27a4138882f08b2 0x21c064885f0d26 0x1fc419c868d0d0e))))))) (q (q (q (q (q (q (w 0x1a440628b2f0cf2 0x4003867d0cf6 0x21e41a82aa8063 0xc434584c1000e) (w 0x14a018cb2f0002 0x49a029c001106a 0xa9200bc44f002e 0x217c34280170faa)) (q (w 0x1a1c1a4822301c2 0x1a441e1844f1552 0x31433c803101e6 0x5e00080530d1a) (w 0x2cbc00b87a90d15 0x1e0008007106a 0x5e59787a90de1 0x2cbc00380630649))) (q (q (w 0x14e1a587068063 0x3163cf800700c6 0x89a064c79f07f9 0x1b840e7800700c6) (w 0x322065c6ef0de6 0x1822068c707039e 0x48408e805b1762 0x1c00e8c7f05ce)) (q (w 0xf443dd84fc80b7 0x14cc0fe875b0a36 0x3cc6ab89d319f2 0x1c06880c900b6) (w 0x32c08c8b2f0f3e 0xc9c65580ae80b7 0x3f402683fb060a 0x8641b080c311ce)))) (q (q (q (w 0xb9c0908483080e 0x1c00e8b2f0046 0x2bc03080c8815f 0x16e02d80cb0232) (w 0x20ac11880e700fd 0x1fe01182e70242 0x14c400380630159 0x3cc298836c815b)) (q (w 0x13a057cb2f000e 0x233c10b404f84aa 0xf41f487e88187 0x30c0f4804f093e) (w 0x2bc3468753099a 0x3cc298822d015a 0x1c00e8b2f00fe 0x12ec04b403d80b6))) (q (q (w 0x18c59780230906 0x8b203fc007003a 0x3ca04bc07f07c6 0x2040b940ad815a) (w 0x2cbc25d8051165e 0x2b404b807f007a 0x1d4c22280f28103 0x2043af8789015f)) (q (w 0x25c03f803d165e 0x25c0568079015a 0x144a01ecb2f007a 0x27456a82eb02ea) (w 0xd6c4e885cb0a22 0x7402d803d0592 0x275414e403d800e 0x32dc01c886b0f96))))) (q (q (q (q (w 0x159c0668b99016e 0x113c09c801d0ae6 0xe61e182551552 0x31fc011803f02ed) (w 0x1c01c844f003a 0x2c59581c0807f 0x13c1fa8a770686 0x63c1e0404f800e)) (q (w 0x53404d405b8e16 0x16c2988063165e 0xf400380f3007e 0x1a3444e868680b7) (w 0x14c4027814b00b6 0x113c1e180f3165e 0x14ec00380391552 0x159a027c03d007e))) (q (q (w 0x27442e5809d022e 0xe401f804f0592 0xf601e8007003a 0x1c01e888501b5) (w 0x13e44283fc807f 0x9ac13680150fad 0x6ec3568767050e 0x34d4675852f03fa)) (q (w 0x2cbc01e8885007e 0x284200ac0c50062 0x73c2f1403188de 0x1c00e80230776) (w 0x16e00a803d084a 0x1c018c0310c7d 0x54027805b084a 0x20fc3c14015807a)))) (q (q (q (w 0x16c00a830680ff 0xea00ac03d009e 0xeec1b0841903b6 0x74011869f0432) (w 0xb6c14980a28077 0x12c1e884010e22 0xec38080f30a36 0x1c24381803f07c6)) (q (w 0x221400386e10e16 0xee00a8b2f007a 0xfe01e8051009d 0x25542ba82d11041) (w 0x76c15f86f90a06 0x8641dd83610832 0x7403180230d36 0x27fc326404f800e))) (q (q (w 0x414220843b0482 0x3c26a8895053a 0x1b421c405183b6 0x3c1a980510216) (w 0x7434d821903b6 0x5401e803f000e 0xf440f0870480a3 0xe644dd86cf0846)) (q (w 0x16e00384390a02 0x2064dd8b590595 0x8dc0f080590a01 0x20421181db0e0a) (w 0x144004805b00da 0x5400382db0526 0x3ca004c6eb007e 0x1bac02780090182)))))) (q (q (q (q (q (w 0x2601f803d0de2 0x13e10c836103b5 0x13c0bb8175055d 0x13e16d801d0046) (w 0x13e430482ff0bc9 0x1c1411b81e10a02 0x204323842303b6 0x13c00a82db0526)) (q (w 0x42a028c007007e 0x76c0078059931a 0x1c59780510432 0x71a028c03f0076) (w 0x7bc036806f1036 0xafc1e2807f0376 0x8c088821906c2 0x7f44428007003a))) (q (q (w 0x3154673405b965e 0x23d468782f2812f 0xddc024812b02c2 0x28aa024c05d06c6) (w 0x1763e583290016 0x1241338007067e 0x13428d863507a2 0x3cc036806f04d2)) (q (w 0x20fc0f782870eb2 0x4440dd8a7d012e 0x1c00e806300fe 0x16c59781fd110a) (w 0xec01f800900a2 0x1d72024c03d002a 0xb41f3404d8912 0x7140bc83d507a6)))) (q (q (q (w 0x1124135826d0a36 0x1dc43ac807700ea 0x20fc0f782870d82 0x3cc02681bb14fa) (w 0x14402d8049013e 0xf444281fd0012 0xfc01d8015165e 0xa6c021851a8013)) (q (w 0x18bc036805d01e6 0xdc64e87e90be2 0xb6c02789bf0ea6 0x2cbc4428007003a) (w 0xb601e877d0de6 0x1bcc5978023015d 0x120c4df80368087 0xb43c480430be2))) (q (q (w 0xec01f80090ebe 0x2600a8007003a 0x78421d8797099d 0x8dc3fd850109f2) (w 0x13c32381db0846 0x162016c2db0526 0xb400780810432 0x1a4c1558d53009e)) (q (w 0x19ec33e868d18aa 0x1c03180150012 0x26597803d110a 0x12da007c04f0061) (w 0x2c200ac0f3110a 0x199c0f4829305de 0xc612a82db0a16 0xde1e180230155))))) (q (q (q (q (w 0x19c22084cf0149 0x13a414e87cb0c0a 0x2dc65b824117e2 0xf42b38219019a) (w 0xc412a8aa90272 0x7400480370786 0x4402e403b800e 0x954554803b00f6)) (q (w 0xee00380090786 0x3ec01d826919ed 0xfc00a80370a76 0x18c5978d411886) (w 0x113c01e8007003a 0x3c24940158012 0xdc345868d084a 0x3b2007c01d089e))) (q (q (w 0xc401d814b1202 0x113c01f8037001e 0x24003801d0786 0x19ec01e868b0d1a) (w 0x13141144009802a 0x31fc37786e90df2 0xffc0048083165e 0x1314255400f800e)) (q (w 0x2cbc63f87590ef6 0x1c1ff80090106 0x1fa40f3883e802b 0xff429787b90e9e) (w 0x5400c805304e2 0x18c5978c7f001e 0x36a007c3ff000e 0x1c597800f1772)))) (q (q (q (w 0x8ec048400f8a82 0x1b441668adf0886 0x54200ac457004e 0x163a013c3110916) (w 0x129c12388b518ce 0xb3456f89d1174a 0x5416b815f004e 0x115c1888479163a)) (q (w 0x1c0318016802b 0x3cc29883fc802f 0x17c40980b8806f 0x3f405982471742) (w 0x1e0c20283e50cda 0xdc260888b0e12 0x110c0b8815d002e 0xb3456f89d10b96))) (q (q (w 0x115c00e80290046 0x3c00a80f30a62 0xee0038009165e 0x1bac5e98d59008d) (w 0x134c68c403d81e6 0x339c0448188807f 0x1c07984cb165e 0x11b403688f08087)) (q (w 0x91c61b824f026e 0x149c313834917ba 0xef41388649018e 0xf401b803f0086) (w 0x14c422b8cb90916 0x2cbc007801501e6 0xf601d80070012 0xfe26084d90ea1)))))))) (q (q (q (q (q (q (w 0xec01e8017006e 0x3c0798531002a 0x3e0048b2f000e 0x9e00380270011) (w 0x2bdc32788bd099d 0xb5c013842508de 0x741888479009e 0xa42013c009000e)) (q (w 0x128c2a58c7f05ce 0xff201bc009000e 0x1bbc262803b860e 0xcc01b8027165e) (w 0xea01ec00f0012 0x240198037004e 0x643bd403b801e 0xdc01e803b098a))) (q (q (w 0x9c0048b2f0066 0x10940534019801e 0xcc18380168067 0x1c00c800f004e) (w 0x6402b40378012 0xcc01b8061165e 0x2400380270032 0x7fc2334019801e)) (q (w 0x22f45a687dc804f 0xd8415f83c513c2 0x8c05e80710432 0xdc44ff4023803a) (w 0x11e401684f905ae 0xb601184570622 0x1ba400b84c10095 0x2cbc37886eb0df2)))) (q (q (q (w 0x5c01f83fc802f 0x3c0138023005a 0x1c00c80f3165e 0x21bc19340338012) (w 0x32740368c2d0692 0x1d943ac87e90a36 0x5c0268b2f0e22 0x1c0c1c58700806f)) (q (w 0x59c0548b148077 0xea41be83490c92 0x171c4f08a230856 0xec3a6840507a2) (w 0x5c019859d006e 0x3c0138023005a 0x24003845701e6 0x21bc0a1403d8032))) (q (q (w 0x115c23b834103ea 0x23c07d806a807f 0xfc511803d0692 0x1340dd80370076) (w 0xb400b80330b3a 0x115c07980270046 0x24597800f0032 0x5e2c9800f800e)) (q (w 0x130448080290d15 0x354c34982ab080a 0x56343867d002a 0xb4342808f0d25) (w 0x5c00a86790046 0x3c33d867d0d0e 0x24597800700c6 0x12a40068566801f))))) (q (q (q (q (w 0x22c00887850016 0xb8c01c8c4302f6 0xd241e18255003a 0x4b2005caa912f6) (w 0x17c11a80671026 0x3204612815f0132 0x2c22b824703d2 0x2aa412a834912f6)) (q (w 0x2403183c3089e 0x1e0078139000e 0x15945da83e30555 0x260038b2f011a) (w 0x1594005cd530555 0x2ed40048003011a 0x3ca004c007165e 0x18c006c2ab00fa))) (q (q (w 0x1c0c13e8b350002 0x1c5978bb50cfa 0x1a44226896a801f 0x1a3400386810666) (w 0x28403c40158d12 0x1a1c33c81fd002a 0x3c001867b0d1a 0x1c5978bb50012)) (q (w 0x9f459a800c801f 0x400180630e06 0x2cbc003800f11c6 0x1a4c0508690801b) (w 0x2e141998c55010a 0x19f4340868d0d0e 0x24597800d0cf6 0x31e2004c007001e)))) (q (q (q (w 0x19e45c2400d800e 0x5a4597400f8b66 0x19f400486871a5a 0x19e200ac001000e) (w 0x1c33d88370502 0x441b8835017e 0x3ca00ac015000e 0x540318009096e)) (q (w 0x2200bc0070e86 0x12e400d40199552 0x2420480070c76 0x6fc0e9401b802a) (w 0x27440eb89e70392 0x2d4164819d15fe 0x159a00ec139000e 0x106429d83bb00d2))) (q (q (w 0x1c31d8bff08fa 0x310c0a58d41089e 0x7d41b540238012 0x27c4562844b0126) (w 0x19c003863b0972 0x9e1e1802f089e 0x310c2488c5b1a81 0x9c004814b0812)) (q (w 0x7462184910046 0x7a4008829d00ce 0x2cbc00d80310296 0x5c1e1844f04aa) (w 0x6400480150812 0x219c0398b848013 0x841c1401199de 0x219c5c283f10026)))))) (q (q (q (q (q (w 0x1f9c15585b319de 0x4003800910c6 0x2cbc26380868027 0x43408013001e) (w 0xcd40c14013800e 0x185c34086910d0e 0x4c00ac001000e 0x401286808027)) (q (w 0x327c5504017800e 0x1a1c00a885f16f2 0x33bc4338b8500e6 0x1a4400480070b66) (w 0x433e80130cb2 0x2cbc26387e70556 0x4e00380010d02 0x40078835002d))) (q (q (w 0x4e5978013001f 0x2de401282f50021 0x104067802f006a 0x242278aa90d0e) (w 0x4e400386810d22 0x45978013106a 0x2cba000c0130786 0xa000c001001e)) (q (w 0x241406d4003800e 0xc38381cf000e 0x45978007120a 0x3c43184dc801f) (w 0x3e0008063000e 0x18c1f18007003d 0x6da008c001165e 0x131c0a8879b1496)))) (q (q (q (w 0x240028b0b17fa 0x1c000800f165e 0x403180f30d96 0xe6402a85808027) (w 0xeaa00ac0070012 0x88400a80950902 0x1cac39c840507a2 0xc5fe8453098e)) (q (w 0x2cbc04680110026 0x240078001000e 0x1bf4022800c8023 0x44597802b0006) (w 0x3c0008009000e 0x2cbc263800a8007 0xc340800100c6 0x22d447e400b800e))) (q (q (w 0x115c3fc864d048e 0x183c0478684801b 0x21d4343842b06f2 0x83c30b8b7912ae) (w 0x2cbc0dd800d0d26 0x2c5d786790b8e 0xc33d867d0d02 0x40048007001e)) (q (w 0x403183728007 0x1c31d80f30a62 0x19c096400b8006 0x57458988130176) (w 0x9540f48c810a4a 0xc09c83c3089e 0x2c003800508ae 0x17a002c0010012))))) (q (w 0x12d42e380650446 0x14227863b0786 0xc09c80f31552 0x24003800100c6) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h91 h95 h97 h107 h112 h114 h136
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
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
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1197,(R u63 Z2390 63),Z3820⟩,⟨(R (R Z352 u79 79) u87 87),(R (R Z1548 u93 93) u96 96),Z2732,(R Z3969 u79 79)⟩,⟨(R (R Z665 u79 79) u93 93),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),(R Z4069 u96 96)⟩,⟨(R u82 Z906 82),(R u98 Z2161 98),Z3222,Z4160⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1297 18),Z2513,Z3904⟩,⟨(R u1 Z417 1),Z1763,Z2788,Z3993⟩,⟨Z717,Z1988,(R Z3013 u114 114),Z4097⟩,⟨(R u18 Z985 18),Z2230,(R u63 Z3244 63),(R u18 Z985 18)⟩⟩,⟨⟨Z194,(R (R u91 Z1391 91) u123 123),Z2636,(R Z3925 u96 96)⟩,⟨(R Z509 u66 66),(R u98 Z1829 98),(R u63 Z2821 63),Z4015⟩,⟨Z781,Z2040,(R Z3094 u188 188),(R Z4118 u107 107)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2309,Z3327,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨Z282,(R (R Z1469 u31 31) u157 157),Z2690,(R Z3946 u96 96)⟩,⟨Z614,Z1886,(R Z2908 u119 119),(R (R Z4050 u93 93) u96 96)⟩,⟨Z814,Z2109,(R u63 Z3135 63),(R Z4138 u112 112)⟩,⟨(R u82 Z1120 82),Z2343,Z3641,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1229 u87 87) u96 96),(R u63 Z2398 63),Z3848⟩,⟨Z392,(R (R Z1631 u31 31) u160 160),(R (R Z2750 u119 119) u125 125),(R Z3975 u79 79)⟩,⟨Z671,(R u98 Z1944 98),Z2990,(R Z4074 u96 96)⟩,⟨Z917,Z2180,(R (R Z3226 u125 125) u128 128),Z4164⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1319 82),(R (R Z2539 u97 97) u114 114),(R Z3909 u112 112)⟩,⟨(R u65 Z443 65),Z1779,Z2795,Z3998⟩,⟨Z721,(R (R Z2009 u111 111) u119 119),(R u63 Z3019 63),Z4104⟩,⟨(R u82 Z1000 82),Z2265,(R u63 Z3267 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1412,(R (R Z2646 u119 119) u123 123),Z3930⟩,⟨Z525,(R u98 Z1839 98),Z2829,(R Z4020 u87 87)⟩,⟨Z785,Z2047,Z3113,(R Z4122 u107 107)⟩,⟨Z1076,(R Z2324 u111 111),Z3493,Z1076⟩⟩,⟨⟨Z293,Z1500,(R Z2694 u114 114),(R Z3952 u112 112)⟩,⟨Z618,Z1893,Z2912,(R Z4055 u93 93)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2117,(R u63 Z3139 63),Z4143⟩,⟨Z1133,Z2361,Z3663,Z1133⟩⟩⟩,⟨⟨⟨Z88,Z1235,(R Z2456 u176 176),Z3872⟩,⟨Z399,(R u34 (R u1 Z1669 1) 34),Z2755,(R Z3979 u79 79)⟩,⟨Z700,Z1958,Z2995,(R Z4078 u96 96)⟩,⟨(R u91 Z951 91),(R Z2192 u171 171),(R u63 Z3232 63),(R u91 Z951 91)⟩⟩,⟨⟨Z173,(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),Z3915⟩,⟨(R u65 Z450 65),(R (R Z1796 u97 97) u107 107),(R Z2804 u114 114),Z4007⟩,⟨Z735,Z2016,(R u63 Z3030 63),Z4109⟩,⟨(R u82 Z1011 82),Z2276,(R u63 Z3271 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u91 Z1428 91),Z2666,Z3936⟩,⟨(R (R Z560 u79 79) u107 107),Z1852,(R Z2883 u184 184),(R (R Z4025 u87 87) u112 112)⟩,⟨Z789,(R Z2059 u112 112),(R (R Z3120 u123 123) u128 128),Z4128⟩,⟨(R u82 Z1103 82),Z2329,Z3553,(R u82 Z1103 82)⟩⟩,⟨⟨Z309,Z1504,(R Z2699 u114 114),Z3958⟩,⟨Z622,(R Z1901 u97 97),Z2946,(R Z4060 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2145 98),Z3183,Z4151⟩,⟨(R (R Z1154 u31 31) u151 151),Z2365,Z3756,(R (R Z1154 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u91 Z1277 91),Z2488,Z3899⟩,⟨Z403,(R u98 Z1736 98),Z2781,(R Z3985 u93 93)⟩,⟨Z709,(R Z1982 u167 167),Z3003,(R Z4085 u112 112)⟩,⟨(R Z966 u87 87),Z2223,(R u63 Z3238 63),(R Z966 u87 87)⟩⟩,⟨⟨Z185,(R u91 Z1369 91),(R Z2615 u179 179),(R Z3919 u79 79)⟩,⟨Z491,(R u34 Z1813 34),(R u63 Z2814 63),Z4011⟩,⟨Z777,Z2025,Z3079,Z4113⟩,⟨Z1027,(R Z2299 u173 173),Z3317,Z1027⟩⟩,⟨⟨(R u65 Z239 65),Z1440,Z2679,(R Z3940 u79 79)⟩,⟨Z604,Z1877,Z2901,(R Z4030 u87 87)⟩,⟨Z794,Z2076,(R u63 Z3125 63),Z4132⟩,⟨(R u82 Z1113 82),Z2333,Z3633,(R u82 Z1113 82)⟩⟩,⟨⟨Z320,Z1525,(R Z2722 u181 181),(R (R Z3963 u79 79) u87 87)⟩,⟨Z632,(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125),(R Z4064 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2154 98),(R Z3200 u190 190),Z4156⟩,⟨Z1187,(R Z2377 u112 112),Z3799,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1202,(R u63 Z2392 63),Z3823⟩,⟨Z382,(R (R Z1628 u31 31) u160 160),Z2736,(R (R Z3970 u79 79) u107 107)⟩,⟨(R (R Z667 u79 79) u93 93),(R u98 Z1938 98),Z2965,(R (R Z4070 u96 96) u112 112)⟩,⟨(R u82 Z907 82),(R u98 Z2163 98),Z3223,Z4161⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1299 18),Z2525,Z3906⟩,⟨(R u1 Z424 1),Z1764,Z2789,Z3994⟩,⟨Z718,(R (R Z2005 u111 111) u119 119),(R Z3015 u114 114),Z4099⟩,⟨(R u82 Z997 82),Z2233,(R (R u63 (R Z3247 u31 31) 63) u191 191),(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1394,(R (R Z2641 u119 119) u123 123),Z3926⟩,⟨(R Z510 u66 66),(R u98 Z1836 98),(R u63 Z2823 63),Z4016⟩,⟨Z782,Z2041,(R Z3096 u188 188),(R Z4119 u107 107)⟩,⟨(R (R Z1071 u87 87) u93 93),Z2311,Z3328,(R (R Z1071 u87 87) u93 93)⟩⟩,⟨⟨Z283,(R (R Z1470 u31 31) u157 157),Z2691,Z3949⟩,⟨Z615,Z1887,(R (R Z2909 u119 119) u128 128),(R Z4051 u93 93)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R (R Z2112 u97 97) u107 107),(R u63 Z3136 63),(R Z4139 u112 112)⟩,⟨(R u82 Z1121 82),Z2344,Z3642,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1230 u87 87) u96 96),(R u63 Z2399 63),Z3854⟩,⟨Z395,(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),(R Z3976 u79 79)⟩,⟨Z674,(R u98 Z1948 98),Z2991,(R Z4075 u96 96)⟩,⟨Z924,Z2186,(R (R Z3227 u125 125) u128 128),Z4165⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1323 82),(R u34 (R u18 Z2551 18) 34),Z3912⟩,⟨(R u65 Z446 65),Z1782,Z2799,(R Z4000 u112 112)⟩,⟨Z722,(R (R Z2010 u111 111) u119 119),(R u63 Z3023 63),(R Z4105 u112 112)⟩,⟨(R u82 Z1007 82),Z2269,(R u63 Z3268 63),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1413,Z2647,(R Z3931 u112 112)⟩,⟨Z530,(R u98 Z1840 98),Z2859,(R Z4022 u87 87)⟩,⟨Z786,Z2053,Z3117,(R Z4123 u107 107)⟩,⟨(R u18 Z1081 18),(R (R Z2325 u111 111) u125 125),Z3495,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1501,(R Z2695 u114 114),Z3955⟩,⟨Z619,Z1894,Z2926,(R (R Z4056 u93 93) u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2122 34),(R u63 Z3140 63),Z4145⟩,⟨Z1139,Z2362,Z3665,Z1139⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1259 u27 27),(R Z2458 u176 176),Z3895⟩,⟨Z400,(R u34 Z1719 34),Z2756,(R Z3980 u79 79)⟩,⟨Z702,Z1961,Z2997,Z4079⟩,⟨(R u91 Z952 91),(R Z2193 u171 171),(R u63 Z3233 63),(R u91 Z952 91)⟩⟩,⟨⟨Z175,(R u82 Z1332 82),Z2594,Z3916⟩,⟨(R u65 Z452 65),(R (R Z1798 u97 97) u107 107),(R Z2805 u114 114),Z4008⟩,⟨(R (R Z747 u31 31) u143 143),Z2019,(R u63 Z3035 63),Z4110⟩,⟨(R u82 Z1012 82),Z2284,(R u63 Z3272 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u91 Z1429 91),Z2670,Z3937⟩,⟨Z595,Z1866,(R Z2884 u184 184),(R Z4026 u87 87)⟩,⟨Z791,(R Z2063 u112 112),(R Z3121 u123 123),Z4129⟩,⟨(R u82 Z1107 82),Z2330,Z3602,(R u82 Z1107 82)⟩⟩,⟨⟨Z310,Z1510,Z2700,Z3959⟩,⟨Z624,(R Z1903 u97 97),Z2947,(R Z4061 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2148 98),Z3185,Z4153⟩,⟨(R (R Z1155 u31 31) u151 151),Z2374,Z3769,(R (R Z1155 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1286 u93 93),Z2499,(R Z3900 u87 87)⟩,⟨Z404,(R u98 Z1739 98),Z2782,(R Z3986 u93 93)⟩,⟨Z710,(R Z1983 u167 167),Z3004,Z4091⟩,⟨Z970,Z2224,(R u63 Z3239 63),Z970⟩⟩,⟨⟨Z187,(R u95 (R u91 Z1372 91) 95),Z2623,Z3921⟩,⟨Z497,(R u98 Z1826 98),(R u63 Z2815 63),Z4012⟩,⟨Z778,Z2026,Z3087,(R Z4114 u107 107)⟩,⟨Z1038,(R Z2300 u173 173),Z3318,Z1038⟩⟩,⟨⟨Z244,Z1456,Z2680,Z3942⟩,⟨Z606,Z1880,Z2904,(R Z4031 u87 87)⟩,⟨Z795,Z2096,(R u63 Z3126 63),(R Z4135 u112 112)⟩,⟨(R u82 Z1114 82),Z2339,Z3635,(R u82 Z1114 82)⟩⟩,⟨⟨Z330,Z1545,(R Z2723 u181 181),(R (R Z3965 u79 79) u93 93)⟩,⟨Z634,(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),(R Z4065 u96 96)⟩,⟨(R u82 Z901 82),(R u98 Z2157 98),(R Z3201 u190 190),Z4157⟩,⟨Z1190,(R Z2381 u112 112),Z3800,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1224,(R u63 Z2394 63),Z3842⟩,⟨Z385,(R (R Z1629 u31 31) u160 160),(R (R Z2747 u119 119) u125 125),(R Z3971 u79 79)⟩,⟨(R (R Z668 u79 79) u93 93),(R u98 Z1942 98),Z2966,(R Z4071 u96 96)⟩,⟨(R u82 Z910 82),Z2173,(R (R Z3224 u125 125) u128 128),Z4162⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1303 18),(R (R Z2537 u97 97) u114 114),(R Z3907 u107 107)⟩,⟨(R u65 Z437 65),Z1769,Z2793,(R Z3995 u107 107)⟩,⟨Z719,(R Z2006 u111 111),(R Z3016 u114 114),Z4101⟩,⟨(R u82 Z998 82),Z2240,(R u63 Z3265 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1407,(R (R Z2642 u119 119) u123 123),Z3928⟩,⟨Z512,(R u98 Z1837 98),(R u63 Z2824 63),(R (R Z4018 u87 87) u93 93)⟩,⟨Z783,Z2043,Z3111,(R Z4120 u107 107)⟩,⟨(R Z1074 u93 93),Z2320,Z3488,(R Z1074 u93 93)⟩⟩,⟨⟨Z287,(R (R Z1471 u31 31) u157 157),Z2692,(R Z3950 u107 107)⟩,⟨Z616,Z1888,(R (R Z2910 u119 119) u128 128),(R Z4053 u93 93)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R (R Z2114 u97 97) u107 107),(R u63 Z3137 63),(R Z4140 u112 112)⟩,⟨Z1126,Z2345,Z3651,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1232 u87 87) u96 96),(R u63 Z2401 63),Z3866⟩,⟨Z396,(R u34 (R u1 Z1666 1) 34),(R (R Z2752 u119 119) u125 125),(R Z3977 u79 79)⟩,⟨Z681,(R u98 Z1950 98),Z2992,(R Z4076 u96 96)⟩,⟨Z936,Z2190,(R Z3228 u125 125),Z4166⟩⟩,⟨⟨Z139,(R u82 Z1325 82),(R u34 (R u18 Z2557 18) 34),Z3913⟩,⟨(R u65 Z447 65),Z1791,(R Z2800 u114 114),Z4005⟩,⟨Z723,Z2011,(R u63 Z3024 63),Z4106⟩,⟨(R u82 Z1008 82),(R (R Z2270 u107 107) u112 112),(R u63 Z3269 63),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u91 Z1423 91),Z2652,Z3934⟩,⟨(R u91 Z541 91),(R u98 Z1841 98),(R Z2880 u184 184),(R (R Z4023 u87 87) u107 107)⟩,⟨Z787,Z2056,(R (R Z3118 u123 123) u128 128),(R Z4124 u112 112)⟩,⟨(R u18 Z1083 18),(R (R Z2326 u111 111) u125 125),Z3496,(R u18 Z1083 18)⟩⟩,⟨⟨Z300,Z1502,(R Z2696 u114 114),Z3956⟩,⟨Z620,Z1898,(R Z2933 u185 185),(R Z4057 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z2128 34),Z3149,Z4147⟩,⟨(R (R Z1151 u31 31) u151 151),Z2363,Z3670,(R (R Z1151 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u91 Z1265 91),(R Z2459 u176 176),Z3896⟩,⟨Z401,(R u34 (R Z1729 u2 2) 34),Z2776,(R Z3981 u87 87)⟩,⟨Z703,Z1968,Z2998,(R Z4081 u107 107)⟩,⟨Z953,(R Z2195 u171 171),(R u63 Z3234 63),Z953⟩⟩,⟨⟨Z176,(R u82 Z1334 82),Z2597,Z3917⟩,⟨Z455,Z1799,(R u63 Z2808 63),Z4009⟩,⟨(R (R Z748 u31 31) u143 143),Z2020,Z3071,Z4111⟩,⟨Z1021,Z2286,(R u63 Z3273 63),Z1021⟩⟩,⟨⟨(R u65 Z237 65),(R u91 Z1430 91),Z2671,Z3938⟩,⟨Z598,Z1874,Z2897,(R Z4028 u87 87)⟩,⟨Z792,Z2064,(R (R Z3122 u123 123) u128 128),Z4130⟩,⟨(R u82 Z1108 82),Z2331,Z3613,(R u82 Z1108 82)⟩⟩,⟨⟨Z314,Z1513,Z2709,Z3960⟩,⟨Z628,Z1905,Z2948,(R Z4062 u93 93)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2151 98),(R Z3198 u190 190),Z4154⟩,⟨Z1182,Z2375,Z3773,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1288,Z2511,(R Z3902 u93 93)⟩,⟨Z405,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2783,(R Z3987 u96 96)⟩,⟨Z713,(R Z1984 u167 167),Z3007,Z4093⟩,⟨(R u18 Z972 18),Z2228,(R u63 Z3241 63),(R u18 Z972 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u95 (R u91 Z1378 91) 95),Z2624,(R Z3922 u87 87)⟩,⟨Z498,(R u98 Z1827 98),(R u63 Z2817 63),Z4013⟩,⟨Z779,Z2028,(R Z3092 u188 188),(R (R Z4115 u107 107) u112 112)⟩,⟨Z1039,(R Z2302 u173 173),Z3321,Z1039⟩⟩,⟨⟨Z275,Z1457,Z2681,(R Z3943 u87 87)⟩,⟨Z612,Z1881,(R (R Z2906 u119 119) u128 128),(R Z4032 u87 87)⟩,⟨Z796,Z2097,(R u63 Z3127 63),(R Z4136 u112 112)⟩,⟨(R u82 Z1115 82),Z2341,Z3637,(R u82 Z1115 82)⟩⟩,⟨⟨Z333,Z1546,(R Z2724 u181 181),(R (R Z3966 u79 79) u96 96)⟩,⟨Z651,(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),(R Z4067 u96 96)⟩,⟨(R u82 Z902 82),(R u98 Z2158 98),Z3220,Z4158⟩,⟨Z1191,(R u63 Z2385 63),Z3813,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1227,(R u63 Z2396 63),Z3847⟩,⟨Z387,(R (R Z1630 u31 31) u160 160),(R (R Z2748 u119 119) u125 125),(R (R Z3972 u79 79) u112 112)⟩,⟨(R (R Z670 u79 79) u93 93),(R u98 Z1943 98),Z2971,(R Z4073 u96 96)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2178,(R (R Z3225 u125 125) u128 128),Z4163⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1316 82),(R (R Z2538 u97 97) u114 114),Z3908⟩,⟨(R u65 Z441 65),Z1778,Z2794,(R Z3996 u107 107)⟩,⟨Z720,(R (R Z2008 u111 111) u119 119),(R Z3017 u114 114),(R Z4103 u107 107)⟩,⟨(R u82 Z999 82),Z2242,(R u63 Z3266 63),(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1411,(R (R Z2645 u119 119) u123 123),(R Z3929 u107 107)⟩,⟨Z519,(R u98 Z1838 98),(R u63 Z2826 63),(R (R Z4019 u87 87) u96 96)⟩,⟨Z784,Z2044,Z3112,(R Z4121 u107 107)⟩,⟨(R (R Z1075 u87 87) u93 93),(R (R Z2323 u111 111) u125 125),Z3489,(R (R Z1075 u87 87) u93 93)⟩⟩,⟨⟨Z288,(R (R Z1473 u31 31) u157 157),Z2693,Z3951⟩,⟨Z617,Z1892,(R Z2911 u128 128),(R (R Z4054 u93 93) u107 107)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R (R Z2116 u97 97) u107 107),(R u63 Z3138 63),Z4141⟩,⟨Z1132,Z2354,Z3661,Z1132⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1233 u87 87) u96 96),(R u63 Z2402 63),Z3868⟩,⟨Z398,(R u34 (R u1 Z1668 1) 34),Z2753,(R Z3978 u79 79)⟩,⟨Z698,Z1955,Z2994,(R Z4077 u96 96)⟩,⟨(R Z941 u27 27),(R Z2191 u171 171),(R Z3229 u128 128),Z4167⟩⟩,⟨⟨Z172,(R u82 Z1328 82),(R u34 (R u18 Z2560 18) 34),Z3914⟩,⟨(R u65 Z449 65),(R (R Z1794 u97 97) u107 107),(R Z2802 u114 114),Z4006⟩,⟨Z729,Z2013,(R u63 Z3029 63),Z4108⟩,⟨(R u82 Z1009 82),(R (R Z2271 u107 107) u112 112),(R u63 Z3270 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u91 Z1424 91),Z2655,Z3935⟩,⟨(R u91 Z546 91),Z1850,(R Z2881 u184 184),(R Z4024 u87 87)⟩,⟨Z788,(R Z2058 u112 112),(R (R Z3119 u123 123) u128 128),Z4127⟩,⟨(R u18 Z1094 18),(R (R Z2328 u111 111) u125 125),Z3498,(R u18 Z1094 18)⟩⟩,⟨⟨Z308,Z1503,(R Z2697 u114 114),Z3957⟩,⟨Z621,(R Z1900 u97 97),(R Z2938 u185 185),(R Z4059 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2134 34),Z3177,Z4149⟩,⟨(R (R Z1153 u31 31) u151 151),Z2364,Z3745,(R (R Z1153 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1271,(R Z2460 u176 176),(R Z3897 u79 79)⟩,⟨Z402,(R u98 Z1735 98),Z2779,(R Z3982 u87 87)⟩,⟨Z705,(R Z1979 u167 167),Z3001,Z4083⟩,⟨(R u91 Z963 91),(R Z2196 u171 171),(R u63 Z3237 63),(R u91 Z963 91)⟩⟩,⟨⟨Z184,(R u95 (R u91 Z1368 91) 95),Z2603,Z3918⟩,⟨Z486,(R u34 Z1811 34),(R u63 Z2811 63),Z4010⟩,⟨(R (R Z749 u31 31) u143 143),Z2021,Z3075,Z4112⟩,⟨Z1023,(R Z2297 u173 173),(R u63 Z3274 63),Z1023⟩⟩,⟨⟨(R u65 Z238 65),Z1436,Z2678,Z3939⟩,⟨Z600,Z1875,Z2898,(R Z4029 u87 87)⟩,⟨Z793,Z2070,(R Z3123 u128 128),Z4131⟩,⟨(R u82 Z1109 82),Z2332,Z3632,(R u82 Z1109 82)⟩⟩,⟨⟨Z317,Z1516,(R Z2721 u181 181),(R Z3962 u79 79)⟩,⟨Z630,(R u34 Z1906 34),Z2958,(R Z4063 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2152 98),(R Z3199 u190 190),Z4155⟩,⟨Z1184,(R Z2376 u112 112),Z3794,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1290 18),Z2512,(R Z3903 u96 96)⟩,⟨Z406,Z1746,Z2787,(R Z3988 u96 96)⟩,⟨Z715,Z1985,Z3010,Z4095⟩,⟨(R u18 Z974 18),Z2229,(R u63 Z3242 63),(R u18 Z974 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u95 (R u91 Z1379 91) 95),Z2630,(R Z3924 u93 93)⟩,⟨Z501,(R u98 Z1828 98),(R u63 Z2820 63),Z4014⟩,⟨Z780,Z2031,(R Z3093 u188 188),(R Z4116 u107 107)⟩,⟨Z1059,Z2307,Z3325,Z1059⟩⟩,⟨⟨Z277,Z1467,Z2682,(R Z3945 u93 93)⟩,⟨Z613,Z1882,(R (R Z2907 u119 119) u128 128),(R Z4033 u87 87)⟩,⟨Z797,Z2100,(R u63 Z3128 63),(R Z4137 u112 112)⟩,⟨(R u82 Z1119 82),Z2342,Z3639,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R Z1547 u93 93) u96 96),(R Z2726 u181 181),(R Z3967 u79 79)⟩,⟨Z653,(R u98 Z1936 98),(R Z2962 u123 123),(R (R Z4068 u96 96) u107 107)⟩,⟨(R u82 Z903 82),(R u98 Z2160 98),Z3221,Z4159⟩,⟨Z1192,(R u63 Z2388 63),Z3817,Z1192⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
