import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 4501284810151336230938) (lf 1007679) (lf 17314234378)) (node (lf 118208171548823) (lf 119860593524939) (lf 133051511095326) (lf 118208171548823)) (node (lf 2214830097) (lf 729175) (lf 2214830097) (lf 2214830097)) (node (lf 96768768688294) (lf 127008761233574) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 1812062219) (lf 12685107381) (lf 3309875) (lf 1812062219)) (node (lf 1269787) (lf 4058707078566841499662) (lf 133053121708086) (lf 1269787)) (node (lf 12081004712) (lf 4501428942933745811482) (lf 12081004712) (lf 12081004712)) (node (lf 11289920815357093109778) (lf 130307833036972) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 96217938927759) (lf 1679561) (lf 119856431841296) (lf 96217938927759)) (node (lf 121506840682651) (lf 63228026216531) (lf 1753174) (lf 121506840682651)) (node (lf 12416524455) (lf 121510733389981) (lf 12416524455) (lf 12416524455)) (node (lf 16443220149) (lf 133605831098546) (lf 16443220149) (lf 16443220149))) (node (node (lf 5570224147) (lf 14027399367) (lf 100066027552796) (lf 5570224147)) (node (lf 87971601793174) (lf 16443449557) (lf 87971601793174) (lf 87971601793174)) (node (lf 128655344107691) (lf 51683221241888) (lf 128655344107691) (lf 128655344107691)) (node (lf 100617260679318) (lf 64878166081592) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 1237135) (lf 103916399583387) (lf 909407) (lf 1237135)) (node (lf 12282224791) (lf 6241755211) (lf 117659421818926) (lf 12282224791)) (node (lf 270353) (lf 729161) (lf 270353) (lf 270353)) (node (lf 1450033) (lf 1925227) (lf 1450033) (lf 1450033))) (node (node (lf 112161729937549) (lf 516155) (lf 3342661) (lf 112161729937549)) (node (lf 50031738724379) (lf 936862535504150670) (lf 126456320278586) (lf 50031738724379)) (node (lf 100617059377319) (lf 120960977617098) (lf 100617059377319) (lf 100617059377319)) (node (lf 133603213631667) (lf 7449927759) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 13892837519) (lf 1630279) (lf 85772107743256) (lf 13892837519)) (node (lf 8117414157133615939732) (lf 133605361361107) (lf 1785946) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 995415378645057692) (lf 15637815465) (lf 15637815465)) (node (lf 4353710855362368126998) (lf 134706416484532) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 116560313385109) (lf 15638077641) (lf 126454307012636) (lf 116560313385109)) (node (lf 1318945) (lf 4353854988144777773078) (lf 1318945) (lf 1318945)) (node (lf 12685025453) (lf 63229100089443) (lf 12685025453) (lf 12685025453)) (node (lf 3825655833) (lf 8255266907) (lf 3825655833) (lf 3825655833)))) (node (node (node (lf 1630359) (lf 103366643761306) (lf 3162371) (lf 1630359)) (node (lf 963870386419859607) (lf 15906480331) (lf 133052584837166) (lf 963870386419859607)) (node (lf 88521223381137) (lf 119311374647496) (lf 88521223381137) (lf 88521223381137)) (node (lf 97318524526737) (lf 130307900137643) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 43432789811215) (lf 4228341791) (lf 3342691) (lf 43432789811215)) (node (lf 50031738707979) (lf 1712209) (lf 119860592590926) (lf 50031738707979)) (node (lf 127005875314855) (lf 1810525) (lf 127005875314855) (lf 127005875314855)) (node (lf 3825639475) (lf 4501537041969656250418) (lf 3825639475) (lf 3825639475))) (node (node (lf 114910844559501) (lf 13893181639) (lf 113259898847256) (lf 114910844559501)) (node (lf 3468267126628559306774) (lf 133055538430163) (lf 1917034) (lf 3468267126628559306774)) (node (lf 1400875) (lf 778271) (lf 1400875) (lf 1400875)) (node (lf 101717107957911) (lf 974903) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 30238650343447) (lf 8560262142083443769480) (lf 100066161770526) (lf 30238650343447)) (node (lf 18144022437905) (lf 119311441649815) (lf 18144022437905) (lf 18144022437905)) (node (lf 8707709976289488486540) (lf 16242229475) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101717107875993) (lf 2007261) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 11342651529) (lf 4094124077) (lf 3350935) (lf 11342651529)) (node (lf 7969714099905612644488) (lf 1695823) (lf 119858981978166) (lf 7969714099905612644488)) (node (lf 160532187676712) (lf 1794139) (lf 160532187676712) (lf 160532187676712)) (node (lf 97318457376912) (lf 129758144315562) (lf 97318457376912) (lf 97318457376912))) (node (node (lf 43433863667727) (lf 34088887451680) (lf 95667175669776) (lf 43433863667727)) (node (lf 120409073901723) (lf 114912858284177) (lf 133054732320846) (lf 120409073901723)) (node (lf 15503581351) (lf 6241755165) (lf 15503581351) (lf 15503581351)) (node (lf 16443154611) (lf 133605898215603) (lf 16443154611) (lf 16443154611))) (node (node (lf 7674638247921714299016) (lf 127008023109831) (lf 128653061865496) (lf 7674638247921714299016)) (node (lf 88521357615255) (lf 14832804051) (lf 88521357615255) (lf 88521357615255)) (node (lf 129205167038635) (lf 6376054863) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352135846) (lf 7986798679) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 47830836371475) (lf 120410416455883) (lf 119857371365406) (lf 47830836371475)) (node (lf 2214846481) (lf 118761685827734) (lf 2214846481) (lf 2214846481)) (node (lf 4058562945784431853582) (lf 4353927053985891008550) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 101716906541208) (lf 134156258083004) (lf 101716906541208) (lf 101716906541208))))) (node (node (node (node (lf 1171593) (lf 4501284809600976371738) (lf 974959) (lf 1171593)) (node (lf 12282175639) (lf 128656686547147) (lf 100067235512366) (lf 12282175639)) (node (lf 270365) (lf 5973401625) (lf 270365) (lf 270365)) (node (lf 96768768688270) (lf 15638249672) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 5033287691) (lf 12685107373) (lf 3350935) (lf 5033287691)) (node (lf 17044376608779) (lf 4058707078566841466894) (lf 113262180548666) (lf 17044376608779)) (node (lf 1368103) (lf 4501428942383386017818) (lf 1368103) (lf 1368103)) (node (lf 102816619602099) (lf 7449960551) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 113810124972175) (lf 1745097) (lf 126453501706256) (lf 113810124972175)) (node (lf 121506572230805) (lf 12470512453668838203410) (lf 133055269191766) (lf 121506572230805)) (node (lf 15637749927) (lf 14832853149) (lf 15637749927) (lf 15637749927)) (node (lf 16443154581) (lf 2007157) (lf 16443154581) (lf 16443154581))) (node (node (lf 3422773267) (lf 14564270279) (lf 113260167282716) (lf 3422773267)) (node (lf 87971601793166) (lf 16443482325) (lf 87971601793166) (lf 87971601793166)) (node (lf 11879686315) (lf 51683221176352) (lf 11879686315) (lf 11879686315)) (node (lf 1515577) (lf 8255332459) (lf 1515577) (lf 1515577)))) (node (node (node (lf 1368207) (lf 102816351084699) (lf 909375) (lf 1368207)) (node (lf 14429708439) (lf 6241787981) (lf 119858445107246) (lf 14429708439)) (node (lf 88521357631641) (lf 729113) (lf 88521357631641) (lf 88521357631641)) (node (lf 3288719405) (lf 4501501008774590709802) (lf 3288719405) (lf 3288719405))) (node (node (lf 112161730035853) (lf 516151) (lf 3342667) (lf 112161730035853)) (node (lf 32437673615379) (lf 114363102478478) (lf 128655343566906) (lf 32437673615379)) (node (lf 11745435815) (lf 120960977617050) (lf 11745435815) (lf 11745435815)) (node (lf 102266796671155) (lf 7449927727) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 13892968591) (lf 47834058006599) (lf 86871619387416) (lf 13892968591)) (node (lf 8117414155484147122316) (lf 133605361377491) (lf 128658296356966) (lf 8117414155484147122316)) (node (lf 15637881001) (lf 778331) (lf 15637881001) (lf 15637881001)) (node (lf 4353710855362368028694) (lf 974963) (lf 4353710855362368028694) (lf 4353710855362368028694))) (node (node (lf 116560313417877) (lf 15638143177) (lf 128653330300956) (lf 116560313417877)) (node (lf 18144022470681) (lf 4353854988144777674774) (lf 18144022470681) (lf 18144022470681)) (node (lf 11879686285) (lf 194620672491619) (lf 11879686285) (lf 11879686285)) (node (lf 466997) (lf 8255266875) (lf 466997) (lf 466997)))) (node (node (node (lf 1630375) (lf 102816283967642) (lf 3187075) (lf 1630375)) (node (lf 119309428007061) (lf 13758980237) (lf 102266795671606) (lf 119309428007061)) (node (lf 88521290514584) (lf 119311374647448) (lf 88521290514584) (lf 88521290514584)) (node (lf 97318524493969) (lf 129207851638955) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 43433863553039) (lf 4228309039) (lf 83572547584016) (lf 43433863553039)) (node (lf 102815008792731) (lf 5436465225) (lf 126457662455886) (lf 102815008792731)) (node (lf 15503532199) (lf 6241869901) (lf 15503532199) (lf 15503532199)) (node (lf 12416622771) (lf 134706483716307) (lf 12416622771) (lf 12416622771))) (node (node (lf 114910844690577) (lf 127008023060679) (lf 117657945423896) (lf 114910844690577)) (node (lf 3468267126628559306766) (lf 133055538446547) (lf 1982578) (lf 3468267126628559306766)) (node (lf 58827831894059) (lf 6376087639) (lf 58827831894059) (lf 58827831894059)) (node (lf 101717107859607) (lf 7986896999) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 47830836387863) (lf 1663051) (lf 102265185058846) (lf 47830836387863)) (node (lf 2214846489) (lf 118211661586583) (lf 2214846489) (lf 2214846489)) (node (lf 1433647) (lf 16242262243) (lf 1433647) (lf 1433647)) (node (lf 101717040857256) (lf 2007229) (lf 101717040857256) (lf 101717040857256)))) (node (node (node (lf 92919001391241) (lf 4094124061) (lf 3178789) (lf 92919001391241)) (node (lf 7969822190145161576596) (lf 61028331806795) (lf 126456051843126) (lf 7969822190145161576596)) (node (lf 1417385) (lf 67626206978075) (lf 1417385) (lf 1417385)) (node (lf 97318323159184) (lf 129207784521898) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 10671497359) (lf 34088887386144) (lf 100065222246416) (lf 10671497359)) (node (lf 119857371906203) (lf 114912791199944) (lf 119861129461846) (lf 119857371906203)) (node (lf 15503646887) (lf 14832853205) (lf 15503646887) (lf 15503646887)) (node (lf 12685090997) (lf 134156727894226) (lf 12685090997) (lf 12685090997))) (node (node (lf 7674638256168252850316) (lf 14430101703) (lf 1245208) (lf 7674638256168252850316)) (node (lf 88521357615247) (lf 16443416787) (lf 88521357615247) (lf 88521357615247)) (node (lf 129205167055019) (lf 6376054815) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352135830) (lf 7986798647) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 47832447049751) (lf 129206509478091) (lf 126454441230366) (lf 47832447049751)) (node (lf 270367) (lf 118211594469526) (lf 270367) (lf 270367)) (node (lf 4058562945784431820814) (lf 127558852821190) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 1531963) (lf 1007735) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 1237129) (lf 103916399648939) (lf 974943) (lf 1237129)) (node (lf 14429659287) (lf 128657491853515) (lf 102266258800686) (lf 14429659287)) (node (lf 2214797329) (lf 5973401625) (lf 2214797329) (lf 2214797329)) (node (lf 96768768655502) (lf 15638249640) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 95118293082253) (lf 12685107357) (lf 3178821) (lf 95118293082253)) (node (lf 32437673631771) (lf 4058707078016750108686) (lf 117660227125306) (lf 32437673631771)) (node (lf 56628540153895) (lf 121510733439131) (lf 56628540153895) (lf 56628540153895)) (node (lf 133602945179827) (lf 7449960527) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 113811198713999) (lf 1745101) (lf 128652524994576) (lf 113811198713999)) (node (lf 121506572230797) (lf 120410953392339) (lf 126458467762266) (lf 121506572230797)) (node (lf 12416589993) (lf 14832803997) (lf 12416589993) (lf 12416589993)) (node (lf 1499191) (lf 16443662549) (lf 1499191) (lf 1499191))) (node (node (lf 99516339658901) (lf 15638012103) (lf 117658213859356) (lf 99516339658901)) (node (lf 87971601760398) (lf 1761367) (lf 87971601760398) (lf 87971601760398)) (node (lf 12684992683) (lf 51682952740896) (lf 12684992683) (lf 12684992683)) (node (lf 3825655833) (lf 8255332443) (lf 3825655833) (lf 3825655833)))) (node (node (node (lf 1630351) (lf 103366643826858) (lf 778303) (lf 1630351)) (node (lf 118209782210711) (lf 14027432139) (lf 128654538260526) (lf 118209782210711)) (node (lf 88521357631633) (lf 119311441764505) (lf 88521357631633) (lf 88521357631633)) (node (lf 3288719401) (lf 130307900334283) (lf 3288719401) (lf 3288719401))) (node (node (lf 1171471) (lf 516143) (lf 3342675) (lf 1171471)) (node (lf 32437673615371) (lf 114363102445710) (lf 1523770) (lf 32437673615371)) (node (lf 127005338443943) (lf 120960977551514) (lf 127005338443943) (lf 127005338443943)) (node (lf 133053122248883) (lf 7449731119) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 113811198828687) (lf 56630687948871) (lf 100065759117336) (lf 113811198828687)) (node (lf 8117414157133615890572) (lf 119861130461395) (lf 1884262) (lf 8117414157133615890572)) (node (lf 15637749897) (lf 778327) (lf 15637749897) (lf 15637749897)) (node (lf 4353710854812276670486) (lf 974951) (lf 4353710854812276670486) (lf 4353710854812276670486))) (node (node (lf 1237015) (lf 14564270217) (lf 1277980) (lf 1237015)) (node (lf 2214846493) (lf 119311441748167) (lf 2214846493) (lf 2214846493)) (node (lf 15906250925) (lf 133606435250403) (lf 15906250925) (lf 15906250925)) (node (lf 466969) (lf 8255135803) (lf 466969) (lf 466969)))) (node (node (node (lf 891803995751956616) (lf 1548349) (lf 3293443) (lf 891803995751956616)) (node (lf 119309428072601) (lf 14832771277) (lf 113261912113206) (lf 119309428072601)) (node (lf 88521290514576) (lf 119311374549144) (lf 88521290514576) (lf 88521290514576)) (node (lf 97318457409704) (lf 129758144512202) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 25840603750411) (lf 4228309023) (lf 85771570872336) (lf 25840603750411)) (node (lf 120407194837147) (lf 5436465169) (lf 128656685744206) (lf 120407194837147)) (node (lf 12282355879) (lf 6241869853) (lf 12282355879) (lf 12282355879)) (node (lf 12685058227) (lf 134706483716275) (lf 12685058227) (lf 12685058227))) (node (node (lf 6493974569610265067656) (lf 14430052551) (lf 119856968712216) (lf 6493974569610265067656)) (node (lf 3468267126628559273998) (lf 6241820755) (lf 3468267126628559273998) (lf 3468267126628559273998)) (node (lf 102816082665643) (lf 6376087631) (lf 102816082665643) (lf 102816082665643)) (node (lf 100617327796375) (lf 7986896983) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 47832447000599) (lf 58829979639883) (lf 113260301500446) (lf 47832447000599)) (node (lf 2214846489) (lf 118761685926086) (lf 2214846489) (lf 2214846489)) (node (lf 61026184060967) (lf 1892455) (lf 61026184060967) (lf 61026184060967)) (node (lf 101717040857240) (lf 1941725) (lf 101717040857240) (lf 101717040857240)))) (node (node (node (lf 110511187435657) (lf 4094074909) (lf 3309861) (lf 110511187435657)) (node (lf 7969822190145161576584) (lf 61028197523471) (lf 128655075131446) (lf 7969822190145161576584)) (node (lf 1482921) (lf 4501428942933745877066) (lf 1482921) (lf 1482921)) (node (lf 1466419) (lf 15906726093) (lf 1466419) (lf 1466419))) (node (node (lf 11745239183) (lf 34088618950688) (lf 102264245534736) (lf 11745239183)) (node (lf 119859250954395) (lf 114912656949392) (lf 126458199326806) (lf 119859250954395)) (node (lf 1035927981531660455) (lf 121510733455517) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12416622741) (lf 134156727894194) (lf 12416622741) (lf 12416622741))) (node (node (lf 7674638256168252850312) (lf 15503843527) (lf 86871887822876) (lf 7674638256168252850312)) (node (lf 87421577519247) (lf 14295916693) (lf 87421577519247) (lf 87421577519247)) (node (lf 102266259734699) (lf 6375989279) (lf 102266259734699) (lf 102266259734699)) (node (lf 828762948696850582) (lf 7986667575) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 10671562903) (lf 129207314784459) (lf 128653464518686) (lf 10671562903)) (node (lf 2214830105) (lf 1777753) (lf 2214830105) (lf 2214830105)) (node (lf 4058562945234340462606) (lf 127558852821158) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 67624059232307) (lf 1007727) (lf 67624059232307) (lf 67624059232307))))) (node (node (node (node (lf 1368201) (lf 103916399648923) (lf 974911) (lf 1368201)) (node (lf 118209782161559) (lf 1679437) (lf 113261375242286) (lf 118209782161559)) (node (lf 270361) (lf 729173) (lf 270361) (lf 270361)) (node (lf 96218677297294) (lf 15638003880) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 112710479126669) (lf 12684992669) (lf 3293509) (lf 112710479126669)) (node (lf 50029859676187) (lf 114363102478534) (lf 119859250413626) (lf 50029859676187)) (node (lf 56628540203047) (lf 120410684874907) (lf 56628540203047) (lf 56628540203047)) (node (lf 133603213615283) (lf 7449960495) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 11745353871) (lf 14228750536) (lf 1179664) (lf 11745353871)) (node (lf 121506572181645) (lf 133605092925651) (lf 128657491050586) (lf 121506572181645)) (node (lf 11879653513) (lf 14832738461) (lf 11879653513) (lf 11879653513)) (node (lf 4353710855362368127014) (lf 16443662517) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 117108525703317) (lf 14564335817) (lf 119857237147676) (lf 117108525703317)) (node (lf 87421510402190) (lf 4353854988144777773126) (lf 87421510402190) (lf 87421510402190)) (node (lf 15906218155) (lf 1859683) (lf 15906218155) (lf 15906218155)) (node (lf 466999) (lf 8255332411) (lf 466999) (lf 466999)))) (node (node (node (lf 1368215) (lf 103366643826842) (lf 549504033107984446) (lf 1368215)) (node (lf 14429905047) (lf 14832738507) (lf 1425454) (lf 14429905047)) (node (lf 88521357598865) (lf 119311441666201) (lf 88521357598865) (lf 88521357598865)) (node (lf 3288719377) (lf 130307900334251) (lf 3288719377) (lf 3288719377))) (node (node (lf 25840603766799) (lf 516127) (lf 3318163) (lf 25840603766799)) (node (lf 50031738740763) (lf 113813011087502) (lf 117661569302606) (lf 50031738740763)) (node (lf 12282306727) (lf 120410617757850) (lf 12282306727) (lf 12282306727)) (node (lf 133053390684339) (lf 1990771) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 114909770817679) (lf 118211393167559) (lf 102264782405656) (lf 114909770817679)) (node (lf 1302559) (lf 133055269994707) (lf 133056342933606) (lf 1302559)) (node (lf 8560118009301034123400) (lf 778319) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 101717107957927) (lf 974935) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 30238247673875) (lf 15638012041) (lf 95668115193886) (lf 30238247673875)) (node (lf 2214846493) (lf 119311441748119) (lf 2214846493) (lf 2214846493)) (node (lf 15906218125) (lf 15705358563) (lf 15906218125) (lf 15906218125)) (node (lf 101717107974297) (lf 2007277) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 10268844169) (lf 4094124085) (lf 3326211) (lf 10268844169)) (node (lf 6789122479188201341064) (lf 15906611405) (lf 117659958689846) (lf 6789122479188201341064)) (node (lf 88521156264080) (lf 119311240331416) (lf 88521156264080) (lf 88521156264080)) (node (lf 97318457409680) (lf 129758144512170) (lf 97318457409680) (lf 97318457409680))) (node (node (lf 43433863536651) (lf 4228243487) (lf 86871082516496) (lf 43433863536651)) (node (lf 120409073885339) (lf 114912858316945) (lf 1687630) (lf 120409073885339)) (node (lf 127005875364007) (lf 6241820701) (lf 127005875364007) (lf 127005875364007)) (node (lf 12148170901) (lf 134706483585203) (lf 12148170901) (lf 12148170901))) (node (node (lf 7674566190327676371080) (lf 15503794375) (lf 126454038577176) (lf 7674566190327676371080)) (node (lf 3468267126078467915790) (lf 14564368595) (lf 3468267126078467915790) (lf 3468267126078467915790)) (node (lf 129204361732267) (lf 6376087583) (lf 129204361732267) (lf 129204361732267)) (node (lf 828762948696850582) (lf 7986896951) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 30238650327059) (lf 12175328513094859710474) (lf 117658348077086) (lf 30238650327059)) (node (lf 2214846481) (lf 118761685926038) (lf 2214846481) (lf 2214846481)) (node (lf 61026184060943) (lf 61029942616135) (lf 61026184060943) (lf 61026184060943)) (node (lf 101717040758936) (lf 1941693) (lf 101717040758936) (lf 101717040758936)))) (node (node (node (lf 110512261177481) (lf 103916399665309) (lf 3326245) (lf 110512261177481)) (node (lf 7969822190145161560200) (lf 4058707078566841499718) (lf 1490998) (lf 7969822190145161560200)) (node (lf 1482925) (lf 4501428942933745877018) (lf 1482925) (lf 1482925)) (node (lf 63225878470707) (lf 15906726061) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 13892722831) (lf 178126521466952) (lf 113259361976336) (lf 13892722831)) (node (lf 119859250970779) (lf 1728595) (lf 128657222615126) (lf 119859250970779)) (node (lf 11879653543) (lf 14832853197) (lf 11879653543) (lf 11879653543)) (node (lf 16443187381) (lf 134156727763122) (lf 16443187381) (lf 16443187381))) (node (node (lf 7674638256168252833928) (lf 15503909063) (lf 95667980976156) (lf 7674638256168252833928)) (node (lf 720663361889681550) (lf 14832836821) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 128654538801323) (lf 51683221241936) (lf 128654538801323) (lf 128654538801323)) (node (lf 101167352037526) (lf 64878971387960) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 100615985504407) (lf 129207314800843) (lf 1294366) (lf 100615985504407)) (node (lf 2214830105) (lf 5973401673) (lf 2214830105) (lf 2214830105)) (node (lf 97318524510375) (lf 127558852591782) (lf 97318524510375) (lf 97318524510375)) (node (lf 67624059232283) (lf 1007711) (lf 67624059232283) (lf 67624059232283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x91a26ac2cb05e9 0xab413d84d784ce 0x98415544d9855e 0x21417c44db855e) (w 0x9ec123824f09bb 0x13341d5848e849f 0x13860c7823c89bf 0x93c271c30b08b5)) (q (w 0x96c17a83b3072a 0x13961e283ef05fa 0xbd4273c267062d 0xfbc1ca82a70766) (w 0xdb41bd44e9878a 0x13b600482f889d7 0x9a413584ef855a 0x13ce04282fa89e3))) (q (q (w 0x93c27ac30f048d 0x13cc1d9839504f6 0x120a127c3c507de 0xf7a279c22d0456) (w 0x127c1e684f783ce 0x2c0f084f9899a 0x13ee1e184d905de 0x13ec17c808f09f1)) (q (w 0xdec27283c3076e 0xf1413d824709e2 0x1362127c24f09d2 0x136617a82fb0012) (w 0x103a127c3c5049e 0x8bc06a44e587da 0x93c1d984d889d3 0xb32127c25b078a)))) (q (q (q (w 0x79c0e343b3878a 0x2415744d98456 0x13e613f832889e3 0xe1a127c24f0981) (w 0xb2c19444fb8286 0x135e14684d689fb 0x93c26844ff855a 0xae615c8246849f)) (q (w 0x13dc24f4501856e 0xed40f083cf0602 0x44123827b072a 0xf141e182510026) (w 0x9ec15c43ef87de 0xae601f82af055a 0x4d427bc15b030d 0x79c0ef849e8a07))) (q (q (w 0x2400583df03c6 0x4d40ef4505855a 0x141415883648a0f 0xc041a683cf0786) (w 0xae422383ef0212 0xf14268824f07de 0x132419a846c849f 0xfbe10d846c8573)) (q (w 0x76a282c30107bd 0x48c0f0450980da 0xfac253450b86f2 0x8ac24944a787d2) (w 0xf3c25e450d8452 0xe8c266450f879a 0xd2c1a684ba8a23 0x145605780d28a27))))) (q (q (q (q (w 0x145e1e783d1092d 0x126a27fc4ff055d 0x76228cc3cd07a2 0x146e098837f0296) (w 0x14761a5835108f1 0x121228fc15302f1 0x1192290c22d0452 0x12ec22983350216)) (q (w 0xd941b183010616 0x4e41bf452381d2 0x149e04680e68a4b 0x14a6130826705f1) (w 0x8d407a807101a9 0x135e16b84d68a57 0x38a296c13706f9 0x7c404b452f809a))) (q (q (w 0x14ce114823a8a63 0x107c11f84190851 0xcfc13c832c8833 0x107e18684f484f3) (w 0x78227ac3d10929 0xcfc1234535826e 0x14e602681828a6f 0x11da212c425047d)) (q (w 0x2e4073453b879e 0x14fe1a684a48a7b 0x39a2a0c15b0731 0xfb42634543809a) (w 0xdfa253c4a70956 0x4dc0c344ab826e 0x8bc116846e898f 0x15161d184d088df)))) (q (q (q (w 0x151e1ec83d30985 0x12a423d80a508d1 0x99c14682bc88d3 0x123a2a4c2ad055e) (w 0x1536268854b874e 0xaf22a7c3010911 0xab22a8c243048a 0x4740fa455384ba)) (q (w 0x67c10041f583ee 0x80608580e083ef 0x47c0f945558102 0x96c15745578236) (w 0x6cc0dd820e8ab3 0x104c20880008ab7 0x104e00882ac8823 0x5822aec1e90395))) (q (q (w 0x62411e455f82c6 0x12e61a784b88ac3 0x12c22b1c34f0929 0x80a2b2c34b069e) (w 0x159e20683ff033e 0x3922b4c1e508a5 0x9fc157456b8092 0x15be1a684ae8adb)) (q (w 0x15c61a7851304fe 0x61a2b9c1e70479 0x8e22bac12302a2 0x56c0c145778436) (w 0x15ee0cf81c68af3 0x14da2bec1510acd 0x14de194833b8676 0xf222b7c34f0add)))))) (q (q (q (q (q (w 0x5a40c1457f85c2 0x4fc0c1458182ca 0x103420481788b07 0x10e02181168813) (w 0xcba2c2c0490ac9 0x63c223458784fe 0xaba2c5c48f0b13 0x3c073458d8092)) (q (w 0xb2c197458f8092 0x164e12c82ae8b23 0x1656007801305f5 0xaaa2cbc2df048d) (w 0x4c17c4599809a 0x167613182f68b37 0xbe22cfc11f0335 0x96c17d44d789ae))) (q (q (w 0x168e08d81f88b43 0xaaa2d2c28f0655 0x46c0cb45a7801a 0x13415741978332) (w 0x16a61e183de8333 0x6a40f045ab877e 0x16be0d482128b5b 0x91a20cc4190231)) (q (w 0xd3c25a401f803e 0x16ce16582f68b63 0x16d619f827d0659 0x14ca26ec41f09b9) (w 0x100411c45338436 0x16e613f82a68b6f 0x16ee1ff830306c1 0x13222cec59d05f5)))) (q (q (q (w 0xf9c1f684d30596 0x16fe1ff80d08b7b 0x3422d2c5a5065d 0xf022e0c35b00e6) (w 0x9841bf45c38352 0xedc1e445c584d2 0x2e410745c78372 0xcbc1c982128b93)) (q (w 0x8c406845cb8172 0x2bc19045cd815e 0xe2e13a838a8b9f 0xbea2e8c03101a5) (w 0x160c0c345d384b2 0x169e2d382a68b07 0x9dc20b84230855 0xf3420742778002))) (q (q (w 0x17561ce83948857 0x6a41de45d784f6 0x176e05a80e28bb3 0xbaa2eec07505d5) (w 0xcd41b045df80f6 0x8d403d80d08bc3 0x179615983648bc7 0x17022f3c2b506c9)) (q (w 0x7c40ef45c18142 0x10a411f45e9825e 0xdec009837c8853 0xbd400882f68bd7) (w 0x168412d84f08bdb 0x4c00881de8bdf 0x76400781da8be3 0x17d6057831e8be7))))) (q (q (q (q (w 0x77a2fbc34d05cd 0x153c1b045f9828a 0x17f600881e08bf7 0xe022ffc25d0701) (w 0x34227dc37b09f6 0x109c11f460180e2 0x3f607e8238847f 0x392213c27d0a6d)) (q (w 0xfb42e746038076 0xfb405483208b9f 0x38400480e28c0b 0x392304c0b30c0f) (w 0x15aa305c0490112 0x183e085860d80fa 0x1482308c2810729 0x17b2309c46f0172))) (q (q (w 0xe4c157461585be 0x186612c82f48c2f 0xa8a30dc1ed0471 0x79411e461d8492) (w 0x14762c2851c8c3f 0x1732295c3510a55 0x20c2f4458586ae 0x148e28985228b9b)) (q (w 0xbaa2f4c2350391 0xd742e84621869a 0x3461a880d08ba3 0x177a311c34b063d) (w 0xc0c2ee45df87ba 0x105620a80008bbb 0x462000c4170001 0x107408c44178836)))) (q (q (q (w 0x105621784148233 0x211fc42f047d 0xb6c2e340018846 0x10761e884d88837) (w 0x173a211c35b0bc5 0x3e42e8442f86ae 0x171e1ad85de89b3 0x103a2e7c3dd0bb9)) (q (w 0x9d418e45d187d2 0x83c0b2815e863b 0x105421045dd8426 0x108603a82e8882b) (w 0x177e1de82db0781 0x17422f1c07b0bd1 0x2cc10745d1874a 0x35403c80008bd3))) (q (q (w 0x189e12e82ae8c4b 0x103a314c14b070d 0x1ec06a462b87a2 0x18be12f82fa8c5b) (w 0xbe2318c0a9063d 0xf9c207463380da 0x18de04580e48c6b 0xca231cc07301a9)) (q (w 0x108a31dc2bf04e6 0xafc17b463d8142 0x190600682fa8c7f 0x91a321c08105ed) (w 0xec2322c345068e 0xb4417a464786ce 0x192e0f781da8c93 0x193612f813b0701))))))) (q (q (q (q (q (q (w 0xeea327c36d0729 0xbe2328c3c5058e 0xf1c1de4653810e 0xa2c144829e8cab) (w 0xa7c01180008513 0x184161842d0546 0xa0a011c2e705d6 0x153c1b2428b8522)) (q (w 0xb0e1498056853f 0x17b2175c08f0c5d 0x94c17a442d8596 0x153e0dc83c885eb) (w 0x4ec32bc2570701 0x77c12b86288cb3 0x57a12bc38106fa 0x83a32dc2130446))) (q (q (w 0xa3c308465d816e 0xbe2308c36d0c9e 0x6d40d6464f84be 0xef232fc2130422) (w 0xbe2330c3c7034e 0xa0c1964663811e 0x199e0d481d88ccb 0x48204fc06b013d)) (q (w 0xcf412346698446 0x22c327433d8682 0x19b604582f88cd7 0x6ba337c25505f1) (w 0x19c60f081df0366 0x1872339c0890276 0x187607382f9005a 0x175233ac08f0c9d)))) (q (q (q (w 0x6b410645d584fa 0x19e600d809c8cef 0x91a33dc36d0bd5 0x6a41074295852a) (w 0x19fe01280548cfb 0x17ca340c1bb0cd1 0x43407146838352 0x1a1e12c837a8d0b)) (q (w 0x57227cc2d709f1 0x96c277468982ce 0x1086181842089df 0x28e06980a30c49) (w 0x13e219ec33d0659 0x106c1fc44f985be 0x1a2e13f85a68c4b 0xab2346c2430691))) (q (q (w 0x1a4612e868f807e 0xbe2349c04901cd 0x18fc18f469584b6 0xa9e13d82a68c7f) (w 0x1a5e12082450621 0xdfa34cc13b0bfd 0xb4234dc13b04ba 0x9ac27d469d85ae)) (q (w 0xb04174437b86f6 0x1a8619a83208d3f 0xe1a351c07f01c9 0x13ea352c26b0292) (w 0x4e41b744fb86da 0x39a353c15b030a 0xfa424e46a98116 0x1ab60ad82128d57))))) (q (q (q (q (w 0xe6a357c00f0309 0xadc14246b186da 0xb5c27f42b7855e 0x1ace2d0825b05f2) (w 0x1ad6181834d06c9 0x605580ad0001 0x462055c393030d 0x18d2056c18b031a)) (q (w 0x6d4109411987a6 0x2dc10841b58422 0x1ade19a86228c6b 0x1ae617082d70775) (w 0x136235dc03d0309 0x84235ec40b015e 0xdb435c46bf82b6 0x1b0e00981868d83))) (q (q (w 0x157e0c2855f030d 0xab2362c12d06f9 0xa3414246c7809a 0xe5c14882808d93) (w 0xc52365c39b0523 0x91a189c3130486 0xdb436085eb04d6 0x1b0600682f8862b)) (q (w 0x4b40c046cd81ca 0x60c0058180825b 0x1a7e1ea869e8d9f 0x1b46053835701a5) (w 0xaa21a8c35108fd 0x1a3a369c25b007e 0xcec195468f84b6 0x1b5e00782f88dab)))) (q (q (q (w 0x14ca36cc3a107f1 0x3a40c285338312 0x14ce07485328db7 0x15f6299857d0305) (w 0xbe236ec1e50471 0x22c1a846df8d3a 0xcb416c82948dc3 0x1b8e1308295865e)) (q (w 0x3c0cc85710abd 0x15c61a8808b0022 0xf041dd81b90355 0x14ce29981828dcb) (w 0x664364c6c90559 0x135e26b82ac8dcf 0x1ba612d85a10332 0x11c2b7863706a1))) (q (q (w 0xb2c1e0456f86a2 0xeec0dc83c08dd7 0x6ac1e041b98596 0x12e2376c2cb0372) (w 0x1b6c2ca82cb0afa 0x2e425180a10ade 0x22c07380b508c6 0x1594023834d095e)) (q (w 0x1b6a2bec34f06a2 0x36c2518463026a 0xd3c1a880b9016a 0x15f42b1856f0aca) (w 0x36c023852681b7 0x12bc1a8857d0ac6 0x77a06dc34d069e 0x2240734463826e)))))) (q (q (q (q (q (w 0x39c04584c08acb 0x36c1a8804d069a 0xf042b384c28adf 0x5440b0811f0356) (w 0xc9c1b78533092e 0x4c09c819904fe 0x14fc23286db026a 0x39405a80a1069a)) (q (w 0x1342b780b90ae2 0x662299c35101b6 0x14cc12d85a1064e 0x1342b780b90ae2) (w 0x1ba2299c35101b6 0x45a2b3c04d0116 0x159c25d456f812a 0xd341a580db0a66))) (q (q (w 0x147407240db86a2 0x12ee28983510116 0xbe2289c10708a9 0x147612d85a105ae) (w 0x6740cf81e10ac5 0xe6c34483948a67 0x16c4323839a872b 0xffc202815102a6)) (q (w 0x12e41a780db090e 0xffc0c7840887ff 0xc9c16584b90a66 0x3421f82fb057e) (w 0x374251803b0016 0xb425d83510172 0x36c243834d095e 0x9ac1bf40db869e)))) (q (q (q (w 0x36c070835081bb 0x9641c040db8012 0xd4402480da87ff 0xde6124837881b7) (w 0x101606d80e506a1 0x103405c85770a7d 0x3fc1a880e306a2 0x15a2204c0db0976)) (q (w 0x176c23244af869a 0x1f422984af0812 0xd3406d84bb06a2 0xabc37182aa81b7) (w 0x22406d84968557 0x22c202834d06a2 0x1aca06dc351080a 0x36606d835101b2))) (q (q (w 0x3641a886e101cd 0x164c26b85d281b3 0xbb427f40db84b2 0x99417c440585ae) (w 0xc9c17d426584d6 0x11961a784b68813 0x341c040d981b2 0x94c17c44af8016)) (q (w 0x99613283828973 0x11921c1c12706f1 0x3661a880d90092 0xd4605a83430659) (w 0x77a232c0110701 0xb6416744bb8112 0x14ce0e8869289af 0x36606c834d0981))))) (q (q (q (q (w 0x14fe12382c90da9 0x154a2aec0750ab9 0x82c0f045638092 0x10da2b8c1870ad3) (w 0x10fa2bbc0330072 0x15de2bb8475005e 0xba22bec03901a9 0x10822d8c07b07ba)) (q (w 0x294236442187ba 0x1a822edc4ad08fe 0x392323c40d0802 0x188a344c07d008e) (w 0x9d432346a18582 0x1b6e0aa81208c8f 0x612370c22f08fd 0x11c07346e3808e))) (q (q (w 0x1bbe04a80e48dd3 0x73c0f946438c86 0xd8a378c1410366 0x97400a46f3856a) (w 0x1bde1b683808deb 0x60237cc1bb0419 0x180a37dc1450282 0x100435046fd821e)) (q (w 0x19de11186768d43 0xb3237fc14103e5 0x55c2af470185b2 0xe7c1cb4703830e) (w 0x5542c082108e0b 0x1c1e37486e08b03 0x102c30e840d053d 0x121c15a80e9081a)))) (q (q (q (w 0x38408784390092 0x8b437080e1012a 0x1f437080e70e0e 0x6cc37c429f8dc2) (w 0x1be615f86228c3b 0x12da383c22b093d 0x4d40c34709856a 0x1b8402387070e17)) (q (w 0x122437c86408e1b 0x16b424883350d42 0x1fc05084010016 0x117c309848b0e0e) (w 0xa7c37085210166 0x190a37cc70d045a 0x103415f85fb00fe 0x40c309848b066a))) (q (q (w 0x1484059845f0e0e 0x188c116829f0dc2 0x117c37c85fb866a 0x184c290848b0166) (w 0x28411684010e1a 0x1a82309c6e1053e 0x10042fd4643866a 0x117c05c848b0142)) (q (w 0x4840aa822d0166 0x1c1c0f781f10c26 0x121a2fdc6e1053e 0x12342fd80490c8e) (w 0x5640aa848b08be 0x28411680b90166 0x7bc0f886130242 0xa7e370829f0e0e)))))))) (q (q (q (q (q (q (q (w 0xa7c29081350dc5 0x7bc0f8812102c6 0xa7e30986e10e0e 0x4c00586ef0dad) (w 0x123603f820b03c2 0x122c22f84010d6d 0x4d40d981e08bf7 0x184e14f852103f2)) (q (w 0x5140a086e30a41 0xc7a290c08d0c26 0x10431b431f866a 0x1436290850c8c27) (w 0x14862ca80130dbd 0x15c231bc29f03e9 0x39c31b8647826a 0x18de28680470116))) (q (q (w 0xa0e19785a50505 0x782350c08b0dd1 0x18740fc46b7826a 0x1b8e14f850d0282) (w 0x121a360c2d70d81 0xbf411684390bce 0x1034024800d05f2 0x39c01d80e101d2)) (q (w 0x143404681e1040e 0x190221cc63709e6 0x117a2f3c00d0dbe 0x8b4206848b0bc2) (w 0x117a2f0c2f705fa 0xafc116848b063e 0x28405c80b30bc2 0x1004072852701d2)))) (q (q (q (w 0x13cc046850d081a 0x234360431f8c6e 0x1b0605c82108bc3 0x1b0432085e105a1) (w 0x1b8c2d68439063e 0x18dc279808d0a1a 0x82c2ca81e0863f 0x23417d800d0a4e)) (q (w 0x1b7e14f81f88bc3 0x32c198840d06c1 0x3a418b82410052 0x1b7c08d811705fa) (w 0x78421c81b300d2 0x3417c800b05ae 0x23407080e70076 0x18dc279831f0bc2))) (q (q (w 0x17ea014c29f0a1a 0x28405c80b3045a 0xc7c2f082bf0052 0xa631b850d09e6) (w 0x832034c24d0929 0x56c36540cb8442 0x10360ad839a863f 0x612192c3250e01)) (q (w 0x4ac35d44398272 0x178600486ae8a1b 0x17ee08d81610df5 0x18c231ac2250c69) (w 0x9ac1c3463187da 0x13aa357c14b0c6f 0xe1a365c26b04c6 0x7a40e346df8482))))) (q (q (q (q (w 0x1b8e1348386838f 0x1bbe180830b08a5 0x612318c3350c61 0x180237cc1490286) (w 0x42421b40eb81d6 0xe424a460181f6 0x147e1d3851e8e1b 0x1a7a2d8c35b0b61)) (q (w 0x1f437e469f86a6 0x1c3e04786b68dfb 0x18b21abc3570a29 0x10042df451586b6) (w 0x173e1a685ce8b7f 0xc8a316c0090c81 0x8b40bc432386a6 0x187e115861e86a7))) (q (q (w 0xb9a31cc35b0c71 0xd2c1b042e786b2 0xd361a684208e23 0x1452118c23106ad) (w 0xe941c54357846a 0xd561aa85d08717 0x1b9a210c1070c35 0x59c1d04515809a)) (q (w 0x174609a867082cf 0x612155c27f0555 0x934173461b826a 0xdf432b838685cf) (w 0x1c4e00481de8dcf 0x12ea0aec15d072d 0xb041914715826a 0x4d404481d68647)))) (q (q (q (w 0x1c5e01481da83af 0x76a16dc2db05ed 0x68c0904719810e 0xda61b483b08e37) (w 0x84238ec04b0309 0x12c313471f8176 0xeee16583ba8c4f 0x61a390c0b70659)) (q (w 0x6a41064723807a 0x4bc38d81da8e4b 0x12c0c34727801e 0xbec13185968e53) (w 0x97c1bf472b85ee 0x1c4e00587128e5b 0x762154c2510551 0x4c438d41d9826e))) (q (q (w 0x77a098c1db03be 0x93423a472f811e 0x8e12680228e63 0x1cce30e86fb0241) (w 0xe9e1d583a70995 0xd8228fc2290a3d 0xf9c0fb473581b2 0x10be13a842e83ef)) (q (w 0x114e03d807108a5 0x1cde0cf83d70391 0x11722bdc2290af5 0x125a054c0a9015e) (w 0x114e229844d00e6 0xcaa39cc0d9081d 0x169616585a50e56 0x986130826709a9)))))) (q (q (q (q (q (w 0xa9226ac35d0549 0x1cae1d5824d0072 0x1c92382c1590e09 0x49c2ae473b82b2) (w 0x6560a281948e7b 0xa8a39fc1a9077d 0x168a151c24d0752 0x4ac0c245a3823e)) (q (w 0x1d0e01682308e83 0x17fa2f2c3090bc9 0x178423147458272 0x4dc37381490296) (w 0x1be4373452d8a5a 0xecc2e1474786fa 0x195c12343b38bb2 0x1aee09c86ba8e93))) (q (q (w 0x186a2afc04b0abd 0x8a411c474b8096 0x1d3e114840e8e9b 0xe6213dc27b0731) (w 0x177c166475184fa 0x8a427245df8782 0x7de11481f689cb 0x15ea25fc3eb097d)) (q (w 0x10420bac1750806 0xc241af407780ee 0xd7e01c817c8613 0x15ee1b683c50e91) (w 0xe6223bc45308ed 0x16123a4c16302da 0x8a408c475380da 0x130e1e584c28233)))) (q (q (q (w 0x15ea2b0c5610301 0xe4118457b873a 0xd4e01983528eab 0x144628885450995) (w 0x11823abc1e70471 0x10540d0446183ce 0x10560c785728343 0x10e2031c0630341)) (q (w 0x56c39141a18096 0x6741ee85e28873 0x92c17f86208bc7 0xbfe1d284b68497) (w 0x126a384c709088d 0x60a1eec3dd07b2 0x11c2391c1550322 0x7b4226470d8e1a))) (q (q (w 0x1d422541ed83ce 0x612226c2e508a6 0x9ea094c1930252 0xcd4388427b873a) (w 0xb40be475988d6 0x12c41f484b48eb7 0xd4e0c783528ebb 0x10ea3afc3ad096d)) (q (w 0x8ec11c818f03ce 0xa2e1c8828a8ec3 0x10a23b1c35508f9 0x1d5a214c339066e) (w 0x3ec21147658436 0xd8418d85be8ecf 0x3ec117823c8637 0x5de0bb823c845f))))) (q (q (q (q (w 0x20c01f813b0de9 0xdb42a645bf802e 0x19404b46f589be 0x1cee111873a80cb) (w 0x1c6233cc1f10cf1 0x10723b4c1ef034a 0x42421a476b824e 0xf3c261476d8206)) (q (w 0x1dbe09d836e8987 0xf82159c2b30611 0x1322184c1e70602 0x37a1f0c4d107d2) (w 0x125206fc07d0076 0xf6c24b477183ce 0x133a24bc3dd097a 0x151e2a384bd07aa))) (q (q (w 0x11ea11dc22d0475 0x58c0904773879a 0xf5c1e9849a82c7 0x1dd628c840e87a7) (w 0x1dde12683010c41 0x11ca3bcc3d10931 0x13123bdc47d07d6 0x12723bec4cb07d2)) (q (w 0x1202249c49307d6 0x18ac24a448187ce 0x1e06215847a8eff 0x112a3c1c10708b5) (w 0x127a3c2c0fb020e 0xc0c18d478787a2 0x112218dc073081e 0x1172224c0f501de)))) (q (q (q (w 0x3fe224844b01fe 0xaa2224c24d0999 0x138c1b042a9850a 0x3e4082844a8f13) (w 0x10dc07a843281f3 0xf3c26040f981f2 0x112e13f8394820b 0x1e2e26883eb0959)) (q (w 0xbe23c6c0090b59 0xf34254478f86f6 0x1e4612283168953 0x1e4e047813b0b59) (w 0xf34267479586de 0x9643c744cf8796 0x1e5e37182ac8f1f 0x134a3ccc00f0dcd))) (q (q (w 0x96417c479b8796 0x129625f84a48f3b 0xc5a25fc5bd0959 0x1e7e17b82fb04c6) (w 0x18ca3d0c25909fd 0xb6c1e4463384a6 0x22430142db8afe 0xec04680e48aff)) (q (w 0x1e8e165862c8c07 0x113238bc08d0e2d 0x8a4101444d838a 0xa8e1ac82a28407) (w 0xe2a1a5c34b0c61 0x8d4075438b87d2 0x18c61ac872a81d7 0x13822f2c34f0bc9))))))) (q (q (q (q (q (q (w 0xf4418444e1845a 0x15761e8855c8613 0xd4a20ac22d0829 0xeb40bc4353875a) (w 0x1e9611585728e57 0x15f2119c23302f9 0xd6c051435d86ba 0x8e1ac80228147)) (q (w 0xaca1acc2290e6d 0x8dc1ae42b3869e 0x8e1ec8022869f 0xb3c16c82450cc9) (w 0x2e430342cf8506 0x23405c852086b7 0x110419a84348a43 0x1996398847a8afb))) (q (q (w 0x1cc622c83eb089d 0x1cde21e83ed0881 0x1e9e26683a9096d 0x1e623d4c0290e29) (w 0x1a1c1ff878f0286 0xbd617a82468d0f 0x11ca3c7c3a50965 0xf9c25644818902)) (q (w 0x1eae18084c08f33 0x123a227c107089d 0xb1c1df47ad845a 0x40c07d845c8f5f) (w 0x1ece07d84748f63 0x11ea3dac3430655 0xfb426447b781f6 0x132a3ddc4ad0f73)))) (q (q (q (w 0xea425a478f8f1e 0x11f225ac78f0746 0xca21d1c47b0746 0x10ca3c7c2bf0662) (w 0x1352219c109020e 0xa542dc44d584e6 0x9741b8429584fe 0xe5613f856d072a)) (q (w 0x157a3dec1a90a35 0x51436d455f826a 0x6ba3dfc185030e 0x47408d81dd0262) (w 0x1682098c3870d5e 0x1eba0d7c51d05a2 0x1b5c32b41dd878a 0x113622684768d5f))) (q (q (w 0x11de24f876b0999 0x15c02e816b0055 0x5ae23b848e80bb 0x1b7223bc1ed0479) (w 0xa1415746dd842a 0x1ebe12e856c8ed7 0x18aa3e0c3d10939 0xbfc268462b81b2)) (q (w 0x54e0a9872a85ff 0x10d2276c00d09d9 0x11d2076c0f701da 0x17d221ac4790ec6) (w 0xf3425945f581b2 0x149e27685268967 0x11023b1c109087d 0x42422247c38212))))) (q (q (q (q (w 0x11e607d84788f8b 0x18123e3c0fb08f9 0x41c22c460581b2 0x1bce06c86f28f93) (w 0x1d3a085c10b0d11 0xf6c39c47cb81b2 0x1f3605e852687b7 0x10d2366c0c10d99)) (q (w 0x23436644358bea 0x11c34245278a4e 0x1b3606c83628d0b 0x11f23e7c3cd0999) (w 0x129c3a7431d863a 0x1d3e06c847d83f6 0x11d6258858508e9 0x123a258c3cd0995))) (q (q (w 0x95426e47d18eaa 0x19ac3e687748fa7 0xbfc0fd84a70452 0x149c28c47d581b2) (w 0xbfc25382290e72 0x1f560fd866b0faa 0x18fa3ebc0d90f11 0x1e1c06c87d7010e)) (q (w 0x1d3c05481fb094e 0xcc426487b105fe 0x10bc258463f8faa 0x21c372442f8ee6) (w 0x10d2258c2bf05ee 0x10d60fd84a70452 0x11f606c82ff08f9 0x11d623a86330c89)))) (q (q (q (w 0xc7606c85f50639 0x129c17a82bf08ea 0xcc41a3834503f6 0x11d421784b288eb) (w 0xc72217c33108fa 0xd1c19882f5057e 0x12c43c242f5868a 0x1dca18ec1fb086a)) (q (w 0xbd41b7831d01f6 0x129c198842f0f66 0x132431f87d503f6 0xc761fa861085eb) (w 0x11fc129875305f1 0x10be06c84e4868b 0xa5c3288345048d 0x188a1a2c61106da))) (q (q (w 0x19441a4443587da 0x11d6308836d052e 0x103a10dc21b0e99 0x3641f682290f4e) (w 0x11f6120868c881f 0x103c23387650931 0x7ec11487cd0a32 0x10d2207c2f508ea)) (q (w 0xafc20784c90152 0x17a054c3310bda 0x2740638557032a 0x14643dc8738818f) (w 0x8a418e87a70a4e 0x1322207c0a905ea 0x10bc2644345868a 0x103c1a287a7086b)))))) (q (q (q (q (q (w 0x23c337447585ea 0x11d428c86450963 0xbd4054840f068a 0xd1608184668153) (w 0x1e9c3e68519085e 0xbd405487b1063a 0x149c3ba440f83f6 0x103c18e87a707da)) (q (w 0x11d606c82f50452 0x1e9c11480fb0f01 0xc741f6847501b2 0x26217ac2f50152) (w 0x184c2938529018e 0x1f0c23c8081003a 0x103c32282f50a26 0x11b2040c0a901d2))) (q (q (w 0x3641b080a98206 0x31e04082fd0662 0xbf41b0841f0f05 0xd1c040833101b2) (w 0x166c2d64081818e 0x15dc2c48178818f 0x83c0d386da85eb 0x364069431d8422)) (q (w 0x103e059855481a7 0x1aa223ac25f0a49 0x23c06344e58166 0x144e0c486ce818f) (w 0xa5e14b828f0a81 0x1cfa293c2d90c29 0x127a16cc2d905c6 0x3aa171c4cd024e)))) (q (q (q (w 0x149c1a440eb81b2 0x20604084ac8aab 0x1dfa220c4150881 0x155e06c82ff0eba) (w 0x11aa2bbc35509a1 0x15dc26441038206 0x155e38385570f0e 0x10de22e8101086d)) (q (w 0xacc10e83070831 0x62c06c823906c2 0x11b40f38573031a 0x127c25b82870662) (w 0x636289823c8317 0xa5c24780a90315 0x2042ab85270692 0x13cc14b85548317))) (q (q (w 0x62e04085570316 0x1f4c06c83310f11 0xa1e0c583470c8a 0x182432287d30f09) (w 0x2041a3828701d2 0xa042a0418b8316 0x1152143c34707ea 0x126214bc45907d2)) (q (w 0x1e542ec42b38d56 0xc1e0c5808107e2 0x482063c317018d 0x1da438c834783e2) (w 0xb640d4847d018e 0x62c04083070e76 0x2c02a82f4818f 0x123c2d68195000e))))) (q (q (q (q (w 0x23c341815108de 0x1e9c05980c1018a 0xa1c3c9867d0e4a 0x20439d80c7044a) (w 0x10da040c18b060e 0xf2c25040c781da 0xa6c1b140ed87a2 0x62e06c832101b2)) (q (w 0xd9206ac0d901a9 0x36406b428781b2 0xa6e06c82e881af 0xa92150c0d90541) (w 0x36427442a581b2 0xa2606c828885b3 0xc6a08cc0d90231 0x36421542e981b2))) (q (q (w 0x754004818681b3 0xbd6004870a83ab 0xc1e229844d08e1 0xa6a18dc2bf0bed) (w 0x9cc1504321857e 0xd8600485e68693 0x3521b1c6d707fd 0x3aa078c03101e2)) (q (w 0xb406a40a7814e 0xfd60c886ba86cb 0x1b3220cc08f0d29 0xa3415d442b8562) (w 0x10de15882868577 0x332226c3ad0e71 0xe406b405180a2 0x114e2a783f881af)))) (q (q (q (w 0x91a22ac22d0e71 0x135419444598baa 0x99c13185b88653 0x39c02180e088bb) (w 0x12ec34185208087 0x11f636482ae88df 0x78217ac15b05e9 0xa3c1404499840a)) (q (w 0xa3e11182108503 0x34a250c19f0959 0xe9c39c44bb805e 0x13ce1f1873889d3) (w 0x144e11483e70e71 0x8320c6c15b0319 0xdb43d34521844a 0x145c39c452785fe))) (q (q (w 0x153e19887348a83 0x14c600c80830a61 0xefa2aac1390e51 0x4740d3831d064a) (w 0x15ce19a86048aaf 0x1ce228fc51f09a1 0x5a409045778a22 0x6ee0dd81810df6)) (q (w 0x141c09a8499026a 0x13341b484d08933 0x67402384c709ee 0x132416084070802) (w 0x1ea426084990d82 0x78409a85ad09a6 0x82c3744369826a 0x4d4370836903c2))))))))) (q (q (q (q (q (q (q (q (w 0x3dc0f1856106d3 0xf4223804708fe 0x141c0d181350f7e 0x134417f84f2880f) (w 0x1efc025840702b6 0x141c0d1836909a6 0xda609a85ad0f36 0x7821a3c1ef068d)) (q (w 0x2241b4c13506d2 0x1b41b287be880f 0x101c23f80f30dc2 0xd1c1b481d308b6) (w 0x3cc2e0855a86cb 0x224260847f0dc2 0xda40e883650e1e 0x8321b2c34708b6))) (q (q (w 0x7441b281550376 0x1a0c0ddc36903a6 0x74427984d283a3 0x4dc2ff436589a2) (w 0xdcc1b282ff0a22 0xbd41b4436583a2 0xbd4370836485eb 0xda404784c107aa)) (q (w 0x6ec38a81d109a6 0x132405784ac8377 0xbd61eb87ca83a3 0x1621b2c3010e69) (w 0x7e123801f04ce 0x1c82133c28d0585 0x9fc26d42c38686 0x60c09f84f686d3)))) (q (q (q (w 0xf94264418382b6 0x19a224cc4d307cb 0x9b42cb44c78442 0x17a204bc0970136) (w 0x3a4072409b844a 0x146029805089b7 0xfe2279c4010479 0x8dc06a4561840a)) (q (w 0x166e24c87388b2f 0x115a2dcc4df0e71 0x115a2e0c47b01ea 0x131423d84bd05d2) (w 0x17661e78738897b 0xe5a22fc64308bd 0x1e9c39c439782b6 0x5042ad81208bcf))) (q (q (w 0x284059845e8bd3 0x83a22fc229090a 0x117c24545338a66 0xa424485330172) (w 0x1222014c229090a 0x122c237845f88be 0x11be11484850172 0x11bc244c0490ac9)) (q (w 0xa624384910052 0x10a237c07f0d25 0x1214112846f0112 0x1c5c22f40438452) (w 0x10c05c82070916 0x121c11484850052 0x122424340298922 0x1a0430b87248087))))) (q (q (q (q (w 0x4ec009812f06de 0x22402485ad03b6 0x1c5c02180b90bbe 0x8a424280290352) (w 0x8ac23f8483090e 0x22423f4029845a 0x6cc09040438e0e 0x61438181e1028a)) (q (w 0x117e0268715026a 0x1ca414f820b03ad 0x117c0598117026a 0x1c1c021854301ca) (w 0x10e014847f009a 0x5860b0827f0179 0x61c0b0820b0d6d 0x16640268543026a))) (q (q (w 0x394086819100a6 0x10c30d8089009a 0x1c1c014847f009a 0x8a432384a28087) (w 0x39c02180290e0e 0xa423f804708fe 0xa623f87070112 0xa4021c0cf0dc1)) (q (w 0xab20b0c7390053 0x10820ebc2af051a 0x182c300428d842a 0x442d6429f81d2) (w 0xc0414344218026 0xdfc2e2838688bf 0xfcc33e446f8a36 0xdbc2e183bd064e)))) (q (q (q (w 0x2ea241c1a9050a 0xe4c3928213044a 0x11bc241856d0bbe 0x2415681d7055e) (w 0x6a4007808f0112 0x1cec09042ad8842 0x4bc34183930c3a 0xef2237c1a903c2)) (q (w 0x120c1c4846f049e 0x2c09d81d7055e 0x10840d482ad03c2 0x11be005878c855b) (w 0x17a2241c2ad096d 0x78433e85af02ca 0x19da0b2c1a903b6 0xcc41b24485823e))) (q (q (w 0x17e089805e890f 0x122e12182c50da9 0x1d5a07ec1e501f9 0xf8c26844918802) (w 0x44a251c4d307c7 0x16e02d8059002e 0x8e228dc6830945 0x100410a81e301fe)) (q (w 0x20c04482250a36 0xe8207fc4a30e4a 0x155c25583f90dbe 0xf1c32a815f06de) (w 0x128c210811d023e 0x74c3df815e823f 0x47c251846f0a36 0x168c07f808f0412)))))) (q (q (q (q (q (w 0x177207fc0830a36 0x11bc07f855b0f7e 0x3fe28d81d30946 0xd7a08fc66103f1) (w 0x54423f83fd0802 0x48424782230e4a 0x1dbc3308483026a 0x3fc2d681410246)) (q (w 0x19a20afc51b0946 0x47a0e9c7250c3a 0x74c3b785df091a 0x5940a0815f0172) (w 0x128c28d80ff0b5a 0xa6c15f85aa81ff 0x57e1fd829a823f 0x3fc253842d0945))) (q (q (w 0xefc17e85a883a7 0x10f41f5844486bf 0xbf40e987aa8743 0x78c1fd83de83a7) (w 0x11160e985f3087b 0xa6a246c76f03c1 0x74c1fd848d00da 0xefc16584a5057e)) (q (w 0x128c25384450786 0x10f428441d381fe 0x1bac1de87ab0786 0x3fc25184a703a6) (w 0xfec3d5829a887b 0x1bac25283c1057e 0x3fc25184a703a6 0x1bf41d040ff887a)))) (q (q (q (w 0x41c084877b0e62 0x89432e41d381f6 0xe841ad87b08743 0x40a1adc1d301d2) (w 0x1f1a081c34507d2 0x40c04d847907d2 0xbfa081c35b03a6 0x9043e941d38532)) (q (w 0x3de07b84e0868b 0x54a0bcc23702f1 0x82c0ea41538452 0x8de07a82e883ab) (w 0x1d8211ac23506b9 0xea4011422d845a 0xba62e084bc8047 0x1d02098c26b0261))) (q (q (w 0x1f4374426b8096 0xd76377829a86b7 0xefc15f82e507f6 0x1b410784a307e6) (w 0x4821d4c04701ce 0xdfc1e381850292 0x132c1df80470272 0xf1c09043c18946)) (q (w 0x11c1df86a70292 0x131409c838106fe 0x1d7412683c107d2 0xa6c12482bf0a2a) (w 0xfec0aa83050c42 0x2e415980750946 0x1b7410643c181fe 0x2e414b82b30782))))) (q (q (q (q (w 0x40c07f84010752 0xc140f4811e8753 0xacc03a84a307f6 0x172208fc29701fe) (w 0x47c182c0b90cb6 0xd6c182411f8752 0x1d5a182c11f0172 0x40c200820f042a)) (q (w 0xea618280ff0566 0xf0608183e90eb1 0xb3419282450db1 0x79c2d484a3077e) (w 0xfec1d482090602 0x55407f82b305ca 0x160c09042e5860a 0x8341118221008e))) (q (q (w 0xf0422042e585ca 0xacc04d81030602 0xb9437e848f01fe 0x802081c305023e) (w 0x40c3c5411f816a 0xafc180815e8207 0x12c3cb415f80f6 0x97429281a10292)) (q (w 0x8060f3849e8343 0x79c23842e581fe 0xfec1728504860b 0xc9625183bf0786) (w 0xc921d4c3010535 0x11fc07f849f02be 0x10b426041038206 0xc96251810302bf)))) (q (q (q (w 0xc921e0c2cb0c5d 0x13041fd82cb06be 0xf8417284a30206 0x11ac1f4846685cb) (w 0x63c0178178864b 0x63e280868e82f3 0x1b5a1afc02d0d65 0xffc25782590f42)) (q (w 0x3fc0d484a687d3 0xce019844681ff 0x10f636281490259 0x17e20abc1570d9d) (w 0xf6c2384441827e 0x1c41a743db88f6 0x13d41c587c0888b 0xe423f44678ef2))) (q (q (w 0xe425b446b896e 0x2fe05f80c8891b 0xcbe19684d7065d 0x12da252c01309ed) (w 0x1ec23d44498892 0x1d422b447b8936 0x115e173829b0936 0x126e00b810f0131)) (q (w 0x17dc2d8806908f5 0x1a62fb86650536 0x57e17e830102bd 0x26214dc139030d) (w 0x5820dec09d037a 0x69c17241618532 0x1b2c357447b8946 0x11f2255c36d04a6))))))) (q (q (q (q (q (q (w 0x1340c384bd8026 0x116622e84588997 0x117627c845d048d 0xb9a1b0c3af06c1) (w 0x182c3c242e787b2 0x12c28143d981d2 0x128c014857689af 0x135c1b9869909c3)) (q (w 0x122227cc2990906 0x1a6427444898172 0x123c24183730946 0x13a614c802909f2) (w 0xe6c0a88179088d 0x1c4a0bcc48f06e2 0x1a6c2e2856d0c52 0x9fc2d3813b04ba))) (q (q (w 0x5e613f81788a07 0x5e41d584bb0885 0x28414c8029091e 0x9fc19780b7018e) (w 0x13e4274850308fe 0x31e24482990906 0x4c00885690735 0x140c2b6832f06e2)) (q (w 0xfc14c848304fe 0x1a642a384e082f3 0xa64241817906e6 0x5e426180c682f3) (w 0x130a063c2990906 0x114a0bcc2990906 0x1c7c1088171018a 0x1c6c1c384c70486)))) (q (q (q (w 0x1c4c1c981e10296 0x154c2b185a70012 0x1a641b9869b0276 0x75a062c2990906) (w 0x1b8c15e814b0e26 0x1a6c12e813b0b8a 0x169c1c680c482e3 0xdcc26b819702e2)) (q (w 0x31c14c84830d32 0x90413482a8818b 0x126401485b882e3 0x135c14c848302f2) (w 0xabc06381d7050a 0xaa606287130be2 0x1efc23e81a30bf9 0xeae025813509ae))) (q (q (w 0xa4229c1730b71 0xaa41d5848f0532 0x31c14c84830932 0x11fa062c0c502f2) (w 0x1262017c447005e 0x3ec23f40ff81fe 0xab424c85b882f3 0xa6401480c70a1e)) (q (w 0x116c35a84c08553 0xaa42df82b107b2 0xfc1548553018a 0x5c41c342a9818a) (w 0x1a6c287857682e3 0x10e409480ff02e2 0xa6401482a9026a 0x316062803f018e))))) (q (q (q (q (w 0x1b4a063c0090825 0x96c26e850104ce 0x14740748017007e 0x7bc03241298106) (w 0x26416f805080cb 0x5a402b850100ce 0xc42012c67f004a 0x19e400a806704a2)) (q (w 0x94090812f0a62 0x4a430587b100ca 0x3a414f803f002e 0x65c0a740178106) (w 0x3340b783f8804b 0x6a43c5403f844e 0x1682028c4a305ca 0xc4c16b8057811e))) (q (q (w 0x5c143406789ce 0x19e15882fd00ce 0x130200bc01707b1 0x19c20c801708be) (w 0x1a2c3dd40178562 0x116200bc051002e 0x120c168850306e2 0x106404785a10a3a)) (q (w 0x14414c8017018a 0x19e3af8454802f 0x119204cc11d0b3d 0x4e43a34129801e) (w 0x4ec12b416f895e 0xdf40a586e682e3 0x9bc0a683868297 0x4d42b880e6829b)))) (q (q (q (w 0x20c2e841ef808e 0x95e0eb8246844f 0x95a133c1c50a31 0x6cc0b1425784b2) (w 0x5fc38a81e10882 0xa7e112872484df 0xaa625185870931 0xab6007800909ed)) (q (w 0xdfa16bc1b30a69 0x1cca0a4c149027e 0x6040ec820d02d2 0x2340f741d9826e) (w 0xb7e1eb873883df 0x134a188c6f709a5 0xc424a43138dd6 0x1d424f40318876))) (q (q (w 0x1904073437d88b6 0xf6621184c08757 0x118a209c595030d 0xa74310443980da) (w 0x1cc18180d5053b 0x12da039c4030816 0xb2c26940338066 0x6960d284d28597)) (q (w 0x134a0d3c1a709a5 0xef42694303878e 0xefe1df84d2877b 0xf221b6c36d09a5) (w 0xebc1b943c7875e 0xed61da84d286e7 0x6b21dcc3b909a5 0xebc16841ad875e)))))) (q (q (q (q (q (w 0xf161e284d285a3 0x134a127c24f09a5 0xb2426942c7858e 0xb4e1d782d28593) (w 0x134a1dbc3b709a5 0x164426941a98352 0xdc61d783708793 0x1922205c5ad09a5)) (q (w 0x1944269443b875e 0x116627584d28883 0x134a232c3af0ce5 0x1ae4269448989f6) (w 0x126637684d2892b 0x19c20dcc1b909a5 0x14fc26944a3875e 0xc5618a84d28977))) (q (q (w 0x134a26bc67b09a5 0xeec269442d885a 0x138634184d28777 0x134a274c66709a5) (w 0x1b9426944eb8caa 0x13ee2d984d289f3 0x134a130c26109a5 0x198426945018b4a)) (q (w 0x14162ef84d28a07 0x134a284c6b109a5 0x1bd4269451b8af6 0x130e1d784c28a4b) (w 0x133a298c3af0a8d 0xebc16d44cf875e 0x7760ee84d285b7 0x4c20d7c3af035d)))) (q (q (q (w 0xebc2404131875e 0xe561d783948903 0x134a076c3af01d9 0x1e4c26940818102) (w 0x13f627e84d28a67 0x134a18ec31d09a5 0x16bc269453f8e76 0xb3e1d782ce8a8f)) (q (w 0x134a241c48309a5 0xebc32f416582ca 0x15961d7869c8aaf 0x134a237c46f09a5) (w 0xebc24244218842 0xcbe1d7832e890b 0x134a2b4c7bd09a5 0xa7c269415f82be))) (q (q (w 0x12ae25584d2853f 0x17421e0c3c109a5 0xebc1134571875e 0xaa61d782a8844f) (w 0x166a1d9c3b309a5 0x1e8c26943af875e 0x134e29384d28af7 0x52293c3ef0959)) (q (w 0x1e7c18b82ed04da 0x554281812085db 0xc5e2bc86cf06de 0x1cd22bcc4c70419) (w 0x22c07282fd01d2 0x161e00986d7008e 0x106c090816d07f1 0x5fc2bc8207034e))))) (q (q (q (q (w 0x15942c38331062e 0x4c09586d70b2a 0x11c35080b90272 0x81e12d851482ff) (w 0xf8410382ff0e71 0xf44115817f09ee 0x11c35080b9093e 0xb2c141417f83de)) (q (w 0x81e076873883df 0x1e4218bc2fd0a9d 0x98415d441b8482 0xd5c260426189fa) (w 0x13f608487368577 0xcba06ec26301b9 0xe3c1de42638692 0x10c06843498416))) (q (q (w 0x4822c3c0a10087 0x6dc0d645918df2 0x11b2064c20f0192 0xa6a0dbc4ad0696) (w 0xd2e0ad829b808e 0x123c1a5837302dd 0x16602c81168697 0x6ba2cdc08f0ae1)) (q (w 0x5c0b041af811e 0x1066177841882c3 0x143c1aec35d0981 0x20c20c82bf00da) (w 0x914188876a8107 0x91a2cfc2cd05a6 0x75c1b985c50592 0x241c0856d018e)))) (q (q (q (w 0x20c004859f018f 0x20e008800f0832 0x130415f806d0751 0x31c04183a9892e) (w 0x132220cc011001e 0xc441d445858b0a 0xb4c0418011001e 0xb3412282850832)) (q (w 0x10640048011055e 0xea4163818e8753 0x167e04283a88833 0x146421ac4350959) (w 0x53c38281208b4b 0x1694281819703ea 0x53c2bc45a789be 0xe4c1dc819703ea))) (q (q (w 0x106426f85a70b4a 0xabc0078311000a 0x240eb824704d2 0x167c27782c705e6) (w 0x161d482ef0106 0xab423f85850959 0x10642cf80f9000a 0x1544277400580da)) (q (w 0xbbc17980050876 0x138c14340058752 0xea42cf868f0562 0x2143c24005800a) (w 0x15b2002c3a9000a 0xea417980050012 0xffc1e98576800b 0x20c14c8029001e)))))))) (q (q (q (q (q (q (q (w 0x14165837307c6 0x20c1ed414f8752 0x140a783e10746 0x95a0cbc2990052) (w 0x13bc00784ed0b8a 0xea40cb82c705de 0x75c1b9836283af 0xea417982ef032e)) (q (w 0xa142784197800a 0xbbc179843b048a 0x75e0a780050752 0x11f212bc08501f1) (w 0xa6401480d5005a 0x53c179806d04ae 0x63c1d48197000a 0x161d481d7058e))) (q (q (w 0x1b41ae40298116 0x31c364414f857e 0x1240078083092e 0xa40a78011000a) (w 0xc4424b814e818f 0x44063827f05a6 0x1f40418029001e 0x16340024029800a)) (q (w 0x13fa002c0110052 0x202014c2f1061a 0x1e6439c408385a2 0x9141a08082818f) (w 0x1864002879c8107 0x4ce0998310829f 0x65e13f82cb0bdd 0xfa20ebc3690a6d)))) (q (q (q (w 0x9161b6814f092a 0x95e025825b09fd 0xab4134c04b0d65 0x1c1421e8120850b) (w 0xb1e1b6815b0a06 0x1be42c8821f0639 0x108433186ee843f 0x1b428542d385fa)) (q (w 0xba4260824d0c42 0x1b841d9836706da 0x3fc0d483fb07fa 0xfe2174c3e50906) (w 0x4bc09081bf0692 0xba4040808f03c2 0x8240d4801705a6 0x3fc0ac83e509c2))) (q (q (w 0x3fc0ac84e1068e 0x6ec25642d387ca 0xbbe079823485d3 0x91a178c1590e4d) (w 0x374162833d04fa 0x37633a82eb0276 0x5f2179c0f30889 0x1aa219ec3fd0802)) (q (w 0xec07343418172 0x2e41aec08b0693 0xf9429e879886c7 0xc9c2ab43a3805a) (w 0xf9413f846a864f 0x16521d4c3a307c6 0x56c27b8135064e 0xf8c1f283a9091e))))) (q (q (q (q (w 0xdc2193c799005a 0xea627b840d0272 0x123c1d1855908d5 0xb43cc83270752) (w 0x44c02e432787c6 0x5202ec4dd09ce 0x11ac2474113829a 0xb4008856d055a)) (q (w 0xf941f183270116 0xf941ce8750864f 0xc9c3cc43a387c6 0x16040da8120864f) (w 0x1cba1d4c15b0306 0x10241cc43db85e2 0x12141cf808f0be2 0xf8c0ac83e507c6))) (q (q (w 0xe3c22082468733 0xb4c0b243e9873a 0x5f2169c3e5011e 0xbbc25b43ff88d6) (w 0x17b2177c47f08b6 0x127c177800509fe 0x1b4047808b0012 0xd14121815b091e)) (q (w 0xd7c2cb440984aa 0x11fc03880f505de 0x127c204834508b6 0x1aca177c15b091e) (w 0x10043ad435f8092 0x7c08b440d87fa 0x139409e802b027e 0xbbc20682ed01ca)))) (q (q (q (w 0x123c0ac815105c6 0xd14255824302b6 0x9541f2840905f2 0xac02c401f8482) (w 0x11bc0ca809b01ca 0x7c1ed81a905a6 0x102429482f904da 0x56c120834504aa)) (q (w 0x48200fc3e502b2 0x8240a083f90606 0xf6c0b2840b0102 0x1660ac83e5002e) (w 0x2a415c86f3088d 0xffc25b809b0dfa 0x11aa04dc3fd0802 0xedc10582330756))) (q (q (w 0xff41fc809b02a2 0x2040fa849f02a2 0x1640ad848f05c6 0x1ec4368409b87ca) (w 0x56c247847f08d6 0xd4c223411788da 0x45c04580e70076 0x123c0a882250412)) (q (w 0x9209fc4b702b6 0x6400982650136 0x138c336866b0936 0xfec03583df05fa) (w 0x4841e283c302b6 0x8040ac83f90606 0x132409f808b00b2 0xf941f480810802)))))) (q (q (q (q (q (w 0x106c2764019803e 0x91c00c840f09ca 0x132409f83f9078a 0xf941f480810802) (w 0x132408b8019803e 0x3402a40258802 0x21400d811105f2 0x9c1ef82fd09c6)) (q (w 0xfec27981890b12 0x1384100401b81f6 0x11fc012801b03c6 0xc0c12381210032) (w 0x4fc1fc83c3078a 0x56c24781590102 0xf941f484c90802 0x93c1fc4019803e))) (q (q (w 0x9611286450037 0xbf427180850d29 0x6c19880a90e6a 0x6e1c483e9004a) (w 0x2a411d818f0b11 0x6c10a820503ba 0x7c1f48019004a 0x56c24783e50712)) (q (w 0x6e1f282068033 0x1e9200fc10d0c05 0x9624f84470212 0x12e202ac3c107c1) (w 0x122202cc247062a 0x110402c824104be 0x122202ac05506da 0xbea02cc25f0956)))) (q (q (q (w 0x193c12f837b0772 0xde01b841080d7 0x5cc26f851908a9 0x107c21b82a68103) (w 0x13043ce825905fa 0x1b4038807b08b6 0x15340bb80d5093e 0x114c10081730e72)) (q (w 0x35603d869e8137 0x127c11482e90f59 0x45e39c810d8456 0x1c2422f413f896a) (w 0xb405083a88283 0x7220acc3570846 0x1c6c0654177821a 0xe442b040cb8242))) (q (q (w 0x193c098837e8393 0x7d602c825f0276 0xb2c00c853f0195 0x23c205812f0b2a) (w 0xa341fc420980a2 0x1254170845b071a 0x14dc13e8247083e 0x12fc27d859d0676)) (q (w 0x14404782090f76 0x135423f4209821a 0xbec29e85370492 0x8a625b86410b3a) (w 0x1c24015836300bd 0x7240ca82a10c6a 0xd1416d85a304da 0x9f412385290962))))) (q (q (q (q (w 0x5c25b83fd04e6 0x6ec19383e5011e 0x8243cc81a300a2 0xcb4105839a8057) (w 0x8a416283710056 0x1440478799064e 0x8241f283fd002e 0x2a41a287d68057)) (q (w 0x17e19883430676 0x77c02f81f50055 0x82402883e5011e 0xbc41cc828e8057) (w 0xac09781cf0242 0x8243cc80510346 0x5441d1805c8057 0x11fc07b817d088e))) (q (q (w 0x2c16282f90a7a 0xff400385950026 0xe840dd848f064e 0x78c0f0812307ca) (w 0x8243cc802b03b6 0x1d5a003c10d011e 0x89405d80e501d2 0x64109820d042a)) (q (w 0x1654003849f0596 0xae086800f0016 0xc9c05080ef01a5 0xcf202ec10d08fe) (w 0x1ab42ab848f02a2 0x14f41d0846d00ba 0x2c01583e5064e 0xae0918007001e)))) (q (q (q (w 0x6418983930791 0x97c188405d8426 0x3be29080ba80bf 0x43423680fd08b5) (w 0x1bf4054822c81ef 0x834247821501ee 0x127c077817f0166 0xde2077c05d000e)) (q (w 0x3de26683fb07fa 0x3dc17d806d01ad 0x11fc27b848f05c6 0xc4c2e5857b06ce) (w 0xac02f80070596 0x43402e80a1096e 0xac00c80ee8057 0x116c219861e8057))) (q (q (w 0x63c13d858b09ba 0x127c0ee828504b6 0x71c22d405d800e 0x914171827b09ba) (w 0x127c142825b091e 0xfec02e810d033a 0xf8400c800707ca 0x674003816a80bb)) (q (w 0x18b4209405f8056 0xac02f831f0772 0xf841f2801900ba 0x661f083e500b2) (w 0x164a015c7870e71 0x11ac295405d8d92 0x17e23f845b093e 0x87c05080f301a1))))))) (q (q (q (q (q (q (w 0xdfc02f848f0e46 0x3c4053844708da 0x116c299849f04be 0x17408684b708fe) (w 0x24042808b001e 0x16412f84c900da 0x13243c38354801f 0x1642688533021a)) (q (w 0xae086802a80bb 0x12dc06d804b0a96 0x14cc268800f00ba 0x1e9a007c01900b2) (w 0x176202ec4df050a 0x116c039805f821a 0x179a039c0fb0982 0x144408b40a7821a))) (q (q (w 0x11fc03984b681a3 0x3be27581f881af 0x1d5a078c10d0e79 0xbc06940f7821a) (w 0xbe086847f091e 0x5da07ec10d0b71 0x5ae1eb84ad033e 0x1eea0bec767093d)) (q (w 0x4340bd40198032 0x656086823c82f7 0x72a069c10d01a5 0x43411c41a3821a) (w 0x72608681cc838f 0x18e20e5c10d09b1 0x4342ae41cd821a 0x776086872a839f)))) (q (q (q (w 0x8da051c10d0145 0x43406c41f5821a 0x826086847681b3 0x18aa0c6c10d0319) (w 0x4341d7421f821a 0x8ae086844c8453 0x31a103c10d040d 0x43416f40c7821a)) (q (w 0x8ce0868540845b 0x114a00dc10d0035 0x43404d4237821a 0x29e28c80a68137) (w 0x45a07ec51901f9 0x6408b410d85fe 0x8ee03680428473 0xcaa11ec19d02ed))) (q (q (w 0x10b417e82cb0a9e 0x23c0f0424181f6 0x6e409042458352 0xdbc24781910326) (w 0xa4c13e846b00b6 0x98429b84470652 0x97c0e587a7067e 0x168417d84b70492)) (q (w 0x116c1a28085083e 0x28405b846d01d6 0x10b42bd80cf0482 0xb2c2ca8245093e) (w 0x16c1a0847e80b7 0x1f3c08b405b8af6 0x29a0dcc7a701d7 0xbe412d800f0842))))) (q (q (q (q (w 0x6e2120c05b0032 0x6e602d8019001e 0x147411b8257091d 0xa642418787001e) (w 0x16c00c82410372 0x3f4156847c8373 0x640088009001e 0xa6424181b900b6)) (q (w 0x1e9c16382fe81fb 0x8e602d82388483 0x8e4007c00f0a31 0x91607e824100b6) (w 0x91424783ad0471 0x16c00780fd096e 0x11ac07982d8801f 0x234247845b08fe))) (q (q (w 0x3f400781bb010e 0x1dda007c1b900da 0xf34078405b879a 0x1a61ee806881e3) (w 0x45a079c3dd08ad 0x6bc07e41b9874a 0x17e02f84c081fb 0x45a11cc4cf022d)) (q (w 0x93e1d3824587c6 0xcaa12bc54b0f95 0xee4175425b8596 0x284069426186de) (w 0x9b6344848e84cb 0x45a13ec02d01a5 0x23c35942858a1e 0x1bc085845a851b)))) (q (q (q (w 0x105c03b841108fe 0x1be2568527042e 0x1de1eb8545022d 0x42e0f2807102d5) (w 0x108c03680db0981 0x13320f2c1d102d6 0x1a1c086407780ee 0x1e641b983d700ee)) (q (w 0x1de0e884230982 0x12dc07e869f0981 0x74418580f5069e 0x2bc174848f0632) (w 0x14940fa40fd88fe 0x3c1d984c1020a 0x2bc0e882e901fa 0x3d4021831908fe))) (q (q (w 0x3a434440f588fe 0x3a430640fd8c02 0xeb421f860103eb 0x41c22d80fd091e) (w 0x1bf422d40fd8212 0x13e207ec0fd020e 0x3f40bc421786da 0xa4e07d8472851f)) (q (w 0xa8622d84490b9d 0xa9e0a7841b08b9 0x118a163c4a1093d 0x15d410142d385ae) (w 0xf5c2894203883a 0x6fc0d983be85af 0xb6e0d0848e8367 0x45a16fc2e5022d)))))) (q (q (q (q (q (w 0x1b40d142e187c2 0x36c014814e85d3 0x94e12982468053 0x24c09083b7007d) (w 0xeb41e88454807f 0x78401f81de8127 0x24c24f85cd00ca 0x1d8c005800301d2)) (q (w 0x12a408b403f8eda 0x13f41b0803e80cb 0x1db4041811f081e 0x22c33684dd0c5a) (w 0xec0748689091e 0xbea01fc049001a 0x110a041c2f90aca 0xfc07240938212))) (q (q (w 0x10ca01fc08b01d2 0x22c01f84db0076 0x61c0a281628077 0xec0bc403f830a) (w 0x58e022848e8077 0xbb617c840505f5 0x1f1c3e486fd0f89 0x1a4412e82b685df)) (q (w 0x13400280e4856f 0x216042805485e3 0x8b217ec23d05c9 0x554247422d87c6) (w 0xc0e2c0848e82ab 0x123a0c1c183091d 0x5bc247415982b2 0xc2e2fd81f882df)))) (q (q (q (w 0x123a18cc17d08fd 0xbf408b418d831a 0xca62f182e485fb 0xbf219dc3a9091d) (w 0xb413241e983d2 0x100c14e82d885fb 0xcf601f8462853b 0x25a0abc19102ad)) (q (w 0x127a04bc0c30182 0xb4c19e40c180f6 0x16426040c3826e 0xcf6057804300f6) (w 0x174a19fc7530185 0xdb434c4341811e 0x45c35e8446868b 0x30a1a9c4b70796))) (q (q (w 0x10e2061c743011e 0x1eac06b829d068e 0x45c06184c107ea 0x12dc3e880cf0796) (w 0xf9425684c906a6 0xb4416e80be8187 0xf1a05fc11105ee 0x9c1fc80cd0386)) (q (w 0x2fc20f830d073a 0xcc40e584470222 0x1b426081170316 0x108c22d821507de) (w 0x42c0fb807702d6 0x3b4067849f0402 0x12b425b83e5015e 0x36a013c4c90186))))) (q (q (q (q (w 0x6840174077811e 0xcfa017c0af019e 0x9dc19140bf808a 0x1a7c01a833300f2) (w 0x13043d582310e22 0x123c2a5874300ee 0xa64217802f017e 0x12b401383e5015e)) (q (w 0x792017c4c90796 0x127c25682010e86 0x3ec264802f004e 0xa613e8028804f) (w 0x123c23182d30615 0x3d403680590eaa 0x12b401380cf08b6 0xbe08287870992))) (q (q (w 0x118c29a82610295 0x1643aa848f026e 0x1e1c082802f010e 0x9c26484ad096e) (w 0x45c269852c805f 0xbfa01ac22b091e 0xd424f842f067a 0x1eec25684b7005e)) (q (w 0x14b2017c0270992 0x1b4176403586da 0x9641188043005a 0xbc25681d1020a) (w 0x157c12b40798992 0x5c256834509a2 0x21e03c802f004e 0x127a022c045056d)))) (q (q (q (w 0x12b40138087067a 0x1140258548804f 0x26c247814f04b2 0x1140be84c0808b) (w 0x129c03c8087005e 0x132425680af004e 0x19c247402781f6 0x176c06e8073044e)) (q (w 0x33c25683e70142 0x8ec251402f804e 0xbc115848f026e 0xbe1e584ad07ce) (w 0x4218836b0761 0x2842ed87b5057e 0x61f38389019e 0x18dc0e5850d088d))) (q (q (w 0x4e412f864f06fe 0x5dc24784c100da 0x624000822b0846 0xb1c24f8201032a) (w 0xdd407683e7004e 0x625b84ad005e 0xbe07b81ff0845 0x175405086590975)) (q (w 0xe401380d306da 0xd60008035091e 0xc0428b8321042d 0x9c1b684990982) (w 0xd424c84c10182 0x12dc000836d004e 0xc0421b868a8003 0xa52022c4c1006b)))))))))) (q (q (q (q (q (w 0x96403b830f05fa 0xe52039c2a7029e 0x1cc13f832f05fa 0x1ce01380010342) (w 0x189c3cc809b091d 0x403980ed04fe 0x1d142254073804e 0x9c000807306da)) (q (w 0xa5405080288003 0xa60a78259061e 0x45a039c2c9042d 0x3ec000402f805e) (w 0xdcc32684c28003 0x81c00083e3022e 0xbfc03bc00107c6 0x1a1c02f40798002))) (q (q (w 0x1dc3a2854c810f 0x1de03c800106e6 0xd0203cc2cb05d5 0x161c12d40bf8596) (w 0xb2c2e9806d062e 0x14408b40c3829e 0xbfc03c84c1079e 0x33603b8001004e)) (q (w 0x1540ce806d02ed 0xf440f3821f05ca 0xbc24f4055893e 0x12b402a84c10a2e) (w 0x417f80cd00ee 0x145c1f581b8805f 0xec14987c70f66 0x406780cd005e)))) (q (q (q (w 0x13041e78160805f 0x153202ac027017e 0xbc00080550abe 0x10dc2a9405580ee) (w 0x15424f40bf8096 0x79c1948116819b 0x35c05f854c81af 0x30c2608301019a)) (q (w 0x1543c3802f0002 0x9e07d802700ee 0x8e2017c571091d 0x15c202ac3e5004e) (w 0x1304180869f00da 0xb410140778b36 0x1dc24f819f0462 0x132405784df07ca))) (q (q (w 0x15601384ad00aa 0x92426087ab0635 0xda42b685590a6e 0x31a03bc27f0096) (w 0x1da05fc027099e 0x2fc3d384df099e 0x91202ac02700aa 0x133c02a80778a22)) (q (w 0x9c0324055804e 0x2bc06c84c480cb 0x11a2032c02700ca 0x143c1e682cb0f6a) (w 0x33c03281170142 0x1402032c055004e 0xb9c26640bf811e 0x11b43da82bf096e))))) (q (q (q (q (w 0x28405f815f0982 0x1540138017014a 0x2fe25681d100ca 0x1a2061c4610b6d) (w 0x3dc24e40698602 0xafc260806904fe 0xd0c3da832d04b6 0x2940ff80bf0186)) (q (w 0x1940e884ad07d6 0x15401380cf0142 0x77c0d2803e80cb 0x1a604781350e1e) (w 0x1a2052c519022d 0x12cc01c848f04fa 0x141c09a803e80d3 0x2fc0d281e0817f))) (q (q (w 0x69432540bf826a 0x33601380ea8187 0x33206cc269091d 0x1a406940cd8f76) (w 0x143c16580570a1e 0x19402a8027022e 0x15e01380a5019a 0xe4247823b017d)) (q (w 0x5c06984b7005a 0x1a602a805700ca 0x57c1b2878f05cd 0x376213841e81b7) (w 0xbec29b80130155 0x123c021806d0b3a 0x1264069802d0072 0x30402140ab8596)))) (q (q (w 0x19405580c18982 0x2ae02a80cd00d2 0x13ec2ce80dd08a1 0x65c021806d00e2) (w 0x2ac06082cb093e 0x154066806900ca 0x124c24c83d88157 0x15c03480ab06de)) (w 0x1540138065019a 0xaf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,129208119935007),(2,14161666199),(3,14429905019),(7,14429937778),(11,13893034107),(12,14631493755),(13,119858982183022),(15,968374535870193809),(17,282281462117732077247570509903),(18,12214992944),(19,15503671327),(20,581901642010853766051817324575),(21,12214812782),(23,837770146072125486),(24,7600878292668978028559),(25,113259361722383),(26,1058466322847555616),(27,1751943688910684175),(29,1761313),(31,833264898855452814),(33,17594266632214),(34,1058466323318300704),(40,15704973435),(42,102262299164703),(43,102261963620383),(44,129208120172658),(45,56630687948822),(46,1058472370699198575),(47,14362296430),(49,4206118886174890352650),(51,113257885909039),(53,1040449723436286066),(55,460566587369520101452878635018),(57,71032915284526946693070962),(59,128658296455283),(60,1040451924875731058),(64,126456052006959),(65,981902929555538035),(66,1040449721691234418),(67,1040455772629057646),(73,126453501706273),(75,66800678634038988901654678),(76,12148154512),(77,62568626329403918947450911),(79,534854176828936409132123234440),(81,15089828483056261111822),(82,126456052007022),(83,126457663111290),(84,1277985),(86,222104838873135),(95,824254949143724146),(97,824258247879999602),(98,117661637238967),(99,102262501171310),(100,544750443698991235197847158899),(101,842273747176341672),(104,128658296488054),(105,17594266632206),(106,4243161012903638130719),(107,8633607711731078324255),(108,118211392749614),(109,66196141621973714182201376),(111,720663361889706129),(118,12214788211),(119,8338761585115591278706),(120,463918594066341913),(121,69519949927279535533473871),(123,4026982432),(124,86871620321313),(126,10671218721),(127,128657491681403),(129,128654806835287),(130,1753207),(134,128656685875318),(137,1049447575969775758),(139,8188248174),(140,63229301415995),(143,986375740105891990),(148,15503999127),(150,1040428282691272873),(152,70428452365695938834120819),(153,1058472919314014322),(159,1053968770467315830),(160,113259362050080),(164,127006882013353),(166,1908873),(169,3947959048583220944910),(170,102815948431406),(171,129204361732241),(172,71031291376486438624559135),(174,8707921672960638042284),(175,14697775193),(176,113811735363694),(177,113809185431598),(178,842273745968218226),(179,130307833036971),(183,15503999022),(184,127008761110678),(186,34760712756848120325087279),(187,531455546046693398),(188,1294369),(189,495422350444249102),(191,118210050777247),(193,1058448728111824942),(198,1058448720527736864),(199,118211728760977),(202,3758489632),(203,1058466323385409650),(204,932356186829086879),(209,531455546046595094),(210,100617462112370),(211,102816485367922),(212,102816619585650),(214,100067639189619),(215,981902930159788147),(217,115461137539186),(218,102816485294234),(219,102265051111506),(221,12550856879),(222,7969808679346279465096),(227,4026990624),(228,531454995955236886),(230,391830761847857166),(231,47832447107097),(233,15704383567),(234,6899906540717217112215),(235,8670956118424497504398),(236,8523238035801391882410),(238,355810761995796494),(244,8633607711728930594838),(246,12215058489),(247,8634062633025789968498),(250,113810125037601),(256,1491001),(257,52895744032928553729671194),(260,100065759068192),(267,8671010161618616500338),(269,32439351377949),(271,8188182583),(276,119854687215726),(277,67078128787503),(278,128650578870327),(279,3758489631),(281,117659958984814),(282,2914833287466285522966),(283,126452025442351),(284,126452025417838),(286,806209208243904534),(287,222656742391880),(288,927844339320504431),(293,531472590087725078),(295,1053968764561678383),(297,1040449725651321031),(301,990912328974418034),(305,542282420420461092204861579278),(306,85214298890254),(307,15436013623),(308,118211392954518),(309,113811266068649),(310,87971601784878),(311,6752305564330484818070),(316,120410416455834),(317,129206509478058),(320,121510666289355),(321,1053962723422486682),(322,126458199490670),(323,5906235424),(324,495447091603677254),(325,130305953980587),(326,118211393020046),(327,909345),(328,8670987648019868508330),(331,1053962169773678616),(333,127005338452127),(335,842273747042017394),(336,1035941174194135095),(337,463918595744325646),(338,495439394686681102),(339,8671010166568365187224),(340,945869731537051763),(341,1058466322848104590),(342,129205167054999),(345,1053962171786944566),(348,14631010397),(349,963800558974787598),(353,120410080764061),(357,120410953375858),(359,8634062632476034154611),(363,63229301055543),(364,17594266599438),(365,15503843374),(367,128654806794350),(368,128657491148910),(369,126456051392551),(370,15704932475),(371,463919145969926223),(372,680108418677530662),(375,15704342561),(376,950373332574011551),(377,355814610286403609),(378,549502383840256055),(383,15705161839),(385,842268248410013742),(386,100066161795102),(387,963870386419859479),(388,6980034615),(392,1058472919313989746),(393,1017933926738837618),(394,1058472920589369458),(396,100066162040858),(398,6936818041063652671602),(399,8670987648019868377263),(402,1053962170042114076),(403,118205755318287),(413,1058448727105191982),(418,1058472919918108786),(419,101717107900569),(420,87421510402193),(421,1040434328931033134),(422,47834259185689),(423,355810211233259542),(424,120410080534685),(427,391843406298734606),(428,517946396499173398),(429,96217939001497),(430,118208171557009),(431,118211392823446),(434,6174728224),(436,1058466322848489614),(438,129208120270962),(440,15436898419),(441,15705333875),(446,100065759387671),(449,60148413452881787332517935),(453,481939042305957930),(459,1062978719843836079),(464,120409074057373),(467,128658296397871),(473,8338910223695779127410),(474,134705409581170),(475,134704335839346),(476,124808731189362),(477,1099002568590942322),(478,134155586650226),(479,134154512908402),(489,126456051982451),(496,15705260155),(497,15704481907),(498,14630740083),(515,102816619552927),(517,842273746773524594),(522,30239724142609),(526,3691397158),(527,119311441690777),(528,109413957820530),(529,391843406298734618),(530,213310893555784),(532,224306613780509),(533,14026506272),(534,120411020517490),(537,10201727009),(538,119859250643054),(548,126457662332999),(549,8670987648569691291822),(551,102264782405665),(554,67078129041455),(556,1058473471284658290),(562,1040433780786192499),(563,70730204155713530868023338),(565,113260301246479),(567,102816619290738),(570,127558852731055),(572,119857371365409),(573,128655411290235),(576,837756400364838942),(577,102816619053134),(579,14831771680),(581,120410953392282),(582,113252852031503),(584,67623992090656),(588,8338914727845095194738),(594,1058455326389821582),(599,15503999119),(602,128658297176175),(605,986400482003206258),(606,1053962173465026702),(609,14362271859),(611,12685107368),(613,8634058125026035843231),(615,15436013683),(619,129208187412594),(623,15436464239),(624,102816686727282),(628,842274297670320242),(630,14497276047),(634,113261912449102),(635,1058448728514674830),(639,977397681265098894),(640,986406526230118514),(641,124257364779122),(642,1017933376915914866),(644,1058472919582457970),(646,96768768680081),(647,15436791927),(648,15705358447),(649,64878904459323),(650,8634058125027579388063),(651,14362787959),(652,15436529783),(653,9039972078437486870642),(655,1053874751619325966),(657,981902377316769872),(662,127008761110703),(663,932341340871843994),(664,126458199466099),(665,1040449723973427314),(667,120410617757896),(668,932341891634380959),(669,117658348347422),(670,986391133402873998),(671,1058448729051603058),(673,932341340804694166),(675,842273747041992818),(677,11677851755),(678,15704899695),(682,127007485976746),(683,842273197286178931),(685,102816753819802),(689,127007553347743),(691,118211392954527),(692,8523287577596651708530),(693,113810192195734),(695,977382834770772112),(697,50032745603101),(701,120410952818802),(702,981870490338172944),(703,100616052662417),(705,96218677321870),(708,9664077871),(711,113810661957786),(714,14430126247),(716,936862535503962271),(718,118211594494102),(730,129207314784410),(733,553993337540182041),(734,118211660963899),(739,396364600662482975),(743,47833453879321),(746,129207784661197),(747,129207784562893),(752,11812593815),(754,5302198304),(757,15571149026),(763,531473140380483654),(768,10604380193),(771,10738720922),(772,102815075917981),(774,113810192195737),(775,113810125070489),(786,1062970472500002995),(792,3800421135787424604191),(794,120409073991837),(795,15638143144),(797,120960976576587),(798,698105774689484831),(809,972895730301067417),(811,127008761258150),(821,127008090284191),(826,127008090284215),(834,788217356501598353),(841,113810125045910),(843,14564376781),(844,127008761307319),(845,127558852665527),(849,824246703410585742),(850,15638143153),(851,8375664079363223412878),(854,1058448728716075162),(857,118211392749710),(863,1058449279075868826),(865,109413152407694),(867,936862535235526815),(871,11812593834),(881,15638077608),(883,127008760987814),(887,14362542169),(888,12416606375),(892,128104850071694),(894,10671562897),(895,101717040857255),(896,121510666354899),(898,129207784399021),(900,13825605713),(902,7600878300365559554063),(903,118209782366383),(905,12349530255),(906,101167352111263),(909,842273747646120104),(910,113811266068646),(916,113811198918822),(918,127558852731046),(919,118209849516198),(921,842274846889312426),(930,127008761307311),(932,129206173704365),(933,113811735838895),(937,680093575471693855),(942,1053962173397557326),(943,13825335343),(945,113259361976353),(950,10470162465),(951,128658095661223),(952,113261912113209),(953,126454441369630),(956,119858982215770),(958,1053968771272630374),(961,1245217),(962,10604445729),(965,15704998011),(979,15436726383),(981,1753177),(983,1058472920723611790),(984,10604478497),(985,113260301500449),(986,120410617389210),(987,126454441230369),(989,14631256187),(992,128655075237994),(999,1884279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x123a01ec03d091d 0x1d4c05f40658e96 0x1e9c26f84c90096 0x10c036826880d3) (w 0x2ae05784df0f4e 0x33c05583190981 0x12b40578057004e 0x15c25680690992)) (q (w 0x112034c02700aa 0x1e9c28880ab832e 0x154034802700ae 0x4ec396402781f6) (w 0xbe4162825280ab 0xc5202bc41f05ee 0x1d1424740698d2e 0x2fe1a187b0815f))) (q (q (w 0xaba060c54b05dd 0x6c403140cd8d86 0x8409381c90346 0xbc402681d68043) (w 0xda415e406384fe 0x33e13f804d0b32 0x114206ec599091d 0xef2075c34d01e6)) (q (w 0x3c422d40f38356 0x3ee01680e281eb 0x123a085c1730279 0x4d4247411182b6) (w 0x12e025848e826b 0x123a09cc139091d 0x11c247412b8256 0x4f60c0848e808f)))) (q (q (q (w 0x123a0a5c185091d 0x4dc247414f830e 0x56e0b984de826f 0x123a020c041091d) (w 0x64c247404d809a 0x5f60c8848e82d7 0x123a0c0c1730a99 0x160c24741858332)) (q (w 0x62e353848e830f 0x123a0c8c567091d 0x4b424741938a2a 0x65e367848e825b) (w 0x123a0ccc31f091d 0x1c3c24741a189ee 0x6c62a1848e8347 0x123a0dcc715091d))) (q (q (w 0x1b1c24741c38bc2 0x72e37c848e8393 0x123a0e8c733091d 0x5cc0ae41d78a5a) (w 0x796394848e82bb 0x123a0fbc1730895 0x11d424741ff863a 0x89e35f848e840f)) (q (w 0x123a118c6ad091d 0x14bc247423b8a72 0x6ee0dd848e848b 0x123a124c397091d) (w 0x155424741d583aa 0x95e1ad848e84a7 0x123a12cc26b091d 0x129424742618a1a))))) (q (q (q (q (w 0x9ae265848e84d3 0x123a137c26f091d 0x1c742474277880e 0xa4e156848e84fb) (w 0x123a0ecc1d9091d 0x5fc24742958536 0xa6e342848e82ff 0x123a120c241091d)) (q (w 0x1bc247403f807e 0x18e031848e80df 0x123a060c1730181 0x55c24740cd819a) (w 0x33e067848e82af 0x13020b9c203091d 0x9c23f42038076 0x14c009827c853b))) (q (q (w 0x33c06e818500c6 0xdc42eb827f03ee 0x2c4092806e8027 0x8640b9841d06b2) (w 0x1340cf81e701ee 0x1334133811702b6 0xf9414e84ad0992 0x3a4306878280c7)) (q (w 0x4e14e801300c6 0x4c3d38267018d 0x3a4136844e8027 0x130401a84c880c7) (w 0x99c08b83ed0322 0x95a037c29d095a 0x173c22d860f017a 0x130401a830906ee)))) (q (q (q (w 0xa7403784cd0322 0x3a41368782806b 0xd614e803500df 0x1eea058c267046d) (w 0xd400980b10156 0x2a413f83508157 0x2ac13382370f76 0x14da01ac29d006a)) (q (w 0x16542ce814f0726 0x12b42de84990116 0xa82055c7bb008e 0x130414387090dfa) (w 0x45c3dd815f0156 0xd43d3801304ce 0xa74037829d038a 0xbec1b383828157))) (q (q (w 0x7142de84990116 0x1332058c7bb095a 0xa1c38486fd01ea 0x99c0af80b10982) (w 0xa743dd84cd0f4e 0x2ac01a80130102 0x99c22a4013838a 0x2d406f40b18f4e)) (q (w 0x2c405487bb088e 0xa74084810708b6 0xd4055801301d2 0xd605081728027) (w 0x38a054c21b08d9 0x18f426040ab808e 0x2f616d80128163 0x31e009800108fd)))))) (q (q (q (q (q (w 0x11c10386a50295 0x4c063866b0272 0x2d414d8140818f 0x4c00080bd08fe) (w 0x2d40f380a8816b 0xa6a054c4ad0982 0x67c0a08041006a 0x12b41f384c108fe)) (q (w 0x6dc0098001017a 0x130405484c90582 0xa3c08b4035818e 0x4240803507a2) (w 0x3f416b40418026 0xd601a804100c6 0xbd2012c5890049 0x79c1f3819502ea))) (q (q (w 0x144a01ac4ad006a 0x11fc1e884ad01fa 0xd601a80130002 0x4c020c36d02dd) (w 0x7f40e34063806a 0x195c0918117083a 0xf4403985d5048e 0x714009803506da)) (q (w 0xf4421a81e7095a 0x4741c384d680e7 0x141416681ab0486 0xdb43af81f7042e) (w 0xd4031807300b2 0x1422039c1c50026 0x5342f540a98522 0x6f437f40b586da)))) (q (q (q (w 0xf4409182e9013a 0xd405a807301d2 0x3ca05ec1c50026 0x47408d815d0a36) (w 0x18c1b680bd0dce 0x18e0e28013006a 0x18c0f1807d0139 0x11fc034810708b6)) (q (w 0x1cc01d80e90002 0x60098035016a 0x45a009c373015d 0x144410f40358302) (w 0x18e000878b0002 0x410f82db05fd 0x18c1e88001006a 0xd41f584d0806b))) (q (q (w 0x10ca000c4ad0002 0x82201ac0e904da 0x22401740638312 0xbe000829d093e) (w 0x792034c4cf01a1 0x22409a806504de 0x196000829d093e 0xa12039c001093d)) (q (w 0x56c14e808906be 0x196039801700ca 0x119414e407d868a 0x1cc03e806500e6) (w 0x974024811280fb 0x1a64044876f0d36 0x19414e807d00e6 0x12404586b280cb))))) (q (q (q (q (w 0x1d7c08c84cc80fb 0x119403284ad005e 0xfa017c073053a 0x11c0dc81e1034a) (w 0x1cc14e81350112 0xdb40b84073805e 0x2d63c58116815f 0xb5415280370849)) (q (w 0x17dc139828900c2 0x112406d805b06ca 0x1c3dd84c10f56 0x13343e781170bca) (w 0xbc000849f096e 0xde03280730ebe 0x7c2c4803302a5 0x134413a857308da))) (q (q (w 0x127c03c80590992 0x19425b84ad0002 0x4057849e803f 0x414032875f016a) (w 0xbc0398037003e 0x424f8089053a 0x3a42bf401f853a 0x127c013847f005f)) (q (w 0x10d201bc001003e 0x1fc080846d023e 0x1e9c01b8433088e 0x11fc01d810500ca) (w 0x400f849f004e 0x34188851e806f 0x162435184650276 0xbc01a84330066)))) (q (q (q (w 0x9c256847f006e 0x7c24f80e900ca 0x8fc05640018002 0x9e0fd8000803f) (w 0x1304017c32701a5 0x11fc2ab81590142 0x45c0008111093e 0x44431a87b10a32)) (q (w 0x12c06640358002 0xde000811104fe 0x3c23f81590981 0x1ec401dc001093e) (w 0x401a81110c6a 0xdc3d380010376 0xde1e98076806b 0xd0c3da828b0c49))) (q (q (w 0x2dc11282c30742 0x155c000405b8002 0x1960d3800080c3 0x2039c2210001) (w 0x2dc00040798222 0x2be05c8000815b 0x205ac20b0001 0x83400040b38166)) (q (w 0x2e61088000816f 0x205ec20f0001 0x84c00040c7844a 0x33e0d48000819b) (w 0x206dc1550001 0x88c00040dd840a 0x38e205800081bf 0x2079c18b0001))))))) (q (q (q (q (q (q (w 0x68400040f58332 0x406181800081fb 0x2082c6350001 0x1c6c00041078ab6) (w 0x44627480008213 0x2089c5030001 0x14cc000411983a2 0x47e0ff80008237)) (q (w 0x2091c6090001 0x89c00041258a8e 0x52e1188000826b 0x20a6c2490001) (w 0x63400041538306 0x5760ea800082ab 0x20afc4830001 0x131c00041718742))) (q (q (w 0x5d6382800082e7 0x20b2c1650001 0x1084000418388de 0x62e2b48000830b) (w 0x20c6c47b0001 0x9a4000419189c2 0x67e13b80008333 0x20d0c3b30001)) (q (w 0xa4c00040c5818a 0x69e0ec8000834b 0x20d4c1b50001 0x32400041ab8a7e) (w 0x5fe0bf80008193 0x20dac34b0001 0x14f400041b7853e 0x6ee19d80008373)))) (q (q (q (w 0x20acc1590001 0x17400040cb8196 0x3e007800080bb 0x82000c2410001) (w 0x61c0904021804e 0x4060d48101004f 0xfe201bc035006d 0x9e43da8167076e)) (q (w 0x2b406381710686 0xeec1f8825a82cf 0x61e28c80d082e3 0x27c04841c5806a) (w 0x90c128801509fe 0x5140a384bb022a 0x4ac13c817102d6 0x48405a804b04b2))) (q (q (w 0x59c0e2818d05ca 0x36c01b803506de 0xc4c05a81ee8123 0x4560b58260813f) (w 0x2940c681210282 0x27c26080db0a22 0xd41b780370122 0x15ec2ca814e8123)) (q (w 0x27e04880370596 0x28405c82150921 0x130424f847f0846 0x24604881c5013e) (w 0x2443d881670209 0x1ec201bc035006e 0xde01b809100b6 0x24401b81050f61))))) (q (q (q (q (w 0x314025828c806f 0x1a602880688123 0x1a406783130509 0xdc028836f0a22) (w 0xfdc0a64035806a 0x8a201bc371026a 0xd401b85110a32 0x1e41f08186806f)) (q (w 0x4ac0904069806a 0x6a405c81e501be 0xf84053809f80d2 0xaca053c079006a) (w 0x1e9c052803b01ee 0x31c3d88215013e 0xdc05380b9006a 0x56402e84c0806f))) (q (q (w 0xee052847f093e 0x12e0f2804b0979 0xee28c803b01a1 0x3641fc8097060d) (w 0x4840ba839f076a 0x31c05b80650de2 0x1b407e81530176 0x2840698043005a)) (q (w 0x194013405d84f6 0x25e1828154804f 0xec1f2806900ba 0xd40258035006e) (w 0x35423f403b80d2 0xc0424f820308f2 0x9c05b405d8406 0x1804063816302ae)))) (q (q (q (w 0xd402540278f62 0x1a401d805d004e 0xd41144027806a 0xee01387a70a32) (w 0x16540b983b9016d 0xb426080fd02a6 0x28403c80d302b2 0x19405b404b81ea)) (q (w 0x54c0ab81730242 0x34c03c802d0062 0xd404b80a10096 0xb8401d8027006e) (w 0x9c3d38519006a 0x9342e3847e8063 0x80c3db87b30602 0x9e0138031093e))) (q (q (w 0x9a018c37101e9 0xdc407a80378122 0x6dc05d403b806a 0xd403c803b024a) (w 0xdc09f403b804e 0xd401d80ff099e 0x68c0d04037804e 0xec1b78037019e)) (q (w 0x182013c027006a 0xcaa01ac0af00f2 0x13040d88005090e 0x4fc013817f015e) (w 0x5fc01a83e30a1e 0x9141674037804e 0x2bc01a803701d2 0x39201ac02702fe)))))) (q (q (q (q (q (w 0x7240d2819b00a6 0x1340b6819902a6 0x1e40a680310476 0x143c03b403186e2) (w 0x9c0bf80350062 0xd602381ba8063 0x6c40e1825700c5 0x1bba01bc027015e)) (q (w 0xee057817f04ae 0xa0c15f825701d5 0x2bc01a817f0982 0x9c01d8037093e) (w 0xde0bf8284806b 0x2bc01a80e90155 0x5fc2914035804e 0xac40d2856b006a))) (q (q (w 0x9c02681990392 0x1d2414083f88077 0x1941da8121073e 0x11c0a98173016e) (w 0x1e40cb803b01ea 0xee01a8031004e 0x6c41b780b50a09 0x9ac0c9817f0022)) (q (w 0x9c01880350076 0x12c25a80368097 0x8a01bc0270076 0x15f419a8337056a) (w 0x2cc19286fd06ca 0xc042e7829704ae 0xacc3ae877d049a 0xc40bf84c1006e)))) (q (q (q (w 0x9c01d804b006a 0x9a011c02700de 0x482011c023033e 0x422013c0db022a) (w 0xb7a018c16b02fa 0x4c011403581da 0xde16d80228027 0x52c01b82ff0069)) (q (w 0x52c17f82de806b 0xe2c3bc403b806e 0x145c3e084f503de 0xfcc1de83670076) (w 0xdc01a80bd0296 0x3dc24f403582a2 0xd601a80cc8077 0x4e08680790025))) (q (q (w 0x12e076807907c6 0x1ac12f81490385 0x14e0a084c0809b 0xb6c013804d0c02) (w 0x3740258065023e 0x184013c0350046 0x5a409c813c8097 0x13601180270172)) (q (w 0x404096800d0291 0xd4032804d0242 0x9e01380230096 0x9c05a82e50025) (w 0x18da009c0ed00f2 0x10b42bd82070396 0x9c05a82e50466 0x8c01b800100f2))))) (q (q (q (q (w 0x119c08b40358026 0xb940a8816f06ce 0x403c8027016a 0xd40098023006e) (w 0x9e05687b08027 0x8a01ac001022d 0x14a01bc01304a6 0x341bf86a509da)) (q (w 0x4e40cb814f007a 0xde0118013006e 0xdfc0f986a50139 0xc07c80990292) (w 0x53c01e8009001a 0xdc07481970272 0x1c4a001c0130046 0x4f405c81690232))) (q (q (w 0x75c1b980fd00f2 0x260118003026e 0x77c0f186010329 0x624018800902ba) (w 0xdcc03c813d034e 0x8c00181d7026e 0x41c0c1803e8013 0x14ea006c1370222)) (q (w 0xb3401381170086 0xdfc0d983870486 0x60c0c2803f0316 0x1b40d1800d0142) (w 0x38c088805103a6 0x241b6815f019e 0x8c001813703ae 0x3cc00881488007)))) (q (q (q (w 0x484023816f01ce 0xa54001802301b6 0x6c2004c0030046 0x7041df8035000a) (w 0x104032811f031a 0x8c004811d036a 0x26001817f0a2e 0xb6c05a800105bd)) (q (w 0x240da8041052a 0xc0bf80230a2e 0x8dc000c003033e 0x31c3d8803a8007) (w 0x6b405e4009842a 0xf4c00140098012 0x49c1fe817a8007 0x1dc4117400d8002))) (q (q (w 0x3401680390556 0x11fc00083e307ca 0x9c2006c003099a 0x6f412a8015009e) (w 0x116c036830f003a 0x63c25b82f3046a 0xd5c260848b048e 0x16d408e810b070a)) (q (w 0x12da008c0010b12 0x4401680390556 0x2400183e507c6 0x127c23f800d0002) (w 0x2fc06487b0801b 0x24039800307ca 0x2c4004c00d01d2 0x2400180a1005e)))))))) (q (q (q (q (q (q (w 0x114386400d88fe 0xc1f280d3064e 0x284000800d08e2 0x41e9824f0012) (w 0x40c0822c8007 0x19c0004009893e 0x15c13285b4801b 0x1b403883e508b6)) (q (w 0x11fc1eb800d05b2 0x11fc15d80030012 0x36000847f091a 0x26a008c029054d) (w 0xf5c008801387ca 0x11fc00180090002 0xd5c23f4015801a 0x4a00ac0150982))) (q (q (w 0x400a802d0f5e 0x11fc1eb80030012 0xd3c0004003801a 0xe001849e8013) (w 0x23c33a813100a9 0x412006c4c10276 0x28c214401380b6 0x11ac25b83650bca)) (q (w 0x4c2368001001a 0xf2c08b400d8006 0x341f280010ebe 0x1c08b400d88fe) (w 0x133c000875f0006 0x121c31d4007801a 0x71a00ac63105ce 0x133200ec1eb043a)))) (q (q (q (w 0x12dc26087ab002a 0x1c006800107ca 0x14c4000875f022e 0x1e23f800d000e) (w 0x6ba006c00302c2 0x3426180118022 0x21a006c003000e 0x1c00b800d06e6)) (q (w 0x1c00b82390006 0x44003400d8006 0x40ad80030302 0xc00380c5001a) (w 0x20a001c17908fe 0x2bc114400784be 0xe4c030400d87aa 0x124157838106e6))) (q (q (w 0x46001825d0b1e 0x1a4c00282a9022d 0x360068202800b 0xc000835d0049) (w 0x82400e801e802b 0x45c2dd8339066e 0x3b41be845b0496 0x162401981dc802f)) (q (w 0x4c23680170dfa 0x54425b80150982 0x8a4001800100c2 0x3b4001800501da) (w 0x14057801a800b 0x4c2b740058006 0xf9400584ed0e5e 0x1c2401683e504c6))))) (q (q (q (q (w 0xd241e58117096e 0x22434980e701c2 0x8e2005c0050006 0x22405783e5000e) (w 0x2bc00283e500be 0x312002c0030016 0x1e001801100fa 0x2cc15c842b0ac5)) (q (w 0x1d7c0ad8007015e 0x160018001000a 0x3a4001800d0c0d 0xe002828f000a) (w 0x7342604005801e 0x3c23f846b08b6 0x1e00180010f0a 0x34c03680a102c9))) (q (q (w 0xc0af8001069e 0xc0af80010072 0x11fc00484b68017 0x3600180588013) (w 0x46057808b0a01 0xc057808902c9 0x4bc3b780ee8027 0x5604680e303b6)) (q (w 0x39c28280b50151 0xdb425781290372 0xa8424f40178006 0x142608007002e) (w 0x116c1be81e88037 0x142608517093e 0x6e000875f0036 0x4e00d8013000d)))) (q (q (q (w 0x6cc1c7870107f1 0x7e40658173037e 0x22407181db025e 0x1c0d580050342) (w 0x4c001801b019e 0x33c00a80068027 0x17a003c0030036 0x4c0288007075a)) (q (w 0xc00d815f0002 0x116c17181ce800f 0x4ca009c4c1093e 0x44c0ba812104ba) (w 0x200ac00306da 0xc14c815f0026 0x4e0028007002a 0x60422a823d0205))) (q (q (w 0x130424f801b8002 0x145c0f68013060e 0x1c14c815f000a 0x50c37140138006) (w 0x158c12e84590622 0x1d40f4401d8006 0xf4400e80050982 0xa640af8013093e)) (q (w 0x60422d8003000e 0x4c0038001003a 0x4c0088018803f 0x3c426640118006) (w 0x442608001003e 0x7c000808108b6 0xc003829902be 0x1c14c815f093e)))))) (q (q (q (q (w 0x8421140078006 0x4603d80030002 0x130424f807b0011 0x2623f8015001a) (w 0x1334260801106ad 0xc23f800f093e 0x642004c0090a32 0x6ac0038003068e)) (q (w 0x260bc80030012 0x3e00380030109 0x130403d81e70035 0x60401583fb001e) (w 0x3e24f80090002 0x146400083a701ad 0x3c00480050982 0x2c002c47f093e))) (q (q (w 0x4115815e8017 0x14ea007c00300a2 0x2c00787730236 0x2e0048003000a) (w 0x45c00583cf0405 0x2c060800500a2 0x5a002c0090002 0x26002801d001a)) (q (w 0x38408785890329 0x127c100817700da 0x6741fd80070002 0x14057800905ca) (w 0x1a005c00907c2 0x2c015400d8dfa 0x2600080090302 0x3a409186fd0ed9)))) (q (q (w 0x2600280070012 0x111a005c00d0009 0x4005849f082a 0xa8c05980fa8003) (w 0x24c3b687630e12 0x3a410181f50016 0x2400280070002 0x6840d5836e8003)) (q (w 0x4ec35180950ca6 0x7c40908183030a 0x5940ed80c3015e 0x4067807f01c6) (w 0x38003000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h48 h56 h67 h95 h126 h128 h136
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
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
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u32 := (R (R (R Z4075 u56 56) u96 96) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R Z1470 u157 157),(R u63 Z3240 63),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨Z545,(R (R Z1900 u69 69) u97 97),Z3978,Z545⟩,⟨(R u32 Z791 32),(R u60 (R u48 Z2229 48) 60),(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z205 1),(R u126 Z1533 126),Z3560,(R u1 Z205 1)⟩,⟨Z618,(R Z1982 u167 167),Z4047,Z618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2300 u173 173),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1260 u17 17),(R (R Z2802 u114 114) u120 120),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z334,(R u98 Z1735 98),Z3908,Z334⟩,⟨Z701,Z2076,(R (R Z4120 u56 56) u120 120),Z701⟩,⟨(R u82 Z998 82),Z2364,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1332 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1826 98),Z3944,(R u1 Z421 1)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z2157 98),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R (R u48 Z2458 48) u64 64) u176 176),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R (R u60 Z3096 60) u64 64) u188 188),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1481,(R u63 Z3244 63),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u67 Z555 67),(R u34 Z1910 34),Z4023,(R u67 Z555 67)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u60 (R u48 Z2240 48) 60),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1182,Z2700,Z1182,Z1182⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u63 (R u32 Z1557 32) 63),Z3641,(R (R Z296 u66 66) u69 69)⟩,⟨Z628,(R Z2006 u111 111),Z4059,Z628⟩,⟨Z948,(R (R Z2323 u111 111) u125 125),Z948,Z948⟩,⟨Z1274,(R u63 Z2823 63),Z1274,Z1274⟩⟩,⟨⟨(R u67 Z344 67),Z1746,Z3918,(R u67 Z344 67)⟩,⟨Z720,Z2096,(R (R Z4129 u56 56) u120 120),Z720⟩,⟨(R u82 Z1009 82),(R Z2377 u112 112),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1364 u155 155),(R (R Z3015 u114 114) u124 124),(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1837 98),Z3955,(R (R Z509 u66 66) u73 73)⟩,⟨Z777,(R Z2193 u171 171),Z777,Z777⟩,⟨(R u82 Z1113 82),Z2499,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u60 Z1404 60),(R u63 Z3138 63),(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z1497 u95 95) u125 125),Z3317,(R u67 (R u65 Z129 65) 67)⟩,⟨(R Z561 u73 73),(R u98 Z1937 98),Z4031,(R Z561 u73 73)⟩,⟨Z814,(R (R Z2270 u112 112) u124 124),Z814,Z814⟩,⟨Z1211,Z2736,Z1211,Z1211⟩⟩,⟨⟨Z309,(R u63 Z1569 63),Z3774,Z309⟩,⟨Z638,Z2011,Z4104,Z638⟩,⟨Z952,Z2329,Z952,Z952⟩,⟨(R u18 Z1290 18),(R Z2938 u185 185),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z395,(R u67 Z1779 67),Z3928,Z395⟩,⟨(R Z747 u143 143),(R (R Z2115 u73 73) u97 97),(R (R Z4158 u56 56) u120 120),(R Z747 u143 143)⟩,⟨Z1023,(R u63 (R u48 Z2392 48) 63),Z1023,Z1023⟩,⟨Z1370,(R u63 (R u60 Z3025 60) 63),Z1370,Z1370⟩⟩,⟨⟨Z518,Z1850,Z3964,Z518⟩,⟨Z782,Z2205,Z782,Z782⟩,⟨Z1126,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1126,Z1126⟩,⟨Z1428,(R u128 (R u126 Z3215 126) 128),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u32 Z1502 32),Z3328,(R u67 Z175 67)⟩,⟨Z613,Z1958,Z4040,Z613⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2276,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z2750 u119 119) u125 125),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨Z320,(R (R (R u32 Z1629 32) u64 64) u160 160),Z3900,Z320⟩,⟨Z660,Z2044,Z4111,Z660⟩,⟨(R u67 Z962 67),(R u48 Z2344 48),(R u67 Z962 67),(R u67 Z962 67)⟩,⟨(R u82 Z1323 82),Z2958,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z402,Z1789,Z3935,Z402⟩,⟨Z751,(R u98 Z2148 98),Z751,Z751⟩,⟨Z1058,(R u63 Z2399 63),Z1058,Z1058⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z3035 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z525,Z1880,Z3971,Z525⟩,⟨(R u48 Z786 48),(R (R Z2221 u111 111) u123 123),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R Z1153 u151 151),(R Z2620 u179 179),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨(R (R Z1446 u96 96) u124 124),(R u126 (R Z3228 u125 125) 126),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z1473 u157 157),(R u63 Z3241 63),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u67 Z546 67),(R (R Z1901 u69 69) u97 97),Z4017,(R u67 Z546 67)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2230 48),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2694 u114 114) u120 120) u124 124),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z207 1),(R u126 Z1535 126),Z3613,(R u1 Z207 1)⟩,⟨Z620,(R Z1983 u167 167),Z4053,Z620⟩,⟨Z917,(R Z2302 u173 173),Z917,Z917⟩,⟨Z1262,(R u63 Z2817 63),Z1262,Z1262⟩⟩,⟨⟨Z335,(R u98 Z1736 98),Z3912,Z335⟩,⟨Z704,(R Z2089 u33 33),Z4121,Z704⟩,⟨(R u82 Z1000 82),(R u126 Z2365 126),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1334 82),Z2965,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1827 98),Z3949,(R u1 Z423 1)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z2160 98),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R (R (R u48 Z2459 48) u64 64) u176 176),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1394,(R u63 Z3135 63),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1490,(R u63 Z3245 63),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u67 Z556 67),(R u34 Z1916 34),Z4024,(R u67 Z556 67)⟩,⟨Z804,(R u60 (R u48 Z2242 48) 60),Z804,Z804⟩,⟨(R u32 Z1184 32),(R Z2726 u181 181),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u63 (R u32 Z1560 32) 63),Z3670,(R (R Z298 u66 66) u69 69)⟩,⟨Z630,(R (R Z2008 u111 111) u119 119),Z4060,Z630⟩,⟨(R u67 Z949 67),(R (R Z2325 u111 111) u125 125),(R u67 Z949 67),(R u67 Z949 67)⟩,⟨(R (R Z1282 u73 73) u81 81),(R u63 Z2824 63),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u67 Z345 67),Z1751,Z3919,(R u67 Z345 67)⟩,⟨Z722,Z2102,Z4153,Z722⟩,⟨(R u82 Z1011 82),(R u63 (R u48 Z2385 48) 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1366 u155 155),(R u63 (R u60 Z3019 60) 63),(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1839 98),Z3956,(R (R Z510 u66 66) u73 73)⟩,⟨Z778,(R Z2195 u171 171),Z778,Z778⟩,⟨(R u82 Z1114 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R u63 Z3139 63),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z1499 u95 95) u125 125),Z3318,(R u67 (R u65 Z130 65) 67)⟩,⟨Z607,(R u98 Z1938 98),Z4034,Z607⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z2272 u112 112) u124 124),(R (R Z826 u96 96) u112 112),(R (R Z826 u96 96) u112 112)⟩,⟨Z1214,Z2745,Z1214,Z1214⟩⟩,⟨⟨Z310,(R u63 Z1571 63),Z3895,Z310⟩,⟨Z647,(R u48 Z2016 48),Z4108,Z647⟩,⟨(R u67 Z953 67),(R u48 Z2331 48),(R u67 Z953 67),(R u67 Z953 67)⟩,⟨(R u82 Z1316 82),Z2946,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z399,Z1780,Z3929,Z399⟩,⟨(R Z748 u143 143),(R (R Z2116 u73 73) u97 97),(R (R Z4162 u56 56) u120 120),(R Z748 u143 143)⟩,⟨Z1038,(R u63 Z2394 63),Z1038,Z1038⟩,⟨Z1375,(R u63 Z3029 63),Z1375,Z1375⟩⟩,⟨⟨Z519,Z1852,Z3965,Z519⟩,⟨(R u32 Z783 32),Z2211,(R u32 Z783 32),(R u32 Z783 32)⟩,⟨Z1129,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1129,Z1129⟩,⟨(R (R Z1442 u96 96) u124 124),(R u128 (R u126 Z3216 126) 128),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨Z184,(R u32 Z1503 32),Z3488,Z184⟩,⟨Z614,Z1961,Z4044,Z614⟩,⟨(R u82 Z906 82),Z2286,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2752 u119 119) u125 125),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u67 Z331 67),(R (R (R u32 Z1630 32) u64 64) u160 160),Z3901,(R u67 Z331 67)⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z2058 u112 112) u120 120),Z4114,(R (R Z666 u69 69) u73 73)⟩,⟨(R u67 Z963 67),(R u126 Z2361 126),(R u67 Z963 67),(R u67 Z963 67)⟩,⟨(R u82 Z1325 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z403,(R u67 Z1790 67),(R (R Z3936 u56 56) u120 120),Z403⟩,⟨Z752,(R u98 Z2151 98),Z752,Z752⟩,⟨Z1064,(R u63 Z2401 63),Z1064,Z1064⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 Z3036 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z531,Z1881,Z3975,Z531⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R Z2222 u111 111) u123 123),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1154 u151 151),(R (R Z2641 u119 119) u123 123),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1447,(R u63 Z3237 63),Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1478,(R u63 Z3242 63),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u67 Z547 67),(R (R Z1903 u69 69) u97 97),Z4018,(R u67 Z547 67)⟩,⟨(R u48 Z795 48),(R u60 Z2233 60),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z2695 u114 114) u120 120) u124 124),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z287,(R u126 Z1536 126),Z3632,Z287⟩,⟨Z621,(R Z1984 u167 167),Z4054,Z621⟩,⟨Z926,Z2309,Z926,Z926⟩,⟨Z1265,(R u63 Z2820 63),Z1265,Z1265⟩⟩,⟨⟨Z336,(R u98 Z1739 98),Z3913,Z336⟩,⟨Z706,Z2091,Z4127,Z706⟩,⟨(R u82 Z1007 82),(R u126 Z2374 126),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1341,(R u126 Z2997 126),Z1341,Z1341⟩⟩,⟨⟨Z497,(R u98 Z1828 98),Z3950,Z497⟩,⟨(R (R Z775 u95 95) u111 111),Z2170,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),(R (R (R u48 Z2460 48) u64 64) u176 176),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u32 Z1400 32),(R u63 Z3136 63),(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z1495 u95 95) u125 125),(R u63 Z3246 63),(R u67 (R u65 Z127 65) 67)⟩,⟨Z557,(R u98 Z1932 98),Z4029,Z557⟩,⟨Z805,Z2253,Z805,Z805⟩,⟨(R u32 Z1187 32),Z2732,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨Z300,(R u63 (R u32 Z1562 32) 63),Z3706,Z300⟩,⟨Z632,(R (R Z2009 u111 111) u119 119),(R (R Z4061 u56 56) u120 120),Z632⟩,⟨Z950,(R (R Z2326 u111 111) u125 125),Z950,Z950⟩,⟨(R (R Z1285 u73 73) u81 81),(R u63 Z2826 63),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z346,Z1763,Z3923,Z346⟩,⟨Z723,(R (R Z2112 u73 73) u97 97),(R (R Z4154 u56 56) u120 120),Z723⟩,⟨(R u82 Z1012 82),(R u63 (R u48 Z2388 48) 63),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z1367 u155 155),(R u63 (R u60 Z3023 60) 63),(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩,⟨⟨Z512,(R u98 Z1840 98),(R (R Z3957 u56 56) u120 120),Z512⟩,⟨(R u32 Z780 32),Z2198,(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R u82 Z1115 82),Z2525,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R u63 Z3140 63),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1500,Z3325,(R u67 Z139 67)⟩,⟨Z610,(R u98 Z1942 98),Z4038,Z610⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z2274 u112 112) u124 124),(R (R Z827 u96 96) u112 112),(R (R Z827 u96 96) u112 112)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z2747 u119 119) u125 125),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z314,(R u63 Z1572 63),Z3896,Z314⟩,⟨Z648,(R u48 Z2020 48),Z4109,Z648⟩,⟨(R u67 Z960 67),(R u48 Z2333 48),(R u67 Z960 67),(R u67 Z960 67)⟩,⟨(R u82 Z1319 82),Z2947,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z400,(R u67 Z1781 67),Z3930,Z400⟩,⟨(R Z749 u143 143),(R u34 Z2122 34),(R Z749 u143 143),(R Z749 u143 143)⟩,⟨Z1051,(R u63 Z2396 63),Z1051,Z1051⟩,⟨Z1381,(R u63 Z3030 63),Z1381,Z1381⟩⟩,⟨⟨Z522,Z1866,Z3969,Z522⟩,⟨(R u48 Z784 48),(R (R Z2217 u111 111) u123 123),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨Z1136,Z2594,Z1136,Z1136⟩,⟨(R (R Z1443 u96 96) u124 124),(R u128 (R u126 Z3217 126) 128),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨Z185,(R u32 Z1512 32),Z3495,Z185⟩,⟨Z616,Z1977,Z4045,Z616⟩,⟨(R u82 Z907 82),(R Z2297 u173 173),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1235,(R u126 Z2787 126),Z1235,Z1235⟩⟩,⟨⟨(R u67 Z332 67),(R (R (R u32 Z1631 32) u64 64) u160 160),Z3902,(R u67 Z332 67)⟩,⟨(R (R Z669 u69 69) u73 73),(R (R Z2063 u112 112) u120 120),Z4118,(R (R Z669 u69 69) u73 73)⟩,⟨(R Z965 u81 81),Z2362,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u82 Z1328 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z404,(R u67 Z1791 67),Z3940,Z404⟩,⟨Z761,(R u98 Z2152 98),Z761,Z761⟩,⟨(R (R Z1070 u69 69) u81 81),(R u63 Z2402 63),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R Z1391 u123 123),(R u63 Z3037 63),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u67 Z543 67),Z1886,Z3976,(R u67 Z543 67)⟩,⟨(R u32 Z789 32),Z2223,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R Z1155 u151 151),(R (R Z2642 u119 119) u123 123),(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1454,(R u63 Z3238 63),Z1454,Z1454⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1479,(R u63 Z3243 63),(R u67 (R u65 Z117 65) 67)⟩,⟨Z548,Z1905,Z4022,Z548⟩,⟨(R u48 (R u32 Z796 32) 48),(R u60 (R u48 Z2235 48) 60),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2699 u114 114) u120 120) u124 124),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z288,(R u126 Z1546 126),Z3639,Z288⟩,⟨Z622,(R (R Z2005 u111 111) u119 119),Z4055,Z622⟩,⟨Z935,Z2320,Z935,Z935⟩,⟨Z1268,(R u63 Z2821 63),Z1268,Z1268⟩⟩,⟨⟨(R u67 Z343 67),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3914 u56 56) u120 120),(R u67 Z343 67)⟩,⟨Z715,Z2093,Z4128,Z715⟩,⟨(R u82 Z1008 82),(R u126 Z2375 126),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R Z1363 u155 155),(R u126 Z2998 126),(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨Z498,(R u98 Z1836 98),Z3951,Z498⟩,⟨(R (R Z776 u95 95) u111 111),(R Z2191 u171 171),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2488,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R u63 Z3137 63),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z1496 u95 95) u125 125),(R (R (R u63 Z3247 63) u64 64) u191 191),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u67 Z558 67),(R u98 Z1936 98),(R (R Z4030 u56 56) u120 120),(R u67 Z558 67)⟩,⟨Z808,Z2258,Z808,Z808⟩,⟨(R u32 Z1190 32),Z2733,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨Z308,(R u63 (R u32 Z1563 32) 63),Z3756,Z308⟩,⟨Z634,(R (R Z2010 u111 111) u119 119),Z4103,Z634⟩,⟨(R u67 Z951 67),(R (R Z2328 u111 111) u125 125),(R u67 Z951 67),(R u67 Z951 67)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2912,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z388,Z1777,Z3924,Z388⟩,⟨Z724,(R (R Z2114 u73 73) u97 97),Z4155,Z724⟩,⟨Z1021,(R u63 (R u48 Z2390 48) 63),Z1021,Z1021⟩,⟨Z1369,(R u63 (R u60 Z3024 60) 63),Z1369,Z1369⟩⟩,⟨⟨Z515,(R u98 Z1841 98),Z3963,Z515⟩,⟨(R u48 Z781 48),Z2200,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u82 Z1121 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1423,(R u128 (R u126 Z3214 126) 128),Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u32 Z1501 32),Z3327,(R u67 Z172 67)⟩,⟨Z612,(R u98 Z1948 98),Z4039,Z612⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2275 u112 112) u124 124),(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z2748 u119 119) u125 125),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨Z316,(R u63 Z1573 63),Z3897,Z316⟩,⟨Z654,Z2041,(R (R Z4110 u56 56) u120 120),Z654⟩,⟨Z961,(R u48 Z2342 48),Z961,Z961⟩,⟨(R u82 Z1322 82),Z2948,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z401,(R u67 Z1782 67),Z3934,Z401⟩,⟨(R Z750 u143 143),(R u98 Z2145 98),(R Z750 u143 143),(R Z750 u143 143)⟩,⟨Z1053,(R u63 Z2398 63),Z1053,Z1053⟩,⟨(R Z1388 u95 95),(R u63 Z3031 63),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z524,(R Z1875 u33 33),Z3970,Z524⟩,⟨(R u32 Z785 32),(R (R Z2219 u111 111) u123 123),(R u32 Z785 32),(R u32 Z785 32)⟩,⟨Z1139,Z2600,Z1139,Z1139⟩,⟨(R (R Z1445 u96 96) u124 124),(R u128 (R u126 Z3218 126) 128),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨Z186,Z1532,Z3496,Z186⟩,⟨Z617,(R Z1979 u167 167),(R (R Z4046 u56 56) u120 120),Z617⟩,⟨(R u82 Z910 82),(R Z2299 u173 173),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1248,(R u126 Z2788 126),Z1248,Z1248⟩⟩,⟨⟨(R u67 Z333 67),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3906,(R u67 Z333 67)⟩,⟨(R (R Z670 u69 69) u73 73),Z2064,Z4119,(R (R Z670 u69 69) u73 73)⟩,⟨(R u82 Z997 82),(R u126 Z2363 126),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1329 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z405,(R u67 Z1792 67),Z3943,Z405⟩,⟨(R Z771 u95 95),(R u98 Z2154 98),(R Z771 u95 95),(R Z771 u95 95)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R u48 Z2456 48) u64 64) u176 176),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R (R u60 Z3094 60) u64 64) u188 188),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z544,Z1892,(R (R Z3977 u56 56) u120 120),Z544⟩,⟨(R u48 Z790 48),(R u48 Z2228 48),(R u48 Z790 48),(R u48 Z790 48)⟩,⟨Z1156,(R (R Z2645 u119 119) u123 123),Z1156,Z1156⟩,⟨Z1457,(R u63 Z3239 63),Z1457,Z1457⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
