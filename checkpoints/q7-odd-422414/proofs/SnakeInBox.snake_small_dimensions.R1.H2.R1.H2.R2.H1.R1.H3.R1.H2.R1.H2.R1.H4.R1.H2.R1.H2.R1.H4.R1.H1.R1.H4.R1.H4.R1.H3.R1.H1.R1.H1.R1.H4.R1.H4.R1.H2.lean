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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 97318524510351) (lf 4353854988144777773078) (lf 3260741)) (node (lf 1812127763) (lf 828762948696850582) (lf 778327) (lf 15369207836)) (node (lf 103914386186389) (lf 292768064666468384) (lf 130307900334283) (lf 12483231802)) (node (lf 125356406571176) (lf 14832771277) (lf 66528440295513) (lf 125356406571176))) (node (node (lf 92919001391241) (lf 4362477585) (lf 8120901719) (lf 3285391)) (node (lf 47832447049751) (lf 101717040857256) (lf 63229100089443) (lf 126454441230366)) (node (lf 3468267126078467915790) (lf 12027736546106405347394) (lf 909415) (lf 16241279043)) (node (lf 1035927981531660455) (lf 113813011087502) (lf 2007229) (lf 1035927981531660455))) (node (node (lf 25840603750411) (lf 102266796671155) (lf 67626206978075) (lf 9664225296)) (node (lf 119309428072601) (lf 103366643826858) (lf 1892455) (lf 11677491246)) (node (lf 35736342749209) (lf 7047159881) (lf 67627817787475) (lf 14362280022)) (node (lf 58827831894059) (lf 63228026216531) (lf 549504033107984446) (lf 58827831894059))) (node (node (lf 44532435656719) (lf 16443154581) (lf 1810525) (lf 113259898847256)) (node (lf 50029859659787) (lf 12685058205) (lf 7047274537) (lf 12214640694)) (node (lf 88521357598865) (lf 129206509478091) (lf 13724918087123332661300) (lf 133056611369066)) (node (lf 12684992683) (lf 14564368595) (lf 3309861) (lf 12684992683)))) (node (node (node (lf 1630345) (lf 96768768688270) (lf 119311441748119) (lf 3211591)) (node (lf 10182981059645553156114) (lf 35737953558581) (lf 6376087631) (lf 10469965852)) (node (lf 121506572181645) (lf 680003) (lf 129758144512170) (lf 14630469696)) (node (lf 10847144907794660253730) (lf 15906480269) (lf 545000433883349048) (lf 10847144907794660253730))) (node (node (lf 5033287691) (lf 97318457409680) (lf 8120901705) (lf 3342711)) (node (lf 12282175639) (lf 1531963) (lf 133606435250403) (lf 11677319203)) (node (lf 87421577519247) (lf 13893181639) (lf 7449960527) (lf 13825253454)) (node (lf 7046897705) (lf 5436465169) (lf 16443482301) (lf 7046897705))) (node (node (lf 10671497359) (lf 7852171315) (lf 3468402267056396386330) (lf 15369109520)) (node (lf 7969822186296669536392) (lf 1548349) (lf 4353927054535982596134) (lf 11677769774)) (node (lf 4362346527) (lf 15638012103) (lf 4501537041969656250418) (lf 128657491050586)) (node (lf 129205167038635) (lf 133605092925651) (lf 3252619) (lf 129205167038635))) (node (node (lf 114908697043081) (lf 65424767508503) (lf 6241820701) (lf 126454038577176)) (node (lf 120409073885339) (lf 4362592311) (lf 128108608430249) (lf 133053121708086)) (node (lf 88521156264080) (lf 128656686547147) (lf 1103514964915290292) (lf 88521156264080)) (node (lf 11879686285) (lf 14832836821) (lf 3326247) (lf 11879686285)))) (node (node (node (lf 1368215) (lf 35737416622125) (lf 972895731106496662) (lf 3244381)) (node (lf 116560313417877) (lf 66524816023607) (lf 6375989279) (lf 102265185058846)) (node (lf 8117414155484147122316) (lf 1745097) (lf 7315742797) (lf 15704342592)) (node (lf 127005338443943) (lf 4058707078566841499662) (lf 8255332443) (lf 127005338443943))) (node (node (lf 112160656195725) (lf 32439284424723) (lf 119311374647496) (lf 3244411)) (node (lf 14429708439) (lf 67623924883483) (lf 827491) (lf 13825064995)) (node (lf 87971601793166) (lf 127008023109831) (lf 7449731119) (lf 133054732320846)) (node (lf 12416589993) (lf 663569) (lf 1007711) (lf 12416589993))) (node (node (lf 113810124972175) (lf 12416622771) (lf 121510733439179) (lf 9664659472)) (node (lf 17044376608787) (lf 35738221977629) (lf 127558852821190) (lf 133052584837166)) (node (lf 2214830097) (lf 15638143177) (lf 133605898215603) (lf 15705350250)) (node (lf 128655344107691) (lf 133055269994707) (lf 3350935) (lf 128655344107691))) (node (node (lf 114910844690577) (lf 4353710854812276670486) (lf 121510733455517) (lf 86871887822876)) (node (lf 119859250954395) (lf 4228341807) (lf 1925227) (lf 113262180548666)) (node (lf 811043) (lf 7315497035) (lf 8121147447) (lf 811043)) (node (lf 8707709976289488486540) (lf 14832803989) (lf 3162419) (lf 8707709976289488486540)))) (node (node (node (lf 10268844169) (lf 4362477615) (lf 118211594469526) (lf 3309923)) (node (lf 47832447000599) (lf 66524816023593) (lf 51683221176352) (lf 117658348077086)) (node (lf 34636696870935) (lf 1876181) (lf 15906726061) (lf 14362001475)) (node (lf 12282355879) (lf 114363102478534) (lf 8255135803) (lf 12282355879))) (node (node (lf 17043571204107) (lf 102816619602099) (lf 1794139) (lf 95667175669776)) (node (lf 1253401) (lf 103916399648939) (lf 1876195) (lf 983075)) (node (lf 18144022470681) (lf 1646665) (lf 60480388137008) (lf 15369683030)) (node (lf 15637749897) (lf 114912791199888) (lf 974911) (lf 15637749897))) (node (node (lf 13892968591) (lf 12685090997) (lf 120960977617098) (lf 100065759117336)) (node (lf 50031738724379) (lf 12685107381) (lf 127558852591782) (lf 12214362166)) (node (lf 4362346521) (lf 1663051) (lf 133605831098546) (lf 1876088)) (node (lf 7315234859) (lf 7852433491) (lf 3178789) (lf 7315234859))) (node (node (lf 7674638256168252850316) (lf 100617327796375) (lf 14832803997) (lf 10469507100)) (node (lf 88521223397525) (lf 4228243487) (lf 67627146567723) (lf 15369453626)) (node (lf 1876137) (lf 14027432139) (lf 7986798679) (lf 1876137)) (node (lf 4058562945784431853582) (lf 48934106587159) (lf 3350935) (lf 4058562945784431853582))))) (node (node (node (node (lf 1171593) (lf 97318524477583) (lf 4353854988144777674774) (lf 3293509)) (node (lf 3422740499) (lf 101167352037526) (lf 778319) (lf 126454307012636)) (node (lf 121506572230805) (lf 292768064398032928) (lf 130307900137643) (lf 548928)) (node (lf 1368103) (lf 15906513101) (lf 66528440164409) (lf 1368103))) (node (node (lf 110511187435657) (lf 97318524526737) (lf 5973401625) (lf 3309941)) (node (lf 10671562903) (lf 101717040857240) (lf 106993846205060452603936802) (lf 128653464518686)) (node (lf 88521357615255) (lf 12027736550504451858498) (lf 909391) (lf 983107)) (node (lf 1384489) (lf 1712209) (lf 1941725) (lf 1384489))) (node (node (lf 43432789794827) (lf 133053122248883) (lf 67626072694811) (lf 113259361976336)) (node (lf 6789122479188201341064) (lf 103366643826842) (lf 65427989127207) (lf 113261375242286)) (node (lf 2214846489) (lf 7047028745) (lf 67627817787443) (lf 14630559834)) (node (lf 90068884532266470469812234) (lf 102158438002440724053245970) (lf 3162371) (lf 90068884532266470469812234))) (node (node (lf 88520417992845) (lf 9002857885867424759956) (lf 6241869909) (lf 117657945423896)) (node (lf 50031738740763) (lf 12684992669) (lf 8121032777) (lf 15369420854)) (node (lf 88521223381137) (lf 129207314784459) (lf 16443662549) (lf 15704457322)) (node (lf 11611234445) (lf 14832804051) (lf 3326245) (lf 11611234445)))) (node (node (node (lf 1237135) (lf 96768768655502) (lf 119311441649815) (lf 3162443)) (node (lf 99516339658901) (lf 66524279136309) (lf 6376087583) (lf 10603487262)) (node (lf 8117288054694580748428) (lf 811075) (lf 129758144315562) (lf 827456)) (node (lf 10847144912192706764834) (lf 8707854109071898132620) (lf 545000433883217976) (lf 10847144912192706764834))) (node (node (lf 2885902347) (lf 97318457376912) (lf 8120901657) (lf 3162491)) (node (lf 14429659287) (lf 67624059232307) (lf 128658297356515) (lf 12214255651)) (node (lf 720663361889681550) (lf 127008023060679) (lf 7449960495) (lf 15369617486)) (node (lf 11879653543) (lf 5436465169) (lf 134156258083004) (lf 11879653543))) (node (node (lf 11745239183) (lf 4094107701) (lf 4501428942933745877018) (lf 126453501706256)) (node (lf 7969822190145161576584) (lf 35738222026805) (lf 4353927054535982366758) (lf 15369355310)) (node (lf 35736342732825) (lf 13490512009) (lf 134706483716307) (lf 133055537627226)) (node (lf 129205167055019) (lf 133605361361107) (lf 3285391) (lf 129205167055019))) (node (node (lf 97317584773261) (lf 4353710855362368127014) (lf 6241755165) (lf 128653061865496)) (node (lf 120409073901723) (lf 4362592303) (lf 128108541542600) (lf 12214796342)) (node (lf 319523) (lf 128657491853515) (lf 8121147507) (lf 319523)) (node (lf 15906250925) (lf 16443449557) (lf 3162411) (lf 15906250925)))) (node (node (node (lf 1630359) (lf 3288719405) (lf 118761685926038) (lf 3318163)) (node (lf 1237015) (lf 66524279136297) (lf 6241853521) (lf 10603724830)) (node (lf 8117414157133615890572) (lf 1876169) (lf 7315742765) (lf 16241279040)) (node (lf 12282306727) (lf 4058707078566841466894) (lf 8255332411) (lf 12282306727))) (node (node (lf 112161729937549) (lf 63225878470707) (lf 119311374647448) (lf 83572547584016)) (node (lf 118209782210711) (lf 4501284810151336230938) (lf 860261) (lf 14362001443)) (node (lf 87971601760398) (lf 14430101703) (lf 7449944145) (lf 13825409102)) (node (lf 11879653513) (lf 114912858316945) (lf 1007679) (lf 11879653513))) (node (node (lf 113811198713999) (lf 12685058227) (lf 121510733439131) (lf 85772107743256)) (node (lf 17044376608779) (lf 35738221912093) (lf 127558852821158) (lf 11677925422)) (node (lf 4362346525) (lf 14564270217) (lf 134156727894226) (lf 16241279077)) (node (lf 1417261) (lf 133055538430163) (lf 3178773) (lf 1417261))) (node (node (lf 6493974569610265067656) (lf 101717107957927) (lf 14832853197) (lf 95667980976156)) (node (lf 119859250970779) (lf 4228341791) (lf 67627280851043) (lf 117660227125306)) (node (lf 10773348927599370633250) (lf 6241787981) (lf 7986896999) (lf 10773348927599370633250)) (node (lf 1433647) (lf 16443416725) (lf 3277107) (lf 1433647)))) (node (node (node (lf 13490069641) (lf 3288719377) (lf 1777753) (lf 3342691)) (node (lf 30238650327059) (lf 66524816023577) (lf 51682952740896) (lf 119857371365406)) (node (lf 3468267126628559306774) (lf 125358554317000) (lf 15906480301) (lf 14630469699)) (node (lf 127005875364007) (lf 936862535504150670) (lf 13946292525157864652858) (lf 127005875364007))) (node (node (lf 25840603766799) (lf 133602945179827) (lf 67626206978131) (lf 100065222246416)) (node (lf 3246879176145877778452) (lf 103916399648923) (lf 1908965) (lf 100067235512366)) (node (lf 18144022470673) (lf 5973286983) (lf 60480387940400) (lf 126458199326806)) (node (lf 8560118009301034123400) (lf 114912791167120) (lf 909407) (lf 8560118009301034123400))) (node (node (lf 113811198828687) (lf 12416622741) (lf 120960977617050) (lf 102264782405656)) (node (lf 32437673615379) (lf 103916399599773) (lf 127008761233574) (lf 113261912113206)) (node (lf 4362346513) (lf 58829979639883) (lf 2007157) (lf 128658296356966)) (node (lf 7315267629) (lf 6241853525) (lf 3195173) (lf 7315267629))) (node (node (lf 7674638256168252850312) (lf 828762948696850582) (lf 14832738461) (lf 113260167282716)) (node (lf 103914654638235) (lf 35738222010417) (lf 4501501009324950700106) (lf 126456320278586)) (node (lf 1482925) (lf 14832738507) (lf 7986798647) (lf 1482925)) (node (lf 4058562945784431820814) (lf 48934106488855) (lf 3178821) (lf 4058562945784431820814))))) (node (node (node (node (lf 1237129) (lf 792729753094504590) (lf 4353854987594686316566) (lf 3342661)) (node (lf 5570224147) (lf 100617260679318) (lf 778271) (lf 128653330300956)) (node (lf 103914386186381) (lf 581699) (lf 129207851638955) (lf 13825065024)) (node (lf 56628540203047) (lf 14027432077) (lf 66527500640313) (lf 56628540203047))) (node (node (lf 1812062219) (lf 97318524493969) (lf 66526426882073) (lf 3342709)) (node (lf 100615985504407) (lf 101717040758936) (lf 106994141352965631956762658) (lf 133051511095326)) (node (lf 88521357615247) (lf 118211393167559) (lf 909359) (lf 117661569302606)) (node (lf 3825541159) (lf 5436465229) (lf 1941693) (lf 3825541159))) (node (node (lf 43433863536651) (lf 133053390684339) (lf 67626072629275) (lf 117657408552976)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 57731273252903) (lf 117659421818926)) (node (lf 35736342749201) (lf 14027399367) (lf 64329148424243) (lf 15369715802)) (node (lf 102816082665643) (lf 102158438020455122562727954) (lf 3187075) (lf 102816082665643))) (node (node (lf 114910844559503) (lf 1499191) (lf 6241869901) (lf 119856968712216)) (node (lf 102815008792731) (lf 851282596235411612) (lf 7047028777) (lf 126456051843126)) (node (lf 88521290514584) (lf 129207314800843) (lf 16443662517) (lf 16241328242)) (node (lf 15906218155) (lf 16443416787) (lf 3162407) (lf 15906218155)))) (node (node (node (lf 1368207) (lf 96218677297294) (lf 118211661586583) (lf 3342667)) (node (lf 117108525703317) (lf 35737953558569) (lf 6376054863) (lf 95668115193886)) (node (lf 8117414157133615939732) (lf 11953940565911115726914) (lf 129207784521898) (lf 1876032)) (node (lf 100617059377319) (lf 1695823) (lf 545000433077911608) (lf 100617059377319))) (node (node (lf 95118293082253) (lf 97318323159184) (lf 119311441764505) (lf 3187075)) (node (lf 118209782161559) (lf 67624059232299) (lf 133056343867619) (lf 12482723875)) (node (lf 720663361889681550) (lf 14430052551) (lf 7449927759) (lf 126457662455886)) (node (lf 12416524455) (lf 663629) (lf 1007735) (lf 12416524455))) (node (node (lf 13892722831) (lf 7852204085) (lf 4501428942933745811482) (lf 128652524994576)) (node (lf 7969822190145161560200) (lf 35738222026797) (lf 4353927053985891008550) (lf 126455514972206)) (node (lf 2214830105) (lf 14564335817) (lf 134706483716275) (lf 14630715482)) (node (lf 102266259734699) (lf 133605361377491) (lf 3293443) (lf 102266259734699))) (node (node (lf 114909770817677) (lf 4353710855362368126998) (lf 12839352759550854397980) (lf 133051108442136)) (node (lf 102265185861787) (lf 4362592287) (lf 128108541542568) (lf 12482773050)) (node (lf 352291) (lf 1679437) (lf 8121147495) (lf 352291)) (node (lf 15906349229) (lf 14564368533) (lf 3309867) (lf 15906349229)))) (node (node (node (lf 1630375) (lf 35737416622121) (lf 972895731106496662) (lf 3162467)) (node (lf 30238650343447) (lf 66524279136281) (lf 51683221241936) (lf 10603749406)) (node (lf 1302559) (lf 1745101) (lf 13429720636300764741676) (lf 983104)) (node (lf 127005875314855) (lf 4058707078016750108686) (lf 8255266907) (lf 127005875314855))) (node (node (lf 112161730035853) (lf 92487031301390908245950482) (lf 119311374549144) (lf 85771570872336)) (node (lf 14429905047) (lf 4501284810151336165402) (lf 893029) (lf 14630469667)) (node (lf 87421510402190) (lf 15503843527) (lf 7449747505) (lf 119861129461846)) (node (lf 15637815465) (lf 114912858284177) (lf 974959) (lf 15637815465))) (node (node (lf 11745353871) (lf 12148170901) (lf 121510733373595) (lf 86871619387416)) (node (lf 32437673631771) (lf 11658617006051033448476) (lf 1044962122311188646) (lf 102266795671606)) (node (lf 35736342700049) (lf 15638012041) (lf 134156727894194) (lf 16242221170)) (node (lf 3288703019) (lf 133055538446547) (lf 3277077) (lf 3288703019))) (node (node (lf 7674566190327676371080) (lf 101717107957911) (lf 121510733389981) (lf 100066027552796)) (node (lf 1286173) (lf 4228309039) (lf 67627280851019) (lf 119859250413626)) (node (lf 1417385) (lf 7315529805) (lf 7986896983) (lf 1417385)) (node (lf 26941189316623) (lf 9003002018649834406036) (lf 3309875) (lf 26941189316623)))) (node (node (node (lf 11342651529) (lf 4362477613) (lf 5973401685) (lf 3309929)) (node (lf 47830836371475) (lf 101717107974297) (lf 50583441113120) (lf 10604027934)) (node (lf 3468267126628559306766) (lf 1630279) (lf 1067481769849749676) (lf 15435874371)) (node (lf 15503581351) (lf 114363102478478) (lf 2007277) (lf 15503581351))) (node (node (lf 43432789811215) (lf 133603213615283) (lf 67626206978123) (lf 102264245534736)) (node (lf 3246879176145877778440) (lf 103916399583387) (lf 1941733) (lf 102266258800686)) (node (lf 35736342749213) (lf 7047028807) (lf 60480119504944) (lf 128657222615126)) (node (lf 1400875) (lf 114912656949392) (lf 909375) (lf 1400875))) (node (node (lf 927837191354318991) (lf 16443187381) (lf 120960977551514) (lf 10201071640)) (node (lf 50029859659795) (lf 12685107373) (lf 1908841) (lf 117659958689846)) (node (lf 88521357631641) (lf 99740291233316286277107722) (lf 66528306159701) (lf 133056342933606)) (node (lf 7315365933) (lf 7852499029) (lf 3227941) (lf 7315365933))) (node (node (lf 7674638256168252833928) (lf 101167352135846) (lf 995415378645057692) (lf 117658213859356)) (node (lf 121506840682651) (lf 292768064666533936) (lf 4501501009324950700074) (lf 128655343566906)) (node (lf 1876141) (lf 15906480331) (lf 7986667575) (lf 1876141)) (node (lf 4058562945234340462606) (lf 65426915254295) (lf 3195205) (lf 4058562945234340462606))))) (node (node (node (node (lf 1368201) (lf 96768768688294) (lf 119311441748167) (lf 3162439)) (node (lf 3422773267) (lf 1515577) (lf 6376087639) (lf 133051376877596)) (node (lf 121506572230797) (lf 614467) (lf 129758144512202) (lf 14362001472)) (node (lf 10846928735012546469922) (lf 15906611405) (lf 545000433883349080) (lf 10846928735012546469922))) (node (node (lf 2885804043) (lf 97318457409704) (lf 8120901717) (lf 3252619)) (node (lf 118208171548823) (lf 101716906541208) (lf 106994141370980030466244642) (lf 10604183582)) (node (lf 88521357582479) (lf 127007486189767) (lf 7449960551) (lf 119860592590926)) (node (lf 3825606697) (lf 663631) (lf 1810621) (lf 3825606697))) (node (node (lf 43433863667727) (lf 3825639475) (lf 4501428942933745877066) (lf 119856431841296)) (node (lf 7969822190145161576596) (lf 102816283967642) (lf 4353927054535982596166) (lf 119858445107246)) (node (lf 2214846481) (lf 14564270279) (lf 4501537042520553046066) (lf 126458467762266)) (node (lf 129204361732267) (lf 120410953392339) (lf 3227907) (lf 129204361732267))) (node (node (lf 97316510998665) (lf 65424767508519) (lf 6241869853) (lf 15369175064)) (node (lf 120407194837147) (lf 4362592315) (lf 108807751456828358694338600) (lf 128655075131446)) (node (lf 88521290514576) (lf 119860593524939) (lf 16443416757) (lf 88521290514576)) (node (lf 12685025453) (lf 14295916693) (lf 3211559) (lf 12685025453)))) (node (node (node (lf 1630351) (lf 1450033) (lf 118761685926086) (lf 3342675)) (node (lf 116560313385109) (lf 35737953558553) (lf 6376054815) (lf 100066161770526)) (node (lf 8117414157133615939724) (lf 1679561) (lf 1941613) (lf 15435874368)) (node (lf 11745435815) (lf 4058707078566841499718) (lf 8255332459) (lf 11745435815))) (node (node (lf 112710479126669) (lf 1466419) (lf 119311441666201) (lf 3219847)) (node (lf 12282224791) (lf 67624059232283) (lf 133056612303075) (lf 524323)) (node (lf 87971601793174) (lf 15503794375) (lf 7449927727) (lf 128656685744206)) (node (lf 15637749927) (lf 663625) (lf 1007727) (lf 15637749927))) (node (node (lf 96217938927759) (lf 7852236853) (lf 4501428942383386017818) (lf 133050571571216)) (node (lf 1269787) (lf 35738222026781) (lf 128108608643271) (lf 128654538260526)) (node (lf 35736342732817) (lf 15638077641) (lf 134706483585203) (lf 15436914790)) (node (lf 128654538801323) (lf 119861130461395) (lf 3326211) (lf 128654538801323))) (node (node (lf 114910844559501) (lf 4353710855362368028694) (lf 14832853205) (lf 10201530392)) (node (lf 119857371906203) (lf 4228341815) (lf 128108407095464) (lf 12482797626)) (node (lf 417827) (lf 6241755211) (lf 8121147479) (lf 417827)) (node (lf 15906218125) (lf 16443482325) (lf 3326251) (lf 15906218125)))) (node (node (node (lf 891803995751956616) (lf 35737416622097) (lf 118761685827734) (lf 3228003)) (node (lf 47830836387863) (lf 66524816023605) (lf 51683221241888) (lf 113260301500446)) (node (lf 18144022421519) (lf 1876173) (lf 15906726093) (lf 13825065027)) (node (lf 15503532199) (lf 114912858300615) (lf 8255266875) (lf 15503532199))) (node (node (lf 1171471) (lf 92487031319405306755432466) (lf 119311240331416) (lf 86871082516496)) (node (lf 963870386419859607) (lf 4501284809600976371738) (lf 958565) (lf 16241279011)) (node (lf 1318945) (lf 15503909063) (lf 60480388137040) (lf 14362124374)) (node (lf 15637881001) (lf 114912791199944) (lf 974943) (lf 15637881001))) (node (node (lf 13892837519) (lf 16443154611) (lf 120410684874907) (lf 95667712540696)) (node (lf 50029859676187) (lf 103916399665309) (lf 1044962122311188646) (lf 12214337590)) (node (lf 2214797329) (lf 8560262142083443769480) (lf 134156727763122) (lf 983141)) (node (lf 4094009387) (lf 1744981) (lf 3293461) (lf 4094009387))) (node (node (lf 7674638247921714299016) (lf 101717107859607) (lf 14832853149) (lf 102265050841116)) (node (lf 51131384569883) (lf 4228309023) (lf 67627280850987) (lf 12483076154)) (node (lf 1482921) (lf 7315628109) (lf 7986896951) (lf 1482921)) (node (lf 4058562945784431853606) (lf 1761367) (lf 3244349) (lf 4058562945784431853606)))) (node (node (node (lf 13490135177) (lf 4362477609) (lf 5973401673) (lf 3244397)) (node (lf 47832446984211) (lf 101717107875993) (lf 1859683) (lf 15369224222)) (node (lf 3468267126628559273998) (lf 56630687948871) (lf 909419) (lf 15704342595)) (node (lf 15503646887) (lf 114363102445710) (lf 2007261) (lf 15503646887))) (node (node (lf 43433863553039) (lf 133603213631667) (lf 51133398212635) (lf 9664200720)) (node (lf 119309428007061) (lf 102816351084699) (lf 2007269) (lf 11677466670)) (node (lf 2214846493) (lf 7047094345) (lf 1990771) (lf 133055269191766)) (node (lf 32438747504683) (lf 1728595) (lf 778303) (lf 32438747504683))) (node (node (lf 1187857) (lf 16443220149) (lf 120410617757850) (lf 10201096216)) (node (lf 32437673615371) (lf 12685107357) (lf 8121032807) (lf 119858981978166)) (node (lf 88521357631633) (lf 120410416455883) (lf 13724904574675183108148) (lf 15436021862)) (node (lf 11879686315) (lf 7852433429) (lf 3260709) (lf 11879686315))) (node (node (lf 3422724115) (lf 101167352135830) (lf 778331) (lf 119857237147676)) (node (lf 86322065875085) (lf 292768064666533920) (lf 4501501008774590709802) (lf 133053390143546)) (node (lf 1876149) (lf 13758980237) (lf 113038991888536552793096246) (lf 1876149)) (node (lf 97318524510375) (lf 4353854988144777773126) (lf 3227973) (lf 97318524510375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afa3b3c3cd081d 0x18fa3b4c21b0442 0x1da63b486390432 0x148c3b5c483071d) (w 0x148c396476d874e 0xd3418d476f8a42 0xe841cf83610ee3 0xe841a2839c8ee7)) (q (w 0x1dde05584168eeb 0x1de61b0831b064a 0x131c3bdc31d081d 0x1de4283849f0a96) (w 0x12fc388865d0e0e 0x131a3bec5630b3a 0x1da429e477f8ada 0x148429286cc8f03))) (q (q (w 0x1e1601d81f88f07 0x13323c3c2170605 0x1b4c2bd8789830a 0x19a23c5c75f0dd6) (w 0x38c08d478d8856 0x1c0423f814905da 0xe723c7c74d0d4e 0x1e4e02987918766)) (q (w 0xb0a3c6c78d0ebd 0x8841814795819e 0xba40a4828f0f2f 0x1bac353866f0ca2) (w 0xbb414887968f33 0x195432c86330292 0x16223cdc7990856 0x1e6a3cec56d0522)))) (q (q (q (w 0x2c058839f076a 0xd843bc831b016a 0x103c20b854b0a0e 0x167425f841b0666) (w 0xd3421b479b8ac6 0xe642a5840f0f3f 0x1e862b1859d0a0e 0x105a3d1c4a909a1)) (q (w 0x1e9e1cf87a58016 0x10623d4c34f06a2 0x10bc18d47ab8156 0x141c1b087790f5b) (w 0x167425f87ab0a96 0x15b42c347798ac6 0x1ec633487af89be 0x1ece17582e90d75))) (q (q (w 0x5643dac29b0605 0x1ecc3b487990f62 0x1ede148858a8f63 0x15c00682850f61) (w 0x1dcc2048059009a 0x126a3d8c55b097e 0x14f23dcc149090a 0x14843ddc4df0442)) (q (w 0x1ef63dc86a10c6e 0xd5c1d183b50f32 0x105c00280b50162 0x13443cd854f0f62) (w 0x158c1b0831b0f52 0x1e663bc87a1097e 0x103c20c800b0ee5 0x158c25f87990ee7))))) (q (q (q (q (w 0x1e6e2cc85c08f33 0x1dca3d0c2ed023d 0x158c25f87990a96 0x1e661d8864a8ee7) (w 0x1e2a3d8c3b10c6d 0xccc3b9478b8f06 0x6140e586c48ee7 0xe7a3dfc6dd0482)) (q (w 0x13441a787c1801a 0x1f1619387c389b6 0xf3a3e3c5210b81 0x141c1b287c98ac6) (w 0x9aa3e5c59d0ee6 0x1efc3e6c2e90522 0x1efe2b6822f0dba 0x1bcc3e7c2e70f35))) (q (q (w 0x15b429087bf047e 0x1f2c2ac87c50e76 0xd8439a831b08fe 0x12fc283850906ca) (w 0x1dcc3a085650ac6 0x60c26447bf8b3a 0x1624143827d0f97 0x1f4629084df0ada)) (q (w 0x14143e9c00b0741 0x1f4624f87d08fab 0x1b723ebc36508b1 0x1cec26f879d0fa2) (w 0x1d043df84a90a9a 0x1eba3b9c55b0ee6 0x132c18e84170836 0x137c2b682850306)))) (q (q (q (w 0x5643d0479d8a42 0xe8433586a3006e 0x24c20680ad0166 0xd3c277479d8f3a) (w 0x136c2688399032a 0x12fc3ce875b0662 0x13ba3cec7630ab6 0xe641a787bf835e)) (q (w 0x1f4619884db09a2 0x1b9c14885710b11 0x137c2ad85590f3a 0x1cf43e8875b0ec6) (w 0x1e763b9847f097e 0x104c33580ad0dcd 0x162420d842b0522 0x1f662b684df0f5e))) (q (q (w 0x1d8c2ad879d0a9e 0x12fc39e87d10eb6 0xf3422c479d8ee6 0x167c3ce87490fa3) (w 0x1dc23cec7730e7a 0x1f761cf87db86f2 0x1f7e20784190016 0x1f7c19887d90eb5)) (q (w 0x1d8c2b1855b097e 0x1f663ce87730e7a 0x136c20d83b10f79 0x15c00684170c9a) (w 0xde41cf800b009a 0x1f641e6833306d6 0x1dcc39e87630f3a 0x1ef63dc86a28f3b)))))) (q (q (q (q (q (w 0xe8c1a68437014e 0x106420d87df0732 0x12ac2a58331081e 0x12fc3b9873d0f3a) (w 0x56c24d47738ac6 0x1f661da831a8f3b 0x1e7432687df8766 0x1f8625f83990746)) (q (w 0xecc3f1c79d0c99 0x12fc1d183450636 0x17023f2c4810842 0x110e08e83ff0886) (w 0x1e7432680510f79 0x110a3dec4810842 0x1a8c29282eb0292 0x193402980510d9e))) (q (q (w 0xe7401b87bd0762 0x1d243f0831d0fca 0x15bc2b1859f08b2 0x1dcc24087630842) (w 0x1ebc19a875a8887 0x1dcc3b184210ab6 0x1e761d8879c8f7b 0x1f8a3f2c04d0c9a)) (q (w 0xe8c1bc831b076a 0x1f8e25f87e5073e 0x10842b184430f7a 0x110e3b984810ec6) (w 0xffa3dec7e30fc1 0x15bc3de87e1863a 0x110c1df84810842 0x110e3b985630ec6)))) (q (q (q (w 0x10843d787b70dc9 0x1e6c38047bd8ade 0x14842bd82e90396 0x1d7c3a686eb0f16) (w 0x1f5c14284810f7a 0x141c24f854b0a9a 0x4c18d83610a16 0xc7419a8329002a)) (q (w 0x158c2cf855b097e 0xd843ec478b8b3a 0x1ef602683a1073e 0x177430fc6270c3d) (w 0x14843e745dd8a2a 0x145430f85fe8f9f 0x77429d4515861a 0xc0c180824b05aa))) (q (q (w 0x17fc2e485f70442 0x10742328467061a 0x1484391849b0932 0x12040ad83b10f9e) (w 0x832125c7570af2 0x17260cc82d58396 0xbac17486d30dd6 0x187e0c281f68bef)) (q (w 0x1f3c38085f70495 0xb12125c5790902 0x4740fc80cf037a 0x16435386d305da) (w 0x1c04125803700ae 0x1d3418d83390f9e 0x15e4290836506c2 0x92e110815b0902))))) (q (q (q (q (w 0xa1436987b303f1 0x153401b8059001a 0x141c1d081bd0faa 0x1944110824b0a16) (w 0x1ef42d0875f0a42 0x110c2ce87730f16 0xa0a125c4bf0ac6 0x1f3e05485f78332)) (q (w 0x1eba3eac3a30935 0x1f8e21087d98ab6 0x12043f187990935 0x141a3f1c15b0842) (w 0x1f8a3f2c4590a96 0x12fc2b1878b0f7a 0x108426f85868fc7 0x92c2b787e30c96))) (q (q (w 0x1dcc3c587bd0ab6 0x92e25f85630886 0x136c0d787c509dd 0x1e2c12584a909a2) (w 0x92e3b98443097e 0x162a221c2190605 0x72c34847738842 0xed41cf478b8d1a)) (q (w 0x1f1621087ae8f7b 0x1c3a3f1c09304fd 0x1c54210855b0f5e 0x13742c347e78496) (w 0x1f9c19384d10fd3 0x1c542ad856f0842 0x167428383610636 0x12fc2b1824b0e22)))) (q (q (q (w 0xec40ab849a8fcf 0x1c3c21587ae8fd7 0x1ea43bc84d10cba 0xc6c3f38707064a) (w 0x156c25f850706c2 0x1c4438a85630b3a 0xbc435f47798496 0x1084215877c8f53)) (q (w 0x137c2b687d90836 0x1de4254870f0a42 0x92e12587110e2a 0x1de636b82f70d25) (w 0x197420980ad014e 0x106c210842b0e0e 0x1c1c3bb865c8efb 0x1f9e20d84210856))) (q (q (w 0x1fb62ca85970de9 0x1fbe17382e90da9 0x1fc62b6856f0e75 0x1fce23f84810e69) (w 0x1fc43af85790e81 0x1fde071811c8feb 0x15bc36247f98292 0x15f437547fb8da6)) (q (w 0x15c436e47fd8ade 0xe823ffc7fd0e82 0x15c437247dd8fba 0x15ec3af48018ada) (w 0x9f2400c8010dd6 0x200e0ca84d9036e 0x1a6a3c0c4df0f01 0x7e2402c47f090a))))))) (q (q (q (q (q (q (w 0x1a3434888078382 0xbac17386bc9013 0x119c0ae867c9017 0x108421587350cc6) (w 0x203609b849b0932 0x17c2407c19d09b1 0x2cc09a45f18c5a 0x204e10c81f69023)) (q (w 0x20561a2834d082d 0x15b440bc4df0b19 0x206e12882409033 0x134a40ec3e10fb5) (w 0xb7c376481f8336 0x208e05381329043 0x1a3436280a7025d 0x209e02d8130904b))) (q (q (w 0x20a635d805b0db5 0xc02415c29f0185 0xbbc348482d85ce 0x20c61988398905f) (w 0x20ce239835f08b9 0x1c1a3d6c42d0f59 0x120436248358902 0x20e623f8744906f)) (q (w 0x20ee39985710db5 0x20f617382f30d25 0x20fe383857d0dad 0x1c1c36e82910e81) (w 0x210e0cd82849083 0x1baa422c4730635 0x822423c6dd0842 0x172c2f9484980b6)))) (q (q (q (w 0x6022e5c5df046e 0x17ec18645df8e72 0x1bcc2b787008be7 0x1a642b786a68bf7) (w 0x1a3c2b886a69097 0x213e2918696909b 0x17460b985d10bc5 0x15522f1c2e90d1d)) (q (w 0x214e25c8851897e 0x1bca42ac0eb0269 0x72c10348578902 0x216e17a86be90b3) (w 0x217638286d700b6 0x217417582e91051 0x21760e5850a9053 0x1c4a42fc05b0269))) (q (q (w 0x1c52430c7150ad6 0x1c4a431c6d70ae2 0x5ca432c7070aea 0x12a428445dd8bba) (w 0x21a6192839e90cf 0x1fb437e85990e91 0x1a3417986bc90d7 0xbe4178869090db)) (q (w 0x1244346486d90da 0x147c351486f8d86 0x21ce0cd84d890e3 0x1d1a43ac19b0419) (w 0x1a0a43bc75d0782 0x1bfa43cc6fb059e 0x1c1243dc687059e 0x1a3243ec6bf0a62))))) (q (q (q (q (w 0x1afa43fc69305d6 0x21fe43f82ed05f2 0xfc61f881030121 0x220624084850d31) (w 0x1a8a441c4850d41 0x242442c6a50942 0x121434f488784aa 0x12e425f85529113)) (q (w 0x223617c81fa9117 0x223e2bc85730e7d 0x1bec35080d50d05 0xd341bc83bc9123) (w 0x1b3a449c39f0742 0x1b4a44ac5250a3e 0x142a44bc6c50842 0xef20f6c1e103da))) (q (q (w 0xe7a44cc311062a 0x5dc151489b866a 0x10942c542a3854a 0x227611982b2854b) (w 0x4ba44fc4df0a6d 0x228e05388a182ba 0x22960ba817b0541 0x229e36f81850e8d)) (q (w 0xb02454c42b0b15 0xccc1d048ab845e 0x22be0db8356915b 0xb0a458c3a3073d) (w 0x162a459c25104b2 0x124323455d8aba 0x85c0fc48b581d6 0x17142e18000916f)))) (q (q (q (w 0x17161d8853a8b87 0xe7a454c2951151 0xa5413748b98026 0x22f60ef81d09177) (w 0xbfa45fc20f0601 0x83c18148c18592 0x19ba462c20b1187 0x13fa463c28f0522)) (q (w 0x70436948c98942 0xa4435f48cb8e02 0x120c39848cd8d76 0x234624186da919f) (w 0x116a469c4830e65 0x120c39348d581d6 0x8cc15b48d788fe 0x7f246cc5bf0b62))) (q (q (w 0xa3c33148db830a 0x12e425648dd906a 0x237e02b8132895b 0x1c92470c3650741) (w 0x1fcc1b288e38902 0xa4418148e58906 0xec410d853c91cf 0x121434b48e98b76)) (q (w 0x20141b288eb8906 0x60c0de820c91db 0x23c600a820a91df 0x822479c2cf05fd) (w 0x86429d48f58396 0x23e60de88d891ef 0x1a4a47dc4850ca9 0x121434748fd8522)))))) (q (q (q (q (q (w 0x2406119854891ff 0x2112481c50f0a75 0x241622c884588de 0x15a2471c48311c5) (w 0x6140fd490787d6 0x242e04a826c9213 0x1214346490d852a 0x244624286a2921f)) (q (w 0x244e0f081e70411 0x13ea48ac1ab0411 0xf941e844fb8a1e 0x24661da8168922f) (w 0x7e224ec3b10939 0xc0248dc5bf0b76 0x1440b4491d8592 0x248602b88d0923f))) (q (q (w 0x1c12491c05711ad 0x234c14889258906 0x182e316860a924f 0x1632494c36508bd) (w 0xcd426a492b89ba 0x24b62df879689ab 0x1622497c4250b19 0x15c1d049318ab6)) (q (w 0x24d63b4853a9267 0x4d249bc2950e29 0x105a49cc0570022 0x115c09a493b864a) (w 0x24fe19883a0927b 0x10624a0c4df0b11 0x25160088943802a 0x104c4a3c3e90635)))) (q (q (q (w 0xe724a4c381102a 0x541cd494b80b6 0x15c382494d801a 0x254600a8416929f) (w 0x104a4a9c0150741 0x5ec1164955868e 0x207640e841692af 0xa1c14a82830dad)) (q (w 0x256e199841892b3 0x20d24aec47f0e11 0x24944ae845712b6 0x257e26d870e92bb) (w 0x257424281350d25 0x2586464870e92bb 0xe34242894f0d25 0x5d4153495d92ba))) (q (q (w 0x24964ae892492c7 0xe824aec37b08b5 0x12143828693129e 0xc6a492c9250906) (w 0x3c1ce496587c6 0x8ac0ba822892cf 0x120c19987048453 0x1a4a115c835124a)) (q (w 0x8ae11584850162 0x14e2492c1850991 0x83c29e496989be 0x8ae115883492d7) (w 0x162a41ac05b0741 0x25be2ab896d8ab6 0xa12492c4df1249 0x137c29e4971847e))))) (q (q (q (q (w 0x25d610d81fa92e7 0x1b1a4bbc23f058d 0x12aa4bcc6c5090e 0x120c39744ab8972) (w 0x25f624186c292f7 0x104a4bfc3b10935 0xd8c22e4981879a 0x1eb43bb498388e6)) (q (w 0x116c1f78552930b 0xb3c41649878796 0x262e2d982fe9313 0x10624c6c3650731) (w 0xec31d495592aa 0x5ca4c8c6bb131f 0x16c408d45cb8b96 0x25764ae845e9327))) (q (q (w 0x46a454c5711151 0x15624cac48f012e 0x15ac2e04997847e 0xd3c1a284d89333) (w 0x26761b484589337 0x267e12b854f0ad1 0x161a4d0c0eb0585 0xe9c1c849a38ab6)) (q (w 0xbcc08d49a58a46 0x38c22649a781c6 0x26ae1ad84fe9353 0x16324d6c03d0239) (w 0x26c626f89af8856 0x26ce18d83c706cd 0x8324dac3310831 0x259c1cc4915922a)))) (q (q (q (w 0x26de14d858c92cf 0x15b42e049b98cae 0x26f628b85069377 0x26dc35f49bf86c2) (w 0x4ca4e0c4df0ada 0x271602889c382c2 0x1e7635f879d0c71 0x1e424e2c0a31389)) (q (w 0x8fc2aa49c786be 0x14407281309393 0x272e09b81490d1a 0x14da4e6c0e70261) (w 0x26420149cf874e 0x274e01e811e93a3 0x125a4eac0a10805 0x28408d49d788ce))) (q (q (w 0xea424d49d985ee 0x2776230849693b7 0x100a4efc1430cad 0xb7c33949e1863e) (w 0xa0a4f2c46713c7 0xc324f3c193053e 0x5426946058c0a 0x158c2a949e989a2)) (q (w 0x1dfa4f6c4a913d7 0x1b343c189ef89be 0x242e17b890a93e3 0x227e3668783113d) (w 0x27ce29684df139d 0x1af24fac137025d 0x143c4f949f78f36 0x131e26f84c693f3)))))))) (q (q (q (q (q (q (q (w 0x104a4fdc49f13e1 0x125a4fec40f0026 0xe8c24a49ff82b2 0x256c19987d29403) (w 0xe8418e877e9407 0x137c4b383bd009a 0x1dfc4fc86c28eff 0x127c3c183150da6)) (q (w 0x1dfe36685630aa6 0x1dfe3bf850113d5 0x27c24fcc153092d 0x184c18e8619094e) (w 0xc340268603073e 0xebc1d883ad0c72 0x1b2435486c10746 0x28161d185368d53))) (q (q (w 0x1dfa503c2950b19 0x4c141477f93da 0x14ea504c01513db 0x4413f4a0b874e) (w 0x1aea507c27d141b 0x284643682f7047e 0x1dfc509c5170635 0x38c225477f8d96)) (q (w 0x1b0c5028966942b 0x1e0c36984df139e 0xffa502c6cd0a1e 0x1aa429b4a17863e) (w 0x1b4c26f89cf0d86 0x143c278853f0f06 0x1b2c1be831b07ae 0xffa354ca050d9a)))) (q (q (q (w 0xeac29b4a058902 0x286e21283fe9433 0x125a50ec1b10505 0xe9c24a4a1f912e) (w 0x288e00982849443 0xc32512c19509a5 0x1b2c50945ff8bfe 0x28a619a84d0944f)) (q (w 0x12a45144a2b89de 0x6bc3f084da945b 0x11fc3658a2b145a 0x13744f44a2b8952) (w 0x148c1d38537145b 0xcd426d4a2f8d86 0x143c5158a2e9463 0x225c3fd86c5077e))) (q (q (w 0x12a43bf8a270792 0x1efc26d4a278d52 0x225c50247bf89a2 0x1b1c1e686c50ff6) (w 0xc743bf83bf144e 0x1b2c35484a90f7e 0x1dfe3e084da8d53 0x126a513c11b0d19)) (q (w 0x277c3464a2b82b2 0x28be07182b693bf 0x1d2519c0950235 0x1e0c2e04a358032) (w 0x10640568436946f 0x180c1864a39881e 0x28ee1b184588c07 0x28f62ad849f0aa5))))) (q (q (q (q (w 0x15b424f89a30aa5 0x1eaa4d1c6cd09be 0x10dc4d189f1063a 0x28fe36989fd0836) (w 0x2412520c14b05fd 0xecc3ce4a4386c6 0x27c2522c36112ce 0x2914361831f1346)) (q (w 0x1b1436986cd112e 0x28fc3658a4312f2 0x14524bcc6cb0636 0x12409941db83b6) (w 0x18e451fc0b11347 0x4dc0a4815b0d1a 0x291601e83909487 0x38c06b89e30d79))) (q (q (w 0x272e4e5867293c7 0x26a2523c31f0ed9 0xc7c4f849a98b32 0x2846508868c9493) (w 0xaca525c08d07e9 0x8fc3d942b38b32 0x2c0984a4d9016 0x29460728a4f825e)) (q (w 0x294e02b80af0265 0x237a52ac149092d 0x29243664a578146 0x295652a86be94b3) (w 0x271432b829b1361 0x1afc2b68a550d1a 0x195a52ac6cd0f3a 0xfd4339808d1382)))) (q (q (q (w 0x1b0c52a846108ce 0x154c24f889714b2 0x1b1436989790d9a 0x296e1b385069383) (w 0x158c4e049fb93f6 0x278c15949c192f2 0x27144f2868d0d7a 0x296452686c314aa)) (q (w 0x10d435f82c90f3a 0x155c24f822f0b56 0x106c1f583e90aa6 0x25e435486c51382) (w 0xfac4fe42b38da6 0x270618e89f08f3b 0x127c36982b3081e 0x278e4bc85630aa6))) (q (q (w 0x278c20d87ad1371 0x1b2c15986bf09be 0x1b4c2b68979062a 0x54c24d42b38d9a) (w 0x1b0c08083a70ce6 0x116c3eb85ab0d7e 0x225c354846f07ea 0x26e64bc82b30d8e)) (q (w 0x278e43f80eb1015 0x26e64bc85631371 0x1f5c24f8a490d85 0x26e41f583e90aa6) (w 0x1b4c4bc86cd0d8a 0x46a4dcc2b30d8e 0x2c43468a110286 0x27c418e84190126)))))) (q (q (q (q (q (w 0x1eb422d8657019e 0xc5436589fd07d2 0xacc36389b90da6 0x154c24f855712f2) (w 0x27961b28a028567 0xaca508c3e913f9 0xace4bc89b90f3a 0x20dc23f89e50d8d)) (q (w 0xe82159c2b312fa 0x225c3f4479d8a0a 0x27f436987fb13d2 0x1fa62a983eb0ab6) (w 0x1fa24bcc331081d 0x1db23f4c2b30952 0x1b2c3df89b9863a 0x1fa418d83610d86))) (q (q (w 0x12a428383590d96 0xbfa159c6a90566 0xc741c946a98536 0x279614783028fd3) (w 0x14722b4c4bf0ad1 0x12ec276451d897a 0x13ae25d84ea89db 0x2012277c4bb09dd)) (q (w 0x12fc48349239246 0x267e25f899e920f 0xc8a2afc4b70abd 0xc1c1ae4323860a) (w 0x5b60b681c286bb 0x15820e1c4b309cd 0x5bc11b44e7896e 0x8d60b78234846f)))) (q (q (q (w 0xf120c3c16b030d 0xc241e143c58612 0x62e0b5818a8787 0xc820c4c16b0311) (w 0x5c42524321860a 0x128e0b884a2894b 0x23fa0b8c171094d 0x122c4d344a79242)) (q (w 0x248605489e68ac3 0x1fe22aec56b0ab9 0xa6c4ac47f9890a 0x2026436880892b3) (w 0x1e02406c7f31019 0xbdc48647818a42 0x269e17b826c921b 0x126a4f3c4810805))) (q (q (w 0x12444d64a498906 0x2936242811a935b 0x275252ac47f0895 0x108c4e849d58afa) (w 0x29662be85c093a3 0x22e6c5cd0001 0x171c00045cf8b9e 0x171e2ec81728003)) (q (w 0x5ca2ecc5db02e5 0x17f418641738bc2 0xc36300830c8bb7 0x166a2bfc6290afd) (w 0x18ac2cd45e18c62 0x17f631686148b37 0x1792300c62d0c0d 0x18b42f545e58c5a))))) (q (q (q (q (w 0x166e316859a8bd7 0x176a2ecc62f0bb1 0x189c30b45db8c5e 0x631380008c0f) (w 0xc322ffc6270bfd 0x184c2eb430d8c42 0x173630985cc8baf 0x17a2301c6130c05)) (q (w 0x17e42f745e98bf2 0x173e2fc85ce8bdf 0x128a252c30b0949 0xc2c0b844a38616) (w 0x129625884a482e3 0x5c2251c4b10945 0x12e425741718962 0x12c61f2899e895f))) (q (q (w 0x1f322fcc3830a39 0x123c4ec46138ae2 0x185e17987f88c2b 0x26a2310c4831349) (w 0x51c4d646278916 0x18ae24789d48c53 0x2742316c56d1361 0x954047462f8afa)) (q (w 0x1f3618e83988c63 0xa123fcc5270b81 0x16542e0499f801a 0x26a61ad8446934b) (w 0x73a4d8c0ef0585 0x274616382c303c2 0x17d24eac35b089d 0x26420049d98b9a)))) (q (q (q (w 0x297e1af896694bb 0x1562530c0d70c29 0x269a531c55507ca 0x14a44d24a658142) (w 0x29a644a85c094cf 0xe3a535c11d0d19 0x26943674a6d863a 0x3941614a6f912a)) (q (w 0x29ce19a83a094e3 0xa0a522c3ab1489 0x6dc2774a75833e 0x170253cc28314ef) (w 0x60c26c4a7b8ae2 0x29fe14d858a94fb 0x47a540c1411329 0x165c2e04a838142))) (q (q (w 0x2a1e19b8418950b 0xa542c44a898162 0x2a3606c844a9517 0x1702547c50f0a6d) (w 0x1efc3664a918a46 0x2a5604984169527 0x205a4ccc5911331 0xf0450b4a978536)) (q (w 0x2a661df83fe942f 0x100254dc58f0b81 0xc7c5494a9d877e 0xc0a549c6cb063a) (w 0x115c4b34a9f850e 0x2a8e2c985c09543 0xc0a552c0b10265 0x33c22d4aa782aa))))))) (q (q (q (q (q (q (w 0x2aae067845c9553 0x104a556c0cf0c29 0xb3c1804aaf877e 0x15ac2c88a909563) (w 0x2ad600784189567 0x60255bc7b90d19 0xefc4d44ab98d96 0xcdc3df4abb8d9e)) (q (w 0x1b4a55ec6cb0952 0x29c2094ab39566 0x11e423d831a957f 0x2b0e24f85489583) (w 0x292e2b183c91495 0x176c1c786090645 0x103a191c4290926 0x127c2a345db87a6))) (q (q (w 0x2b1605384168c13 0x136a563c29d04fd 0x12a4564c337033e 0x1dde19b87769597) (w 0x195c2e0852d0d9a 0x2aea566c41b0856 0x1aec05684131596 0x2b342b685710d9a)) (q (w 0x106c44b842b0cae 0x288455986d10da6 0x290e52186be9577 0xc8a566c4a90a0d) (w 0x1aec56586cf06b6 0x16d42b685710d9a 0x1b2444b84211522 0x2acc36886d30d82)))) (q (q (q (w 0xc8e55d846308ca 0x9362c6824d0abd 0x2ace2b183c90aa5 0x105a126c24d0b0d) (w 0x15942aa4abb815a 0x126a567c23b1597 0x28e2568c3a71486 0x2b443fd4ad38a96)) (q (w 0x173a191c3231522 0x2b561c9838f0052 0x100c04283c50c1e 0xdf41b4408587fe) (w 0x100e44b849a878b 0x11b62ff861108d9 0x27f22ffc7fb1521 0x184622c83630f5a))) (q (q (w 0xd7256bc3370f55 0xe3e1c9838f0052 0x277a56cc37f00e9 0x2a1a4efc0b10156) (w 0x1b441e68adb816a 0x15c42b586cd0d76 0x17fc3698a910ada 0x76a191c3230d8e)) (q (w 0x137c29b853d06ee 0x1b0436484f103b7 0xf344fe45ff8da6 0x2b7e195840e95bb) (w 0xcac3d18351081d 0x2ac2084ae18566 0x1a3409f849a95c7 0x116c07480eb0ce6))))) (q (q (q (q (w 0x29f43094ae588c2 0x162c2c6854309ba 0x125253ec6bb119a 0xe9c2c986bd15ca) (w 0x248427784d895cf 0x2ba61e88311033e 0x2ba435f85ad14f9 0xefc3f086d10da6)) (q (w 0x1b1444b85ad15ce 0x195a3f0c3230da2 0xe9c35f87e11456 0x15043d747e1912e) (w 0x125454c8ae49457 0x1f84366831f074e 0x1af444b86c50b5a 0x1f8619186d10b26))) (q (q (w 0x136a53ec2570ad1 0x2b9e0cf8ae5865e 0x134c141832f14ed 0x67c0578ae989b6) (w 0x12a444b8ab715d7 0x2334516858c956f 0x1b4c1d386bf156e 0x12a444b83230b5a)) (q (w 0xe9c24d4a2d8fc2 0xb1c16e81ce956f 0x2bbe49584d895db 0x25c413e8013050e) (w 0x2bc62d6823f033e 0x11b422e836d06d1 0x1a340a983dd01d6 0x1ee424d849509c6)))) (q (q (q (w 0x2bc4466858d0b16 0x1b0436486bf074e 0x225c2d686d3071a 0x1b3c2cb86bd0872) (w 0x1f863f08323145a 0x1f84466c4611441 0xd643b647e1912e 0x1f84366831f08b2)) (q (w 0x3a41614a2d8d8a 0x225c4668a2c95e3 0x1f84366831f1532 0x225c36283230b5a) (w 0x154c2ce8a5a8fc3 0x28b6159830f0952 0xc7c1ff843b0929 0xe341d38a2d0d9a))) (q (q (w 0x1b3c2c886d10b5a 0xffa516c6c70b2a 0xc441e74a998b5a 0x164436884a91526) (w 0xefc54c85950d9e 0x225c3f086c7145a 0x1b32549c3230d8a 0xefc54c8a93063e)) (q (w 0x225c3628323145a 0xdec52d47e18fc2 0x1f82516c4a9159a 0x29b42084a9395a2) (w 0xe9c22c83590156 0x29b619b84168823 0xb1454cc2530485 0x16bc5474ad1858e)))))) (q (q (q (q (q (w 0xcb418d4a8f874e 0x2a3c2838363130a 0x29b436684ad09be 0x195c20883c70156) (w 0x1b3c549841b0856 0x1b4c36586d10b1e 0x10463f083230b5e 0x2a3e0588a4d0d19)) (q (w 0xd1c20c809313be 0x33c2cb86cf0566 0x2bce1d38a489527 0x3ac339868d027e) (w 0x106c54986bd01d2 0x10441e68add08b6 0x2b8a208c7e10646 0x106c2158657065a))) (q (q (w 0x4fc4124a939442 0x10ac32b8499026e 0xe9c5498453119a 0x1b2c42284770ce6) (w 0x1f84208846107ee 0xa5431644118da6 0x125423181da904b 0x27cc28789fa919b)) (q (w 0x233420d840f063a 0xc3c19c86cd074e 0x1b0436482b315c2 0x1b4436786c7071a) (w 0xe9c5218a4893e7 0x2ac4e0841693f7 0x180c32b861902e2 0x106c21484270856)))) (q (q (q (w 0x2af418d836d13f6 0xf2436086c90d96 0x1b4c2d787e113e6 0x164436885950d9e) (w 0xdb619184110d8e 0x18662b2823d0aa9 0x296c27485191572 0xc3c254832b0f46)) (q (w 0x195c36589849383 0x1b34466832d0856 0xdb418783391382 0xe3436086c9074e) (w 0x1af43f085af0da6 0x1b3c2c886d10b32 0xc8c20886c70b2a 0xc441a285da8647))) (q (q (w 0xc4419585da8673 0x10461b4845c86db 0x9f23f0c3d11339 0x24406648cd847e) (w 0x27ce16e8ab89383 0xc6a4fdc35b0721 0x293a238c47508e2 0x2c45364a4381ce)) (q (w 0x105a55ec41b1527 0xe9c24c4ae18162 0xe3c30585f295c7 0x182e1968416871f) (w 0xa1414182510489 0x2bc57bc19f15eb 0x105c01b87e895f3 0x2d45364afb826a))))) (q (q (q (q (w 0x2aa6554861495fb 0xe043b84aff877e 0xf4422c477187d2 0x26f61b189bc9603) (w 0x279a581c2430581 0x840654b05812e 0xb841718ab8960f 0x285e2b98a169613)) (q (w 0x2932585c4a913d1 0x2a453a4b0d8126 0x2c461c0831a961f 0xb0a555c4611555) (w 0xb40394b13847e 0x27ce12c89f2962b 0x283a58bc3cf0aa5 0x17f42e34b19847e))) (q (q (w 0xd643e64b1b82e2 0x2c760af81308f9b 0x1f342234b1f80a2 0xcc4268444787fe) (w 0x1444ef81328f9b 0x50c0ab868d0c72 0xf041ff49df826e 0x2c8e1f087d69643)) (q (w 0x277e32b89df092d 0x29ae01b805714d5 0x732592c35f1601 0xccc3d34b2783ca) (w 0xfbc1f287d68f4f 0x29762118a5c9653 0x2c92595c04d0739 0x163c3fc4b25862a)))) (q (q (q (w 0x2cac31c47f98d9e 0x164451b4b2b8762 0x4c00480c8965b 0x29ae0678a6a965f) (w 0x277a598c47108b9 0x1b2c41883610f5a 0x277e20d83230d86 0x111a190c32107fd)) (q (w 0x1e0c4cc44478782 0x2c8e1f48b229667 0xc8c36189df0f4d 0x2cd625885aa93bf) (w 0x10ac20b80ab0cad 0xe8c24a8b378836 0xc8c361833113be 0x1b4c59989df8da6))) (q (q (w 0x1172599c6d10d8e 0x259a59cc36514d6 0x143c44f4b3b86ca 0x12b42838b3b0746) (w 0x1b4c599836513be 0x111a44fc3230d86 0xc8c361856b0b22 0x1b0c5958494888f)) (q (w 0x2a8422e49df8646 0x277a550c3650fae 0x1b4422386c706ca 0x280436283230d86) (w 0x111e369889f112e 0x29a23e0c3310f81 0x227e367858f0ad6 0x1dfa4efc39708b1))))))))) (q (q (q (q (q (q (q (q (w 0xd3c3df477f8662 0x227c369477f8efe 0x1062223c6d1088e 0xc4423e489f877e) (w 0x87410f85d09403 0x2cce1ac839c9657 0xe7a159c3250565 0x2cfe19a8b3d809a)) (q (w 0x105a5a0c0570269 0xdec4a34b438666 0x2d1e53d86ba968b 0x1e8a5a4c04d0c71) (w 0xcc436584a90efe 0xc4419a87be8eff 0x2c5a5a5c4a90d96 0x13c42548b4b0496))) (q (q (w 0xec459f86389697 0xc8c36184950746 0x1afc0a989ca969b 0xec431c89f71397) (w 0xc8c3618497092a 0x27de366856d0f06 0x1af41b28a850d9d 0x18e402689cb073a)) (q (w 0x125c24a83a30762 0x15b43c183230d86 0x2d344fb86c70d9a 0x2abc22549cb8da6) (w 0x2abe1d187a693ef 0xe7a159c2b3081d 0x2d3e1da8b4d8652 0xcc455d4b51809a)))) (q (q (q (w 0x15b42b886cd0d76 0x1b1c3bf8a6e96a7 0x195c5a983310ece 0x1b0c20d88970856) (w 0xd843c84b558646 0x2d44026831b0f23 0xf2455787810d96 0xace19186c30566)) (q (w 0x10ac32b8b530b81 0x1b0c20d88970f03 0x16545aa87830646 0xacc3678add0d8e) (w 0x1b4c44b8b550d9a 0xace22389cb0836 0x111e4bc854b0f99 0x10c24e5c36b1061))) (q (q (w 0x1582557c30f062a 0x94c1204b538142 0x27164e2868c96ab 0x15225abc55b0aad) (w 0x1f545504b59845e 0xc8c36182b308c2 0x2d6e0cf8a309543 0x67c5aec33509b1)) (q (w 0x1b442b586d296bf 0x2d8e1f083d296c3 0x1e9c1cf800b136a 0x1b1424d83a30662) (w 0x1b4459683230d86 0x1b4a596c6c716c2 0x76a5b2c331166e 0x28da0edc4930852))))) (q (q (q (q (w 0x2d84368859116ca 0x2cb419186c30d8e 0xd443df4b2d8d8a 0x18041904b6189a2) (w 0xc8c36086c90be6 0x126a190c3c10aea 0x118c2328321075e 0x1b443638b2d0982)) (q (w 0x15d42c88a370566 0x225c36386d1165a 0xe82190cb2d07ee 0xacc23083651672) (w 0x180619186c30662 0xd7c4198a6b0741 0x1b2c4a283c70636 0x136c3e0834f0662))) (q (q (w 0xcc430084af0f9a 0x180619186c30642 0x180419088971541 0x1b142ba8a688f83) (w 0x1f04367858f0c02 0x2a8419046018da2 0x180436685730ff2 0xe0c18d43218da2)) (q (w 0x27c418e8b368f83 0x10a42ff86cf0942 0x1b4436988970f06 0xf6c24986010d9a) (w 0x932190c2b30642 0x272a126c6030c46 0x26940ed44938faa 0xe0c1be883083b7)))) (q (q (q (w 0x15444018b090b56 0xc3c18a87bf1472 0x118424983310d96 0xacc36384670ce6) (w 0xc8c36183210efe 0x17fe56987be8927 0x272c1a6834f088d 0x124c2b185ff061e)) (q (w 0xc843bf83310d96 0x1b4c5a383230d86 0x1dfc3678595112a 0x1b1c19186c30642) (w 0x111c20d8780888f 0x1dfc36788950b2a 0x1b1c19083230d86 0x2d2c53744478da6))) (q (q (w 0xc8c36184470ff6 0x932223c6c70642 0x76a249c49b075e 0x137c249856d08c6) (w 0x111c36687830ada 0x1b1c23284630da6 0x14fc15986c10d92 0x24c54741db8642)) (q (w 0x289a223c0cf136a 0xc9420c80b10126 0x111c2558ab3086e 0x1f5c1af80cf0f5a) (w 0x2b741e6845908b6 0xc8415984610d96 0x111e19186c303b6 0x124e1cf897f1691)))))) (q (q (q (q (q (w 0x124a2ffc97f0c71 0x1f5419186c3066a 0xc6a249c447112e 0xf2c02689c7169e) (w 0x2d4418d46018d96 0x11642a9835f0ac6 0x2a8425585ff0c02 0xc8415984610d96)) (q (w 0x124c19186c303b6 0x10020edc447112e 0x1eb456242b38782 0x18e40ad86be8643) (w 0x5244e28656888f 0x1b0c0ed86bf02b2 0x76e0ed84470646 0x1132191c7f50b81))) (q (q (w 0x24c136444788ce 0x17fe1d3853c8927 0x1322300c0a50265 0x6d427746c9893e) (w 0xdfc019477f86a2 0x1f561f380908f03 0x12aa3fcc4a90f7d 0x1fee0e5820b033a)) (q (w 0x120409a80b10db9 0x120424b489791fe 0x86410586ba934b 0x211c24d49c5841e) (w 0x1b9a4e3c6dd0902 0x25fc31d49cb8b2a 0x27764ee845c93e3 0x289e3ff83311001)))) (q (q (q (w 0x196402480a30265 0x5240ac863b0d1e 0x7e251bc13702b6 0x28dc4e34a39837a) (w 0x1b6c31d83a90dae 0x271e1fb80570092 0x126a534c9890da9 0x1baa535c3a9146e)) (q (w 0x29ac36b4a6f8536 0x105c36d863b0836 0x2c02b8049001e 0x129e4e386dd094e) (w 0x104c4e3c41b0935 0x72c1634a8f8906 0x2b164e389fc9543 0x3224e3c137138d))) (q (q (w 0x8b40bb81b10faa 0x24106820b03be 0x2b144e38417002a 0x1f562538133026e) (w 0x29ac20d87e9082d 0x5a43ea86bb007e 0x17c25381330dae 0x1bac215849a80bf)) (q (w 0x17c0ae86590fab 0x17e2538133026e 0x14323f4c0110415 0x1ed437549c78952) (w 0x29ae051865902b2 0x1b5a562c3a10db5 0xd6c5624a6b94d6 0xecc1b54ac586b2))))) (q (q (q (q (w 0x2c261cf8ad38742 0x1b7c3738ac5088d 0x39407581cb0cea 0x1b5c3d987ef041a) (w 0x4c53585b30b7e 0x29ae06784a70022 0x129c36b80111389 0x10ac3754a6b94d6)) (q (w 0x196435486ea958b 0xb3c3f7813702c2 0x1b5c0af86750daa 0x18ec2538a6b0266) (w 0x115c1d04b2d81d6 0x1f7259bc95b0666 0x256c199841707c2 0x86447a86ba9673))) (q (q (w 0x2712584c20f1612 0x129c36b8b09002a 0x1b6c1d387d4938b 0x196409b80f1138a) (w 0x1b7c23f815f02c2 0x129c5358133165a 0x2b1432c47d58c76 0x129c535813302c2)) (q (w 0x19d423384970c76 0x4cc09b863b02be 0x29a24e2c4a714d6 0x19d44e286df01d6) (w 0x18ec36b87d502be 0x129c5358133026e 0x120459c86dc8fab 0x29ac3ea89c591a2)))) (q (q (q (w 0x27123eac4a70dc6 0x17a4e2c4a70dc6 0x29b436d86e50a5a 0x1f5425386e31672) (w 0x1f5420d83b1108e 0x271424b8123138a 0x10ac4bf405f8246 0x19d40ae86590dd6)) (q (w 0x27143ea805f08ce 0x884180405f8246 0x1b543f78675059e 0x17c36f80eb01ce) (w 0x108c4d2405f8faa 0x12044bf87d4934b 0x196405886dd0846 0x129c02f81330146))) (q (q (w 0x55436b405f8dae 0x554051865882ab 0x1f5402f81370266 0x120424d405f894e) (w 0xe9c36d41558846 0x4c1d1839f0fab 0x126c253805f026a 0x4dc05186590846)) (q (w 0x2c436e84810262 0x129e253805f026a 0x173a4e2c2190601 0x171a534c0db01be) (w 0x832108c211042a 0x67426d8a6b8a0a 0x37407085cc958b 0x2cb623389f89613))))))) (q (q (q (q (q (q (w 0x1e4a5a3c5731545 0x94c163479386c2 0xa642e84253858a 0x2d2e07482c49693) (w 0x14c4372880f0d75 0x2d3e1a383510a5a 0x27c25a8c14712fd 0x1f7436b8053146e)) (q (w 0x106c37185250d76 0x1b6c1a383110b76 0x3426c49f1969e 0x2d3e2338a54946f) (w 0x2d961f583e10aa5 0x51c2dd841b12fd 0x1aea5b3c4a70d1e 0x2d9c31d80530a4a))) (q (q (w 0x148c36d4b67873e 0x82a5b3cb6716d3 0x1ee436b4b6b8096 0x2dbe0e582c496db) (w 0x2db25b8c4a916c9 0x1a3c5b383a30836 0x147c3734b67894e 0x2dce59086e896db)) (q (w 0x10c25bac0150419 0x106c4f88b7316e2 0x148437283310dba 0x16ec2da8b67063a) (w 0x2dde19a86e496e7 0x1b7c59183330861 0x27c65b389f116e6 0x22f610588bd0419)))) (q (q (q (w 0x27c4373852716ed 0x64426949f196ce 0x2dce253868e96cf 0xe7a4f8c9f116d1) (w 0xde41b54b7780b6 0x2dee1d48a4896f3 0x2df6284837d06cd 0xc4421a4b7f8a1a)) (q (w 0x1b8c0c044338866 0x2e0617685c0886b 0x2dc44f483510635 0x3c20b4b838952) (w 0x81a5c3c133170b 0x341034b898322 0x15d41594b8b8412 0x2e361ad844c8567))) (q (q (w 0x2e3e06b848b0239 0x2e4612486230abd 0x16fc119849312b5 0x1a9c14a84570b6e) (w 0x23ac1af87ad11f6 0x12144448881100a 0xaf4106890e8927 0x8ac1f585ab0886)) (q (w 0x23ac44485bf0fba 0xccc4ad800b09f6 0x3a4338814d128a 0x16ec25084930d22) (w 0x115c22a83590b62 0x1a9c14a88ed1222 0x23ac1af87ad11f6 0x12144448881100a))))) (q (q (q (q (w 0x154c2ad88a888ab 0x130425584550d4a 0x23ec353845711da 0x2014475835f0f5a) (w 0x115624288891102 0x1a84198894515dd 0x1a9c47d829508aa 0x16dc1af84570f5a)) (q (w 0x201447588811112 0x23a222ac41b090a 0x136431b890f09ba 0xe84006804d00b2) (w 0x121447588810662 0x141c40a87c08927 0x110c11544fb931a 0x23fc0a88283050e))) (q (q (w 0x7ec07481850ce2 0x18dc487821b1012 0xdc006804d00b2 0x220c2dd85bf0742) (w 0xf3425684fb1222 0xccc4ad83c70926 0x22044758805090a 0x259c3b8845d1112)) (q (w 0x22044448333082e 0x277a27dc80511d6 0x1162404c4191292 0x201418d83c71422) (w 0x23fa441c8891102 0x1dc422d8455016a 0x20244418397081e 0x222418d83c711d6)))) (q (q (q (w 0xecc1da88051102 0x70427e480991d6 0xccc026839a89fb 0x23a61998b3c9107) (w 0x23a247dc84508b5 0x202647588811012 0x115447f80b51101 0xccc440840f0832)) (q (w 0x2c27d445588b6 0x23fe12b824289f7 0x243e10681bd09fd 0x1162488c29b0885) (w 0x2014475888108aa 0x8ac1d887ba88ab 0x202431b85bb0d4e 0x11bc00587dc8f77))) (q (q (w 0x22244da897908aa 0x23ac3dd86a10662 0x2d8222ac8051102 0xcc444488ed095e) (w 0xf3447587bb0d42 0x1a8424988051102 0xe82249c4550f76 0x1eec350833109f6)) (q (w 0x2b9227dc88111d6 0xd7c257831b0022 0x124c20b84fb11da 0x222422a83cd078e) (w 0x1eec3508331100a 0x105a22ac88111d6 0x121422a44938022 0x13ee28e85aa88ab)))))) (q (q (q (q (q (w 0xe823ddc1c109fd 0x2624115480580b2 0x4dc1058809841e 0x202609b88089103) (w 0x222640488f90411 0x9b2475c28f05fd 0x2d8c20b48ed851e 0x2526058845491f3)) (q (w 0x117c22e83e31621 0x22f2577c34513bf 0x4c008883511ca 0x902472c4550162) (w 0x2c462ac855304ae 0xe7a404c8090411 0x2de641a8b3d96f2 0x20d440ec81d073d))) (q (q (w 0x11525c9c33312b6 0x115402a88e3154a 0x2e5e1e68558972b 0xf342a982570ab1) (w 0x95c120855884af 0x22244674257879a 0x2e544408945079a 0x19ec07586f1019e)) (q (w 0x1c94058813501ce 0x115446b80550902 0x16fc47648898906 0x66444048ed8b6e) (w 0x39c09286f10cf6 0x235c241845501d6 0x2e5644488d1172a 0x23445ca80551021)))) (q (q (q (w 0x120c39284551112 0x66c14148898902 0x2e660578134972b 0x2e6e22a888900b6) (w 0x191411588dd1259 0x225c1cf820b00e2 0x2c400980110146 0x4c409a81371736)) (q (w 0x222422a805b0902 0x156446c873e912f 0x6f40e8817b0482 0x115c25588090dba) (w 0x540ce883506ca 0x215c33e88810332 0x4cc07380cf0902 0x16c44b80eb11ca))) (q (q (w 0x20d2404c4551112 0x2024199895b08ae 0x16c44b80eb11ca 0x2e4a404c4551112) (w 0x5a2440c05b0162 0x220439a48978182 0x11fc44488090e8a 0x4ca404c4550902)) (q (w 0x1fcc22a80b11246 0x23660ac86649113 0x105a472c14f1311 0x248e199895b07c2) (w 0x8bc119828511a1 0x14345938506925b 0x25ec561850c964f 0x16c42db81bd0382))))) (q (q (q (q (w 0x233c24188090d86 0x246c10b822a92f7 0xf34467892d12f6 0x190c20c83bf08ae) (w 0x1bc4024800d001e 0x222422a80eb0252 0x1b0c2408725006e 0x1362467c4831012)) (q (w 0x4bc22a491b86a2 0x136a467c00b119e 0x2104181492d8662 0xd94403873c92f7) (w 0x115402b88ce9587 0x2e4e18e84cc919f 0x2e6e467813308a9 0x16fc07588f310ad))) (q (q (w 0x53422a813108aa 0x2e76467822b1112 0x19f246ec48111b9 0x198c46e8b9d139a) (w 0x233c44484550146 0x2bbc1ce48898902 0x222436e48cf8742 0x2e6c2408455015e)) (q (w 0x222622a8b9b0162 0x2ce246ec21b03ed 0x222422a81231072 0x2bbe10c882c9073) (w 0x20e25cdc21b0c79 0x222422a8123166e 0x2cde26e85389073 0x27922f5c5eb0b8d)))) (q (q (q (w 0xe041de49e58432 0x2e7e2df89e4973b 0x20e422a89490269 0x12ec3e6874e9073) (w 0x20744da49498972 0x1f7240ec331127e 0x132a5d0c3e1080e 0x12842644ba3830a)) (q (w 0x2e9e241872a974b 0xd261a88349082d 0x222409b85bf1561 0x8ac1678aee9563) (w 0x20244be8889026e 0x19ec07584830de2 0x235c09a80e70906 0x2c9a41cc4551072))) (q (q (w 0x120c3304aef895a 0x115405888389753 0x249c14188d09073 0x105c21b84430182) (w 0xc3c115800d001e 0x20244be81370b7e 0x11540938ab5078e 0x49e46b88391112)) (q (w 0x3c19089111751 0x25f409b85bf0456 0x222422a8ba71012 0x49e09388d31072) (w 0x2346006800f09b5 0x7e2469c32b082d 0x28e428548d78432 0x20e402b81269223)))))))) (q (q (q (q (q (q (q (w 0x202441b412788aa 0x16fc5614809824e 0x11dc22e45bb8b76 0x239433e483781ce) (w 0x215c11585bb106e 0x49c3f988e308aa 0x16ee404821b0902 0x16fc11580af12f5)) (q (w 0x202410d8889026e 0x1fcc22a80eb026a 0x4c26d4839824e 0x120441c85ba924f) (w 0x49c471845500ae 0x202410c8ab08b77 0x2e7c05786dc9073 0x20e437980eb026a))) (q (q (w 0x57c11586630cfa 0x16ec322805102c2 0x238c444813708aa 0x120440481270fe6) (w 0x20e60758b988b77 0x8bc47680a30cc5 0x20e436e891d0586 0x4d404981370b7e)) (q (w 0x1204444822b01d6 0x1fcc22a85bb006e 0x8641154839824e 0x39c4c4867c91c7) (w 0x20e442b87f3026e 0x2224404848111c6 0x1fce115812708aa 0x8ac44481371059)))) (q (q (q (w 0x2e644f286dc91db 0xb3c33e815d0cc6 0x215c11587f311da 0x16ec01b88e31072) (w 0x4dc22a85bf0902 0x49e40481271112 0xa0a115c18303ed 0xf8c1e84455815e)) (q (w 0x9d613a8b408b77 0x1fce18d83cb11f5 0x226a404c0991175 0x85c180483980ae) (w 0x22263da874c90af 0x83445dc2bf0509 0x14241be850c91c7 0xfc023863691db))) (q (q (w 0x1a5c01d8642923b 0x21bc0ed491d923a 0x25f61d5853c90df 0x1ece3d9885b0dad) (w 0x100242dc047023d 0x18fa558c0a10afa 0x2972561c693028e 0x148c4e74a5d8afa)) (q (w 0x1f40a48ac2939f 0x8643824b9f826e 0x1c140238692974f 0x16fc2d984469753) (w 0x2eb63aa81809757 0x4ca5d7c6f90301 0x1a3a5d8c0a300aa 0x16cc226482f905e))))) (q (q (q (q (w 0xf0452a4bb38b7e 0xbdc17986d4976b 0x2ee61ad8baa976f 0x2e2a5dbcbb7105d) (w 0x2eee34f8181038a 0x178e3bc82ed0bc5 0x106c21084130d31 0xa745dd887e8ef3)) (q (w 0x178c41e8691053e 0x1de40ad8ab6977b 0x1de602c86970b7e 0x2ade22983e307a5) (w 0x8343bc84b10b56 0x6640548637047e 0x77c0f582230582 0x1a445de86930d4e))) (q (q (w 0x1de643f85e3107a 0xb125dfc69f0301 0x2efc0ef81e70ef2 0x178c14f829d177a) (w 0x6023bcc83d0d22 0x2f063868bbd838a 0x23425e1c5b91281 0x2f0c387820d0c12)) (q (w 0x1c5414385b90b66 0x8fc3898273045e 0xa7414f8bc10582 0x178c41e86ed10fe) (w 0x1272304c77905da 0x118455b8ac30efa 0x7ac11185ab0c7e 0x18242ad820710fe)))) (q (q (q (w 0xb1411f82730302 0x2f0438a870d0582 0x21fc2f1829d053e 0x20f43bc82ed0dda) (w 0x1df638681808c13 0x20f437682dd0c11 0xa7c3bc82ed0efa 0xa12304c5e3053a)) (q (w 0x2e2a3bcc1990152 0x1541054ab783ce 0x2f1602a89129787 0x4ca5e3c0550269) (w 0x2afe55f8bc98182 0x1c245bc8bb90e09 0x57406780eb0cf2 0x1542788bb1026a))) (q (q (w 0x9cc1504bcb8146 0x1eca5e6c1ad04a2 0x12625e7c19f033a 0xea44fd4bd18752) (w 0x1bb24fdc5bf0b7a 0xcd400b4bd38f52 0x2f5e02a87b297ab 0x1c1a5ecc4a909b5)) (q (w 0x134a5edc70f063e 0xa7436b4bdd8952 0x2f7e376877d05de 0x82c0e581c70362) (w 0x137c3644be1841a 0x2f7a5f1c1eb0a12 0xb025efc1cb038e 0x2f341508be584b2)))))) (q (q (q (q (q (w 0x2f7c36b82ef0dda 0x1c3a5f3cbe1035a 0x66c3be871517c6 0x2f7c1048be7053a) (w 0x16e45f08183035a 0x6b41034bdf8b7a 0x1545ef4be18362 0xd642234bdf8c12)) (q (w 0x39438486790a16 0xb7416280cf01d6 0x1bb43be81c90a32 0x1ecc178829d053e) (w 0x16fc2d98bdf0d7e 0x15a42d544478c12 0xdac18a837b17bf 0x2f9e0b089a297c7))) (q (q (w 0xc4382838512cd 0x2f9c11481f11772 0x394384867917c6 0x1c4416280cf01d6) (w 0x1f9c24d4be385ba 0x253c0078137074e 0x2f8c15f8135025e 0x1c5430480a50b7e)) (q (w 0x8fc14e829f0efa 0x1541064be3888e 0x18241398be31782 0x12725f1c29f053a) (w 0x1f9c31f8467026e 0x2f9c38486790266 0x3ac072800d002a 0x2945f182850586)))) (q (q (q (w 0x1df416e87150c12 0x171224ec29d053e 0x2e2c5f3863f0ed2 0x127428781e503d6) (w 0x1df430480a50b7a 0x2e9224ec29d053e 0x1f9e26f85bd0b72 0x1f9c38989310aa9)) (q (w 0x66c38784ab09be 0xa1c2dc82850306 0x182405284470e22 0x1f9e17886bf0e2a) (w 0x1f9c13980551179 0xbc435f8609088e 0x2ed2178c49d0dda 0x6c45e0449d8b66))) (q (q (w 0x2c0a3f3c20d0416 0x6b4150493185ba 0x2f2a3f3c7e7174b 0xf8c1e74bb5802a) (w 0x82c5f3822c9783 0x5dc0bd80a3176a 0x1c443048bd70fce 0xbbc37687b3088e)) (q (w 0x90a178c2f10dae 0x71c45e444784a2 0x146428447e7841a 0xb125e5c1c7176b) (w 0x18225f1c1c51226 0x16fc2014be9978e 0x4dc2df85bd15f6 0x18e402b86c30752))))) (q (q (q (q (w 0x4bc060812f02c2 0x2fa417882eb0c12 0x18240518609026a 0x2f961288be48807) (w 0x18225f4c3bf14a9 0xbc4174840300be 0x2fae0cc820c80bf 0x2fb6304805500be)) (q (w 0x12743628be91569 0x344b886d108ce 0x17c05280cf0b66 0x39433989e30d8e) (w 0xbac20186091016 0x2afa5f7cbed05e2 0xefc50f8abf814a 0x278c36384670b7e))) (q (q (w 0x394339805f02a6 0xbac20186091016 0x287e2338a5505e2 0x1b1c072867317de) (w 0x16cc5f689e31016 0x100c06782f105d6 0x119c24e49e38c12 0x1a043a28755093b)) (q (w 0x2940cc818112e2 0x3ac07282eb1572 0x33c17385df175e 0x33c2d98a1e97db) (w 0x39433980eb0d8e 0x278c5f681c505d6 0x100c02f829d053e 0x1b0a50fc60905e2)))) (q (q (q (w 0x1b3c50f80571772 0x7240e286c70ce6 0x33c17580eb01ca 0xa7414f89e317da) (w 0x1824178840300be 0x2ee60cc8bc2943f 0x2fb40ef8a1f1016 0x100c02f829d053e)) (q (w 0x287e4f1860905e2 0x540068bc90925 0x2f2605282bf050a 0x57455f83cd01e1) (w 0x1de45d88055048a 0x287c5e4880b053a 0xbc4201805f13c6 0x16cc5a7405f8c12))) (q (q (w 0x100e363867305e3 0x1826344842b0ca5 0x278e3a6842b0cc9 0xa1250fc80b17a5) (w 0x287c153819904a2 0x2f0c50f4abf80be 0x2cc55f81b1035a 0x1bb417786d697a7)) (q (w 0x119c22547ef8fde 0x1fae21587ea8897 0x1fba552c04f1549 0x5447c47ef97a6) (w 0x17c1514bd3928a 0x2fbe0cc88e297db 0x154058813517da 0x16fc4eb4bed8fde))))))) (q (q (q (q (q (q (w 0x117c4ae836897e3 0x2fd60588bc697e7 0xba43734bf781d6 0x6641424bf98e22) (w 0x2ff60728bf497f7 0x2ae63be82eb1571 0x2d3e3848b4f0cf1 0x1fbc0d68be5054d)) (q (w 0xf845c24bff80be 0x18fc4ed894e970b 0x276c3614c018b7e 0x106c60082eb0c72) (w 0x16fc02b800f082e 0x4d4024812f026e 0x1fbc05982850576 0x2ad231ccbed0f66))) (q (q (w 0x19e247cc00f11f2 0x19ca4edc70913ae 0x275e2df86c713ae 0x106c4eb82eb13b5) (w 0x19e24ebc5bf0826 0x16fc2d987090896 0x1b1c225867293b7 0x275c1df89db05d6)) (q (w 0x4dc06780eb01ca 0x16fc2d981331022 0x2fb43d980b30fde 0x275e0598b848897) (w 0xf4a4edc0eb0589 0x112c4ed8ab513ae 0x1fbc5ff89710c72 0x112e5f687b30166)))) (q (q (q (w 0x204415f89450509 0x275e0598419001e 0x125a5c2c05f054d 0xcc08884610b7e) (w 0x106c09b8437061e 0x23c5c2817502d2 0xf84142863904a2 0x1240078417001a)) (q (w 0x275c059812f026a 0x1fbc5f687b30896 0xbac201408f80be 0x3ac07285b3169e) (w 0x275c1df808f019e 0x2fb43f787b30896 0x100e18f86da811f 0xb02225c5bd0a79))) (q (q (w 0x1374269463985b2 0x1ecc02a81308fdf 0x2dfa5a7c0e513af 0xba43724b7f8396) (w 0xba421a4b858e1e 0xba433c4bed8efa 0x33c5d94bff8cea 0x1c145d9c46706b6)) (q (w 0x13c4099801316f2 0x129c17480eb0e12 0x440994c018f66 0x2ffc6008bf905aa) (w 0x275c5a787b300aa 0x2d3e0e5850c93af 0x2f024ebc9d70bc5 0x674105445388a6))))) (q (q (q (q (w 0x2daa5fcc8d11783 0x7145df8c01831e 0x300c02582089807 0x63c02582049807) (w 0x2c3f44c05844a 0x5d40bd8bba8fd3 0x2adc1604bbb83d6 0x149429e4c07847e)) (q (w 0xee418783ba9813 0x5d40e88be08773 0x14bc10c89688777 0x2d2e16f8b4a9817) (w 0x1a6a2d8c5b10935 0x2a32606c6a50b22 0x49c4ff4a8d8b32 0x1702608c423181f))) (q (q (w 0x3a422d4c13909a 0x305e1a884ee982b 0xd1c3d14c19836e 0x6dc1414c1b86a2) (w 0x159453c8240983b 0x541b38315162e 0xcbc19b89e90026 0x27aa53cc4a9066a)) (q (w 0x307e18d8b178796 0x1a7c1978a7906c6 0x261c18d4a798952 0x261e254869f06c6) (w 0xec4524c4211491 0x1dc31b869302b6 0x261c1b3837906fe 0x2efc34c89e9036a)))) (q (q (q (w 0xcdc19788d10012 0x29e411e82bf0392 0x1a9c19a86970952 0xc6c1b183ce930f) (w 0x15645318337065e 0x261e254869f130e 0x261c476832f183d 0x23b41b384a90d3e)) (q (w 0x23b619a84a9130e 0xf9c0648a1b0ca9 0x13bc2a981b7077e 0x4c5098b710ac6) (w 0x1a6442589e90012 0x1a7c34d8489066e 0xcd434b831d0952 0x261e4768acd0d4e))) (q (q (w 0x6d403b8a190c6d 0xe241c1884f09de 0x23440048b170636 0x1a5c34f89e909ba) (w 0x23b4566850f066a 0xcbe19789870952 0x155411e819d0399 0x23b618784ee8713)) (q (w 0x67c347884d1515 0x32432a49878d4e 0x13740038b61130e 0x44130855b0f46) (w 0x5ec1c4825d0d3e 0xe26254832f09b6 0x234403b88dd0c6d 0x13bc292834f06aa)))))) (q (q (q (q (q (w 0x71c0e4868d10da 0xe245df81df03c6 0x136c0d78183037a 0xe2619787a30952) (w 0x32432a829504d5 0x1a3c26d81830022 0x94412a884d105e 0x1554117823b047a)) (q (w 0x2d845df83550aca 0x1a7c28c86a709de 0xcbc3d184db035e 0xcbe25483890a12) (w 0x196a1c4c3650739 0x13ba346c701084a 0x129c5db482f869e 0x5a177c2ef0552))) (q (q (w 0x213602a80af0332 0x21b621084230cdd 0x21b43a0842b0cc5 0x261e2338a8c91bb) (w 0x9f2509c4230cd9 0x341414a19848a 0x2ac0654a1b8266 0xcbc3524a79803a)) (q (w 0x15b42b586a11517 0x6d40d7820a951b 0x28ce09c8a32959b 0x2c5e36e82e90e0d) (w 0x2dc60a4815b0c6d 0x11c4c883b30db5 0x22c06649918d76 0x307e02386da976f)))) (q (q (q (w 0x201a610c52b0b81 0x7ac2fc48078a56 0x20a641485e28bf3 0x2e42561cb711585) (w 0x123c5584b718a86 0xace24382b29563 0x2fea5c8c0a317cd 0x10b45254be7816a)) (q (w 0xce61a683389497 0x285a245c48b0fed 0x15d459047f78912 0x123e2478a82942f) (w 0x25f2242c4851701 0x165c27e497d8a46 0x264e2d9899289fb 0x2c12317c4810c5d))) (q (q (w 0x4545cf4a838846 0x279617489e4960b 0x2ad2590c2eb11ad 0x6bc60e4ab58016) (w 0x29162488a449703 0x7e25cfc487089d 0x12341ff4c1d85d6 0x309617584429847)) (q (w 0x178a613c47f092d 0x11e45254bd797ae 0x12062408a5c9497 0x285a179c2f30915) (w 0xbdc2474487890e 0x123e2418ae28917 0x2cb227ec52b09f9 0x14945904a1788fe))))) (q (q (q (q (w 0x26ae29489aa94bb 0x299a241c4831521 0x148c5224a678912 0x2a460ac86a8948b) (w 0x2a5a571c05b16f1 0x15d454d4a978ada 0x2cb60f2851c9537 0x27ba5bcc19915e9)) (q (w 0xd9446749ef8a42 0x18d41d4867a9853 0x30b624387089857 0x287a617c1990415) (w 0xbbc154883d1772 0x2ee625e8a5a943f 0x2e7a618c31f1845 0x19e2619c39d06b2))) (q (q (w 0x2b942774c35829a 0x2c1414c3789a6 0x30ee2dc88169873 0x27862df85b913c1) (w 0x4ba61ec5510959 0x7342844c3f814a 0x287c107844a9883 0x1ea617387a88897)) (q (w 0xbbc621c19908a9 0x2afa622c7a9107a 0x20f417782a9015e 0xb9c31f8225188a) (w 0x2afe1d887a9143e 0x22e25cfc3c1173d 0x21cc3504c4580b2 0x1d92623c31d063e)))) (q (q (q (w 0x1c52624c75d09be 0x112a625c70f12e6 0x2bc13d444b957e 0x1d640c04c4d8332) (w 0x31462568508989f 0x1c3a629c2e70e29 0xb9c2de8b9512e6 0x1ea450f820f05de)) (q (w 0x1c3a4b9cc53157e 0x94426f82850336 0x17c0d882a70896 0x287c17782e712e6) (w 0x20f40578c530f52 0x24ac43942e785de 0x112e047827e85df 0x9fa3d4c3e50825))) (w 0x137426b483d815a 0x25ce25c818089af 0x152250fc2390301 0xabf8942))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652362),(47,12416393279),(66,10779845867531586967069407935416130267112863711266),(71,118209916428351),(147,95),(170,47834124779545),(182,10994736881380184383498),(184,194621209395299),(185,14905419600110310195234),(195,1324087980348211239),(196,1324114368627277863),(197,1324114369164148775),(225,13282196222757367775272),(237,95663820357678),(246,129206173802669),(264,117269494144196338226946082),(276,11879694480),(277,6161707950666083065898),(282,11289920813158069854226),(283,11289920815357093109778),(293,134706483552362),(294,20106967042861848192901968291642802242),(297,102816485294234),(299,8966135553749580988598),(314,7637785313064145641626),(337,12416630936),(338,4464643554371254550553),(345,517963990832963606),(362,1058448728514674830),(371,516155),(375,571988146730213138588402122808),(376,409872650295549978),(377,409860003831472142),(390,14794739153262386675778),(400,8412683683694915084441),(401,8486466111304243068990),(407,1094503917570736158),(412,1089990971021205705),(420,128107534688406),(430,12175328519691929477130),(438,8929264583050610270409),(452,1058466322915647630),(455,1226685282260015467361762109561884892551757890),(476,14027440272),(477,1053944579802652841),(481,12470512451469814947858),(482,130307833053387),(504,121508115734677),(513,7600878270131204579382),(520,8634067138824441004186),(537,14564376728),(538,819754099772031030),(545,292768064398024736),(547,133053323591859),(549,7932924208294122405951),(553,121510397894811),(554,101167352037535),(566,247616118703174372530829410332),(568,1026942225773822109),(576,47834259185689),(577,67078128787518),(578,549504033107746847),(579,517963990832963654),(581,391843406298734606),(583,6174662688),(585,118761685827751),(590,4243161012352271491098),(593,194620672491619),(594,194621209362531),(595,12215115830),(597,15705358563),(598,16242229475),(599,16242262243),(600,16443400371),(611,4464643551073793753158),(618,1044962122311262374),(619,1040455772025438313),(627,1675405039931916340),(629,15638249672),(630,15638249640),(631,15638003880),(637,9003065071243036688556),(638,486447590205251631),(650,269902968788159846498022473772),(654,130307833036972),(686,544998782736703544),(687,1675403390463148084),(688,409860003831472150),(692,134706416484532),(703,123314861355260900778098742),(717,14352120894779474788410),(728,67625871343648),(733,133055739773139),(737,1751936541212688394),(738,60480387678225),(739,14315123789751604543522),(740,1058448729051619470),(741,2312442300355490579888528234397714),(742,1823994135250616330),(743,1842008533760098314),(744,15089887040847405711394),(747,3318037),(748,14499591230488700059682),(749,8929206035155875692742),(750,269902968788123804504984715298),(751,963869287847886934),(752,14610375311811408511034),(753,12215107647),(754,3186983),(756,3350823),(757,11031603344631304355874),(759,3350827),(760,3186995),(761,14315123807345938333762),(763,101167352111254),(764,130307833077937),(765,117660227395642),(766,3187043),(767,60480119496752),(768,824246703410585742),(769,14942313105852063088706),(770,15052993570294320398402),(771,3252579),(772,85772108242972),(773,118761685852310),(776,71032804608569404544401561),(777,544971292731129894),(778,391843406298734618),(779,409863304178294798),(780,133605830910133),(783,33249260347934903160397866),(784,5302206478),(787,414381198463688735),(788,355818457503318033),(789,396364600662482975),(790,66527366152217),(791,47833453879321),(792,116560246276245),(796,102816485359786),(838,837753099548024890),(852,4464404833902377828377),(868,8375353294700285845542),(947,1094495120471548102),(948,11678122033),(949,495439944778072134),(950,5302206534),(951,15436726383),(952,125359158403281),(953,545000433883209784),(954,113813011112078),(955,127008090284185),(956,100617260753049),(957,118761685925959),(958,98967590600768),(959,15638143153),(960,111611974123661),(961,15436464239),(962,33247747651866065744683025),(963,2398355983548618637329),(964,35667370426252419142180911),(965,8670739917045080899614),(966,126454038577241),(967,8043618172537527607318),(968,1058459725644046478),(969,1058459725644292241),(970,103366643826715),(971,292768064397901841),(972,126453501706321),(973,4353927049037618855995),(974,8670992145571644792974),(975,119311240405144),(976,3468280637427441385486),(977,1094503917638443206),(978,118761685827727),(979,118761685909711),(980,1103500670391722134),(981,118211594469529),(982,1026940026482163865),(983,66528238952536),(984,86871082934302),(985,12215238719),(986,4464404833901572522009),(987,4464643554371321733175),(988,48383880863775),(989,36876296263881447094837295),(990,932355637073027214),(991,1040456873416392902),(992,1067478470241165512),(993,1040455772629704902),(994,66528238952535),(995,549504032638222398),(996,1103515514000031955),(997,6161744005855139651682),(998,1044962122311327951),(999,101167352111257),(1000,1094495670428688586),(1001,113813011087511),(1002,113261912137782),(1003,1058466873409683663),(1004,134698295418968),(1005,1026940026280878283),(1006,8412692695292820635790),(1007,1026937277300465809),(1008,599233709292125307270466224332),(1009,101167352135703),(1010,74055672631994579234283722),(1011,837765749569536142),(1012,11812593815),(1013,66526761918481),(1014,119859250684011),(1015,127008760971369),(1016,126458199482487),(1017,8966144560948097646746),(1018,15436791927),(1019,4243215057748501389391),(1020,8966176092744169619654),(1021,8375664079363223412878),(1022,12214788183),(1023,14362787959),(1024,15436529783),(1025,1040440377856114857),(1026,113813011087535),(1027,3947882487389555646478),(1028,36574359866791184122036249),(1029,102266258858047),(1030,8043744274978979127376),(1031,127558852591791),(1032,968374535870169230),(1033,4058576464279895359526),(1034,118211527385238),(1035,545000433010802744),(1036,66527366414392),(1037,102266998014131),(1038,8523422700980246069390),(1039,1044962122311065775),(1040,103914385440826),(1041,968361891486441614),(1042,66527366144025),(1043,932341340871843994),(1044,100065155334207),(1045,55314591967526261657600136),(1046,292766965087731744),(1047,15638077608),(1048,1040449725382910154),(1049,120410416455834),(1050,932356186829086879),(1051,120410080534685),(1052,127007553347743),(1053,113261912449102),(1054,968375087236792473),(1055,117659958960192),(1056,117659958689849),(1057,1040432131183337622),(1058,125359158419656),(1059,117659958714422),(1060,932341891634380959),(1061,117658348347422),(1062,891813343278653576),(1063,113260301770782),(1064,133606032556210),(1065,16309330098),(1066,986391133402873998),(1067,2398355985747641892881),(1068,1058448728581857446),(1069,28412671625756449282711574),(1070,1062978718233223343),(1071,932341340804694166),(1072,16241320000),(1073,12214788160),(1074,133055269232704),(1075,1094504467595583658),(1076,968388282987126926),(1077,128657491705979),(1078,10201276503),(1079,927837191353647150),(1080,128653464559646),(1081,1044962120432017583),(1082,1040432130981970062),(1083,8929260079443331440723),(1084,8486340029205837258813),(1085,8929061886975671803965),(1086,113261375512640),(1087,11678236735),(1088,1026938926433427615),(1089,968388282987135121),(1090,8929278060856559296542),(1091,116560246309013),(1092,65889777875698621601808409),(1093,16309330130),(1094,4058499894839288782862),(1095,133055269232743),(1096,8486340030308973068315),(1097,977394931881607310),(1098,15704899695),(1099,977382834770772112),(1100,14295900304),(1101,127007553347726),(1102,36876480528639309231087642),(1103,118210788769875),(1104,716158662750707862),(1105,968361341596418201),(1106,12416630957),(1107,8486484158686758821927),(1108,66528238559257),(1109,103366643761203),(1110,118211393175694),(1111,65289669010057027776749704),(1112,113812742193233),(1113,102816753819802),(1114,6899798441129872670736),(1115,33247858395380902785064974),(1116,114363102060686),(1117,6899906536318566621334),(1118,1053944579131490446),(1119,797172872333721632),(1120,851216067862134816),(1121,797172872333688864),(1122,52896629566719383340253216),(1123,83567246254135),(1124,36876480744837932821069866),(1125,837765196256469035),(1126,1094477526137757862),(1127,8412701699742960402574),(1128,15503999119),(1129,1040450275608436886),(1130,990912328639144095),(1131,4058576464279895359502),(1132,981868287690809377),(1133,33249260347934903093248014),(1134,14362542169),(1135,113810192195734),(1136,1058466322848465038),(1137,56524034363536096271450254),(1138,292766414593564689),(1139,4464404833902042415136),(1140,118211460325521),(1141,2398355985748178763801),(1142,15638044840),(1143,96216797241383),(1144,109413219557518),(1145,2398355985198490058781),(1146,1058448728581857422),(1147,495455338007896111),(1148,1089990971020722319),(1149,1026941125658214554),(1150,711635265403674654),(1151,134706416238771),(1152,36876591447815424003498039),(1153,130299510521904),(1154,1026941125658230984),(1155,134706416525492),(1156,33249260347934903160397838),(1157,4353683833214512390169),(1158,4464643520833666670617),(1159,433329189410821919893816623178),(1160,584378730387581885042152300558),(1161,103915594293390),(1162,96218677321870),(1163,134706416500947),(1164,7711671378445182664856),(1165,1040450824424702118),(1166,927828394320977935),(1167,7637677213477405655183),(1168,12282306713),(1169,118211795869846),(1170,36574359970396518425747503),(1171,127008760971415),(1172,1058466323049865370),(1173,1049405241550372920),(1174,1040455773166624934),(1175,4464643547774184783897),(1176,8929066404873380405418),(1177,113813011087519),(1178,783705507382526032),(1179,35188197744665),(1180,113810661957786),(1181,972895730905194646),(1182,8080624275417260540046),(1183,1040449725315760270),(1184,545000433883340856),(1185,118211594215574),(1186,14430126247),(1187,1026942225639637192),(1188,125908511481958),(1189,936862535503962271),(1190,114363102478503),(1191,87420771614784),(1192,118761685573782),(1193,113813010833550),(1194,118211594494102),(1195,99517681959056),(1196,747680009636225049),(1197,118211594543254),(1198,120410617782426),(1199,1017922378577788992),(1200,569489294552019764384471973930),(1201,101716906582168),(1202,1026942225236984008),(1203,13960339658),(1204,544996035299958832),(1205,97314161885264),(1206,1103448437078818872),(1207,73449991975806942420074552),(1208,1094477526070509718),(1209,124806650757288),(1210,4058562945234071855118),(1211,1094477526070542490),(1212,1040450275608510671),(1213,64684246351570797366476832),(1214,57179906637841),(1215,51682952347665),(1216,1094495120471548054),(1217,129207314784410),(1218,1026938926232289433),(1219,423388398255300637),(1220,292766414593589277),(1221,553978492321464352),(1222,1058466322915647686),(1223,6715263390866586460175),(1224,63173938059685388611739663),(1225,553960348433203222),(1226,3210012709596625584153),(1227,1094498968359362743),(1228,4464630040274307604542),(1229,127007620407462),(1230,8634067138824709456076),(1231,100617260548239),(1232,986391685037965471),(1233,87971601760401),(1234,50583373611033),(1235,4353683833214512390166),(1236,36876185524866912287866959),(1237,4501487493027436552234),(1238,2914864804417272758289),(1239,545000433077649433),(1240,8043627195683594027164),(1241,68916704768358342830153928),(1242,1040449725517127830),(1243,4464643547774251966489),(1244,13355311178),(1245,4501550550020094935102),(1246,129207784661197),(1247,129207784562893),(1248,534854176828936409132123234440),(1249,716156463458951310),(1250,292768064666460192),(1251,1094503917571096746),(1252,1099011914909311159),(1253,1053942376617959478),(1254,986376289995956366),(1255,7248609359),(1256,1053945129088696474),(1257,28412671625748202878320657),(1258,36876185524866361928048666),(1259,102816552321087),(1260,1382641371768307722),(1261,986391685037899935),(1262,8080583716078216740896),(1263,8412701700842472407194),(1264,3800425643785434161174),(1265,119856968712281),(1266,292764215503224857),(1267,531473140380385302),(1268,15571149026),(1269,133605831123154),(1270,109413756493990),(1271,66527366496326),(1272,119309226336310),(1273,6973711534709032681518),(1274,87421510402081),(1275,534855082268661278025188073498),(1276,423388948413816861),(1277,3948013102774872055822),(1278,14497276114),(1279,423388948413816857),(1280,995415378108162204),(1281,118211594543306),(1282,531473140380483654),(1283,4464643547774251884569),(1284,13356171447),(1285,60480387932208),(1286,101167352135847),(1287,12349530290),(1288,121510465020114),(1289,1089954680358510679),(1290,36875705900513246224801823),(1291,50033685176349),(1292,8929061902373466046630),(1293,828762947488833686),(1294,824256049930616982),(1295,8412557571359201657000),(1296,51683221241935),(1297,109413689344166),(1298,1044962122311065769),(1299,113812809629815),(1300,127558852821199),(1301,4538444040916293058643),(1302,73450951463264434129682638),(1303,36875595084923220812709919),(1304,127008761307302),(1305,28412044404923949471973401),(1306,7674566194725924225164),(1307,127558852591759),(1308,6309281903255759478798),(1309,1058466873409683661),(1310,133604756594787),(1311,118208238706833),(1312,2398355985748245848089),(1313,120407261962397),(1314,43435675607057),(1315,56630687948874),(1316,544983389036994592),(1317,1094492921246490777),(1318,279240771163602966),(1319,10738720922),(1320,102815075917981),(1321,113811735707807),(1322,549489738181656602),(1323,113810192195737),(1324,4501501001627026833463),(1325,8707921672962785788108),(1326,35737282363406),(1327,120410483581133),(1328,3357699264821437128733),(1329,133605831123122),(1330,4353823445353052389407),(1331,531483586009358398),(1332,15089733922307694649371),(1333,8670992143371077992590),(1334,127008090284182),(1335,819690870134980633),(1336,846779546229530781),(1337,127007486197902),(1338,127005942538390),(1339,15638003897),(1340,7969961814928823419033),(1341,4501550550019490693175),(1342,134706416484531),(1343,4464643554371321733145),(1344,3210026236888182112281),(1345,531472589483401241),(1346,4353927056184645763131),(1347,127008023134358),(1348,127008023134367),(1349,1058472916629209118),(1350,1058432781971808286),(1351,7933045790085596438560),(1352,544971293200973849),(1353,127008090284191),(1354,118761685827607),(1355,544992185666773017),(1356,133053592027315),(1357,4243246591742388658238),(1358,7785057475544413298710),(1359,833201669352587296),(1360,1058448728716075162),(1361,4353949575832050057275),(1362,968370137890807953),(1363,2398355983548685688849),(1364,66499000698512643587309599),(1365,120410079993883),(1366,698105774689484831),(1367,14564376781),(1368,396364601467789343),(1369,133605831139541),(1370,14430126223),(1371,103915594293418),(1372,810743601982406719),(1373,972895730301067417),(1374,127008022716505),(1375,36876591447820373215297586),(1376,125359158263965),(1377,10604380193),(1378,8671010157771131052174),(1379,824258249557745814),(1380,127008761372855),(1381,133605830860978),(1382,128104850071694),(1383,133605830877365),(1384,1089973926376063130),(1385,70730204169238078947467406),(1386,8295777903114884582873340615868434),(1387,127008023134361),(1388,62871706699349633019265160),(1389,127008023134391),(1390,133605361385687),(1391,1040450275608510665),(1392,118761685827743),(1393,8634058125027579388063),(1394,127008761258150),(1395,127008761258167),(1396,1040455771018805398),(1397,127008761110687),(1398,8633927509641927180442),(1399,8929282604045249757358),(1400,986391685037965469),(1401,5906227232),(1402,1089973376687325334),(1403,1089998115900416150),(1404,1089998115900416159),(1405,4381532836666137127547448691654735),(1406,127008090284215),(1407,66499000144567690397483039),(1408,8929215044004330766538),(1409,8929070911221921120426),(1410,7674638245172531699743),(1411,65288783422205408773849233),(1412,14942272563556993196059),(1413,133606435258599),(1414,680077630741143578),(1415,127005942538393),(1416,1094498968359354550),(1417,1094478076094898330),(1418,53199119357155448965939336),(1419,117659958689855),(1420,133603213639863),(1421,282282369181081190045405478946),(1422,716158662750642318),(1423,932332544577454225),(1424,495431696293117966),(1425,1058466323519676623),(1426,8929215044004330725581),(1427,1058470170803519662),(1428,1103511116020621519),(1429,15089887047994768236578),(1430,130307833036971),(1431,972886933268275348),(1432,8412701696994047139994),(1433,114363101986891),(1434,1062970472500002995),(1435,128100487495728),(1436,1026938926433222798),(1437,129207314809039),(1438,8634058125027915120782),(1439,127007553347729),(1440,113810125045910),(1441,118761685901462),(1442,1026942225639629000),(1443,4243246589543365197883),(1444,1012671525831125987457279295522),(1445,120409073991837),(1446,114363102470286),(1447,1058470170803527855),(1448,51682952339473),(1449,3357699267022003896351),(1450,103916332564659),(1451,133604757094517),(1452,6604483882421463040082),(1453,127008761307319),(1454,127558852665510),(1455,127558852665527),(1456,1040456873416532166),(1457,133055538471123),(1458,133605831155925),(1459,1044962122311000233),(1460,113261912383542),(1461,96768768655505),(1462,128655075172406),(1463,1058449279075868826),(1464,1819521877275213875),(1465,12214255646),(1466,109413152407694),(1467,936862535235526815),(1468,1089973376687399062),(1469,48383813484561),(1470,8670987648019868508330),(1471,8670987648019868377263),(1472,128105386942614),(1473,8966176092744169758924),(1474,126456051843135),(1475,972895727750733974),(1476,1040428282691272873),(1477,11812593834),(1478,36876185524866912287842330),(1479,3357586662186302021646),(1480,10671562897),(1481,7342335626572483805222),(1482,1040432681274695830),(1483,1094498968963571890),(1484,100615985512590),(1485,837748699420827695),(1486,121510062260368),(1487,4501523517975896342554),(1488,8412692696942356586638),(1489,35667370430758767548620847),(1490,101717040857255),(1491,113254932553775),(1492,927828388952268815),(1493,409868252249038874),(1494,1089970077414260850),(1495,837768498281513018),(1496,96218006151321),(1497,5718972598043170824221),(1498,129207784284330),(1499,65288783476248604570755208),(1500,8671001163217602461900),(1501,8744598960287524306974),(1502,8412557569709665771688),(1503,810742502202261534),(1504,127005405601934),(1505,96768768655519),(1506,103915594293407),(1507,96217939001494),(1508,532370741000900062143799582873),(1509,129207784300717),(1510,12416606375),(1511,15503515711),(1512,423388947809566737),(1513,1089990971020861590),(1514,8523328098446211137672),(1515,12214984767),(1516,1094503917571063974),(1517,1035945567341568064),(1518,1094503917638443174),(1519,8929287102147990094004),(1520,101716571013289),(1521,842269349196808334),(1522,102816753819818),(1523,118209782366383),(1524,950326597759229978),(1525,100617059385486),(1526,819754099772031039),(1527,6899906538516851638414),(1528,409875948830457885),(1529,1053962723422486682),(1530,118209245339802),(1531,986406528444915871),(1532,127008761053359),(1533,100617260753046),(1534,968376735967207581),(1535,100066027626524),(1536,96768768680081),(1537,56523923687580201645121566),(1538,96218677321873),(1539,8965959893570219778218),(1540,57179973746735),(1541,544994935452475439),(1542,1089990967195295774),(1543,50583440990233),(1544,50583373881369),(1545,55011954513092553654911006),(1546,990912328639144093),(1547,15638143144),(1548,15638143161),(1549,1094503917571219657),(1550,4058576456583313965070),(1551,7600878243190485016591),(1552,4501537037571341140015),(1553,4353827965996922167366),(1554,35737886384160),(1555,50583642505248),(1556,8670996655768945770638),(1557,927827294809628700),(1558,8043298378478862778432),(1559,100617126535310),(1560,4353895520541424107599),(1561,515045623493308057539496787994),(1562,85766202204185),(1563,127008760987814),(1564,101167352037519),(1565,544992185666756664),(1566,126459072635059),(1567,824246703410593945),(1568,8707921672960638042284),(1569,101167352111263),(1570,114363102257303),(1571,574459493041735859211462041630),(1572,133056342933609),(1573,1035888392803975216),(1574,828762948696924319),(1575,98967590600824),(1576,1090000867968204970)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb12629c0590415 0x16e42024c5581de 0x1645394c578b7e 0x31660e58b8a94e7) (w 0x173a62dc3cd0aa5 0x117262ec0d301a2 0x54c24c4c5f81d2 0x318e43a84ac98c3)) (q (w 0xb1c16282db143d 0x319e025820c98cb 0x283a634c23f0581 0x28344664c6b943e) (w 0x64c50f827e941b 0x2c43a4c6d8022 0x301c2568c6f972a 0x1a440e58bbb0a12))) (q (q (w 0x3c26c4bbb85ce 0x31c602c820c980f 0x21fc2f187e912e1 0xa12639c2e70d22) (w 0x71434f8a1f0fd2 0x21fc17386910bc6 0x1a6c1df8bf298eb 0x16e462387f707fe)) (q (w 0x21fc0e585e30b7e 0xffe34b82e70d22 0x8bc007889f0a91 0x1fa40cc8be70416) (w 0x178c43f85b90b66 0x311e1438c3a913f 0x207c3504c778d4e 0x14fc25785e318ee)))) (q (q (q (w 0x21fc17386910396 0xa1c2dc892a98f3 0x9742aa4c7b8d4e 0x6340cd8bbf0956) (w 0x72c2f1823f18e6 0xb9c348887f038a 0x31e663d8c7898e7 0x31e420d8b93082d)) (q (w 0x66c13b86a1110a 0x72c2de85b90306 0x14fc43f82e70d22 0x221444f4b938bc6) (w 0x12bc10588d10d42 0xb9c34881cb1726 0xffa44fc53f10fe 0x1643f48285057e))) (q (q (w 0x1a9c63a8425036e 0x178c10588d10d42 0x14fc257805f0caa 0x21fc17386910396) (w 0x31da1ffc89f0d32 0x66c35086a7084a 0x195443f85e307fe 0xffe44f869900be)) (q (w 0x104c20c8347128d 0x31cc1ff86a4913f 0xb0414281ff07ff 0x2e4e173869110fe) (w 0x31ce12c82dd177d 0x1a4402f8239054d 0x31dc3504c7585ce 0x1a9c21284af09b6))))) (q (q (q (q (w 0x155a63bc05f0caa 0x1a642128c77153a 0x9745f380130d4e 0x72c0498277177e) (w 0x31d41608b93038a 0x16fc2dc887f18e6 0x17c32a82e70d22 0x6b41ff82068b7f)) (q (w 0xffe2df887f0362 0x178a2dfc33709b1 0x3461c43ff87fe 0xe6e194839a953b) (w 0x2e4e1ff8a0f0bc5 0xffc61cca9d1229 0x1a7c16e8a1f0bc6 0xb9c3488b930bc6))) (q (q (w 0x178c1ff8a9c9727 0x2e4e5c9887e98e7 0x1a7c5dd8c39143d 0xb9c34885e307fe) (w 0xffc6374bbb90fe 0x1f2c1064c6f8bc6 0x137c5dd888518e6 0x16e443f8c6f0d42)) (q (w 0x31a416086a70b7a 0xb9c34885e31726 0x9f45668a1e910b 0xffc34f8199153a) (w 0x1a4443f81c50bc6 0x18b25c9c88505ce 0x1a843538bbb8536 0x1f3c32a8b93103e)))) (q (q (q (w 0x12bc34985e307fe 0xb9c348887f0396 0x66c13e4885910a 0x1a4458c88849727) (w 0xffe2f183ff05ce 0x287a442c19f186d 0x31be13f8283032a 0x1a82639c0b50505)) (q (w 0xc7c34b4c758a42 0x21618f808498ef 0x25ca63cc0b31729 0x31ba63dcbe517c2) (w 0x134c26d81b70026 0xb641614c7d832a 0xb9c4eb865a98ff 0x320e3a881809903))) (q (q (w 0x602642c03d05e5 0x61436d4c878e56 0xb9c15a4c898e5a 0x14bc295875a856b) (w 0x76c17386bc9917 0x323e06a867e991b 0x125a648c2e7100d 0xec4464c93824e)) (q (w 0x22762c9889c992b 0x189a647c0e3191d 0x25944fe4c9786b6 0x164c2c786fc92cb) (w 0x28404a86629933 0x6142bd84ca9937 0x8cc2bb826c8997 0x3640718670993b)))))) (q (q (q (q (q (w 0x1a4404b86f281b3 0x25c36e4c9f8cb6 0x60264dcc9b0cb2 0x6144464ca18e9e) (w 0x18f437d86910076 0x1bac0c2875e9947 0x329e09385c0994b 0xf344ae889f08b5)) (q (w 0xd141a687669953 0x1d9e2488394868b 0x32ae14d81411849 0x31a25dac1c91769) (w 0x6144044cad8392 0x186c0b884c8995f 0xa3c0a082fe9963 0x32d663682829967))) (q (q (w 0x2232118c23104e1 0xffa65bc531008e 0xbe41ff4cb985da 0x14c4295872e9977) (w 0x32fe0d88226997b 0x1e403a81b3044d 0x330e11f85569983 0x331618f852d0725)) (q (w 0x11324b1c17b12c5 0xa5c17e444d8b32 0x30da663c5b90596 0x7340fb81750306) (w 0x16e42548867037a 0x126a664c1f30b6a 0x82a665c12711ba 0xdc1794ccd831e)))) (q (q (q (w 0x302e6058706999f 0x310a668cc590de5 0x2ec434c4cd380be 0x2c6a66ac1370292) (w 0x198a58dc593059a 0x191266ac15919aa 0x5240ad86991722 0xc0414d8cd78cc6)) (q (w 0x329a66cc74105fa 0x336e29084c10fea 0xc0c66bc15919ad 0x337e4908c6a99bb) (w 0x338639c85090392 0x1bcc670851919bd 0xa6c14b86631636 0x337414382991082))) (q (q (w 0x1ce439b8cdb19b2 0x1cf43a0849f0d66 0x337616582fe9637 0x5c430d85d1052e) (w 0x335462c86f30b26 0x87410f86c519b6 0x1cdc58d820f0432 0x2c6e39e87410d66)) (q (w 0x1c1a191c4c10645 0x6c46214b1b9636 0x7ac2d282c1143e 0x1b140e58c590a12) (w 0x1c1c58b82eb1972 0x1cf458d82e70de6 0xe7a58dc49f0e72 0x189266dc04d11e2))))) (q (q (q (q (w 0x109c127855f1656 0x93e17f858d0b12 0x49c58d85270645 0x1a64528867c884f) (w 0x162609b814902a6 0x2c644204cdf8606 0x336c3924ce1850e 0x14de29b89cf0746)) (q (w 0x86411086c50c8a 0x109c2798539041e 0x149c3a084df0e0e 0x337c37944279636) (w 0xb0c07583ce99b7 0x265c53185a119c7 0x32e458b89c9047e 0x109c38382e70de6))) (q (q (w 0x127c58d84a10e7e 0x9e013816c884f 0x74e0e980a918dd 0x9e0fb802703f5) (w 0x17440d18c370306 0x33960df81f69637 0x31f2518c19d1461 0x339e0cd8c3702ea)) (q (w 0x7da674c7e91729 0x6dc674418b8316 0x207c0cd8c37036a 0x109c39d849f19d7) (w 0x210466a830299db 0x2caa678cced19df 0x128c30d8cf119ba 0x335421386b30e6e)))) (q (q (q (w 0x2a12595cced1082 0x1bcc0938b2b0a3e 0x62c0df85d09657 0xbf414b82910532) (w 0x1bcc3a086b30e6e 0x2cac36285250432 0x109c251861b0bd2 0x60c15681f6837f)) (q (w 0x17440d18c37194e 0x186c0df82cd0596 0x127c35987370946 0x86437984270e76) (w 0x2a1459586c50a4a 0x1bcc59586c50a4a 0x339c4bd41bf824e 0x109c39d849f0e72))) (q (q (w 0x17bc58d4a858b12 0x2c6e66f81be8bdf 0xa5c33181d30bdd 0x2c6c14388410536) (w 0x127c35987390e6e 0x186c15487410e76 0x1b1429284270946 0x1b120e9c1bf150a)) (q (w 0x74c107821918b2 0x6fa0e9c1bf0e7a 0x1fbc29c41bf950a 0x13cc27c81f70306) (w 0x109c39d849f0b82 0x1b140e9851f024e 0x67426941bf837e 0x109c39d849f09ba))))))) (q (q (q (q (q (q (w 0x49c2e084f30a6e 0x191410781d30a3e 0x6fc10c86c50442 0xb341658b48837f) (w 0x1bcc10c83010886 0x33b436286b30e6e 0x15ac252861b0ffe 0x1d040df8cd7084e)) (q (w 0x74c670830283a7 0x1cfc362821919ae 0x6fc3ff856b19da 0x2b3461b41bf8e82) (w 0xa2c2e841d389a6 0x27b426d428b8526 0x6fe0df87068527 0x134c61b81b70525))) (q (q (w 0x12960ba88848527 0x2c5c1758ce70d89 0x1cec24f87390e0e 0x6fc17386f3084e) (w 0x109e0728b1e837f 0x1cd41b285ff0e49 0x141c0e586f30b32 0x137c290850f0a12)) (q (w 0xc8c3a084df0a72 0x33ac39d8521024e 0x1cfc6708cde89e7 0x1cf42cb858f0de6) (w 0x1484093832309e6 0x33bc3838ceb0e76 0x131439d43238e0e 0xe9c3b682931812)))) (q (q (q (w 0xd940fb87250306 0x142428381bd06b2 0x6542ef44c58a4a 0x1cec279c23b0526) (w 0x14642ce8c0b0aaa 0x1cd439f84c50a1e 0x13e63a085990b26 0x14de4e487c9132d)) (q (w 0x131439a85910e7e 0x131636284f90de6 0x60c0c28c370e75 0x6f40e681f702ea) (w 0x1c1a27cc6c50a12 0x67c14945ef99b2 0x1d04605873b0527 0x131636284c50a1e))) (q (q (w 0x1cec2ffcae50635 0x154c0c181850796 0x167439a873f0c26 0x16642c982ab0a2e) (w 0x1b1439c86f309f2 0x1b744208cdf0e82 0x1c1c2e085ef098a 0x49c19186c50a4a)) (q (w 0x16742798554898b 0x1fd43ff8cc90a32 0x13ce3a0856b0e7e 0x16846568c7d0bbd) (w 0x13cc39c86191392 0x1ffc3fa856b0e7e 0xc8c362873d098a 0x24c4b844c58e82))))) (q (q (q (q (w 0x1a640fb811b0306 0xb0467180cf037a 0x8fc1e585a10586 0x1cfc39a89c9132e) (w 0x165c2c785950de6 0x17940c544f3824e 0x60c61b81a30b8e 0x13f466381f70a26)) (q (w 0x13e62b685250382 0x168416084a5039d 0x13e437989c9047e 0x17043fa856b0e7e) (w 0x1cdc1328cd709e6 0x1b1429281bf0d66 0x12962788741024e 0x1cea279c59719b5))) (q (q (w 0x13cc2e044f9924a 0x1c1c25288410ffe 0x49c19186c50a4a 0x16416a4323898a) (w 0xa1c0548b94894b 0x14141ce44c58606 0xec4322805310ea 0x131466544f38746)) (q (w 0x1cec3928cd509e6 0x131639e85210a46 0xe8c1d3898d0e49 0x131c18e853d09e7) (w 0x1cfc254873b09be 0x6fc2cc85930e6a 0x6d450f82c089fb 0x217443985a50a32)))) (q (q (q (w 0x18841c98359063a 0x81c01b8725074e 0x1ce40cd8875094a 0x2332252c1cb024e) (w 0x132416e818318f6 0x1cec25684df18d2 0x13f437981cb094a 0x131409387410b82)) (q (w 0x1296362873d037e 0xc8c2528cef0d89 0x1341c444a58e0e 0xe9c1d887250c8a) (w 0xa1c58c44c58746 0x13e625484f889fb 0xc0c289c287161d 0x1cd42628ccb0b3b))) (q (q (w 0x1cf439f84ad0b22 0x13cc60444c599ae 0x13ce18e85990e6a 0x23342f7c2871849) (w 0x13240c184f30de6 0x12a439d84df098e 0x1cf40df8cd7098a 0x149409385c10e82)) (q (w 0x1cfc2c98cda898b 0x131436e884109f2 0x149409387410b82 0xc8c38381bf094a) (w 0x12a439f44a58e7a 0x13163a087f50ad6 0x1296191873d094a 0x1bcc263c4fd19bd)))))) (q (q (q (q (q (w 0xc8c27884af0b2e 0x129428f81270b82 0x1bcc2c4897b0e0e 0x1c1c09385c10b2e) (w 0x126a279c4a50a3e 0x1d0466b83030b06 0x14c45e44f98b6e 0x19141d387250336)) (q (w 0xdc59944fd8762 0x1b140e0880709fe 0x1ffc1d3872509fa 0x6fc37984f90746) (w 0x13e62d6851f09e2 0x13cc27c84c70ffd 0x129427884af0956 0x2f02191c3230e0e))) (q (q (w 0x148c39d872500a6 0x884322820f0a42 0x1c1c19182190d8a 0x131e0278130894b) (w 0x179426f81870991 0x14520c3c2970b8e 0x2fe4362437786ee 0xc8c10787070432)) (q (w 0x49c2528b468993 0x61c26f824e89e7 0x61e10f8219043a 0x13cc0c38291049d) (w 0x13240c3c73b09be 0x1d040df86b30e6e 0x8643628cd5094a 0x1cfa127c7070646)))) (q (q (q (w 0x93c0c384a91546 0x1cf40df86b30e6e 0x335409384a50e82 0x1c1c19182190d8a) (w 0x864362820f19a2 0x61e39e87070646 0x1ffc3fa84c519d5 0x864362873d030e)) (q (w 0x2daa0c3c7070646 0x132439d84df0f96 0x864362820f037e 0x1c1c19182210c8a) (w 0x6fe3a081870a3e 0x12ac127c19d16d5 0x1b1410781bf094b 0xc8c11086450432))) (q (q (w 0x6fe0c384f10e0e 0x12943ff8ceb0fe9 0x19140c384f1037e 0x83c10c82210d8a) (w 0xe820c3c7070646 0x13744e741bf958a 0x12961ac86208647 0x30ba262c0591179)) (q (w 0x6644b844c980b2 0x13e602a887489e7 0x2fea27ec00d12e1 0x1b1465c8b17015e) (w 0x14560c3870705d6 0xafc2c1c0551731 0x1c1c17586c51972 0xb9c3798b170a2a))))) (q (q (q (q (w 0x2f846214589830e 0x179602f89628b6f 0x16242db8a1f1886 0xbac65c86c50a2a) (w 0x1bcc39c8707162e 0xbfa0c3c18705ce 0xb9c2e0451585ce 0x16de1b0850a8b13)) (q (w 0xf3a30dc3630a15 0x1e6a359c55914c6 0xf64273473785ce 0x139e173889c87b3) (w 0xe723e4c5970e79 0x14ea3f7c775173a 0x165c2c448078a46 0x22162c9873e9083))) (q (q (w 0x308244ec09b0b85 0x11c0fe497b85ce 0x151c1ec854883fb 0x17442fe86250946) (w 0xa2c65843d98b8e 0x128e02085cc8517 0x151e25485630bfd 0x142a2e8cc9b0d31)) (q (w 0x15822fec1df03d6 0xb9c5a345ff8126 0x27b62b5873e8c4b 0x151a512c1b71449) (w 0x137c60445478a2e 0x2a16230848e94c7 0x3072551c04705e5 0x14843ad4b17807e)))) (q (q (q (w 0xa4417f4b1b8a3e 0x2cce14886749657 0x2d1e2b785750ec9 0x184a4ecc9d9046d) (w 0x85c4734b49845e 0x2e7630a86e896d7 0x21e0b7808713b1 0x31d24ecc0591781)) (q (w 0x46a5e0c871065e 0x32208dc49707fa 0x72c6334c0b8042 0x319e2be8a649843) (w 0x2ea408f4c7d845e 0x122a658c69303b6 0xe9c3214cc9806e 0x15e43724cd18762))) (q (q (w 0x88c1044cd58afa 0x1a3a66cc1c519af 0x2bcc3824c1f983e 0x231c537865899b7) (w 0x231c49b865c94df 0x326c04c8654926f 0xbac32b4cdd87ee 0x6341054cdf8cba)) (q (w 0x185436b4ce1844a 0x16de28b85b699c7 0x1d8245bc1bd116d 0x2422673c5910b2a) (w 0xa4453249098a5e 0xa5c169817294cb 0x86422183010532 0x33be2338c2699db)))))))) (q (q (q (q (q (q (q (w 0xa442214cf18d0a 0x46e08d85c099e7 0xb0267ac88b0ea9 0x163c3984a399472) (w 0x122c36b4cf78e5e 0x8645054cf99752 0x1c9c2ca872e99f7 0x2c5e10b8b1699fb)) (q (w 0x33fe32882910c75 0x1a4a2d8c3a70b61 0x140c1e24cf999f2 0x1c1401f863e878b) (w 0x340e2c787509a03 0xbfa682ca670d45 0x166408d4d0785a2 0xc7c5d1411b81c6))) (q (q (w 0x34261678b2a9747 0x28624c4c9890cf5 0x12cc2c34a19832a 0xa1c14144b7896e) (w 0x19d42b886888b0f 0x1cd405086de9a17 0x30760de8c1c9a1b 0x343e24b84411325)) (q (w 0xbb60a482ed0605 0x339c3a4858f0e95 0x1340cf8bd499cf 0x1b525eac0190152) (w 0x22c0614d1181c6 0x22c170810c9a27 0x232e46587629a2b 0x32da133c267196d)))) (q (q (q (w 0x15ac3984d17994a 0x32b616e8cac9a33 0x20f2583c29f160d 0x299268dc29d0476) (w 0x2ab41614a658ade 0x347e2c786a49a3b 0x34860a9815b0c69 0x27b65a389ed0e81)) (q (w 0x1632691c19f0955 0x4aa692c2910842 0x2efa095c0a30092 0x1a22693c2db05ae) (w 0xa443994b339666 0xa446274d298db6 0x15ec36e4d2b886a 0x123a36eccd50e76))) (q (q (w 0xb845d74d2d88ce 0x15d43ae4d2f85c6 0xc02447c88f0e76 0x15b43504d3185d6) (w 0x54c33d4d338d4e 0x34de1e085489a6b 0xa840654d398466 0x2afe2ba8abe9a77)) (q (w 0x170269ec8210cf1 0x4fc33c4d3f90c6 0x28be0e08a2e9a83 0x1bb26a1c4670cf1) (w 0x77c0c04d458b26 0x1a942bb868e9a8f 0x15dc2b986e49a93 0x2ebc2cb8c829a97))))) (q (q (q (q (w 0x1bfc2cb87609a9b 0x163c39e4d4f9932 0x20042e04d518e7e 0x1bc42cb872e9aa7) (w 0xc7c21089e69aab 0x1d8a6acc0a11aaf 0x1b7a6adc7010382 0x1d8a6aec74d0ae2)) (q (w 0x1a426afc7010b2e 0x1d326b0c6a30b2e 0x1d1a6b1c7630b2a 0x359e3ad8d658b2a) (w 0x35a636a85970dcd 0x35ae37880470d21 0x1a6a6b6c5930d49 0x1cca6b7c6910b32))) (q (q (w 0x1c026b8c6db14f6 0x1cca6b9c6d50ae2 0x26ec3534d758ade 0x166437f4d778d42) (w 0x50c32e4d798b22 0x164c3a54d7b8292 0x19526bccd790dea 0x196a6bec14902b2)) (q (w 0x19b26bfc6650b32 0x1b526c0c6650b22 0x343a6c1c6df0b32 0x343e04b85c10846) (w 0x36160a1813f0ca5 0x361432a814d0ce1 0x19842158732829b 0x347e68f86a29b0b)))) (q (q (q (w 0x6025c6c5951719 0x10ac3804d878e8a 0x362e32481809b13 0x1c4a6c6c4df0e1d) (w 0x362432d4d8f893a 0xe6e1b5839a9b13 0x125c24c83a71b09 0x51c0ab86549b23)) (q (w 0x18dc0a186329b27 0x35d43924d939b26 0x1d342b787349aeb 0x1a242b7867c9b2b) (w 0x1c9c01f86469b2f 0x25d6292864712ea 0x2c9a6ccc0e50589 0x2c4b84d9b86ca))) (q (q (w 0x1bec2cb875a9b3b 0x250e4a182829b3f 0x15446d0cb61082d 0x13044da83311292) (w 0x1bec2b687009b47 0x369e0268b389b4b 0x25c26d4c315086d 0x12ac6d5c0b5033e)) (q (w 0x15ac2b6875c9b5b 0x36c62b987649b5f 0x368619889491b41 0x30da6d9c82f073d) (w 0x13046d04db58022 0x28660bb8a189b43 0x36be6d78db10ebd 0x1cca268c4bb09a1)))))) (q (q (q (q (q (w 0xcc420b4d199a32 0x1f263e486f29b63 0x36de37885990e4d 0x104c20c8347086d) (w 0x36ee19887dc9b73 0x15a254ac32b1529 0x1bd23d4c9070f52 0x86c604490781ae)) (q (w 0x1bca6dec4df0762 0x6d42694dbf910a 0x15b43a74dc1832a 0x37161d886349b87) (w 0x268a6e3c19f08a9 0x2cc09949a3815e 0x15b43b14dc98092 0x37361e68ab49b97))) (q (q (w 0x373e328803f0e65 0x1da2225c0b30895 0x99466e4dd183e6 0x34be16f8d2e99bb) (w 0x331215bc2e7056d 0x11fc4c34cc5891a 0x261e2ca89aa88ff 0xa924d5c2f71465)) (q (w 0xba46594a338ade 0x1e1e17587869967 0x2022692c5711a49 0x165c4bd48098ae2) (w 0xdde25a837692f7 0x33ea2a3c4bf0a8d 0xbac5b54cfb8a62 0x242617a890896d7)))) (q (q (q (w 0x33ca5d1c52d1745 0x164469c4cf385ea 0x28be2ca8a2e9a73 0x239a6e9c53103f1) (w 0x124442d4dd585d2 0x216e2b6858c8923 0x232255fc58f157d 0x12dc12648c98a4e)) (q (w 0x2162468084849b 0x3272246c4a90aa5 0x14844b44c9d85ce 0x12262448b8c92d3) (w 0x34e25c6c5791745 0xb9c5174ba38afa 0x34e617c8490945f 0x23225c7c13f171d))) (q (q (w 0xbac67648c98b1e 0x2162bc808499db 0xf441f183150821 0x77c0e7441197e6) (w 0x37660758a4e9baf 0x2f4a6edca9d1021 0x376c5e9c0b301d6 0x119c31a4ddb8506)) (q (w 0x7940c04ddd8c8e 0x19ac316875a9bbf 0x19142b786509bc3 0x125666884948c8b) (w 0x1a8250dc0b31435 0x33c4c94c7798ee 0x37962c9863c9bc7 0x164c32d4de78c9e))))) (q (q (q (q (w 0x196a6f5c66d1bd3 0x191a6f6c66b0b2e 0x1a926f7c63d0b32 0x22326f8c6990aea) (w 0x16326f9c03b0436 0x1a343794df59892 0x37de29281fa8d1b 0x19aa6fcc3ab1989)) (q (w 0x21626fdc73d084a 0x66c61b4859831a 0x1bce21086f29bfb 0x310a6ffc4210565) (w 0x6bc6da4e01811e 0x1f363e6892d1b42 0xc6a10dc21b0f09 0x14a4396478595be))) (q (q (w 0x1bec2cc874695bf 0x36d629086fa9b43 0x380e2ef8421189d 0x2eb26b6cd6d0d21) (w 0x1bea702cbaf0b26 0x164c3804e078b26 0x1bca705c7651c13 0x22167058421110a)) (q (w 0x37ea379c6f30e01 0x37ee3468d5f0b2e 0x2bf250dc08f1435 0x306426c4e0d8836) (w 0x3846290875e9c1f 0x1a4a709c29b1849 0x18fa70acd7b1afa 0x56432d415782ae)))) (q (q (q (w 0x13c4e14e178dda 0x38662ca87089387 0xc6a605c29f1815 0xb1a70dc3251066) (w 0x16443934c1d983a 0x340c3aa4e1d8e62 0x17042c08c089a07 0x55c32e45818432)) (q (w 0x1084209818682af 0x35043494e1f8836 0x388611782b69a83 0x155a4c4c9890de1) (w 0x14d41814e238792 0x163c38945358936 0x16643844e258e22 0x164c3784e278dda))) (q (q (w 0x350e6a187089c53 0x19c229ac5350b81 0x35066a081530292 0x38ae38281490d2d) (w 0x1a82716c47708b5 0x1c12717c70f0292 0x2756388870913aa 0x442718c1491c4d)) (q (w 0x11dc3444e3384aa 0x38de0ae8c3e9c6b 0x38e638785270e21 0xa9a71dc0e313ed) (w 0x38f6459805f035a 0x32271fc163018d 0xad21a5c3470696 0x2f6c38242b5859e))))))) (q (q (q (q (q (q (w 0x2b7e56f875a97b7 0x3906335858f0cd9 0x390e3ae858f0eb5 0x2b7c293852d0e5d) (w 0x1a8429386a295bf 0x56c0ac86329c8b 0x38c67188d6e8c67 0x348433c81510c7d)) (q (w 0x1a7c0a4870c9c8f 0xd944ef898c9c93 0x2d365a6831a9c97 0x238459383350959) (w 0x8fc4014e4d86ca 0x39460cc84c49c9f 0x2ef2729ce130ca9 0x3956105820d0362))) (q (q (w 0x2bd472bc0eb1021 0x396605a819900aa 0x5d41408c6f0489 0x12ec2778c1902ee) (w 0x248c1e9895a8503 0x388e2b18e229cb7 0x2c0272ec3e70189 0x2d8272fc31506fa)) (q (w 0x289450c44d189a2 0x2d862498ae49433 0x1742730c20f040d 0x29c4e145d199ba) (w 0xc541e5899c99bb 0x399641c84aa9cc7 0xd2733c1371849 0x7a603a807b03d2)))) (q (q (q (w 0x2b82734ca6f0605 0xb244754e6b8666 0x39b61b583a091d7 0x2d02737c2210c79) (w 0xcd44704e718162 0x12e425e85069ce7 0x32c12d80909ceb 0x15c43734e77818a)) (q (w 0x29ee0938a7a9cf3 0x1c0273dc9370dad 0x3c3d24dd59baa 0x51409e86348f4b) (w 0x1a6c68286969cfb 0x28560938a149a0b 0x1cb273fcd331a09 0x2042740c7330ada))) (q (q (w 0x49c69f4e838f4a 0x3a160a487109a7f 0x190a743c1490e11 0x1c22744c70502b6) (w 0x1932745c64702b6 0x3a1c34d4e8d82b6 0x3a3e74286a29d0f 0x19aa46cc8d90e11)) (q (w 0x1d8a748c71102b2 0x2e4431e4e799cf2 0x1bb470b815b1d27 0x3a5e0a4848e9d2b) (w 0x2f425dcc4b91771 0x4dc5274bd1824e 0x1c1429487109d33 0x3a7609385889d37))))) (q (q (q (q (w 0x3a7e382852d0e1d 0x1e12750c57b194d 0x3c474147859116 0x1c542b6870e9d47) (w 0x147c291872e9d4b 0x2e1e07e8b869d4f 0x2e1a754ca151a09 0x2c725c3ce830166)) (q (w 0x49c24c4b1d80aa 0x28d63d28a348933 0x27fe38289ff0cc1 0x4ca4d4c9a90d45) (w 0x3a0e059881101fa 0x1622755c3a70e4d 0x49c756c2a910d6 0x1c9c2b086969d5f))) (q (q (w 0x372e6e5875a9d63 0x49c1548aa31919 0x3ad619689849d67 0x3ade43181531a15) (w 0x3ae609389e3092d 0x12e475dc4bb13d1 0x3afe6968d0a9d7b 0xb9c5498ea31aa5)) (q (w 0x49c75382a910d6 0x3ae646c8eb89d83 0xb9c6538b871001 0x2a4c7608ea710d6) (w 0x2b471d4ec18552 0x1624548883b0cc2 0x1ccc33d8697059e 0x162609382e70e0a)))) (q (q (q (w 0x27da71dc1271b21 0x3afc0938e3b015a 0x3abc06c82a910d6 0xaa443585891d4e) (w 0x1c9a2c4cd411d4e 0x35042c489f7891e 0x372a2c4cec108c2 0x2c4264bcd33192e)) (q (w 0x3abe1df8413015a 0xaa443582e71d51 0x49c7538eac9d53 0x3ac454a8ac09d5b) (w 0x28544d44a958e56 0xefc54a89a9824e 0x11e4154886b0f0a 0x3a0250ac46108f6))) (q (q (w 0x11847568a15192e 0x1e141df89a8942b 0x11e623c847b08c2 0xaa47548eaf1c29) (w 0x34cc0a48ea48f0b 0x38ac23c84ab0f0a 0xaa44358461142a 0x123a23cc5891d82)) (q (w 0x3b0423c87271d0e 0x168c516447988c2 0xcac2ff84168b13 0x49c39b432f865e) (w 0x2acc197831a8e6f 0x28b425484bd070e 0x1e162cc8a54865f 0x12a41c38ab308f9)))))) (q (q (q (q (q (w 0xb3c28a49a9945a 0xb9c3b785c08a2b 0x280250ac1270b32 0x342436f4a01861e) (w 0x28543a687090cfe 0xaa41738ea31002 0x1e1250ac4791352 0xefc50a89f701b2)) (q (w 0x15523c2c46113fa 0x5fc25c84bf0482 0x1f250acb871582 0x32c08488a5197e) (w 0x329c2478db68213 0x16243b78b871002 0x11e415482e708c2 0xcbc4fb48a58f0a))) (q (q (w 0xe9c34b432f88c2 0x1dbc39b89f6952b 0x11e4452832f08c2 0x325e6e1875893ef) (w 0x2b04305c0b50c15 0xcbc4fb8801192e 0xcbe23c8785114a 0x1e1638481530cfd)) (q (w 0x1dbc75188010e6e 0x11e41978d410b12 0x285472448a58552 0x2e1c6a949f79582) (w 0x22942c4876f0b32 0x2856093847905ce 0x1dbc17381491aed 0x3a942e04d09824e)))) (q (q (q (w 0x3424093859905ce 0x16243b78599142a 0x31223cc479065e 0x2a945c388150212) (w 0x3a2c74380a70046 0x22944fb847911b2 0x42619781370552 0x2eda0abc63302ad)) (q (w 0x2932197c2411036 0x34d43824479812a 0x49c75b84968b13 0x22966a084969037) (w 0x27de3828c0f0cc1 0x28563958a670ea1 0x2a963a287ad1d71 0x49c24b84830b11))) (q (q (w 0x49c2c48496970f 0x1c4450b8684976f 0x30fc067844c942f 0x49c1ad8c93026e) (w 0x206c5db8a17114a 0x106c1738461170e 0x4241f48a01086e 0x3a02226c1270b32)) (q (w 0x26a45c3881b9442 0xb9c2308599089a 0x113609381090836 0x113438489f90cfd) (w 0x49c084841b08c2 0x229624189fe889b 0x49c20d8a150f5a 0x49c510883a93f3))))) (q (q (q (q (w 0x21343138d3293ff 0x285e4398dcb06b6 0x118474180490929 0x35f424b4495824e) (w 0x12560938461092a 0x188401b8e831751 0x323424a871106b6 0xd1c4ff89f7142e)) (q (w 0x118421b835106a6 0x49c1f4841b0552 0x325c20384d0892b 0x12543d684b91116) (w 0x424173846113f2 0x12562cc844d08f6 0x125e093841b1149 0x1eb4445c4830e55))) (q (q (w 0x306c40d4497892e 0xfa420d8461086e 0x28b464b481b824e 0x125c40d87ad097a) (w 0xb9c2308599092a 0x2a94226847b0212 0x424230844d08f6 0x11364a889708213)) (q (w 0x7e224ac4fd0265 0x271224bc91d1ba2 0x8f45de481b85d6 0x25463f48a6c914b) (w 0xb0a4e2c1271825 0x2f9a452c2c5114a 0x49c08e49f7847e 0x27e65e8863e823b)))) (q (q (q (w 0x1a424ffc02d039d 0x285e37681491d2a 0x228a510c801194d 0x6f46e948a381ca) (w 0x2e1e19b880e954b 0x2ede19b819d09b5 0xcdc0ce832309b1 0x2ef6067811c8647)) (q (w 0x2e2a226c0b50899 0xdec42e4bd1841e 0xf8c5084387870e 0x1b6c74b868e9423) (w 0xf8c1f78cc2981f 0xfbe0ac848e87c7 0x1e9250bca17091d 0x49c4d54c13886e))) (q (q (w 0x330e508847c9357 0x4243788461142d 0x285650a87448213 0x47250bcb6b0c8d) (w 0x15c450a4d09808e 0x299c3884d358eb2 0x33f46b84d538e12 0x1a126b8c1271d4e)) (q (w 0x299e5428a6702a6 0x17060938d630b81 0x299c33f83a718c1 0x299e6a9812708c2) (w 0x35c45338eb7091d 0x54c3884a6788c2 0x123c3824c618d0a 0x178c23084a705d2))))))))) (q (q (q (q (q (q (q (q (w 0x42453389d7026e 0x354e1d18c0894cf 0x35c6338814f0c6d 0x2a146bbcd291849) (w 0x372e2478d769b87 0x194a5e8cbd10605 0xfbc0a98d211722 0x11846e18d410b12)) (q (w 0x284423e838703b6 0xfbe093810914ce 0x1c3c38a89250dad 0x141c0ed849f07de) (w 0x1dbc23e837b070e 0x200408485a31422 0xfbe0938a671352 0xfbc3d983871985))) (q (q (w 0x36421c3c10914ce 0x34121f7c12708c2 0x1a9a2c4c5710292 0x52434749258292) (w 0x41c03a822c9353 0x229410681df01fa 0x13a41aa87a512a2 0x6745c3899b06a2)) (q (w 0x33cc24787329423 0x34d45608a1103b6 0x168c51682df08c2 0x129c6074a11824e) (w 0xe1c08484611422 0x2b0475a83ee9423 0x11ec5088801142a 0x372c0ed43ef870e)))) (q (q (q (w 0x11841f7836710ba 0x168c1c3810908f6 0x28b42c443ef824e 0x29444d489250b46) (w 0xe1c1f78109026e 0x28460a48e7e8b13 0x2b0450aceb51c29 0x29442c48a111772)) (q (w 0x42423d83ef026e 0xd9c42e43ef870e 0x1c122c4c47b0b46 0x2852508c3ef150a) (w 0x2b04508813714a2 0x42423d83ef0e1a 0x2ff42f143ef870e 0x4241c383ef0f66))) (q (q (w 0x19ac2ca8664870f 0x11ee4e586de87df 0x49c38287a10d2d 0x167c6d689c89397) (w 0x1132508c3870212 0xa7c0c0444d886e 0xc5c2268d1b107a 0xf8c11f8a0108fa)) (q (w 0xe1c0848a11195a 0x34039849687c7 0x21bc4b88cbf000e 0x2d458c81bd10fe) (w 0x1dbc07280fd020e 0x16246d58b1318d2 0x42465683e305be 0x35c2084c3871422))))) (q (q (q (q (w 0x15dc3b243879cfa 0x15ac37543e38ae2 0x1d8a226c3e30dd2 0x47a24bc7330a52) (w 0x49c24d411f824e 0x48609381208937 0x1012224c1270891 0x49c2004405824e)) (q (w 0x113e093844e8803 0xe4a1c8c1270721 0x49c1ca4393824e 0x162609387a0872b) (w 0x29623d0c12712fd 0x49c56a486f824e 0x2666093899892ff 0xe3a508c12715f5))) (q (q (w 0x49c312438f824e 0x76e09381da8c4b 0x2a6a3f5c1270fd5 0x49c4204a15824e) (w 0x28b60938c8c9083 0x46a4bdc12712f5 0x49c658411b824e 0x274e09389d294b3)) (q (w 0x26ea533c1271a1d 0x49c3e349bb824e 0x275609389d48f8f 0x160229ac1270a69) (w 0x49c3cd4581824e 0x277609389dc8f37 0x832093c12716a1 0x2faa13cc2790016)))) (q (q (q (w 0x33c2274a9b8016 0x326c2e8868e95ab 0x2bee65186d48ba3 0x279a5a8c09913cd) (w 0xefc2004bb9863a 0x2ff610581da97d7 0xe42607c31f0809 0x2c47c4c8d86b2)) (q (w 0x326e249892c91f3 0xe4a651c0950b11 0x99c6124cb1863a 0x32c420b42678432) (w 0x341623084989987 0x1622687c2c91035 0x16e41814d1b808e 0x34d61ad83909a43))) (q (q (w 0x76a6b8c0cf1499 0xbfc143820f19d2 0x1622674c3011036 0x4dc1804d91806e) (w 0x289442c84ae9b5b 0xa144b18a1f0362 0x1cc26e1c19b172a 0x2bcc3984dcb935a)) (q (w 0x2d0e05a8b429cfb 0x162273fc0470725 0xe8c24c4e838126 0x3a561bc83b69d17) (w 0x3192751cac10225 0x38542c44c6581d2 0x24c754c0ad0d4a 0x27b43898b9518f2)))))) (q (q (q (q (q (w 0x1ba46d78875006e 0x2cc7544c7987c6 0x1c4c1f186e90126 0x193c0ad83029d53) (w 0x6c41288bad0446 0x31e41438ea9050a 0x21d41038037041e 0x66c4f687130b72)) (q (w 0x31e61f186e91b5e 0x1d5414f8dc315e9 0x1ba46d7819b0506 0x71457a4ea987c6) (w 0x94463c8ea9175a 0x36bc0cd8283050a 0x27b405a83e30dd2 0x126a63cc3e30dd2))) (q (q (w 0x2d1c39f4ea98746 0x3ab61f186e9016a 0x7e4040802b0b9d 0xae0238491023a) (w 0x126a040c2870f0d 0x16b42da85b90b02 0x3ab41438a748b03 0x1c4c61283e30dd2)) (q (w 0xf8e6d78c790da2 0x193a53ac41b0935 0x56c352866d1722 0xf8c63cc14902b2) (w 0x149465343e38e26 0x3abe1f18ca69d5b 0x19b2758c531194d 0x31e43894eb78146)))) (q (q (q (w 0x1be037811298f3 0x39f275cc51f194d 0x3b066a78ebf86ca 0x31e43aa8905182a) (w 0x3b0e1f083110836 0x248465a829d1759 0x293430a80930dd2 0xfdc2198ec58eaa)) (q (w 0xcdc62489ce9d8f 0x1cfc59c84190e62 0x293401b80931d8e 0x31e43aa80cf023a) (w 0x24c5474ec78b66 0x10cc39883a70922 0x140c0b186d1073a 0xcc03680630396))) (q (q (w 0x3b1c088810d058a 0xfb418a85b318f2 0x339c2d585190a1e 0xfac7618d7905be) (w 0x57c019406387c2 0x394528811100db 0x16ac28c80630d4a 0x3b0c6bc8ce705be)) (q (w 0x18e18a83ed07d6 0x16aa1f6cc790f41 0xfb43274a7d94fa 0xfb620d8a5102be) (w 0x3b0e0bd851917bd 0x1b6088806d0219 0x1eb43368a910ec9 0x20da763c5b30eaa))))) (q (q (q (q (w 0xfb46bc8d4f1d7e 0x35e21f6c41b18f2 0x3afe20d8c791d82 0xb0c162850314f9) (w 0xe7c01b8bbd1d83 0x16cc63c8ce706ce 0x1a9475f82df0fb6 0x18c18d834707da)) (q (w 0xf4460a4ec98eaa 0x3b2c5578ec89d97 0x3b1a75fc0631d7e 0xb7c6bc8d4f06c6) (w 0x14042684ec78592 0x18b42ad875d0b56 0x106c1f18d4f0b16 0x2cb453e4ec98eca))) (q (q (w 0x3a45a58ec10586 0xf4c005895a9d83 0x3b247608367073e 0x1eb41a3866d0536) (w 0x18c3aa87db0636 0x3afc3898ec70eca 0x20f43db86e89d83 0x29f42ad856904ba)) (q (w 0xc3c1be84370b56 0x1c4c3b28ec71d82 0x3afc031841b07c6 0x3afe709866c8f6f) (w 0xb0a760c7550f5a 0x1cc2763c51714fa 0x29f4287839919f6 0xc6c1a3834d0586)))) (q (q (q (w 0x3b1c5b786d10e26 0x28468d4ec78eaa 0x34262d98d089a37 0x76c5bf880f0959) (w 0xd444b387311a12 0x1d5418d834d068e 0x3b1c06785b318f2 0x2b5c21b4ec799ce)) (q (w 0x141c2568aaf1d93 0xf4c763830f0a2e 0xfb435282df19ce 0xfb603187b718be) (w 0x3b0a760cec10ec9 0x145c2854ec785c6 0x353c36881cd1d82 0x18b45c3875c9d83))) (q (q (w 0xd4433687650536 0x3b363aa831b0f5a 0x16ac2b4817709dd 0x1e7a767c517061e) (w 0xe2c0db81b90186 0x3ec0808105175a 0x67426c8ecf05c2 0x3b3428b89bd095a)) (q (w 0x101c3898ec71d82 0x1164580845d0812 0x1edc1f68d791a9e 0x329a031cc7900c6) (w 0x3374336410585d6 0xe2e210842b0e7e 0x31e409981611d7d 0x384c75b405180a2))))))) (q (q (q (q (q (q (w 0x39f43688c7900a2 0x1ba2028c76518f2 0x19b40b08cf31346 0x1d9463c80510856) (w 0x26f418d40518da2 0x211422c83c707db 0x342435247b78eaa 0x181275bc0cf01ca)) (q (w 0x14ec19e83710056 0xe9c73f83910a7a 0x86463c804707ae 0x1c8435b85b30b5e) (w 0x24443b0402b8ea6 0x143c17c835909ea 0x14ec17c83e3194e 0x1cfa19ec5230722))) (q (q (w 0xdc620d84210f4e 0x263227ac5250209 0x299a29dc34d068e 0x324a488c5251976) (w 0x149410d4ebf8836 0x30e210dc1151976 0x287c31c4c398396 0x4ba31cc755175a)) (q (w 0x275248fc135123e 0x10141c685b30232 0xc7c62b41198b72 0x4d406789d4880b) (w 0x1a4c04984390b66 0x275401b839493ab 0x10e408c838d0b7a 0x101418f84f106b6)))) (q (q (q (w 0x1016075845c8233 0x19724eac4250e29 0x119c13f805f134a 0x269411f8d8e934b) (w 0x39433c80cf015e 0x18fa4d2c0eb0e12 0x315e09b81511346 0x32ee22a8b1917a5)) (q (w 0x315c4d28707011e 0x2fc24d2c0e50cf2 0x4dc07587090846 0x2e40b282e70dda) (w 0x2c642f14bf181ea 0x2fc432e805f02c2 0x1c3a5f8c2e70dda 0xa140098c3b05de))) (q (q (w 0x2f9c38a8707084a 0x1c3466c8ce1143e 0xa1c43f85e30b72 0xb9c376805f0cba) (w 0x1c3c623871485df 0x275602f865d13aa 0x279a4fdc9fb0c7d 0x2cf41d04c3b884a)) (q (w 0x363e15f841098af 0x462760c3ab0725 0x66443f4ecd8782 0x3b344af4ecf8bc6) (w 0xb54388895f895e 0xb9c376800b0026 0x2d4383871310fe 0xb9c3768b191d9e))))) (q (q (q (q (w 0x3b3c1414ecd8bc6 0x3b362f18ecd1d9f 0x178a768cdf90c7d 0x363c54d4ecf9d9e) (w 0xe340cc800b05aa 0xb9c376887f0bc6 0x2c6405a819904fa 0x1bb476687091d9e)) (q (w 0x3b362f1887f05ce 0xe8426d835912c1 0x31c402c8013037a 0x1c142de85b30332) (w 0x12bc38887131d9a 0x1bb443f85e31632 0x72c54d496185ce 0x21fc17386ed12c2))) (q (q (w 0x178c43f85f70bc6 0x178c5fd887e92c3 0x370c4ea89609d9b 0x258402f8ecd047e) (w 0xb9c376887f0bc6 0x311c4b049d58e1a 0x9cc72a4c478e2a 0x178c4b08ecd0472)) (q (w 0x1c3417386ed10fe 0x1e9420d8c4684e7 0x1c3c4ea870704e6 0x1c34766823f1b86) (w 0x178c43f82e70dda 0x21fa139c96100be 0x27562f182731536 0x8b2623c00b04e5)))) (q (q (q (w 0x311c10581b105de 0xb9c37689d5038a 0x178c139827710fe 0x127c4c3427392c2) (w 0x1c5473d82a485df 0x19742dc85530ab6 0x1c4a152c2730146 0x4622f1c71112be)) (q (w 0x136c152870f077e 0x2b8c38285e30e22 0x1c2400880130f66 0x127c487411984e6) (w 0x2b8c382835b0232 0x16f42d980110026 0x1c441398bd70f66 0xe8c0aa41198e12))) (q (q (w 0x275c09b87b3188a 0x28c32e82e70dda 0x120436b42a584e6 0xefc13980a30cba) (w 0xa9408c812317e6 0x9cc17386ed13ae 0x48e00882d48233 0x1bb43d98bd70232)) (q (w 0x46613980af05ce 0x2bca152c3ab0721 0x6dc60345e38846 0x31bc459877d032a) (w 0x9cc07581350e1a 0x21fe17386ed0232 0x4d443f85e51539 0x46417386ed01d6)))))) (q (q (q (q (q (w 0x3b444a745e584e6 0x46409a80370092 0x9cc17386ed01d6 0xe522f2c5e50e1e) (w 0x17945eb487f86b2 0x1bb438480eb026a 0x179608c827305ce 0x1bb44eb89a5025d)) (q (w 0x9cc406827305ce 0x179421c811907ee 0x268c139490f8756 0x25860cd84da92bf) (w 0x57c2108cef0cf1 0x27562f28273026e 0x1bb44ea895f13ad 0x243c31f495f85ce))) (q (q (w 0xb54571490f92be 0x257e02d819d066a 0x33c07282f10cf1 0xb9c3768057026a) (w 0x1c1413985e50232 0xbc62f283c1121e 0x1c52487c359089d 0x13f43d942f185e2)) (q (w 0x27e227ec2e70dda 0x39433c846717e2 0x179413982e70dda 0x13cc4eb8135026e) (w 0xb9c37682730232 0x1bb424a89d689e7 0x13ca24ac27305ce 0x38f2279c7b317ae)))) (q (q (q (w 0x8fc4b8827f134a 0x13cc17386ed04e6 0x13c4fd44f38232 0x13cc38949d5806e) (w 0xafc35944f385e2 0x315c255801518e2 0x1c4c24a812507ee 0x1c143d9895f05e2)) (q (w 0x4642f2843909e6 0x257e17386ed04e6 0x27e641a83591755 0x1ecc4af82d5002a) (w 0x125409280cf0bca 0xbc438984f30e0a 0x1bb407286790232 0x1bb44d2827305ce))) (q (q (w 0x4d224ac27305ce 0x1c1424a885f09fa 0x9cc178871309e6 0x286c4eb41198232) (w 0x12565eb813485e3 0x46438380b104e5 0x13f65f4894489e7 0x376a2f2cd0508b9)) (q (w 0x1bb4047823f09e6 0x9cc08c870705ce 0x9cc279849492bf 0x2ecc33c449592be) (w 0x1254075870901ca 0x269617386ed04e6 0xb545e78c3d1289 0xe344d2871116fe))))) (q (q (q (q (w 0x494075895f0f66 0x46438382f1092a 0x269613982e70dda 0x2694382833313f1) (w 0x39407586790e12 0x257c3d98495019e 0x1bb413981190e0e 0x27e4384449585ce)) (q (w 0x39407583330cf2 0x1ecc17386ed019e 0x46438384950896 0x13cc09a495f84e6) (w 0x1c14414895f09e7 0x46438384950896 0x1c444ea882984e6 0x1ecc5fb87091542))) (q (q (w 0x46438384950896 0x13cc17386ed04e6 0x122441444f384e6 0x39433c8467019e) (w 0x9cc27980eb0e12 0xb52244c2e70dda 0x119c244871109fa 0x3ac09286790e12)) (q (w 0x1ecc27980cf01ca 0x1c1c17884950896 0x16cc37682730232 0x35c69e411985ce) (w 0xd6c227427381c6 0xdee1bd836685e3 0x1b5a244cbe51605 0x39ea24ac65d0132)))) (q (q (q (w 0xa9431f44f394de 0x13f627386d6854b 0xb12414c81f03b5 0xec08e495f977a) (w 0x27566458ca6934b 0x4624fcc579194d 0x1ecc0ed49fb9972 0x141c1bc8a5a8f67)) (q (w 0xb9c2c98ca69437 0x10444e8a4c94b7 0x72c5e84bab827a 0x2f3e69487049767) (w 0x2f5e75384a90edd 0x329a5f4c1c719ad 0x1ffc6534bf193f6 0x30f62308c92980f))) (q (q (w 0x20ae00e80a91055 0x3482623c0370239 0x5ec113426984d2 0xec424c422782ee) (w 0x2f460e28bd09973 0x6d401b8cb109b1 0x32c60c88b89041a 0x126266bc2c91315)) (q (w 0xd8c42e4cef88ce 0xdc16a4d218a2e 0x6746384d3d823a 0x376e610822c9b87) (w 0x155a71ec52b194d 0x5dc11e88a508a6 0x3b360e782c09cf7 0x187a767c52f194d)))))))) (q (q (q (q (q (q (q (w 0x275c36a461f8a5e 0x164438449d785ce 0x107c3024ed38e26 0x8844724ed5883a) (w 0x8c0338ea291cb 0x19e58d8ca68047 0xc02751c1450605 0x234443a4ed7828a)) (q (w 0x1c0414886ec9db3 0x3b7605086d69db7 0x3b7e38a813d0d11 0x1d92770c56f194d) (w 0x3b8e374871319e6 0x2d42772c0371211 0xd341de4b51884a 0xe9c1b887309dcf))) (q (q (w 0x113a1b8c3a30eca 0x10846494ee9877e 0x3bb675681da9dd7 0x20b2777c5af03f1) (w 0x3bc60238eef055a 0x1f2779c2f707fd 0x141a010c021006a 0x8647784ef59206)) (q (w 0xde456c4ef185ce 0x3bde562875c95b3 0x2bca77cc42115e5 0x11dc62f4efb910a) (w 0x2bd404989929dfb 0x264a77fcc79033e 0x1b42780c73f0142 0x124c398820d1de2)))) (q (q (q (w 0x3c043d28337127e 0x1c4c2568eff0dd2 0x33c37f8c790a1a 0x3c0e6a78d7908ba) (w 0x3c0a782cf010dd1 0x11dc41b86a500c6 0x3bfc7824f039af2 0x2de277fc0cf18f2)) (q (w 0x3c044c986e90126 0x353c77f84ad164e 0x33c41b86a518f2 0x3bfe6bc847708ba) (w 0x312433684f3135d 0x16b43058eb50eca 0x12b44de87b70eaa 0x35e423b8eff00c6))) (q (q (w 0x13cc46147b79a9e 0x25440558713135f 0x7343db8a6d15fa 0x3c0c77f83c71d8e) (w 0x31e46a785b308b2 0x1ede6bc847700c6 0x11dc031845713f9 0x18b477b86d092a3)) (q (w 0x1c4c27987651de2 0x2614058866d0d4a 0xcb43d2860b082e 0x1d544a88e2d1366) (w 0x11dc03186ff18f2 0x1edc1b2873106c6 0x126a4a8cd791a9e 0x31e477d4ef7910a))))) (q (q (q (q (w 0x353c3db83650e62 0x29fa3dbcd7912a2 0x76a4a8cdeb1b12 0x282c3784a7f9a12) (w 0x35e423b85af0fae 0x3bfe6a7850f041e 0x327c0b180190189 0x1e844c98de70126)) (q (w 0xf9c44286ed0292 0x35b477f83e1078e 0x327e6bc80cf01ce 0x444086806b0065) (w 0x146464f8e2d07ce 0x164c6bc84771a9e 0x1ee2035c3150f6e 0xe9c4fe8d6d110a))) (q (q (w 0x1bb422d86f101ce 0x16ac1f28b2907d6 0x11dc6a7806b07d7 0x1ae3db85931af2) (w 0x5dc25684ef170d 0x142c2b481cd137a 0x145c1b185ab1602 0x1be423b8ec70636)) (q (w 0x11dc1f58d4e9653 0x2e2c53f43eb9af2 0x16cc1b285030de2 0x67c5774a7f819e) (w 0x28436a8af50332 0xf1c6df89930126 0x35b40a48a7f08b2 0x35e46a780cf01ce)))) (q (q (q (w 0x1bc409b8af295df 0xf9c1b28885021a 0x2bbc716845d078e 0x2ca403583eb0dda) (w 0x164c6bc84771a9e 0x74062406b8f6e 0x26544c98deb0126 0xf841e38dbf0292)) (q (w 0x1bc21f5cd790b66 0x35e43eb8aef95e6 0x2212594c1491a9e 0xfac594841b13fa) (w 0x39c08080fb1ada 0x11dc6978821019e 0x137469243eb9af2 0x65c40184d90daa))) (q (q (w 0x308c18e831f0df6 0x36fc44282450de2 0x11741df83c706ca 0x16b470583eb1c5a) (w 0xb846bc84771a9e 0x164c0358d2f1042 0x2ac06143eb8f6e 0x13646f581b9036e)) (q (w 0x1b542568cb3066e 0x7345f3818f137a 0x2c042858d6d048a 0xd8c073810101f6) (w 0xfac18d85171306 0xb8417188211a5e 0x11dc6a7806b0592 0x1edc2c986f91af2)))))) (q (q (q (q (q (w 0x73422b850a80d7 0x1b5405a8be70832 0x3ad41968deb1966 0xc3c37c8d4f1af2) (w 0x1bc40a48efa81f7 0x35e407d8b0106ca 0x9146b683111a9e 0x1ac1888ec701ce)) (q (w 0xb246bc84771a9e 0x1edc2c9882105c2 0x16cc5488dea81f7 0x3ad41e842459c16) (w 0xb86188830f0df2 0x2084164806b048a 0x164c6bc80fb1c5a 0x39c03640fb8f6e))) (q (q (w 0xcc0b18950848b 0x382c2d68111021a 0x16b417089508067 0x16b44a841119c16) (w 0x2c3406143eb9c16 0x379c00d83eb02c6 0x11643788359148a 0xcc06781110fae)) (q (w 0x9841228d6d0292 0x156c376856904ba 0x164c2d980fb0b56 0xc44763830f0f6e) (w 0x35e423b8d4f00d6 0x3ee1b287748067 0x282a088c2e11c59 0x29fc3788245841e)))) (q (q (q (w 0x3ad41e88b010fae 0x16bc37681490222 0x1ac188830f0df2 0xcc2878d7908ee) (w 0xce3db85931a9e 0x4462c98d890b61 0x2c044b3800b1029 0x44437883650eea)) (q (w 0x11dc01986ed0292 0x353c03583111af2 0x2bca019c7b70b26 0x37ac6c4811182b2) (w 0x38b403582e10dda 0x20dc1b286f101ce 0x35e46a780331ada 0x76a019c7b70b26))) (q (q (w 0xb7c2d98b6f19f6 0x3bf2035c50f01ca 0xb867128ed30a06 0xf1441b806b19cd) (w 0xb7c16282e1071a 0x191a035c03301ca 0x1da428785af0b8a 0x39416f8ce716de)) (q (w 0x284c738873e85c3 0x193c52787a102ba 0x2c7c170859118f2 0x1ac01980e51c3a) (w 0x5741f3863080d7 0x30541be8a4f00da 0x794035847718be 0xb7c07282c3058a))))) (q (q (q (q (w 0xf942d5406b8066 0xb7c23b8c1514fa 0xc541f9806c85c3 0x39a2036ca7d0b56) (w 0x15c71d43e58b66 0x1da41f280af026a 0x4dc0af815d1da6 0x7240368461149e)) (q (w 0x1ac1708ce716de 0xb7c07282c50586 0x16446c3406b8066 0x10f41c8406d975a) (w 0x3adc55282c485c3 0x1cfc72d8e1d008e 0x16b42d785b314ce 0x24c2c8821905be))) (q (q (w 0xfae2478e1c87cb 0xcf21f9c9e51b01 0x6ac16a433d808e 0x339a104c1cb0412) (w 0x2c0a21ecd7918b2 0x2e3c34382df1872 0x1d2c2d98bad17c2 0x16c66bc8ce70396)) (q (w 0x21d418a805906cd 0x17f416084ad14fa 0xb745e5893103d6 0x339c0e5843d0b62) (w 0xb644af443d9af2 0x339c0e585b3087a 0x1ba221ec1491af2 0x18e416087651692)))) (q (q (q (w 0x72c104817b05b2 0x10f401b82d50306 0x24c22d8cd7919ce 0x16c40c08bcb18c6) (w 0x1d5421e80370412 0x10f66bc8ce70396 0x2f2c49884f90959 0x15410444f98396)) (q (w 0x1b22d8cd7919ce 0x13e66738d7909f2 0xe2c610819d1be9 0x1d94374822d0522) (w 0x13e40bd863918b2 0x72c21e86a50b62 0xe2e6738d790b5a 0x1a1c21ec4671971))) (q (q (w 0x1a94327815b00d6 0x13e41c5805089f3 0x366227cc6a50e96 0x16cc18045b185be) (w 0xb2462a45c58292 0x8646bc80f50b8a 0x4542d9838b03b6 0xccc39f45c589f2)) (q (w 0x112401b83f9073e 0x259c1ac811d149a 0x1d2c0a483eb0b66 0xb7c16280cf1926) (w 0xe8c34381491af2 0x52424c85c509f2 0x23476143eb89f2 0x640b18ec5018a))))))) (q (q (q (q (q (q (w 0x193c72d866d0e7e 0x293401d809307ca 0xb1475b8e1d023a 0x76c3a58ce700c6) (w 0x13e40a485b30716 0x35e42e2868705be 0x18e1f5874b0882 0x156c59f87af0eb9)) (q (w 0xb7c1ce85030b56 0x119c0fc8687006e 0x76c10c874b0b5e 0x18c0de85b30716) (w 0x193c1d18ce71af2 0x1d941d38e1d0762 0x13e40a483711926 0x13745ae8c4887cb))) (q (q (w 0x38740fb81830a7a 0x76c10c85af067a 0x6f427c85b30716 0x18e76983e500c6) (w 0x118424c83711925 0x312429e406380c6 0x18e63c806286e3 0x53c34d85b10cfd)) (q (w 0x80c6ed438b828a 0x14642568c591962 0x18841ac885d0a1a 0x339c0e585af074e) (w 0x3872101c0371af2 0x1b2101c20300b2 0xf966bc82d905ba 0x184c36f82790bed)))) (q (q (q (w 0xf94160822f179a 0x80c10482d50306 0x35e46738ed30396 0x80e03185910e9a) (w 0x29f21f5ce871849 0x15c1bd8367062a 0x1b40e485190a16 0x35e41288ce707ca)) (q (w 0x124553864680db 0x3b4c10c80630b22 0x36042d9820303b6 0x111c143806d053e) (w 0x18c2c8828707d6 0x3b4c2d9820303b6 0xfca1b3ca9d00db 0xe2e001838b0186))) (q (q (w 0x31540b181270c8d 0x360406180c90836 0x1b401b8d791946 0x303403185910dbe) (w 0xd9c12182551532 0xf9676980030016 0x30c0638353128d 0x164474383e4818f)) (q (w 0x4a41c5435380c6 0xb1412a8125116a 0x35e41a98a990486 0x3b4c2d9820303b6) (w 0x16441b386df00da 0x16bc46b406d80c6 0x3b4c01b85b303b6 0x1b6101806d037a))))) (q (q (q (q (w 0x49603185911d0d 0x35e42d785b31471 0x3b4c10c806d006e 0x343c2d9820303b6) (w 0x16cc10181db024a 0x2ef460e41259da6 0x4a610c85af0b66 0x164476982910e99)) (q (w 0x9ec36f435380c6 0x34181828706a6 0x28c0248647042e 0x1b42d9820303b6) (w 0x18c2c881251da6 0x53c072867e86a7 0x124323835313ea 0x3b4c03185910146))) (q (q (w 0x29c20a7cd79024a 0x22dc45a435385be 0x16bc2d982c30582 0x53c46c8d0f006e) (w 0x35e4769806d024a 0x80c0ed80630b22 0x240c285406d8b66 0x339c2d7839106b2)) (q (w 0xb2446c8300824b 0x80c0ed8ed30432 0x53e03185910b66 0x53c0518dad0265) (w 0x16cc10181db0432 0x53e76982c900da 0x7c21b3c0a30269 0x248411481810a32)))) (q (q (q (w 0x2dec70e85b70062 0x4dc1b380e50e8a 0x2e4432380a30266 0x1644101806d19ce) (w 0x53c160823900c6 0x20465d40319af2 0xc43a684210e6a 0x4cc769813706ce)) (q (w 0x191c2d981db0146 0x80c6bc806d1722 0x1cd2018c0630b22 0x1d340048421082e) (w 0x9543d0841b0192 0xb0401882430912 0x191c0518133026e 0x35e4036814f1722))) (q (q (w 0x1d32018c0630b22 0x3b4c09b864716d6 0x16cc0ed80a30266 0x1644101806d1722) (w 0xa746c3408180c6 0x8ac13d438b853e 0xafc04086df0716 0x85c01881bd0392)) (q (w 0x28c5c886471da6 0x18c2c885af06ce 0x1b42d9820303b6 0x31aa018cd7919ce) (w 0x1d146bc8ce70392 0x9ea040c0630b22 0xafc09a422b8326 0x1b405780810456)))))) (q (w 0x5d465a40819af2 0x18c2c880af0e8a 0x67c628422b9af2 0x8ac6c3851908aa) (w 0x164404082c10472 0x35e4673814f00c6 0x103 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787965338231652362),(16,4219246330294658387534535309074577),(17,4624854908588223342843527471177865),(19,6044430440735662447284741625708582),(21,599227358852431027979870920735),(24,1089990967262650491),(25,133053390495867),(40,8929007845431491575873),(47,12416393279),(49,133055537700978),(51,1053968764830138430),(53,133051578556539),(54,133055537864827),(55,544756790596415182150296567953),(64,8929206017561541730427),(66,155187038290201026915322813789035655872546),(67,34456821090472030252523530),(71,118209916428351),(99,564567458592767445992035500180),(108,711654509138894875),(125,1058466322848489614),(130,549504033107746863),(132,1094496220117393614),(136,48383813754905),(140,524351),(141,272374617294334065620365344799),(142,279240771163602958),(143,279240771163570190),(144,279240221072211982),(145,1058448728514551950),(146,599228871743740022142378835982),(147,5905834001),(148,463043376429896875759546654734),(149,720663361889706129),(166,86871888822305),(170,47834124779545),(171,10201727009),(182,10994736881380184383498),(184,194621209395299),(185,14905419600110310195234),(195,1753174),(196,1324114368627277863),(197,5963300801112129927959924936359976),(223,8671010159970154307726),(225,13282196222757367775272),(233,1040455770481934478),(237,11677450286),(244,62871669612204502599975048),(246,129206173802669),(254,33248374904214966652682271),(257,133055538126971),(260,1058448728514699406),(264,117269494144196338226946082),(269,25841342078993),(275,12148154542),(276,11879694480),(280,35665599340639317773172755),(282,11289920813158069854226),(283,11289920815357093109778),(290,97314161918031),(293,134706483552362),(294,2454463750349346649189708462620738),(295,127005405601937),(297,102816485294234),(299,8966135553749580988598),(307,35968458011863079559888927),(308,4390617853758443618327),(313,851230361647308827),(314,7637785313064145641626),(316,824257149844930711),(320,599233407466489758337000063126),(325,11053922031468704976763639736124109587891098009634),(329,15503999159),(337,12416630936),(338,5313157732623037497358),(345,517963990832963606),(346,4501298320399321505818),(347,549471593488007194),(362,1058448728514674830),(368,37178527655730861717446670),(371,516155),(374,35737886392351),(375,1022375945392742442),(376,4501487489178541875226),(377,409860003831472142),(390,14794739153262386675778),(400,8412683683694915084441),(401,1040449723167506511),(407,534846318737317434148089176200),(412,1089990971021205705),(414,73144218304665274968039455),(418,1094495120404390089),(420,128107534688406),(421,7416487435122425118868),(425,102816283877533),(430,12175328519691929477130),(438,8929264583050610270409),(440,8929260022269263609904),(443,32947139713123221101887532),(445,121510666289355),(451,711654512695713825),(452,1058466322915647630),(453,8043613682685285965914),(455,149741855744620889021833260342896732192834),(456,495439944778072078),(457,495439944778039310),(458,495439394686681102),(461,70730204164734479723208846),(476,14027440272),(477,1053944579802652841),(481,12470512451469814947858),(482,130305953980587),(492,1360508812254935739502189928356846109486022690),(497,16241320050),(501,8043492034360874827823),(502,8670996659618042249416),(503,1053962169773678616),(504,121508115734677),(511,10603716638),(512,531473140380483606),(513,7600878270131204579382),(514,990912328102273183),(520,8929278094399113904282),(531,932347937874485393),(537,14564376728),(538,819754099772031030),(542,50029926785041),(545,292768064398024736),(549,968374537145278527),(550,16241836151),(551,549489187821797402),(553,121510397894811),(554,101167352037535),(566,247616118703174372530829410332),(568,1026942225773822109),(572,2287643980713756409881),(573,1053962171786944566),(575,50033282474013),(576,47834259185689),(577,67078128787518),(578,549504033107746847),(579,517963990832963654),(581,391843406298734606),(582,1099011915513651410),(583,6174662688),(584,2914864812663677116438),(585,118761685827751),(586,819738700904136727),(587,128656685858927),(588,6174670880),(589,5906235424),(590,4243161012352271491098),(593,122406174417886809864421391),(594,13623746574),(595,12215115830),(597,15705358563),(598,16242229475),(599,16242262243),(600,16443400371),(603,66528373153880),(610,1053956124741853350),(611,788217906391629969),(612,113811735838895),(613,4058752127206894788655),(616,127008761389254),(618,1044962122311262374),(619,1040455772025438313),(627,517946946456313882),(629,15638249672),(630,15638249640),(631,15638003880),(633,12215058489),(634,67078128672815),(637,9003065071243036688556),(638,6715132791975823499290),(649,127005875183673),(650,292766415130460189),(654,130307833036972),(666,36876591326200090780434464),(667,8966135553199758074039),(669,1058466323519627465),(675,9039999101135031689382),(686,544998782736703544),(687,1675403390463148084),(688,409860003831472150),(692,134706416484532),(703,123314861355260900778098742),(704,4464648038178196152352),(705,100617059295386),(707,100616455241785),(708,292751570045681678),(717,14352120894779474788410),(718,69822218280162293811904544),(731,129206509478058),(733,133055739773139),(735,127558852731046),(736,8634058077193454338110),(737,1751936541212688394),(739,14315123789751604543522),(740,1058448729051619470),(741,2312442300355490579888528234397714),(742,1823994135250616330),(743,1842008533760098314),(744,963870386419859479),(747,3318037),(748,14499591230488700059682),(749,8929206035155875692742),(750,269902968788123804504984715298),(751,963869287847886934),(752,14610375311811408511034),(753,47834057670681),(754,986399379403964448),(756,3350823),(757,11031603344631304355874),(759,101709188030496),(760,3186995),(761,14315123807345938333762),(763,101167352111254),(764,130307833077937),(765,117660227395642),(766,129206173704365),(767,680093575471693855),(768,824246703410585742),(769,14942313105852063088706),(770,15052993570294320398402),(771,3252579),(772,85772108242972),(773,118761685852343),(776,71032804608569404544401561),(777,544971292731129894),(778,391843406298734618),(779,409863304178294798),(780,133605830910133),(781,1062978719374221482),(783,3800308532600855978026),(784,5302206478),(786,63229301415995),(787,414381198463688735),(788,355818457503318033),(789,396364600662482975),(790,66527366152217),(791,47833453879321),(793,83572547919905),(802,117657408823312),(838,963872585039945786),(852,4464404833902377828377),(857,1094498968896454834),(868,8375353294700285845542),(878,126458199982199),(889,117660227149882),(923,64878568759355),(947,4058639521273291726862),(948,11678122033),(949,495439944778072134),(950,5302206534),(951,15436726383),(952,125359158403281),(953,545000433883209784),(954,113813011112078),(955,127008090284185),(956,100617260753049),(957,118761685925959),(958,98967590600768),(959,15638143153),(960,111611974123661),(961,15436464239),(962,119857237147681),(963,292764765259038737),(964,35667370426252419142180911),(965,8670739917045080899614),(966,126454038577241),(967,8043618172537527607318),(968,1058459725644046478),(969,1058459725644292241),(970,103366643826715),(971,292768064397901841),(972,126453501706321),(973,531485235276660795),(974,8670992145571644792974),(975,119311240405144),(976,5905842193),(977,1094503917638443206),(978,14497276047),(979,118761685909711),(980,1103514964042612886),(981,118211594469529),(982,1026940026482163865),(983,66528238952536),(984,86871082934302),(985,12215238702),(986,4464404833901572522009),(988,48383880863775),(989,36876296263881447094837295),(990,932355637073027214),(991,1040456873416392902),(992,1067478470241165512),(993,1040455772629704902),(994,66528238952535),(995,67078128984126),(996,1053959973032124502),(997,6161744005855139651682),(998,127008761372879),(999,101167352111257),(1000,1094495670428688586),(1001,113813011087511),(1002,113261912137782),(1003,1058466873409683663),(1004,134698295418968),(1005,1026940026280878283),(1006,8412692695292820635790),(1007,1026937277300465809),(1008,599233709292125307270466224332),(1009,101167352135703),(1010,74055672631994579234283722),(1011,837765749569536142),(1012,11812593815),(1013,8120377361),(1014,119859250684011),(1015,995409330659524750),(1016,126458199482487),(1017,8966144560948097646746),(1018,15436791927),(1019,4243215057748501389391),(1020,8966176092744169619654),(1021,8375664079363223412878),(1022,12214788183),(1023,14362787959),(1024,15436529783),(1025,1040440377856114857),(1026,113813011087535),(1027,59378997256240),(1028,4464503913093844484121),(1029,102266258858047),(1030,8043744274978979127376),(1031,127558852591791),(1032,968374535870169230),(1033,4058576464279895359526),(1034,118211527385238),(1035,545000433010802744),(1036,66527366414392),(1037,35738154819616),(1038,8523422700980246069390),(1039,1044962122311065775),(1040,103914385440826),(1041,968361891486441614),(1042,66527366144025),(1043,932341340871843994),(1044,8560329705972249903150),(1045,824251651280019604),(1046,292766965087731744),(1047,15638077608),(1048,1040449725382910154),(1049,120410416455834),(1050,932356186829086879),(1051,120410080534685),(1052,127007553347743),(1053,113261912449102),(1054,968375087236792473),(1055,117659958960192),(1056,64878568890427),(1057,1040432131183337622),(1058,125359158419656),(1059,117659958714422),(1060,932341891634380959),(1061,117658348347422),(1062,891813343278653576),(1063,113260301770782),(1064,133606032556210),(1065,16309330098),(1066,986391133402873998),(1067,2398355985747641892881),(1068,8670811988390934077609),(1069,544992736429408312),(1071,932341340804694166),(1072,16241320000),(1073,12214788160),(1074,133055269232704),(1075,1094504467595583658),(1076,968388282987126926),(1077,128657491705979),(1078,10201276503),(1079,549499633517707319),(1080,128653464559646),(1081,1044962120432017583),(1082,1040432130981970062),(1083,8929260079443331440723),(1084,8486340029205837258813),(1085,8929061886975671803965),(1086,113261375512640),(1087,914291202797912078),(1088,1026938926433427615),(1089,968388282987135121),(1090,1089988770051088473),(1091,116560246309013),(1092,65889777875698621601808409),(1093,1031437572553752638),(1094,4058499894839288782862),(1095,133056343752823),(1096,8486340030308973068315),(1097,977394931881607310),(1098,15704899695),(1099,977382834770772112),(1100,14295900304),(1101,127007553347726),(1102,117570471175457090184601610),(1103,8412710711340798935190),(1104,716158662750707862),(1105,968376734893449369),(1106,73450656103665879947215002),(1107,8486484158686758821927),(1108,66528238559257),(1109,103366643761203),(1110,118211393175694),(1111,65289669010057027776749704),(1112,113812742193233),(1113,102816753819802),(1116,114363102060686),(1117,6899906536318566621334),(1118,1053944579131490446),(1119,797172872333721632),(1120,851216067862134816),(1121,797172872333688864),(1122,52896629566719383340253216),(1123,83567246254135),(1124,517972787932512298),(1125,1053944579064004651),(1126,1094477526137757862),(1127,8412701699742960402574),(1128,15503999119),(1129,1040450275608436886),(1130,990912328639144095),(1132,119856968712225),(1133,33249260347934903093248014),(1134,14362542169),(1135,113810192195734),(1136,1058466322848465038),(1137,56524034363536096271450254),(1138,35738087563281),(1139,4464404833902042415136),(1140,118211460325521),(1141,6973162027926541303833),(1142,15638044840),(1143,96216797241383),(1144,109413219557518),(1145,2398355985198490058781),(1146,1058448728581857422),(1147,495455338007896111),(1148,133055538454671),(1149,1026941125658214554),(1150,711635265403674654),(1151,134706416238771),(1152,36876591447815424003498039),(1154,1026941125658230984),(1155,8043618117555973234715),(1156,463901001410535438),(1157,4353683833214512390169),(1158,4464643520833666670617),(1159,914297800673083418),(1160,391224719083558058852167704601),(1161,103915594293390),(1162,96218677321870),(1163,134706416500947),(1164,7711671378445182664856),(1165,1040450824424702118),(1166,927828394320977935),(1167,7637668204628749254806),(1168,12282306713),(1169,118211795869846),(1170,86869472190497),(1171,127008760971415),(1172,1058466323049865370),(1173,1049405241550372920),(1174,1040455773166624934),(1175,4464643547774184783897),(1176,8929066404873380405418),(1177,113813011087519),(1178,783705507382526032),(1179,10201014327),(1180,113810661957786),(1181,972895730905194646),(1182,8080624275417260540046),(1183,1040449725315760270),(1184,545000433883340856),(1185,968389380955103382),(1186,14430126247),(1188,125908511481958),(1189,936862535503962271),(1190,114363102478503),(1191,87420771614784),(1193,113813010833550),(1194,118211594494102),(1195,99517681959056),(1196,747680009636225049),(1197,118211594543254),(1198,120410617782426),(1200,1040455772025577647),(1201,12416557208),(1202,8412710711890890293448),(1203,13960339658),(1204,66527702081584),(1205,97314161885264),(1206,1103448437078818872),(1207,73449991975806942420074552),(1208,1094477526070509718),(1209,124806650757288),(1210,65894057876123486882488358),(1211,1094477526070542490),(1212,1040450275608510671),(1213,64878367170607),(1214,57179906637841),(1215,1012668200547315341821214998546),(1216,1094495120471548054),(1217,129207314784410),(1218,1026938926232289433),(1219,481939042305957930),(1220,62266542601553249636319264),(1221,553978492321464352),(1222,1058466322915647686),(1223,6715263390866586460175),(1224,63173938059685388611739663),(1225,553960348433203222),(1226,3210012709596625584153),(1227,1094498968359362743),(1228,544998784213147710),(1229,127007620407462),(1230,8634067138824709456076),(1231,100617260548239),(1232,986391685037965471),(1233,100616052662417),(1234,2287607951916737445905),(1235,4353683833214512390166),(1236,819741997962543137),(1237,247715023881977881),(1238,2914864804417272758289),(1239,6715412063531567661088),(1240,8043627195683594027164),(1241,68916704768358342830153928),(1242,1040449725517127830),(1243,4464643547774251966489),(1244,13355311178),(1245,549505682375499838),(1246,129207784661197),(1247,129207784562893),(1248,534854176828936409132123234440),(1249,788217356233130129),(1250,6715326478648993103902),(1251,1094503917571096746),(1252,1099011914909311159),(1253,7600770169992560951310),(1254,986376289995956366),(1255,7248609359),(1256,1053945129088696474),(1257,2914864804417272725521),(1258,8634112121488494018607),(1259,100066296062006),(1260,127007485984943),(1261,986391685037899935),(1262,986399379404029984),(1263,8412701700842472407194),(1264,3800425643785434161174),(1265,119856968712281),(1266,292764215503224857),(1267,531473140380385302),(1268,15571149026),(1269,133605831123154),(1270,16242098295),(1271,66527366496326),(1272,119309226336310),(1273,6973711534709032681518),(1275,1094492919501873327),(1276,549499634591653950),(1277,1294399),(1278,14497276114),(1279,8633859946850014077069),(1280,121510666248348),(1281,118211594543306),(1282,531473140380483654),(1283,4464643547774251884569),(1284,13356171447),(1286,1094477526137757874),(1287,12349530290),(1288,534855082600846817327569305679),(1290,517974437468495934),(1291,539785382922449352048301695008),(1292,8929264587446643253417),(1293,8707921672962785812686),(1294,824256049930616982),(1295,8412557571359201657000),(1296,1035927978041524286),(1297,109413689344166),(1298,1040455771153162409),(1299,113812809629815),(1300,127558852821199),(1301,4538444040916293058643),(1302,12483674158),(1303,3948013091778883608607),(1304,127008761307311),(1305,544999332425170969),(1306,65289927295978364233457804),(1307,127558852591759),(1309,1058466873409683661),(1310,133604756594787),(1311,118208238706833),(1312,2398355985748245848089),(1313,120407261962397),(1314,43435675607057),(1315,56630687948874),(1316,544983389036994592),(1317,1094492921246490777),(1318,279240771163602966),(1319,10738720922),(1320,102815075917981),(1321,113811735707807),(1322,549489738181656602),(1323,113810192195737),(1324,62266099888694983078969366),(1325,64878904459323),(1326,35737282363406),(1327,120410483581133),(1328,3357699264821437128733),(1329,544992185129762863),(1330,4464503914743112024095),(1332,15089733922307694649371),(1333,8670992143371077992590),(1334,127008090284182),(1335,100065759207481),(1337,127007486197935),(1338,14563278880),(1339,15638003897),(1340,7969961814928823419033),(1341,549505682375163959),(1342,8929287102147990094003),(1344,3210026236888182112281),(1345,531472589483401241),(1346,14831706144),(1347,127008023134358),(1348,127008023134367),(1349,1058472916629209118),(1350,1058432781971808286),(1351,7933045790085596438560),(1352,544971293200973849),(1353,127008090284191),(1354,113260301525022),(1355,544992185666773017),(1356,133053592027315),(1357,100617059385495),(1358,12349530255),(1359,833201669352587296),(1360,1058448728716075162),(1361,3357663238224448061471),(1362,6309142291667310993422),(1364,66499000698512643587309599),(1365,120410079993883),(1366,698105774689484831),(1367,14564376781),(1368,396364601467789343),(1369,133605831139541),(1370,14430126223),(1371,103915594293418),(1372,810743601982406719),(1373,972895730301067417),(1374,127008022716505),(1375,4243233078744013488178),(1376,125359158263965),(1377,10604380193),(1378,8671010157771131052174),(1379,824258249557745814),(1380,127008761372855),(1381,133605830860978),(1382,128104850071694),(1383,133605830877365),(1384,1089973926376063130),(1385,70730204169238078947467406),(1386,698125018559299658),(1387,127008023134361),(1388,7564079388915934544008),(1389,127008023134391),(1390,133605361385687),(1391,128658297176175),(1392,118761685827743),(1393,8634058125027579388063),(1394,127008761258150),(1395,127008761258167),(1396,1040455771018805398),(1397,127008761110687),(1398,8633927509641927180442),(1399,927843783725760544),(1400,986391685037965469),(1401,5906227232),(1402,1089973376687325334),(1403,1089998115900416150),(1404,1089998115900416159),(1405,4665414777546452971141873311023151),(1406,127008090284215),(1407,66499000144567690397483039),(1408,8929215044004330766538),(1409,8929070911221921120426),(1410,7674638245172531699743),(1411,65288746528717261354746001),(1412,14942272563556993196059),(1413,133606435258599),(1415,127005942538393),(1416,1094498968359354550),(1417,1094478076094898330),(1418,53199119357155448965939336),(1419,4058639516323945988113),(1420,133603213639863),(1421,15705358447),(1422,788217356501598353),(1423,932332544577454225),(1424,495431696293117966),(1425,1058466323519676623),(1426,8929215044004330725581),(1427,1058470170803519662),(1429,4464404833902378016800),(1430,130307833036971),(1431,972886933268275348),(1432,8412701696994047139994),(1433,819740898450939932),(1434,1062970472500002995),(1435,128100487495728),(1436,1026938926433222798),(1437,129207314809039),(1438,8634058125027915120782),(1439,127007553347729),(1440,113810125045910),(1441,118761685901495),(1442,1026942225639629000),(1443,16241320023),(1444,806210858115325990),(1445,120409073991837),(1446,8412670175095660576910),(1447,1058470170803527855),(1448,4464643538427195088921),(1449,3357699267022003896351),(1450,103916332564659),(1451,133604757094517),(1452,6604483882421463040082),(1453,127008761307319),(1455,127558852665527),(1456,8523413694331284431046),(1457,133055538471123),(1458,133605831155925),(1459,1044962122311000233),(1460,113261912383542),(1461,4464404830053214715921),(1462,128655075172406),(1463,1058449279075868826),(1464,1819521877275213875),(1465,12214255646),(1466,109413152407694),(1467,936862535235526815),(1468,1089973376687399062),(1469,48383813484561),(1470,8670987648019868508330),(1471,8670987648019868377263),(1472,128105386942614),(1473,8966176092744169758924),(1474,126456051843135),(1475,127558852731055),(1476,1040428282691272873),(1477,11812593834),(1478,3837386685927263756335),(1480,10671562897),(1481,1040432681274720431),(1482,1040432681274695830),(1483,1094498968963571890),(1484,100615985512590),(1485,837748699420827695),(1486,73146727214986083770294298),(1487,4501523517975896342554),(1488,8412692696942356586638),(1489,4243192539750297198647),(1490,101717040857255),(1491,113254932553775),(1492,927828388952268815),(1493,529490330378455620131656477066249032122383),(1494,1089970077414260850),(1495,837768498281513018),(1496,96218006151321),(1497,71031291772808704465240096),(1498,129207784399021),(1499,127008761372847),(1500,896281202939060246),(1501,66527366225945),(1502,698092029250625550),(1503,810742502202261534),(1504,133601266884638),(1505,96768768655519),(1506,103915594293407),(1507,96217939001494),(1508,532370741000900062143799582873),(1510,12416606375),(1511,113261912113209),(1512,56523739206568186084786208),(1513,73147945028910507017625755),(1514,1040445325658235025),(1515,133605898174575),(1516,1094503917571063974),(1517,1035945575864393792),(1518,1094503917638443174),(1519,8929287102147990094004),(1520,101716571013289),(1521,842269349196808334),(1522,102816753819818),(1523,118209782366383),(1524,1058442131310518414),(1525,950324398467506198),(1526,819754099772031039),(1527,6899906538516851638414),(1528,86869606842478),(1529,1053962723422486682),(1530,118209245339802),(1531,986406528444915871),(1532,127008761053359),(1533,100617260753046),(1534,792724803412279342),(1535,100066027626524),(1536,96768768680081),(1537,56523923687580201645121566),(1538,96218677321873),(1539,963870384003596350),(1540,57179973746735),(1541,65288746528713412862705809),(1542,1089990967195295774),(1543,4353895519991332724758),(1544,50583373881369),(1545,968390481540219023),(1546,990912328639144093),(1547,15638143144),(1548,15638143161),(1549,1094503917571219657),(1551,7600878300365559554063),(1552,1058448728514674833),(1553,4353827965996922167366),(1554,35737886384160),(1555,50583642505248),(1556,8670996655768945770638),(1557,927827294809628700),(1558,8043298378478862778432),(1559,100617126535310),(1560,4353895520541424107599),(1561,515045623493308057539496787994),(1562,85766202204185),(1563,127008760987814),(1565,4464643538427194843158),(1566,14831779872),(1567,824246703410593945),(1568,8707921672960638042284),(1569,101167352111263),(1570,114363102257303),(1571,644048833722179610),(1572,133056342933609),(1573,1035888392803975216),(1574,828762948696924319),(1575,98967590600824),(1577,113811266068646),(1578,8043627195683057156252),(1579,1053962173465280654),(1580,129205167063215),(1581,1099011914909573335),(1582,15089733908563597959195),(1584,128653330300961),(1586,68916852234211894783967389),(1587,391843957598208031),(1588,1094478076094898346),(1590,8412557571909225906343),(1591,69823878640316744065187990),(1592,113811198918822),(1593,118209849516198),(1594,126454441304094),(1595,8486430102296889712670),(1596,16241279009),(1597,8375664084311025746090),(1598,806192165813674015),(1599,102816485359770),(1600,819743103312715800),(1601,1053941280395296874),(1602,3357663238223441420305),(1603,927840490828922958),(1604,8486430115490425069607),(1605,128658296397871),(1606,914291202865094670),(1607,981870484633411611),(1608,481917598943272974),(1609,6174736416),(1610,4058499894839288782865),(1611,15436914807),(1612,128655343706227),(1613,8523413694331284480198),(1614,517946396499173398),(1616,1035926881885814886),(1617,2398324445156013711374),(1618,1035927977906790439),(1619,67078129041470),(1620,8966144560948835467414),(1621,544971292194103321),(1622,1094503914618151085),(1623,299617156619161784526542594073),(1626,8412557571909225906326),(1627,355810761995763743),(1628,6174277649),(1629,7932942225992777457819),(1630,128656685785135),(1631,101716705263788),(1632,62870562861605474578579596),(1633,65289927034742093155786766),(1634,463918595744325646),(1635,4464648029931456340016),(1636,644062579161038879),(1637,117657945374752),(1638,96768768680078),(1639,644064778452729887),(1640,13825605713),(1641,824254949747793983),(1642,126456051982423),(1643,851247953900666912),(1644,842269349196734606),(1645,113255603765280),(1646,968370137823649937),(1647,95667712679960),(1648,824254950418817166),(1649,6715006691184377847834),(1650,33247747701406211737231398),(1651,133056612221051),(1652,8523219956523910791200),(1653,127008761110703),(1654,1000292125438272179209521856541),(1655,50033148035101),(1656,8633778846318163853344),(1657,544971292731105312),(1658,15369650290),(1659,1089999766509543502),(1660,62266395036612806949855264),(1661,59378930032687),(1662,1053962173397557326),(1663,819734301381173264),(1664,927820692370874383),(1665,133056612311163),(1666,14831714336),(1667,2398355983549021290525),(1668,4538254852343782957082),(1669,100066028085276),(1670,8043744286519219970071),(1672,6863008500583537827867),(1673,55617266144289887205113992),(1674,8117382631936224346265),(1675,69519949783159397037760543),(1676,133054732361806),(1677,26297051454946046162239519),(1678,56826413405859704702500895),(1679,1089999763288317982),(1680,1058466322714157231),(1681,128658095661223),(1682,544992735355478071),(1683,6973711525362110013470),(1684,927841584031473721),(1685,6715425585332478287929),(1686,50033080926237),(1688,292766964349526048),(1689,126454441369630),(1690,4058765631409378418702),(1691,36876591447815424607707186),(1692,355810211233259542),(1693,534845109737661303627906728072),(1694,581888342203303770540000665626),(1695,819722209773223998),(1696,10604478497),(1697,119857237172288),(1698,102262836715584),(1699,1026919682966642856),(1700,1089971175985963038),(1701,126456051982451),(1702,8633913994994351669371),(1703,133056611958907),(1704,1089999767046414422),(1705,114905944817711),(1706,1053955574985613390),(1707,4464643547224429158422),(1708,36574359938862523666063391),(1709,1053944575439527979),(1710,119858982215770),(1711,128655343706232),(1712,1053944577990287390),(1713,128657491189880),(1714,1035947769317908582),(1715,1053968771272630374),(1716,1053944579600900150),(1717,7600896314764337471503),(1718,1089973375009251358),(1719,981886983952359454),(1720,698092029250625558),(1721,102266796171322),(1722,117661569572942),(1723,7600878256385832640544),(1724,133055538217083),(1725,10200817695),(1726,86871619674145),(1727,981886983549706264),(1728,1089990966792642584),(1729,981886985562972214),(1730,113259898937422),(1731,981883686357368922),(1732,102264782659642),(1733,810742502202146832),(1734,126451958227008),(1735,599233709255209296725185814699),(1736,644050482989621270),(1737,86871620321313),(1738,119861129699418),(1739,117658214129692),(1741,8670987648569691291822),(1742,1094477526070509711),(1743,1053968769125146726),(1744,1035947773545898086),(1745,8966158069548157657238),(1746,126456320417850),(1747,1026938926433222801),(1748,119310770569368),(1749,1094501717473976503),(1751,16242229367),(1752,1040450275608486038),(1753,1049452525919731854),(1754,126456320352314),(1755,981897980947685454),(1756,968390482211307670),(1757,69823878775441777262977166),(1758,66527366078481),(1760,1040455771018895529),(1761,127007485976746),(1762,85771571306524),(1763,127005942538399),(1764,968374535937319057),(1765,599225242899971096030614863889),(1766,133605361377423),(1767,927820696128970767),(1768,9664077871),(1769,2914864813214439653390),(1770,6862481561285260869664),(1771,128654740144299),(1772,120409073909919),(1774,981870490338172944),(1775,1067478468093370536),(1776,8634112137981370122296),(1777,698125564355272726),(1778,837748703783444496),(1780,837753101829955608),(1782,1053944577587634200),(1783,981886983012835344),(1784,1089988768172007454),(1785,495421800084398097),(1787,279249568330465294),(1788,463918595676708878),(1789,8634040099081110380633),(1790,1040455771018879144),(1791,544998782938046486),(1792,968374536943951935),(1793,963869287847886937),(1794,8929061900173704495227),(1795,1035930177131929702),(1796,102262836756595),(1798,127008022913113),(1799,1040450824223269030),(1800,15436021871),(1801,544971292194111513),(1802,10604445729),(1803,102264782405665),(1804,119855022694464),(1805,68916852360328629752225946),(1806,1089990970416521294),(1807,115458788237401),(1808,806211407468380186),(1809,133605092925618),(1810,133056611442752),(1811,119859250683968),(1812,927843786075037774),(1813,113260301500449),(1814,120410617389210),(1815,126454441230369),(1816,981886983952359457),(1817,66497856869826268782346380),(1818,121510732693532),(1819,824246153520562329),(1820,128658296397888),(1822,549504032906395695),(1823,65288783368158364753363089),(1824,1089999762885664792),(1825,1089999768120156262),(1826,1053968767246000158),(1827,10470162465),(1828,15369224225),(1829,71032804604059206840533146),(1830,73148683042801838890270862),(1831,8966158060200966676649),(1832,1053956124741918895),(1833,47758178229947552298696734),(1834,68915671633582329186009230),(1835,8080642281021287686286),(1836,8929210538203599462559),(1837,1089990971021189270),(1838,65289853522512868277403784),(1839,8929291605748087439565),(1840,96218677297201),(1841,8966171583096624423118),(1842,1053967121334788255),(1843,88515048570927),(1844,6715299425711926149152),(1845,118761685901471),(1846,8634058125027982229646),(1847,837748699890663473),(1849,1058472920723611790),(1850,15772459210),(1851,65289816399338940839149704),(1852,128655075237994),(1853,4949509651067026421044859769364655),(1854,1089984367172452384),(1855,4058644027621698297887),(1856,126457662595150),(1857,680079280008585230),(1858,128649974259743),(1859,119857371365409),(1860,113259361976353),(1861,14026506272),(1862,1053921484755968033),(1863,128653464518689),(1864,128653061865505),(1865,837756952133451792),(1866,114912791191752),(1867,50582837010463),(1868,10671570977),(1869,128656685785152),(1870,67078129041467),(1871,126457662529600),(1872,549499634591449143),(1873,2398355983548685738001),(1874,15436013632),(1875,15705161839),(1876,14026473504),(1877,119860592590929),(1878,67078128648239),(1879,1089938187684266046),(1880,549504031027347503),(1881,6419876808651683659807),(1882,1026938926232314009),(1884,67078129016894),(1885,15504023778),(1886,1892581),(1887,14563377184),(1888,495439394417811470),(1892,8523373161384681029832),(1893,73148129640483477639356573),(1894,8633923006042299809964),(1895,549504032637960239),(1896,5313126211824027959310),(1897,133055537700928),(1898,15052993573043837698114),(1899,2398355985747708993553),(1900,1040455771018879146),(1901,102258474164279),(1902,819702965232459799),(1903,85769960300575),(1904,549505682375368766),(1905,1089971173032583200),(1906,644071375254192175),(1907,119311039037584),(1908,950326597691981850),(1909,66526628208672),(1910,95665699864638),(1911,4538178291700880195598),(1912,37177383831479907757850655),(1913,10603716663),(1914,8670987639217332027440),(1915,8929188004258516697120),(1916,66526292598816),(1918,120410080764061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76c76988d913c9 0xc46c085b30406 0x18c2c880810dbe 0x53e09b81328103) (w 0xc4031859111b1 0x80c0ed8ed3184a 0xc604082870b66 0x1ba040c4df0995)) (q (w 0xe9c092406f80e2 0x16cc10181db008e 0xfaa092c031181a 0x80c0ed874d0522) (w 0x1b7c76980310b66 0x3872115c0630b22 0x1b41d183a7073e 0x16b45158a0484f7))) (q (q (w 0xf962d9811e86cf 0x8640a085b30f69 0xd9c5ea874687d7 0x191c6c08e1d063a) (w 0x49c04b83a704f6 0x8ac60683e50f72 0x10840188e871da6 0x9ee03185910e9a)) (q (w 0xec3238bd50455 0x11c70e80630b22 0x30342d9820303b6 0xe2c65a43678062) (w 0x35e41b384ad176a 0x1644115874519ce 0x8ac054836780c6 0xfac6c0427b84f6)))) (q (q (q (w 0x16cc10181db04f6 0x1d347698031181a 0x222213dc0630b22 0x80c0ed8ed30432) (w 0x16440188e870b66 0xae42d543eb80c6 0x494287846107e7 0x2ce470e8cfb091e)) (q (w 0xd9c09482390f52 0x1cd41f58d81015a 0x8ac10c8e8704f6 0x1b40188c0d1da6) (w 0x16443a2820303b6 0xc62d98d7900c6 0x123c08e83591555 0x16aa031c0470c42))) (q (q (w 0x248450f82dd0a32 0x11cc75a884480db 0x8e43d4806d024b 0x61c05680310252) (w 0x5c0cf84ac8407 0x2b43d68407137a 0xc6c25689bc8457 0xf1c115860b14da)) (q (w 0x64308822b815a 0x164c3788203123a 0x16cc031873119ee 0x80e0188187024a) (w 0x16ac0f58ddf1715 0xa743d481811226 0x9ee05685f7053e 0x1c14284b100d9))))) (q (q (q (q (w 0x164c54786ed0456 0x38943828713074e 0x8ae0c380ad0062 0xd9e0bd829d1969) (w 0x1b40e482dd0581 0x24841b387a90302 0x8ac1018d1f1ada 0x16cc092827b03b6)) (q (w 0x80e0c380ad0062 0x381403181cb03b5 0x340c395869f0a12 0x12e40bc817d097a) (w 0x8ae01885b302fe 0x61c056806d133d 0xa7c5e8818080db 0x18c0ed85f7050e))) (q (q (w 0x1ea40368e2519ee 0x61c09280ad0b66 0x8e413f427b8062 0x1b468f4367853a) (w 0x4941b387a904f6 0x2b411582030062 0x2bdc256406d830e 0x14642d581e10a12)) (q (w 0x61c05687a91c0a 0x2a7414f829d1a9e 0x8ac092820300da 0x16aa036c1870062) (w 0x3b2092c4730a2e 0x49428582bd0066 0xc428b898306c6 0x4943d687a4824b)))) (q (q (q (w 0x101c51b41258f52 0x26f42778459095a 0x1eb4217847306c6 0xc409281770f4a) (w 0x80e20d8af2824b 0x33dc1d3822b9986 0x4962d78037024a 0x27bc37484a10dcd)) (q (w 0x9ee2d983030522 0xd9e107821917f9 0x29b400a8e4304f6 0x80c20b831d0b66) (w 0x9ee0928e2519ee 0x108455885410b15 0x12f42d543eb8b5a 0xbe408f43f9897e))) (q (q (w 0x11260188ca6888f 0x329a244c783194d 0xdfc01a44cb968e 0x1dc0f181ce86ff) (w 0x140e10c869289f3 0x329c2a0c2eb0231 0x16c61a78e948b23 0x171609b80731585)) (q (w 0x142224ec49d0ce5 0x15ac653460b8396 0x18c62b687c68c23 0x18e60d688b30301) (w 0x1cd608a8ef30241 0x12723a5c2e90231 0xb9c35e80cf01ca 0x9d613a82c28f6b)))))) (q (q (q (q (q (w 0x9d407587b50d8d 0xb9c35e808f0d8a 0x1ed63da86c484eb 0x1af407586c71976) (w 0x15c5cc47b785ce 0x1b4413a87b710bb 0x2945a042758d86 0x1edc057891e8f6f)) (q (w 0x1ede17386bd05be 0xaec363844b0f69 0x1af413a87b701d6 0x9d636886c305ce) (w 0x31a23dac85d0d85 0x64c25589f30f3a 0x25c413f819f002a 0x3ac35980af00ae))) (q (q (w 0x9d411f844b0f6a 0x1aec36182e70d7a 0x150413ac74b07fe 0x1d2c25383fe8897) (w 0x1af405783fe8d7b 0x6c412881808d87 0x66410587e7050a 0xb9c37c805b1886)) (q (w 0x17c15f8c4c8f3b 0x3940b4819918e2 0x1b0c42f81330f3a 0x112c1ff805b0d7a) (w 0x7441b280f08d87 0x1e7415f8bfa8f3b 0x16c42f8199041a 0x57c11180711296)))) (q (q (q (w 0x30bc057805b0266 0x112c1ff805b0d86 0x2fbc37846c38d7a 0x1b0c22586bd05ce) (w 0xffc02a83ff026a 0xffc35e80af0896 0x1af608a89fa8897 0x1b0e653844b8896)) (q (w 0xde61d08379073d 0x1e7609b8a531585 0x1ed600a801312e1 0x126a3dbcea9073d) (w 0x22d60c388898842 0x200c26c899b09dd 0x115c2d08b12916f 0xdac25589970aaa))) (q (q (w 0xb7c07748d7847e 0x1acc2828c69058e 0xe8445b88d711c2 0x2bc005839f06f2) (w 0x1ed411f8011016a 0x2f946568972916f 0xa140c98b190a0a 0x92c2aa48d9847e)) (q (w 0xe8446b84f111b2 0xa14006819f06f2 0x22de3da823f116e 0x3b3246bc00d1b39) (w 0x15942d089631caa 0x329a46cc23f0aaa 0x35d415388b31bc6 0x3a9c46c84ab1006))))) (q (q (q (q (w 0x24c395823f0896 0x1984382814112e2 0xb5461281da9007 0x198434b81411006) (w 0x25c405480b5015e 0x2c6414387b50896 0x204a401c70511ae 0x321a46ccbe5037a)) (q (w 0x1c1422588d9195a 0x76c0c981831632 0x200c0cf876f0332 0x250246cc44b116e) (w 0x15542ad87331d02 0x67c39688d90956 0x2c6414388b71006 0x112c4094803847e))) (q (q (w 0x293434948d98a4a 0x25cc428490385fe 0x25dc0f0863910a3 0x2c4c12c81ad047e) (w 0x18e611f827f050a 0x19aa48fce130e65 0x4f40a586a3187e 0x5ec498414b826e)) (q (w 0x251e2d988e69263 0x61a4a8c4611dd5 0x254050866d1d6a 0x31e41f2495f861e) (w 0xe7a1f2cd0312be 0x33dc32783290fbe 0xf9401b80470076 0x18b21f2c3111a06)))) (q (q (q (w 0x3ad47208765126e 0x147249bc30f1a06 0x61a4afcb2d1262 0x2edc7214937926e) (w 0x76c2578187126e 0x2b9249bc5b307ca 0x31246924997833a 0x12bc4cb8e250eca)) (q (w 0x24dc2d983e503b6 0x83c1d1837087cb 0x164105839f09b6 0x25421b8c5af0332) (w 0x24de3b28d5118f2 0x293408e809d0945 0x1c8435b85b319da 0x76a4cfc7650ea6))) (q (q (w 0x1a1c067899f06e2 0x1f84765845b0652 0x35441e88e25126e 0x31e467384af0b66) (w 0xf943748311061e 0x18b472143719a9e 0x76a1f2c4af176e 0x389414d83e51c26)) (q (w 0xdc475a8e410eca 0xc3c63c8d030b66 0x20dc190816886e3 0x12400783690822) (w 0x2bc097813500ae 0x5ec12143e581d6 0x246249bc9d1039e 0x10440518c451c5a))))))) (q (q (q (q (q (q (w 0x2fdc09a813107a2 0xf94568893700aa 0xc441b886a501d6 0x353c6818ce7061e) (w 0x245c46085aa86e3 0xa4463c85b311f6 0x340c1b888451c4a 0x347a1f2c76519ce)) (q (w 0x33c07589178c2a 0x339c63c895f07ca 0xf966a78d510dd2 0xb7415e8c051759) (w 0x235406789169233 0xc5459283d10822 0x211463c8d4f07ca 0x1ba46738d0306e2))) (q (q (w 0x24dc56843e59aa2 0x31e4771491781d6 0xb0a49bc5b303b6 0x49247fc8ff0b42) (w 0x83c336820b0fd2 0x390c14883030c5a 0x2eb45db8765031e 0x389447f85ab05b2)) (q (w 0x20cc1be81c517ee 0x12bc2d9845d15a2 0x340c1b8884518f2 0x24dc1f286e919ce) (w 0x24645ef41259a9e 0x19b4055827a91ff 0x340c5c38e430c5a 0x246671286e90522)))) (q (q (q (w 0x1d9448c8bb709d5 0xf941b88c79095e 0x339c6a780eb126e 0xd7c1d04125824a) (w 0x494275c0590666 0x49649b83e519ce 0x8843f48da70c9d 0x38941488303041e)) (q (w 0xc6c1e38765133a 0x1ba41f28937024a 0xdc44228c790b66 0x256a092cce71a06) (w 0x16aa1f2c0b5078e 0x33846a382d90ace 0x354421087a10c9e 0xc6c28e876507ca))) (q (q (w 0x7146738d03108a 0x1640cc820b18e2 0x13ac59243e59a9e 0xdc44228c7907ca) (w 0xf960928ce71a06 0x66472a806d1825 0x31e45f3823907ee 0x2d42fb8e59062a)) (q (w 0x4946738d0306e2 0x9f2036c3e51a9e 0xb6411c85ab04ba 0x347c522864f11fe) (w 0x397c58080eb06b2 0x211418a806d0822 0x353c6738d0306e2 0xf9467b81250332))))) (q (q (q (q (w 0xf1c77c8d5080db 0x31e418d899d0eca 0x339c6818371108a 0x1b603683e519ee) (w 0x354a1f2c0470251 0xd7c3e689671892 0x225c54e4567964a 0x1ac02884110f4a)) (q (w 0x3ac0578135149e 0x33dc1d3833d0d4a 0x12bc71282190ace 0x339c6818371108a) (w 0x1b40ed8d4f024a 0xac68f40518b66 0x353c67b8369080a 0xc6c2d9806d03b6))) (q (q (w 0xdc442280511c4a 0x3092015cd0319ce 0x4c00a80518b0e 0x193c035c04d073e) (w 0x76c63c83a30762 0xac71285b300da 0x28a46244125824a 0xac0928c0909ba)) (q (w 0x1b40ed8e250432 0x390a015c4af0b66 0x5dc0c18185186e 0x12bc11782430c26) (w 0x4962478cf680db 0x347a1b8c6a91c81 0x339c0a5813d01d6 0x163c16f86851c4a)))) (q (q (q (w 0x23ea0a5cd4f0056 0x320a2b3c311078e 0xac2c782dd1242 0x52c1b88d4f05b2) (w 0x1d8c71282c90b66 0xbfa0a5c02b0b1e 0x16cc3b1829102a6 0xb7c3428e250592)) (q (w 0x163c0a586e71a9e 0x16cc595414b8056 0x347c7428c2486e3 0x339c37389170522) (w 0x16cc0ed87631a9e 0x1aa6015858f1c4a 0x36f405a8da70c99 0x340c25787cd1c86))) (q (q (w 0x23ee015858f0ec6 0x1352031c5b300c5 0x137426f8e43033e 0xac2c78763095e) (w 0x19341d1806a89ab 0x108426a87a11812 0x18c39788fb1aa2 0x8643b18ce71d0a)) (q (w 0x18e015858f1c4a 0x12c40e781e50b55 0x3ac4ed88d50586 0x76c35480631a3e) (w 0x52c6a78ce70b66 0x1356075858280d7 0x12c42d5837d0a39 0xb0c22d845d038a)))))) (q (q (q (q (q (w 0x6c43f446a9858a 0xafc641827d050a 0x2a7213ec199038a 0x2e2c106820f153e) (w 0x135468f8e8504fa 0x163c71285b30332 0x52c03586a90056 0x378213ecce71a9e)) (q (w 0x16ac4af84eb04f6 0x61c5db8d030f52 0x1b9c68f829107d6 0x1d8c07580e91a82) (w 0x1aa4257827d1c4a 0x339c6a7814b00d6 0x37823d4c02b0b1e 0x61c5db87a90156))) (q (q (w 0x1b9c68f829107d6 0x1ac354827d01d6 0x52c6a78ce7095e 0xac2c787631c4a) (w 0xb0c04a8d7080d7 0x16cc75a82431c82 0x2114239814b1a9e 0xa441f581871a06)) (q (w 0x11dc34281530dce 0x38943b18ce700d6 0xb0a13ec02b0b1e 0x9f468f80eb0486) (w 0x9f60a58d4f19ce 0x54c23080590249 0x163c67384770d0a 0x1e82092ce250056)))) (q (q (q (w 0x248432680b511ba 0x8346a382250bee 0x664092820b1caa 0x54c6a78d0304fa) (w 0x339c03584770d0a 0x496712802b0b1e 0x3c6c78321054d 0x4d45a08175153a)) (q (w 0xb0c07580af039e 0x18c68f80eb13b6 0x11cc0a58d4f1a06 0x4940ed8ce700d6) (w 0x33cc37340638b66 0x54c09281db00c6 0x16cc03584770d0a 0x163c3b18e2519ce))) (q (q (w 0x376468f40638056 0x353c67381370292 0x1b4766406b9c4a 0x1d8c0a58d4f03e6) (w 0xac2c786e702f6 0x1d8c47386e680db 0x3894015858f024b 0x254720427d8b66)) (q (w 0x61c59c8a4d04f6 0x347c3f4804b07d6 0x340c67380cf01d6 0x19343b186e70522) (w 0x163c13e820f0442 0x1b40ed8d4f0056 0x16cc712806300d6 0x1dc4064816484f7))))) (q (q (q (q (w 0x6c09a807700e6 0x11dc3f4804b006a 0x22cc12a8473108a 0x193413d82c30d52) (w 0x76c13e820f0442 0x340c67385b300da 0x163c712814b1a9e 0x1ac031817b0056)) (q (w 0x35444ca8e408057 0x3ac68f8be70ef2 0x8e41618ecd019e 0x18c0bd806b0056) (w 0x52c6a78ce70b66 0x1dc00c81648057 0x2a04351406380f2 0x210c035c187015e))) (q (q (w 0x19ac4e484ab1b56 0x283414e825d0e22 0x16cc5898ecd019e 0x2c62036c17b0056) (w 0x1b6015806d04b2 0xa1c14f8a410cd5 0x16842aa40798b66 0x1e446681950956)) (q (w 0xb7c3888c830d0a 0xb24036802b05ba 0x52e58c802a80f3 0x25c45f3806b0cd5) (w 0x320c0c6829f0e22 0x1b42d981c5141a 0x1e458980cf18d2 0x2a04388406b8056)))) (q (q (q (w 0x1cf433580cf0b66 0x2bc35180b50152 0x200a0cac02b1626 0x60c0de85af03fa) (w 0x76c634819512e2 0xac03c85b300d6 0x1acc5e482a684f7 0x1a8c075819f0956)) (q (w 0x1b40ca897104f6 0x1ac76681751626 0x2c64015807918d2 0x534481406b8056) (w 0x52c2d982c9050e 0x33c05480af05be 0x24c0158c6912ee 0x16ac476851c80db))) (q (q (w 0x73c2558e7b10e6 0x5ec0bf85651596 0x1e601587b502ee 0x82c0d888511ca9) (w 0x52c13b81cf032b 0xaf403c802b11ae 0x52c4b1806d016a 0x12f46ef40798152)) (q (w 0x27440f0819484f7 0x235c03c8b131166 0x1b40a582770056 0x1e6428818080db) (w 0x7f20cac619054d 0x1c520f0c5af0b66 0x61c2e28c250ee6 0xb746348dd703c6)))))))) (q (q (q (q (q (q (q (w 0x664003818103b6 0x2e5c2ad84bf11ae 0x16cc69185550c32 0x25c40d682870b5a) (w 0x78e0a5802b00da 0x31a45f282dd1b0d 0x76c0f0880283fb 0x6f434d81830b66)) (q (w 0x52c4b881ad03fa 0x1ac2ca802b00da 0x12ac56541e183c6 0x6b40e2819b00f2) (w 0x52c015806d12e2 0x6b40f181fd03c2 0x16540a5806d12e2 0x6520f0c02b00d6))) (q (q (w 0x7f469186b31792 0x18e40d681e101d6 0x16540a5806d12e2 0x1c42035c02b00d6) (w 0x25ba036c6ed0b2e 0x656200814b877e 0x10020f0c421030d 0x25e04b81e38b5a)) (q (w 0x1ac4358add0055 0x155c20d896c83fb 0x158c1e5855684ef 0xc860a4806c84fb) (w 0xfae31e85970c99 0x357c20d81fd03c1 0x16b42c541fd80d6 0x283c2e2c2870a3b)))) (q (q (q (w 0x19ae0fe806b1abe 0x100239ecd230509 0x7f42d6873d0126 0x155c1e687c9077e) (w 0xac435866b0ab6 0x17143f141fd80d6 0x357c2aa81e10ab6 0xac43581fd172e)) (q (w 0x78420045c580d6 0x15641df8d5f0b5a 0x21ac0fe8b970f92 0x1ae2e2806b0056) (w 0x7f6435827d0055 0x35846f68b9107d5 0x1b4190815902b6 0x19dc2cb86848643))) (q (q (w 0xbc58f83688b8b 0x19ae16f8af086d3 0x4dc3358dd91a81 0x1a4c09d863e8e7b) (w 0xc8209dc3870cf2 0x1654630473d8e7a 0x165474747858f0a 0xc843c283531d0e)) (q (w 0x9d40ed43218e7a 0x1cf605c8d7a84eb 0x187a3d4c5311cfd 0x148c760461f85ea) (w 0x1f8e1878eb48f93 0x204a428c1411945 0xc642b3481385d6 0x239e4f0844a8acf))))) (q (q (q (q (w 0x236a17cc2f903f1 0xbdc52648db8a5e 0x9e615f827891db 0x124208dc2e70235) (w 0x45448842f785ee 0x23ee1738eee8923 0x21247fc11914b1 0xbac5d540858a5a)) (q (w 0x1f8e18987e29207 0x1242409c5251025 0x46469f44918286 0xa061a882809223) (w 0x12aa481c9030239 0xf345cb8419066e 0x185452681870126 0x245e190802b0b66))) (q (q (w 0x24661df8b571465 0x24de16185a908b5 0x2f1a4afc0591999 0x237420049958146) (w 0xefc1fb85ad133f 0xb0c01585a10aae 0x1c424f0c1350126 0x1544f049f39c32)) (q (w 0x82c0da807893c3 0x1540ce84d90aca 0x27d6015875b0aae 0x1fec0da85650301) (w 0x136c26c80550aae 0x16543a28747033a 0x2b8c67e831f13ea 0x279c200831d077e)))) (q (q (q (w 0x16b40e28d63084a 0x3ac23d80990056 0x23ac4f949f580d6 0xfbc23d89f50582) (w 0x1ac2d989e101d6 0xa540ca48eb8642 0xac2d68d63084a 0xfbc035847b0132)) (q (w 0x3ac57689a0832b 0x656475819513c3 0x654075899513c1 0xb2459589f291d7) (w 0x11ec19085b30586 0x27864758d6300d6 0x27d6190859519e1 0xf3c229831509f5))) (q (q (w 0xa444b6802b0aae 0x278415e89f30842 0x1ac23d83f70b5a 0xaf647581c51ac6) (w 0x245464185951b0d 0xb0416e82d900aa 0x285a15ec8eb057a 0xd4c190842113ea)) (q (w 0x16cc0ed806b08f6 0x358c0ca82bd1722 0x65647589f311d6 0x228215ec5950eb5) (w 0x16cc461445381ce 0x43c1b4878089f7 0x39c23b815d106e 0x2dac1f5436982ea)))))) (q (q (q (q (q (w 0x357c55780211143 0x16cc5d881db02ea 0x841a684308043 0x1ac6b48321018a) (w 0x812010c1fd0146 0x76a461c055031e 0x5841f588c316d6 0x335c1b480910042)) (q (w 0x16cc0ba81d109f6 0xa440fe886b0642 0x860358d691abe 0xda66af81611141) (w 0xda40618a430121 0x367a1b4c0a310d6 0xd2c00b819d1032 0x2440f080c90862))) (q (q (w 0x21ac1fb805508a6 0x76a1a5cd5f0146 0x84150834b06d2 0x7f41fb83210b66) (w 0x6546b48d5f0522 0x1e5c1f5402180d6 0xc842d980210032 0x357c0358d690522)) (q (w 0x2bcc6aa4021832a 0x83c42481da83fb 0x7440fe8303184a 0xa440f0802102f6) (w 0xfdc19085b31abe 0x860ca806b1ad2 0xac2d689190801 0x35a46f6828f0132)))) (q (q (q (w 0x6546fd8d5f00d6 0x78a010c3f70042 0x165c37741e18842 0x8403641e38e3e) (w 0x18543754021832a 0x25e2128096832b 0x358405083bf03c1 0x7860358d690042)) (q (w 0x7842ab855b0ee5 0x1b401585ad0522 0x7866af806b1ad2 0xd2e16e82d912e5) (w 0x1ccc32887df1135 0x4a401b80470076 0x1646d943698eb2 0xcd440789d9036a))) (q (q (w 0xd2c55688a489f7 0x2440b380cc8ee7 0x5dc00e81b1044a 0x237420d820b0ee6) (w 0x1dce255819d07ee 0xc02581671ced 0xda40ed87730016 0x155433588dd0956)) (q (w 0x7841fb83210b66 0x1bac01086a70eb2 0x358c1e5871500d6 0x34723b9c02b0836) (w 0x1a9c37587730b42 0x784010832100d6 0x1a9c55886ea8ee7 0x1dcc1df802100d6))))) (q (q (q (q (w 0x228655886d68ee7 0xc3c4ce800d0fb9 0x156425584d9068e 0x30f41a383510056) (w 0x158c6b187590642 0x6ea1a8c41b0056 0xc8455448c3803a 0x1ac37580210d4e)) (q (w 0x1dcc3ac8d63108a 0x26742308e9691d7 0x358c38a80210d4e 0xe34475830f0ee6) (w 0x13ec1b481da91d7 0x156425583210b66 0x78447587330056 0x158c01086a70e2a))) (q (q (w 0xda601587730aae 0xda4210832115e5 0x1dce47e868e8ab3 0x2bca475c4210801) (w 0xc8457f48fd908e 0x254248cc06b0dae 0x24644ecc3690642 0x246403588a09233)) (q (w 0xda2450c3690842 0x2bfc20049198842 0x1ac36d80a10b5a 0x156648c85590642) (w 0xac2d6814b1561 0x18ea0a5c91906d2 0xe8c1d889e1967e 0x25b42aa84ab0f72)))) (q (q (q (w 0xda403585ad0296 0xac2ac89191142 0x297c0268b4c8297 0x126c09383a30c76) (w 0x214c13e814b0522 0x22841b4832100d6 0x276401585591232 0x188c683855e824f)) (q (w 0xf7419f860308da 0x126c2c6858b06e6 0x14fc2d685b31dd6 0x1a4c21c83210056) (w 0x49c3b9869d0d2a 0xda4210806b0042 0x1a8c2ca869a824f 0x9f616f8d1c8297))) (q (q (w 0x7841908a610d0a 0x49c0a5806b08f6 0x172a19fc5950042 0xa443a186b51a0e) (w 0x16cc015853f0552 0x28414885ad134e 0x2f4463f818086e7 0x16cc0d1821503b6)) (q (w 0x27cc14881e10642 0x1d14035847b06d2 0xbfa0d1c127067e 0xdca10ac5b305a6) (w 0x34410a89470346 0x7841908615019e 0x27cc035847b0522 0xcfc010814b06d2))))))) (q (q (q (q (q (q (w 0x9f433f41a3824e 0x52c0f083210346 0xcfc035847b0042 0x26c44354021824e) (w 0x62426084ab172e 0x172c2f3826b03ea 0x14fc2d685b30bb2 0x49e0158021030e)) (q (w 0x12ac3ad8b971ac9 0x62601081870056 0x47404d821f024d 0xb2416882d3149a) (w 0xc842d982ff0606 0x16b425b811501ea 0xc842d988f2824f 0x11ec1e6896e8347))) (q (q (w 0x61c2d681a3024e 0x49e015806b0042 0x840d1cadd030d 0xb244d841e18056) (w 0xbfc435811501ea 0x106c0f083210b66 0x184c3554127824e 0x1ac093816f02d6)) (q (w 0x2e5c56b84aa824f 0x13cc148847b079a 0xac0358021030e 0x5be1e68a8682d7) (w 0x16b41e6827703c1 0x5ac0158021030e 0x3b341918cfc83eb 0xdf428d838312ce)))) (q (q (q (w 0x840c3850f165a 0x20c210ac86b0582 0x4245008b450ee2 0x214c54982150b56) (w 0x61c2558a890a96 0x16cc460802b0042 0x1342135c16b0642 0x62213bca93066e)) (q (w 0x5ac2d682771282 0x61c01585550ab6 0x7d40a5826b0042 0x49e0b580f5024e) (w 0x62634285950cfd 0x5ba135c86b06a6 0x2e5c255827d8162 0xac010818704d6))) (q (q (w 0x92c6848cfc84d7 0x76c0e781e50b56 0x62416f802b0b66 0x3e406441e590d6) (w 0x3954055801d14f2 0x10ac0c787a507de 0x15942c581810836 0x21ac01585ad0ab6)) (q (w 0x16ac10a84aa803b 0x214c00e802b0aaa 0x7140158021030e 0x79443582df0586) (w 0x6242ca816b0642 0x7d4093826b0296 0x3e63ef88e8803b 0x21ac16f801d0581))))) (q (q (q (q (w 0x760fa81270312 0x2b043f1847907dd 0x214c19085b3003a 0x11ec0158021030e) (w 0x624135814b00d6 0x2ce200ec12703ea 0xac429811d006e 0x52c23c83ef0156)) (q (w 0xc84093847b04d6 0x840c381f50b66 0x22c6a341e580d6 0x58c0398113044a) (w 0xbc3d680c4842b 0xb04161821501fe 0x191c0ed81630032 0x4744d68037008e))) (q (q (w 0x79467e81090156 0xac010818710a6 0x11e41f7818905be 0x9ac0a5886b003a) (w 0xc84093806b08f6 0x27cc00ec1f50b66 0x49e48b869281ff 0x1ac07f86d71342)) (q (w 0x235409341e5803a 0xf342ab81e50b52 0x1b5c0158021030e 0x1b400e806b01fe) (w 0x1eac21b401d803a 0x388c1a88ec881ff 0x2e5c255855703c2 0xac0108187079a)))) (q (q (q (w 0x7600e8d63024f 0x23441988dbb0925 0x1f041ce41e5925a 0x1e5400e41f58eea) (w 0x5ac17f421590d6 0x85416489f31ac6 0x49a0b5c3210b66 0x156c0f0841b0a3a)) (q (w 0x61c0b583cd0aae 0x37b210ac02b0042 0x85449b8d69052a 0x49c4ae85570f5a) (w 0x33c0b583cd03c2 0x840c38853003a 0x111a00ec02b00d6 0x8fc43541278126))) (q (q (w 0x323c483406b80d6 0x78601f8df882d7 0x197210ac4dd12f9 0xa6c380424b82aa) (w 0x6d45c4426b8cb6 0x33c178432196ce 0x1c9c07186f08647 0x38c178433f8d2e)) (q (w 0xd466c48af285e3 0xd4e6e8891d05f1 0x28721b4c1c71715 0x3a8434743738356) (w 0x25469c437d8d42 0x4dc0878d4087bb 0x111e4928714886f 0x1b5223cc7730d4d)))))) (q (q (q (q (q (w 0x389c65344b79db6 0x1c54316865c8a37 0x209432a451d8e1e 0x1566350868f0d4e) (w 0x39e22afce530d4d 0x162e6ae883b130e 0x1a4c4fd84790605 0x18fc64286ec8b53)) (q (w 0x23322e5c7090e0a 0x17660c688590362 0x16a22f3c91f0cc1 0x179c02385a98432) (w 0x1b6c4f286608c47 0x1e560ce88bc8ee7 0x1d7a3d5c0f30219 0x1d42296c7330a5a))) (q (q (w 0x229a3e0c7450b2a 0x52a15ec185057a 0x4dc3c2814914a2 0x27ca3c2c9f310d6) (w 0x358c11f847b19e6 0xc4435801d0f0a 0x1641998c5690b3 0x60c3d288c49143)) (q (w 0x8fc23d89f30522 0x21ac00e87851ac6 0x16cc42c81db0062 0x8bc4f98d630c26) (w 0xc400e823f08f6 0x33cc6b1485990d6 0x16cc45081db1183 0x1e144f9823f08f6)))) (q (q (q (w 0x2286018886b003a 0x1e144508af319f9 0x11ea42cc8590836 0xc400e823f057a) (w 0x16ec22f42bd90d6 0x2b0c08f45bb88ba 0x141c13d850c9143 0x231608c8ca684f7)) (q (w 0x16c1ce8c451279 0x5a416f86a891e7 0x22f441a807108a2 0x217c49c80130fd2) (w 0x22f2354c05b11e6 0x1aa4075845712a6 0x38b40b446a980b6 0x265462287e900e2))) (q (q (w 0x3a82483c85f104e 0x67436b870f1c72 0x46403688bd0332 0x245e48380eb00b6) (w 0xe243eb83a31a09 0x245e02d8137122e 0x4400988e11179 0x3ac48b88df1233)) (q (w 0x329a483c05b120e 0x238435449179c72 0x16c42f89950026 0x29d459746a9920e) (w 0x8b40bb81b10122 0x1c40b483a31132 0xe8400a820b0fce 0x39c483845711e6))))) (q (q (q (q (w 0x1aa409b805b01d6 0x4cc07589188d53 0x1aa602d86a90262 0x1c4c15b822f0d65) (w 0x14143768e27173e 0x83416a8707037a 0x20d41ac80110162 0x4c406786a90e12)) (q (w 0x4cc009805b0266 0x14ac74e47e780b6 0x241e117884291e7 0xb5248cc5210e1d) (w 0xdcc116491f802a 0x1b9405086a0926f 0x1b542c986e89273 0x5e40be8e04927b))) (q (q (w 0x164c389494782fe 0x166437c49538dda 0x264334495d8e8a 0x26661884010dca) (w 0x4ca4b7c3a70e09 0x25f609b80a30006 0x1dac1b78307071d 0x389c0ac8d7e871f)) (q (w 0x2ac42018938935b 0x281463b8401140a 0x1c042cc874c8807 0x154c28084589273) (w 0x146425e81810aca 0x276602c80fa9363 0x1a9a4fac15d1399 0x2cc505c6550536)))) (q (q (q (w 0x20f6143827f107a 0x68e20d84210345 0x28361118225177d 0xac6534a0f9806) (w 0x35245f38df09427 0x5dc5074a17994e 0x28760ce820c941f 0xffc1318565142d)) (q (w 0x98c14e89c484c7 0x98e0a5887107fe 0x52c13182391389 0x21c404583ff01d2) (w 0xac30842639a4e 0x98c45286a50c23 0x1a7c1ff88710d4e 0x4461042639a4e))) (q (q (w 0x7cc3c58be50186 0x1a7c01182630552 0x284a011c08b1a4e 0x93c3fd8d330c32) (w 0xffc4388b8b0096 0x2c52011c02318b2 0x2efc131c04b0032 0x283c6a08023141a)) (q (w 0x1642011c1371c2a 0x14843a743ff8a5e 0x21c628f86fc8f17 0x27ea092c1250e21) (w 0x96c06249c5811e 0x36433b425b8196 0x36664786f501ae 0x1c12507cb470891))))))))) (q (q (q (q (q (q (q (q (w 0x2e8a50bc67b059e 0x18c43874a29893e 0x344436f4a2b9c4e 0xc743fc8bda9467) (w 0x28e614d8678946f 0xb9c4e28b190ced 0x29060ad8650938b 0x2916344815f0ca1)) (q (w 0x171a51cca390ca5 0xa24146821119ca 0x27e04f82308423 0x72118c38d0d85) (w 0xdda361c02b047a 0xd0429e4a598682 0x2986057884294bf 0x4c5ee8b81186d))) (q (q (w 0x12a43ff819f09b6 0x104a533c7f513da 0x2d82538c3c9085a 0x29e6254832b1836) (w 0x29fe32981530cb9 0x834540c01518ad 0x14ec1f64a8780b6 0x2c8c29d831a87db)) (q (w 0x329c2a1890a8a77 0x464454858d0a66 0x1cf4215849b0856 0x13cc36b87150cba) (w 0x1cf629f88f88a87 0x2042544c1350872 0xa7c0b44a9f801a 0x1c3441082dd143e)))) (q (q (q (w 0x225c3d241698552 0x5a44ed482198ca 0xa14141804911f2 0x18e40978811153e) (w 0x72441041698166 0x1972410c70d143e 0x208414f87150fd6 0x18fc1418285025e)) (q (w 0x23e440880b30092 0x3405986391022 0x3044b148219022 0x2fdc0e787a5153a) (w 0x20840b48a890e12 0x204431c812f0e26 0x23ac38a41698166 0x2f6c25488d0839f))) (q (q (w 0xdc1c9838d1b9a 0x12431f83a90b5e 0x4644fc870e9043 0x253c41088d10e0e) (w 0x1c3a410c94f0a46 0xdc41084a91da2 0x37343838049129e 0xdc6e889089043)) (q (w 0x76c0068bd90e1e 0x3c02480550232 0x258e515871491f3 0x46447c86d712e2) (w 0x340078bd90016 0x75444648219042 0x38458485ed02da 0x236c09086af0e06))))) (q (q (q (q (w 0x235c36b80a1030a 0x13c401b8e270b32 0x1c2441086930232 0x2f64387852f0e0e) (w 0x14bc653800d001e 0x1c1c2bc811903b6 0x340078bd90e1e 0x274c46b8edc82db)) (q (w 0x18fc08c81470b96 0x5b402580590e0a 0x5b641086930e0e 0x14bc74f805903b5) (w 0x2a820eac70f0232 0x38c3768b7f0aa2 0x18fc3828629019e 0x1a4c08c804b00b2))) (q (q (w 0x5b455a87091042 0x9ce13987088b97 0x26142f6c4f30a39 0x208402e870d005e) (w 0x3c5ec816d0b96 0x58c2f648db801a 0x19e413988db021e 0x1c2434980cf01ae)) (q (w 0x4242e5882100ba 0x3c5ec88d702da 0x311c3494273801a 0x9cc2f6c1191042) (w 0x37dc1078b0484e7 0x145c2d5854b1436 0x1eb4017811905be 0x6141398d411c2a)))) (q (q (q (w 0x1c3401b88d70dae 0x105c349870f0006 0x3c5ec8ab50016 0x17408c81db001a) (w 0x5b408485cb1042 0x4647528ca680bb 0x2f640ea805d1c4e 0x1e8202ec00d001e)) (q (w 0x174026863f1586 0x2c0b684170836 0x179202ec00f1042 0x2ef44c683a306ca) (w 0x20843498119006e 0x30c20b6c05d001e 0x3312139c5791daa 0x1bb45348273074a))) (q (q (w 0x1c2c24586d712e2 0x117a139c6af0e06 0x33c13983bf10fe 0x1a4c00580370bda) (w 0x1c3c38381d51042 0x1746e68bdb0e0a 0x5b4006800f17b2 0x1f1451e89ee82db)) (q (w 0x106c61883bf0e2a 0x1c1438787070af2 0x156c4a0427397b6 0x2c1c08089b10b56) (w 0x2841df86d708b6 0x15e421089e71862 0x1c3c3838715026e 0x3145ed87051a82)))))) (q (q (q (q (q (w 0x13413980cb050e 0x385409b86931586 0x3c5ec805d1b9a 0x2084005800d0006) (w 0xa743be427382da 0x350423b8272874b 0x5b6410805d02da 0x9ce0c2852f0999)) (q (w 0x1d1c43b83230eb5 0x13544b885c9026a 0x112c2d9819900aa 0x15043668e010e76) (w 0x2e144fd82e70df6 0x15e661487088647 0x26122e5c8890e29 0x126a2f2c04b11e2))) (q (q (w 0x222438345ed8856 0x1b0c60081808eb7 0x1c523e2c8f519b2 0x552410c7070ade) (w 0x454054865d1c2a 0xe342258a1482ab 0x1c441b2844890ef 0x1c4c1c6844b10ee)) (q (w 0x67c6108af490ef 0x147c48c81db0e22 0xe8c0aa88770a4a 0xe3422583a1073e) (w 0xe242244155809a 0x21de026838d0896 0x14640648c0b0749 0x14ec482850707ce)))) (q (q (q (w 0x1c521d2c70d0636 0x1c24243887f8842 0xe5c541865d074a 0x1c4c383879110ee) (w 0x4c0268919095a 0xc7419a83290012 0x55419a89191426 0x1c1c410838d0896)) (q (w 0x259c1ac88c882ab 0x126c38883a30382 0x3ac0ed86ed1b36 0x1c4c1c6844b0d52) (w 0xcd438784ad185a 0x19742118713063a 0x108c3db87071722 0x2e445a081370cba))) (q (q (w 0x55434980af14a6 0x38520aac707009a 0x76a1cbc13714a6 0x92a1d2c8bd11e6) (w 0x92e5298b91026e 0x1bb422585971d71 0x258a243c38d1006 0x6404680c50a76)) (q (w 0x38546a08bd50152 0x1c341c6844b026e 0xe34401824b0936 0x11c43eb424b90fe) (w 0x121c12587108f6f 0x1c341d183b30fbe 0x200c59d851a8497 0xe34225889b1232))))) (q (q (q (q (w 0x13438388210496 0x1b41d2448782aa 0x1bb422584870e22 0xe7c00a838d1006) (w 0x1c1c41081550496 0x1edc0764155809a 0x92e1888c290796 0x113a1d2cecf0e1d)) (q (w 0x112c71e444f81c6 0x121e0368711071a 0x112c2438e5103b5 0x21743494487871a) (w 0x1bb228dc0cf01c6 0x66463881bd1c42 0x6c45c989188f6f 0x112c65387b7045a))) (q (q (w 0x71c02c820b071a 0x1ede243819918e2 0x1c34067851b0af1 0x238400989368a37) (w 0x71c28d87b71c4e 0x1640cc8c710416 0x312a28dc4870dda 0x149465389530952)) (q (w 0xd944b383a31ba2 0xe3422581db1b36 0xe342258eac8af3 0xe3422581db1c4e) (w 0x121e243851b0af2 0xe3422581d5194d 0xa1424f8b5883ab 0x2c00681d511a2)))) (q (q (q (w 0x121c40187130782 0x374460441d5871a 0x2d7c44d84dd0746 0x200c01881d5074a) (w 0x121c1c6844b03b6 0x1c24383882102aa 0xe9602c85c883ab 0x3ac09d89a50d25)) (q (w 0x200c2dd80cf01d2 0xe940ed81d506ca 0x121c31f838d0896 0x245a0eac82102aa) (w 0x200c257802b16b6 0x20840aa848703aa 0x19a0aac38d0896 0x2d6c243c02b0896))) (q (q (w 0xe3440183a5095e 0x15e6075885c8a37 0x12bc0158b5b13a9 0x112c28d81db1006) (w 0x143c49a45c9871a 0x2a723dbc4ad0a0e 0x2d7c4cd88e114ee 0xd944b3819f066a)) (q (w 0x259c1d187b69043 0x269432547b786ca 0x112c0ed87b70a5e 0x3a41c380cf071a) (w 0x3bd21c3c3650b76 0x18dc35082170a5e 0xe8c41084ad070e 0x76c2e4836512ce))))))) (q (q (q (q (q (q (w 0x200c0aa844b0a36 0x14321c3c579071a 0x12b400a80131176 0xd9441088e10b76) (w 0x146e026838d1006 0x13e22bcc3e10189 0x223c24344f99bae 0x200c28d84af16b6)) (q (w 0x27b41c34487871a 0xe1e1c68803090e 0x121e1c6880313d9 0xb140f8810714f9) (w 0x13bc1a5831118aa 0x141414281b7143e 0x20e44b3800b153a 0x2d7c25d819f1136))) (q (q (w 0xe344018b5b095e 0x6dc54e8378820f 0x67c4cd882f077a 0x41a0f8cb5f066a) (w 0x8a40f889670a02 0x200c5ad84af074a 0xe6a083c387071a 0x28120f8c30f069e)) (q (w 0x112c244439b8842 0xe3440184870062 0xe1c1bc836b074a 0x41c54e8a090742) (w 0x315c11c8a228a03 0x1640cc83a51caa 0x146e0f98488874b 0x8b22e4c38d0896)))) (q (q (q (w 0xe9410581c502f2 0xe9602c819918e2 0x14041d285c903b5 0xe3440180310896) (w 0x41e0838487070e 0xe9639d88890ebd 0x287a035c06b0061 0x12ec1418285036e)) (q (w 0x19bc0a086a6890f 0x5f418b80348283 0x8645318e2e8a03 0xc424445c9924a) (w 0x112c1c387f5116e 0x14942244489871a 0x20bc72789ed0c6f 0xe3422581db070e))) (q (q (w 0x226c244833516be 0x1226083804d0912 0x19a0f8c1f109dd 0x1ac0f88b5f0fea) (w 0x12240cc8c2119c2 0x1341c3838d0896 0xe8c44d41f1820e 0x8645af84dd1812)) (q (w 0x122610c8c08870f 0x2d0a39dc00b1171 0x1e8431f47b794ea 0x1f7c56c888290bb) (w 0x640268333130a 0x248c09b89a31c92 0xa7468948778152 0x3141f4806e90ff))))) (q (q (q (q (w 0x79c03a87df011a 0x10c21f4cb15005a 0x2c1c00b808d0652 0xfa40c081931056) (w 0x294c6a08e4910fe 0x1e74026801910ee 0x26921f4c0a9026e 0xf9c2bc42b18562)) (q (w 0x44c0f785aa8af3 0xac435341ef85c6 0x3bac158c6510e02 0xd7c035479d9dde) (w 0x5f46a6482b86c2 0x115c4f5487782f2 0x353245bc7f30636 0x7411d823f1242))) (q (q (w 0x2d0c6fd48b98056 0x32ac6f648bb8836 0x6dc22a8d611172 0x35340c98d5f00da) (w 0xac00e823b047e 0x7411f88ba9173 0xa6c2c688bb8056 0x137c03685ad1bda)) (q (w 0xac00e823f1abe 0x236c14f88c291b7 0x76c45c8b5f1b3e 0x64c1c6844b0992) (w 0x7411d823f1a9a 0x248446d48b98056 0x22e40da8b5f1b3e 0x7411f823b1a9a)))) (q (q (q (w 0x24ac5af48b98056 0x22ec14d88db1b3e 0x357c03685ad1bda 0x22ee015801d047e) (w 0xfac6b081450b39 0x2d6c5ea882f1cca 0x86445c817516be 0xe342258e5103b6)) (q (w 0xac00e823f00da 0x7c1ab459d9176 0x8646a9401f8652 0x20ac45b435780da) (w 0x1ac1ab801f12ce 0xe342258e5103b6 0x137c0ba84ed0956 0x22ec6af859d1b3e))) (q (q (w 0x7411f88b902fa 0x1343ee401f8056 0xc6c19487a107d6 0x22ec1f489671056) (w 0x7411f88b902fa 0xac00f8b650836 0x137c6a9859d0956 0x76c10c859d1b3e)) (q (w 0x8fc0368d5f1ca2 0xe34225802b003a 0xd5e05a895a803f 0xfae3cf843307c2) (w 0x137426f8b5f1b41 0xfac1f4849a8867 0x24e21f5c3a30836 0xfa41cb44338866)))))) (q (q (q (q (q (w 0x61c4448938872f 0x1de40e643e9872e 0x26f428b85510a16 0x13b648283cb0636) (w 0x76c3b482b111f5 0x27641da803700ae 0x13b41c6844b01f6 0xe5c46e81a30de6)) (q (w 0xfac5a183e906ca 0xe8c24d801f0746 0x1f942d542b1872e 0x15c3b4879c89db) (w 0x211407d83b5006e 0x13240ed84ed08c2 0xac42fe81ed0a32 0x112c1cb83e906ca))) (q (q (w 0x61c1d1801f071a 0x3bda0f6c3eb1686 0x15c07642b1872e 0xccc59c88151c96) (w 0xc401982b1016a 0x7b600f83a303da 0x2cec1cb87b707d1 0x76a158c01f03da)) (q (w 0x1461c6844b00a2 0x33843bc823b1a8d 0x1340288c5318e2 0x1444db8d7e80a3) (w 0xe7c0c380150842 0xec46f7804d11d2 0x16b439d82b1072e 0x10cc71389390062)))) (q (q (q (w 0x14600f81ed1676 0xf4c41084ad07d9 0x2d44ad89231006 0xe3402881f11686) (w 0x27244ae4051803e 0x39d41b281ed8062 0x7c02884b9097e 0x1460c18812803f)) (q (w 0x1642158c0ad0bed 0xe7c33d43e98a4a 0x391c5c88a7e87d7 0x1a121f6cd4102b2) (w 0x72c6e144339d72 0x371459f867a89db 0x3a822cec3a3074e 0x5dc4ab47698a42))) (q (q (w 0x1e762c084f48ef3 0x2ffa3dbc5810209 0x444934821938a 0x19cc26a85369057) (w 0x27ec5ff89c50cee 0x194a26ac2e70a82 0x351c4908a390c5a 0x1a24340820b041a)) (q (w 0x1e5c31a48b78332 0x2a7402582870f2f 0x1a0c56783ed116e 0x1e5a45bc4d519d6) (w 0xc0a45cc3ed0096 0x19ea45dc3ed1666 0x19fc0d188e115e6 0x1f1433b85c50b32))))) (q (q (q (q (w 0x83c1b38015194e 0x1a0429087971176 0x22e41f68d0b0d12 0x1f1626a88b71666) (w 0x1a0c0e9c19d03a5 0x2ccc26a88b90f8a 0x23440e947c5916e 0x19ec1d3848883a7)) (q (w 0x137c45d89bb003e 0x76c10c85250d12 0x2ba245bc4d50f8a 0x6dc61b48b9833e) (w 0x2b2c15048c389a6 0x236e4618197179a 0x24444382610aa9 0x19f440486530192))) (q (q (w 0x1efc268831114da 0x1a040c18007002a 0x236c33a84d50d12 0x22dc341882b1172) (w 0x194c73380ca8193 0x19f42c6841b084a 0x134c004833709ba 0x2ccc46d80c909b6)) (q (w 0x1a0c41588b91a16 0x13543e281db116e 0xe9c1f540c98d12 0x32433c42618746) (w 0xd540dc84ee8193 0xc0c2c388ba8373 0xc00283ed06ce 0xd5600386791042)))) (q (q (q (w 0xa1c1418b330cf1 0x136434184df0b1a 0x1c0048d970372 0x1a2433e8421000a) (w 0xa1c1418b328013 0x261aa800887d7 0x2cca1aac4df1a49 0x1a241438a39161e)) (q (w 0x10843d2818689ab 0x137c2c686890836 0x1243cb45878d12 0xfb433e8c670ce2) (w 0x154411f8ab50cea 0x12a400e85c5045e 0x19e406485870d06 0x32425484328ca7))) (q (q (w 0x161c34144338ca6 0x541b344338866 0xfb40558303082e 0x106c2108609030e) (w 0x137c2c686790d12 0x19e21b3c4330d12 0x167424d443387da 0x1ddc0c345878866)) (q (w 0x161c20d84210c12 0xd9c34145878d12 0x86453143678b0e 0xfac0cc86730b0f) (w 0x2a43418a9d04c2 0x28e459984d51412 0x1a2433c8367050e 0x19cc3da884c84c3)))))))) (q (q (q (q (q (q (w 0x19dc5ff854113f6 0xa0a004c00905ce 0x348c57e83371c1e 0x365c34180b50952) (w 0x24130856d1a16 0x27ea004c0c90d12 0x83c1818bff1c02 0xfac61286730416)) (q (w 0x1e9400a80ab0cf2 0x18240c380ab082e 0xfb420d86890842 0x238c09a40c98cf2) (w 0x2bc130c0550332 0x15044fd867306cf 0xfae173867717fe 0x293c33d813716f5))) (q (q (w 0x135605780c91682 0xa1c31a81370f0d 0x294c758867a8b3b 0x1a24343856b0b3a) (w 0x1354075803107d6 0xd9c3398b910c6a 0x1fdc33d459d8012 0x371c33e81f10d06)) (q (w 0x3ac33f859d1976 0x1a1c5c8863509aa 0x309226ac0c90012 0x28e433c83ed87da) (w 0x1356344867909aa 0x2bc26a82610ce5 0x13540578b7889ab 0x15ac756459d8012)))) (q (q (q (w 0x19dc2c983eb0d12 0x126a304c0090d0e 0x182433946359856 0xfb226ac4d50b3a) (w 0xfb633c84d51666 0x324027805b0c69 0x3ac09181348b3b 0xc401585930cee)) (q (w 0x167429a80090d0e 0x24343856b0866 0x2ccc1f580c90d12 0xfb4339867909aa) (w 0x19dc2c985348247 0x1a2400486870ad6 0x14d21f6c3eb0192 0x1a2400486870ad6))) (q (q (w 0xaa064c3eb0192 0x241f680c91766 0x2de2064c67907d6 0x1f3c59943ed8152) (w 0x1a2406482871472 0xffc34140c98cf2 0x15ac33b8593161e 0xa1c33980090d0e)) (q (w 0x19e459986891472 0x245da802a87ff 0x1a0c256852f194e 0xffc58780a9196a) (w 0x1a041438a391666 0x1a2400486870ad6 0x324339867907d6 0x241f584428013))))) (q (q (q (q (w 0x350433c80c90ce6 0x9f440040098246 0x15f40c3857707c6 0x12a413b40c984ca) (w 0x15dc1f1857d030e 0x1062091c2651002 0x61c2d683371dd2 0x3246ae88010afa)) (q (w 0xd6c09a80cf04ca 0x15f40c3881d0e66 0x48c3b187591002 0x9940648d5d0ae2) (w 0x9de2be81870162 0x9f632883ab1a69 0x1ccc13e804904ed 0x1d8c13b803700ae))) (q (q (w 0x1a9c0648d5d0246 0x32613285710b6a 0xc6a091c0111671 0x333c1cf427786f2) (w 0xfae132880084fb 0xffe25c80571b75 0x10ce1208b551c65 0x9de198894904ed)) (q (w 0xa141b982511a8d 0x31a2221c1ff1886 0xc0438944d585be 0x1b441b386e88b3b) (w 0x1c4c4fd854105d2 0x3abc304c2e70dfe 0xac49480308c6b 0xac71e87608ca7)))) (q (q (q (w 0x1cc2338c60907c6 0x19c436846739676 0x19ee00f8ca68cf3 0x1c4c63c8c250da1) (w 0x19f414d87648cfb 0xcf233ec7130cda 0x1b443898219074e 0x118463c8e8a867b)) (q (w 0x2cbc14382ec8cff 0xc6c33f87d707ce 0x1e44470839d0a76 0x86433e875501f6) (w 0xc41b286d10e26 0x13419e87310056 0x170a19ec33d0e62 0xa342e3890301a2))) (q (q (w 0x149419e8ca68cff 0xcf6368860907c6 0x2ef422fcc8d08bd 0x1e1e0558db08eef) (w 0x32e420d84611602 0xd9477a84ad0f42 0xe8c1dc88990a4a 0x1c4c10b867d18f2)) (q (w 0x19e4368833d0c9e 0xddc0ec821a8773 0x32e447b8a5f07b6 0x13c410b83b10f42) (w 0x31e419e864f0cf2 0x86e39086d10e26 0xee410d85310ce5 0xf8c31b86790da2)))))) (q (w 0x19f210dc6d10c12 0x86e10d86a51722 0x193a19ec0a31681 0x1b44304821b10ae) (w 0x1bbc71318f2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787965338231652362),(4,1277980),(14,15704932475),(15,13893034107),(16,128654806835287),(17,6899870500373311791134),(19,6044430440735662447284741625708582),(21,16242262139),(24,16242131067),(25,133053390495867),(40,91813583380522),(46,1094503916698198080),(47,12416393279),(49,62870636585529175610343564),(51,1053968764830138430),(53,128657491681403),(54,128655343706176),(55,66498631664601462463430801),(60,1094473677444317352),(64,4464607518426269147183),(66,18943588250980033960444703679491620898),(67,34456821090472030252523530),(71,118209916428351),(75,4538444025521720516633),(76,569507429804409063629130448975),(79,35666521691356002297102355),(99,564567458592767445992035500180),(100,7986405406),(108,8043618172539943247899),(124,1026938926769234065),(125,1058466322848489614),(127,8006855318472157102278),(130,549504033107746863),(131,963884132261617808),(132,1094496220117393614),(136,48383813754905),(140,524351),(141,33248854650187263668125727),(142,279240771163602958),(143,279240771163570190),(144,279240221072211982),(145,1026938926433362062),(146,8633895939906529001504),(147,680069384403935246),(148,463043376429896875759546654734),(149,720663361889706129),(157,86871888756769),(160,711652312061845537),(165,1053962170176331806),(166,86871888822305),(167,87421241901089),(170,117661637206080),(171,10201727009),(180,7932942225441410990144),(181,8043618171432042995739),(182,133606434529344),(183,1094501717742641302),(184,194621209395299),(185,14905419600110310195234),(195,1753174),(196,1053962170042114076),(197,5963300801112129927959924936359976),(202,6715155322616464793626),(209,133605360607321),(220,1908873),(223,8671010159970154307726),(225,13282196222757367775272),(231,531472590288977942),(233,15503999151),(234,1058463574069272640),(237,11677450286),(240,463918595676954641),(241,128655343706179),(242,8523422707028097401039),(244,62871669612204502599975048),(246,9003042556544374202491),(247,9003001995006777204884),(248,117661637238967),(250,8744783628215493673102),(254,8634004070282144972832),(257,14563270688),(260,1058448728514699406),(264,528136512374640449199211136474513553014818),(266,128098406629393),(269,133052585091186),(275,12148154542),(276,11879694480),(277,64985297322948375783669774),(280,113807641722990),(282,11289920813158069854226),(283,11289920815357093109778),(290,97314161918031),(293,4929207434422672393067064959680654),(294,2454463750349346649189708462620738),(295,127005405601937),(297,102816485294234),(299,8966135553749580988598),(301,7969808679346279465096),(304,842273747377578134),(305,53199193202680189032800401),(307,35968458011863079559888927),(308,4390617853758443618327),(309,837753097937174585),(313,4353895526037841174575),(314,95662746484766),(315,69823399137573463825432678),(316,6899906540717217112215),(317,1058470170803470504),(318,62871780463769990797197343),(320,73148609309874236937257110),(325,11053922031468704976763639736124109587891098009634),(329,15503999159),(337,12416630936),(338,5313157732623037497358),(344,968375087236767897),(345,517963990832963606),(346,4501298320399321505818),(347,549471593488007194),(350,8634112174265387573287),(362,1058448728514674830),(368,37178527655730861717446670),(371,516155),(374,35737886392351),(375,1022375945392742442),(376,36876185511350615042121759),(377,409860003831472142),(379,2914833287466285522966),(380,4058499894839557218318),(390,14794739153262386675778),(400,1040455770481967273),(401,126453904359487),(407,534846318737317434148089176200),(412,1089990971021205705),(414,113810125045913),(415,8043708259925788049435),(418,1094495120404390089),(420,128107534688406),(421,124807254859944),(424,837753098876698656),(425,62265509529859517351018527),(426,544992185599664183),(427,118211594543287),(430,12175328519691929477130),(435,102816619552927),(436,129204428857517),(438,8929264583050610270409),(440,4538444013425616412704),(441,100617193595030),(443,133052584837180),(444,113813212414094),(445,121510666289355),(446,69519949954319826538709022),(447,111611974221965),(451,8523328107791522471983),(452,1058466322915647630),(453,8043613682685285965914),(455,18279035125076699032666660217813532742),(456,495439944778072078),(457,495439944778039310),(458,495439394686681102),(459,13893034017),(461,545000431937011782),(466,1035945568885145632),(477,1053944579802652841),(481,12470512451469814947858),(482,130305953980587),(492,1360508812254935739502189928356846109486022690),(494,2914833287466285522969),(497,16241320050),(498,463043376429959936050941132831),(500,8188248111),(501,15436013623),(502,1089973376687399065),(503,1053962169773678616),(504,121508115734677),(505,9003074078441150505131),(508,15369732284),(511,69823841881953629843873951),(512,531473140380483606),(513,569514684466311556304588169298),(514,990912328102273183),(520,8929278094399113904282),(531,932347937874485393),(537,66497783087353573571510412),(538,819754099772031030),(539,8117414156033902870561),(542,50029926785041),(545,68915524023598193443070102),(547,10604183585),(548,1089990964510834750),(549,639039),(550,16241836151),(551,4501415426636164587551),(553,986375740105891990),(554,101167352037535),(559,66196436950026726450782222),(566,247616118703174372530829410332),(568,1026942225773822109),(572,100066161795102),(573,1053962171786944566),(575,50033282474013),(576,47834259185689),(577,67078128787518),(578,549504033107746847),(579,8597025012095827361942),(580,57179973885999),(581,391843406298734606),(582,1099011915513651410),(583,6174662688),(584,4353841476793455075353),(585,118761685827751),(586,819738700904136727),(587,128656685858927),(588,6174670880),(589,5906235424),(590,430850286021438318554980401178),(593,122406174417886809864421391),(594,13623746574),(595,12215115830),(597,15705358563),(598,16242229475),(599,16242262243),(600,16443400371),(603,102266795671609),(610,1053956124741853350),(611,788217906391629969),(612,113811735838895),(613,1089938187415642174),(616,127008761389254),(618,1094477526070542493),(619,1040455772025438313),(627,517946946456313882),(629,986406529787338927),(630,1058472919918141615),(631,15638003880),(633,12215058489),(634,67078128672815),(636,70729835076710823032373384),(637,15503843503),(638,6715132791975823499290),(640,15369207949),(641,86864707313694),(649,127005875183673),(650,292766415130460189),(653,1035894992423862319),(654,126454038265912),(662,126457662603375),(666,36876591326200090780434464),(667,8966135553199758074039),(669,8670996655769617293516),(672,516143),(673,6715299454852541186079),(675,9039999101135031689382),(684,1035927980457787422),(686,544998782736703544),(687,5829855710172860907550),(688,409860003831472150),(691,120410953392282),(692,134706416484532),(700,7859263322892843270280),(703,123314861355260900778098742),(704,4464648038178196152352),(705,100617059295386),(707,544992185129902127),(708,292751570045681678),(709,70730204155713530868023338),(712,67078129041455),(717,14352120894779474788410),(718,8928737576121830604832),(724,6715326447308683608094),(728,128107132076235),(731,129206509478058),(733,1089991520709853338),(735,127558852731046),(736,8634058077193454338110),(737,1751936541212688394),(738,1053944577856069660),(739,14315123789751604543522),(740,8486213886632345853985),(741,47834125041696),(742,1823994135250616330),(743,1842008533760098314),(744,963870386419859479),(747,3318037),(748,8966176068551893704873),(749,8929206035155875692742),(750,269902968788123804504984715298),(751,963869287847886934),(752,14610375311811408511034),(753,47834057670681),(754,68916704736816650817577105),(755,7600743148397011525664),(756,3350823),(757,11031603344631304355874),(758,66525822451737),(759,101709188030496),(760,3186995),(761,14315123807345938333762),(763,101167352111254),(764,130307833077937),(765,117660227395642),(766,129206173704365),(767,680093575471693855),(768,824246703410585742),(769,14942313105852063088706),(770,15052993570294320398402),(771,3252579),(772,16241279039),(773,1062978719843836079),(776,8929278040516399579198),(777,544971292731129894),(778,391843406298734618),(779,409863304178294798),(780,133605830910133),(781,1062978719374221482),(783,463901001410535466),(784,5302206478),(785,510086308140224849058749218831),(786,63229301415995),(787,414381198463688735),(788,355818457503318033),(789,396364600662482975),(790,66527366152217),(791,47833453879321),(792,67078330310718),(793,83572547919905),(794,133049095176302),(796,1094477526070411414),(802,117657408823312),(809,1089986572437373051),(821,120409074057373),(824,133056611369007),(829,932345736099381310),(831,74834913250454837837673029729555429877136008050614282),(838,963872585039945786),(852,986402129592967232),(857,1094498968896454834),(862,516127),(865,128655411290235),(868,8375353294700285845542),(878,126458199982199),(889,117660227149882),(922,247715023680618510),(923,64878568759355),(925,13960339607),(926,119861197004915),(933,516151),(941,963836846080000032),(947,4058639521273291726862),(948,67077122015287),(949,495439944778072134),(950,5302206534),(951,15436726383),(952,125359158403281),(953,62266395009586261450416160),(954,113813011112078),(955,4442367671264627556832459066957838),(956,12148154512),(957,118761685925959),(958,98967590600768),(959,15638143153),(960,111611974123661),(961,15436464239),(962,128657491189793),(963,1040450275608486041),(964,35667370426252419142180911),(965,15436914799),(966,126454038577241),(967,8043618172537527607318),(968,1058459725644046478),(969,1058459725644292241),(970,1053969318881386638),(972,126453501706321),(973,531485235276660795),(974,4501550533524869996576),(975,119311240405144),(976,5905842193),(977,1094503917638443206),(978,14497276047),(979,118761685909711),(980,360331405596942367),(981,544759510679549847462653173908),(982,1026940026482163865),(983,66528238952536),(984,86871082934302),(985,12215238702),(986,133604018970807),(987,36876702105751971378356256),(988,48383880863775),(989,36876296263881447094837295),(990,932355637073027214),(991,1040456873416392902),(992,128658230165627),(993,1040455772629704902),(995,67078128984126),(996,43435407056910),(997,6161744005855139651682),(998,127008761372879),(1000,1094495670428688586),(1001,113813011087511),(1002,113261912137782),(1003,1058466873409683663),(1004,134698295418968),(1005,1026940026280878283),(1006,8412692695292820635790),(1007,1026937277300465809),(1008,599233709292125307270466224332),(1009,14430052505),(1010,74055672631994579234283722),(1011,8670902055984361103424),(1012,11812593815),(1013,8120377361),(1014,119859250684011),(1015,995409330659524750),(1016,126458199482487),(1017,8966144560948097646746),(1018,15436791927),(1020,8966176092744169619654),(1021,8375664079363223412878),(1022,12214788183),(1023,14362787959),(1024,15436529783),(1025,133603213631566),(1026,113813011087535),(1027,59378997256240),(1028,4464503913093844484121),(1029,102266258858047),(1030,8043744274978979127376),(1031,127558852591791),(1032,968374535870169230),(1033,35737282363430),(1034,118211527385238),(1035,545000433010802744),(1036,66527366414392),(1037,35738154819616),(1038,8523422700980246069390),(1039,1044962122311065775),(1041,968361891486441614),(1042,66527366144025),(1043,932341340871843994),(1044,8560329705972249903150),(1045,15503999127),(1046,292766965087731744),(1047,15638077608),(1048,1040449725382910154),(1049,120410416455834),(1050,932356186829086879),(1051,120410080534685),(1052,127007553347743),(1053,113261912449102),(1054,7932924208287813410846),(1055,117659958960192),(1056,64878568890427),(1057,1040432131183337622),(1058,125359158419656),(1059,117659958714422),(1060,932341891634380959),(1061,117658348347422),(1063,113260301770782),(1064,292764214429425678),(1065,16309330098),(1066,986391133402873998),(1068,128657491943547),(1069,544992736429408312),(1070,79170743304224),(1071,932341340804694166),(1072,16241320000),(1073,12214788160),(1074,133055269232704),(1075,1094504467595583658),(1076,968388282987126926),(1077,128657491705979),(1078,10201276503),(1079,549499633517707319),(1080,128655343607866),(1081,1044962120432017583),(1082,1040432130981970062),(1083,1053968219369799803),(1084,8486340029205837258813),(1085,8929061886975671803965),(1086,113261375512640),(1087,55315034689386229911437448),(1088,1026938926433427615),(1089,968388282987135121),(1090,1089988770051088473),(1092,66526292607008),(1093,1031437572553752638),(1094,4058499894839288782862),(1095,133056343752823),(1096,8486340030308973068315),(1097,977394931881607310),(1098,15704899695),(1099,977382834770772112),(1100,14295900304),(1101,127007553347726),(1102,117570471175457090184601610),(1103,8412710711340798935190),(1104,5829819679725500678158),(1105,968376734893449369),(1106,73450656103665879947215002),(1107,8486484158686758821927),(1108,66528238559257),(1109,103366643761203),(1110,118211393175694),(1111,65289669010057027776749704),(1112,113812742193233),(1113,102816753819802),(1114,117655864999968),(1116,127008761110678),(1118,1053944579131490446),(1119,797172872333721632),(1120,70730203781850436070662176),(1121,127008761127078),(1122,67078129041472),(1123,83567246254135),(1124,517972787932512298),(1125,1053944579064004651),(1126,1094477526137757862),(1127,8412701699742960402574),(1128,15503999119),(1129,1040450275608436886),(1130,990912328639144095),(1131,133603213631631),(1132,351316508217262118),(1134,14362542169),(1135,113810192195734),(1136,1058466322848465038),(1138,35738087563281),(1139,463919145969770518),(1140,118211460325521),(1141,545000431937011734),(1142,247715573772009494),(1143,96216797241383),(1146,1058448728581857422),(1147,495455338007896111),(1150,963870381117456416),(1151,7600842271569211555862),(1152,36876591447815424003498039),(1154,1026941125658230984),(1155,1040432130981806131),(1156,463901001410535438),(1157,4353683833214512390169),(1158,4464643520833666670617),(1159,914297800673083418),(1160,100063746310208),(1161,103915594293390),(1162,96218677321870),(1164,15435948096),(1165,1040450824424702118),(1166,927828394320977935),(1167,1058455326389821582),(1168,12282306713),(1174,1040455773166624934),(1175,4464643547774184783897),(1176,1089973926376087722),(1177,113813011087519),(1180,119859250684024),(1181,972895730905194646),(1182,1089973376619864118),(1183,1040449725315760270),(1185,968389380955103382),(1186,14430126247),(1187,133056276414587),(1188,125908511481958),(1189,936862535503962271),(1190,114363102478503),(1191,87420771614784),(1192,121504155754528),(1194,118211594494102),(1196,747680009636225049),(1197,118211594543254),(1198,125908712636539),(1199,113811266068649),(1200,1040455772025577647),(1202,8412710711890890293448),(1203,13960339658),(1204,66527702081584),(1205,97314161885264),(1206,1103448437078818872),(1207,13825089600),(1208,1094477526070509718),(1209,124806650757288),(1210,65894057876123486882488358),(1211,1094477526070542490),(1212,1040450275608510671),(1213,64878367170607),(1214,87421443186721),(1215,1012668200547315341821214998546),(1216,1094495120471548054),(1217,129207314784410),(1218,1026938926232289433),(1219,481939042305957930),(1220,62266542601553249636319264),(1221,553978492321464352),(1222,1058466322915647686),(1223,6715263390866586460175),(1224,63173938059685388611739663),(1225,553960348433203222),(1226,96217939001497),(1227,127008761258159),(1228,544998784213147710),(1229,127007620407462),(1230,8634067138824709456076),(1231,7895891075568073588758),(1232,986391685037965471),(1233,100616052662417),(1235,4353683833214512390166),(1236,819741997962543137),(1237,247715023881977881),(1238,981886983549706273),(1239,6715412063531567661088),(1241,68916704768358342830153928),(1242,1040449725517127830),(1244,13355311178),(1245,549505682375499838),(1246,129207784661197),(1247,129207784562893),(1248,534854176828936409132123234440),(1249,788217356233130129),(1251,1094503917571096746),(1252,1099011914909311159),(1253,7600770169992560951310),(1254,986376289995956366),(1255,7248609359),(1256,1053945129088696474),(1257,2914864804417272725521),(1259,100066296062006),(1261,986391685037899935),(1262,986399379404029984),(1263,8412701700842472407194),(1264,8523332624587973640208),(1265,119856968712281),(1266,292764215503224857),(1268,15571149026),(1270,16242098295),(1271,66527366496326),(1272,119309226336310),(1273,128657491189824),(1274,986375740105891982),(1275,1094492919501873327),(1277,1294399),(1278,14497276114),(1279,8633859946850014077069),(1280,121510666248348),(1281,118211594543306),(1283,4464643547774251884569),(1284,13356171447),(1285,711652308370792478),(1286,6641625099887354978334),(1287,1089990963973775422),(1288,534855082600846817327569305679),(1289,1089999760603856958),(1290,517974437468495934),(1291,927827290380279867),(1292,8929264587446643253417),(1294,127005338452110),(1295,8412557571359201657000),(1296,1035927978041524286),(1298,1040455771153162409),(1299,113812809629815),(1300,8375339773454902059063),(1302,12483674158),(1303,3948013091778883608607),(1304,127008761307311),(1305,8043618185727237677083),(1306,65289927295978364233457804),(1307,601709891897276354259921199168),(1309,1058466873409683661),(1311,118208238706833),(1312,79172890796065),(1313,120407261962397),(1314,725166959234351120),(1315,56630687948874),(1316,544983389036994592),(1317,1094492921246490777),(1318,279240771163602966),(1319,10738720922),(1320,102815075917981),(1322,549489738181656602),(1323,113810192195737),(1324,269902968972667826779395211308),(1325,64878904459323),(1326,35737282363406),(1328,1040432131183337631),(1329,544992185129762863),(1330,4464503914743112024095),(1331,15772336247),(1333,8670992143371077992590),(1334,127008090284182),(1335,100065759207481),(1336,1094492921246458006),(1337,127007486197935),(1340,1094503917571203273),(1341,549505682375163959),(1342,8929287102147990094003),(1343,85772107784216),(1344,1053962173465026702),(1346,14831706144),(1347,8634058125026035843231),(1349,1058472916629209118),(1350,1058432781971808286),(1351,7933045790085596438560),(1352,544971293200973849),(1353,127008090284191),(1354,113260301525022),(1355,544992185666773017),(1356,133053592027315),(1357,100617059385495),(1358,12349530255),(1359,968374536407081114),(1360,1058448728716075162),(1361,3357663238224448061471),(1362,6309142291667310993422),(1366,698105774689484831),(1367,14564376781),(1368,396364601467789343),(1369,133605831139541),(1370,14430126223),(1371,103915594293418),(1372,810743601982406719),(1373,972895730301067417),(1374,127008022716505),(1375,4243233078744013488178),(1376,125359158263965),(1377,10604380193),(1378,8671010157771131052174),(1379,824258249557745814),(1380,127008761372855),(1381,133605830860978),(1382,128104850071694),(1384,1089973926376063130),(1385,70730204169238078947467406),(1386,698125018559299658),(1388,7564079388915934544008),(1389,127008023134391),(1390,133605361385687),(1391,128658297176175),(1392,118761685827743),(1393,8634058125027579388063),(1394,127008761258150),(1395,127008761258167),(1397,127008761110687),(1399,927843783725760544),(1401,5906227232),(1402,1089973376687325334),(1404,1089998115900416159),(1405,4665414777546452971141873311023151),(1406,127008090284215),(1408,8929215044004330766538),(1409,8929070911221921120426),(1413,133606435258599),(1415,127005942538393),(1416,1094498968359354550),(1419,4058639516323945988113),(1420,133603213639863),(1421,15705358447),(1422,788217356501598353),(1424,495431696293117966),(1426,8929215044004330725581),(1427,1058470170803519662),(1429,4464404833902378016800),(1430,130307833036971),(1431,972886933268275348),(1432,8412701696994047139994),(1433,819740898450939932),(1434,1062970472500002995),(1435,128100487495728),(1436,1026938926433222798),(1437,129207314809039),(1438,8634058125027915120782),(1439,127007553347729),(1440,113810125045910),(1441,118761685901495),(1444,806210858115325990),(1445,120409073991837),(1447,1058470170803527855),(1448,4464643538427195088921),(1449,3357699267022003896351),(1452,6604483882421463040082),(1453,127008761307319),(1455,127558852665527),(1457,133055538471123),(1458,133605831155925),(1460,113261912383542),(1462,128655075172406),(1463,1058449279075868826),(1464,1819521877275213875),(1465,12214255646),(1466,109413152407694),(1467,936862535235526815),(1468,1089973376687399062),(1470,8670987648019868508330),(1471,8670987648019868377263),(1473,8966176092744169758924),(1475,127558852731055),(1476,1040428282691272873),(1477,11812593834),(1478,3837386685927263756335),(1480,10671562897),(1481,1040432681274720431),(1482,1040432681274695830),(1483,1094498968963571890),(1485,837748699420827695),(1486,73146727214986083770294298),(1488,8412692696942356586638),(1490,101717040857255),(1491,113254932553775),(1492,927828388952268815),(1494,1089970077414260850),(1495,837768498281513018),(1496,96218006151321),(1497,71031291772808704465240096),(1498,129207784399021),(1499,127008761372847),(1500,896281202939060246),(1501,66527366225945),(1502,698092029250625550),(1503,810742502202261534),(1504,133601266884638),(1505,96768768655519),(1506,103915594293407),(1510,12416606375),(1511,113261912113209),(1513,73147945028910507017625755),(1515,133605898174575),(1516,1094503917571063974),(1517,1035945575864393792),(1518,1094503917638443174),(1520,101716571013289),(1521,842269349196808334),(1523,118209782366383),(1524,1058442131310518414),(1525,950324398467506198),(1526,819754099772031039),(1528,86869606842478),(1529,1053962723422486682),(1530,118209245339802),(1532,127008761053359),(1533,100617260753046),(1536,96768768680081),(1538,96218677321873),(1539,963870384003596350),(1540,57179973746735),(1543,4353895519991332724758),(1544,50583373881369),(1546,990912328639144093),(1547,15638143144),(1548,15638143161),(1551,7600878300365559554063),(1552,1058448728514674833),(1553,4353827965996922167366),(1554,35737886384160),(1555,50583642505248),(1556,8670996655768945770638),(1560,4353895520541424107599),(1561,515045623493308057539496787994),(1562,85766202204185),(1563,127008760987814),(1565,4464643538427194843158),(1566,14831779872),(1568,8707921672960638042284),(1569,101167352111263),(1575,98967590600824),(1577,113811266068646),(1579,1053962173465280654),(1580,129205167063215),(1581,1099011914909573335),(1582,15089733908563597959195),(1587,391843957598208031),(1588,1094478076094898346),(1590,8412557571909225906343),(1591,69823878640316744065187990),(1592,113811198918822),(1593,118209849516198),(1594,126454441304094),(1596,16241279009),(1597,8375664084311025746090),(1598,806192165813674015),(1599,102816485359770),(1600,819743103312715800),(1604,8486430115490425069607),(1605,128658296397871),(1606,914291202865094670),(1608,481917598943272974),(1609,6174736416),(1610,4058499894839288782865),(1611,15436914807),(1612,128655343706227),(1613,8523413694331284480198),(1614,517946396499173398),(1616,1035926881885814886),(1618,1035927977906790439),(1619,67078129041470),(1620,8966144560948835467414),(1622,1094503914618151085),(1623,299617156619161784526542594073),(1626,8412557571909225906326),(1627,355810761995763743),(1628,6174277649),(1630,128656685785135),(1631,101716705263788),(1632,62870562861605474578579596),(1634,463918595744325646),(1635,4464648029931456340016),(1636,644062579161038879),(1637,117657945374752),(1639,644064778452729887),(1640,13825605713),(1641,824254949747793983),(1642,126456051982423),(1644,842269349196734606),(1645,113255603765280),(1646,968370137823649937),(1647,95667712679960),(1648,824254950418817166),(1649,6715006691184377847834),(1652,8523219956523910791200),(1653,127008761110703),(1654,1000292125438272179209521856541),(1655,50033148035101),(1657,544971292731105312),(1658,15369650290),(1660,62266395036612806949855264),(1662,1053962173397557326),(1663,819734301381173264),(1664,927820692370874383),(1670,8043744286519219970071),(1674,8117382631936224346265),(1675,69519949783159397037760543),(1676,133054732361806),(1677,26297051454946046162239519),(1680,1058466322714157231),(1681,128658095661223),(1682,544992735355478071),(1684,927841584031473721),(1685,6715425585332478287929),(1686,50033080926237),(1688,292766964349526048),(1689,126454441369630),(1690,4058765631409378418702),(1691,36876591447815424607707186),(1692,355810211233259542),(1693,534845109737661303627906728072),(1694,581888342203303770540000665626),(1696,10604478497),(1697,119857237172288),(1698,102262836715584),(1699,1026919682966642856),(1701,126456051982451),(1706,1053955574985613390),(1707,4464643547224429158422),(1708,36574359938862523666063391),(1709,1053944575439527979),(1710,119858982215770),(1711,128655343706232),(1712,1053944577990287390),(1713,128657491189880),(1715,1053968771272630374),(1716,1053944579600900150),(1717,7600896314764337471503),(1718,1089973375009251358),(1719,981886983952359454),(1721,102266796171322),(1722,117661569572942),(1723,7600878256385832640544),(1726,86871619674145),(1727,981886983549706264),(1729,981886985562972214),(1730,113259898937422),(1732,102264782659642),(1733,810742502202146832),(1734,126451958227008),(1736,644050482989621270),(1737,86871620321313),(1738,119861129699418),(1741,8670987648569691291822),(1743,1053968769125146726),(1744,1035947773545898086),(1745,8966158069548157657238),(1746,126456320417850),(1748,119310770569368),(1749,1094501717473976503),(1751,16242229367),(1752,1040450275608486038),(1754,126456320352314),(1755,981897980947685454),(1756,968390482211307670),(1760,1040455771018895529),(1761,127007485976746),(1763,127005942538399),(1764,968374535937319057),(1765,599225242899971096030614863889),(1766,133605361377423),(1767,927820696128970767),(1768,9664077871),(1769,2914864813214439653390),(1770,6862481561285260869664),(1772,120409073909919),(1774,981870490338172944),(1778,837748703783444496),(1780,837753101829955608),(1783,981886983012835344),(1785,495421800084398097),(1790,1040455771018879144),(1791,544998782938046486),(1792,968374536943951935),(1793,963869287847886937),(1795,1035930177131929702),(1796,102262836756595),(1798,127008022913113),(1800,15436021871),(1801,544971292194111513),(1802,10604445729),(1803,102264782405665),(1805,68916852360328629752225946),(1807,115458788237401),(1809,133605092925618),(1811,119859250683968),(1812,927843786075037774),(1813,113260301500449),(1814,120410617389210),(1815,126454441230369),(1816,981886983952359457),(1818,121510732693532),(1819,824246153520562329),(1820,128658296397888),(1823,65288783368158364753363089),(1826,1053968767246000158),(1827,10470162465),(1828,15369224225),(1829,71032804604059206840533146),(1830,73148683042801838890270862),(1831,8966158060200966676649),(1832,1053956124741918895),(1835,8080642281021287686286),(1836,8929210538203599462559),(1837,1089990971021189270),(1838,65289853522512868277403784),(1840,96218677297201),(1841,8966171583096624423118),(1843,88515048570927),(1844,6715299425711926149152),(1845,118761685901471),(1846,8634058125027982229646),(1847,837748699890663473),(1849,1058472920723611790),(1851,65289816399338940839149704),(1852,128655075237994),(1854,1089984367172452384),(1856,126457662595150),(1857,680079280008585230),(1859,119857371365409),(1860,113259361976353),(1862,1053921484755968033),(1863,128653464518689),(1864,128653061865505),(1865,837756952133451792),(1866,114912791191752),(1867,50582837010463),(1868,10671570977),(1869,128656685785152),(1870,67078129041467),(1873,2398355983548685738001),(1874,15436013632),(1875,15705161839),(1876,14026473504),(1877,119860592590929),(1880,549504031027347503),(1881,6419876808651683659807),(1885,15504023778),(1886,1892581),(1887,14563377184),(1892,8523373161384681029832),(1899,2398355985747708993553),(1900,1040455771018879146),(1903,85769960300575),(1904,549505682375368766),(1906,644071375254192175),(1907,119311039037584),(1909,66526628208672),(1910,95665699864638),(1912,37177383831479907757850655),(1913,10603716663),(1914,8670987639217332027440),(1916,66526292598816),(1918,120410080764061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30241ed81dd14b1 0x85c65c87a111ee 0x21ea10bc3b10a4a 0x13c410b43b98066) (w 0x193c1bb8c790e42 0x19c436887130436 0x1e1c39f42178da2 0x19b424d841b0842)) (q (w 0x148c3988c790bda 0x86e290875d0eca 0x1cfc1eb84210499 0xe7c19383310636) (w 0x14cc32780530f26 0xe8c1d883af075a 0xf8c3aa87210436 0x1d743b285230e62))) (q (q (w 0x3be210dc2170a42 0x13ec398437798f2 0xdde10b876506ee 0xee469083371309) (w 0x85c38987550062 0xf8c1bb873f194e 0xee21bbc21b0c12 0x18d4389829b1766)) (q (w 0x18243b283770cda 0xdde10d8c79042e 0xb4c2e384e10a71 0x83c343850f05a2) (w 0x31645a5860b0b36 0x1adc1dc82a90396 0x10e410b84f10ea6 0x1d7410d87130062)))) (q (q (q (w 0x17721bbc377095a 0x86c31a437586ea 0x147c3b0437786ee 0x4400582d487af) (w 0x18241bb830089c3 0x147c74e43778e26 0xf8c1bb802b0ec2 0x18243144377841e)) (q (w 0x88c1128bac87c7 0x9444214533842e 0x19b415886e88a73 0x145454882870522) (w 0x1d9463c82170c12 0x1bfc1dc80330d0e 0xac62c87130c6a 0x39f2158c2170c6a))) (q (q (w 0x262c14886e9003e 0x1d9438983b918f2 0x316431a82b1110a 0xac610b86350056) (w 0x83c63c86090b39 0x372a1dcc2c90562 0x14cc581864f020e 0x33c1588c790c12)) (q (w 0xee44ed86a516de 0xc410b802b0396 0x8e45ce41078c6a 0x33c63c83f7020e) (w 0x72c4ed86a50582 0x85c01583b916de 0xf8a083c6350062 0x72c4ed86a5019e))))) (q (q (q (q (w 0x85c01583b916de 0x1d921f1c6350062 0x1c4c61081830c26 0x166e01582170c9e) (w 0x16761b283331009 0x14cc11c859b0dd1 0x167439883e30c9e 0xb0411781070e7e)) (q (w 0xac10b81cb0772 0x41e15886350062 0x1bfc1588c7906ed 0xf5c10d8107820e) (w 0x6ac26c4107820e 0x6746104217836a 0xb040f38c7a8437 0xac60cd82071726))) (q (q (w 0x17f411183590549 0xdc38681b1143e 0x1c14291820705aa 0x2a740e5819b18e2) (w 0x210a152c19b05aa 0xa960e582a51536 0x219426e892f0e29 0x2f6426c865d0e0e)) (q (w 0xa1c00980a917ce 0xdde0cd88431726 0x754382852314b5 0x219415281070dda) (w 0xee62918e9c83ab 0x219a0eac1d50d7d 0x6d46a3877d03d6 0x2f74254823b17f2)))) (q (q (q (w 0xdde1bb819b0e1a 0xf5e2678c190829 0xa940cd80b515e9 0x1afc1bb81d506ee) (w 0x75425788d083ab 0x1afc0ea819b117a 0x121c6e087e8854b 0x1c3415281c5143e)) (q (w 0x754257881f0336 0x4c42142a58d7e 0x7542578961054a 0x12bc76c42a58d7e) (w 0xa9635f82a503aa 0x1c521bbc0590d7d 0x15441eb87071dc2 0x235c421887300da))) (q (q (w 0x4643f48bf9001e 0xf5e15281d50d7e 0x1f2210ac2150c7d 0x83c10a8873063a) (w 0x18fc1bb87050d7e 0xddc0ea8e9b07ae 0x2e5404988a0842b 0x46402a8693042a)) (q (w 0x282443942158d7e 0x77c11681b50362 0x66c10a820b10ea 0xf438242158d7e) (w 0x2bc349815506ef 0x75401b88bd12e2 0x66c10a863f054a 0xcc41bb43d78d7e)))))) (q (q (q (q (q (w 0x6d405988730d26 0x66c01b820b06e6 0x1df411d8be686e7 0x82c0ef83d706e6) (w 0x18fc10a803710ea 0x77e15286bf0336 0xa9411d80b51085 0x1afc11182250efa)) (q (w 0x3b84383421583be 0x8ec00e8715042a 0x88c112877d0a3e 0x75438886bf0232) (w 0x77c12781df054a 0x149448c81d58d7e 0x856308810683bf 0x329a1b9c0b304c1))) (q (q (w 0x147c42043778aee 0xf8e292865687af 0x148433081bf0cd1 0x4400988bd0a46) (w 0x131c027813301ca 0x2f6408341bf87c6 0x118c23285f287c7 0x4dc52889ac882b)) (q (w 0x198a243ca7f1afa 0x320432c8a3f10de 0x6fc6be81371346 0x35f453f8439090e) (w 0x19920dfc1370c66 0x29fc09b81bf1486 0x2e5c08344879afa 0x18ec01e86da899f)))) (q (q (q (w 0x194401e87328a67 0x1a9c0a386508b37 0x1e846ee8c92828f 0x128625081068bbb) (w 0x14222f6cb9b15f5 0x18540c345f3954a 0x2e5c25084fe8c13 0x12ac62b801d0a4e)) (q (w 0x6f40e582bf0ec6 0x1641d083590ebe 0x48c63844a18666 0x48e02c87590942) (w 0x1d64470888101e5 0x2882250c33300b2 0x1d8c6af8e510a4e 0x12841c6844b0ebe))) (q (q (w 0x2842c441238246 0xfdc0f881948943 0x370c0918741019e 0x65602c89148247) (w 0xb1462780591225 0x48a27fc19504a6 0x79c62782d71dbe 0x1c5216bcb8b032a)) (q (w 0x4400380c30282 0x94412a8123026e 0x31c408a8195189e 0x50627f82d70582) (w 0x1c5432881450245 0x13fc5c581410446 0xe8c09b8cee8247 0x1a241cf874d11be))))) (q (q (q (q (w 0x3ac1068011002a 0x48c353805901ca 0x27dc3fa412389fe 0x19420a0c8011b5e) (w 0x12c35382871d46 0x81c1078055153a 0x7cc43a819b03aa 0x1e920cac1410b72)) (q (w 0x2e1c10681b5182e 0x6543ff8b8b033a 0xb7462741958282 0xb141298207031e) (w 0x1bac77982c9117e 0x313a16bc977058a 0x51416d8651180a 0x94c38a82d71dbe))) (q (q (w 0x313a16bc6a7058a 0xb5c02a8bc5122a 0x284a16bc253058a 0x27ec0cc819505aa) (w 0x12c76b865085b7 0x160c35389fb05b6 0x2a640cc87151cc2 0xb5c091852d0592)) (q (w 0x313a16bc2c7058a 0x72c12982c5156e 0x13845ca8a9885b7 0x2f745f082c5058e) (w 0xb5c5c48191036a 0x4720c8c1cb05b6 0xdc3538715028a 0x12c3288191019e)))) (q (q (q (w 0x51602a89fb00aa 0x41a0c8c05513f5 0x8045fc42db942a 0x51425781951b5e) (w 0x37340158ca70403 0x13fe0a284970322 0x125c0c882db0ec5 0xb6e27f8741028a)) (q (w 0x1baa293c8d70ff9 0x274c04980a10c72 0x13fc3a082db177a 0xdc0258651028e) (w 0x1ccc02a86a70322 0x1d041778bb6828f 0x8040de85270282 0x1d8c0a3874d032a))) (q (q (w 0x6442e08733028a 0x1640a38145092e 0x13bc0db80cc8283 0x121c32e41458372) (w 0x6464338106828f 0x41a0cac3cd020d 0x8f408341b78476 0x8ee2b281068403)) (q (w 0x41a11ec555020d 0x155c08342db8aa6 0xf36254810685df 0x12ba254c53f0ad1) (w 0x153408344af8a7e 0x149e2a8810689ff 0x90a296c54b020d 0x14fc1e942438a7e))))))) (q (q (q (q (q (q (w 0x152e2b1810687a7 0x41a1e4c3c9020d 0x14fc1e843cb8796 0xf5629f83d487a3) (w 0x41a2a6c54f020d 0x14fc432423f847e 0x154629f88608a9f 0x41a256c53f0959)) (q (w 0x14fc2ed455392e2 0x155e55981068aab 0x41a2b1c7a3020d 0x14fc1b645659496) (w 0x15a629f87e086db 0x2c022c1c53f15f1 0x14fc19c45c18a7e 0x176e3fc81068673))) (q (q (w 0x41a308cb65020d 0x14fc57a425784ae 0x18ce3f981068c53 0x41a31acb83020d) (w 0x2b7408346379616 0x195e62d81068c9f 0x41a331cb19020d 0x31a408346659392)) (q (w 0x19b646681068cd3 0x41a338cacb020d 0x260408346739622 0xd161a281068cf3) (w 0x41a33ecca9020d 0x1acc08346198c32 0x1a964e381068d0f 0x41a2a3c547020d)))) (q (q (q (w 0x14fc4f646b39782 0x1b4629f888e8d6f 0x41a374c53f1b5d 0x14fc68c46ff9b46) (w 0x123624681068e1b 0x41a389c53f17a5 0x14fc72d47219c46 0xa0629f82808e63)) (q (w 0x393239fc53f1ad9 0x14fc72c47418a7e 0x1d5629f8a188ea7 0x11323aec53f1109) (w 0x424083444d8a7e 0x1d866d581068213 0x41a3b2ce63020d 0x229408347878fa2))) (q (q (w 0x1e8e65681068f2f 0x10423e2c977020d 0x14fc53e44118a7e 0x1f3e5ee81068f93) (w 0x132a3e8c53f1649 0x200c08344cb8a7e 0x1e603c81068fc3 0x2b4231cc639020d)) (q (w 0x14fc5b147f38a7e 0xc629f80308fef 0x41a015c53f0055 0x214c08347f991ae) (w 0x1ed63da81069007 0x16ea402c53f1261 0x393c08345bb8a7e 0x210629f893c9043))))) (q (q (q (q (w 0xca3f2c7e5020d 0x68c08340338a7e 0x213629f8a0e8347 0x41a429c53f128d) (w 0x17640834857946e 0x135626a81068bb3 0x41a430ca79020d 0x5b4083416f82de)) (q (w 0x17602e810682db 0xfb2432c53f16f1 0x29c408343ed8a7e 0x194e29f865290cf) (w 0x41a29bc537020d 0x14fc224424b8496 0x21ce6e681068893 0x852152c53f0549))) (q (q (w 0x2f5c08342158a7e 0x14fe67f863e820f 0x21ee6c182911271 0x23408980690199) (w 0xb4c33f406982c6 0xc0416480690d12 0x1ee424c841b08c2 0xe8c3ef84470432)) (q (w 0x231c1748289050e 0x1d643ab87230d72 0x1a613284790522 0x9ec1b0878b0635) (w 0x329a13dcb1b0ede 0x186403c42e98ae6 0x2e2c25581c5057e 0x168411e407991ea)))) (q (q (q (w 0x1e2e160867f8696 0x4cc20d81371925 0x5424980550162 0x6040f585aa8f73) (w 0xaec10084b107f2 0x118403c81ff0f16 0x124c4a287f70f72 0x3ac0ce8015031e)) (q (w 0x2b8a03cc05517ea 0x3a9c65341ff8666 0x1e416a885903fe 0x45425380c90e96) (w 0xdcc02a8bf501d6 0x7fe0158ca680f3 0x1e5215dc19517e5 0x1134653437380aa))) (q (q (w 0x124e210874c87f3 0x12c62de852b03b5 0x22c22dec51f0e91 0x5640df4749806e) (w 0x30f23c5c77d037f 0x4fc5b947958836 0x221625389fa8f73 0x119c36d84eb0dbd)) (q (w 0x1eb420d8c9315e6 0x1e4347813d0dc6 0xaa275c6d70cea 0x1a3c09e88851766) (w 0x13ac537867500f2 0x27c42268ca70dae 0xebc60444eb910a 0x180c67644e389c6)))))) (q (q (q (q (q (w 0x1b8436b821909c6 0x11a437586d90d56 0x76c33a8ebf08d6 0x18ea271c88509d6) (w 0x4fc0a8868f147e 0x4fe33a84e3026e 0x1b54420844d1d39 0x138e4f883f882a3)) (q (w 0x4fc42084eb910a 0x221e1878da8827f 0x1b6c3e8853b03fd 0x27c420d86e315e6) (w 0x4fc0c38575110a 0x19d423386df08c2 0x324a09fc6750f72 0x4fc33a841b0f72))) (q (q (w 0x1ee6526868e827f 0xf440a187ad0cb1 0x1b6c34783e115e6 0x260c29d8a511c5a) (w 0xcc018802b01d2 0xf8609f841b0dc6 0xf861f089d709c5 0xd163c383451d29)) (q (w 0x138e25389a90dad 0x1a223e8c48b030d 0x1c52442c71502a6 0x56c6f7488f9482) (w 0x54c33b48a19c4e 0x350c24c48a58dda 0x22de17a8ca69163 0x30d21a3c3471235)))) (q (q (q (w 0x22fe0a388bb82b2 0x1a0e38781530d05 0x176018805d13e5 0x231635f85311189) (w 0x153c0b480eb0e79 0x2336005800d0aa6 0x3ac0b48c8d0b75 0x154c46688c50062)) (q (w 0x340058531006e 0x18fc1d580550d7e 0x1fca0b4c94f0092 0x23160758119154a) (w 0x1c446e984f7100d 0x46402e88c502da 0x15435f8dd1006e 0x253c024863f0756))) (q (q (w 0x149c26b8c0880bb 0xe340758bf313a2 0x18fc1d5800d001e 0x2424387816d129e) (w 0x1246e880370dae 0x1c2226bc0550d7e 0x5b438884d71a6a 0x15435f8531006e)) (q (w 0x253c024863f0756 0x46436b805d06ee 0x253c02a86bf0a62 0x27ec526405d82d2) (w 0x33c049868f09c6 0x95c0b4c45b11aa 0x193a1d5c1950832 0x135e23084e31d7e))))) (q (q (q (q (w 0x106c27bcaf30db5 0x135c1d5864f0666 0x3b2425543ab89c6 0xeac187831506c6) (w 0xeae0ca864f0f0e 0x33c26bc6bd1499 0x5a60ca81688d7b 0xb5435d8c1f0ecd)) (q (w 0x256c18e86db133a 0x1a3c1d581690832 0x21cc3c3835911aa 0x193c4f88195128a) (w 0x138c4ad84f682d3 0xeae327841b032a 0xeac04980b10f71 0x138c0b486d505ce))) (q (q (w 0x5a60ca845b019e 0x118420d84e31925 0x123a0b4c64f02d2 0xa4306835d06de) (w 0x1aac3b6839312fe 0x13c421c84e30db2 0x61c04e83a70a46 0x138c579402982d2)) (q (w 0xa40b4818707f6 0xac29d80308053 0x138c20d84eb09ee 0x58c1f0435d8dc6) (w 0x18ec1ae8887027e 0x138c20d849b0762 0x43412a8242827f 0x120c378435d8586)))) (q (q (q (w 0x211c27184f686df 0x210c15f88748757 0xfee02a8a1c87c3 0x109408a811104e9) (w 0x337c36286bf0da6 0x31ba088c1db00be 0x1ecc3658111015e 0x9d60e583fa8223)) (q (w 0x44413a84af03a5 0x199c0df85e28223 0x38042ef844b19a6 0x1d140bc817f02fa) (w 0x1184608866684eb 0xc5c13a856919a6 0x177c225838d0632 0x199425e860b1c02))) (q (q (w 0x12e417386f9097e 0x27ec0bf817902fa 0x5e43be8bed1572 0x7b213ac17d02fe) (w 0x1d3a0f6c4bf0972 0xd9428344eb9d7a 0x206227bc4bd0972 0x32843ac8e031a56)) (q (w 0x12fc32b86650c6e 0x5fc0bc877d0976 0x14022b4c4b902fa 0x1a7c0b08cc114a2) (w 0x18bc01b80470cce 0x78418f8cc51b16 0x182c0ed8ebd1942 0xedc13a84bd0972)))))))) (q (q (q (q (q (q (q (w 0x1cac1d38313062e 0x5fc0be85df09ee 0xdc22f41e182f2 0x3ac057813507a2) (w 0x13dc39585af0632 0x5e43d48bbe88bf 0xc7c22f817d02fe 0x12e430581db1942)) (q (w 0x13dc3958275097a 0x5e40bf817d0bbe 0x12e40f086e31d76 0x15a427b872b074e) (w 0x11c72b869e83c3 0x76c10c85f3006e 0x9d425e84b90c16 0x5f40bf81790efa))) (q (q (w 0x187a22fc4f70e56 0x3af46508509037a 0x8640f0845f0dc6 0x12f425c860b03b6) (w 0x5f40bf81790efa 0x30c465041e184ea 0x90400f872b0c6e 0x33d42ef8e03077e)) (q (w 0x78442986571006 0x5e425d84bf0972 0x7862d6817d02fe 0x32840c286130eb1) (w 0x1b8c75e822f03b6 0x25740f688030c16 0x12f425c81e10062 0x5f40bf81790efa)))) (q (q (q (w 0x380c40b41e184ea 0x5f43be87591a56 0x16b4650817902fe 0x5e40be87c10cae) (w 0x12e425f802b0cca 0x3af40bf81e110ee 0x5fc120880283c3 0x9d44bd81da83db)) (q (w 0x9ec292882888bf 0x5e418984b902fe 0x9ee13a84bb0632 0x12e4028c05109a5) (w 0x5fc0bc877d0976 0x325c4bd431382fa 0x31043a881c10626 0x76c37c84bd0972))) (q (q (w 0x329a189c17d04ea 0x9ec189881f192e 0x9d425d84b903da 0x18c43ac41ed83c2) (w 0x12e40bf881f1942 0x9d425d817d02f2 0x108429a431383c2 0x39c26344f78522)) (q (w 0x56c72486811b16 0x5e43be813702a6 0x1b8a263c17d02fe 0x5e43be831309ee) (w 0x78413a817d02fe 0x7b43ac856b098e 0x140605a8864898f 0x329c4a485230e55))))) (q (q (q (q (w 0x14260f082750ed2 0x131c39c85010dc6 0x131e0f687590ad6 0x3282284c5770a11) (w 0x1b8c13d881f0c4a 0x12e40bf87390a12 0x1be425d817d02f2 0x13dc3ac427b83da)) (q (w 0x5f40bf81790efa 0x14262ba81e104ea 0x4dc7248bb10f15 0x5e418986e30a12) (w 0x1d140f6817d02fe 0x1cc213dc27b098e 0x15cc22f4313816a 0x117c028874e88bf))) (q (q (w 0x5e43be84bb0972 0x76c0e0817d02fe 0x9ec620875104ea 0x1be40be84bd0972) (w 0x15ac3ac405183da 0x14425f84b90cca 0x1b8c2bd84ea8383 0x147c24241c18382)) (q (w 0x182c03c8751177e 0x5e43be84bd0972 0x1440f0817d02fe 0x9d40e08eed0382) (w 0x7c439541ed83c2 0x54c27b8af30dc6 0xb7c34087591c06 0x1df425e84bf0b56)))) (q (q (q (w 0x70402881e104ea 0x5fc0be81ed0bbe 0x117e230827b82f2 0x5f40bc817f1c05) (w 0x121664981ed83da 0x290c34044b988be 0x12e409b81531c92 0x5f40bf81790efa)) (q (w 0x78413a888a82a7 0x11f413d41c18382 0x7860a98319062e 0x9d622f8e490909) (w 0x19240ad81ed184d 0x7040f08275084e 0x14422f81530e8a 0x5f40bc817f0efa))) (q (q (w 0x1a9c42588ea80a3 0x7c11841538d32 0x5f62048b4282f3 0x1fd40bfc99f030d) (w 0x2a40be83bf0126 0xc541f18e6c8383 0xc6a0f0c3cf07aa 0xde4257899b0796)) (q (w 0x2c26d88e10e76 0x2c0f081ed80a2 0x4c008817d0382 0x7060ff83ca82fb) (w 0x1fa463885f907e5 0x16aa0f0c011098a 0x1a4a0ffc2c5165a 0xa1c4c586d718ce)))))) (q (q (q (q (q (w 0xb2416f81671382 0x8bc561861903fe 0x12dc61241ff803a 0x76c0ff82318dda) (w 0x742cb854d03c2 0xf2c3ee8b1b194e 0x2dc0c3838d0896 0x115c39d8379000a)) (q (w 0x238425583a108a2 0x5f436e800b0026 0xf420f0c0511586 0x78639d81e11132) (w 0x24c0f088eb0ec5 0x4c4708187077e 0x7860be86dd0016 0x7843ef8b1b0381))) (q (q (w 0x23841c6844b0dba 0x5f400580130e76 0x4c00881ed00a2 0x78629087468383) (w 0xef439d41ff8ac2 0x7041e783150622 0x9ee3c7871484eb 0x1a20a9c09302a5)) (q (w 0x61444682ed0082 0x61c20088470432 0x1a60c381cf0b5e 0x76c03488eb0ebd) (w 0x24c1c6844b09c2 0x1002034c6dd030e 0x24c2cc80690de6 0x1b7413a8187077e)))) (q (q (q (w 0x5f4009801107c6 0x1bca034c1c107aa 0x13840a484010ac2 0x1a465387831232) (w 0xf8c36e81530126 0xf3c18a836b0022 0x1cec00580130742 0x112c1df817d030e)) (q (w 0x1a60e083d5071a 0x24c03488eb0e99 0xdac00883e30dba 0x4c1d083cf062a) (w 0x61c0e083d50016 0x3e2034c3bf02fa 0x54e02880690792 0x1a6c32388a71be5))) (q (q (w 0x73e05580688383 0x20042f687370381 0x6ec5da81808383 0x70430c82290546) (w 0xb0213ac0510f06 0x8a415181bb0696 0x9d40e085050a4e 0xe3422581db0f06)) (q (w 0x441f1800502a6 0xde418d834f0742 0x1e9c1e4840d0016 0x1a4204817d039e) (w 0x1fac49c400580a2 0x112c6538d7f1bde 0xf8c0a98801071a 0x1384034840d0022))))) (q (q (q (q (w 0x6ee0be81cf000a 0x6ec35981ff1b69 0x441f1800509c2 0x24c0a981cf1b26) (w 0x1e9a002c069081a 0x103400285551132 0x76a0a9c0690812 0x1484292878d158a)) (q (w 0x329c1d0838d0896 0x11341c6844b0936 0x23a41d180310016 0x1034002817d039e) (w 0x3852002c15300d2 0x1603480050156 0x1034002800b11c1 0x352c033400580d2))) (q (q (w 0xe342258011125a 0x654257802b02fa 0xdf2033c069000a 0x19c42c8e4502fa) (w 0xe34225800500d2 0x1e944cd827682a7 0x10243d384c10022 0x6ee03481530792)) (q (w 0x54c0dd84af1935 0x14034840d0812 0xc541b587d282a7 0x1a4204840d0aaa) (w 0x364a0ddc067000a 0xdc62b41c18156 0x7041c6844b023e 0x14033840d0126)))) (q (q (q (w 0xf2407c806902a6 0x1602880690376 0x24c0bf40678162 0x7b459e4069877e) (w 0x15c008817d0dba 0x19c0348013000a 0xf8c36e806882a7 0x4c0a9836507aa)) (q (w 0x28c0be80670022 0x24cc0024067800a 0x1f72002c01300ce 0x19e028840b085a) (w 0x422034c005081d 0xcc653415387a6 0xc5423a815282fb 0x5fe028831a82a7))) (q (q (w 0x1eb20ddc0510fb5 0x14442241c180a2 0x7b60288984839f 0x1efa0ffc0511365) (w 0x1443ee422980a2 0x606028818084eb 0x11c213bc0510ee1 0x1442ed42a380a2)) (q (w 0xc5e0288b38862b 0x2b0218cc0511101 0x14440e431b80a2 0xdae02889de869f) (w 0x18ca1bec051119d 0x14448243d580a2 0x1026028863487e7 0x287a205c0511741))))))) (q (q (q (q (q (q (w 0x144636440d80a2 0x11c6028889e88bf 0x19f223ac0511969 0x1444b2447d80a2) (w 0x12e60288b30890b 0x386a25dc0511c95 0x1443cb44bd80a2 0x13160288d46897f)) (q (w 0x1f7a063c051018d 0x14407c44c780a2 0x79602881e481f3 0x30a20fac05103e9) (w 0x14442b44eb80a2 0x110e02884428a0b 0x92a284c0510bc9 0x14429d424b80a2))) (q (q (w 0x28b425887ba80a3 0x13c40f1830b060e 0x146d8453b8dde 0xe6c38c455592f2) (w 0xc2c2c989008ad3 0xc1c227457b8612 0xc141cd444f8612 0x1664227439b8612)) (q (w 0x1a522edc71b089f 0xc14139444f889e 0x1bfc2b442738616 0xc1c182876d0e2e) (w 0x1c8a2b4c7230612 0x24c2b445df93de 0xbd4148822f04da 0xac2d687230e06)))) (q (q (q (w 0x1e2438e4569803a 0x149418583050ad2 0x184a2b4c4f10b5a 0x15a465345e39156) (w 0x1c8a2b4c2f50a4a 0x15a62b485e58ae2 0x17b62bb8525116d 0x86417a81490605)) (q (w 0x1a547338dd88be7 0x17b401882910be6 0x9cc38e45f38e46 0x1b042f9870284e7) (w 0xc2c18289ee8be7 0x60c59b87ce8bf3 0x64428785e30a4a 0x17e438e8219037a))) (q (q (w 0x64616486c10e3e 0xe8c030807b0c81 0x13740dc81b50a7a 0x60c01b87cf186e) (w 0xbd40c881f703f2 0x1c741e682190a4a 0x1c7c36087230bf2 0x86417a82fd026e)) (q (w 0xc0c36087230522 0x86417a87230522 0x17cc36085690e06 0x6460cb83e280c3) (w 0xbf61b281951405 0x15a618383050ed9 0x178e292879b0e35 0x178c12b83cd04e5))))) (q (q (q (q (w 0x1bbc36082f504ca 0x1842f2853b0e3e 0x18437785e50af6 0x1c642be839a80c3) (w 0x186030872304e7 0xfca17ac3cd1b35 0x18440f2453b81f6 0x9d20f2c3cd0aaa)) (q (w 0xc5a2f1c0590666 0x17e627085f380b2 0x1c7418583050bbd 0x18363e3871c8bbf) (w 0x72c2b48dc30e2d 0x1842c9802b0dde 0xc840c046118bbe 0xf340e58619176a))) (q (q (w 0x1c6c12b82728643 0xc8437785990e46 0x9ce0308265079a 0x1a5410680370ecd) (w 0x149c5f980eb057e 0xc1c182819d03a6 0x1c6c03084fb0e2e 0x1c7c0f1801d0b2a)) (q (w 0x177c2d7861104e6 0x9ce1e68a3083c7 0x177c291871700c2 0x329c2bd851f0e3e) (w 0x1bba2bdc74b03c6 0x1c7c38b857b09da 0x1d2c653851f0a46 0x17940f180610bbe)))) (q (q (q (w 0x1b642b487e080c3 0x19ec36c41e380c2 0x9cc38f44ed80c2 0x13b4292851f0d82) (w 0x15a438b801f0c1a 0x1b640f186ef05ce 0x15bc391427380c2 0x1c5a139c71904e6)) (q (w 0x9cc0ca856906ae 0xe6a139c0610db2 0x1c64276c7230ade 0x1bbc13985da8af7) (w 0x15c34a45db83c6 0x20422edc7170bb6 0x1b64184830715aa 0x78c377859900c2))) (q (q (w 0x176c2bd82730e36 0x1bbc139871b089e 0x1c8a0f1c56903c6 0x113e65382738ad6) (w 0x197a2b4c5250d81 0xbac360842319a6 0x308c03086d90e06 0xbac3608e010e32)) (q (w 0xc2418285b90896 0xbae03086d90e06 0x78c184830b0a91 0x7c3b687168847) (w 0x1b64182c307060a 0x9cc211430780c2 0xc1e0f1822f060e 0x268463f82dd0301)))))) (q (q (q (q (q (w 0x164c01886ef01d6 0xa140d6844f03c6 0x1c64059830704fe 0x1b640f182eb09da) (w 0x29842b442eb80c2 0xc1e17580610db2 0x1c72211c52105d5 0x1c8a183c423060e)) (q (w 0xe6e2da87190736 0x16bc2da8b59060d 0x78c184830b05d6 0x9ce0f1827317e2) (w 0x9dc41842eb8a4a 0xc2c5ac43078aaa 0x78e2da81e30612 0x1b640f18be70735))) (q (q (w 0x9cc17586c100c2 0x18603086d9060a 0x2bca0f1c093120d 0x1d742c98033114a) (w 0xbae1b0817e84e7 0xc1602180e10239 0xc26490829d0301 0xc2e01581991a79)) (q (w 0x38a443280b504e5 0xc2e1858273803e 0x4721b0c0ad0c51 0x7c2c981151ad6) (w 0x5fa185c30b03b6 0xd1c1e384b906c6 0xd1e57e8adb033e 0x4d21cdc3c702fd)))) (q (q (q (w 0x229461244238092 0x2e441358d450b26 0x38a401f8d450c7a 0xac2d981db0e82) (w 0xc42c988550066 0x20946f4444f806e 0x18f40ce8cdd1c0e 0xc0c10782210416)) (q (w 0x21042d98d45096e 0xc470485930ea6 0xc4099813710aa 0x1172227c037089e) (w 0xcb440744ed81da 0x168c1a48507095a 0xcc01884ed039e 0x114423843498056))) (q (q (w 0x11c670f8af288a3 0x6c3f1816500e9 0xdfc23881ff102a 0x38a401e863d17d2) (w 0x164c3488e09006e 0xd241b180331a82 0xd940158031089e 0x113c01580310692)) (q (w 0x366c49f84ac8037 0x16cc0ed8d6b06ca 0xdc2c9802b0062 0x6e227801b007b) (w 0x157a1a4c4570fe5 0x38542afc5e7008e 0xd945d487e30ad3 0x15ee227802b0062))))) (q (q (q (q (w 0x104c6a081c10abd 0x2ea42bd81ff182a 0xd9400d836308a2 0x1146227802b0062) (w 0xb540cc83491289 0x16cc22881db0396 0x6c01b802b0062 0x2d3c0ce84ac8693)) (q (w 0x15a45d4445185aa 0x12b44de855f83da 0x11440ed844f115a 0xdc00d83490062) (w 0x15a600a85b30056 0x7b43cf816503d1 0x16a402388d882cb 0x59428b850b037a))) (q (q (w 0x25145d483c71a82 0x1c2b4819f14da 0x247477e8183002a 0x11440ed844f115a) (w 0xdc00d83490062 0x5a0b2c5b30056 0xcdc26c81e98372 0xcb41cd84588ad3)) (q (w 0x26f4283855f0b46 0x22b40b28569095a 0xc422881db089e 0xac01b801b0692) (w 0x188c5d4401b8b66 0x76c0748165829a 0x4c47085b309c2 0x2d405880ab006e)))) (q (q (q (w 0xd26018802b0036 0xac01885170c35 0x2ac05a81648737 0x2c42d984e103b6) (w 0xdc00d801311c2 0x11463e482c2889f 0xb7c018844f0055 0x11441e287f2889f)) (q (w 0x238405a845d089e 0xdc015801b0026 0xd2601883490ace 0x76c1a4847702c9) (w 0x2c405a85b309c2 0x6c00988e10156 0x59601b80310056 0x16cc3f489af1a89))) (q (q (w 0xcc33b8139016a 0x37a42c980b10d22 0x2c40b2803d0156 0x94c0c0401b8036) (w 0xf60e5820917c6 0xfe209cc057062d 0x57c6e441658062 0xd260ad8cb882bf)) (q (w 0xc74198862b030d 0xe542228120889f 0x2162090c5af008e 0x1024469439582de) (w 0xcdc18a444582fe 0xf342ab8445061e 0x218418a4395872a 0x149c20c4315866e))))))))) (q (q (q (q (q (q (q (q (w 0x1116536833709a2 0x11603080450b85 0x7cc3c188010b21 0x11662208c9288a3) (w 0x239a2afc0a10565 0xa9a2b3c1870d1a 0xa9e142805f04a2 0x1b5408c81991015)) (q (w 0xa0a2b4c2e70e96 0x27ec2b480af054e 0xa9e3a582e70daa 0x1b540c683bb08a9) (w 0x46440589fb0e96 0xf321ddc2e7054e 0xeec22a8a250b06 0x202c153818d13f6))) (q (q (w 0x1d2c17386d50232 0x29405985668777 0x6344fd82830126 0x202c3a586d5054e) (w 0xb9c37d82e70232 0x6345e189fa88ab 0x1d2c17386d5054e 0x11540d881191016)) (q (w 0x27ea0c6c2a70776 0x1c4c54f42a79b8e 0x27ec05982830cc6 0x21544fd42e7831a) (w 0x2ed436743bb831a 0xeec36383c1157e 0x9fc54e845f045e 0x1b140c689fb015e)))) (q (q (q (w 0x12b42a086cd05ce 0x30ec66f43bb854e 0xa0c3698093014a 0xc7c4fd85b90776) (w 0x150436682e70d8a 0x632153c44b054e 0x2bc2fb82a70cc6 0x2bc4fd42a793f6)) (q (w 0x63413089fa85cf 0x109454b426185ce 0x17c66f81190da6 0x4661308541054e) (w 0x33c2a0849d0d8d 0x27ec0c680e501d6 0x1541f0832285cf 0xb9c4fd818d015e))) (q (q (w 0x67c36642e78232 0x8fc057855317f6 0x6342a0811905ce 0x27ec047818713f6) (w 0x23c0c34119854e 0x112a047c9fb054e 0x27ec097813715e6 0x109436941198232)) (q (w 0x17c66f808f0232 0x15044fd80af054e 0x27ec3a584a704c2 0x2b7c047cca700bf) (w 0x63644487328233 0x185401b80cf0079 0x17c13642618916 0xa9e59e893e84db))))) (q (q (q (q (w 0xb9e3c185f90edd 0x132a191c95108b5 0x332427543bb80be 0x109658d808e87c3) (w 0x2caa225c05f195d 0x17c437445580be 0x132e02f884c893b 0x7ea2a0c23304d9)) (q (w 0x17c0fc41fb80be 0x7de02f81f683f3 0xc02181c05f0605 0x17c08f430180be) (w 0x47602f811c823f 0xbfa137c05f04dd 0x17c13842ff80be 0x6030800084e3))) (q (q (w 0x173a2b3c0610b99 0x184236456980c2 0xc36030830c88db 0x18122bdc0610c05) (w 0x1842e145a380c2 0x16e602f89988b67 0x9320edc05f03b5 0x18462e424d80c2)) (q (w 0x173602f88088b87 0x62a013c05f004d 0x184042418b80be 0x128e03084a2810b) (w 0x21a2e7c0611139 0x17c4e9408780c2 0x177e02f89748bb7 0x18c22f2c05f1375)))) (q (q (q (w 0x17c29a45f980be 0x180e02f8e688a6b 0x3b82302c05f19d1 0x17c5d9460d80be) (w 0x186e02f87c68c23 0x27a311c05f14f5 0x17c092409f80be 0x84602f8210824b)) (q (w 0x1dda224c05f0891 0x17c241462f80be 0x18c602f8eb08907 0x852030c0610829) (w 0x17c1fc421580be 0x105602f84f687f3 0xba21b7c05f06dd 0x17c0be42e980be))) (q (q (w 0xdde02f837682fb 0xc1227bc05f180d 0x17c185430580be 0x59602f81648617) (w 0x146a090c05f0241 0x3a9c047405f80be 0x18ce04984d68a37 0x76a31ac22f04d9)) (q (w 0xc8475345e38bc6 0x3d40b543218ede 0x36608a80d881eb 0x2d4204fc57d013d) (w 0x15b46ab416b8ade 0x112e2b6844a8c6f 0x100a040c5210101 0x148c1c9440399aa)))))) (q (q (q (q (q (w 0x26666a80988c83 0x150a20ac56f0829 0x1e40884543889a 0xd4e08a83528223) (w 0x61a294c529011d 0x1ba404743bb8776 0x13f627e86ec8c93 0x23a32fc51f011d)) (q (w 0x199e64586658056 0xf5e37383d70da9 0x19ee3488d611d39 0x2b6233ec19508b5) (w 0x149c56d46818032 0x130c0fd468d8956 0x33c08e44c39812 0x1a6e5d881da8d2b))) (q (q (w 0x70e0e1857b0c39 0x23a2bdc0370239 0x213c047461d8fea 0x1aee0d881808d3f) (w 0x61a35fc0b5062d 0x2952360c093069e 0x8dc07084650a8a 0x17c42d9830d16e2)) (q (w 0x2242e985d50bae 0x2ec1a1807f07be 0x16341248143017a 0x10ac04a890b1152) (w 0x22605c815680ff 0x1f9c21383731c71 0x22429188bb0e0a 0x2e470a8159026e)))) (q (q (q (w 0x22429281da8113 0x2b0c09b8bb08113 0x2ee09b8a568173 0x76c29886431586) (w 0x2e604481470172 0x2b0c09b8bb110f9 0x56c561813714ae 0x2e604481470172)) (q (w 0x2e40448b91028d 0x3861e68672817b 0x2ac0c38a2909b5 0x138c47080171d0e) (w 0xe5c19a8019033a 0x1a445458089028e 0x2e429281db0046 0x34dc0c34143817a))) (q (q (w 0x1bb4055849f0466 0x86c1f1801709b6 0x23847438019033a 0x5240ef84e3066a) (w 0x51c2da85af0286 0x2e429281db0112 0x22605c804d017a 0x2f404485231c55)) (q (w 0x1bb40a486908113 0xb417181128173 0x8de1d3862e8287 0x2846ff4249808e) (w 0x15544438050861b 0xdce5ca81da8687 0x2e521efc5230e4d 0x23bc15b44278a72))))) (q (q (q (q (w 0x8cc48642b78c26 0x136e2e7806088cb 0x1bb229ccd2d0ce9 0x1822a2c70901c6) (w 0x10fc3b5833b0b66 0x96a06ec30501ba 0x5fa182c0ab0032 0x15dc52d433b811a)) (q (w 0x174e1f481da887f 0x94612e825105dd 0x23a12ec4fb03b5 0x7404745d58192) (w 0x17c642c808e8baf 0x184e73b8e5d0825 0x296a317c09304dd 0x19c2aa46c58a4a))) (q (q (w 0xcac0bf4067869e 0x177e45385de8657 0x2fc0c0854d03dd 0x14c4064859083df) (w 0xa140f782828d8f 0x1b1c271892110fe 0x3a240068003026e 0x369404741ef9c8e)) (q (w 0x228439e81ee8d8f 0x391c0a984531146 0x45457081ed156a 0x4dc5d881db0162) (w 0x7b602b800f0092 0x7be20b87f70831 0x56e387815b0c95 0x1ce03d838500e5)))) (q (q (q (w 0x2c409b81ed0265 0x53c024815683db 0x702024c0b103da 0x1e1c70a8ac30d02) (w 0x21cc3278049026e 0xa8c2178e14829f 0x1246a0864f029e 0x35043f182a2829f)) (q (w 0x5f20f6c0491c2a 0x53c223856b01d2 0x38ac02581db0a62 0x7040178075009a) (w 0x385400c81371a82 0x3502229c0491586 0x43c0be804905be 0x76c715853108a6))) (q (q (w 0x15ac03a804b009a 0x4dc0e08447005e 0x646a081ed029e 0x53e0248e151586) (w 0x43c0d881e70301 0xcb4457410f80fa 0xbc016817f0302 0xb43d28074805b)) (q (w 0xc1406280cb011a 0x2b0c0558019029e 0x12409b8e151a82 0x2b0c09b8a34829f) (w 0x7b60248e150092 0xb2196c0491c29 0xc1406580c5011a 0xcb40558ac30032))))))) (q (q (q (q (q (q (w 0xb6024813703da 0x4ec05580190c25 0x12409b802d029a 0x3cc0878a9c805b) (w 0x12c03e82270ff2 0x3504017813700ea 0xe54047410f9586 0x138c2b88ee51c5e)) (q (w 0x2ad439e8153021e 0x83c22380ab029e 0x12c0ed853100fa 0x6403a804d1c56) (w 0x35040e0802f026e 0x3854024802d1586 0x124561402d8092 0xbc00c8e14805f))) (q (q (w 0x6c4262402f8092 0xa8203ac20b041a 0x16ac254854d050a 0x6c465f81e700fb) (w 0x541c1807300ea 0x1e9420b817f02a6 0x23426387e313fa 0x4dc18280cb018a)) (q (w 0x2b0c6a0802f005a 0x3160248e150156 0x13640ed85c909f9 0x6c40d683451802) (w 0xb7c0c080f3053e 0x44c06782c904b2 0x2fc60c81430216 0x9dc6a083a3026e)))) (q (q (q (w 0x10b40e08385098e 0x3854062802d1586 0x21ac04740bf8092 0x2b0c60081cd0a16) (w 0x385449084e30ae2 0x6ac00b40f3888e 0x8f408380f300ca 0x6041e989210866)) (q (w 0x168416f82e306d6 0xe0c1c284c70202 0x4dc061808b1586 0x38ba032ce151a82) (w 0x12a429684d10f5e 0x22c03285ab0ab6 0x4dc20380bf0186 0x106c0558d41005e))) (q (q (w 0x6ec223834d04ee 0xb421681c10706 0x1960248e15018a 0x111c20d87d90b55) (w 0x38bc0e082770706 0x2ac0328419066e 0xb40248e15018a 0x24242e48ba8817f)) (q (w 0x22c0c0822503b6 0x4dc50480c309c6 0x83c5618d411c2a 0x96435d408b9c5e) (w 0xcdc05f82e30116 0x19455a841900e6 0x350401783a3026e 0x2b0c21684c70156))))) (q (q (q (q (w 0x12470a80c50382 0x131c1ce402d805a 0x12620d8554805f 0x1a42032c95502fd) (w 0x16e2039c677027a 0xf24207408b8a46 0x30e10281da817f 0x76a062c0891d35)) (q (w 0x1cc6a240f380a6 0x9ba039c0330b26 0x389c0474101851e 0x5fc19c81088217) (w 0x1062087c381098e 0x3a32089c4170816 0x1c447478e911722 0x2cfc19a8ad28277))) (q (q (w 0x16c0028132827b 0x536055895a8287 0xe520a7cccf00cd 0x18d400e40ab8156) (w 0x6ee015837682a7 0x6960d381a503ed 0x76a0d3cc2503b5 0x2f8c0ed41c5838a)) (q (w 0x7b610481da839b 0x1a4a0fbc26103b5 0x74c0ed42058a86 0xefc4b6848c83a7) (w 0x25e14d856f012e 0x23a104c939011d 0x18440ed42279ac6 0x54e0a9808e84b3)))) (q (q (q (w 0x76a130cc7d0039 0xa540a9403d807a 0x9de4f9808e82a7 0x38a2147c4cb030d) (w 0xdc34a429595e6 0xcb62cd848a860b 0x124a19cc7551bf9 0xd160c3884716a6)) (q (w 0x23a1a6cdb5011d 0x1484372436b8b7a 0xe0e438808e8703 0xda21c2c0751729) (w 0x246404743698446 0x102e21085dc880f 0x31e08180fd018d 0xa605080290db5))) (q (q (w 0xc0417f82210a7d 0x123c775873281fb 0x103e1fe849a8207 0xe160cd84270709) (w 0x109e0508315030d 0x114e071842d89ae 0x3612024c049030d 0x254337436186c2)) (q (w 0x26d2246c4d70382 0xdc36044a9816a 0x132e1e68b5a898b 0x1cda13ec33104f9) (w 0x22c38044fd8ade 0x120a045c6f50de2 0x78c200450b8ad6 0x78e1e084210a92)))))) (q (q (q (q (q (w 0x1adc0cd80b50c51 0x3acc200c523011e 0xa1c05a8b948a5b 0x66c38683610a6a) (w 0x14c40f181868a63 0x1c343998339093e 0x78e296870d0ba6 0x61c056819b0c51)) (q (w 0x1e7444489e303b6 0x1c9c3a683a715e6 0xc404581e30062 0x78e226836e8117) (w 0xee2296c5cf0b8d 0xf9c3d543b9889a 0xf4e0b1841307a6 0x136a1dcc0310771))) (q (q (w 0x190c08e83490072 0x24c1b6831b07a6 0x285c0c3841b0852 0x14d413686610592) (w 0x8cc23284e7082a 0x1ac439986db179e 0x113408a83b90e52 0xc404581e301c6)) (q (w 0x78e1ef808e8073 0xc4045844d0072 0x106c2aa86f28073 0xa1c587826a8117) (w 0x1c042b5808b0a6a 0x224a135c0390062 0x2d41a7431b8af6 0x1adc3a68ccf06db)))) (q (q (q (w 0x9ae13580390ad6 0x61a1dcc52504b9 0x14d420d84210aaa 0xe41dc844887a7) (w 0x12dc29a426b84d6 0x155420d87370773 0x113401c8031051e 0x22c1dc428f84d6)) (q (w 0xf6611983d88773 0x185413684c50239 0xb3416583d9051a 0x38c26082210602) (w 0xd142af43018466 0x15521a2c6eb030e 0x14c3c88345091a 0x1bac3b183010ca2))) (q (q (w 0x76c28f87570d72 0xee4071828f0a4a 0xc401c826b089a 0xec42aa88b48603) (w 0xd16148853f027e 0x1054024c0490a69 0x88418143d98c76 0x11341a283d90853)) (q (w 0x19d40468e3e868b 0x30cc23f8093098e 0x61c42383c10566 0xa44537813f00ce) (w 0x1502046c0e3050e 0x15541a7813f0126 0x61c21085348783 0xd14029808d0782))))) (q (q (q (q (w 0x14940ed83b90602 0x113401c8031051e 0xa44024408d84d6 0x2343a686df082a) (w 0x9ac22680390062 0x120c38240398292 0x1cda046c0310093 0xdc033426b83be)) (q (w 0xc062bd8066851f 0x119432e830d030e 0x1514384826b0dae 0x1642046c08d0dda) (w 0x154401882a503be 0x37fc0c3426b8072 0x9ac27180a1005a 0x1544046802d030e))) (q (q (w 0xe601c87090e2a 0x2e54421868d1185 0xc5455181db0336 0x23c0838cea811b) (w 0x11c2083c63103b6 0x2e5442188c30a4e 0xd42135c19b0e02 0x1e740ed826b015a)) (q (w 0x1bc438085fb074e 0xdc1c2426b8b5a 0xd6c551839103b6 0xc361c281da854b) (w 0x1d8c18a840f030d 0xe9c2b08093054a 0x9aa152c5b50e66 0x24c04643458ac2)))) (q (q (q (w 0xa942b78187068a 0x159c2fa408d84d6 0x28bc6638083046a 0xe140ed82190082) (w 0xdc04983150e5e 0x23435882f30ac2 0x9ac152856f030e 0x15846b9408384ca)) (q (w 0x183c1e182f0811b 0xe4423180430ad2 0x26c3b1835b0c4e 0x1ae4375808d084e) (w 0xe9c3fe85ad0b6a 0x105a046cd731076 0x1584049841b1372 0xc54373835b15e6))) (q (q (w 0x1ffc6b9808d0ae2 0x33aa041c0831076 0x278c579408d879a 0x2b46c883848137) (w 0x149c547409b8136 0x24c5ca88431186 0x1e740ed819b0136 0x1d346ca8d5d1d56)) (q (w 0x20e2d680830e4e 0x26e6b582e11d2d 0x41c435808d03b6 0x148c0418115074e) (w 0x2b604185230e6e 0x3a9c083c08d03b5 0x9ae04782358a4a 0x2b604180ad1b6e)))))))) (q (q (q (q (q (q (q (w 0x78c4358ef1020d 0x20c05687270dea 0x123c06e8af2815b 0x120c435842709ae) (w 0x1bdc35686d5074e 0x148c39b85230072 0x37601c80ad0106 0x3a9a0f1c7370de1)) (q (w 0xcfc36d81e3085a 0x2b4041811501ba 0xabc26b40dd8072 0x21ac21381e388aa) (w 0x1bd43a686df011e 0x20c05680dd07be 0x24c08940838072 0xcc417984d7006e))) (q (q (w 0xe7c026863c815b 0x76c3db83a30762 0xcc426883cd1ca2 0x7c38085fb0aaa) (w 0xc5453340dd8b6a 0x139424441138072 0xb2c03085c7075e 0x10441685b3059a)) (q (w 0x76c08d809d0432 0xdc1a78385030e 0x1ae413d86170126 0x20c06e85b50eae) (w 0xa9a030c1150072 0x61c19882f3006e 0x37408980610ade 0x191a030c0830072)))) (q (q (q (w 0xe8c1d8839f009a 0xf3472881db0f6e 0x36542aa833109a2 0xe42da80610e9a) (w 0x174a030c083003e 0x174a06ec01f011a 0x7c01c80dd1ca2 0x4f2030c0610106)) (q (w 0x289c18d40dd80a6 0x160424686ea8227 0x76c13e83a30766 0x1ffc2aa811301ba) (w 0x13441e68d5d01c6 0x1ffc6b98a270aaa 0x37603080830072 0x109c089c45909ad))) (q (q (w 0x20c36a808b0772 0x22e01c80dd00c2 0xe41e68a310105 0x4f642385348237) (w 0x166408d84f503b5 0xe0a045c0dd0116 0x46e045886b01ba 0x1d8c13dc51f0e6d)) (q (w 0x14d40a78a6e84fb 0x1cda0a7c5550836 0x4f2152c29116da 0x53c0c382a5082a) (w 0x374030808304fa 0x22e08d808b10d6 0x46e0c381e30829 0x1bd41e684270f9a))))) (q (q (q (q (w 0x21ac1b5413d8e9a 0x37404586df027a 0x18601c808300c2 0x1bb43848aa303a9) (w 0x389c38285231222 0x13f40c3408380c2 0x151438481df015a 0x20c03087150dda)) (q (w 0x1c2401c84528107 0x18404186d70dda 0x22c13d87108117 0x1c24376808310c6) (w 0x66c45e406180c2 0x22e0a480608107 0x1f3c572833b0289 0x122056c409079a))) (q (q (w 0x22c38a856f1c4e 0x126030802d030e 0x113c01b87bd0451 0xe5c27180a10e6a) (w 0x4541e68ac30842 0x22c38a85450072 0x124030802d030e 0x12632f87108073)) (q (w 0x389c38a856f0072 0x18401681870116 0x18628587008073 0x3dc247408b8de2) (w 0xc2c019867701bb 0x22e378808b0c0a 0x135c2e780430239 0xb4410f85c701ba)))) (q (q (q (w 0x37622a830305a6 0x12dc03080330cee 0x1ab437b808b0daa 0x76a030c6f10e02) (w 0x33c08e80470802 0x1a2452d86b7068e 0x18142918593059e 0x1842c980390a16)) (q (w 0x22c22684828117 0x1982045c0610b26 0x61a07bc29b07da 0x4f6399842106c2) (w 0x66c09e80f70a69 0x29b207bc70d0e66 0x61c20d8c9d0126 0x1b6c5e784150a6a))) (q (q (w 0x1c3436281db01ee 0x1842c9808b0e66 0x22e19c81da80c3 0x4f610c84a51de9) (w 0x148c1d381151ad6 0x53e379849a828b 0x78e22a82af0c29 0x4f602383a70279)) (q (w 0x26f40678ae707a9 0x11c01c811d079a 0x8a6030808d03b6 0x1854067899707a9) (w 0x148c4de813d03b6 0x38209ec3cd0dd6 0x61c21087ff17d6 0x4f401c83cd04ae)))))) (q (q (q (q (q (w 0xe41e68257030e 0x8a412b81870052 0x4f603083cd0072 0x8a618a8d7504d5) (w 0xd4c0b1819f0159 0x76c11a82ad142e 0x18141e689bd011a 0x4f401c86f10452)) (q (w 0x25c330408d80c2 0x61c2108229011a 0x18409e8733062a 0x95c213811a811b) (w 0x1bc4399808d0db6 0xe403083cd027a 0x10847548b3a80c3 0x12ea04bc187011b))) (q (q (w 0xcc41b6842f060a 0x1d0208dc3430aaa 0x46c1b285bb060a 0x4f601c806109f6) (w 0x174a114caad13b9 0x11341b28e0914e6 0x9ae7758186846b 0x9ee1b28461060e)) (q (w 0x29cc019879d03b5 0x9ec59d84ed0746 0x4f411a8365022a 0x366a09ec03900c2) (w 0x18409e83cd1462 0x108411440618072 0x1544047413d830e 0x18438285231a8a)))) (q (q (q (w 0x8d62e581868453 0x8a4030896f062a 0x8a408d81548453 0xc0208dc0610072) (w 0xcc421784bb019e 0x81409e827b8aaa 0x1c5408a811b0dae 0xe4114836500c2)) (q (w 0xf345398d9a80c3 0xe4114836500c2 0x3861e580e080c3 0x18208dc1e3011d) (w 0xed41cc413d8292 0x642bc41e3864e 0xa8c3eb85c1000a 0x2b20f1c36503c6))) (q (q (w 0x8a61e6819f137a 0x440cb86711a75 0x26f420480ad065e 0xe400c8229079a) (w 0x2b0c6a08e15026e 0x1832056c061022a 0x1cc0168187018a 0x18409e8715022a)) (q (w 0xb409b803903c6 0x1845618e151a82 0x1ada030c0ad022a 0xac04784af1592) (w 0x18401583f900c2 0x232c0238b20815b 0x273a062c1db0e66 0x2b209ec4b3096a))))) (q (q (q (q (w 0xeea0f1c0611d4e 0x147c3b142298f9a 0x2b4518889484fb 0x2b60f18061095e) (w 0x20a0f1c19515b5 0xff42ed86450096 0x78c579808f030e 0xe43998497018a)) (q (w 0x357c08a8447015a 0x65425440c580c2 0xe1c01b8a5c8547 0x31472881db1196) (w 0x3fc4fe40c580c2 0x1d944ce830f066e 0x1ccc3ff8a85032a 0x2b401c87330906))) (q (q (w 0x1846af8115088e 0x1af433e40ff818a 0x6544da80930f2a 0xa9e3ff82a58aaa) (w 0x31407f827d011e 0x18408a84471abe 0x76a062c039015a 0x355404740838106)) (q (w 0x2b40f1803881ff 0x10840fe808e84fb 0x3a9c0f181870ade 0x31405680610072) (w 0x145434241e38292 0x8bc049826c83fb 0xab6311801d072a 0x1bc4168c1a315e5)))) (q (q (q (w 0x314056803905a7 0x15c414882ac85c3 0x46c1d542ad82d2 0xb8415681870ffe) (w 0x78c06280ad0072 0x14a208dc0611d4e 0x3a3c71587ff0b2e 0x78c08d802d0172)) (q (w 0x5e208dc061022a 0xe415181870ade 0xa8e306818683c7 0x1840f18e511129) (w 0x78e06280ad0236 0xab63ff857102d1 0x9561fa82550481 0xb8602c8ea91135))) (q (q (w 0x78c156806107ad 0xbc60628039015a 0x9861488261011d 0xbc413082e11129) (w 0x18415281870842 0x3140f182ad0236 0xe60a48039015a 0x1b438a827d0545)) (q (w 0x75403087110a56 0x1b432f40ad8072 0x2b443180610e22 0x1b404740398072) (w 0x31643281da815b 0x33c06a8e3508b9 0x78e01c86488237 0xe4130c6e90699))))))) (q (q (q (w 0xc40f1427d8062 0xacc049886483c7 0xa8e28081870842 0x8cc1798037056d) (w 0x1e0c01882a30702 0x78c70881e101c6 0x23a0f1c03904fa 0x9f637482339c12)) (q (w 0x12b4139814503b5 0x12dc06e41458de2 0xcc33b81450daa 0x9f437486f1011e) (w 0x37601c86ad0dee 0x7d402983490c79 0xcc276846108de 0x366c1b28507011e))) (q (w 0x45437484ad01ba 0x1ba452d803903c6 0xb2403740dd8072 0xfcc1de83e7105a) (w 0x7d410780ed039e 0x16426485bb01f6 0x26f40288b431676 0x14625683650a0e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,218255339962378),(2,14161666199),(4,1277980),(13,118205755318287),(14,15704932475),(15,13893034107),(16,128654806835287),(17,6899870500373311791134),(19,737845512785097024938428432422),(20,581898014753630906328421752855),(21,15704481907),(22,1761313),(23,954876934013198478),(24,14630740083),(25,102265118482547),(28,15503671327),(30,1058448727105191982),(34,14351922699557398528015),(36,128651048697920),(40,2620650656996730786485870545675384372863655968),(46,102815008677952),(47,126452025442351),(48,129208119935007),(49,62870636585529175610343564),(50,968390482211733654),(51,1040449725315358862),(52,972895730905170071),(53,128657491681403),(54,128655343706176),(57,837756400364838945),(58,833264898855452814),(60,118210050777247),(62,39216688530718176048950521532924608662),(63,164716273731138326809206290220923505311769),(64,544992184458731567),(65,8634116660276856209454),(66,2312449737668461176812097617125410),(67,4206118886174890352650),(68,129208119320609),(69,8523413677836461826094),(70,8670956116769457758240),(71,8188248174),(75,8670956120623520096288),(76,69519949927279535533473871),(77,2297229951784391287302648035117810616753315871),(79,391845606865551379),(85,1040449721691234418),(86,1053944575305826368),(92,102265185058849),(93,113810125037601),(94,10671218721),(95,972895731307823218),(97,792727004046802990),(98,837770146072125486),(99,66800678634038988901654678),(100,7986405406),(108,981886983817388059),(110,71031254609129318616662047),(112,71032915284526946693070962),(121,113809185431598),(122,981886975428763675),(123,38385637015236807501523521726612774944),(124,118211728760977),(125,1058466322848489614),(126,819734301381197856),(127,8634004070281809608782),(128,4353724365610353369110),(129,113255872389152),(130,549504033107746863),(131,1058472918306930734),(132,995415378846400626),(133,981886981267898432),(135,8154442783510117359761),(136,69822365953252905672663086),(137,4538308918079299772438),(140,1053968770467315830),(141,8080583697384169791515),(142,17594266632206),(143,17594266599438),(144,37177826616394118884220950),(145,932347938948333688),(146,1053942375476756512),(147,680069384403935246),(148,463043376429896875759546654734),(149,720663361889706129),(156,118211392823446),(157,15704342561),(158,827471),(159,119309226369078),(160,102816082419832),(161,950373332574011551),(163,10200817688),(165,1053962170176331806),(166,118211594543257),(167,963872580207853600),(168,837769593967460406),(169,70726625091006877292240918),(170,117661637206080),(171,10201727009),(173,126453501706273),(175,968374535870193809),(178,119858982183022),(180,986406528108871734),(181,544983388365709337),(182,129202213765184),(183,1040451924875460722),(184,194621209395299),(185,14905419600110310195234),(188,113811735363694),(190,837755850273480814),(191,14228750536),(192,12081004712),(195,1753174),(196,1053962170042114076),(197,727941992323222015751049527336),(198,927789357363478560),(200,1058472919314014322),(202,120410953375858),(209,120404644347993),(210,495427298246606889),(211,95661874151456),(219,100617462112370),(220,1908873),(221,128650578870327),(223,83568991150113),(224,119311441690777),(225,297137347494842347175700660264),(226,102815948431406),(230,842268248410013742),(231,14832853192),(233,15503999022),(234,127005874454574),(237,1425454),(239,12281831488),(240,126458467835994),(241,8043618148894336352287),(242,1058472920455176306),(244,1049447575969775758),(246,1058448728111824942),(247,981902929555538035),(248,117661637238967),(250,1067469673812541582),(251,71031291376486438624559135),(252,495422350444281870),(253,495422350444249102),(254,70727916309024102689472544),(255,7933050324479871901896),(256,102816485367922),(257,14563270688),(258,819742003801514048),(260,981886981402181742),(264,64469789108232476598198605441363394594),(266,128650981564526),(267,127006882013353),(269,1058472918575866001),(275,1053962167626154094),(276,8523413689377240277102),(277,64985297322948375783669774),(280,837769590141739040),(281,837735509308366958),(282,117653113405472),(283,66196436751851297194631182),(285,16443154546),(286,134155586650226),(287,102816619585650),(289,100067639189619),(290,97314161918031),(292,66196436751851298201272351),(293,581898015011997952938223976562),(294,299617157025066729637415583816),(295,127005405601937),(296,115461137539186),(297,102816485294234),(298,604181238061297200779742331059),(299,8338914727845095194738),(300,8670811923511693918240),(301,7969808679346279465096),(302,15503843374),(304,1035930177064820794),(305,53199193202680189032800401),(307,35968458011863079559888927),(308,4390617853758443618327),(309,117655865098272),(310,531455546046693398),(311,531455546046595094),(312,531454995955236886),(314,977397681265098894),(315,1053962167491870784),(316,6899906540717217112215),(317,581901642010853766051817324575),(320,70428452365695938834120819),(325,11053922031468704976763639736124109587891098009634),(327,1040449725315358735),(329,15503999159),(330,7600896295526709526560),(339,571994494476241355027238879263),(344,69823841746828046554751146),(346,4501298320399321505818),(349,8634062633025789968498),(350,8634112174265387573287),(360,986354846498676768),(361,66196289520195374445707296),(362,1058448728514674830),(363,8486344543255389225080),(365,134155586912370),(371,1058472370699198575),(372,67077927714919),(373,1058462474557808840),(374,35737886392351),(375,134154512908402),(378,71032915284523648158122098),(379,2914833287466285522966),(380,4058499894839557218318),(382,1058466323385409650),(383,35738154893344),(385,35737886392352),(388,101717107900569),(390,1040432129304018990),(393,981902930159788147),(394,129208120172658),(395,118211392749710),(396,118211392954527),(397,65591863557932041686474778),(400,927844339320504431),(401,8080619744877047636000),(405,1040449725651321031),(406,62264992912926418579750943),(414,113810125045913),(415,8043708259925788049435),(417,8671010166568365187224),(420,6174547985),(421,124807254859944),(426,544992185599664183),(427,118211594543287),(430,544750443698991235197847158899),(435,102816619552927),(436,129204361732241),(439,927843786007953466),(440,4538444013425616412704),(441,1040432681274490926),(442,269902968788146322503121567778),(443,67077927714871),(444,113813212414094),(445,121510666289355),(446,986402131404865678),(447,111611974221965),(448,126456051916854),(449,1053944575574327354),(452,1058466322915647630),(453,8043613682685285965914),(455,18279035125076699032666660217813532742),(456,495439944778072078),(457,495439944778039310),(458,1040449721489907826),(459,13893034017),(461,112711351361651),(466,1035945568885145632),(477,117655932395630),(482,130305953980587),(484,118211795902578),(485,120410819158130),(486,129208120270962),(488,117661972979827),(489,571990864562561298478777434144),(490,986400482003206258),(494,2914833287466285522969),(496,581898014790398278840720031775),(497,1058472919313989746),(498,463043376429959936050941132831),(500,8188248111),(501,15436013623),(503,1053962169773678616),(504,121508115734677),(505,120410617757896),(508,100063746351214),(509,127005338452127),(511,69823841881953629843873951),(513,69520835506141545387188306),(514,990912328102273183),(515,126452025442368),(516,1058472920589369458),(517,8043483056852192387104),(518,842273747646120104),(520,8634062632476034154611),(522,4501550537373160759328),(529,87421510402193),(530,128658296488054),(532,35737886261265),(537,66497783087353573571510412),(538,819754099772031030),(539,8117414156033902870561),(542,50029926785041),(543,63229301055543),(545,6752305564330484818070),(546,1040449723436286066),(547,10604183585),(548,119854687215726),(549,4464575984431777832985),(550,12214788211),(551,8523328116583991533599),(552,126456052006959),(554,544971293066715168),(559,842274297670369447),(566,30226576990133590396829724),(570,842274297670369430),(572,100066161795102),(573,1053962171786944566),(574,986406526230118514),(576,47834259185689),(578,995414279334756552),(579,83567246057496),(580,57179973885999),(581,391843406298734606),(583,6174662688),(584,4353841476793455075353),(585,119852807954519),(586,819738700904136727),(588,6174670880),(589,5906235424),(590,67077591982135),(592,3210026233039958564878),(593,14942074387581001416719),(595,12215115830),(597,15705358563),(598,15436898419),(599,15705333875),(600,11677851755),(603,102266795671609),(604,986399382491603098),(606,8080642294766793973914),(607,6936818041063652671602),(609,35969601881146179354746894),(611,116562259992721),(612,113811735838895),(613,1058472919918108786),(615,1017933926738837618),(618,842273747042017394),(619,17594266632214),(624,129205167054999),(625,12214255649),(627,517946946456313882),(629,1058466322848104590),(631,15638003880),(633,12215058489),(634,67078128672815),(635,117659958984814),(636,70729835076710823032373384),(639,134705409581170),(640,968376186748395635),(641,86864707313694),(642,71032288036674493754171456),(644,7933018782787859325073),(649,127005875183673),(650,292766415130460189),(653,128656685875318),(654,126454038265912),(659,124808731189362),(662,2028377149487147582856308617043978),(665,7600878292668978028559),(666,4501537027124034469920),(667,8338910223695779127410),(668,6715317454405227692064),(669,8670956118424497504398),(671,100065222270992),(675,9039972078437486870642),(677,16443416690),(678,134704335839346),(679,117655731068992),(681,842273746773524594),(682,127008090284239),(683,124259244089458),(684,1035927980457787422),(686,544998782736703544),(687,4243161012903638130719),(689,1058473471284658290),(690,968391028410359922),(691,222653386473482),(692,224852409729034),(700,7859263322892843270280),(701,78617229123610),(703,123314861355260900778098742),(704,4464648038178196152352),(705,1040433780786192499),(707,544992185129902127),(708,292751570045681678),(709,70730204155713530868023338),(712,67078129041455),(718,1058466323385409711),(721,1837523629186318408),(724,6715326447308683608094),(728,128107132076235),(731,129206509478058),(733,986405979695562867),(735,127558852731046),(737,1841990941372817435),(738,1053944577856069660),(740,8486213886632345853985),(742,544983387358937113),(744,963870386419859479),(746,67077591719966),(747,128654806794350),(748,8670811988390866919538),(751,69521278336098903370973231),(752,14610375311811408511034),(753,977399330868158510),(754,67078330368103),(755,7600743148397011525664),(756,3350823),(757,11031603344631304355874),(758,67077927264303),(759,101709188030496),(760,1053962174001496174),(761,118211392954518),(763,101167352111254),(764,8188272743),(766,129206173704365),(767,680093575471693855),(768,824246703410585742),(769,819738699427610656),(771,3252579),(772,963800558974787610),(773,1062978719843836079),(778,391843406298734618),(780,124257364779122),(781,8188248167),(782,126458199490670),(783,463901001410535466),(784,5302206478),(786,63229301415995),(789,396364600662482975),(790,66527366152217),(791,680108418677530662),(792,67078128787503),(793,83015275634714),(794,806209208243904534),(795,544992185599778838),(796,842273745968218226),(800,43985767284750),(804,126452025417838),(807,120411020517490),(809,945869731537051763),(811,1099002568590942322),(817,102816686727282),(818,128650780237934),(819,1053968764561678383),(820,846779546565165170),(821,120409074057373),(822,842274297670320242),(825,1017928976990388338),(828,986407080079573106),(829,8633913982896099409950),(830,990912328974418034),(831,851283145856974962),(833,126454307012641),(835,1017933376915914866),(842,85214298890254),(845,87971601784878),(847,927828392845164574),(850,1058472919582457970),(852,986402129592967232),(857,86869069914142),(859,14362271859),(862,85214298890262),(863,118211393020046),(865,128655411290235),(866,64878904041519),(867,1035930177064779834),(868,8375353294700285845542),(872,126458199466099),(878,126458199982199),(884,15436013683),(889,117660227149882),(902,113257684557902),(912,118211795632242),(927,837756400364838942),(932,113812741693455),(941,963836846080000032),(942,963872583094001753),(944,1040449723973427314),(951,15436726383),(953,62266395009586261450416160),(954,113813011112078),(956,12148154512),(957,118761685925959),(958,98967590600768),(959,15638143153),(960,111611974123661),(961,15436464239),(962,128657491189793),(963,990912328974811250),(966,126454038577241),(968,1058459725644046478),(969,1058459725644292241),(972,126453501706321),(974,4501550533524869996576),(976,5905842193),(977,1058448729051603058),(978,14497276047),(980,360331405596942367),(984,86871082934302),(986,109413957820530),(987,36876702105751971378356256),(993,1040455772629704902),(994,842273747041992818),(997,6161744005855139651682),(998,127008761372879),(999,1058473471284396146),(1000,963800558974787598),(1002,113261912137782),(1008,102816619053134),(1009,14430052505),(1010,74055414373065701268734066),(1012,11812593815),(1014,119859250684011),(1015,995409330659524750),(1016,126458199482487),(1017,842273197286178931),(1018,15436791927),(1020,102816619290738),(1021,8375664079363223412878),(1023,14362787959),(1024,15436529783),(1026,842273197487636595),(1027,59378997256240),(1030,8043744274978979127376),(1032,968374535870169230),(1033,35737282363430),(1035,545000433010802744),(1036,66527366414392),(1037,35738154819616),(1040,8523287577596651708530),(1041,968361891486441614),(1042,66527366144025),(1043,932341340871843994),(1045,15503999127),(1046,292766965087731744),(1047,15638077608),(1049,120410416455834),(1050,932356186829086879),(1051,120410080534685),(1052,127007553347743),(1053,113261912449102),(1054,7932924208287813410846),(1055,117659958960192),(1059,117659958714422),(1060,932341891634380959),(1061,117658348347422),(1063,113260301770782),(1064,292764214429425678),(1066,986391133402873998),(1068,128657491943547),(1069,544992736429408312),(1070,79170743304224),(1071,932341340804694166),(1073,12214788160),(1075,968391028141899890),(1076,968388282987126926),(1077,128657491705979),(1078,10201276503),(1080,128655343607866),(1081,120410952818802),(1084,8486340029205837258813),(1085,8043618185731868467257),(1087,55315034689386229911437448),(1089,968388282987135121),(1090,10469965857),(1092,66526292607008),(1094,4058499894839288782862),(1095,9664659489),(1096,8486340030308973068315),(1098,15704899695),(1099,977382834770772112),(1101,127007553347726),(1104,981886983012835361),(1105,968376734893449369),(1106,102265050841121),(1112,981870486042968096),(1113,102816753819802),(1114,117655864999968),(1116,127008761110678),(1119,10470228001),(1120,70730203781850436070662176),(1121,127008761127078),(1123,83567246254135),(1124,517972787932512298),(1128,15503999119),(1134,14362542169),(1135,113810192195734),(1136,1058466322848465038),(1138,35738087563281),(1140,118211460325521),(1142,247715573772009494),(1147,495455338007896111),(1150,963870381117456416),(1151,7600842271569211555862),(1156,463901001410535438),(1159,914297800673083418),(1160,100063746310208),(1162,96218677321870),(1164,15435948096),(1167,1058455326389821582),(1168,12282306713),(1180,119859250684024),(1181,972895730905194646),(1185,968389380955103382),(1186,14430126247),(1189,936862535503962271),(1190,114363102478503),(1194,118211594494102),(1196,747680009636225049),(1199,113811266068649),(1203,13960339658),(1204,66527702081584),(1205,97314161885264),(1207,13825089600),(1209,124806650757288),(1214,87421443186721),(1217,129207314784410),(1219,481939042305957930),(1220,62266542601553249636319264),(1221,553978492321464352),(1222,1058466322915647686),(1223,6715263390866586460175),(1224,63173938059685388611739663),(1225,553960348433203222),(1226,96217939001497),(1233,100616052662417),(1235,4353683833214512390166),(1237,247715023881977881),(1246,129207784661197),(1247,129207784562893),(1248,534854176828936409132123234440),(1249,788217356233130129),(1253,7600770169992560951310),(1254,986376289995956366),(1255,7248609359),(1264,8523332624587973640208),(1265,119856968712281),(1266,292764215503224857),(1268,15571149026),(1273,128657491189824),(1274,986375740105891982),(1279,8633859946850014077069),(1280,121510666248348),(1283,4464643547774251884569),(1285,711652308370792478),(1286,6641625099887354978334),(1288,534855082600846817327569305679),(1304,127008761307311),(1305,8043618185727237677083),(1309,1058466873409683661),(1314,725166959234351120),(1315,56630687948874),(1316,544983389036994592),(1319,10738720922),(1320,102815075917981),(1323,113810192195737),(1325,64878904459323),(1329,544992185129762863),(1330,4464503914743112024095),(1333,8670992143371077992590),(1344,1053962173465026702),(1347,8634058125026035843231),(1349,1058472916629209118),(1350,1058432781971808286),(1353,127008090284191),(1354,113260301525022),(1358,12349530255),(1360,1058448728716075162),(1366,698105774689484831),(1367,14564376781),(1368,396364601467789343),(1370,14430126223),(1373,972895730301067417),(1374,127008022716505),(1377,10604380193),(1379,824258249557745814),(1382,128104850071694),(1391,128658297176175),(1393,8634058125027579388063),(1394,127008761258150),(1397,127008761110687),(1399,927843783725760544),(1401,5906227232),(1406,127008090284215),(1415,127005942538393),(1419,4058639516323945988113),(1421,15705358447),(1422,788217356501598353),(1424,495431696293117966),(1427,1058470170803519662),(1430,130307833036971),(1431,972886933268275348),(1433,819740898450939932),(1434,1062970472500002995),(1439,127007553347729),(1440,113810125045910),(1441,118761685901495),(1444,806210858115325990),(1445,120409073991837),(1453,127008761307319),(1455,127558852665527),(1460,113261912383542),(1462,128655075172406),(1463,1058449279075868826),(1465,12214255646),(1466,109413152407694),(1467,936862535235526815),(1470,8670987648019868508330),(1471,8670987648019868377263),(1475,127558852731055),(1476,1040428282691272873),(1477,11812593834),(1478,3837386685927263756335),(1480,10671562897),(1490,101717040857255),(1491,113254932553775),(1492,927828388952268815),(1495,837768498281513018),(1498,129207784399021),(1500,896281202939060246),(1501,66527366225945),(1510,12416606375),(1511,113261912113209),(1517,1035945575864393792),(1523,118209782366383),(1524,1058442131310518414),(1529,1053962723422486682),(1530,118209245339802),(1536,96768768680081),(1540,57179973746735),(1543,4353895519991332724758),(1547,15638143144),(1551,7600878300365559554063),(1554,35737886384160),(1563,127008760987814),(1568,8707921672960638042284),(1569,101167352111263),(1577,113811266068646),(1592,113811198918822),(1593,118209849516198),(1594,126454441304094),(1597,8375664084311025746090),(1604,8486430115490425069607),(1605,128658296397871),(1608,481917598943272974),(1610,4058499894839288782865),(1612,128655343706227),(1618,1035927977906790439),(1627,355810761995763743),(1630,128656685785135),(1634,463918595744325646),(1637,117657945374752),(1640,13825605713),(1644,842269349196734606),(1645,113255603765280),(1646,968370137823649937),(1648,824254950418817166),(1649,6715006691184377847834),(1653,127008761110703),(1657,544971292731105312),(1660,62266395036612806949855264),(1662,1053962173397557326),(1664,927820692370874383),(1670,8043744286519219970071),(1674,8117382631936224346265),(1675,69519949783159397037760543),(1677,26297051454946046162239519),(1681,128658095661223),(1682,544992735355478071),(1684,927841584031473721),(1688,292766964349526048),(1689,126454441369630),(1692,355810211233259542),(1696,10604478497),(1698,102262836715584),(1701,126456051982451),(1706,1053955574985613390),(1708,36574359938862523666063391),(1709,1053944575439527979),(1710,119858982215770),(1711,128655343706232),(1712,1053944577990287390),(1713,128657491189880),(1715,1053968771272630374),(1716,1053944579600900150),(1719,981886983952359454),(1721,102266796171322),(1722,117661569572942),(1723,7600878256385832640544),(1727,981886983549706264),(1729,981886985562972214),(1732,102264782659642),(1734,126451958227008),(1737,86871620321313),(1741,8670987648569691291822),(1743,1053968769125146726),(1744,1035947773545898086),(1746,126456320417850),(1754,126456320352314),(1755,981897980947685454),(1756,968390482211307670),(1761,127007485976746),(1767,927820696128970767),(1768,9664077871),(1770,6862481561285260869664),(1772,120409073909919),(1774,981870490338172944),(1778,837748703783444496),(1780,837753101829955608),(1783,981886983012835344),(1796,102262836756595),(1798,127008022913113),(1800,15436021871),(1801,544971292194111513),(1802,10604445729),(1803,102264782405665),(1811,119859250683968),(1812,927843786075037774),(1813,113260301500449),(1814,120410617389210),(1815,126454441230369),(1816,981886983952359457),(1819,824246153520562329),(1820,128658296397888),(1827,10470162465),(1832,1053956124741918895),(1845,118761685901471),(1847,837748699890663473),(1849,1058472920723611790),(1852,128655075237994),(1856,126457662595150),(1857,680079280008585230),(1859,119857371365409),(1860,113259361976353),(1863,128653464518689),(1865,837756952133451792),(1867,50582837010463),(1868,10671570977),(1874,15436013632),(1875,15705161839),(1877,119860592590929),(1907,119311039037584),(1909,66526628208672),(1912,37177383831479907757850655),(1916,66526292598816),(1918,120410080764061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0420a859d030d 0x36d43c185af00a2 0x78c06e876f1c22 0x76a028c039022a) (w 0x2c6c332406f8a02 0xe4374805101bb 0x3b6708808e80a3 0xdd20a2ce5103b5)) (q (w 0xbec4b4853d03ba 0x77626f82970532 0x14401c8d450c91 0x78c01c891883c7) (w 0xe4363405180a2 0x1d342f2874683c7 0x9ce01c81e301c6 0x1a2423b867d0c39))) (q (q (w 0x224213ec0d5019e 0x1fc42b681951c5a 0x78c13e808f019e 0x14401c811504e6) (w 0x7c74b86f084e7 0x42408788e884fb 0x3e4378410f8aca 0x196c6f78565091e)) (q (w 0x1b5425b807f0692 0x3d42d6805104fa 0x1bd422086ad0dee 0x9ac139893901b2) (w 0x9cc37a84411272 0x1464171807c81eb 0xe2c2b2829f156a 0xa0c0db8d7f00ea)))) (q (q (q (w 0x66405a8be71776 0xcfc0848ef103b6 0x3644358115003e 0x14401c8da11272) (w 0x1154519407d8b32 0x1f6157893900fa 0x126a06cc87b1315 0x7c135c4931d56)) (q (w 0xabc03e818701b2 0x1f613980f50b32 0x12ac27880010bc1 0x34c06880b504ae) (w 0x65423e8e2d0cee 0x635680cf0872 0x61c00f8ef90de1 0x9cc03e87010002))) (q (q (w 0x1b52068c03900a2 0x40c380d106aa 0x14401c87010df6 0x61a000c27300fa) (w 0xd6423b867d148e 0x1d7c08d86890e66 0x34600f80d5019e 0xa640b9821d1059)) (q (w 0x1ac42b382ff052e 0x37c0d18af30e52 0x7c15780d101b6 0x1f413980510072) (w 0x2ccc4c540d18002 0x284607873281a7 0x357c375836501b3 0x222206dc5ad0ebe))))) (q (q (q (q (w 0x108420140df8faa 0xd9422a86e681eb 0xefc0c380db01ea 0x11dc716845d0cfa) (w 0x35415780d101a6 0x9cc03e80010b2e 0x14401c8115019e 0xe9c08a809a8003)) (q (w 0x12c737407d8de2 0xa1c14e80750606 0x1f40ed85f70332 0x7c5dd865b0152) (w 0x26e37a87010df6 0x145c5d7823b0b55 0x4241b485091802 0x37bc22a82c90c12))) (q (q (w 0xc0c0ed820f0442 0x1bd4412807d0cb6 0x1c0404d86d510d6 0x26ac03f407d8df6) (w 0x1c0435686f70cb6 0x43c500848480ff 0x21a40bf40d18382 0x95439040d3898e)) (q (w 0x34406983c90a96 0x21ac3c980530382 0x14e2148def034e 0x1b5437a807f0c12) (w 0x369404d84b700fa 0xe40f180510002 0xa0c0db807480fb 0x1fe05a819917ce)))) (q (q (q (w 0xfa410c80470985 0x1fc0ed409b8e66 0x1d7c1d3857b0136 0x3e418d409b8e66) (w 0xd5c5a183c90666 0x23a04dc61d0136 0xe404d80d19002 0x1fa04dc00100a2)) (q (w 0x11c069c1db0af6 0x47404780d59d02 0x17dc0cc807481b7 0x401c80da81eb) (w 0x6dc14240db80a2 0x187207ac19901ea 0xe4068803901b6 0x1e64487888281b7))) (q (q (w 0xefc0ed85810746 0x1fc405a83570be6 0x3e62b687470ada 0x23a084c1b7158d) (w 0x404d803901f2 0x17cc0ed409b81b6 0xe404d80d081b7 0x36dc77880d28137)) (q (w 0x9ac0c340d3803e 0x34e2cc801f01a6 0xb3410f852d04d9 0x115418182ab0596) (w 0x16643a186b50b5a 0x47449c8db70086 0x26c0698d8310f6 0x10e028800100fa)))))) (q (q (q (q (q (w 0x16b402989e30b19 0x24e426f887b0b32 0x135c68680d31b42 0x26c2cc80d30086) (w 0x4028803900fa 0x1fd406a811c8087 0x23c3fa819506ae 0x10c00080510072)) (q (w 0x1c02029c03901a2 0x1fa03ec01f05a6 0xd8c1f9407f90e6 0x219c3f180650137) (w 0x76c77885e7016a 0x19600f819500fe 0x76c03fc63301e9 0x206a069c037008e))) (q (q (w 0x2742518173059a 0x309414b829909ae 0x1ca4358807f03b6 0x47401b80d30e66) (w 0x1f400f8065030e 0x35541688d5e80cb 0x14c0008065003e 0x193a032c04300a2)) (q (w 0x70203ecaf30836 0x54535407f8136 0x24c4aa841907e6 0xdc02381db09ae) (w 0x26e0ca8257023a 0x61c014c02909ad 0x194000838d0136 0x182204dc0510086)))) (q (q (q (w 0x34e375873305fa 0x19e44aa807f0cc1 0xbf426b8093012a 0xa203fc19502d2) (w 0x1fc0c3808d00a2 0x194000809b01a6 0x1822014c0510086 0xa42558d6904ae)) (q (w 0x4021805300ca 0x76a000c0510072 0x13240ed40298096 0x12e19282ea8087) (w 0x14e00080391b69 0x78402c85ff01e9 0x21e2032c76f0f06 0x24c2f9407f8a42))) (q (q (w 0x38c3c1876f09ae 0x26c20a81868137 0xe41c08e110b5e 0x1940f080530002) (w 0xe4028800100a6 0x19617e809680a7 0x4708876f1636 0x602880530072)) (q (w 0x14e0e0893b02fd 0x47528e27080d 0x1f40c340978072 0x144382896f1112) (w 0x26e00080970e2a 0x338a069c16d0495 0x1fbc3c3818702aa 0xe2406780d3098e))))) (q (q (q (q (w 0x5b408a836509d6 0x25c00080510136 0x14471c80ac80a3 0x601c80011d4a) (w 0x14601c802d0c39 0x25e00081151c62 0x2028c0510001 0x18dc387409b8292)) (q (w 0x45c32040ad8e0a 0x1c145ed896f015a 0x61c04d87150072 0xe22056c001005a) (w 0x1b40b680d3098e 0x25c056805100e6 0x26c00081151586 0x601c809b1232))) (q (q (w 0x1bc201cc21f0605 0xa3401c4051874e 0x2fa467081808073 0x25e0cf85be80e7) (w 0x104c20b83c70655 0x47c3a4849a8137 0x13aa069c44f015b 0x3562458037155a)) (q (w 0x1022071c1c10135 0x28c40ed40f5955e 0x43e23b8d4081f3 0x640da85b100f5) (w 0x23442698c370972 0x148c399411795ca 0x556258813a8237 0xe820b9c5250939)))) (q (q (q (w 0x91c04341a796ea 0x940c2827104de 0x21e1018416804b 0xc940e0806900a5) (w 0x26fc2ab805382fe 0x50c02d853a80d3 0x4f41c7414386ca 0x10741d3848f063e)) (q (w 0x32434f413d883e 0x252c07d83bc83c7 0x76a10ec36500b6 0x281c380421f9296) (w 0x264330423b8cb6 0x90411e40998902 0x92e01b8130848f 0x76a0d0c1f30341))) (q (q (w 0x72c0ed41c7838e 0x6660cc81da8397 0x76a02cc05903b5 0x63c0ed419d833a) (w 0x15602a81da831f 0x76a103c20703b5 0x8340ed420b8416 0x66e0cd81da841b)) (q (w 0x76a12ac1f30f05 0x16c0ed404f809e 0x89611281da80b7 0x2252111c22303b5) (w 0x20d40ed426b83e6 0x9be48a81da84db 0x2c9a139c7fb03b5 0xc640ed427d83e6))))))) (q (q (q (q (q (q (w 0xa5e57181da851b 0x76a14ccb8903b5 0x2dfc0ed429d9716 0xa9616a81da8547) (w 0x76a155cbe703b5 0x310c0ed42ad90be 0xace3f481da855f 0x76a15bcb7703b5)) (q (w 0x7cc4c842cb959a 0xb4663d81da859b 0x3102169cceb03b5 0x31c40ed42d583e6) (w 0xb8e0f988fe85c3 0x366a175ccd903b5 0x12fc0ed42f183e6 0x93e12781da85e7))) (q (q (w 0x76a17dc1f313fd 0x2dbc0ed4301970e 0xc1e55081da860b 0x76a185c84903b5) (w 0x182c0ed430f904e 0xc6e66e81da8633 0x76a13cc27903b5 0x270c0ed43259b86)) (q (w 0xcae4ca81da864f 0x76a197c95f03b5 0x1aa40ed40238046 0x98e13181da8667) (w 0x76a19ccc0103b5 0x28340ed433b923e 0xd162ec81da867f 0x76a1a3ca8703b5)))) (q (q (q (w 0x7cc27c43498886 0xd3e1b381da869b 0x76a1a8cc5303b5 0x2fd40ed435389c2) (w 0x86e10d81da86af 0x76a158c2b103b5 0x5040ed42d785ae 0x48e09181da8283)) (q (w 0x76a1adc3fb03b5 0x4440ed407980f2 0xd8658e81da8223 0x76a190c32103b5) (w 0x50c0ed407580ea 0xbd60f982f48287 0x76a0aac1f302a9 0x69c0ed407380e6))) (q (q (w 0x7ce1b481da834f 0x76a07bc0f703b5 0xb40c341db843a 0x14843128690843b) (w 0xd9e692818686c7 0x106c210864f0d31 0xd8c30d8d6f102e 0x11e435086a707d6)) (q (w 0xd421b1c2650002 0x9b40a18071002a 0xd9417881db043e 0x18920a1c4ad137e) (w 0x76e376870f1232 0x186a10fc03104c1 0x1fc273426187d6 0x208c156815d019e))))) (q (q (q (q (w 0x14d40c3878d014e 0x95402d8261082a 0xd8c1f5821f011e 0x1bea03fc2910062) (w 0x295c0df421f8bf2 0x4dc10f8a5b03c2 0xc41f581db00fe 0xc407683630286)) (q (w 0x1fe1b183eb0286 0xfac076ca5b0dd9 0x2e446f241438ede 0x229441284291bd2) (w 0xfac37d861b0066 0xfac52d81430522 0x8cc03f876f06c6 0xce1f5807f0ede))) (q (q (w 0xd9c18d8d890475 0x1bb41f584290c7a 0x1c0426f8265096e 0x385a03fc3630df6) (w 0x1fc0a1c1370d36 0x994118407f86c6 0x6fc692821c837f 0x1c0437684df00fe)) (q (w 0x389c2f2407f8df6 0x389a0edc70f0666 0xba032c08f00ca 0x25f41f980130af2) (w 0x20dc3ba83a11c8e 0x23c713836502da 0x4dc10e85cd0cba 0x24640ed818500ca)))) (q (q (q (w 0xcc1f5870f0e2a 0x39ac0c3402f86c6 0xa4429a84150836 0x2341aa8da080cb) (w 0xfac047828d030e 0x1920edc363005e 0xbc1f581db0b5e 0x564243406586c6)) (q (w 0x78609b869b03b7 0x196017836300ca 0x87e0328cf3005d 0xd9441b88190d05) (w 0x8c440c8da08463 0xfac210805f0522 0xd8c032821f043a 0xb942d54065805e))) (q (q (w 0x131c0fa87790fca 0x71c00a83cb0416 0x20dc0d381cf07e6 0xd9407d838911c2) (w 0xfac047805b1272 0x19470883630066 0x1a241678d3081f7 0xfa449c8365106e)) (q (w 0x39c10441c78432 0x22140ac84870256 0x71c0e7c137111e 0xbc0328e1101f6) (w 0xbe1b183eb00fe 0x389c0d18b9110b9 0x1c3c412808f0cba 0x196a032c76f07d6)))))) (q (q (q (q (q (w 0x1bec5dd84291d26 0x39c167800880ff 0xa441b3835705fe 0x1f41d240fb89be) (w 0xbc39683a70066 0x194148807f01f6 0x1fe1b1802f0066 0x10a405183271bdd)) (q (w 0x1fc6d0862d1afe 0xa443b783eb011e 0xd8c019802f00ca 0x4cc05188be80cb) (w 0x23c713816d139a 0x1940f081370ede 0xd8c017803307d6 0x27d428a868880cb))) (q (q (w 0x1c5402a807d1996 0x23c49c8733074e 0xd8c019802f0ede 0x1fe032870107d6) (w 0x3ee03e813d030d 0x27d432888e50d11 0x1fc46380551722 0x1dbc1f5808f1272)) (q (w 0xbc38a870106c6 0x27d449c407f80ca 0x564047804f090e 0x1c5403f888f110a) (w 0x1dbc1b183eb00ca 0x1f43ad404f805e 0x25bc382808f1c4e 0x13a032c76f07d6)))) (q (q (q (w 0xcc0328291184a 0x2f6c0404065805e 0xfac2c8407f8e1e 0x39c095413d8ede) (w 0x4dc0ad86831b42 0x564243813d06aa 0xb410e807f06c6 0x196017804f00ca)) (q (w 0x24e42cc80fb15e5 0x1dbc278826508a2 0x73c3af87330e02 0x1dbc02780650e2a) (w 0xcc1b183eb005e 0xce450808e805f 0x4c2027c86700a5 0x2ab40c3406580aa))) (q (q (w 0x3ee12e802e80ff 0x83c110824f1bc9 0x1bb425b836f0606 0xbc03081e28257) (w 0x1dfc10541318b26 0x2a4c0ce80550602 0x99452d812a827b 0xbc03080c901f6)) (q (w 0x4ac09e8130838f 0xbc03080c901f6 0x3be4382413184ca 0x105408d413d8e2a) (w 0x164c0c3813d038e 0x32407d82650256 0x3ee098802f00c2 0x3ec0648089011d))))) (q (q (q (q (w 0x46e01780610e7e 0x46c0a180bd087d 0x1cfc1f440fb81f6 0x6fc07d411b8192) (w 0x3ec06486c48257 0x4ae095802f00c2 0x324452852502f9 0x4ac07d802f00c2)) (q (w 0x4c405e8a5a8263 0x18407d811b0192 0x74a05ec12b005e 0x2f401780fb879a) (w 0xf34178810a8237 0xc540c380c9027a 0xbc05e80610236 0x46a095c11b19e6))) (q (q (w 0x7ea098c715184a 0x60c108809f008a 0x26f45e7817f15ca 0x23c49c82f501c2) (w 0x1ae43ab82190262 0x32409587010e2a 0x14940308315030e 0xbc05e811b079a)) (q (w 0x2df4352404584ca 0x4422b812c813f 0x2b941e6867304fa 0x3844de816d02fe) (w 0x46c09b80611516 0x2f4132802f079a 0x6e44f440e1808a 0x384085412b879a)))) (q (q (q (w 0x46c29280610192 0x6b40c040e1805e 0x32c12d8ba48217 0x3240c1862f025b) (w 0x4ac022813700c2 0x4c6132802f017a 0x5d416a8547048d 0xf340988c3702ee)) (q (w 0x99401780bd0236 0xa1c05180ca8237 0x3840ac81470236 0x4dc0308a8b01ea) (w 0x2f40958045005a 0x32641bb402f805e 0x15dc2124045805e 0x105a030c02f1932))) (q (q (w 0x3e205ec41b063a 0xbc75380e1895e 0x492022c04500c2 0xf9c1e840618432) (w 0x3e623b8e2d021a 0x114086c26b011d 0x11601785771932 0xd9a08dc02f0705)) (q (w 0x367c25584df04ae 0x1fb46af86ed008a 0x496132802f0dfa 0x11602280b10729) (w 0x114379825d15dd 0x46c0008691024a 0x3752022c2651ae6 0x11637680450432)))))))) (q (q (q (q (q (q (q (w 0x90208dc3ff0aa9 0x7423b80e71a2a 0x4dc01782650f0a 0x2e470b88a5011e) (w 0x8742be802f10e2 0x17e42234045808a 0x42ea40b98d42 0x4c60178b1b024b)) (q (w 0xb3c2e280e706c1 0x3094214864d05fe 0x21ac6b082910276 0x4c40368d5f0b2e) (w 0x4c60008045005e 0xbc092825d1d4d 0x4064802f021a 0x5ec3c0410d8262))) (q (q (w 0x20dc1b084330482 0x165c0fe847701ce 0xa44435801d008a 0x184132802f00da) (w 0x357c2cb8d610276 0x994000810d00da 0x180a017c045005e 0x31d43124045841e)) (q (w 0x18600086a10d22 0x18425380af0189 0x5143474061805e 0x316374842480db) (w 0x1a84353801f0bc9 0x4017868f0d66 0xd24170406180c2 0x129c05781990086)))) (q (q (q (w 0xdca021c02f00c2 0xf4c1438a0b0152 0x1a9c349873f151a 0x10c000802f0d1e) (w 0x43601784a680c3 0x16c08680af0619 0xfe2030c04300c2 0x12bc045812596da)) (q (w 0x10c01780611932 0x41c2538a8a80c3 0x10c030806d0117 0x434036c02f0002) (w 0x22c036805b0106 0xbc000804300c2 0x10c1cb84e28087 0xbc5b94043805e))) (q (q (w 0x34cc27a40618002 0x1872036c0010d26 0x95403680af0272 0x186030801f0086) (w 0x1a3c00f8a8d09e9 0x1a9c349802f0086 0x2cfc3d8406d8002 0x7c35387b70746)) (q (w 0x1a8c295868f0107 0xbc030804300da 0x10a036c0010d26 0xbc347801f07d2) (w 0x4036802d1096 0x1b626580608087 0x22e01784a70085 0x18404585830085))))) (q (q (q (q (w 0x7a2036c08b00da 0x348c5af833500ae 0x1b40458b5b015e 0x1c3a021c0610086) (w 0x2c418b40618c4a 0x2a34047406d80ae 0x4353884f0e7e 0x68c24d408b8086)) (q (w 0x2a341d3808f1ade 0x43538697109e 0x1a3a045c08b0086 0x182083c02f0002) (w 0x3834579406183aa 0x23c7068d32821b 0xe9c3538889030e 0x10c75386971ac2))) (q (q (w 0x22c083869715e6 0x182045c0010086 0xbc37686d703be 0xbc5b4815080c3) (w 0x1bc1dd41078086 0x1d7414a4131820e 0x41c03780430262 0x1dbc29180f680df)) (q (w 0x184021806f0b5e 0x129c0454061820e 0x1494076406f805e 0xfa403040ed80c2) (w 0x2bcc2c28c0881ef 0x164c7148051184a 0x3b410c80f71c12 0x1ba028c04300c2)))) (q (q (q (w 0x144374808b0b06 0x186021898880a3 0x1d2076c2031421 0x1541578285036e) (w 0x1bc0458199015e 0x360c22840f780a2 0x250a083c02f02d2 0x68c0ca8817050e)) (q (w 0x1c54047870f1c4e 0x4c605985251d4a 0x2cc0ca85ef1285 0x4ee1f480f68273) (w 0x368449c83a70b0d 0x3c20a1c0431b6e 0xdc6e7881102be 0xe9c3db875f0986))) (q (q (w 0x4e40a1813b1d02 0x41c29281310432 0x10c07b808b00a2 0x41e021813c81e3) (w 0x137c5c88cd10911 0x4c639985e70e5a 0x108446e8b911b9d 0xe9c18f83930936)) (q (w 0x41c09883a7074a 0x61c02180f70a4a 0x2bca078c08b01e2 0x41e0218705157a) (w 0x5a43758d830f6d 0x10c292802f0faa 0x33440af80608263 0x10c29287330f6e)))))) (q (q (q (q (q (w 0x4c405983950432 0x14404580f7020e 0x694612406181e2 0x15fc6ad85e90316) (w 0x1841d383e90f6e 0x4c40598395062a 0x22c01781070432 0x130407b852500a2)) (q (w 0x8d4030c3f701e2 0x1b6a083c04312de 0x10c07f413191fa 0x3fc1e68aea81ff) (w 0x10c29280511aea 0xe9c0a740ff8116 0x3c4030806f01fe 0xf3445c413981ee))) (q (q (w 0x291406782b48277 0x2c5c01b8133026a 0x22246ad87631922 0x357a0a1c3a70432) (w 0x149409d81431112 0xe9c045818700a2 0x184083806f01fe 0x14609c80f701e2)) (q (w 0x144052886d15e5 0x3c4045806f01fe 0x14607b8061030e 0x98c03981d10185) (w 0x21fc014833f0332 0xbc27180a90032 0x2b0c54a85c9026e 0x1a4c0288e151a82)))) (q (q (q (w 0x2a2a030c0010086 0x10c348884f14b6 0x144016884b0cf6 0x1840218001109e) (w 0x409b89a28003 0x186017805109c6 0x38dc2b780e70065 0x391c0ab888f0a46)) (q (w 0x138c10e80431d12 0x184000802f00a2 0x1c12017c2a90003 0xd9438a8d8d139e) (w 0x12b418c850d0a1e 0x1f2a019c0010396 0x181c26f820d02e2 0x178438a870f02da))) (q (q (w 0x20040e584f10872 0xcc068802f0002 0x81c4b7896a8067 0x1c3c26f819905c2) (w 0x40e580330e2a 0x10e69482588067 0x6c08e40518002 0x144122829c80c3)) (q (w 0xc64287850d06ca 0x72c2568b4b1a82 0x962028c0010066 0x1640d3406f8522) (w 0x1ce00081cb06ca 0x5a2021c0010086 0x61a037c00100de 0x1be1d3806f1492))))) (q (q (q (q (w 0x1a9c03e81f7030d 0x10c000806f0dd6 0xcc0e58b4b1a82 0x25a2019c00100a2) (w 0x425683190a1e 0x1cb41d388068087 0xd940a0820f0086 0x143428782a5040e)) (q (w 0x72c25683190332 0x19fa021c0010066 0x10c3348345047e 0x1dbc00081cb0066) (w 0x352c06e403380e6 0x38b41e28b348087 0xb7c77e866b08ee 0x2028c00101d2))) (q (q (w 0x8e4000406f8fe6 0x1f6100800080e7 0x2045c2d90001 0x72c00040c38392) (w 0x3a6074800081cf 0x2075c0eb0001 0x39400040f1857e 0x3de160800081cb)) (q (w 0x207fc2c50001 0xb7c00041078586 0x4ee16380008273 0x20a1c23f0001) (w 0xae40004145838a 0x53e16e8000828f 0x20a8c5530001 0xa8c000415784e6)))) (q (q (q (w 0x57e152800082b3 0x20b8c1cd0001 0x22cc000417d9696 0x62e20680008307) (w 0x20ccc45f0001 0xbc01341a38cda 0x69623a8000804f 0x20d3c6190001)) (q (w 0xbac00041ad85a2 0x6e63b08000836f 0x20dfc2f30001 0x228c00041c594a2) (w 0x7263e28000838f 0x20e5c3050001 0x101400041cd860e 0x7466ec8000839f))) (q (q (w 0x20efc3190001 0x96400041e183da 0x7a613c800083c7 0x20f6c7e10001) (w 0xd2c00041f58cd6 0x8065da800083fb 0x2101c6390001 0xf9400041298252)) (q (w 0x82e3fc80008413 0x2108c7b50001 0x8c000421f900a 0x88641080008047) (w 0x2118c6c30001 0xcec00042338cc6 0x8e61a78000846b 0x211dc5370001))))))) (q (q (q (q (q (q (w 0xd4c00041f183e2 0x86e10d8000847f 0x2120c2b10001 0x94c000424585ae) (w 0x5060a08000848f 0x2127c7a30001 0xd7400041238246 0x1e603c800084a7)) (q (w 0x2088c1110001 0x1354000405d80ba 0x96642a800084af 0x201ec03d0001) (w 0xb9c00041f783ee 0x6190800084b7 0x602012c02f0049 0x91c0b8802f84de))) (q (q (w 0x10e019804284c3 0x38b4596854d0b55 0x4e40fa84771066 0x167c33e41f581d2) (w 0x200421242638cae 0x2da136c03304cb 0xca400b82751382 0x6cc1ea81670622)) (q (w 0x20cc13182250362 0x3c402c832f031e 0x9b4118801d0302 0x10c01984ab03ea) (w 0x3c415d40b7828a 0x222419641b1899e 0x89419c41b399a2 0x1bac0d986a684c7)))) (q (q (q (w 0x6041318cd11112 0x51458d80d10462 0x10c05b81b1030e 0x193a05bc0330956) (w 0x15620d8c5570bc6 0x59c09685d109ae 0x5c40db8ee7019e 0x440178379073e)) (q (w 0xb8402c8007002a 0x6c436e808f0462 0xcc2558b1b02fa 0x832003c0b70086) (w 0x10c0ca8873128a 0x108440b4011816e 0x5635086a708f2 0x1084164837119b5))) (q (q (w 0x1854067824501fe 0x61c2d68131002a 0x1c05b826d0022 0x35040fa817c800f) (w 0x460198043000e 0x4400380511a81 0x440be8d408023 0x16435f4007800e)) (q (w 0x50c00e401183e2 0x10e06280158056 0x10c0a184cf0c39 0x1c00a84ab1636) (w 0x3643af40078066 0x100c42384210d4e 0x1d8a019c801030e 0x16940ef40439192))))) (q (q (q (q (w 0x112205bc4ad0396 0x1c05b8b1b1002 0x359c1aa8186816f 0x99423d89f310b2) (w 0x2c6c400822701ce 0x60206cc00701ce 0x3fc170814f031e 0x342096c0d9048e)) (q (w 0x61a0a7c12d0ede 0x33f442c8d671ab2 0x53c23d814b1ac6 0x39c0968801000e) (w 0xa407e816c829f 0x27ca07ec2c9007a 0x34407e847b08aa 0xb24122812d0ede))) (q (q (w 0x3fc00381391a82 0x61a05bc0b7029e 0x31d41c081f704b6 0x16454040d181a2) (w 0x344212405985c2 0x31c2e840d19002 0x146427f80db0b56 0x1f45e681810402)) (q (w 0x784077813901ee 0x135c01b809302be 0x31e2db80cf023a 0x1a4a017c07d005d) (w 0x31c06dc47903c6 0x2dc068803101b2 0x3640038059000e 0x3a1c2af80b8818f)))) (q (q (q (w 0x108401884e3043a 0x3da05cc123043a 0x4e407981f3005e 0x162017cd411586) (w 0x31c05c802f000e 0x1122017c00701b2 0xbc3b78801000e 0x7f429380f680b3)) (q (w 0x61c0af81e1128a 0x39c08e81f7006e 0x3da05cc159019e 0x7cc0fe843500fa) (w 0x39c01b853303c2 0x56406780b9023a 0xbc05b800701b6 0x2164304405980b2))) (q (q (w 0x164047847b0296 0x2dc0678801000e 0x8a02cc02f0ede 0x2b0c210831f0c56) (w 0x8742238e2f1c56 0x8e017805909c6 0xbe2d185c308d9 0x8a02cc4ad02b1)) (q (w 0x12b40ac80118022 0x95c07740b7800e 0x1c07380b70392 0x4408c40b78046) (w 0x1c05b806b0dd2 0xaac11d40118046 0x2dc25580110286 0x1ba003c023000e)))))) (q (q (q (q (q (w 0x1d7a008c0eb01ce 0x1bc0de8eeb0086 0x141ac845b08c2 0x61c02d82ad06fa) (w 0x1c03c801101d6 0x4401587f50232 0x1042011c00700f2 0x440118137061e)) (q (w 0x46003807901d6 0x8fc11680710265 0x7ac11a81e1056e 0x77c02c830b00b6) (w 0x372011c4ad01ce 0x1e400880230fea 0x15401e4011800e 0xacc19580448047))) (q (q (w 0x1c07582ad0666 0x1e419588dc807b 0xcac04c404381d6 0x1e40c38bf3077e) (w 0xf409880eb0046 0x8e00380790086 0x19201ec0790c39 0x1c0758023026e)) (q (w 0x8c03c880c8047 0x39c11f88df0246 0x16c11a82b70746 0xdec2d54043800e) (w 0x13fc4b985190bfa 0x7840fe80f700fa 0xa74021815900aa 0x8c008800701ce)))) (q (q (q (w 0x12ac07886868087 0xa5c03c8013055a 0x440118043068e 0x2b7c01e4045800e) (w 0xf60038043008a 0x11a41d486b50109 0x2e447758ddd08ce 0xfbc19580e50312)) (q (w 0x358c18f842102d6 0xf423d8cfd1ace 0x8c0088079030e 0x460038043008a) (w 0x4dc0e2869b117d 0x1a008c0070022 0x2992003c0110472 0x602008c187045e))) (q (q (w 0x62a011c14504c6 0x175a01ec2250446 0x3840034043889a 0x16612e8006808b) (w 0x73402c8ea70085 0x73475385d68087 0x261c6ae405b80b2 0x1ffc73c883b0576)) (q (w 0x168411e849f00b6 0x1640218107039a 0x112021c13b037a 0xac022c51b01ce) (w 0xaca02dc44d01ce 0x1962228337042e 0x358a035c7ff0a35 0x61c668806b1112))))) (q (q (q (q (w 0x2fcc0328ac300d7 0x9740e980230a4e 0x51c02d807d037e 0x8e021800701ce) (w 0x674103405b80de 0x1c01180ff03ce 0xa64007821680cb 0x1f4032818104c2)) (q (w 0x8c003805b0086 0x10e04989a68047 0x11202dc41b0ef5 0x39c01180f1003a) (w 0xb2c60b4045889a 0x13dc32788730602 0x39c01180f1003a 0x11400380590002))) (q (q (w 0x127c2c5808e80cb 0x3c400e81bd03a6 0x16400080e70046 0x1160328045000e) (w 0x23a02cc0e91a81 0xc9400340658002 0x85c1164071808a 0x3c10d829d043e)) (q (w 0x1c022819d041a 0x1c192851a810b 0x214015844d008a 0x13cc46e858c810b) (w 0x11dc1f88167019a 0x1ffc07d85ab00d6 0x7ac3d280f709fe 0xa8426e877f03ce)))) (q (q (q (w 0x1de410b84d912e6 0x504014800f0006 0x6740e9829d041a 0x214022802300e2) (w 0x1dfc0654023800e 0x1de410b84d90542 0x2c00780031b26 0xa740ce820d0052)) (q (w 0x1140038023026e 0x79c0d68a9c8007 0x57c073820701fe 0xc0cd82d3095e) (w 0x2b0c181400b800e 0x2c0f48283050e 0x81c120820f007a 0x66c0ea84af01ce))) (q (q (w 0x2e003800305a6 0x68c0c1820b00e9 0x135c425400f8336 0xc441e78059011e) (w 0x88426c825109de 0x33c105821100ea 0x148c04982ab001e 0x50c0a881a3002a)) (q (w 0xb4c00583cd03da 0xe00380030336 0x4d40ab8013042d 0x5140c0805503a6) (w 0x1c1ad8003000e 0x14156400b8006 0x8c412f82ef00ca 0x44407d807d037e))))))))) (q (q (q (q (q (q (q (q (w 0x1c005817702f6 0x2e00180790ffe 0xc003814506b5 0x3c400085d6801f) (w 0x44407d835b04ba 0x1c3ff800b001e 0xc11c800300f2 0x7fa001c05f0003)) (q (w 0x2c8410240078fc6 0xefc019801b000e 0x169c283845b06ca 0x6f44c184ad0b4a) (w 0x46a5800304aa 0x1c1218106800f 0x2e67c8186800f 0x412a80070891))) (q (q (w 0x352c00140079a96 0x352c00380dc8007 0xc741d38640800f 0x61c04981c1082e) (w 0xf745c682f70cba 0x1c1426f80010dae 0x4e6798000801f 0x4c6528cb70e65)) (q (w 0x1e003806e8027 0x8e0eb85eb004d 0x86469882c901fd 0x4e407c40278002) (w 0x1aac0ee86ea8053 0x33cc387403d8dc2 0x7ea022c0010ebe 0x15600081850b5e)))) (q (q (q (w 0x13ac3828bcf05d9 0xc402a8037008e 0x1a4a02ac0010056 0x402a80598b52) (w 0x61a02ac003008a 0xf84263898d097a 0x3c1b2845d08de 0x46e889830e2a)) (q (w 0x3e00080450432 0xdc02384eb174d 0xc018802b001e 0x15428180550002) (w 0xf4612400f8002 0x16bc00086d71a62 0x86436b403d8b1e 0xc00786e5007a))) (q (q (w 0x94c6a0400f8002 0x22c0018031021e 0x1e0078137000e 0xc067806100fe) (w 0x8c40d400f800e 0xa2410c80391026 0x14bc0c28693184a 0x3c345869d0d42)) (q (w 0x1baa007c4f10002 0x6c60f8187011a 0x1a3c0018031023a 0x1c0678001001e) (w 0xe0008d4b0cce 0x1e000826b0375 0x1e003802b0249 0x38a007c0590001))))) (q (q (q (q (w 0xfa400040239306 0x38c34a89828073 0x1166128000807b 0x260c1cd80f10411) (w 0x49c07140558062 0x402288c700aa 0x1862bb80390062 0x198406780930045)) (q (w 0x184428811d1396 0x15dc00780390062 0x3c3e88003000e 0x25401e865c8047) (w 0xddc018811f0126 0x8c0008525001e 0x3c3e88003000e 0x11c6bb8ba88047))) (q (q (w 0x8e000800f0046 0xfa201ec27b0685 0x42bb803d0062 0x8c0078003000e) (w 0x61c245800e80c3 0xc42f6406180c2 0x403080371ce6 0x8e0118003000e)) (q (w 0x2030ce830135 0x15403040659a72 0x113400083e90062 0x15406f818680ab) (w 0x1b6c37586d7027e 0x1c3478001183e 0xc202ac0230006 0x1c00083e9011a)))) (q (q (q (w 0x15540c386eb089a 0x8c09f800300aa 0x1e08681868007 0x2d457e8281012d) (w 0x3092011c187033e 0x108446e87150a26 0x1561fb800115e6 0xa1c14d8b0f0cc1)) (q (w 0xbc08e40618e0a 0xeb41d780610aba 0x1ac439481031112 0x5f2017c7330842) (w 0x2744c9405180a2 0xebc2d185c30ad2 0x40c444846b08d2 0x1ac4399802f0082))) (q (q (w 0x10e400080550e52 0xc01180510012 0x260008525011e 0x242ba80070e19) (w 0x1c341f440078006 0xc4000810d0013 0xc41dd80070006 0x1e0008525000e)) (q (w 0x2bcc3d480930179 0x282a011c3a71a72 0x1a4c6128287161e 0x1e0008003000e) (w 0x1974143819912b1 0xf1c0bf87e30a3a 0x1c1438a80b5046e 0x31ca017c0010a4a)))))) (q (q (q (q (q (w 0x62c00081930bde 0x26f4100802f0252 0x1c25680310036 0x149404780030002) (w 0xbe00386e90002 0x1c1438a8ef90e0d 0x248446e8af28083 0x80410480730302)) (q (w 0x69202ac001095a 0x179c0548c25050e 0x12b4100800100aa 0xbc00380030082) (w 0x1b440008525011e 0x8aa017c007005e 0x1a9a00dc01b016a 0xc00d86991df2))) (q (q (w 0x2a5434b80010a4a 0x1a842b983e9005e 0x1e0178001000e 0x1c14011854f07d1) (w 0xd040e1401b8056 0x30241ed85110352 0x309424d849911ee 0x15ac3b18757074e)) (q (w 0x130410c802b011e 0x31401585250012 0x1c01580010036 0x149410a86a68013) (w 0x1e0008009000e 0xc4a004c00302f2 0x2435b801b807a 0x8a2004c003000e)))) (q (q (q (w 0x1c00f8009095e 0x1c00f86490006 0x6c00340098006 0x412a800304d6) (w 0xc00381f10012 0x1a4c04180068013 0x400485250006 0x1a8429782e88037)) (q (w 0x1c00f80010036 0xa2001c0030012 0xb409b8d4101d2 0x15d401c40078006) (w 0x1c0188003043a 0x1e19b81ee8007 0x262ba80eb0891 0x2d040028653011d))) (q (q (w 0x26004821c8037 0x7e0aa808904a9 0x22d2011c2190c05 0x1c5402e81350162) (w 0xdc0fc402992de 0x86401180a3026a 0x1bc0de80010052 0x1134001801b0006)) (q (w 0x6c07581648037 0xe9c076401b8006 0xeec059808f0e1a 0x31cc02888968053) (w 0x36018800d0f4a 0x126c39984210e49 0x342dd83590722 0x108c0978b410062))))) (q (q (q (q (w 0xa40578135006e 0x2bc5a0842319a2 0x1922006c01b0006 0x2bc0758031000e) (w 0x3ac00d80310776 0x42928003001a 0xc0048a4e800f 0x1c00f8007026e)) (q (w 0x40433040038002 0x309428e40079912 0x13cc00083150013 0x22006c0031c2a) (w 0xf8a00dce1509e6 0x8040c081971772 0x237400d83cd034e 0x340c385d10ffe))) (q (q (w 0x1c12006c0030002 0x197434986d707ba 0xc1e682928037 0xa61438232803f) (w 0xa4022402b8a3a 0x38540158003005f 0x33c101402b8006 0x469c811d0126)) (q (w 0xaa018c00303da 0xc2006c00d003e 0xc0f68001008e 0x30941718000803f) (w 0x6c000402b8002 0x10c0b4401b9c2a 0x7442c8395045e 0x465e84f3011e)))) (q (q (q (w 0x1943b940318006 0x400680310ba2 0x1602018c01b1c2a 0x413386eb0faa) (w 0x385401880010ee6 0x6542f840318036 0x32f403280931b72 0x3401884ab0aae)) (q (w 0xe670a80010006 0x33c04782bb10b1 0x198436d809511da 0x3465e80030072) (w 0xc44008e150002 0xf62e880648073 0x1b7401e80070db5 0x401880390ba2))) (q (q (w 0x1a3a003c01b1c2a 0x6c003865513ca 0x146a003c0011c2a 0x360068007002a) (w 0x6e70a801f000d 0x50c000883d1849 0x1a4c70a8003000e 0x3400d884b0036)) (q (w 0x360018314800f 0x6e07580b108f9 0x1c54215802d19b5 0x39474c40318cba) (w 0x61c09e8039917e 0x2422018c0070062 0x73a01ecdd11a02 0x3c404f404188c2))))))) (q (q (q (q (q (q (w 0x20ac12c81350d0e 0x10e00183cd11a2 0x13cc01881db0089 0xa60148c24808f) (w 0xc023802f0061 0x2bc1058132805f 0x11c01781370006 0x16c42d4007800e)) (q (w 0xc5c26f8081000a 0x5b436b870f0e2a 0xe340f6800103ca 0x12c1cf40058006) (w 0x3094002402f873a 0xe340f6800109e6 0x1c22002c003000e 0x1b5c41f849101aa))) (q (q (w 0x61c00086930cba 0xc003838d03da 0x60419a81908063 0xc1e681a70402) (w 0x40118030808f 0x1c001838d03da 0x112c38a4005800a 0x309432e86d70e1e)) (q (w 0x2b2011c18709e6 0x1a4c32e86d7012a 0x106c198838d03da 0x13cc0008c250aaa) (w 0xc003838d03da 0x13cc00480008063 0xc003838d03da 0x34c36b40098062)))) (q (q (q (w 0xc61c681ed0d26 0x9ac08286350041 0x384c37540218002 0xc401080010cb2) (w 0x142e8818711ba 0x7b400487ff09e6 0x8c0018007071a 0xe340f680090002)) (q (w 0x1670a8003000e 0x13aa004c3a313c1 0x7b4153402382da 0xbf2018c003071a) (w 0x1b4002404b8006 0x12540a94055800e 0x3240238055030e 0x7b400284a7022a))) (q (q (w 0x19740018007071a 0x6bc41740558e2a 0x20e419a856307c6 0x13cc022405b8006) (w 0x116001838d03da 0x16c1358055000e 0x15600280070002 0x8e00180eb0045)) (q (w 0x15e075805709d5 0xe340f684f30c59 0x1c3c38a865d0006 0x1c022800700aa) (w 0x9c2002c0050072 0x1e4008001194a 0x2f3a01cc22f04e1 0xae000802b1a72))))) (q (q (q (q (w 0x193a005c00b0001 0xa4468b40458006 0x2c10c82ed179e 0x3540c3400b8002) (w 0x9430a404b8096 0x223405080030002 0x32c0318166804b 0x2b9446181b5076e)) (q (w 0x20ac46881970f9e 0x26f40d380350302 0x3409580f50402 0x1440028003079a) (w 0x7042398a3a806b 0x140018195008a 0x307c3ea8cc4808b 0x162028c6db0dca))) (q (q (w 0x1140c380510016 0x161a005c001006a 0x1b5c37586e50746 0x11c02c804b12ce) (w 0x2e000800b06ca 0xc12783090465 0xaa005c00b000a 0x11c0018a8b0142)) (q (w 0x11c098800d030e 0x24c043402b801a 0x25bc320831d023e 0x1a201acba90e0a) (w 0x137c00280350d92 0x954001870f030a 0x10ec77540358002 0xd40c384211562)))) (q (q (q (w 0x1b5c38a8709011e 0x200400082550016 0x86400940358056 0x70405f80528027) (w 0xdc2668791063a 0x329464a888d0ca2 0x200400280010ebe 0x1a424f8cf30006)) (q (w 0x410c80050026 0xd401582550006 0x329401240138002 0x410c88010ebe) (w 0x954009818719e6 0x4e00080350056 0x9610c87d50a79 0x159433a80d709ad))) (q (q (w 0x116002800300a6 0x1e4402288470225 0x42c48037131e 0x12e17c8000808b) (w 0x12c01b82cd005d 0x219c02785b7037a 0x24c00280030002 0x3bac231824c805f)) (q (w 0x211c24483af075a 0x94022802f030e 0x1b94375859109be 0xd410c80130dbe) (w 0x412a800b0006 0x402c802b1002 0x7c01486928017 0x2e00080030016)))))) (q (q (q (q (q (w 0x140748197022d 0x2c6a08ac3026e 0x4e0238003079a 0xc7428284e90ac5) (w 0x4c74381730242 0x8040d38e2b0efa 0xb400083cd008e 0x2c10e80a10006)) (q (w 0x14bc001828a8027 0x15f400081850b1a 0x25a40ec861e804b 0x108426f80250426) (w 0x1c2c0098e2f0002 0x111c10e84f10d5e 0x2c27181490016 0x2a2c1aa86a08027))) (q (q (w 0xc22380130d26 0x4e005821d09c6 0x42a012c0a90009 0x940a8827f0212) (w 0xc0a182570186 0x2c6a08013000a 0x4e12480008017 0x1622012c1050001)) (q (w 0x11ec047402984d2 0x1400180aa8057 0xbe0678322805b 0xbc1ea85270f85) (w 0xcd430a80cf1066 0x61c0508d390e0a 0x4001801d005a 0x9ac431808f0e2a)))) (q (q (q (w 0x346c5e7402f8002 0xd600082190606 0x19441da8aad07a9 0xdc01d889b06f2) (w 0x8414883350942 0xb40c380a1006a 0xbc2d680010006 0xc4133883a8043)) (q (w 0x9ac0178021004a 0x218c13b40218002 0xb6005800104d6 0x86441d828f0051) (w 0x230401287ff04ce 0x9ac0028021005a 0x22010c00b0002 0x61c06f88890f42))) (q (q (w 0x211c375800302d2 0x26010800302d2 0x13dc002804d00cd 0x1edc3ea83b10c76) (w 0x1b5c375800908f6 0x2c000826b0042 0x2164008801c8013 0x65400940119ac6)) (q (w 0x53438240218006 0xc0ca80050042 0x40098d768043 0x322c0018021032a) (w 0x534004800b0002 0x4e0028003032a 0x1240c280390039 0x8605080010e1e))))) (q (q (q (q (w 0x7411780a1000d 0x23c00e822f14ca 0x8440080011916 0x20040058013030e) (w 0x1a545f940078012 0x2460f8033077e 0xc00381690002 0x1af401340138016)) (q (w 0x1ec0b1837e8043 0x25340d5817500ee 0x1400c80010342 0x2cbc0be8090804b) (w 0x1400183cb0862 0x5fc2a582da804f 0xca401383f306be 0x940108093002e))) (q (q (w 0x18ec0268019069a 0x12243d082870746 0x1400084df184a 0x211c37286eb0956) (w 0x24001823102d2 0x4c00386d70016 0x1c37586e50bca 0x2400580011916)) (q (w 0x46458276800f 0x1c00488010016 0x4c008808e8027 0x200400580011916) (w 0x322c01580070012 0x24400800b0002 0x7c003c00f000e 0x431881ec8013)))) (q (q (q (w 0x212a007c003002a 0x240078d330372 0x1e0058003000e 0x11dc21b82fb02f9) (w 0x165409c8e8701d2 0x2c7478d410002 0x55404780071586 0x138c2be800b0002)) (q (w 0x111a004c007043a 0x23c003821d0ade 0x1c0aa8009002a 0x102003c00b0002) (w 0x26310849906b2 0x10a005c0eb0679 0x36003805b001a 0x27cc02e80a304b1))) (q (q (w 0x5ba007c007000a 0x460028003014e 0x2401f853f0605 0x584668818d0432) (w 0x3c002800103a2 0x1c0088187001a 0x4600380050016 0x4400088c108f5)) (q (w 0x12007c00d001e 0x46c3e640119722 0x9ac00789108027 0x1e7200ac001001a) (w 0xfa406486eb0faa 0x405388670026 0x1c08a80050006 0x3c00a84f7001e)))))))) (q (q (q (q (w 0x36000800d04d6 0x391a005c00b0009 0x3409b81c51722 0x1a006c007000a) (w 0xf4387400f8022 0x10f432840118dae 0x1b6a009c6890e9a 0x4c2ef8cf30a72)) (q (w 0x1400181c70036 0x40068011000e 0xdc004818c8023 0x2600280a304b2) (w 0x1c004840b0025 0x3c008818719a2 0x140ae81c48013 0x2600380090023))) (q (q (w 0x18fc01183b11161 0x22240094015800e 0xec429f8c248027 0x1b402b81870026) (w 0x40078011002a 0x298a008c0070012 0x1c3c38a863f0762 0x2d2423d40139ba2)) (q (w 0x17c00e8d63057a 0x3c004800b0026 0x400388010022 0x3941254001801a) (w 0x391c7448cd1198a 0x87405d800f02b6 0x1c0028001026e 0x93c2554001801a)))) (q (w 0x18040608abb0476 0x6041058211033e 0x9fc08480eb053e 0x50c05281510406) (w 0x1400180070002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h48 h56 h67 h95 h126 h128 h136
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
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
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1158,(R Z2193 u171 171),Z3637⟩,⟨(R u1 Z417 1),(R Z1391 u123 123),(R u63 (R u48 Z2388 48) 63),Z3954⟩,⟨Z703,(R (R Z1630 u64 64) u160 160),Z2732,(R Z4063 u124 124)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1942 98),Z3079,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩⟩,⟨⟨Z184,(R u56 Z1202 56),(R u48 Z2229 48),Z3823⟩,⟨Z531,(R (R Z1442 u96 96) u124 124),Z2499,Z3975⟩,⟨(R Z750 u143 143),(R Z1769 u3 3),(R u63 (R u56 Z2811 56) 63),Z4097⟩,⟨(R Z965 u81 81),(R (R Z2010 u111 111) u119 119),(R u128 (R u126 Z3216 126) 128),(R Z965 u81 81)⟩⟩,⟨⟨Z314,(R (R Z1282 u73 73) u81 81),Z2286,Z3904⟩,⟨Z610,(R (R Z1495 u95 95) u125 125),Z2594,Z4020⟩,⟨Z783,(R u34 Z1813 34),Z2918,(R Z4122 u124 124)⟩,⟨Z1038,Z2076,(R (R (R u63 Z3247 63) u64 64) u191 191),Z1038⟩⟩,⟨⟨Z362,(R u82 Z1334 82),Z2329,Z3928⟩,⟨Z633,(R u126 Z1545 126),(R u56 Z2654 56),Z4042⟩,⟨Z808,Z1881,(R Z2991 u62 62),Z4159⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3495,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z1179 u95 95) u119 119),Z2200,Z3644⟩,⟨(R Z484 u2 2),Z1395,(R u63 Z2396 63),(R Z3959 u124 124)⟩,⟨Z715,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),(R Z4069 u96 96)⟩,⟨(R Z940 u3 3),(R u98 Z1950 98),(R (R Z3093 u64 64) u188 188),(R Z940 u3 3)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1232 u96 96) u120 120),(R u48 Z2240 48),Z3857⟩,⟨(R u67 Z546 67),Z1447,Z2525,Z3981⟩,⟨Z761,(R u67 Z1779 67),(R u63 Z2820 63),Z4106⟩,⟨(R u18 Z985 18),(R u48 Z2020 48),(R u126 Z3222 126),(R u18 Z985 18)⟩⟩,⟨⟨(R u67 Z331 67),(R u18 Z1297 18),(R Z2298 u173 173),Z3911⟩,⟨Z615,Z1500,(R Z2616 u179 179),Z4026⟩,⟨(R u48 Z787 48),(R u98 Z1828 98),(R Z2938 u185 185),Z4128⟩,⟨Z1058,Z2093,Z3322,Z1058⟩⟩,⟨⟨Z392,Z1351,(R u48 Z2342 48),Z3934⟩,⟨Z654,(R u63 Z1560 63),Z2683,Z4047⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z1901 u69 69) u97 97),(R Z3015 u124 124),(R (R Z829 u96 96) u112 112)⟩,⟨(R u82 Z1114 82),(R u98 Z2154 98),Z3506,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1184,(R Z2218 u111 111),Z3745⟩,⟨(R (R Z510 u66 66) u73 73),Z1401,(R u63 Z2402 63),Z3965⟩,⟨Z722,(R u98 Z1736 98),(R u56 Z2756 56),(R Z4074 u96 96)⟩,⟨Z950,(R Z1982 u167 167),(R u63 Z3136 63),Z950⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1247,(R (R Z2270 u112 112) u124 124),Z3869⟩,⟨(R u67 Z556 67),Z1467,(R u34 (R u18 Z2551 18) 34),Z3993⟩,⟨(R (R Z774 u95 95) u111 111),Z1789,(R u63 Z2826 63),Z4111⟩,⟨(R u82 Z1007 82),(R u56 (R u48 Z2031 48) 56),(R u63 Z3239 63),(R u82 Z1007 82)⟩⟩,⟨⟨Z335,(R u82 Z1316 82),Z2307,(R Z3916 u124 124)⟩,⟨Z619,Z1512,(R (R Z2641 u119 119) u123 123),Z4031⟩,⟨(R u48 Z792 48),(R u98 Z1839 98),Z2958,Z4144⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2114 u73 73) u97 97),Z3328,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z399,(R Z1367 u155 155),Z2362,Z3940⟩,⟨(R (R Z669 u69 69) u73 73),(R u63 Z1568 63),Z2700,Z4053⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),(R u63 Z3025 63),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1126,(R u98 Z2161 98),Z3553,Z1126⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R u56 Z1191 56),(R (R Z2222 u111 111) u123 123),Z3773⟩,⟨Z522,Z1412,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3970⟩,⟨Z736,(R u98 Z1742 98),(R u126 Z2788 126),Z4081⟩,⟨(R u67 Z960 67),(R (R Z2005 u111 111) u119 119),(R u63 Z3140 63),(R u67 Z960 67)⟩⟩,⟨⟨Z302,Z1262,Z2276,Z3900⟩,⟨Z565,Z1478,(R u98 (R u82 Z2577 82) 98),(R Z4013 u124 124)⟩,⟨Z778,Z1799,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4117⟩,⟨(R u82 Z1012 82),(R (R Z2061 u112 112) u120 120),(R u63 Z3243 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u67 Z345 67),(R u82 Z1325 82),(R (R Z2323 u111 111) u125 125),Z3923⟩,⟨Z628,(R u126 Z1533 126),(R (R Z2645 u119 119) u123 123),Z4036⟩,⟨(R u48 Z796 48),Z1852,(R (R Z2964 u123 123) u125 125),(R Z4150 u124 124)⟩,⟨(R u18 Z1083 18),(R u34 Z2125 34),Z3488,(R u18 Z1083 18)⟩⟩,⟨⟨Z403,Z1381,(R u126 Z2374 126),(R Z3946 u96 96)⟩,⟨Z698,(R u63 Z1573 63),Z2718,Z4058⟩,⟨(R u82 Z909 82),(R u98 Z1932 98),(R u63 Z3035 63),(R u82 Z909 82)⟩,⟨(R Z1153 u151 151),Z2174,Z3613,(R Z1153 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1161,(R Z2195 u171 171),Z3639⟩,⟨(R u1 Z420 1),(R (R Z1392 u95 95) u123 123),(R u63 (R u48 Z2390 48) 63),Z3955⟩,⟨Z704,(R (R Z1631 u64 64) u160 160),Z2736,(R Z4065 u96 96)⟩,⟨Z917,(R u98 Z1943 98),Z3081,Z917⟩⟩,⟨⟨Z185,Z1211,(R u48 Z2230 48),Z3848⟩,⟨(R u67 Z543 67),(R (R Z1443 u96 96) u124 124),Z2511,Z3976⟩,⟨Z751,(R Z1770 u3 3),(R u63 (R u56 Z2814 56) 63),(R Z4099 u124 124)⟩,⟨Z970,Z2011,(R u128 (R u126 Z3217 126) 128),Z970⟩⟩,⟨⟨Z315,(R (R Z1285 u73 73) u81 81),Z2295,Z3906⟩,⟨Z612,(R (R Z1496 u95 95) u125 125),Z2603,Z4022⟩,⟨(R u48 Z784 48),(R u34 Z1815 34),Z2919,Z4125⟩,⟨Z1048,Z2088,Z3317,Z1048⟩⟩,⟨⟨Z381,Z1337,(R u48 Z2330 48),Z3929⟩,⟨Z634,(R u126 Z1546 126),(R u56 Z2664 56),Z4043⟩,⟨Z814,Z1886,(R u126 Z2997 126),(R Z4160 u124 124)⟩,⟨(R u82 Z1108 82),(R u98 Z2148 98),Z3496,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z1180 u95 95) u119 119),Z2205,Z3661⟩,⟨Z497,Z1398,(R u63 Z2398 63),Z3961⟩,⟨Z719,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),(R Z4071 u96 96)⟩,⟨(R Z941 u3 3),Z1955,(R (R Z3094 u64 64) u188 188),(R Z941 u3 3)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1233 u96 96) u120 120),(R u48 Z2242 48),Z3865⟩,⟨(R u67 Z547 67),Z1454,(R (R Z2537 u81 81) u97 97),Z3983⟩,⟨(R Z771 u95 95),Z1780,(R u63 Z2821 63),Z4107⟩,⟨(R u82 Z997 82),(R u56 Z2021 56),(R u126 (R Z3228 u125 125) 126),(R u82 Z997 82)⟩⟩,⟨⟨(R u67 Z332 67),(R u18 Z1299 18),(R Z2299 u173 173),Z3912⟩,⟨Z616,Z1501,(R Z2619 u179 179),Z4027⟩,⟨Z789,(R u98 Z1829 98),Z2946,Z4130⟩,⟨Z1064,Z2096,Z3324,Z1064⟩⟩,⟨⟨Z393,(R Z1363 u155 155),(R u48 Z2344 48),Z3935⟩,⟨Z660,(R u63 Z1562 63),(R (R Z2694 u120 120) u124 124),(R Z4048 u124 124)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1903 u69 69) u97 97),(R u63 Z3019 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3517,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R u56 Z1186 56),(R (R Z2219 u111 111) u123 123),Z3756⟩,⟨Z512,Z1403,(R u48 Z2446 48),(R Z3966 u96 96)⟩,⟨Z723,(R u98 Z1737 98),(R u56 Z2757 56),(R Z4076 u96 96)⟩,⟨(R u67 Z951 67),(R Z1983 u167 167),(R u63 Z3137 63),(R u67 Z951 67)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1248,(R (R Z2272 u112 112) u124 124),Z3895⟩,⟨Z557,(R Z1470 u157 157),(R u34 (R u18 Z2557 18) 34),Z3995⟩,⟨(R (R Z775 u95 95) u111 111),(R u67 Z1790 67),(R u56 Z2865 56),(R Z4112 u124 124)⟩,⟨(R u82 Z1008 82),Z2041,(R u63 Z3240 63),(R u82 Z1008 82)⟩⟩,⟨⟨Z336,(R u82 Z1319 82),Z2309,Z3918⟩,⟨Z620,Z1514,(R (R Z2642 u119 119) u123 123),(R Z4032 u124 124)⟩,⟨(R u48 Z793 48),(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),Z4147⟩,⟨Z1076,(R (R Z2115 u73 73) u97 97),Z3412,Z1076⟩⟩,⟨⟨Z400,Z1369,(R u126 Z2363 126),Z3943⟩,⟨(R (R Z670 u69 69) u73 73),(R u63 Z1569 63),Z2705,Z4054⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),(R u63 Z3029 63),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1129,(R u98 Z2163 98),Z3559,Z1129⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),(R u56 Z1192 56),Z2223,Z3774⟩,⟨Z524,Z1413,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3971⟩,⟨(R Z747 u143 143),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2799 126),Z4083⟩,⟨Z961,(R Z2006 u111 111),(R Z3149 u62 62),Z961⟩⟩,⟨⟨Z308,Z1265,Z2282,Z3901⟩,⟨(R Z588 u140 140),Z1479,(R u98 (R u82 Z2583 82) 98),Z4017⟩,⟨Z779,(R u34 Z1801 34),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4118⟩,⟨Z1021,(R (R Z2062 u112 112) u120 120),(R u63 Z3244 63),Z1021⟩⟩,⟨⟨Z346,(R u82 Z1328 82),(R (R Z2325 u111 111) u125 125),Z3924⟩,⟨Z630,Z1534,(R (R Z2646 u119 119) u123 123),Z4038⟩,⟨(R u48 Z797 48),Z1866,Z2965,Z4153⟩,⟨(R u18 Z1089 18),(R u34 Z2128 34),Z3489,(R u18 Z1089 18)⟩⟩,⟨⟨Z404,(R Z1388 u95 95),(R u126 Z2375 126),Z3949⟩,⟨Z700,Z1617,(R Z2721 u181 181),Z4059⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R u63 Z3036 63),(R u82 Z910 82)⟩,⟨(R Z1154 u151 151),Z2179,Z3632,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z1176 u95 95),(R Z2196 u171 171),Z3641⟩,⟨(R u1 Z421 1),(R (R Z1393 u95 95) u123 123),(R u63 (R u48 Z2392 48) 63),Z3956⟩,⟨Z705,(R u34 (R u1 Z1663 1) 34),Z2745,(R Z4067 u96 96)⟩,⟨Z935,(R u98 Z1944 98),Z3091,Z935⟩⟩,⟨⟨(R u1 Z205 1),Z1214,Z2233,Z3849⟩,⟨Z544,(R (R Z1445 u96 96) u124 124),Z2512,Z3978⟩,⟨Z752,Z1777,(R u63 (R u56 Z2815 56) 63),Z4103⟩,⟨(R u18 Z972 18),(R u48 Z2013 48),(R u128 (R u126 Z3218 126) 128),(R u18 Z972 18)⟩⟩,⟨⟨Z316,(R (R Z1286 u73 73) u81 81),Z2296,Z3907⟩,⟨Z613,(R (R Z1497 u95 95) u125 125),Z2604,Z4023⟩,⟨Z785,(R u98 Z1826 98),Z2922,Z4126⟩,⟨Z1051,Z2089,Z3318,Z1051⟩⟩,⟨⟨Z389,Z1341,(R u48 Z2331 48),Z3930⟩,⟨Z647,(R Z1547 u96 96),(R u56 Z2666 56),Z4044⟩,⟨(R (R Z826 u96 96) u112 112),Z1892,(R u126 Z2998 126),(R Z4165 u124 124)⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3498,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z1181 u95 95) u119 119),Z2211,Z3670⟩,⟨Z498,Z1399,(R u63 Z2399 63),Z3963⟩,⟨Z720,(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),(R Z4072 u96 96)⟩,⟨Z948,Z1958,(R (R Z3096 u64 64) u188 188),Z948⟩⟩,⟨⟨Z287,(R (R Z1234 u96 96) u120 120),Z2253,Z3866⟩,⟨Z548,Z1456,(R (R Z2538 u81 81) u97 97),Z3985⟩,⟨(R Z772 u111 111),(R u67 Z1781 67),(R u63 Z2823 63),Z4108⟩,⟨(R u82 Z998 82),(R u56 (R u48 Z2025 48) 56),(R u63 Z3237 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u67 Z333 67),(R u18 Z1303 18),(R Z2300 u173 173),Z3913⟩,⟨Z617,Z1502,(R Z2620 u179 179),Z4028⟩,⟨(R u48 Z790 48),(R u98 Z1836 98),Z2947,(R Z4131 u124 124)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2102,Z3325,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z394,(R Z1364 u155 155),(R Z2354 u62 62),Z3937⟩,⟨(R (R Z665 u69 69) u73 73),(R u63 Z1563 63),(R (R Z2695 u120 120) u124 124),(R Z4050 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,(R u63 Z3023 63),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1120 82),(R u98 Z2158 98),Z3524,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1187,(R Z2220 u123 123),Z3765⟩,⟨Z518,Z1404,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3967⟩,⟨Z724,(R u98 Z1739 98),(R Z2778 u62 62),(R (R Z4077 u96 96) u124 124)⟩,⟨Z952,(R Z1984 u167 167),(R u63 Z3138 63),Z952⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1259,(R (R Z2274 u112 112) u124 124),Z3896⟩,⟨(R u67 Z558 67),(R Z1471 u157 157),(R u34 (R u18 Z2560 18) 34),Z3997⟩,⟨(R (R Z776 u95 95) u111 111),(R u67 Z1791 67),(R u56 Z2869 56),Z4114⟩,⟨(R u82 Z1009 82),Z2044,(R u63 Z3241 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R u67 Z343 67),(R u82 Z1322 82),Z2311,Z3919⟩,⟨Z621,(R Z1525 u62 62),(R Z2643 u119 119),Z4034⟩,⟨Z794,(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z4148⟩,⟨(R u18 Z1077 18),(R (R Z2116 u73 73) u97 97),Z3417,(R u18 Z1077 18)⟩⟩,⟨⟨Z401,Z1370,Z2364,Z3944⟩,⟨Z671,(R u63 Z1571 63),Z2708,Z4055⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),(R u63 Z3030 63),(R u82 Z906 82)⟩,⟨Z1135,Z2166,Z3560,Z1135⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),(R u56 Z1197 56),(R u48 Z2224 48),Z3799⟩,⟨Z525,Z1423,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3973⟩,⟨(R Z748 u143 143),Z1746,(R Z2802 u120 120),Z4091⟩,⟨(R u67 Z962 67),(R (R Z2008 u111 111) u119 119),(R u128 (R u126 Z3214 126) 128),(R u67 Z962 67)⟩⟩,⟨⟨Z309,Z1268,Z2284,Z3902⟩,⟨(R Z590 u140 140),Z1481,(R u98 (R u82 Z2586 82) 98),Z4018⟩,⟨Z780,(R u34 Z1802 34),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4119⟩,⟨Z1023,(R (R Z2063 u112 112) u120 120),(R u63 Z3245 63),Z1023⟩⟩,⟨⟨(R Z350 u69 69),(R u82 Z1329 82),(R (R Z2326 u111 111) u125 125),(R Z3925 u96 96)⟩,⟨Z631,(R u126 Z1535 126),Z2647,Z4039⟩,⟨Z804,Z1877,Z2968,Z4155⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3491,(R u18 Z1094 18)⟩⟩,⟨⟨Z405,(R (R Z1389 u95 95) u123 123),(R Z2377 u112 112),Z3950⟩,⟨Z701,(R (R Z1628 u64 64) u160 160),(R Z2722 u181 181),Z4060⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),(R u63 Z3037 63),(R u82 Z912 82)⟩,⟨(R Z1155 u151 151),Z2180,Z3633,(R Z1155 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z1177 u95 95) u119 119),Z2198,Z3642⟩,⟨(R u1 Z423 1),Z1394,(R u63 Z2394 63),Z3958⟩,⟨Z706,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),(R Z4068 u96 96)⟩,⟨(R Z938 u3 3),(R u98 Z1948 98),(R (R Z3092 u64 64) u188 188),(R Z938 u3 3)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1230 u96 96) u120 120),(R u48 Z2235 48),Z3854⟩,⟨Z545,(R (R Z1446 u96 96) u124 124),Z2513,(R Z3979 u124 124)⟩,⟨Z755,Z1778,(R u63 Z2817 63),Z4104⟩,⟨(R u18 Z981 18),(R u56 (R u48 Z2019 48) 56),(R u128 (R u126 Z3219 126) 128),(R u18 Z981 18)⟩⟩,⟨⟨Z320,(R u18 Z1290 18),(R Z2297 u173 173),Z3908⟩,⟨Z614,(R (R Z1499 u95 95) u125 125),(R Z2615 u179 179),Z4024⟩,⟨(R u48 Z786 48),(R u98 Z1827 98),(R Z2934 u185 185),Z4127⟩,⟨Z1053,Z2091,Z3321,Z1053⟩⟩,⟨⟨Z391,Z1350,(R u48 Z2333 48),Z3933⟩,⟨Z648,(R u63 Z1557 63),Z2671,Z4045⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z1900 u69 69) u97 97),(R u126 Z3010 126),(R (R Z827 u96 96) u112 112)⟩,⟨(R u82 Z1113 82),(R u98 Z2152 98),Z3500,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1182,(R (R Z2217 u111 111) u123 123),Z3706⟩,⟨(R (R Z509 u66 66) u73 73),Z1400,(R u63 Z2401 63),Z3964⟩,⟨Z721,(R u98 Z1735 98),Z2753,(R Z4073 u96 96)⟩,⟨(R u67 Z949 67),(R Z1979 u167 167),(R u63 Z3135 63),(R u67 Z949 67)⟩⟩,⟨⟨Z288,Z1235,Z2258,Z3868⟩,⟨(R u67 Z555 67),Z1457,(R (R Z2539 u81 81) u97 97),(R Z3987 u96 96)⟩,⟨(R (R Z773 u95 95) u111 111),(R u67 Z1782 67),(R u63 Z2824 63),Z4109⟩,⟨(R u82 Z1000 82),(R u56 (R u48 Z2028 48) 56),(R u63 Z3238 63),(R u82 Z1000 82)⟩⟩,⟨⟨Z334,(R u18 Z1306 18),(R Z2302 u173 173),Z3915⟩,⟨Z618,Z1503,Z2623,Z4029⟩,⟨Z791,(R u98 Z1837 98),Z2948,Z4142⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2112 u73 73) u97 97),Z3327,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z395,(R Z1366 u155 155),(R u126 Z2361 126),(R Z3938 u124 124)⟩,⟨(R (R Z666 u69 69) u73 73),(R u63 Z1566 63),(R (R Z2699 u120 120) u124 124),Z4051⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),(R u63 Z3024 63),(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1121 82),(R u98 Z2160 98),Z3525,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1190,(R (R Z2221 u111 111) u123 123),Z3769⟩,⟨Z519,Z1407,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3969⟩,⟨Z729,(R u98 Z1740 98),(R u126 Z2787 126),Z4079⟩,⟨(R u67 Z953 67),Z1985,(R u63 Z3139 63),(R u67 Z953 67)⟩⟩,⟨⟨Z300,Z1260,(R (R Z2275 u112 112) u124 124),Z3897⟩,⟨(R Z561 u73 73),(R Z1473 u157 157),(R u34 (R u18 Z2561 18) 34),Z4011⟩,⟨Z777,(R u67 Z1792 67),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4116⟩,⟨(R u82 Z1011 82),(R (R Z2058 u112 112) u120 120),(R u63 Z3242 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R u67 Z344 67),(R u82 Z1323 82),Z2320,Z3922⟩,⟨Z622,Z1532,(R Z2644 u123 123),(R Z4035 u96 96)⟩,⟨(R u48 Z795 48),Z1850,(R (R Z2961 u123 123) u125 125),(R Z4149 u124 124)⟩,⟨(R u18 Z1081 18),Z2117,Z3418,(R u18 Z1081 18)⟩⟩,⟨⟨Z402,Z1375,(R u126 Z2365 126),Z3945⟩,⟨Z681,(R u63 Z1572 63),Z2709,Z4057⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R u63 Z3031 63),(R u82 Z907 82)⟩,⟨(R Z1151 u151 151),Z2170,Z3601,(R Z1151 u151 151)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),(R u56 Z1200 56),(R u48 Z2228 48),Z3813⟩,⟨Z528,Z1428,Z2488,Z3974⟩,⟨(R Z749 u143 143),Z1763,(R u63 (R u56 Z2808 56) 63),Z4093⟩,⟨(R u67 Z963 67),(R (R Z2009 u111 111) u119 119),(R u128 (R u126 Z3215 126) 128),(R u67 Z963 67)⟩⟩,⟨⟨Z310,Z1274,Z2285,(R Z3903 u96 96)⟩,⟨Z607,Z1490,(R u98 (R u82 Z2587 82) 98),(R Z4019 u96 96)⟩,⟨(R u48 Z781 48),(R u34 Z1811 34),Z2912,Z4121⟩,⟨Z1025,Z2064,(R u63 Z3246 63),Z1025⟩⟩,⟨⟨Z353,(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3926⟩,⟨Z632,(R u126 Z1536 126),(R u56 Z2652 56),Z4040⟩,⟨Z805,Z1880,(R Z2990 u62 62),(R Z4156 u124 124)⟩,⟨(R u82 Z1103 82),(R u34 Z2137 34),Z3493,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1390 u95 95) u123 123),(R u63 (R u48 Z2385 48) 63),Z3951⟩,⟨Z702,(R (R Z1629 u64 64) u160 160),(R Z2726 u181 181),Z4062⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),Z3042,(R u82 Z914 82)⟩,⟨Z1156,(R Z2191 u171 171),Z3635,Z1156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
