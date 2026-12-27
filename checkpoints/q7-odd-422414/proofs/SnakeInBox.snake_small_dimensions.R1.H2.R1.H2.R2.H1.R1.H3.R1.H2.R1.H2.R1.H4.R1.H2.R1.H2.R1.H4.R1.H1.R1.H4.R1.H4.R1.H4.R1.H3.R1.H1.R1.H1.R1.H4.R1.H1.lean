import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2576215 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375473) (lf 155655) (lf 155655)) (node (lf 1384611) (lf 16643981413) (lf 1384611) (lf 1384611)) (lf 1441187618913452080) (lf 128108608643239)) (node (node (lf 9887797121271134789642) (lf 10940022812) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3288703019) (lf 129206509478091) (lf 7852679219)) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (lf 8855301943827363070096) (lf 50033618231379) (lf 8389369917)) (node (node (lf 102814874558603) (lf 13826023502) (lf 102814874558603) (lf 102814874558603)) (lf 101717107974297) (lf 136904298930377) (lf 3162419))) (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 136355683172466) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1646787) (lf 132506789404841)) (node (node (lf 87420906365067) (lf 138548935098396) (lf 87420906365067) (lf 87420906365067)) (lf 8707709976289488486540) (lf 15906513101) (lf 139104933028083)) (node (node (lf 17044108140551) (lf 136351119769646) (lf 17044108140551) (lf 17044108140551)) (lf 3825639475) (lf 7852499029) (lf 3293443)) (node (node (lf 14832345229) (lf 16643981379) (lf 14832345229) (lf 14832345229)) (lf 9150449853405433495704) (lf 68725987057755) (lf 3473729))) (node (node (node (lf 7305658333200028598407) (lf 113259361976336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 2751782921) (lf 127007486189767) (lf 129758144512202)) (node (node (lf 6420178585566483398790) (lf 128653464518686) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1450033) (lf 62127843434573) (lf 1892567)) (node (node (lf 100615582834823) (lf 136351656640566) (lf 100615582834823) (lf 100615582834823)) (lf 16443154581) (lf 48934106488855) (lf 3293461)) (node (node (lf 15100797085) (lf 15369683030) (lf 15100797085) (lf 15100797085)) (lf 1548349) (lf 1843297) (lf 3490127))) (node (node (node (lf 5033271307) (lf 105563317338136) (lf 5033271307) (lf 5033271307)) (lf 1400875) (lf 5973286921) (lf 9298240007367613317292)) (node (node (lf 14027202705) (lf 14362632278) (lf 14027202705) (lf 14027202705)) (lf 132503030849705) (lf 132505178595529) (lf 136905641107641)) (node (node (lf 12416393365) (lf 138550948364346) (lf 12416393365) (lf 12416393365)) (lf 35737953558581) (lf 53332287332377) (lf 3260709)) (node (node (lf 15101075601) (lf 15033213024) (lf 15101075601) (lf 15101075601)) (lf 139100906021045) (lf 8929278099347788546210) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (node (lf 1482921) (lf 128658296356966) (lf 1482921) (lf 1482921)) (lf 106115490054320) (lf 15504007335)) (node (node (lf 17043571204107) (lf 105563585773596) (lf 17043571204107) (lf 17043571204107)) (lf 4094042157) (lf 1679437) (lf 16443662547)) (node (node (lf 7748434236364146507923) (lf 11677491246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32439284424723) (lf 50033618214931) (lf 139104127525053)) (node (node (lf 837755303000948874) (lf 1597530) (lf 837755303000948874) (lf 837755303000948874)) (lf 136902151184567) (lf 9150593986187843240136) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (lf 127005338443943) (lf 1745097) (lf 9150666052579048063176)) (node (node (lf 96216999387271) (lf 100066161770526) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899417102) (lf 1504246261309063182) (lf 139104933028053)) (node (node (lf 47830433718279) (lf 12214362166) (lf 47830433718279) (lf 47830433718279)) (lf 4094107701) (lf 14832804051) (lf 3482023)) (node (node (lf 157232243359766) (lf 117661569302606) (lf 157232243359766) (lf 157232243359766)) (lf 3959840811) (lf 68725987057749) (lf 3178821))) (node (node (node (lf 9740205152083120300038) (lf 126453501706256) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3825541129) (lf 127007486173319) (lf 129207784521898)) (node (node (lf 7600842271574581174406) (lf 138549069316126) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 35737416622097) (lf 53331750412305) (lf 2039929)) (node (node (lf 100615985488007) (lf 13087752250) (lf 100615985488007) (lf 100615985488007)) (lf 30239992635415) (lf 1540279456911376406) (lf 3522841)) (node (node (lf 12953313425) (lf 133055269191766) (lf 12953313425) (lf 12953313425)) (lf 35738221977629) (lf 193520556802136) (lf 3424599))) (node (node (node (lf 2885902347) (lf 117657945423896) (lf 2885902347) (lf 2885902347)) (lf 90068884532266470469812234) (lf 15638012103) (lf 1657386792527724592)) (node (node (lf 1812111379) (lf 15033720928) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 132505178595473) (lf 1024091)) (node (node (lf 17044376608779) (lf 117660629778496) (lf 17044376608779) (lf 17044376608779)) (lf 35737953558553) (lf 103972048106303450790821912) (lf 3211559)) (node (node (lf 1008911880117485712) (lf 131956428636256) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 139101174472877) (lf 958565) (lf 3309923)))) (node (node (node (node (lf 1335435) (lf 3309941) (lf 1335435) (lf 1335435)) (node (lf 1876149) (lf 138553901154406) (lf 1876149) (lf 1876149)) (lf 680003) (lf 66528037642343)) (node (node (lf 43432789811215) (lf 117658213859356) (lf 43432789811215) (lf 43432789811215)) (lf 7315234829) (lf 5436448781) (lf 16309313747)) (node (node (lf 10182981059645284720658) (lf 11677679662) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 102816485367955) (lf 1089987672217763986) (lf 139104060407996)) (node (node (lf 51131384569877) (lf 15435874371) (lf 51131384569877) (lf 51131384569877)) (lf 136901614280857) (lf 6241869851) (lf 3506487))) (node (node (node (lf 11208302727) (lf 86871082516496) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 1026937276964864194) (lf 1925227)) (node (node (lf 113811198713999) (lf 13087522846) (lf 113811198713999) (lf 113811198713999)) (lf 97318524510351) (lf 114912858300559) (lf 9150688575524852891828)) (node (node (lf 47832446984211) (lf 12214550582) (lf 47832446984211) (lf 47832446984211)) (lf 12416622771) (lf 16443449557) (lf 3211529)) (node (node (lf 10671579287) (lf 128656685744206) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 68725987057693) (lf 3293509))) (node (node (node (lf 92919001325703) (lf 136349106503696) (lf 92919001325703) (lf 92919001325703)) (lf 12416524455) (lf 1646665) (lf 132507057873101)) (node (node (lf 10035244958226898321416) (lf 12215148598) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 35737416572945) (lf 62128917192777) (lf 1693419988130136120)) (node (node (lf 7896026205551422750854) (lf 123157785346106) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146124410372118) (lf 53332287348821) (lf 3408159)) (node (node (lf 12953297049) (lf 827482) (lf 12953297049) (lf 12953297049)) (lf 68723839311901) (lf 15101272273) (lf 3211609))) (node (node (node (lf 11476787339) (lf 15369175064) (lf 11476787339) (lf 11476787339)) (lf 129205167038635) (lf 14027399305) (lf 132507057660081)) (node (node (lf 3422740499) (lf 15704809578) (lf 3422740499) (lf 3422740499)) (lf 132504104607913) (lf 132506252353737) (lf 942139)) (node (node (lf 32437673615379) (lf 15369502784) (lf 32437673615379) (lf 32437673615379)) (lf 66524279136281) (lf 123709622509769) (lf 3244331)) (node (node (lf 811043) (lf 15435874405) (lf 811043) (lf 811043)) (lf 7084401006900703232156) (lf 2007269) (lf 3457383)))) (node (node (node (node (lf 873787397950750854) (lf 3424633) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 30239724199943) (lf 138554169589866) (lf 30239724199943) (lf 30239724199943)) (lf 1728707) (lf 108807456308923179341512744)) (node (node (lf 25840603750407) (lf 128653330300956) (lf 25840603750407) (lf 25840603750407)) (lf 15906218155) (lf 14832738507) (lf 2007157)) (node (node (lf 954862087519248530) (lf 126455514972206) (lf 954862087519248530) (lf 954862087519248530)) (lf 133603213598867) (lf 5704933397) (lf 3195139)) (node (node (lf 12684861595) (lf 16107044931) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 12765561280206010400794) (lf 3350935))) (node (node (node (lf 13355835527) (lf 102264245534736) (lf 13355835527) (lf 13355835527)) (lf 8486322024707295297670) (lf 47834057990151) (lf 130307900334283)) (node (node (lf 96217938911367) (lf 123155906297886) (lf 96217938911367) (lf 96217938911367)) (lf 96768768688294) (lf 114363102445710) (lf 2039991)) (node (node (lf 87421443301523) (lf 126456051843126) (lf 87421443301523) (lf 87421443301523)) (lf 12685090997) (lf 9003002018649834406036) (lf 3244303)) (node (node (lf 87421510402190) (lf 138552290541646) (lf 87421510402190) (lf 87421510402190)) (lf 103366643826842) (lf 139103053717661) (lf 3342667))) (node (node (node (lf 900812294115631238) (lf 10939990040) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653513) (lf 5973352521) (lf 139104396091597)) (node (node (lf 9731956877) (lf 12886237248) (lf 9731956877) (lf 9731956877)) (lf 97318524526737) (lf 123709085573325) (lf 16712114393)) (node (node (lf 10330573028832560988180) (lf 128655343566906) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12282388647) (lf 53332287348761) (lf 3522847)) (node (node (lf 15101075613) (lf 16107044954) (lf 15101075613) (lf 15101075613)) (lf 106115557187757) (lf 106994141370980030466244642) (lf 3318163))) (node (node (node (lf 13624500363) (lf 133051108442136) (lf 13624500363) (lf 13624500363)) (lf 129205167022219) (lf 50033081294923) (lf 132506990543024)) (node (node (lf 5570453523) (lf 16241680498) (lf 5570453523) (lf 5570453523)) (lf 8855301943827497320616) (lf 8265082710607389065360) (lf 13946297028757492023354)) (node (node (lf 50031738740763) (lf 133053792796736) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023593) (lf 136903762043033) (lf 3440943)) (node (node (lf 1859747) (lf 16107044965) (lf 1859747) (lf 1859747)) (lf 1441187618913452080) (lf 1612345848116297766) (lf 3342697))))) (node (node (node (node (node (lf 155659) (lf 3441009) (lf 155659) (lf 155659)) (node (lf 1417379) (lf 16644874360) (lf 1417379) (lf 1417379)) (lf 106115557171377) (lf 15638257863)) (node (node (lf 918820095555379338) (lf 95667980976156) (lf 918820095555379338) (lf 918820095555379338)) (lf 4094009387) (lf 129206509461643) (lf 7718330419)) (node (node (lf 14161207443) (lf 100067235512366) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 63227757764691) (lf 139104664527069)) (node (node (lf 102815008776339) (lf 14362001475) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297269) (lf 123709622395033) (lf 3277107))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 138554706460786) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1679555) (lf 136905372803273)) (node (node (lf 96216999387275) (lf 10603487262) (lf 96216999387275) (lf 96216999387275)) (lf 1433647) (lf 15906611405) (lf 139104664576213)) (node (node (lf 30238650343447) (lf 138550143057966) (lf 30238650343447) (lf 30238650343447)) (lf 4094074931) (lf 6241820693) (lf 3326211)) (node (node (lf 14832607389) (lf 16644595832) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 53332555816989) (lf 3506497))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (lf 3825606697) (lf 113812943986823) (lf 129758144512170)) (node (node (lf 7600770206283894702214) (lf 131951999451166) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 35737416622125) (lf 53331750412361) (lf 1892535)) (node (node (lf 118209782161559) (lf 138550679928886) (lf 118209782161559) (lf 118209782161559)) (lf 9002857885867424759956) (lf 47834326425623) (lf 3375385)) (node (node (lf 10671562897) (lf 126458199326806) (lf 10671562897) (lf 10671562897)) (lf 35738222026781) (lf 53332555800657) (lf 3539279))) (node (node (node (lf 1812062219) (lf 10201096216) (lf 1812062219) (lf 1812062219)) (lf 58827026571307) (lf 7047028745) (lf 1974385)) (node (node (lf 7674638247921714299016) (lf 737315) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783057) (lf 114912858284177) (lf 1121530463204868280)) (node (node (lf 7969822186296669536392) (lf 12885450816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772813337) (lf 66526963769417) (lf 3309861)) (node (node (lf 864778000343957648) (lf 15369764960) (lf 864778000343957648) (lf 864778000343957648)) (lf 139100906021037) (lf 827491) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (node (lf 1876137) (lf 131956831289446) (lf 1876137) (lf 1876137)) (lf 1597507) (lf 15503777959)) (node (node (lf 25839664226315) (lf 10469531676) (lf 25839664226315) (lf 25839664226315)) (lf 7315267629) (lf 6241755211) (lf 16443662515)) (node (node (lf 15944596496403) (lf 13087653934) (lf 15944596496403) (lf 15944596496403)) (lf 63225610002451) (lf 102158438020455122562727954) (lf 139104597410012)) (node (node (lf 1286173) (lf 15033172035) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 9150562459341049888920) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 1745101) (lf 8855486620552901755048)) (node (node (lf 113809185431687) (lf 102265185058846) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899384334) (lf 1504246261309030414) (lf 139104933028021)) (node (node (lf 47832447000599) (lf 13087719478) (lf 47832447000599) (lf 47832447000599)) (lf 7852204085) (lf 16443416787) (lf 3514795)) (node (node (lf 157232243359758) (lf 13825163342) (lf 157232243359758) (lf 157232243359758)) (lf 3959840795) (lf 53332555767837) (lf 3195205))) (node (node (node (lf 9740205152083657170950) (lf 128652524994576) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046897705) (lf 7896134315035445444742) (lf 1941613)) (node (node (lf 7600842271574514024582) (lf 11677319203) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 62126769446959) (lf 62127843434513) (lf 66527500640313)) (node (node (lf 118208171532423) (lf 113262180548666) (lf 118208171532423) (lf 118208171532423)) (lf 1396146674501828646) (lf 1540278906820018198) (lf 3244315)) (node (node (lf 15100797073) (lf 136353804124246) (lf 15100797073) (lf 15100797073)) (lf 68723839311925) (lf 193520556802128) (lf 3473751))) (node (node (node (lf 5033517067) (lf 10201284632) (lf 5033517067) (lf 5033517067)) (lf 102816082665643) (lf 13490512009) (lf 1657386792259289136)) (node (node (lf 3422724115) (lf 15435874339) (lf 3422724115) (lf 3422724115)) (lf 132504104607917) (lf 132506252353741) (lf 1024059)) (node (node (lf 32437673631771) (lf 12885639232) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023607) (lf 123709622509781) (lf 3309863)) (node (node (lf 319523) (lf 133055940280416) (lf 319523) (lf 319523)) (lf 139101174472861) (lf 1876195) (lf 3342691)))) (node (node (node (node (lf 1597579) (lf 3342709) (lf 1597579) (lf 1597579)) (node (lf 1026919682631073954) (lf 131957099724906) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 811075) (lf 62129454243913)) (node (node (lf 43433863553039) (lf 10469720092) (lf 43433863553039) (lf 43433863553039)) (lf 11879686315) (lf 7315628109) (lf 16309313715)) (node (node (lf 10182981059645553156114) (lf 123156980039726) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133603213615283) (lf 1744981) (lf 1139544861982818492)) (node (node (lf 10478164980977407000588) (lf 15436636262) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 106115288604825) (lf 6107586635) (lf 3522871))) (node (node (node (lf 13355786375) (lf 10939924496) (lf 13355786375) (lf 13355786375)) (lf 8486322024707362447522) (lf 1630279) (lf 7315742819)) (node (node (lf 96217938911371) (lf 113260301500446) (lf 96217938911371) (lf 96217938911371)) (lf 97318524477583) (lf 114363102478534) (lf 2040051)) (node (node (lf 30238650327047) (lf 123157516910646) (lf 30238650327047) (lf 30238650327047)) (lf 12685058227) (lf 16443482325) (lf 3293449)) (node (node (lf 10671579279) (lf 131955220676686) (lf 10671579279) (lf 10671579279)) (lf 103916399583387) (lf 139103322218709) (lf 3342661))) (node (node (node (lf 92919001391241) (lf 138548129792016) (lf 92919001391241) (lf 92919001391241)) (lf 11342766217) (lf 5436416071) (lf 132507057873069)) (node (node (lf 10035389090457605750796) (lf 12482723875) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 62126769446953) (lf 53331750363153) (lf 13872496542763149099064)) (node (node (lf 1253401) (lf 12483076154) (lf 1253401) (lf 1253401)) (lf 101717107957927) (lf 66526426882133) (lf 3440927)) (node (node (lf 15100780697) (lf 1876058) (lf 15100780697) (lf 15100780697)) (lf 95509714830349899919687724) (lf 123709823844560) (lf 3359067))) (node (node (node (lf 13624270987) (lf 126454038577176) (lf 13624270987) (lf 13624270987)) (lf 102816082649227) (lf 15638143177) (lf 132506789224625)) (node (node (lf 5570224147) (lf 16107044899) (lf 5570224147) (lf 5570224147)) (lf 132503030800529) (lf 123709085524113) (lf 876635)) (node (node (lf 50029859659795) (lf 126456722931776) (lf 50029859659795) (lf 50029859659795)) (lf 35737953542169) (lf 136904298930391) (lf 3309867)) (node (node (lf 1368227) (lf 15436914790) (lf 1368227) (lf 1368227)) (lf 9298023808193998979228) (lf 1892455) (lf 3506535)))) (node (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 133057014022256) (lf 56628540203047) (lf 56628540203047)) (lf 1859779) (lf 108807751456828358694338600)) (node (node (lf 43432789794823) (lf 131951865233436) (lf 43432789794823) (lf 43432789794823)) (lf 12685025453) (lf 15906480331) (lf 66528306159701)) (node (node (lf 1237015) (lf 128654538260526) (lf 1237015) (lf 1237015)) (lf 6863008549520194945170) (lf 6241853525) (lf 3227907)) (node (node (lf 14832345243) (lf 16107724912) (lf 14832345243) (lf 14832345243)) (lf 9150449853405433594024) (lf 1810525) (lf 3375425))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 98530627489893313900199942) (lf 130307900334251)) (node (node (lf 113810124955783) (lf 10604027934) (lf 113810124955783) (lf 113810124955783)) (lf 96768768688270) (lf 113813011087502) (lf 1990887)) (node (node (lf 100615582834835) (lf 128655075131446) (lf 100615582834835) (lf 100615582834835)) (lf 16443187381) (lf 1761367) (lf 3457297)) (node (node (lf 10671595673) (lf 14362034262) (lf 10671595673) (lf 10671595673)) (lf 103366643761306) (lf 139103053652125) (lf 3359055))) (node (node (node (lf 1138699) (lf 95667712540696) (lf 1138699) (lf 1138699)) (lf 15637815465) (lf 7047094345) (lf 139104396091565)) (node (node (lf 9731956873) (lf 1597603) (lf 9731956873) (lf 9731956873)) (lf 132503030849709) (lf 132505178595533) (lf 16712114361)) (node (node (lf 10330573028832560988168) (lf 131953878499386) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12282388631) (lf 66526426882121) (lf 3178789)) (node (node (lf 12953264273) (lf 16241279066) (lf 12953264273) (lf 12953264273)) (lf 106115557187741) (lf 133606435250403) (lf 3375457))) (node (node (node (lf 15944059559947) (lf 136349643374616) (lf 15944059559947) (lf 15944059559947)) (lf 6862972516324592599178) (lf 58829979639883) (lf 132506722107568)) (node (node (lf 10403094675) (lf 16643981347) (lf 10403094675) (lf 10403094675)) (lf 8855234388183685070992) (lf 8855378520966094717072) (lf 2072701)) (node (node (lf 85232590957988797898440714) (lf 136352327729216) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524816023577) (lf 136904298930389) (lf 3457327)) (node (node (lf 434217) (lf 16108003440) (lf 434217) (lf 434217)) (lf 175926223011896) (lf 1612345848116068390) (lf 3244397))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3457393) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1482915) (lf 16912449637) (lf 1482915) (lf 1482915)) (lf 12953559217) (lf 128108608413863)) (node (node (lf 918828892453707914) (lf 100066027552796) (lf 918828892453707914) (lf 918828892453707914)) (lf 3020251149) (lf 927853687049044106) (lf 7718199347)) (node (node (lf 12013756563) (lf 102266258800686) (lf 12013756563) (lf 12013756563)) (lf 63225610018867) (lf 47834460741651) (lf 139104664527037)) (node (node (lf 102815008776331) (lf 14362894422) (lf 102815008776331) (lf 102815008776331)) (lf 106115288719529) (lf 136904298930329) (lf 3309875))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (node (lf 100617059377319) (lf 138555109113976) (lf 100617059377319) (lf 100617059377319)) (lf 1745091) (lf 136905372803241)) (node (node (lf 113809185431691) (lf 10940039198) (lf 113809185431691) (lf 113809185431691)) (lf 25841409253391) (lf 1695823) (lf 139104664576181)) (node (node (lf 47830836387863) (lf 102266795671606) (lf 47830836387863) (lf 47830836387863)) (lf 3557187605) (lf 7852433429) (lf 3350935)) (node (node (lf 1302559) (lf 16912449603) (lf 1302559) (lf 1302559)) (lf 4094124083) (lf 51133398229021) (lf 3522881))) (node (node (node (lf 22541666230281) (lf 9664413712) (lf 22541666230281) (lf 22541666230281)) (lf 3288670217) (lf 127008023109831) (lf 129758144315562)) (node (node (lf 7600842263877932630150) (lf 133051511095326) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 26941189365777) (lf 62127843434569) (lf 1761463)) (node (node (lf 100615985488019) (lf 105565599039546) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 1540279456911474758) (lf 3424537)) (node (node (lf 12953313433) (lf 128657222615126) (lf 12953313433) (lf 12953313433)) (lf 68723839311931) (lf 1585320401323098192) (lf 3342675))) (node (node (node (lf 2885804043) (lf 13087473688) (lf 2885804043) (lf 2885804043)) (lf 58827831894059) (lf 14027399367) (lf 1657386792527921232)) (node (node (lf 1204243) (lf 1335386) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 132506252353743) (lf 1024115)) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 53332287234073) (lf 3326245)) (node (node (lf 1008893188419813520) (lf 126458870415456) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 139100906021021) (lf 860261) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3178869) (lf 1597575) (lf 1597575)) (node (lf 1482925) (lf 133056342933606) (lf 1482925) (lf 1482925)) (lf 581699) (lf 1044962122311188646)) (node (node (lf 25839664226311) (lf 13087506460) (lf 25839664226311) (lf 25839664226311)) (lf 4094009357) (lf 6241787981) (lf 134706483716307)) (node (node (lf 29139004497941) (lf 113261375242286) (lf 29139004497941) (lf 29139004497941)) (lf 92487031319405306755432466) (lf 133604958691475) (lf 139104597409980)) (node (node (lf 51131384569883) (lf 15033983072) (lf 51131384569883) (lf 51131384569883)) (lf 106115288703129) (lf 6241869907) (lf 3424567))) (node (node (node (lf 4765048839) (lf 83572547584016) (lf 4765048839) (lf 4765048839)) (lf 100617059360903) (lf 1876173) (lf 9150634525732254580904)) (node (node (lf 96217938927759) (lf 105563719991326) (lf 96217938927759) (lf 96217938927759)) (lf 1360112928808026126) (lf 1504245711217672206) (lf 139104664330421)) (node (node (lf 30238650327059) (lf 113261912113206) (lf 30238650327059) (lf 30238650327059)) (lf 7852236853) (lf 14295916693) (lf 3547567)) (node (node (lf 157232243326990) (lf 123159127523406) (lf 157232243326990) (lf 157232243326990)) (lf 3959775259) (lf 68725987057741) (lf 3227973))) (node (node (node (lf 84122371432583) (lf 131951059927056) (lf 84122371432583) (lf 84122371432583)) (lf 7046766601) (lf 8486430125394151096454) (lf 110016824868412175078228012)) (node (node (lf 1187857) (lf 11678277678) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 62128917192781) (lf 1693419988130267224)) (node (node (lf 118209782210711) (lf 117660227125306) (lf 118209782210711) (lf 118209782210711)) (lf 1396146674501828630) (lf 972895731106496662) (lf 3391773)) (node (node (lf 15101075615) (lf 138552827412566) (lf 15101075615) (lf 15101075615)) (lf 35738221912093) (lf 193520556769360) (lf 3490135))) (node (node (node (lf 13624254603) (lf 123155503644696) (lf 13624254603) (lf 13624254603)) (lf 129204361732267) (lf 14564335817) (lf 132507057856721)) (node (node (lf 5570207763) (lf 15436374118) (lf 5570207763) (lf 5570207763)) (lf 132503030833297) (lf 123709085556881) (lf 942187)) (node (node (lf 50029859676187) (lf 123158187999296) (lf 50029859676187) (lf 50029859676187)) (lf 31339772715033) (lf 136903762043093) (lf 3326247)) (node (node (lf 352291) (lf 136354475212896) (lf 352291) (lf 352291)) (lf 139100905971869) (lf 1908965) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 133056611369066) (lf 1368103) (lf 1368103)) (lf 1630403) (lf 66527500755017)) (node (node (lf 25840603750411) (lf 123155772080156) (lf 25840603750411) (lf 25840603750411)) (lf 12684992683) (lf 7315496973) (lf 16309182643)) (node (node (lf 117108525703317) (lf 11677769774) (lf 117108525703317) (lf 117108525703317)) (lf 102816619585683) (lf 5973385299) (lf 3162371)) (node (node (lf 10478164998020038606868) (lf 15704342595) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 136902151184553) (lf 6107586587) (lf 3244349))) (node (node (node (lf 10134610055) (lf 95667175669776) (lf 10134610055) (lf 10134610055)) (lf 8486285992611741450374) (lf 47834058006599) (lf 7315742795)) (node (node (lf 113810124955787) (lf 117658348077086) (lf 113810124955787) (lf 113810124955787)) (lf 96218744414351) (lf 936862535504150670) (lf 2040039)) (node (node (lf 47830836371463) (lf 12214640694) (lf 47830836371463) (lf 47830836371463)) (lf 12148170901) (lf 14832803989) (lf 3326217)) (node (node (lf 10671546511) (lf 133054732320846) (lf 10671546511) (lf 10671546511)) (lf 102816351084699) (lf 139103322218701) (lf 3162439))) (node (node (node (lf 110512261177481) (lf 86871619387416) (lf 110512261177481) (lf 110512261177481)) (lf 15637749927) (lf 7047028807) (lf 139104127639757)) (node (node (lf 10035389090457605750792) (lf 12483584058) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 62126769446929) (lf 62127843385361) (lf 1693419987324829752)) (node (node (lf 48929945346057) (lf 15369453626) (lf 48929945346057) (lf 48929945346057)) (lf 12416639155) (lf 53332287348809) (lf 3473695)) (node (node (lf 12953297041) (lf 15435874394) (lf 12953297041) (lf 12953297041)) (lf 95509714816837451367415836) (lf 1859683) (lf 3391835))) (node (node (node (lf 11476885643) (lf 128653061865496) (lf 11476885643) (lf 11476885643)) (lf 129205167055019) (lf 8560262142083443769480) (lf 132506990739664)) (node (node (lf 3422773267) (lf 16107462768) (lf 3422773267) (lf 3422773267)) (lf 132504104607889) (lf 132505178546321) (lf 876603)) (node (node (lf 32437673615371) (lf 128655746220096) (lf 32437673615371) (lf 32437673615371)) (lf 66524816023605) (lf 136903762043081) (lf 3326251)) (node (node (lf 1400995) (lf 15704342629) (lf 1400995) (lf 1400995)) (lf 1581121) (lf 57731273252903) (lf 3539303)))) (node (node (node (node (lf 1006706695) (lf 3473785) (lf 1006706695) (lf 1006706695)) (node (lf 56628003266567) (lf 136355548954736) (lf 56628003266567) (lf 56628003266567)) (lf 696397) (lf 136905372803303)) (node (node (lf 43433863667727) (lf 133051376877596) (lf 43433863667727) (lf 43433863667727)) (lf 15906250925) (lf 13758980237) (lf 68727597867093)) (node (node (lf 17044108140563) (lf 131953073193006) (lf 17044108140563) (lf 17044108140563)) (lf 8929043885775664726162) (lf 7852466261) (lf 3260675)) (node (node (lf 121506572230805) (lf 16241279043) (lf 121506572230805) (lf 121506572230805)) (lf 9150449853405433594008) (lf 53332555817045) (lf 3408193))) (node (node (node (lf 13355901063) (lf 9664225296) (lf 13355901063) (lf 13355901063)) (lf 3288670247) (lf 98531217785703672605851654) (lf 130307900137643)) (node (node (lf 113811198697607) (lf 15369224222) (lf 113811198697607) (lf 113811198697607)) (lf 96768768655502) (lf 1712209) (lf 1990871)) (node (node (lf 87421443301511) (lf 131953610063926) (lf 87421443301511) (lf 87421443301511)) (lf 12685058197) (lf 48934106587207) (lf 3490065)) (node (node (lf 10671595665) (lf 123159664394326) (lf 10671595665) (lf 10671595665)) (lf 846779546229620890) (lf 1008927826794610844) (lf 3440975))) (node (node (node (lf 1812045835) (lf 100065759117336) (lf 1812045835) (lf 1812045835)) (lf 15637881001) (lf 5436416009) (lf 8855504637150434525356)) (node (node (lf 11879456911) (lf 13825761358) (lf 11879456911) (lf 11879456911)) (lf 106114751783081) (lf 114912858316945) (lf 16712016057)) (node (node (lf 12416393367) (lf 133053390143546) (lf 12416393367) (lf 12416393367)) (lf 828762948696850582) (lf 66526426882073) (lf 3195173)) (node (node (lf 15100747921) (lf 16643981402) (lf 15100747921) (lf 15100747921)) (lf 139101174472891) (lf 8634112179769926238370) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 138548666662936) (lf 24740957921293) (lf 24740957921293)) (lf 8633859947400709554314) (lf 50033081278475) (lf 1990771)) (node (node (lf 12013707411) (lf 16644333688) (lf 12013707411) (lf 12013707411)) (lf 8855301943827497320592) (lf 8855446076609772716176) (lf 8389566557)) (node (node (lf 102815008792731) (lf 138551351017536) (lf 102815008792731) (lf 102815008792731)) (lf 66524279021593) (lf 123709622493337) (lf 3506479)) (node (node (lf 434221) (lf 16241279077) (lf 434221) (lf 434221)) (lf 175926223011888) (lf 1612345298024710182) (lf 3342701))))) (node (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 1417385) (lf 16913309820) (lf 1417385) (lf 1417385)) (lf 12953526449) (lf 15504007367)) (node (node (lf 1171471) (lf 102265050841116) (lf 1171471) (lf 1171471)) (lf 7315234859) (lf 1053954476615417994) (lf 16443662563)) (node (node (lf 14161240211) (lf 105564793733166) (lf 14161240211) (lf 14161240211)) (lf 63225475784723) (lf 63228026216531) (lf 139104664395965)) (node (node (lf 711654513434574986) (lf 737347) (lf 711654513434574986) (lf 711654513434574986)) (lf 106115288719513) (lf 136903761928345) (lf 3326259))) (node (node (node (lf 2617368583) (lf 3342715) (lf 2617368583) (lf 2617368583)) (lf 96218610196615) (lf 1679561) (lf 132506789159081)) (node (node (lf 87420906365063) (lf 95668115193886) (lf 87420906365063) (lf 87420906365063)) (lf 1360113478899417126) (lf 1504246261309063238) (lf 134706483601589)) (node (node (lf 30238247673863) (lf 105565330604086) (lf 30238247673863) (lf 30238247673863)) (lf 7852171315) (lf 14564368595) (lf 3449251)) (node (node (lf 1288046537603203086) (lf 16913031292) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 4094124059) (lf 68725718605853) (lf 3547567))) (node (node (node (lf 40133852274697) (lf 123154966773776) (lf 40133852274697) (lf 40133852274697)) (lf 7046832169) (lf 118211393151111) (lf 1062978719843958954)) (node (node (lf 7600842271574581174410) (lf 136350046027806) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 35737416622121) (lf 62128917192783) (lf 1117025763931635894)) (node (node (lf 118208171532435) (lf 12482797626) (lf 118208171532435) (lf 118208171532435)) (lf 31339772698647) (lf 1540279456911474710) (lf 3490073)) (node (node (lf 15100797081) (lf 131955757547606) (lf 15100797081) (lf 15100797081)) (lf 68723570860061) (lf 1585320401323098192) (lf 3359063))) (node (node (node (lf 5033287691) (lf 113259898847256) (lf 5033287691) (lf 5033287691)) (lf 58827026554891) (lf 14564270279) (lf 1657386792527921200)) (node (node (lf 1543675923) (lf 15033172003) (lf 1543675923) (lf 1543675923)) (lf 132503030849681) (lf 123709085573265) (lf 1024107)) (node (node (lf 17044376608787) (lf 113262583201856) (lf 17044376608787) (lf 17044376608787)) (lf 35737953558569) (lf 66526963769369) (lf 3162407)) (node (node (lf 1008911880251736208) (lf 128657893703776) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 139101174472885) (lf 893029) (lf 3162467)))) (node (node (node (node (lf 1204363) (lf 3277173) (lf 1204363) (lf 1204363)) (node (lf 1876141) (lf 136354877866086) (lf 1876141) (lf 1876141)) (lf 614467) (lf 1908841)) (node (node (lf 25840603766799) (lf 113260167282716) (lf 25840603766799) (lf 25840603766799)) (lf 7315365933) (lf 7315529805) (lf 134706483716275)) (node (node (lf 46731190542357) (lf 117659421818926) (lf 46731190542357) (lf 46731190542357)) (lf 102816619602099) (lf 963886882651390098) (lf 139104597278908)) (node (node (lf 51129237020685) (lf 1876163) (lf 51129237020685) (lf 51129237020685)) (lf 136902151184565) (lf 6241869899) (lf 3473719))) (node (node (node (lf 9597689991) (lf 85771570872336) (lf 9597689991) (lf 9597689991)) (lf 127005875364007) (lf 1876181) (lf 9150666052578913616040)) (node (node (lf 113810124972175) (lf 10603749406) (lf 113810124972175) (lf 113810124972175)) (lf 97318524510375) (lf 114912858300615) (lf 9298276040563618513076)) (node (node (lf 47830836371475) (lf 117659958689846) (lf 47830836371475) (lf 47830836371475)) (lf 93091568025198314593337364) (lf 14832836821) (lf 3178761)) (node (node (lf 1288046537603203086) (lf 126457662455886) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 103916399648939) (lf 53332555702301) (lf 3260741))) (node (node (node (lf 92918464454791) (lf 133050571571216) (lf 92918464454791) (lf 92918464454791)) (lf 11879653543) (lf 8486466154191170060422) (lf 139104396091627)) (node (node (lf 26939175854089) (lf 12214255651) (lf 26939175854089) (lf 26939175854089)) (lf 62126769446957) (lf 62127843418129) (lf 1693419988130267192)) (node (node (lf 7896026202252887867526) (lf 12482986042) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396146674501730326) (lf 1777753) (lf 3359007)) (node (node (lf 10537345169) (lf 15033172058) (lf 10537345169) (lf 10537345169)) (lf 68723839311917) (lf 15101305041) (lf 3539287))) (node (node (node (lf 10403045515) (lf 10201374744) (lf 10403045515) (lf 10403045515)) (lf 102815948431499) (lf 15638077641) (lf 132507057856689)) (node (node (lf 1812127763) (lf 15704342563) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 132505178579089) (lf 942171)) (node (node (lf 50031738724379) (lf 12885729344) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136297) (lf 119311441764505) (lf 3162411)) (node (node (lf 417827) (lf 138553498501216) (lf 417827) (lf 417827)) (lf 139100905906333) (lf 1941733) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 136355146301546) (lf 30239724216359) (lf 30239724216359)) (lf 1663171) (lf 66528037642313)) (node (node (lf 43432789794827) (lf 126454307012636) (lf 43432789794827) (lf 43432789794827)) (lf 11611234445) (lf 14027432139) (lf 1099011914909499570)) (node (node (lf 117110136316053) (lf 15369355310) (lf 117110136316053) (lf 117110136316053)) (lf 133603213631667) (lf 7852433491) (lf 3187075)) (node (node (lf 10478164998020038606860) (lf 15705071722) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 136902151184537) (lf 6107521051) (lf 3277117))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (lf 8486322021408760414342) (lf 56630687948871) (lf 7181262891)) (node (node (lf 113811198697611) (lf 10603937822) (lf 113811198697611) (lf 113811198697611)) (lf 792729753094504590) (lf 114363102478478) (lf 2040023)) (node (node (lf 47832447049751) (lf 15369420854) (lf 47832447049751) (lf 47832447049751)) (lf 16443154611) (lf 16443416725) (lf 3293453)) (node (node (lf 87421577519247) (lf 136353267253326) (lf 87421577519247) (lf 87421577519247)) (lf 103366643826858) (lf 139103322218653) (lf 3293511))) (node (node (node (lf 110512261243017) (lf 10200834072) (lf 110512261243017) (lf 110512261243017)) (lf 12416589993) (lf 4899528713) (lf 139104127639725)) (node (node (lf 10035389090457605734408) (lf 12885426211) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 106114751783085) (lf 62128917192721) (lf 16712114409)) (node (node (lf 48932092846103) (lf 126456320278586) (lf 48932092846103) (lf 48932092846103)) (lf 100617327796375) (lf 66526963769431) (lf 3490079)) (node (node (lf 15100780689) (lf 15704342618) (lf 15100780689) (lf 15100780689)) (lf 106115557187765) (lf 63229100089443) (lf 3539291))) (node (node (node (lf 13624369291) (lf 131951596797976) (lf 13624369291) (lf 13624369291)) (lf 129204361715851) (lf 1663051) (lf 132506990739632)) (node (node (lf 5570256915) (lf 16241279011) (lf 5570256915) (lf 5570256915)) (lf 7084346957107568115856) (lf 132506252353681) (lf 745531)) (node (node (lf 50029859659787) (lf 131954281152576) (lf 50029859659787) (lf 50029859659787)) (lf 35737953443865) (lf 119311441666201) (lf 3359023)) (node (node (lf 1466531) (lf 15705350250) (lf 1466531) (lf 1466531)) (lf 35738222010417) (lf 1612345848116297798) (lf 3211625)))) (node (node (node (node (lf 1543577607) (lf 3506553) (lf 1543577607) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 138554572243056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11953940565911115726914) (lf 132506789404873)) (node (node (lf 81605370651179753903570950) (lf 136349911810076) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15906349229) (lf 14832771277) (lf 112434676543674628493180980)) (node (node (lf 30238247673875) (lf 133052584837166) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 5973385237) (lf 3285391)) (node (node (lf 121506572230797) (lf 16241942642) (lf 121506572230797) (lf 121506572230797)) (lf 9150418326558640242840) (lf 53332555817037) (lf 3440961))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (lf 3825541159) (lf 118211393167559) (lf 129207851638955)) (node (node (lf 113811198828687) (lf 126454441230366) (lf 113811198828687) (lf 113811198828687)) (lf 96218677297294) (lf 53331750412365) (lf 1990839)) (node (node (lf 100615985504407) (lf 133053121708086) (lf 100615985504407) (lf 100615985504407)) (lf 16443220149) (lf 48934106587159) (lf 3522833)) (node (node (lf 12953313437) (lf 14362124374) (lf 12953313437) (lf 12953313437)) (lf 102816283967642) (lf 1135028616360984732) (lf 3457359))) (node (node (node (lf 2885787659) (lf 102264782405656) (lf 2885787659) (lf 2885787659)) (lf 8560118009301034123400) (lf 7047159881) (lf 9298226494919463764140)) (node (node (lf 14026940559) (lf 14362001443) (lf 14026940559) (lf 14026940559)) (lf 97318524493969) (lf 123709085573321) (lf 136905641238745)) (node (node (lf 10268876937) (lf 136351925076026) (lf 10268876937) (lf 10268876937)) (lf 1515577) (lf 66526963769429) (lf 3227941)) (node (node (lf 15101075609) (lf 16912449626) (lf 15101075609) (lf 15101075609)) (lf 103916399665309) (lf 8929260084949279064226) (lf 3473761))) (node (node (node (lf 42333143965709) (lf 86871887822876) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 99740291233316286277107722) (lf 7852679251)) (node (node (lf 10403111059) (lf 16912449571) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497287824) (lf 1728595) (lf 8389566525)) (node (node (lf 102814874558611) (lf 13825065027) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719541) (lf 136903762026649) (lf 3522863)) (node (node (lf 10773348927599370633250) (lf 16242221170) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 175926222979120) (lf 15638257891) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241a513c5e70c99 0x20ea514c2cd05aa 0x28a651488350596 0x10c2515c4c7094d) (w 0x119425b4a2d88da 0x28a43354a2f8976 0x28ce04782a89463 0x1e6c51ac82b0fd9)) (q (w 0x28e6415874e946f 0x28f60d48a3b8f36 0x1fbc51fc81b0ef1 0x279430889ec9483) (w 0x29162b388729487 0x20ac3cd4a478c22 0x27a42b388769493 0x5e40d44a4b943a))) (q (q (w 0x293e03880c0949b 0x12da528c0ff0771 0x1ca440e4a5389ba 0x1e9252ac7f10d9e) (w 0x29661ff8a578e5a 0x29144f24a5b8fea 0x1cac3d14a45941e 0xee252ec75707fe)) (q (w 0x206c40c4a5f82ca 0x1b3c531c79f14c3 0x200a533c3ff14cb 0x29ae40c8a699036) (w 0x10c2536c17912a1 0x20ac3bb45778aee 0x29c651c881694df 0x29ce40c881b0fb9)))) (q (q (q (w 0x29de3688a758b9a 0x1f6a53cc6110d99 0x29f60d68a7b9472 0x1bdc4af4a7f8b9a) (w 0x1bdc4554a8193ba 0x20ac40b4a83916e 0x2a1e41587da950b 0x205a544ca7b0b99)) (q (w 0x1bdc4ad4a8b946a 0x1bdc4ab4a8d93b2 0x135c4244a8f93aa 0x135c4184a919416) (w 0x1f643b14a939186 0x2a5620f81ff0f62 0x2a5e3688a6307fd 0x6a254cc7290fe1))) (q (q (w 0x29243bb4a899512 0x2926542878a8eef 0x190252aca550bf1 0x28b254dc4170836) (w 0x2a7e25c8a9d892e 0x10c2550c82b1001 0x151226ec4dd09c6 0x1d3c3e381ab0b2a)) (q (w 0x2a9639687589547 0x20543fd4aa78356 0x7fc326875f1553 0x193455487ac9557) (w 0x1f8c39e464d883e 0x2aa613a82be8e7b 0x2002556c21b054d 0xc5c1db4aaf94de))))) (q (q (q (q (w 0x2ace16583fe9563 0x2ad64ec85a31135 0x2ade3bd88070ea9 0x254255cc1371499) (w 0x135c2e64abb8dee 0x1bcc37a894e957b 0x2b060bc81aa957f 0x28c254fca9f0975)) (q (w 0x6ec4484a318c22 0x159c4dd88690b46 0x2b0e2e685cb0aae 0xffc2e686cb0cd5) (w 0x2b163cd87db1002 0x2b1e0fb83190031 0x2b264dd844513a9 0x1e02565c4e70971))) (q (q (w 0x5340dc47819046 0x2b361b5834a829b 0x1994567caa10fd9 0x1b54535866695a3) (w 0xaec039864495a7 0x2b5e55b81aa95ab 0x1c3256cc1230359 0x19d256dc2950532)) (q (w 0x1dec1554add8c9e 0x6b43aa8adf8e52 0x2b8e327864095c3 0xff4572ca3b0359) (w 0x2ba61c6821295cf 0x2bae4c288e10031 0x2bb648180bf1259 0x1e8c577c7e30fc1)))) (q (q (q (w 0xff4579c5cb15e3 0x2bde40387be95eb 0x1df43e0c7e30f81 0x1c9e393878c95f3) (w 0x69c57dca7b0b95 0x1f4e41587d295fb 0x1ba44b04aff8fb6 0x239400c4b01929e)) (q (w 0x5fc0c088e59312 0x269c00c4b03929e 0x236400c4b059202 0x263400c48d992ca) (w 0x235400c48e991d2 0x137c21848d59292 0x10c2583c5b50b66 0x2ba2584c5b50b66))) (q (q (w 0x15bc2bb4ae98726 0x15de57883fc8adf 0x2c2e48880bf1355 0x2c3647280b51355) (w 0x1e823bdc7290ef5 0xd7c1a74adf95be 0x2c4626c8430961f 0x1b42589c82b0f15)) (q (w 0x2c4c3cd4b1594c6 0x1e4258cc34f162f 0x1d5c1a78b1b8e56 0x17bc2f8870a963b) (w 0x2c8640d87c8963f 0x2c962a48b238ea6 0x205c593c82b0f8d 0x1d3a595c5491653)))))) (q (q (q (q (q (w 0x1c9c3a9474f9542 0x19ac396880a965b 0xd423d2c7a5165f 0x542598c7571636) (w 0x1cb43e74b3381fe 0x24ac4688018966b 0x1cb6396877e91a3 0xdac4e54b378556)) (q (w 0x250259cc969125e 0x2cee499892f0aae 0x152459ecb270fb5 0x1cac3ab4b3f8b96) (w 0x25b41b589ec8eaf 0x1f842e54b419266 0xb74109472b8e56 0x2704470890f07ae))) (q (q (w 0x2ba25a1c29b129a 0xf641ee8a071202 0x2d1e05f82ba968b 0x1d84186871f0f05) (w 0x270447082128e3f 0x2d263d4841e91c3 0x2d2e0fa81f7076d 0x2d362f785f10e19)) (q (w 0x84a574cb4b15d2 0x2ba4480ca071202 0x1d92503c38d0726 0xeda392c1ff0e4a) (w 0x1d961ec84090526 0x1f6a5a5c3dd0771 0x2d461558b4f94de 0x2d4e0c2818311c9)))) (q (q (q (w 0x6e25aac2750571 0x19125abc1850166 0x2fc0dc4b5984ea 0x2d76172840896b7) (w 0xff25afc5db0c85 0x20ac3dd4b6195be 0x2c225b2c7db16c7 0x20a43ea4b6789e2)) (q (w 0x23245b388c28fab 0x2d9c49e4b69917a 0x2d9e49589371286 0x2dae2558af70ea9) (w 0x2db64628507116d 0x2cd63c98b350a91 0x1e325b7ca990f95 0x2dac0d6478d947e))) (q (q (w 0x30251fc8a7121a 0x2dae25c84b300e6 0x6b25b8c415089d 0x1bdc4eb4b73964a) (w 0x243a55fcabf12b2 0xafa5bac8a716e6 0xf0c4504b77845e 0x18442fd4b79878a)) (q (w 0x2df652e81ac96f7 0x2dfe466890b0031 0x3ec29a819d0231 0x260446e8018833b) (w 0x2e0619a811891bb 0x8d25c1c2730575 0x11bc316423583e6 0xeda5c2c6790cee))))) (q (q (q (q (w 0x13f25c3c3d7061e 0x12e425d846d092e 0x2e2e39488049713 0x4c03b86450bc1) (w 0x243c2ab8920971b 0x27bc2d389ce971f 0x10ac27e45a7912a 0x29ac36a4b918852)) (q (w 0x112425c4a6b8cca 0xe84104839c8893 0x81c106839e873b 0x2e4e16483fe8743) (w 0xbda5cacaaf0ccd 0x86c4ea4b9784ae 0xeda5cdc9311733 0x2e7e1308b9d8606))) (q (q (w 0x197a5d0c4bd0971 0x1af4506465f8bde 0x1aec4e44ba38d82 0x2e8e5d189c3174b) (w 0x2e9e19883390771 0x1c525d4c78d0559 0x143ad8bab9046 0x98c1338bad83fe)) (q (w 0x99e30786ce84c7 0x211234dc69b0da1 0x1b425d7cb53014e 0x6cc45b4bb18ace) (w 0x283c36089ca9767 0x1ad435b89c2976b 0x1adc4e44bb5976a 0x272a5dcc6b3176f)))) (q (q (q (w 0x2ee45108bbb8d7a 0x24bc35f89c8977b 0x1b1435e893e977f 0x1ddc1fe4bbf977e) (w 0x1c540024bc18552 0x11945b847158e2e 0xd3c52486d48e2f 0x12ec38b84b69787)) (q (w 0x7cc0fa82be8e2f 0xda41b5887a978b 0x8ce0f98232978f 0x2f26481836b120d) (w 0x1b425e5c4e10861 0xdc45d84bcd86e2 0x2f3e10d85fc9763 0x2f460fc85eb0bbd))) (q (q (w 0x19225e9c7290f1d 0x190a5eac07500ee 0x1cc3244bd78c96 0x2c5c5664bd980e2) (w 0xdac1ff4bdb87fe 0x135c166866a97bb 0x2f8630886d497bf 0x1eea5f1c64f0c85)) (q (w 0x1ca43d04aa19542 0x2f9634c870a8e53 0xaea5f3c5330b79 0x1ca44024be984ea) (w 0x1c3a5f5c3ff0e53 0x1c2a5f6c6990782 0xdac4564bef8c9e 0x1ae435b892e97e3))))))) (q (q (q (q (q (q (w 0x1ad435985de97e7 0x1afc36185de97eb 0x2e565ca82a897ef 0xd325fcc5310d61) (w 0x2ff61fd8bfb962e 0x2f925ffc3370e1d 0xa6c15d4be58c96 0x93c15d4c01852a)) (q (w 0x93c01d82369807 0x1fc2602c2bb057e 0x1a6438647f197a6 0x1a5c199831a97a7) (w 0x1022603c6bf0e1e 0x138425c4c09870a 0x3036338865c9817 0x19d2607c64b0e21))) (q (q (w 0x2abc1544c118c3e 0x304e2998710955f 0x215260ac6990da1 0x13942e94c1783be) (w 0x2ec05f8b7e9833 0x30761ee870e9837 0x97a60fc6a90e1d 0x2132610c46b08d2)) (q (w 0xb2c611c91d0592 0x28a46114c258546 0x309e59388009847 0x12e2614c37112f5) (w 0x206c3f74c2b8882 0xf1e1e38888985b 0x1eea617c0bf096d 0xc02542c6d1150a)))) (q (q (q (w 0x96c3164c31841a 0x10c2619c6750cf2 0x15c42184c358a62 0x1e341534c378ad6) (w 0x30e62c084308f1b 0x305261dc4670861 0x14a42184c15902e 0x30fe2ae86d0987b)) (q (w 0xbfe17f820705f9 0xd3a620c303077d 0x1b3a3f8c5fb0fe2 0x9dc15f4c438d32) (w 0x137e26f8b10988b 0x12ea557caaf0cd1 0x13942594b11817e 0x1dfe597877e988f))) (q (q (w 0x216643288590031 0x1ea2597c7270699 0x2eae20f80051756 0x10c2100c2010031) (w 0xc5c1df4c4989e2 0x3136298870a9897 0xfca3c6c78d06a1 0x1772627c707067e)) (q (w 0x15421845dd8bd6 0x15dc2e440558416 0x314e35f890298a3 0x243a62ac7e31011) (w 0x240c0958c578d7a 0x2444377891f0d7e 0x248262cc1c710b6 0x241c5fe836b0d66))))) (q (q (q (q (w 0xc5c1e083dd1206 0x9e41df83bb0606 0x1bcc48d86ef123e 0x316662c86e91246) (w 0xffa62dc5590b91 0x2f241a68c5d962e 0x317e48189071242 0x240c630c08f106d)) (q (w 0x3196387892298c7 0x1a0438fc71f03fd 0x2c8c2a34c67864e 0xa4454a4c698352) (w 0x29ee53d85c898d7 0x4940d44c6d8352 0x1141be815a98df 0x1af436085de808b))) (q (q (w 0x11e423e8baa86fb 0xd3459681ac8bbf 0x31ce1e883fa98e3 0x19da58acb1507f5) (w 0x2d942e24c7585e2 0x31e630e867a98ef 0x31ee2a48b3d0b99 0x31f628485011755)) (q (w 0x31fe2c1857d0861 0x1b54160860f0cf5 0x30e2640c37b07fe 0x13ac6244c398af6) (w 0xcdc19f83b69893 0x32160b581a89907 0x18442b38a750da9 0x300e60182be94eb)))) (q (q (q (w 0x321e03b806f096d 0x28c462acc550fc1 0x322641a84d7157a 0x322e30984d10cc9) (w 0x248a646c6f71209 0x32463518c8f8dd2 0x1734649cb65094d 0x2c6e58d87cc992b)) (q (w 0xee44824c97869a 0x326e181834c9933 0x6a464ecb2d0699 0x32863278922993f) (w 0x328448e4ca38dd2 0x32962ca85469943 0x20ac3ac87c70352 0x329e3f287db0f4e))) (q (q (w 0x32a62a38b230359 0x1992655c3bf1209 0x6a2656c611098e 0x32be09b8b25964a) (w 0x17dc37486111941 0x130c2e64ca18fe6 0x32ce0e2885a9963 0x32d63f485d90bed)) (q (w 0x220a65bc6e91221 0x168c4918cb987ca 0x16846328cbb8b42 0x31543324c658b36) (w 0x45c0b14cbd8b92 0x1ece3d9841e997f 0x2442660c1dd1069 0xdec4834cc39922)))))) (q (q (q (q (q (w 0x17dc54586d4998b 0x2a2e48c891d0c22 0x172a3c5ca870f15 0x2b442fb4a87897a) (w 0x328c06f84fc95a3 0x12cc25d842b0b82 0x6b2663c90b089e 0x21c4538cc9826e)) (q (w 0x7345e44ccb9206 0x15740e3885a999b 0x1afc6658ccd0daa 0x2014403881d0eaa) (w 0x311c48e86110cca 0x1acc4908cc71226 0x113c25d84b3097a 0x192c48586bd121e))) (q (q (w 0x29aa663c9111232 0x2b42535c611098e 0x1f32665c611098e 0x15246508ccf8fc6) (w 0x1bec34f4ca1826e 0x2074330880d14f2 0x1f9c40382991046 0x17542ec88050c92)) (q (w 0x29ac665866506ca 0x242448e8611098e 0x18c448b89151196 0x328c289842b0c96) (w 0x19f45c786bf1206 0x3346490890f086e 0x200433284cb1981 0x18442fb87ed1056)))) (q (q (q (w 0xc6c007827a9983 0x2c243878333075e 0x1a5c32482990cc2 0x2a2c66688a699a7) (w 0x233466985d51942 0x2464215890b122e 0x71c0a74ccd9206 0x328c6664cd58372)) (q (w 0x244c49084371922 0x1af448786b319a2 0x24644888cc7121a 0x4dc51f4c918d7e) (w 0x12f441a88a70122 0x24342e981dd038e 0x334c2ea8cc099af 0x242c48b88cd123a))) (q (q (w 0x323a660c42b0c96 0x157442d8cd70b66 0x1afc4818c910a9e 0x1acc4908cd11226) (w 0x243435e890f086e 0x324648c8911198e 0x2412663ccb71245 0x2f245354cd187ba)) (q (w 0x120c1dd890d07ba 0x1bdc4828ac717aa 0x32dc491864f123a 0x2464325890b1226) (w 0x1acc49086bf0c7a 0x18e466186971222 0x1e9c3c94a6b9922 0x336609b8bfc8f27))))) (q (q (q (q (w 0x31644838bc9114e 0x241456383dd0762 0x2c2438783c10dee 0x245c53586e91246) (w 0x242c48786bf1206 0x1af448886b31242 0x18e466186970606 0xbf412f4a6b9922)) (q (w 0x5840ef81dd0426 0x14e4314833302be 0x2c2432786570e1e 0x244c42d86e91246) (w 0x29ac2a78b8f0aba 0x245c4888cc30d2e 0x1afc11c8c910c72 0x242c35e890f119a))) (q (q (w 0x216a0afc6b31242 0x1574489816199ae 0x12ca17ec54f171e 0x2b4229cc4b70072) (w 0x13f405584bb0866 0x18a63088539097a 0x18a448684371995 0x2432314c913123a)) (q (w 0x32f425e84c70a72 0x192414c827b18ca 0x247431486110baa 0x1c48c864b119a) (w 0x330c5c78ca31226 0x1af448786b31242 0x2444489842b02be 0x2f240e488a68c53)))) (q (q (q (w 0x1fa42ec8a8b1942 0x1ec425c87d90866 0x133441a841f0156 0x242425e84d109ae) (w 0x246431889151196 0x248a3f4c91d1206 0x166c2d08c65180e 0x184465e4a6b919a)) (q (w 0x2464325891d0fd2 0x12145358ca30fd3 0x244c5c786290c72 0x144c215867d1216) (w 0x243c35f8009000e 0x57c66186b31242 0x6ba314c6bd1222 0x201c3aa87cb194a))) (q (q (w 0x19944538805026e 0x12ec25e80870176 0x10cc21b890d0a72 0x192c48e8ccd0c22) (w 0x243c35f89031232 0x57c66186b31242 0x29ae31486bd1222 0x29aa568c4e50a71)) (q (w 0x32aa535c9111946 0x229c0d7816502f2 0x150425d80870176 0x1d543f685f70866) (w 0x201440088071056 0x184429c84bd0cca 0x243421b8cc08a83 0x1754349863b0a82)))))))) (q (q (q (q (q (q (q (w 0x245c466891d19a6 0x2464215864b1216 0x24440af8cc30d7e 0x29ac2ae885b0c52) (w 0x1acc49086bd121e 0x38a2a0c9111946 0x308c25e80ab009e 0x200c1fc86650582)) (q (w 0x1b5440c881b0f3e 0xf944838bc9010a 0x84c38783c107ba 0x32dc49186571612) (w 0x242c48b88cd0626 0x13e48e80070c96 0xccc3308b090e1d 0x1844027831b041a))) (q (q (w 0x242c48b88cd123a 0x10ac65180091232 0x244435989210d7e 0x241c6118c5e809f) (w 0x4dc65181df03ba 0x157442d81c7114e 0x121434b8303009e 0x244431485410c72)) (q (w 0x240c003842b1216 0x248435e890f0d7e 0x13e0af8cc30d66 0x57e2a7855d02c1) (w 0x13a0b0c2f10811 0x131c2e5404f8d76 0x12cc29c844e8637 0x15062a785c8889f)))) (q (q (q (w 0x331a314c4c70cd1 0x242c02784310caa 0x135c2e5404f922e 0x1994613854494d7) (w 0x2432603c4c7086e 0x24743088c070fd2 0x6a23f4c64b1232 0x208c3d44c27826e)) (q (w 0x1a742ec841f0fce 0x199453c85f7098a 0x1f8c40088170fe6 0x15143e387cd1056) (w 0x331a262c4370c22 0x1f64408469d8c9e 0x1ea620f869f0f62 0x1b3436a84cd0656))) (q (q (w 0x200440b8c8b0cca 0x18442fb47cd8c22 0x1f24534866498b3 0x10dc26285450982) (w 0x1eb420f44c58c22 0x10dc17e84c48f5b 0x12842278923121a 0x242424d86550946)) (q (w 0x18c448589151196 0x248448789190c96 0x1fa400c42fd923a 0x192449184830b42) (w 0x242c46682990cae 0xf740e18c88898b 0x1bdc42d88a7120a 0x1f1c2a3812b026e))))) (q (q (q (q (w 0x1bec38787cd1056 0x301c48684c50cc2 0x245c48a8909171e 0x184448789030c96) (w 0x131648c8921123a 0x2f241b881df10b5 0x77451447c99206 0x216c0ef890707fe)) (q (w 0x20743e486d50aba 0x199440288070f42 0x131448985d3097a 0x143429385291222) (w 0x184417e84310a26 0x19f44858917123a 0x1a4434484ff0c96 0x240c35d8919009e))) (q (q (w 0x248435e890f0d7e 0x113a027c69d0d66 0x10c426f82fd8902 0x184c3ec8cb4898b) (w 0x940028c7d0e42 0x15142a4847d0a12 0x1eec3e38a2b0956 0x1f6c3f1882b0fe6)) (q (w 0x131c21b85c50fc2 0x1524092885a8a1b 0x1a763d8841e8c27 0x1ef42e2858f1455) (w 0x1fbc415881b0fb6 0xfea3d8c4c70fda 0xa2c32647cd9792 0x171453986cc8fd3)))) (q (q (q (w 0x1c44386859b0d32 0x1f363e689068fdb 0x5e40b68cb91209 0x172c2c784a88fdf) (w 0x142428085de900b 0x129c2a286150056 0x1eec3e385f70bfa 0x1f6c3f1882b0fe6)) (q (w 0x10dc2e28b3f0fc2 0x201c3aa81aa8c2b 0x24425587bb8f7e 0x207609b834c8f7f) (w 0x190c32080790909 0x16843ee85c894d3 0x1b5453183fa98bf 0x31f62d9870a98cb))) (q (q (w 0x1c2c4914c898d46 0x1854645c59b0b42 0x324648a88cb1212 0x31d433b82eb0425) (w 0x13c63e8cc69943 0x32962ea8c909947 0x9ea655ccd11791 0x1a5c03c8adb075e)) (q (w 0x32d638686430c82 0x32de4838bc918c9 0xf0465b83dd1919 0x184437489230e1a) (w 0x1afc48c804f123a 0x328c4898b8f1242 0x29a265bc6bd0d66 0x3296485890d194a)))))) (q (q (q (q (q (w 0x24141df863f0975 0x29342198165010e 0x4dc2a48a89035a 0x330630786769973) (w 0x2f241ff86d50582 0xdc46594ccb920e 0x84c63a860f0daa 0x32e41f483e7114e)) (q (w 0x207c3ac87c71996 0x1f8c3d3882b0f46 0x17143f087e50fb6 0x1c2c65a859b0d26) (w 0x329437489230e1a 0x233465b8c33097a 0x240c48c804f122e 0x10ac490890f0d7e))) (q (q (w 0x1acc6518913171e 0x323a3acc9110d7a 0x243421b815f0b6a 0x2c2438547c79232) (w 0x13c651ccc70fc3 0x323a652c9171216 0x1204227849f0e16 0x2424645850d121a)) (q (w 0x18c448589151196 0x246448e8489121e 0x32444884c8b9222 0x125c48686410baa) (w 0x322c61984bd09b6 0x10c46528913171e 0x19f448589170eb2 0x1af44878919009e)))) (q (q (q (w 0x129a3acc6b31242 0x2445514c8b886e 0x205c45388351056 0x162c53c81c703ba) (w 0x24442e984370f8e 0x131424c8497121a 0x245c48e8cc30862 0x1afc48189191216)) (q (w 0x1a643598921121e 0x1af43ac86870c82 0x2a1425347c7809e 0x243421b87c902be) (w 0x12f462484e50a66 0x242c48b87c71866 0x243c35f89031232 0x11dc34c86b31242))) (q (q (w 0x1af43ac86870c82 0x10dc515415f809e 0x1a8c62f89228f8f 0x243424084311222) (w 0x206440d87bd0f8e 0x1a64485891714f2 0x32845e4482b88ee 0x206436686d10c1e)) (q (w 0x248c4888c5f1036 0x125c21886a70d46 0x2e3c415891d1866 0x1a1c320815f1226) (w 0x245c46687590d32 0x1afc48c804f1216 0x1af43598921121e 0x187433a415f8d76))))) (q (q (q (q (w 0x1d660ef8a308d4f 0x6aa40ccb290a89 0xda41ff482b8122 0x28ae20d8bd0919b) (w 0x1772518c0fd1701 0x7cc11c45dd83f2 0x143e20c850e8473 0x1782358c5f10d61)) (q (w 0x105422545e183f2 0xc760fb831c8897 0x9ea288c4190a21 0x7d413e427b83ea) (w 0x121620b848484fb 0x113211bc1f3046d 0x17c4357444d882a 0x121e20b84868d5f))) (q (q (w 0x2a7232ec5ef0cb9 0x17b43154a85882e 0x18be2f6862e8c57 0x18b2330c5ef0cc1) (w 0xfd4611462d8bda 0x2a8e05a8c1a953b 0x2fd25c0c5f117f1 0x7e45fb4bd183f2)) (q (w 0xdf60fc837c97eb 0x1a7a30cc5e50c31 0x103c23f469f8bd2 0x9a60f6826888ff) (w 0xc3230dc5e50c35 0x7ac10f430d83de 0x142e208850a843f 0x882111c1eb0445)))) (q (q (q (w 0x103421e422183d6 0x10ee206843a887b 0x30322ecc1f10bb1 0x2d145034bf78bde) (w 0x2d164588b68940f 0x319a5b4cbc51809 0x7e45c64bc58bd2 0x98e0f68262971b)) (q (w 0x18522efc40f0bbd 0x1c8400246158aae 0x1c8e39180048e43 0x1238cc7190009) (w 0x1c74002471b8e36 0x1c763ad81fe800b 0x7fa3adc75d03fd 0x1d840ff475d8ebe))) (q (q (w 0x7fe3b181fe8ebf 0x107a197c789065d 0x1ebc20f47618f56 0x1be641386f8883f) (w 0x1d123a6c8290e99 0x206c19747459036 0x1cee403873a865f 0x1cfa3a3c7e30e8d)) (q (w 0x1e9c3a4473f8f4e 0x1d8e41187e68e93 0x1d9a3c4c8230f69 0x208c3b747679046) (w 0x1c6641287188edf 0x1d823adc8250eb5 0x205438d4761904a 0x1d7640a875c8e37))))))) (q (q (q (q (q (q (w 0x123d3c8150f59 0x1ffc3af40058ffe 0x107e3ff841e8ebf 0x1cda399c7d90e65) (w 0x1f643a047378fb2 0x1eae3ec87b68e83 0x1a72390c7d90e41 0x1e6439a469d8fb2)) (q (w 0x1db63cc876c8e6b 0x1e1a3bac7990ee9 0x1e6439147878f32 0x7ce0f980188e47) (w 0x62102c2050031 0x7d400c41f983f2 0x7de0fb801883eb 0x62101c2030031))) (q (q (w 0x23b400c4799914a 0x1ebe47c80188f5b 0x623dac8f50031 0x23f400c47b79102) (w 0x1f8e47880188fb3 0x84a00cc8330031 0x44109400b8016 0x5600a82128023)) (q (w 0x1762109c8db0425 0x17722ecc5e30826 0x17ac2f045e38836 0x1f9e20d8bd08bc3) (w 0xdf23ffc41b17e9 0x106c0fc437d8836 0x84e4c7821283f3 0x1e62403c4a117ed)))) (q (q (q (w 0x264c3d647999162 0x1ebe4cf87ae8f5b 0x1eda3dac99b0f69 0x268c3ec47b7911a) (w 0x1f8e4cb87e28fb3 0x2ba200cc83f0031 0x7bc5e2481587ba 0x208e03a8b8c9037)) (q (w 0x20962ad85530d39 0x328a40cc81914f1 0x13c48b890b0d12 0x11ec645482782be) (w 0x81c316867a9053 0x2442419c65f053a 0x209c41fc91b0de6 0x4400581f6904f))) (q (q (w 0x223625186789103 0xee2452c07504f9 0xa5413e48db830e 0x19a2476c3bf0772) (w 0x23d61fe88f18e52 0x151a47cc7210f09 0xd3247ec6d11652 0x5b4613498f8f26)) (q (w 0x2e3644188a715d3 0x121a5e2c6591865 0x2f4625c84b300e6 0x197a5fac6f31235) (w 0x197e33a867b053a 0x2fde387829f0cb9 0x5f41dc4bf998fa 0xf3e1e78724980b))))) (q (q (q (q (w 0x132c606cb8b0cd1 0x308e038827c9837 0x298e1ff8a630da9 0x19e433a82c10c1e) (w 0x540058b7e98bf 0x1eec2544c678022 0x322e04884cb0f77 0x1c42647c16d18dd)) (q (w 0x4946344ca187ba 0x247c37789109947 0x23f2659c827194b 0x2dc425c48fd8256) (w 0x121c65ac073000e 0xf943874cb7889e 0xb041af84089973 0x332e09585469987))) (q (q (w 0x7ca666c64b0cc9 0xdc447e4cd1806e 0x10e421a85de91fb 0x15740928ca8886b) (w 0xfec5f686d08873 0x295c669c8170bbf 0x186266bc7cf164e 0x1c2a30cc75b0fee)) (q (w 0x59461347f797ee 0x336e329867697ef 0x1c423d2c7a507fd 0xcfc3584cdd867e) (w 0x190219fc70b0e22 0x12f46484cdf8932 0x176c34689191866 0x13c49089170baa)))) (q (q (q (w 0x2bbc2e64c9182be 0x245c6334ce18f46 0x1c42671c29b18cf 0x319a672c59b1976) (w 0x19d45f786210d4a 0x125c24c82711866 0x242c53486410c86 0x1512673c04f122e)) (q (w 0x2f2436a4b3d967a 0x10c2674c2f50c1e 0x31322ddc5b90b76 0x33ae19f8c4d8a5e) (w 0x19d2676c3370771 0x19da232c46908ca 0x1902237c67908de 0xcac34f4cef8bb6))) (q (q (w 0x216a678c6cd0daa 0x943914cf3839e 0x33d625584a700ce 0x15142a480f30a15) (w 0x142c67a87c499ef 0x3ce2a2854901e6 0x12ac253806708fd 0x33e626385cc80cf)) (q (w 0x199433584930fd1 0x1c943fc47e98c22 0x33ee57885c88ff3 0x19fc53c4cfd87f6) (w 0x1ee2680c54519ff 0x1ac2033c06719ea 0x11dc2544cf5866e 0x341633f85469a07)))))) (q (q (q (q (q (w 0x9f2683c6ff07f5 0xeea684c3bf07c6 0x1a1c3214d0b87ba 0x1a943138ce29a1b) (w 0x2fbc56e871108de 0x12f4263891d0c9e 0x343e2d885c899c7 0x1f361e083dd0f99)) (q (w 0x30cc688c6270ce9 0x175430a89189a27 0x33946718a690d76 0x242448a890b0c9e) (w 0x109c48884a51196 0x17145398cf099c7 0x1ba4377858d0a02 0x1c4c65d85c49a2b))) (q (q (w 0x2c8434c864b0fba 0x34542a28819180e 0x17dc2ec8763101a 0x246421b86110f62) (w 0x338c48e84c70d76 0x247c37b890502be 0x246c37489230dde 0x339a3d8c9110de6)) (q (w 0x24842528ce31922 0x1bdc4828b8f121e 0x1ba449186ef123e 0x203648886f31236) (w 0x1f74253858f0b89 0x15143e58b2115ee 0x1bbc35d891e9033 0x10dc48c4c079222)))) (q (q (q (w 0x24742638819180e 0x24843d884ff101a 0x1ec64888b8f121e 0x1c32406c4bd18bd) (w 0x242c3278a690d0e 0x11e43e34c07894a 0x2d8c35d89190a1a 0x247426385c50fb6)) (q (w 0x10a42de83e5180e 0x242448a815f084e 0x2e3c48785c11196 0x1bbc48f86f7120a) (w 0x1bcc48d86e91246 0x14363d8859b1222 0x176c677849914d1 0x20d440b8ce88bb7))) (q (q (w 0x13245938add0cf2 0x10dc40c8545097a 0x193c35f85db1232 0x1bbc48f84a51216) (w 0x1bcc48d86e91246 0x1aec48c45db9222 0x2064603c4370f8f 0x13fc2ed891d098e)) (q (w 0x2e3c48789210a1a 0x1ec448886ef123e 0x176e199831c8a1b 0x20661df87b18776) (w 0x204c513841d19e1 0x90c19587250ffa 0x19ac53c86d50516 0x1f7c3ee8b8b14c2))))) (q (q (q (q (w 0xa2e30885c5197a 0x247a195cafb0351 0x11cc56e47fd8d7a 0xdc41a64c9188da) (w 0x32ee18183171206 0x33c2671c37114e9 0x1a74401881114c2 0xa2c2cf859d0fd2)) (q (w 0x29941fd48038c22 0x244437787fc99cf 0x1e6c1ff450d8a1a 0x33a60c083ba8ffb) (w 0x160c3094cef84f2 0x8f439246138a9e 0x246421b85489a2b 0x1afc48186bb0256))) (q (q (w 0x346613886609a2f 0x190268dc63b0d2d 0xeea68cc6491a32 0x347e1ec8d1d84e2) (w 0x34862e984f11965 0x28aa691c659067d 0x2b74534861f8c3e 0x4a410f4a698c9e)) (q (w 0x17ec3b682d30256 0x28d43f583ff0a92 0x205c2ec8a57164e 0xdec36a8a8b1042) (w 0x157448e89190c22 0x87e5f683fa8253 0x331c6908c91107d 0x14344898ca5104e)))) (q (q (q (w 0x216c094890697db 0x1d62094c1c7039a 0x4945b1885b1002 0x229c0488a3f0956) (w 0x1aec48c84370252 0x19f449084a50c62 0x20d425e8bed123a 0x244c652882709e6)) (q (w 0x301c3df41298a1a 0x220c41a816d0996 0x143448981d303ba 0x4a42e94759994a) (w 0x244c48886f31236 0x4a66528c570a1a 0x2e2c3688be50cd1 0xffc3cf87a114c2))) (q (q (w 0x241c51484cb06f6 0x1efe0e581cd106a 0x20d436a81e11989 0x2dd45938091102e) (w 0x49430884370c26 0x24742a787bf114e 0x243c4908cc717da 0x4a42c1885b0ae2)) (q (w 0x14344898ca5104e 0x317a094cca50f8e 0x2c9c68b46138c9e 0x184c54e83ff0f36) (w 0x246c2e78ca50aba 0x331c09489110de6 0x734483837b0396 0x244c0e3885b1242))))))))) (q (q (q (q (q (q (q (q (w 0x1efe6528c570a1a 0x1e6c16087c907fd 0x193c51c86790d7e 0x241c41a891d1056) (w 0x24840ef81dd0eb2 0x1bcc48d85cf194a 0x220c3df88a702da 0x244c09489110b6e)) (q (w 0x15223acccc70a1a 0x31bc3a98b21180e 0x1d6442d855d024a 0x229c0b68ca51242) (w 0x24442db88830f7e 0x331c28689130252 0x143639288128253 0x4a6652812918ad))) (q (q (w 0x10c23acc6510c81 0x10c22b6c5750ada 0x28b22bac5870afe 0x19d22c3c52f093e) (w 0xf8c38847bf8ca2 0xf8438747c78cae 0x41418e491b8d56 0x17ea516c3b70776)) (q (w 0xfbc3884a3f8c1e 0xbda5f6c65716eb 0x10a46594c078526 0x32ce6248adc98af) (w 0x319a662c4bd0e55 0x3142633c3ed07de 0x2fb444143c5878a 0x19ea68bc59b0b46)))) (q (q (q (w 0x31243df4d21897a 0x349614f870e8f7f 0x1c32693c1230351 0x1acc6524d298cb6) (w 0xf6420441298252 0x12cc233844e9a57 0x34be24084309a5b 0x2dfa698c29904f5)) (q (w 0x19025bfc0ab014a 0x195c3864d33895e 0x2c3e09b8b0e9a6b 0x2e32665c5591995) (w 0x58a5c6c1d1038a 0x34de5b8803d0066 0x19a25c6cb8d10b5 0x34ee2e58d3998aa))) (q (q (w 0x34f62188655067d 0x193c6488c4d0b11 0x1d6624087589a7f 0x16f2539ca730b91) (w 0xb4c3924d418852 0xf741db4d43859e 0x351e0ed8bc89a8b 0x12da6a4c087096d)) (q (w 0x12045294d4b8906 0x17e4016843a94a7 0x353624d86748877 0x2f2a6a7c4810965) (w 0x109c17e44db89b6 0x3244626843085fb 0x29643f24bcb8c9e 0x20ce24d883294b3))))) (q (q (q (q (w 0x30ca6a6cd4d0cbd 0x188463a48339066 0x354618c83be98eb 0x183c36a83711719) (w 0x126461e4b8d8cea 0x1a24348870b0c82 0x245c485815f009e 0xdc46a3885a809f)) (q (w 0x10cc2a446919206 0x1a4453986d4987b 0x2e3c35f84d7106a 0x246448e86110d7a) (w 0x351e35989210d76 0x298437a8cab0da9 0x171432587dd0fda 0x18446a38cbd0516))) (q (q (w 0x19f44658915123a 0x2e3c35d89190d7e 0x1bec35989210d7a 0x1b545c68bc88517) (w 0x1f943ee8aa514c2 0x19d430785c91222 0x240c327804f09c2 0x1af45c7890f0d7e)) (q (w 0x9f23f6c6b31242 0xee41dd868b15b6 0xa2c3f6883e971b 0x32946638129121a) (w 0x1a74408428b9226 0x1fbc0bc8c988fdb 0x155c2e647ef82ca 0x2f262198ba0907f)))) (q (q (q (w 0x244c49185a11221 0xc543f749238516 0x2b0456c89051206 0x2bc4538cf30356) (w 0x120c13d47ef810e 0x345c67286410c86 0x1fbc5bf4ac18c9e 0x32662158d228fdf)) (q (w 0x2b7221dc43b0bed 0x319c0af862709c2 0x193c5f787110d1a 0x168c441859b1582) (w 0x10cc3f784b882bf 0x1a444108a8b154a 0x204441a85d919e2 0x1a7425e84d70ec6))) (q (q (w 0x114430888031692 0x1acc02789191242 0x57c48e86bf0d76 0x232c48489150c62) (w 0x19f437d8129121a 0x16742cf8923194a 0xa2c48885a31106 0x13e4888bf51226)) (q (w 0x13c35e86b3171d 0x1972027cca51226 0x3154335415f8856 0x1a3626b8abd0517) (w 0x151a348c4430971 0x141c2a247ef8a0e 0x20d6308866a9007 0x32a2465cac70771)))))) (q (q (q (q (q (w 0x34f2489c1250a0e 0x119c5e849159612 0x24841b88c529247 0x209c2c1885b0b02) (w 0x60c3e683b89517 0x16540d788a71546 0x240c0958cbb0a8e 0x2c9c37b89050d7e)) (q (w 0x205c52b8aa50f26 0x184454586d51042 0x12e404386bb1232 0x4a44868c5709be) (w 0x331c488890b122e 0x2484233854f123a 0x216c2c08571121e 0x13c65288270b06))) (q (q (w 0x61c0838d1a9517 0xedc1dc870d04f2 0x1b3c3e683030d32 0x1c9c530879b069a) (w 0x2ba409b87531472 0x240c4418911114e 0x28a42ae8a628f9b 0x7340e5885b120e)) (q (w 0x246430887cd038e 0x1acc49087c90d76 0x243c37b89050d7e 0x247465289110d7a) (w 0x137c54585d30b6e 0x2434485891718ae 0x2fd4663804f0252 0x2f2c49148839222)))) (q (q (q (w 0x1f346464905884e 0x157430947cd9222 0x71c0e6885b120e 0x16dc35f87c90f9a) (w 0x1af4487860f0ba6 0x188c49084df120a 0x242c48b8c571966 0x24346528883104e)) (q (w 0x2fd4663804f0252 0x48c638404f9222 0x184e352870c8253 0x19d23e4c66d0e15) (w 0x1c2a3e6c4310946 0x1b7e32c86750dbe 0x2af2413c29d0e19 0x173242dc4d71a72))) (q (q (w 0x17542fc48838516 0x241e3478646920b 0x243638e876f04d1 0x2494488c6f71261) (w 0x250c1f28884922f 0x24ea48cc5a10b46 0x16841e2491d8de6 0x248613082a8878b)) (q (w 0x3142491c6e91285 0x3542545c3d10b62 0x2a8e49d893f04ea 0x24c2560c37b1281) (w 0x2fd649f8b8f8dde 0xefa629c275077d 0x1bcc4984c5784f2 0x1b9c49d4c679276))))) (q (q (q (q (w 0x159c1bd8cfc991b 0x32a63bb82a8994b 0x1c82655c0b117d1 0x166265dc17302ee) (w 0xefa57fc5cb15fe 0x234265ec3bb0666 0x331e49b80150022 0x20da672c5b30e21)) (q (w 0x2c6634cf38992 0x345e1f28710998f 0xaea68dc2750775 0x2dc25d4d2385b6) (w 0x149e293850e9a7b 0x351e6018237057d 0x1c3a6a9c03f057d 0x4945b94d5587da))) (q (q (w 0x355e05f84b896e7 0x35662ee86970d8d 0xeda6adc497090d 0x143434f4d5d8626) (w 0x6140c188d08a1b 0x190c24d84849abf 0x1fb46784d618c92 0x331e49b8cc68fdb)) (q (w 0x30ea6b1c3190771 0x30ee25b84b90932 0x159c2ac8bf31281 0x359605882bc97e7) (w 0x11a422786b70c59 0x184453146038c06 0x182c11b4a638596 0x359e14e87108c17)))) (q (q (q (w 0xae26b4c255046d 0xf5c6634d6b8452 0x4141db4d6d87b2 0xa6c33c4d6f8776) (w 0x2bb40568cf29ae3 0x5b40d549039206 0x1a2429586b095db 0xc34375869e8a57)) (q (w 0x1a2619387851022 0x12e2679c0c1096d 0xaaa6b9c4470156 0xcdc18e4d75842a) (w 0x81c16d8b849aef 0x35ee39682a89af3 0xffa3bfc77f0555 0x4040fb4b199632))) (q (q (w 0x356e6ad84b89afb 0xa0c5d64d7f9622 0x360e13988189b03 0x36160fa81f3057d) (w 0x2c4620a84171621 0x239258cc3691631 0x211a6c3c14b028e 0xb2c16489e909d2)) (q (w 0x192469886409b13 0x1c3425185bc9a63 0x9846204d8b8e1e 0x1c726c6c2a706a2) (w 0xb2c58c4d8f8ede 0x364e24f84fc9b23 0xa9a466c2cb1199 0xbac6954d958eee))))))) (q (q (q (q (q (q (w 0x1e6c589834a9b2f 0x366e1e08bc09b33 0x53a684cd090771 0x27926cec007001e) (w 0x110c6054d9f8436 0x368623484b89817 0x239232fc4e10cbe 0x11226d1c139027a)) (q (w 0x1f45d64da58176 0x188c33a407d80f6 0x190c24d86489b4f 0x2e561658b949b53) (w 0x36ae049809d1061 0x36ac459808f1081 0x25ac374897c9b57 0x27bc37489ce9b5b))) (q (q (w 0x36c637489aa9b5f 0x10dc2554db39372 0x36de265866a9b6b 0x36e650f86e913b1) (w 0x2dca6cfcd9f1265 0x4dc2a34dbb886e 0x36fe10d8b189b7b 0x28426e0c9231261)) (q (w 0x31c26e1c9d50dd2 0x1ba445b4dc5826e 0x131c2544dc79192 0x259c04e88ac9b93) (w 0x4400587ae9b97 0x166c6504dcd93fe 0xb5c0054dcf8c96 0xb5c6e64dd185ba)))) (q (q (q (w 0xb5c4404dd385ba 0x2c46a4dd585ba 0xae26ebc9550022 0x4400581f503e6) (w 0x1bc6684dd98426 0x375a668c2bb0572 0x6141dd4dd7802a 0x37766b78cd09bb7)) (q (w 0xeea6ecc0151bb1 0x443cc4ddd9bba 0x22f400a88bd0016 0x1c3429986b09bbf) (w 0x23626f1c7111bc3 0x9cc00588d9802a 0x23626f2c97104d6 0x23664b8800b0022))) (q (q (w 0x379e09c81830371 0x81605980b90409 0xe6a6f4ca730da1 0xd4e128833106a6) (w 0xd54321829f076d 0x25a26f5c2710ffe 0x1af46f6c973086e 0x1ffc6b04def8d76)) (q (w 0x37ce19c83b69be3 0x37d612b82510571 0xf8c32b8de10f8d 0x37de51a85f89bc3) (w 0x28b25b2cb650b99 0x14a42874df987c6 0x304e60986b09bf7 0x1c2a6fecadb0532))))) (q (q (q (q (w 0x196c6bc4d259a4a 0x37fe32b86429af3 0x30041dd4e0184da 0xcc46f94e0384d6) (w 0x1abe60986ae9be7 0x304e26484d71365 0x38162d085a31141 0x381e10786531709)) (q (w 0x38264ee856710d5 0x29d2705cc490cf5 0x168c4434e0d89ae 0x2d8c2544e0f92a2) (w 0x384e32786769c23 0x2e405680b30031 0x385e05c81b89c2b 0xee270cc1b30775))) (q (q (w 0x3140dc4e1b863a 0x2e9c70d40c59afa 0x224c2d889de9c37 0x1a8438645b19c0a) (w 0x387621b892c9c0b 0x9d470fc4a30cb9 0xeda710c70f0e1a 0x9d46b04e2387c2)) (q (w 0x389e13a86489c4b 0x16fa714c6bb1ab1 0x169a2dfc4270852 0x1aec2ee45a78b62) (w 0x41c6b7869704ea 0x1c3a2eec0171ac6 0x37ea70fc70d1c3e 0x216a715c6970d7a)))) (q (q (q (w 0x2a415b4e2d8ace 0x10c215bc2df044e 0xaf2276c4ed09e6 0x377a717c0350076) (w 0x16f2718c2e105b6 0x14cc2dd849f1612 0x1184010804a9c67 0x38d612b86768043)) (q (w 0xb2c71bc6110ccd 0xbb41798dde9c73 0x38f63478a2a9c77 0x22da71fc3dd0811) (w 0x12a720c8c50dde 0x173425584610046 0x2fba230c4c901aa 0x1c4266ec64f19ba))) (q (q (w 0x19da719c70d1c66 0x1bcc460461d8c3a 0x391637888c49c87 0x391e35583e10e19) (w 0x2312721ce43116d 0x23043598e498dda 0x3936723864f1c97 0x19ec38182570dc5)) (q (w 0x1604727c6250cea 0x22f44588b09168a 0x23025a2c6630df6 0x394e56e8e518dda) (w 0x189445e88b10b0e 0x1f946d58b369cab 0x86c35485cb09b6 0x38c412b88a70dc6)))))) (q (q (q (q (q (w 0x22f445882c11c76 0x229e25e88a90c4a 0x393c4538e131ca1 0x1ad446288bf1caa) (w 0x2d1445c86b90d66 0x392a453c6250b36 0x38fa59bc6251c26 0x31242e94b45872a)) (q (w 0x393e72988c49c97 0x393c3388d1703cd 0x95c37186a91c96 0x22c459b8e3b05e2) (w 0x1acc4538625117a 0x1b645f78e50966f 0x229c35988c5166e 0x3912453ce4d1bbe))) (q (q (w 0x229e45388ab0d66 0x10c259bc64f0e19 0x11cc3174e3b89ea 0x23f62ae88fc8c5f) (w 0xeea726c59b0e21 0x157442f4e4f87b2 0x1b144344e5192be 0x157442e4e5390ba)) (q (w 0x15743ec4e559282 0x15744364e5790b2 0x15644f64e598aae 0x21a272cce5910f6) (w 0x39644e589bd0ace 0x397654c85f89cb7 0x397e43c855913d5 0x1b1446385571169)))) (q (q (q (w 0x9dc56a4e618d72 0x139427b8daa95ab 0x399635d88c49cc7 0x399e12d82550579) (w 0x28ba32fc4270cbd 0x2f42734c427090e 0x2a940d64e6b884e 0x1acc3778a149cdb)) (q (w 0x39c621b8c7a9cdf 0x39ce0f98b1111b9 0x11fc13487750f71 0x39d613a8c828eeb) (w 0x166c73bcc0f0cd1 0xbc41758cc69cf3 0x39f632a87109cf7 0x39fe49e84c71259))) (q (q (w 0x24b2740c2610c89 0x14e46794e83813a 0x4e409e88d099e7 0x178620d85e09d0b) (w 0x1ffa3f3c5eb0fcd 0x17ac1be47ff8bd6 0x201e14e880686fb 0x182a5bfc0b116fd)) (q (w 0x904010460b807e 0x90609f8e848043 0x1a22440c0151101 0x13846d346898d02) (w 0x35e61078d789b4f 0x180a411c5eb1045 0x83c6f54603882a 0x37861068de09bd7))))) (q (q (q (q (w 0x381a61dc52f1875 0x10845344e07840e 0x31c00380c894d3 0x190c03c8484818f) (w 0x84c44040c98c82 0x177618c85dc9103 0x360a61dc5871875 0x109c5344d83801e)) (q (w 0x35fe05f8d7e94d3 0x10dc26480930955 0x18243498a2a9d0b 0x3a261d08d2a9d0f) (w 0x121a67ac68b19e9 0x25546eb4e8b80ee 0x3a361d084089baf 0x181601f86051ad1))) (q (q (w 0x73441b84d71265 0x13244294e8f8392 0x28d42fd4e919372 0x3a561bf84089d27) (w 0x121274bc4370bf5 0x183c7494e99892e 0x17b42f786769d27 0x26e421b8a109d37)) (q (w 0x3a7e7348b709d3b 0x1e438b4ea19afe 0x3a9603a8cd09d47 0x190c320807904f5) (w 0x100e201870c84f7 0xbea30dc7f90c35 0x2ec60547f98392 0x211c26589ac9d4f)))) (q (q (q (w 0x2f405b87989d53 0x190c6d486608f33 0x28343088a208cc3 0x361600a8d849d57) (w 0xb741098dd10022 0x543ec4ead85ae 0x3abe501800b0022 0x120e00384830e2d)) (q (w 0x792758c0ff030d 0x30a759c4e909ca 0xf5c6ec4eb580de 0x22941dc4eb787b2) (w 0x3ae61eb820d170e 0x2407f823506b9 0x3af63278ca09d77 0x34a2604c2f11811))) (q (q (w 0x377275fc65b0d5e 0x540fc4ec184d6 0x3b0e2f5800b0022 0x7ca762c30f1101) (w 0x132c4da41f3802a 0x1d7c3cb4ec7909e 0x3b2630786e28f2f 0x35bc1dd8077030d)) (q (w 0x3b3672a892e9d97 0x34b669684150965 0x3772767c6110d9d 0x135c69c4ed184ea) (w 0x105c2118d189a73 0x43403e4d198836 0x3b4e0cb81950216 0x3b560b481670e45)))))))) (q (q (q (q (q (q (q (w 0xaea76bc22b06b9 0x2ddc5154ed985ce 0x3b7605482be9db7 0x3b1276fc4770c89) (w 0x3782770c2e905de 0x2ac61ec82711562 0x387c6f1815f0d61 0x3b8e21b854a82bf)) (q (w 0x2aa2772c315076d 0xa746f14ee797b2 0xa743214ee982be 0xb344184eeb8cc2) (w 0x3bbe37388c09ddb 0x232435f86e51189 0x3bce16e8d6a9de3 0x3ca77ac4371165))) (q (q (w 0x9d477940f3886e 0x15740958bc29de7 0xf841dc4bc386e2 0x4400a88589def) (w 0x21c6438800b10e2 0x54008800b0fc5 0x2c0fa4ef993ee 0x89c15c4efb802a)) (q (w 0x26bc10d892c9dfb 0x290652082aa9dff 0x175c21b80930bfa 0x1ebc575821b11ba) (w 0x1acc35b87ad0966 0x265c35c86b511a2 0x34160864f100e 0x105c00b8013082a)))) (q (q (q (w 0x5c00c870d1216 0x224a2ebc00d0026 0x1bb44ae416b82d6 0x3c0629785bc9217) (w 0x2bbc37685c913d5 0x275a781c2a90efa 0x244c42f4e6f9cde 0xeec4ae894f129a)) (q (w 0x39bc781826104ca 0x39ac453804f1b56 0x119c78081bf0336 0x1c3c2cd852f0862) (w 0x1adc2a785751872 0x201c33786e30d66 0x1c342f7864f0cb2 0xbd41608b5d0bae))) (q (q (w 0x3be2132c40905d6 0x37340fa8be30dda 0x84c00a80110016 0x17c435086ab1d86) (w 0x1024175816104ca 0x9963788dd682c3 0x9922ebcdcd07ba 0x244e1f383dd07d2)) (q (w 0x175a735c4051d35 0x5841f483e70d66 0x175c73580148baf 0x175e0b083e707d2) (w 0x39ae37a86f11429 0x242e735890b12b1 0x18943598e1307ba 0x5862eb82f102c2))))) (q (q (q (q (w 0x375a0b5c17902d5 0x7d448983b70dea 0x2c77c82131b9a 0x196c0088881002a) (w 0xe541c785ef0c9e 0x19da2ebc6b302c2 0x1b7436d85d70806 0xf74386416182c2)) (q (w 0x175e04989b48807 0x1b7609b812310d1 0x23923f8c21b0fe1 0x1ede3db88e90b46) (w 0x4400a800b11d1 0x5bc0bc887e9227 0x39ae0b6888682df 0x1b7442e8125125d))) (q (q (w 0x244e4f189128dbb 0x1eb2737cb4f0551 0x27cc00880150016 0x373600a8dcc93e7) (w 0x12a2780c21b15c1 0x283a57cc2a915f2 0x2492781c9410436 0x1af435f894d026e)) (q (w 0xc6c04e8a7c9e0b 0x3c1e04e84ac94fb 0x4dc1a74f09886e 0x3c3609b8b309e17) (w 0x2fae1658beb1c71 0xb2c10d8d9507f1 0x3c3e1bd8a6287f3 0xa9a6ffc2711bfd)))) (q (q (q (w 0xb2c1fe4f1184c2 0x3c560958b189e27 0x2b8278bc36907f5 0x2740d64f19813a) (w 0x3c7637889ea9e37 0x3c7e164808f16f9 0x25da3c3c7871025 0xbe2612cc251452)) (q (w 0x2fec4664f2184ae 0x2b476c4bfb86d2 0x3b6637b89ba815b 0x6a254ac23b1529) (w 0x89c15e4f239472 0x3c9e04781aa9e4b 0x2722794c08f1169 0xf2c1e74f2b8dca))) (q (q (w 0xf3e37789ba8797 0xb34796c1c91085 0x3cc60ee88689e5f 0x9a26a1cd431025) (w 0x1ba44dd4f3380ca 0x3cae79589cc9e6b 0x16a62d685a90f65 0x3cce1538f330555)) (q (w 0x88a658c5631961 0x3cde15382a9004e 0x3ce61b783650e49 0x1d9e38e87671e6d) (w 0x193279bc0ab0891 0x28c5c1464d8926 0x3cee1188aea9707 0xaea79ec1d51121)))))) (q (q (q (q (q (w 0x6fc4484f3f816e 0x3d0e0e989bc9e83 0x23827a2c63d096d 0x19127a3c2e105b6) (w 0x3d2e3288f498902 0xd427a6c5d517ad 0x77c4de4f4f842a 0x3d4e04382bc9ea3)) (q (w 0x3d5651c87db0635 0x2b327abc6b31671 0x4cc38a4f59842a 0xccc1988b5c9eb7) (w 0x3d7e3108e129ebb 0x19a42e5864b1c99 0x1e843d18b8b15de 0x3d8630584b89c9b))) (q (q (w 0x35a276cced91299 0xeac0d44f63806e 0xe945974f659472 0x3c5a1d2c1a90ea6) (w 0x2cbe6938a390f36 0x1c3a5ffc33317fd 0x135c3344f178a62 0x3da635989ca9ecf)) (q (w 0x12da7b5c6a10e1d 0x29d26c9ca2f1b26 0x12f46664f6d898e 0x153c34c85d30e16) (w 0x3dbe35989c8999b 0x210a133ca6104cd 0x3d6a7b8c08f03c2 0x17642fe4f5b825a)))) (q (q (q (w 0x3dd635484da9ee7 0x1c82407c80f0d3d 0x1c3a7bbc099012a 0x193c33c4f798d46) (w 0x29bc4008e389ef7 0x3dfe36e88b49efb 0x3dc60e68f711169 0x38ae34b81071c55)) (q (w 0xaa27c0c4e50cf5 0x1f442b44f83956e 0xa7432245698ec2 0x13bc71d47618526) (w 0xcec19c870c8fa3 0x25343788bbe9c77 0x3e1e26b8e4c9f0b 0x1a7a7c4c13b15d5))) (q (q (w 0x3e2e36786d50a3a 0x38e260fc5bb183d 0x368461947298e52 0x189e31384309f1b) (w 0x285c7c7c6e71449 0x1ba437389d69f23 0x3e561b583fa9f27 0x27727cbc36b1109)) (q (w 0x276a7ccca250dd2 0x288a7cdc6e90dca 0x3e767cd89df0dde 0x277247cc8f90619) (w 0x250a7cfca250b42 0x1bf458a4c8d991a 0x3e863738a168dfb 0x33ec5eec2c917b9))))) (q (q (q (q (w 0x33a61398ce899f7 0x309c596cb2d1e15 0x3e9613a8f909f47 0x5ee38d874b02f5) (w 0x6b43a5cab70559 0x3ea63728a209f4f 0x279a7d5c6ed1431 0x2f415e4fad8dce)) (q (w 0x3ec60478ae09f5f 0x6aa06bc04b01ad 0x10442a54fb39476 0x9d40274fb5881a) (w 0x7bc07a88f89f6f 0x3ee67c18cc891f3 0xffa7ddccd1009d 0x3efe1b38fbd85a2))) (q (q (w 0x3f0609b8c9d184d 0x31a21eac79707a9 0x23c7dc47978b1a 0x3f1605b8c029f87) (w 0x223a7e3c08f15cd 0x10dc5e7488f87a2 0x3f2e02981629f93 0x3b727e6ce03009d)) (q (w 0x2f415f4edd84ea 0x3f1e1648fc69f9f 0xefc15c83031e9d 0x3dce3b18f729fa3) (w 0x304c42084c71099 0x3f4e0b68c6c9827 0x289265dc0991975 0x4ac5fe4fa99f52)))) (q (q (q (w 0x1bcc4ef4fd586d2 0xaea7c9cf931432 0x22a27ebc26b05b2 0x1b9c43a4e839d06) (w 0x371442a4fd990fa 0x3bbc4644fdb90ba 0x2f1c560885c9ddf 0x2f1c61488609583)) (q (w 0x1b740958854978f 0x1ba443e4c298a76 0xa40bd4fdd90d6 0x151c2a480f700c6) (w 0x2a945938c6f035a 0xa609287e50fb6 0x3bea7efc1251e35 0x276a77dc2130022))) (q (q (w 0x25e24ebc9d70dda 0x19547a44fe18dde 0x2ba42d18a7a9e93 0x3f8e37789ea94f7) (w 0x3f9600a8011030d 0x3f9e37786f31429 0x34be32084171a5d 0x1eba7f1cfe3139d)) (q (w 0x3fa63778fe719de 0x244a7f5c6ef0f5d 0x2722489c3e307c2 0x3d6c5a44fed8dde) (w 0x7fa7f8c0951fdf 0xff41bc8375079a 0x25aa7f9c2cb1566 0x216c50d4fe19fc2))))))) (q (q (q (q (q (q (w 0x13a462f4ff5909e 0x3fe619388f89fef 0x22627e9c5a31fa5 0x166c6f44ffb8de6) (w 0x1bcc77c4ffd8d32 0x400637989e69fff 0x400e27482f31ef5 0x5c4cb86ed0f5d)) (q (w 0x286a802c00d0026 0x27fc6e650078dda 0x3be677c86ed1b9b 0x402650d86ef13b1) (w 0x402e4d586ef1369 0x26c24ebcfe713ad 0x25d24d8c9ab0de6 0x2f02806c96b0de6))) (q (q (w 0x213a807c2c90126 0xdac41b50118dde 0x2bc45ee501390a2 0xfec1649012a02b) (w 0x30343aa501787fa 0x4066376893e981b 0x284a314c2cb0c51 0x1bb44ba501b8dda)) (q (w 0x315662a831a92eb 0x14dc08c501d8c52 0x40044e7501f81f6 0x214c2d08844a003) (w 0x408e24f84f8a043 0x2aca812c06f030d 0xefa813c31b15e2 0xf52814c8811df6)))) (q (q (q (w 0x40ae1948283047e 0x2d8c0d585970951 0x1bcc509502d954a 0x16ac3d9502f93b2) (w 0x3fec44950318b5e 0x40ce37689c49ff7 0x40d642286e910a5 0x211281bc6f31089)) (q (w 0x2aec4e75011a022 0x1bdc37589de9577 0x1bdc4224b019602 0x155c1b58cfca073) (w 0x40ee07c881a99fb 0x3a1281ec6f712d5 0x1794366503f96c6 0x40f44a250418bd2))) (q (q (w 0x26ec09b8930a07b 0x1c54124871ca087 0x2c5e58b8f0a8493 0xffa3cbc5910f2d) (w 0x1c0437e5045962e 0x329c3cb85c88dfb 0x329e2748f7a8f2f 0x61a823c5a31139)) (q (w 0x26ea824c0070012 0x3fac472504b9fda 0x447628ef6a09b 0x414619b8880a09f) (w 0xd42829c1791249 0x2c9c0794ba99752 0x86c74b40f396c6 0x287c3738a129d2f))))) (q (q (q (q (w 0xdac2ab86d4943f 0x415e21b85fca0ab 0x41661fe8af10635 0x27727cbcf97113d) (w 0xdac4db505b86d6 0xdac757505d925a 0xfb46eb505f998e 0x183c482506187de)) (q (w 0x4c20b8d30920b 0x19546974d318836 0xc0c1a850638862 0x168c4445065876e) (w 0x41a63758944a0cf 0x96c835c2931df5 0x57c1788880a0db 0x2722837c3dd169a))) (q (q (w 0x1bb44f55033a066 0xfa475f507193ce 0x3eae3728faaa0e7 0x3eac50a86e71445) (w 0xfa41f38ec29f57 0x168c57d8aeca0eb 0x257c37a8a1695f7 0x230437a88aaa0ef)) (q (w 0x285c37989dca0f3 0x282437989d4a0f7 0x40de81b884aa0fb 0x2582776ceed1185) (w 0x24ea83fc6f50dce 0xbea840c9250dea 0x2862841c209041a 0x256683f89590dd6)))) (q (q (q (w 0x1186818873508c1 0x286637886eb1445 0x28644b086e512b9 0x9843258aae9433) (w 0x2abe73785cc9447 0x22d446385570d19 0x39be77688c31062 0x38fa83fc137127d)) (q (w 0x1ba44f7508585e2 0x42261758408a10f 0x257637786f712b9 0x422e43586f710bd) (w 0x25744a786f113b5 0x21ac3778878a11b 0x4942ac8796a11f 0x4400588e48f2f))) (q (q (w 0x1bcc43a5091802a 0xbd40f2509390d6 0x1bd442f50958812 0x426621b8a0aa12f) (w 0x426e4338567136d 0x19a284ecab50b91 0x274c848509f859a 0x42866eb86f72123)) (q (w 0x25e2851c56712bd 0x3bec6a2497592ea 0x428e851885ea14b 0x216a853c08f0359) (w 0x15644e650a98c96 0x3c9c45a50ab90fa 0x131c52550ad9086 0x17042e485cb2136)))))) (q (q (q (q (q (w 0x26ac04988449497 0x41a6834897ca15f 0x41ca858c79712d5 0x193c13d5073841a) (w 0x42ce35f908c84f7 0x3e7285ac09d1b75 0x3ae40af50b78d7e 0x42e61ee8b4d1d8a)) (q (w 0x3ae466e819b2129 0xedc1dc8efb06fe 0x2d340b090731d8a 0x7540c3507387ba) (w 0x3a5413c8ebb05f6 0x42441db83b906fe 0x2d3435c8de11d8a 0x1e5c4eb86c307ba))) (q (q (w 0x42cc85b86bf20e6 0x42560a985c10546 0x261c4ec80291579 0x62c3cb884511c6) (w 0x38fc17782f103ca 0xe1485983a3216e 0x54c2e08559212a 0x252437589a68053)) (q (w 0x42ee37b89aaa12b 0x213a7ffcfff2121 0x29fa85ec9b50992 0x3ae253fc09d098e) (w 0x3b846954eb9861e 0x13247084d2b9d8a 0xfa48444e118fb6 0x84c00581f2a113)))) (q (q (q (w 0xe1484241f38022 0x209c70f5073a0e6 0x34d61f48d34904f 0x34d24a5d0bb1295) (w 0x42ee1f486570d5e 0x253a132c2651b99 0x1b147c24e0f9c1e 0x1b148254f85868a)) (q (w 0xa601490bf8d7e 0xa445586bf1c89 0x43060148ef09c8b 0x9e4861cebb030d) (w 0x34ac85c8d450772 0x20c40ea82e905de 0x1ae446386110d1a 0xf7471f82c1117a))) (q (q (w 0x430435f90731186 0xa8c2e081531c8a 0x398401486c3117e 0x1afc72448bd8052) (w 0xe146ef8ab11182 0x430445e837f0712 0x21f2014c0291c8a 0xbea45ec85f0dd6)) (q (w 0x5b44a74d2b853a 0x2f7e3088bde9bbf 0x20b211ac03f0469 0x10240ea82c11466) (w 0x1bd444c4e4587d6 0x2d962ab8b649c93 0x224a730c2cd0d19 0xaa2642cc85149a))))) (q (q (q (q (w 0x40fc3ed4ad795ae 0x32840cd8d0aa07f 0x41cc17d8d2b0526 0x41ce0f28e3f0d7e) (w 0x87403480ef02f5 0x39140d581ad0dde 0x202c3968aa50556 0x21cc35c887b17be)) (q (w 0x1afc43b88790d86 0x62c047907305e2 0x215c43181e5105a 0xe8c01485c10546) (w 0x42cc85b8e3f0582 0x3aec03a818682f7 0x365c7628d450772 0x378a42bc3dd169a))) (q (q (w 0x215c8418d2b0d72 0x38fc15186bf0d86 0x42dc0bd81d107ba 0x3d9c50e4e45a166) (w 0x3b2c324507390a2 0x984860c3dd2173 0x23c405872d0552 0x38fc160885120e6)) (q (w 0x19a42ab89c6a0e7 0x29bc57788010b9a 0x304c6d582a90efa 0x23c2ab8842a18b) (w 0x1cb457782a90b9a 0x431e334880b1012 0x402486384bd19e5 0x98431e8279218a)))) (q (q (q (w 0x3ba432590732182 0x28ac36286b91bc6 0x82417886bf0d86 0xa8c0bd81d11c8a) (w 0x42dc1ee8e3f0582 0x1b0c861417ba166 0x35141dc8eb904f2 0xba41778ee110e2)) (q (w 0x38fc0bd81d503b6 0xf745a680290546 0x21e20bdd0b72166 0x21d435f8cf38dda) (w 0xe241c288711562 0x42dc0bd837f070e 0x3bc40bdd0b30052 0x1b0c178885690e3))) (q (q (w 0x1b1473748579c7e 0x22fc35c88c70c22 0x74442b88c30d86 0x21541c381db10e2) (w 0xa8c01490b302f6 0x5ee2eb884e8053 0x3a2a1c3c0b50371 0xd0480f45d78932)) (q (w 0x1e6605f879890e3 0x30a2612c2a31849 0xf948304c29868a 0x39be10690ba9c8b) (w 0xbf23dfc42d0f7d 0x40452842fd8846 0x2e1674d8b8494a3 0x186a5fcc5b317f1)))))))))) (q (q (q (q (q (q (w 0x83475f461b8bca 0x3aee0828eba9d17 0x2572326c5e70c99 0x41043f64ebf9fd2) (w 0x1efe21187be8fdb 0x22025fcc6a317f1 0x2e1c32183b70bde 0x3bc677d83b69dd3)) (q (w 0x37ae74d83551bd6 0x5160a4814503e9 0x643ec8e2d0f69 0x304c557485990b2) (w 0x6e404388590176 0x9e4178864b06b6 0xc548378ec51bc6 0xee41308293061e))) (q (q (w 0x42dc1ee8b4d1a16 0x71472d82c10392 0xeda42cc5c10052 0x378c14e827d20de) (w 0x2772557c3dd1d72 0x275475cc9d91c6e 0x1f7c3778b8b1fd3 0x168c417501f8b92)) (q (w 0x2ad442d9061908a 0x378c3258ff5203e 0x170472d82c12106 0x126435685bc956b) (w 0x3af477d86410e1a 0x2ad45f182f10c9e 0x2abc55886c31456 0x17041518859030a)))) (q (q (q (w 0x7240df83dd169a 0x42dc71f8029038a 0xa6477d40298d72 0x3b146f089d690b3) (w 0xe246f18859076e 0x2d34014838506fe 0x4292014d0b707ba 0x127c61943899102)) (q (w 0x1c3429985bd084e 0x4232557c2110e22 0x135c42240298052 0xf9c8418e949563) (w 0xa635f8028956b 0xa27fac29304f9 0x7347f140298d8a 0x2abe5578de2a03f))) (q (q (w 0x407e35f8029203d 0x20b277acef5117d 0x37aa837c8510aba 0x215c1c2837f080e) (w 0x407c720485787ba 0xa47f14deb8d7e 0x212467f884ca0e7 0x38fa67fc84f10a2)) (q (w 0x216415483850582 0x42961ee8b4d04c2 0x287450d867f0d99 0x133c3d950bb8cce) (w 0x88c28186690eda 0x11542fa8a0d1416 0x33fc01690bb0bca 0x2e2c5308b730a8e))))) (q (q (q (q (w 0x1d4c5908fb50eaa 0x2772016c125035a 0xb42ae8a210dde 0xe1471f82c10556) (w 0x42946a28ec50476 0x4940d687550ef6 0x378c3258b4d068a 0xb61ee82a3156a)) (q (w 0x423c016808f2021 0xa8c36188572096 0x275c7378deb203e 0x77c0f081d9216e) (w 0x21d2016d08d20e6 0x40e441c4223a12e 0x1ae435f802c88ab 0x140e57b8db4805b))) (q (q (w 0x25323b6c355076d 0x23c57648579ca2 0x231442789db113a 0xf641eb8eae956b) (w 0x1fbc21b89d499ff 0x132c6da4deb8a92 0x3ed67da8982a03f 0x21d214fc29f0cc1)) (q (w 0x13a81cc9c50aba 0x425e016907385ba 0x89415c82751431 0x8945aa50a5809e) (w 0x3eac01690a4a177 0x4ec46d5097a12e 0x9d477448db86ba 0x25342ab89509dd3)))) (q (q (q (w 0xb5c7748a18929b 0x3772852ca2b0812 0x286468cc2751a32 0x13c84b90a5080e) (w 0x425e3618fab005a 0x42964e1855d10e5 0x28641ec82750cc1 0x13c3618a2b1f56)) (q (w 0x3eaa84bd097005a 0x2e1474d8dd90ca6 0x13c5ae82e506fe 0x1b0c01690971812) (w 0x3adc85d8faa8ca7 0x425c016804f1d36 0x194e50c8653080a 0x273226ac4d50d39))) (q (q (w 0x194a50cc9ef0aae 0xb3442446538d7e 0x1b143294c099416 0x133e26784d48ca7) (w 0x27ba26ac08f15ad 0xb40274eb79f5a 0xb7485d402d8d8a 0x275c1ee8e6f1dd2)) (q (w 0x1afc329802d1456 0x194e78e8950805b 0x1c42737c6f11b99 0xf9c74a4ee99612) (w 0x1afc016908c9d2b 0x2260448722805b 0x28744e3855713d1 0x3eae2d189dc9e3b)))))) (q (q (q (w 0x226090811d0111 0x2b52016c6c30059 0x1bac4a741218c96 0xf8c8274ad58dd2) (w 0x1afc7f04fad8776 0x3f2e1c58fcaa12f 0x3eb67d6826f209d 0x2832827c02d212d)) (q (w 0x298c84bc9d50dde 0x13c35f908f06f6 0x159c72950c1a09e 0x394e1a290c10aae) (w 0xefc1dc82611b35 0xeec13c89d69b37 0x29e45f28e38a183 0x1e842cd8a611716))) (q (w 0xf041fe8c510f3e 0x425c16590c117cb 0x413c85b86bf009e 0xee418a904c9c73) (w 0x1afc02782cb17ca 0x7d2826c6bf212e 0x43061dd83b9062a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,1188999232510689289),(20,106115153797167),(22,16644579511),(34,84629271881429188815798289),(39,1425454),(42,7822338328240803946633),(51,454634856302932895936409607748017654521874),(62,16616688715103144019930474951534026758),(68,1012654900665982928595003252751),(86,1085463728873529489),(98,4178656753193337445729113929236614),(99,927837191354318991),(100,1062978719843991756),(107,45199106610914672441202857689368068102),(121,562165413741641321675455296180960576946210),(144,1058442681200500845),(148,2066283061724846432270),(162,7158160953350030549130),(166,968374535870169230),(175,626472622208523650349258932396),(176,139104932995265),(181,85765866643483),(183,711654509138894875),(189,8929151952371149299727),(206,121508115734677),(249,1026919682631073959),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(255,14905419600110310195234),(256,873791246241448070),(257,873793445264703622),(258,7158151948349799022735),(265,107214464712872),(271,11807055738833969094712),(272,10847144907794660253702),(273,128655343943704),(281,1035927981531660455),(282,1035937327380496551),(283,1035927981128999046),(284,1035927981531652230),(288,716156463526002742),(292,16616688727486171559200521059907477510),(305,2170465435547780508135207559380998),(306,1089973376486047912),(307,1896143544348737592),(308,10994736881380184383498),(317,76473450479738993033724076),(318,1053937981860438154),(325,1589832797848731696),(335,76171182140359338062487722),(347,788223404620783751),(382,8671005660219488985293),(383,1080969475564880016),(390,11289920815357093109778),(397,1585329197751697487),(398,1089971177462849682),(405,3579082725447916797974),(407,127243722429311588778786836),(415,9335169527061367455956),(425,1116998273120755879),(446,1859799),(451,932332544376094859),(452,76472970675220451356410024),(462,1116998273120780440),(464,1116994424628682904),(466,18438295717155610424459286),(482,37782510941183410327478320),(483,7084252354570109820987),(485,123617277192009961460531234),(487,14362239062),(490,2515266397298923014271456770277404),(508,279805581116697995178351648810),(513,1139544861982597307),(527,14794739153262386675778),(538,2028466291749552967052931537059858),(540,4464503924087350042638),(541,886463599420017561080559157320),(542,12027736546106405347334),(548,1040445877024571527),(549,963883583378350214),(550,1035941177416278150),(551,69521130771167260737863874),(554,12483428368),(560,2158003674857811199545077173846992892750257682380247670798),(562,132506990485703),(567,132506990485680),(575,12175328519691929477130),(577,8671005660219421343883),(578,113263389532298),(579,128656552321162),(610,4766935778193287541307972288839874),(615,122407908650548009959440401),(618,1771099123350428139537),(621,8892357580805304344770),(622,8412670175645416308881),(623,8412728724089973891266),(630,8412728724089973784721),(641,15680196381248863199246),(645,12470512453668838203410),(646,2515308503280075497716417898545186),(647,117661972979858),(648,133055135768722),(659,119311374639250),(661,136355885244596),(668,114363102478471),(672,193528609906780),(692,2434136767347830231678982132613144),(694,9187505488733838868674),(695,8412692696941886718105),(698,9187505488733100589209),(699,194068164870192),(707,1026942225639678146),(723,138553498763357),(724,123315045737123898500644930),(728,138548934877277),(733,9335079443521531822237),(735,138553297805468),(747,128657693171867),(748,194621209395299),(749,1089975025887764626),(750,9003105586046356021395),(751,931027632943218496799532130360),(752,16242262243),(753,15705358563),(769,8597119600884155211944),(770,128106460790951),(773,109413622153383),(777,1139544312226742453),(778,1349335297463611990350640413746811213680492578),(780,2271889873848535090615370251567138),(781,297137347494716228791800496162),(782,1121528814205984944),(783,1090003616613032137),(787,72846377841457033391915177),(788,111225344855148633803726895),(789,1080992019110232232),(790,1117020816129196200),(791,1117024664621359272),(806,307042076882487431396084695084),(809,133055940870240),(814,1080994218401956012),(815,9298244509316563935374),(816,9298240006267967209642),(836,1819518576525467666),(838,4169432588351825117201),(840,936862535436583047),(845,13872496542212319518776),(846,14942313105852063088706),(847,13724936101522781667380),(851,1121528814205984976),(855,9150688575525389566132),(856,1117027414004367540),(878,963870386016215063),(879,76473745654662473696542925),(892,15053101673180065120314),(894,4612231005115496538168),(906,14351864145614343323654),(907,8486466158039661658246),(908,14499438098204019736582),(909,14647012050793696149510),(910,14315123789751604543522),(911,2312442300355490579888528234397714),(912,14942159955973048975366),(913,15089733908562725388294),(914,15089887040847405711394),(915,3449143),(916,97020761645105967415173167),(917,235851754471504),(918,3547439),(921,3318025),(922,3350793),(923,3318029),(925,3481873),(926,3514641),(927,3547409),(928,3318037),(930,3449113),(931,3514649),(932,3547417),(933,1292558934397468686),(934,3416349),(935,3023135),(939,3514655),(940,1085496717980852429),(941,14499591230488700059682),(942,14647165183078376472610),(943,14794739135668052885538),(944,129206173704365),(945,3187043),(946,869297544769192109),(947,411078048925814595148352666896638757109794),(950,846779546699489450),(951,3186987),(954,262470491963684848499740205066),(955,2629935),(957,3481903),(959,34155991687194967395319822),(960,3186995),(963,3055923),(964,3187015),(965,2892087),(966,16624574910307145563291670),(969,3547447),(971,436899197472727065),(972,932341339932188702),(978,4169432579004432842800),(979,14647165200672710262850),(980,2515308503280075497729613917339700),(981,3318087),(982,1035908187906162790),(983,1089951383434608754),(984,73146911988722182323912850),(985,15052993570294320398402),(986,1080944184179867760),(987,8264843986837359870045),(989,2951834876848101343246),(991,8892389116998885998797),(992,3514703),(995,1139539913106481325),(996,9335151512112900833489),(998,596757225045801650684908077250),(1000,8892357580805304238225),(1001,3383643),(1002,3416411),(1004,1116972981198831736),(1008,76473561164708137047490754),(1009,1053922586415644778),(1011,2040035),(1012,4103505916690493054526937070523963172245274690),(1014,62476231120297846563851675032787419202),(1015,12618090910408166268950),(1016,31435871654542306642878486),(1019,9335151511563212128460),(1020,72542670417323005469589663),(1022,226503757856816),(1023,1859767),(1025,12618090910408166268998),(1026,106397794988027802357981198),(1027,130307833077937),(1030,72846488039968137544212536),(1031,14757953769650516557876),(1034,9334921798841869369497),(1036,8929066404872709161106),(1037,4316799350066922192914),(1038,11437373169657520209951),(1041,1090000867430719627),(1042,122408203798455938494070850),(1043,9335151511563211866289),(1044,100949254004974105169363023),(1045,1288072926217846801),(1049,5111781311226121239412233716981960),(1050,13577348635934461657136),(1055,1585333595798167632),(1067,9150548933144977547322),(1068,1067478468093370536),(1069,4169450602750334599185),(1080,134700644655253),(1088,1026919683100868776),(1089,4169432588351825379376),(1094,1085489020191482032),(1095,7600761188634916823101),(1106,1053937981860438171),(1107,9335174030106943537182),(1118,138550948593688),(1125,73449401725068866288173190),(1126,11806425149669825175577),(1128,819735405792378934),(1130,837749804301860922),(1132,864790096045736000),(1133,31240651167158655256664629150831812746),(1134,927821796849270862),(1136,963869287847886934),(1138,80273610948698),(1140,1008886590141939808),(1142,8633918497494601515146),(1144,1445717610041311280),(1146,4169450593402942357552),(1148,282270278373146871828672757766),(1150,4464634531228745654297),(1152,1135006073687965820),(1153,55011991501149145550733358),(1154,1612416774937829414),(1155,74055672631994578025996458),(1157,16242262202),(1158,2150183023526277184971203076702218),(1160,12214296630),(1161,9335061411529963667552),(1162,5132063721132041249219137427275970),(1163,12483739702),(1164,57128644878783260614418486),(1165,1139547609687875765),(1166,128655075008566),(1168,1360181098931675150),(1169,138550679658550),(1189,13825949774),(1190,8265105217604838694970),(1196,16913350842),(1198,16241868891),(1210,133056612008000),(1223,1950089428668399638),(1240,15705161806),(1259,1982698),(1273,1035926881885814886),(1283,7121285487298574753916),(1292,9298167937122211668057),(1295,138554573144176),(1297,71635164107590728847581198),(1299,13429788191944845393964),(1300,864786795631353905),(1301,16242229475),(1302,8929070911221921120426),(1303,113813011112078),(1304,116560246309013),(1305,11142049619144025038865),(1306,3383655),(1307,2941249),(1308,3383583),(1309,2629919),(1310,176473696845846),(1311,1612416766616059942),(1312,1616818657659502606),(1313,9150621011627119288416),(1314,9150621011629736509529),(1315,69518842983037269615321177),(1316,3088695),(1317,106394622792125097779667036),(1318,1288079525166702614),(1319,6420237140058287759494),(1320,103366643605651),(1321,1058459725644046478),(1322,36574286156398625823326246),(1323,3547457),(1324,194068164837424),(1325,197366699720752),(1326,157784281120816),(1327,103366643826715),(1328,3449209),(1329,36574175471422335386845231),(1330,1445722008624889912),(1331,4464634540573453647920),(1332,76473487400253687496032457),(1333,1585329197751697425),(1334,8264979067335235330075),(1335,3383599),(1336,3088671),(1337,207264452149336),(1338,36574175471427284195803161),(1339,4464634536726706651192),(1340,13872496542763753201752),(1341,29319808829440772280672285),(1342,34155733486838173420216342),(1343,34155733468823774910734358),(1344,16644522104),(1345,12483543070),(1346,1026940026280878283),(1347,193528073035868),(1348,3579064711049407315990),(1349,4612122915974116933661),(1350,16107651184),(1351,15436562534),(1352,8855473062466563088465),(1353,8855148803293056737310),(1354,3427974836415235819003942357270562),(1355,4464634531777360625712),(1356,3481959),(1357,15839617219),(1358,1080959577744744497),(1359,68916778559838786648817806),(1360,3023183),(1361,463044587274578749402435633206),(1362,3547423),(1363,238046348001294),(1364,1058448728514674830),(1365,2515288693821595256373964144181282),(1366,11142297321521979711530),(1367,5132063721132262646179568545136796),(1368,648580475258617937),(1369,1441214007528063023),(1370,86447125038232174110588975),(1371,2482463),(1372,10551947485560669921311),(1373,15033909344),(1374,1585329197751664657),(1375,1917114),(1376,1116992773347090489),(1377,12987471685631076999248),(1378,124523824041332732282282032),(1379,8965991420966902775942),(1380,932354531118497878),(1381,1013423728900579470),(1382,11437526296992653131814),(1383,3023207),(1384,1085491219147604103),(1385,36574175493949131160223792),(1386,1523837),(1387,1771099123350428139534),(1388,1288059732078305294),(1389,139104596893867),(1390,1139543212648366288),(1391,1445681871819423758),(1392,1771099121151404851214),(1393,1139543212648317130),(1394,176473696813070),(1395,2398346971950243561486),(1396,10551947485560401289245),(1397,963850593868234838),(1398,1288079523287638030),(1399,3514721),(1400,2892097),(1401,176478126571600),(1402,3579082725450198777904),(1403,3481935),(1404,24181431311148993462222862),(1405,3579078221848289452046),(1406,29319845686869334409003022),(1407,29319845736436971480891418),(1408,2064570),(1409,707150362641645626),(1410,1134987379708313724),(1411,76472970819354333076381890),(1412,9335079445721964413122),(1413,716150961873731630),(1414,5866722219609308217422),(1415,11437814539463432650783),(1416,113812541137055),(1417,3383607),(1418,4464634531777360658488),(1419,11843201539279130247199),(1420,2398324453952576495638),(1421,2810167),(1422,1292563883072208918),(1423,16980418780),(1424,3449175),(1425,2810143),(1426,3247018808625449877526),(1427,3383639),(1428,3088727),(1429,1697905443869343766),(1430,10588822942266880737311),(1431,2398346975798534291481),(1432,1292563332980850710),(1433,7896026205551691227270),(1434,1400667868462891030),(1435,1139544862318485692),(1436,9150548936445525671993),(1437,9150593984536427307062),(1438,1589819052812550214),(1439,29319845722928921377816598),(1440,9150593972441799458873),(1441,64684652643872754857623598),(1442,9335174003719671251113),(1443,932341891634380959),(1444,14315123807345938333762),(1445,1139516821147631770),(1446,16980418748),(1447,2892079),(1448,1589797059895279630),(1449,842260551895662682),(1450,1058448728581857446),(1451,842269348257251467),(1452,1062978718233223343),(1453,932341340804694166),(1454,1085473625686343855),(1455,1094504467595583658),(1456,2398346971951317434382),(1457,3383631),(1458,1508772402132869200),(1459,68010231755555856700014646),(1460,8486322025257252348046),(1461,62871780463815627174445190),(1462,1089957977081405470),(1463,2941271),(1464,1035945575462789254),(1465,3247018808625449869326),(1466,1139540462862180509),(1467,1040432130981970062),(1468,1134992872366907451),(1469,13208413754460270542886),(1470,2398328957551734079502),(1471,932325396946477102),(1472,1117027414004408500),(1473,842269899086766219),(1474,9150670557827942449320),(1475,869297544702107818),(1476,72543814295617704243101838),(1477,3481969),(1478,626471110755867013863351468170),(1479,12214755382),(1480,1080987070167130256),(1481,1441187618644942865),(1482,34156139369243293977493518),(1483,7084382987553988771984),(1484,1035877396009836583),(1485,1035927975893524519),(1486,103366643761203),(1487,103366642786347),(1488,113812742193233),(1489,7651246166),(1490,127007955238998),(1491,102816753819802),(1492,16624574905800796888285198),(1493,2028448957264014187361744988487686),(1494,2028404384168011861222355525255174),(1495,6899798441129872670736),(1496,13872496542762679066649),(1497,85221748457502),(1498,8053899350),(1499,136905438937174),(1500,16711041110),(1501,136355750281302),(1502,8053997654),(1503,7651115062),(1504,2398346971951317467150),(1505,4464580488031405129753),(1506,626472622171585122908373622984),(1507,1116998270905163831),(1508,113808983597127),(1509,76473450479740094625972418),(1510,13872496542762075086873),(1511,13208332681418425950255),(1512,1053956675907190982),(1513,139104060145781),(1514,129207784136843),(1515,129207784259693),(1516,129207784038539),(1517,36572404372303933834919974),(1518,11806461178466844139537),(1519,111225640025575111036100625),(1520,13872496541113814548536),(1521,1139543212648317098),(1522,42040669041728700108225340842529128495),(1523,1103505068840812700),(1524,1058448728581857422),(1525,36574175493948579860906031),(1526,1139539913106366621),(1527,1139544862318485724),(1528,7084261359569871495198),(1529,819708464468508697),(1530,16241836086),(1531,1288114711418036255),(1532,76473524289237686672859340),(1533,34154552728568326877552662),(1534,2398346976349900914710),(1535,139102986346675),(1536,103915594293390),(1537,96218677321870),(1538,846779546229530781),(1539,7084346957107501006992),(1540,8855473062466562695215),(1541,1085481323139809415),(1542,1292595222710714416),(1543,139102986403949),(1544,1085497268072218825),(1545,1080977169931051089),(1546,1855617744771940408),(1547,1013416029633888280),(1548,1085491220020134095),(1549,15680241428789941633041),(1550,1139544860908855483),(1551,626472923923348104061451206813),(1552,7416487435123968778406),(1553,1053937981860438159),(1554,1080969473349263407),(1555,1288077325875011610),(1556,711652309847171095),(1557,1040445877025054862),(1558,3449191),(1559,936862535503962271),(1560,8855301946026721869968),(1561,74962293209726508034818248),(1562,9039931536143424225474),(1563,8412728726839155589314),(1564,9187505493132019597506),(1565,8412710712440109154446),(1566,1540340479873966102),(1567,13872496542762007986201),(1568,102815746965555),(1569,1693488158186733624),(1570,1058442130840731787),(1571,1085491219147604166),(1572,8892357587952331268290),(1573,1094477526070542490),(1574,139104060383445),(1575,9039899997201130422428),(1576,3579082729848245289008),(1577,1058448728716075162),(1578,1661890391416995919),(1579,1058448728715903115),(1580,13208413754460270772294),(1581,1585320401323089945),(1582,170978420654128),(1583,72846488431799447537066040),(1584,6715263390866586460175),(1585,6715398548333900587023),(1586,4464580488581832212536),(1587,15704965174),(1588,3247018815222519644182),(1589,18112759891526742782501742838389424141),(1590,3579082729845963309078),(1591,1288077324264357913),(1592,2066283061724846407694),(1593,1441220604597829661),(1594,1085497268072095913),(1595,1508759207657799760),(1596,1121528813870252208),(1597,3579064714900986707990),(1598,1139544861982859477),(1599,8412728726838417309849),(1600,931027632500442595834974445593),(1601,134702725243050),(1602,1288115259294605334),(1603,114363102093451),(1604,1139544312227045589),(1605,4169319985712931749905),(1606,138554170064950),(1607,10551947485558790660121),(1608,1139543212648243401),(1609,1589814654229102662),(1610,3579064711052628934726),(1611,1544765462205054998),(1612,9335169527061703000269),(1613,1396214294534086678),(1614,1292563883072307222),(1615,2066283061724846440470),(1616,1139540462862344379),(1617,3247018815222519644185),(1618,4464548965583463874585),(1619,9335137998013738647697),(1620,1445681871819456526),(1621,8670902062582504743057),(1622,111225640025577860218232911),(1623,3247018808627060531226),(1624,1585333595798102089),(1625,626470506330048875623198916802),(1626,69521130771167260804972683),(1627,579425459516329135913662218434),(1628,1139544860908806301),(1629,1002758937318736161087940681743),(1630,102816485294234),(1631,65289853400927223210492040),(1632,132506990280809),(1633,106115489013809),(1634,235859270705244),(1635,819754099772031030),(1636,1288077325875011598),(1637,12618009843415447429145),(1638,911200341774156197037389709401),(1639,3514711),(1640,7158129430352400441490),(1641,1020159315771765876592269074488),(1642,557137701925101506208675774598),(1643,103674724075314193145274424),(1644,26296534923594534450774047),(1645,1085496718383251629),(1646,1139543212648267957),(1647,1062978719844114637),(1648,176478126538832),(1649,36574175471427284195794969),(1650,1139540463198052540),(1651,4464634540573453680696),(1652,846779546028187787),(1653,9335169527061367455961),(1654,1103485275349622938),(1655,1058449279075721355),(1656,931043344219167655751412547668),(1657,133051108384792),(1658,136355885252787),(1659,846853145309220565352855535686),(1660,1585329197751664719),(1661,299610809352784943350660063249),(1662,36573585126071831024336951),(1663,9150454359204419666040),(1664,7627032798534148582955071864234054),(1665,1504313881341321230),(1666,12618099930801560543254),(1667,1441220608087564344),(1668,76473192009122789901680778),(1669,1139516821147566234),(1670,1103515515208163498),(1671,1585335794821431325),(1672,1085497266528657577),(1673,74962293209726508034818217),(1674,123616354638624696635285538),(1675,1139540462862295197),(1676,76171182131326297667141807),(1677,1058449279075868826),(1678,1058449279075852442),(1679,1058452027854921882),(1680,132506721845329),(1681,1085463729074946190),(1682,139104597278893),(1683,1288059732078313497),(1684,1139544862318100653),(1685,8855504605810728960144),(1686,8486479672687237652682),(1687,71335294353922738880110792),(1688,129205704016046),(1689,8707921672962181816519),(1690,1139544861915488429),(1691,569517707961641409315949715604),(1692,13023910282176974159889),(1693,4169450602750603296816),(1694,932356186829086859),(1695,76473708761182573084483798),(1696,1008927826257715356),(1697,112736502093620529255030818),(1698,1139516821147631786),(1699,8486322025257252274310),(1700,114363102478351),(1701,1058460275534053515),(1702,9298244509318241714379),(1703,1058460275534569670),(1704,1094477525197996179),(1705,896312544523829383),(1706,1139544860908757149),(1707,936862535235526815),(1708,5030641767175432444328564204421298),(1709,8634008583232654786698),(1710,1094478076094881962),(1711,6899902026121131114550),(1712,1058470171071824010),(1713,1094478076094660755),(1714,932341891634348177),(1715,1139531664621707437),(1716,1049465169229701254),(1717,1040428282691272873),(1718,7121294495598012334134),(1719,103366643761299),(1720,1085497266528559277),(1721,968388282986668167),(1722,1360178899908419598),(1723,1103514961828012178),(1724,9335169526511208620205),(1725,1950085030084952078),(1726,873796744135131270),(1727,8634008580482332352650),(1728,16616688737389691836617105506075492358),(1729,8929066404873044705419),(1730,4624869764775942602002249773301894),(1731,968361341193633882),(1732,67707557569739948162424879),(1733,9335151502765642449052),(1734,6288294749438710112992674367979542),(1735,11031603344631304355874),(1736,34154552728566677006131222),(1737,72543814313632103021019278),(1738,1445681871819456550),(1739,1085473625619234989),(1740,1445686270402904102),(1741,56523849801464234482458638),(1742,963870386017198219),(1743,8486511180284925698087),(1744,1049453076279795854),(1745,716156463526002778),(1746,1040445877024710791),(1747,1121528814205788361),(1748,129207784546474),(1749,927828394320977935),(1750,16913006656),(1751,16913268832),(1752,13825450062),(1753,16913121358),(1754,12322888959833724805134),(1755,13577312602188029493265),(1756,16913399920),(1757,31133086873890274500878350),(1758,12617969311018801094687),(1759,31132238179530654429159446),(1760,16912924726),(1761,16913317990),(1762,3209985700644520189966),(1763,16912728094),(1764,12322934001327489499150),(1765,7600923336362504347663),(1766,1089970077414260850),(1767,1139516821147066461),(1768,8412584591307564245127),(1769,73147133340642768407642226),(1770,564559297937638673671957897362),(1771,837768498281513018),(1772,8412526042313250930856),(1773,846779545692659851),(1774,7158183480145401471146),(1775,837701418608730139),(1776,9335169527061300076717),(1777,9335169527061367193780),(1778,58035339234529919429312576),(1779,842260551761551502),(1780,4464634536726975152184),(1781,103371643597287042329468950),(1782,8486466149785069477952),(1783,1094480267869478976),(1784,8670996648620509708426),(1785,102816753819818),(1786,101716571013289),(1787,1860043827621675046),(1788,76473487157030168680571050),(1789,121510397894802),(1790,76473708765660331235451051),(1791,1139539913509134509),(1792,1139539913509036205),(1793,842269349196808334),(1794,1139547611231781052),(1795,9150670557278186635437),(1796,1116976276981891161),(1797,72846340947976033335263408),(1798,36574175471427282584936465),(1799,1008908581582118970),(1800,13023838208638473871374),(1801,1139543212648366256),(1802,788217355763310608),(1803,788217356300238983),(1804,846779545692659855),(1805,73146948904731627220058258),(1806,7600878270131204579382),(1807,9335151511563211866284),(1808,626471413208682846405227020459),(1809,1139513522210095274),(1810,8670987641421523443850),(1811,1058470170803527855),(1812,5030641769895663112414069523923122),(1813,9003105606939358675099),(1814,36574175493945280184918033),(1815,96768768532615),(1816,8892141388779454971934),(1817,76473265980763713637466300),(1818,1085497268139139241),(1819,13577348635934797389872),(1820,337598327083713506618209789961994079314008),(1821,139104060121269),(1822,134705611301043),(1823,1139516821147680944),(1824,16241639454),(1825,15704768542),(1826,1139514620849135674),(1827,1139547610761617589),(1828,128653329915932),(1829,72846193360509896266252482),(1830,97025631923314147166126128),(1831,869297544030929050),(1832,9150422813659485626426),(1833,614087779472468498411374387297),(1834,9150404799260976144438),(1835,74959009283906837427200087),(1836,1117015863091470423),(1837,1117015867252736089),(1838,1914087023150120998),(1839,8929233021562488823895),(1840,4169432588351825109009),(1841,8892344068353730928655),(1842,127004197142558),(1843,128104850071694),(1844,1053956125748215946),(1845,6862891406993494630427),(1846,238046347968526),(1847,1089970077414260795),(1848,31133418919791602235465750),(1849,52896666536813259746492494),(1850,1103511113872875695),(1851,111230510447942460804562992),(1852,111230510303786039700488240),(1853,8892199938323725557814),(1854,1139539913106628796),(1855,8855364996965891448886),(1856,129758144315435),(1857,7600878300365559554063),(1858,100949106403997718168330257),(1859,15235178663),(1860,74960522101592658407694488),(1861,9335169527061702738093),(1862,74960522106096258035064984),(1863,7121262955002826727478),(1864,9298086833846011830353),(1865,1860114746121437222),(1866,1139516820879220912),(1867,108202698242195238399959087),(1868,114912791191690),(1869,16175112368),(1870,9298194954321929101383),(1871,579425459516324627911827079302),(1872,4746653364357731243776642494054534),(1873,69521130766643865874161798),(1874,7158129430351393734795),(1875,1085481323139948679),(1876,8265069165717538734161),(1877,9150675058121249792105),(1878,8412584591307564245134),(1879,1116991675178483832),(1880,711654513434615946),(1881,8892272009660182266008),(1882,7600770212331275804806),(1883,138554170409056),(1884,111230326070529735120338992),(1885,69520023853914703256576147),(1886,9335137998014611202235),(1887,8929070894726830407771),(1888,7158183480145401471149),(1889,124806650757288),(1890,8412557571359201657000),(1891,8929151952371149840465),(1892,1121530462130864233),(1893,7490224873471770607772),(1894,9150548930945954291766),(1895,13872496542763753201720),(1896,8670843516337842946223),(1897,3166841946425577600608726120151796729356886022),(1898,123615100178952994481725446),(1899,6789226075724801294471),(1900,14362820694),(1901,8929246549407895470222),(1902,8670811983992216232071),(1903,129758144053323),(1904,68915893003520062491336849),(1905,12618036865013211848726),(1906,846779546565165203),(1907,8670987630975357599883),(1908,76473265980772509730488508),(1909,9298240006267967250602),(1910,8855148803289835233310),(1911,138554169868318),(1912,68915708536077676061229224),(1913,8671010152272834715817),(1914,8486430102296889712670),(1915,1139513522210095258),(1916,1089999764765114536),(1917,1026919682631098536),(1918,792729753094529159),(1919,8486430115490425069607),(1920,31131869213123432016953358),(1921,9150620988537844391975),(1922,1094476967924981783),(1923,12322780866295170981919),(1924,100949106358957323512569887),(1925,11437373169657520111647),(1926,10588822941716789379103),(1927,36574175471422335386771481),(1928,1360181098931675174),(1929,1441214007528095791),(1930,3210026233041032364057),(1931,1139531666568159420),(1932,2914801762269296582678),(1933,1288072927291629590),(1934,9150666047630171045977),(1935,2398328957001978265617),(1936,8855301948225745174700),(1937,227051231723542),(1938,792729753027199111),(1939,1288055334031802385),(1940,7895918079570966880271),(1941,138554707198038),(1942,963876433800380432),(1943,64684652508729581664346159),(1944,1013427573634023448),(1945,747805852612901954708832616486),(1946,14362320982),(1947,1040445877024596103),(1948,123617129618052973334986786),(1949,69823362077430136337154134),(1950,963876432860856348),(1951,932341891634380939),(1952,963876433800380444),(1953,963856642188509270),(1954,8744815151213861757070),(1955,8892294512816187367510),(1956,1139539912234213546),(1957,1085496716705767594),(1958,129204025663587),(1959,1396207697397170198),(1960,963876433397809238),(1961,96768768655375),(1962,1292595221972615247),(1963,8966081495708430155833),(1964,11437733493362508881970),(1965,117570471175457090184601610),(1966,1085473625216540847),(1967,9335137998015349260457),(1968,7674777879852872949902),(1969,1049465169229701263),(1970,1860019085119840278),(1971,13577312604388260708369),(1972,133605025054806),(1973,1139547611231649980),(1974,36574175471427284128694297),(1975,136903559888982),(1976,8301998709598199341071),(1977,117581244339748101828427814),(1978,626472924550663518751311913154),(1979,122406174417886809864421391),(1980,1139544311153205436),(1981,1139543212648169648),(1982,91580595456840136128995375),(1983,7896026205551489368087),(1984,1085495068646301872),(1985,1292559484488859662),(1986,12483747926),(1987,97025631923314147165863953),(1988,64684283546847403920375894),(1989,931043344219167655751412285492),(1990,5030634340139770394386162236645518),(1991,138555109081195),(1992,138555110015096),(1993,2064618),(1994,1441218405574606903),(1995,9150404801458388541468),(1996,16913465464),(1997,1982589),(1998,2064626),(1999,1135043453593067613),(2000,136355146342520),(2001,3209985700643714883610),(2002,9298276008673284546680),(2003,1734183115005848895502),(2004,138555110080632),(2005,1116958684795871261),(2006,76472970648196653763477643),(2007,932341891634348167),(2008,1771099121151404851217),(2009,176473696845838),(2010,188030850195478),(2011,129205167022126),(2012,26296165934664916056399886),(2013,7158129427602614665262),(2014,1441187618644893713),(2015,1441187618577784849),(2016,3209985700644520189978),(2017,26296165934664916056399889),(2018,932341341543014539),(2019,2398346971400487747601),(2020,108202661326189092844003375),(2021,65288746528713412862705809),(2022,842268248410013742),(2023,932341341542989959),(2024,767579348133044891700750114838),(2025,3579078226246335963158),(2026,3210026235790281293849),(2027,842269349196734606),(2028,138554169819160),(2029,450657932477955240280648253454),(2030,16912678936),(2031,10551929466763308425241),(2032,16241918016),(2033,16242180192),(2034,68915413320611903885770907),(2035,16242262107),(2036,111230326070596805665177648),(2037,1089951383434608731),(2038,133055269003350),(2039,16617053857906804222961999335368351754),(2040,136126905203972540194504757103782497804303),(2041,8194885798074592952549515871928349),(2042,1053939631262097546),(2043,596758433196515690610768224312),(2044,289712426013869455805281026054),(2045,15704752156),(2046,9039899958162292932664),(2047,128654941454504),(2048,15705309280),(2049,9335137998013738590353),(2050,16242262211),(2051,133057014005867),(2052,16242311280),(2053,16242032718),(2054,15705047104),(2055,2914878330610391531537),(2056,16241524752),(2057,9150404794861318774800),(2058,13023946287331674546193),(2059,96723215973965195295293487),(2060,133053121650742),(2061,131957099749488),(2062,34156139337732942140547119),(2063,100949475365900790123339790),(2064,1134986277444886544),(2065,8265136755452319170704),(2066,711654513434574991),(2067,34155733486838174628380719),(2068,8412557569709464420506),(2069,2515266397298923036788905084207132),(2070,130881457393760044109258766),(2071,16108044400),(2072,123314123386407213708361757),(2073,133056612188246),(2074,16912613392),(2075,15704653840),(2076,8634040080387332194393),(2077,4316911943906366947368),(2078,12886425664),(2079,106691504047167206748184593),(2080,206716307021912),(2081,963870381855465495),(2082,26296534905579585715617823),(2083,8928926755895965884507),(2084,86871888846983),(2085,16242098262),(2086,23112559480554353492543191926500060760984326438977),(2087,16644497472),(2088,1103507265045233832),(2089,6863008500583537827867),(2090,113643491624268673533354039),(2091,13208332681419566997542),(2092,34155733486838174628413488),(2093,1116942189973676087),(2094,9150512902143969075257),(2095,74960116241692341310070841),(2096,702640713217318928),(2097,626468692683038006252437831874),(2098,93698687838172068329078806),(2099,7084252339178893434944),(2100,138551351525440),(2101,1026919682966642856),(2102,1049464069583937707),(2103,9150269686874108518416),(2104,133056612270176),(2105,106114751733806),(2106,1139535513248047272),(2107,136355146842232),(2108,128655343992862),(2109,16644915320),(2110,15705358438),(2111,8929043849485605920791),(2112,128655344189494),(2113,1080963428250927248),(2114,9335137974922652352681),(2115,138553498271835),(2116,1139543209829400749),(2117,12483493912),(2118,1982650),(2119,16241590296),(2120,98967590600794),(2121,15704719384),(2122,16913031354),(2123,16242229350),(2124,8855473044873370263623),(2125,9150512885652569923662),(2126,12987588777571517210712),(2127,13577312604387119849489),(2128,102266662387880),(2129,9150422813660022513722),(2130,8486466127797655748697),(2131,1288055334031769617),(2132,8744265651028440252433),(2133,9298122867041077305433),(2134,86446092020557445413068826),(2135,927820694115704847),(2136,7083986621301373788185),(2137,1523895),(2138,31133086873890275574669337),(2139,2064567),(2140,71032730677460326423969948),(2141,8670811988390934077609),(2142,8929151952371149709393),(2143,1499222),(2144,58639839069354975732777094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576215,get4 s2576215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x413c85b8e392099 0x1dc32489d69c73 0x413635f80751456 0x3fac5a950c39c72) (w 0x192c7be4feb8306 0x82410a8de3054e 0x3b9475d88db04c2 0x236e1658187062a)) (q (w 0x236c0bf8ebf1605 0xe8c0278a6306be 0x3fac84b8be50d7e 0x430c02782cb0d7e) (w 0x394c82790b71c72 0x50e0a18f8891b7 0x236e46d8557217d 0x236e46d86bf2011))) (q (q (w 0x2aca5f2cd9507f9 0x2946a54d9594ae 0x12f426b84551c73 0x155c7c24e53957e) (w 0x235437b88e49d77 0x236e46d90b291ab 0x256c37886bf1435 0x22442d1831a9efb)) (q (w 0x17bc7d64f859376 0x9cc7738643044a 0xc5c51589d71f13 0x252a7d6c273077e) (w 0x482729c4c71ca6 0x2e2c33586650582 0x184472985cd0fbe 0x3eb475d8abf151e)))) (q (q (q (w 0x48682688db216e 0x394e13a8315077d 0x239437786bf0f5d 0x33ce67988749d77) (w 0x394c7d6c6bf13ad 0x48446d8ebb2166 0x413e833896a9fd7 0x541128df506b9)) (q (w 0x190c1f083e30bde 0x28ac4eb82751ade 0x3fe07f81050d7e 0x42ca112c5d514a9) (w 0x4847f58ebb01fe 0x4302090c8db216e 0x3e2480d4a5587ca 0xefc18b8a2b1436))) (q (q (w 0x401a75dcf7d04e6 0x1ed47298a130d7e 0x236c85b8ebb1efa 0x3fc3da4a138242) (w 0x42dc5098f7d209a 0x288207fc12111b6 0x3fc4ee86ef0d7e 0x60c0c287d881ff)) (q (w 0x284e21b89b491b7 0x213c75dc1cf10f1 0x15245098a0c9efb 0xde47de47ef8fde) (w 0x2f165e284309427 0x109c216849b1865 0xd725e8cbd10966 0x4ec1c58e1304aa))))) (q (q (q (q (w 0x3294628908f0582 0x22746e685a31f13 0x295418a83c107c2 0x9e40fa85572182) (w 0x267c6f08be3177e 0x25747ce89d712f2 0x1afc37783451456 0x3e724aec0ff005a)) (q (w 0x423418a89d71f12 0xdec09d908e94ab 0x14ac29b8b150212 0x166c5f7833f0d32) (w 0x26ec848855714aa 0x1b1418a83c107c2 0x193c13c88e52182 0x3e744eb8be31bc2))) (q (q (w 0x26244b58a2b211a 0x2f8c14a827a8213 0x257435f81088277 0x58a084c0ff005a) (w 0x259a235c46708d6 0x136c259452b9bda 0x28e40438aec92bb 0x190420b81f494ab)) (q (w 0x37b63278be317aa 0x193c5f183b3155d 0x28ac6f6817f1456 0x42407f85c113ae) (w 0x1c5a084d08d1f3a 0x1212557c07700de 0x1afc08444b18962 0x37b62748e388213)))) (q (q (q (w 0x1f82607cc0f1c6d 0x174a7c4c4270caa 0x105c2594fbd9612 0x17b46a64feb882a) (w 0x9d417b48339066 0x17b42f786749a9b 0x2acc1658ade8bdb 0x352e05a8d4aa00f)) (q (w 0x1e9280dc2cb0ccd 0xd7c764504d85aa 0x419e24d8cea9d93 0x21fa2b8c5711229) (w 0x30a47bf509783ae 0x13645fc84de9853 0x192c5f544d989ca 0x42ce1758efa9eff))) (q (q (w 0x219a85bc7091d95 0x36740dc50bf8aba 0x96c1498d4ca187 0x353633c86430cea) (w 0x28b2862c2731a8d 0x266c21850c78d66 0x2ec0dc499b93f6 0x3bac5f450c98296)) (q (w 0x193c06450cb84ea 0x433e5e38926a19b 0x372c4b98f01124d 0x24442950d1915a) (w 0x43560488ad8a1a7 0x172a86bc14b1af9 0x384626480931c22 0xbce17982ed2121)))))) (q (q (q (q (q (w 0x12643b0849f1119 0x29f60918a7c911b 0x276200cc0930031 0x6a286cc9ab098e) (w 0x193c23750db963a 0x35062138d40a1bb 0x437e45984c71185 0x1f6c4c7cf65131d)) (q (w 0x1bcc4fb4f658fca 0x438656083fe93ef 0x349a447c88f1371 0x5b456b50e382da) (w 0x439e10d8b60a1cb 0x43a6424821b106d 0x43ae189826b1101 0xee2465cce91195))) (q (q (w 0x7e2875c3bb21d6 0x7d41db50ed82fe 0x33a44658ac702fe 0x33a60c090ec9197) (w 0xe7a876c1231e35 0x9cc0fa50ef83a2 0xb041e08ddca1e3 0x12645ac50f387f6)) (q (w 0xc6c4b344a38946 0x3c461608f10a1eb 0x43de505821b1279 0x48c58c50f98596) (w 0x27de4fb89d2a1f7 0x3c6a87ec6f31411 0x18cc71b4b1d963a 0x43fe3a2879e8c67)))) (q (q (q (w 0xffa880c1231639 0x86c88050f3a1e6 0x440e7048a76a203 0x3a22882c2611a15) (w 0x3a261ee8e1f104e 0x2052883c3711639 0xf745ae82e51d82 0x42ce17890b296bb)) (q (w 0x2d343278e331865 0xc4c16e8880a213 0x2d3413a8d451bba 0x28ec789510b87ba) (w 0x7dc01a82bea21b 0x30e2887c31506ae 0x332446246df8dbe 0x444e6678548a223))) (q (q (w 0x1b7636e8c291151 0x30a620d85eb1891 0x152a5d4c21b1751 0x37144594b239646) (w 0x24e288ac9a9125a 0x445e4e188bf1b8a 0x376288cc037046d 0xaea6ecc395071e)) (q (w 0x24c27b1c2b91ec6 0x2934735511b8252 0x3c044e14a4d8352 0x210a735c8b5125e) (w 0x3f948144f019e52 0x40a604881ac9e53 0x186a88ec2752171 0x186e3358669051e))))) (q (q (q (q (w 0x15862b085650f65 0x193288fc1bd1139 0x78442751218b3a 0x29605284b8a247) (w 0x20042e584930cd1 0x12aa249c4cd0fb6 0x167c2e55125813a 0x135c06a5127897e)) (q (w 0x44ae72683fea253 0x23c7c1cf830359 0x1d9e1e68766a25b 0x148e29180e91755) (w 0x43fe55990ff02b1 0x174146801f0491 0x34c06a81ab01de 0x176194808f035a))) (q (q (w 0x1a4015823f1b01 0x6ac15582a901de 0xca4552872d035a 0xac03487228493) (w 0x6ac15582a901de 0x27451c8a6f1e36 0x1a63538a2a8057 0x2e4a146c65b1ae1)) (q (w 0x70c72f4d7199c2 0xffc12483fc9b03 0x3a40d4424994ae 0x2832074c11d02b2) (w 0x4e43d7411d8d6a 0xe346e6512f827a 0x11dc74043938726 0xb340bd84a90552)))) (q (q (q (w 0x315a740c9b5109e 0xdac49f4c57830a 0x3a960078ea4a263 0x3aaa899c123177d) (w 0x13344da87ed1e6e 0x213c25e84c709a2 0x29843ed8abd0b9a 0x28844ce87531472)) (q (w 0x14c465c908c9e6f 0x193c7ce51359f3a 0x44de325885b1436 0xb2489b87111f39) (w 0x6f413a884f123e 0x5f40e083bb13d6 0x300a89bc1bf12f2 0x44ee027913984ea))) (q (q (w 0x153c89b83e51f39 0x131c670513793ae 0x44de89b908c99c3 0x44f61dd863d0e21) (w 0x1f54280859d0b31 0x6ac3d787511e6e 0x15d489e816502fe 0x12e443c8a1b010e)) (q (w 0x275c24287971796 0x2a1423b854f13b6 0x231484683e50df6 0x44d42188467226e) (w 0x275c73e899f13fe 0x27ac4e4908d07ca 0x1b7c51047d59f3a 0x12a47638a1b1902))))))) (q (q (q (q (q (q (w 0x28e45308af70f36 0x24481487530eaa 0x153c4cf89ff136a 0x275a36fc125109e) (w 0x87c61f4f378902 0x1d4c51c8a610f36 0x16544ed421f86f6 0x87c66b8c6f0a8e)) (q (w 0x3cdc61c8a2106f6 0x25e443c81250dbe 0x3e740eb81d903a6 0x153c4cf89c90faa) (w 0x2a1423b9137118a 0x419a36fd13513fe 0x267c4ff8c370ae6 0x21c25c84848fab))) (q (q (w 0x10c42338a85035a 0x2a164cf89ff0936 0x28e4530879b0bbd 0x1e6c66945df8ea6) (w 0x177c8998a849873 0x44dc462854f06f6 0x21e489a8a210a76 0x27fc675849b0ade)) (q (w 0x148a2efc6df133e 0x5640ad801d00c6 0x2a943a48ad90352 0x29dc6f48821091a) (w 0x1a641b881230da2 0xfac016870f127e 0x114443c85df12f2 0x33ac24d84310ade)))) (q (q (q (w 0x27f44cf89ff1442 0x44d42a788f7133a 0x1f544f59137118a 0xf94846456f8dbe) (w 0x15bc2b6849b0e22 0x3e7436f899f13fe 0xcdc36c8b808adf 0xff22efc70f0772)) (q (w 0x1e6c15583ff2056 0x2b5c3aa8a390ef6 0x1b7e165809d0356 0xedc35a8cf50e1d) (w 0x13c71282751456 0x286c29c89b50dbe 0x27fc2188bcb08da 0x1bec47b89fd133e))) (q (q (w 0x275c2ef81650746 0x177c0bf87af1cfa 0x23147ce83e513ae 0x44d42b7818b226e) (w 0x75413a90828adf 0x1ac419d8c830812 0x25e475e870f0db2 0x44d41f289d70ade)) (q (w 0xeea2b7d08d1f3a 0x6047ce83e504f2 0x15be2b789d7211a 0x159c3eac1c310f1) (w 0x1f561bd87d4950b 0x2bbc2e485a313b5 0x21e41bd8ab30f46 0x334e0de81c3113a))))) (q (q (q (q (w 0x247a79bc8110d3d 0x28845428a2119a6 0x5f436f88c499a7 0x59447b89fd0316) (w 0x165c4ed502b8746 0x2854322826115ae 0x18d632584770c6a 0x18dc2cb83ad0df1)) (q (w 0x2a9401582a90356 0x19a440588010e5a 0x12a447b899d0c6a 0x27fc2b985708c6b) (w 0xc322b5c56b133e 0x3b42b8c69f0f0e 0x3f542a390ff064a 0x1bdc361893f0256))) (q (q (w 0x298c58a8cd7141a 0x288443c83c106f6 0x15ec2be870f1392 0x144c37d854f186e) (w 0x10ac5e58a1b0a62 0x14bc4ed899f13fe 0x31442b790468ae7 0xb2c38783c10a9e)) (q (w 0x15ee4ed85310a5e 0x1fda31bc1cb1189 0x198c2bd89eb0ae6 0x15ce298852f0856) (w 0x15cc50d8bef13ad 0x3c4a2b9c52f0a62 0x2bdc740457b87a2 0x192c76f46f98ef6)))) (q (q (q (w 0x1fde2a889c88f0f 0x12c250ac5671779 0x190462f8c37892e 0x2ef45e389d70c9e) (w 0x54c35b8bbf06fa 0x213a740c9c912f2 0x172455e85a3223e 0x24fc46687a315de)) (q (w 0xb2c8468d9b062a 0x3c4ed8e811436 0x51c0dc808712f2 0x28aa50aca151392) (w 0x3246e68e819ebe 0x38cc27483e107c6 0x193c7bd90dd09de 0xb24165884f1436))) (q (q (w 0x3e744cf89ff0582 0x227276fd08d13ae 0x38cc2d1904787ca 0x27fc25e84f50b96) (w 0x159c2e444f5933e 0x155c35a8a20a0cf 0x16f288fc6c11392 0x1c343e386a90342)) (q (w 0x27220d0c65707c6 0x378289ac5570d82 0x191424e85c10342 0x3e7432b908d04e2) (w 0x36425c41a193ae 0x16dc58480830882 0x28ac0d089eb0e22 0x1b424e84850c86)))))) (q (q (q (q (q (w 0xf8c32b86450542 0x42344cf89ff04e2 0x247a041cf9d13ae 0x307413a89790ae6) (w 0x11b4218908d0a62 0x3664cf89ff0b0e 0x190432a856d1a5a 0x28ac4cf89ff0c92)) (q (w 0xb3451941a18d6a 0x1b7472f854888db 0x10fc86089c9039e 0x6944cf84330886) (w 0xb2c0ea8978893b 0x127425c80870552 0x138c3ed8b2707ca 0x1f94396846d109e))) (q (q (w 0x12761308275123e 0x6ac3d780870d21 0x138c24e816502fe 0x1cb4552846d109e) (w 0x9d448f82610fca 0x12e4055884e893b 0x12742e584bd09ae 0x138e221827913d6)) (q (w 0x369c3868ced1bc5 0x48c75d45318c9e 0x447c506821b1f4e 0x1fdc5a4456d923e) (w 0x26425c8715087e 0x213c2b68087012a 0x135c26680e5127e 0x172c0fa90c1097a)))) (q (q (q (w 0x286c24e84e30b92 0x26744fe819b0a62 0x27ac130859b11ee 0x27fc2dd84510b6e) (w 0x247c13c83e5133e 0x3b14711443f84ea 0x315a24ec9ff1b9a 0x1ffc7128b5706b6)) (q (w 0x3f3c05b81f689c7 0x15b66ad84ba8a63 0xc540fb83591f9d 0x1fde5948c3e86b3) (w 0x9cc7018c030021 0x2a8655084a89467 0x12e2676c7db1585 0x2c8c0d74d2d8b9e))) (q (q (w 0x193c86e8ee89ab7 0x2cd659a834c9c47 0x13ac3df86211789 0x32ca275c4270856) (w 0x229c46346278c4e 0x2f1624c84848f7f 0x3616008800b1b09 0x348e6c2826d1a45)) (q (w 0x3ba66b78c87030d 0x1b8c12b8e3b1df5 0x19cc33884db0d52 0x1c75150c18526) (w 0x3bea751c27d1846 0xbf289bc3990722 0x369c26d84310d4e 0x44f66f98a2c85fb))))) (q (q (q (q (w 0x19b6371866d1c65 0x19ec32c8623196d 0x3fac7bd867918f2 0x32de0438da098f3) (w 0x19e423280dd0971 0x1a5c3ff8e289b43 0x433e56090ce9c53 0x1b8a64cc5b51931)) (q (w 0x1aa463e513f8d52 0x450654d899698fb 0x450e58485cf14d1 0x1b8a5bac65b16e9) (w 0x2f8c48547c98f92 0x391c846490b9456 0xa342438be31df6 0x1c2c3868cb50932))) (q (q (w 0x189436b866f089e 0x1f9c35985ed0c46 0x275a227c6b718f2 0x1ad4359844f15ba) (w 0x1bcc4c4444f9fd6 0x1bb44cf4623a282 0x188c32789970d66 0x194e48986528daf)) (q (w 0x1bb61f78e6f1c89 0xff41608e9b1e51 0x31e61e088d907e2 0x1bb463c83e32119) (w 0x12f42e587e514ae 0x139435986530d66 0x196c7194653889e 0x1bb636b84e1041e)))) (q (q (q (w 0x31e65a688811de1 0x1bb463c86b304c9 0x138460f84da84cb 0x113c32982648ddb) (w 0x194e35989d684cb 0x189437182571c26 0x1b5c10584db0d52 0x253a132c44f04ca)) (q (w 0xfb40f34a4d949a 0x29320f3c4e909ca 0xcac0b28ba7190a 0x12f42e587e5154a) (w 0x293635b86dc8657 0xe0c526832b1fc5 0x1acc376866d0722 0x84435588a703ce))) (q (q (w 0x13942708265041a 0x3dd20f3c44f0dae 0xe6477c42658be2 0x2bbc2e6855919e6) (w 0x25d481983fb0f46 0x1acc35b907106be 0x2fbc27284bd1a4a 0x1c3c3e483390782)) (q (w 0x79c2cd86d704ca 0xb0457a41e7889e 0x2d3474d859b0782 0xcae4b88b1f13c6) (w 0xe0e3128e350dc5 0x23943598be31fcd 0x2c00880151df6 0x1acc846400b9d86)))))))) (q (q (q (q (q (q (q (w 0x1394195800b07c2 0x1c243838383097a 0xa54359890a8017 0x3672005c00b07c6) (w 0x1c557838702ba 0x28ac5f189d68023 0x19c4719415d8d66 0xa562708b11168e)) (q (w 0xe0e3278a9b1c65 0x44128860b0ad9 0x994860866d057a 0x1ae405f8b110d6e) (w 0x3a8a008c4e10706 0x40141328d290d6e 0x1acc0ae83830022 0x139419584e10016))) (q (q (w 0x9945f7400b897a 0x2c329864f1536 0x2e35a844f03ce 0x4632084970191) (w 0x402a0aec2db1d81 0x35da005c00b0d66 0x3b2433341e78d72 0xcae3cd880107fe)) (q (w 0x6a21c3c6850a95 0x43ca227c0951eb6 0x1dc5e2460b84ea 0x19c682e89668cdb) (w 0x3b640c18d512095 0x1b5e05980b915d6 0x2aaa376c64b16b1 0xca41e6823f00fe)))) (q (q (q (w 0xff415580d30cd2 0x1cfc400857b1566 0x1f0c5b18a570e5a 0x2042bd8a268e0f) (w 0x7fc3ae87370ff6 0x20614883ff0652 0x3d5a2bdc4e90cf1 0x182c02747378d7e)) (q (w 0x26f23e4cb930e7f 0x336c47047fb8b96 0x3d1c15c8d6b0c02 0x16842e4460184ea) (w 0x16ec78b8588914f 0x29740d5458988ce 0x25c629a81189217 0xbe24bac3db0775))) (q (q (w 0x430a513c209041a 0x3772526c27d1846 0x297613583d905ae 0xf661eb83d911c1) (w 0x3f5c879808715c9 0x1bcc4dd4ae584d6 0x2acc04e8ca89623 0x446415c4c1f8596)) (q (w 0xb2c87d4c798576 0x1ce4813809e990b 0x26ec066871b0b46 0x5f40f480651122) (w 0x47c53781b9054e 0x2c643cd811b024e 0x237c43488cd06d2 0x6942e080871306))))) (q (q (q (q (w 0x2aca093c2cb07ea 0x172c3f28a570e6e 0x26ec1fa85a31fda 0x22440e1884309ae) (w 0x24bc10d81270376 0x3632093ced9121e 0x3d020f4c72d0f26 0x32a626b85cb0b46)) (q (w 0x2f7c65acf691391 0x32a43ef8b8b0dde 0x49c4b489bb1e5a 0x1bbc7b74127921e) (w 0x224436e8fd31cb6 0x22d42e081d503b6 0xd2c0fe830c9953 0x1e6c5378b131e66))) (q (q (w 0x3fba66dc2cb1566 0x157c86d87a5091e 0x298c3088beb0ac6 0x272435989cb1672) (w 0x73c448816d0dde 0x25a41658c8510d2 0x260c46f89bf1952 0x254780892f0436)) (q (w 0x26ec4878127116a 0x32a67b8890e824f 0x1dce3b9878519b5 0x47c37786f30e42) (w 0x71c43483691632 0x3c04045808d1376 0xe8c4c188df1086 0x3cc208fc9690596)))) (q (q (q (w 0x47c0e588b5190a 0x49c4de8ca912d2 0x243c497821b1db2 0x6ac0b48f5a824f) (w 0x260c46f88b51cd6 0x1c740e18785925e 0x1d5c0e78891079a 0xd9c1b0877d10d2)) (q (w 0x401c1558b6106d2 0x237c4df89690596 0x243c497821b0be6 0xdc43728cb49953) (w 0x1c9c71f834f139a 0x2b6473587530582 0x76c45a88690dba 0x17cc76c8ca90392))) (q (q (w 0x49c487892f0436 0x934231804a8dcb 0x1cf426b91290efe 0x32d616682ab0efa) (w 0xf340ff8361200d 0x26fc4b48b611f7e 0xaac537879b11be 0x1c8465a8f51059a)) (q (w 0x237c3c281690e5e 0x1d5c85680ef1306 0x1b7410d82ab0efa 0x49c73581230266) (w 0x243c3728843059a 0x3be45a892f0be6 0x2d8402e84d71e85 0x22440e88969200e)))))) (q (q (q (q (q (w 0x22d473586dd01de 0x17cc4c188df137e 0xaac3be87570e7a 0x86c3728843059a) (w 0x176093890f125e 0x21a446681cd12d1 0x1cbe48780ef838e 0x146c65a87350f65)) (q (w 0x172c00f846302aa 0x124c8948abd0efe 0x26fc39789bd09ae 0x1df4577873d1306) (w 0xb341558a6f0f36 0x7e487821b1086 0x934231851b18d5 0x1dfc33485cb01a6))) (q (q (w 0x135c2499129157a 0x20043be8aef0e7a 0x55616682ab14de 0xc840aa80ef1379) (w 0x17400f834f06a2 0x1de453787270f36 0x1b9442182cd0556 0x237c4df821b024e)) (q (w 0x7e487892f1306 0x1764e186bb2095 0x192c716401f803e 0xaaa077c9cb1bc6) (w 0x1aec4e1821b023e 0xb2c1fa892f2096 0xd7c559879b14de 0x47e76c890f003e)))) (q (q (q (w 0xf9444885a31375 0x26f426b8a6b2256 0xb2c76c8843023e 0xd7c55987a315de) (w 0xe7208fc90f003e 0x270c0e181278d6a 0x93608f801f07ea 0x1ce41f28f85013d)) (q (w 0xc0c078871b076e 0xd2c1308065004a 0x86c65482a7069e 0x24bc4c188df049a) (w 0x2c4c53782cb07ea 0x2acc3d18aef0f36 0x334487801f06be 0x9676c81a5023e))) (q (q (w 0x47c01281cb1379 0x1bbc3798772804b 0xd3c09689bb1eee 0x260c46f821b1952) (w 0xfd476c83a3125e 0xd7c559879b1626 0x2e92032c90f003e 0x22d403289c30dde)) (q (w 0x964dd811f004a 0x86c86d816d1e79 0x243c49786bb1386 0x25a40ed86dd06be) (w 0x3fb40d2801f004a 0x1aec130913c80cb 0xf7400f8e6b1f06 0x3c0476c802512d2))))) (q (q (q (q (w 0x243c42182cd034a 0x47e6fe913c813f 0x27145308c431a69 0x184415586f30ef2) (w 0x47c35d89c30436 0xe5c1c68a071396 0x3c04166809f0dba 0x243c49780651086)) (q (w 0xf7437d801f06be 0x69476c802512d2 0x9c481940659376 0x940e28968813f) (w 0x210a08fc065116a 0x7340e489bd1c1a 0x21a41af86bb1386 0x192c71d412d9396))) (q (q (w 0x7344de80ef1c5a 0x272c1ee81c91086 0x47c434801f025a 0x3b6403288b51e5e) (w 0x196487802512d2 0xf74702809f2279 0xe541c788e11db2 0x27c14c90c6813f)) (q (w 0x1941ca838f11c2 0x3b64012896907ba 0x3cd44e6401f803e 0x1c7a00fc01f004b) (w 0x208452b83fb0646 0xb4c167881b0d9e 0x2e2c31985f880cb 0xffc3cd87a1146a)))) (q (q (q (w 0x1acc4e5861100ca 0x272446f89bf01e2 0x18446218e1e813f 0x270c04f89c481df) (w 0x17e47a68e36813f 0x184451a8b8b00ca 0x43cc5de879b0f42 0xd3c078809f04ea)) (q (w 0xe8c4e189850696 0x3ba032c9bf11be 0x198c8798bbd04d6 0x273430583fb0782) (w 0x205c30589c50dce 0x26140328b130f36 0x272435d87371386 0x25a476c801f125e))) (q (q (w 0x27e3f3864280cb 0x3f3a032c3cf00c9 0x373c33440ef8462 0x271208fc4d714d6) (w 0x2bb445a412d9622 0x2a9404381b31376 0xf6c3fa82bb1122 0x314c1db85f91686)) (q (w 0x2ef434985d50c22 0x1aec88589c30cc2 0xa8c33183a30cfa 0x7c0968a5d04ea) (w 0x93676c898500ca 0xf643308ef31455 0x261452e827507ba 0xe361268f2a859f))))))) (q (q (q (q (q (q (w 0x6140d98f3b057d 0x19243048aa8879f 0x35bc1e790251d96 0xf3e13a8d1b0336) (w 0x350401f84fd1aad 0x2f140e681b3057e 0x2f543248aeb1d96 0x66c25183cf1456)) (q (w 0x28b4171838d17fe 0x346c1db8d6f1bba 0x4b413a824d059e 0x7c331898500ca) (w 0x192c20140659db2 0x132c3348f2b049b 0x3f3c3aa89a91716 0xc4c45a8aeb0356))) (q (q (w 0x320c102816500de 0x346c1db8d6f1086 0xb745a182e311c2 0x297415c80870582) (w 0xe8c4c282751552 0x85476c801f0546 0x29aa167c12d00ca 0x412a1c6c4d71cf2)) (q (w 0x1b5c45a43cf8d66 0x21c62981650356 0x412a1ecc2751552 0x19410a83d90d26) (w 0x2ce4305879b1472 0x25a458889c5079e 0x3b644c2801f059e 0x192c71b805c87b3)))) (q (q (q (w 0x1e845c583d90c86 0xf3c4e58b390c16 0x271413a82b90582 0x85416789691622) (w 0x261476c801f00ca 0xf84641870c803f 0x19613a8be280bb 0x1862167ce3b1bc5)) (q (w 0x15d43714247848e 0x3b640329032879f 0xf66795801f138e 0x9d4795864f00b9) (w 0xf642f08a2b0c02 0xf6600f89c71db2 0x38cc3e882f721b9 0xb043078a668c03))) (q (q (w 0x180430cc6790cea 0x238435589cb1672 0x1a644b489c1130a 0x193c38687110a66) (w 0x378a300c01f138e 0x28ac104864f0d6a 0xf8430046338bc2 0x1e7a300ced911c2)) (q (w 0xf2c1fd426784ce 0x198635684028797 0x1b5e7bd8f1117c5 0x2292372c0af0971) (w 0x38ec6f98ba70c9e 0x974709812c8dcf 0xf7447082f10812 0x1cbe00f89c71db2))))) (q (q (q (q (w 0x196c17586bb1709 0x271c0b0904b040e 0x17746fd4737803e 0x1d4327827d1c52) (w 0x351477b8403183a 0x1cdc39783130d4a 0x271c4c2816107ba 0x177676c904b003e)) (q (w 0x1c34397c64f0259 0x377413a812c8e6f 0x1cdc4c286a51e8e 0x7c4e38ed92096) (w 0x6b40998ed48e73 0x2fbc09641338356 0x1dce00f89c7025b 0x11bc25e87e10ff5))) (q (q (w 0x1dcc2cd87090cf2 0x2ce41fd87a315de 0x412c4e089850d66 0x3d1c1e085dd12d2) (w 0x7c4e38ed907c2 0x19dc13383fa8ee7 0x1a8438289cb1672 0xf847a387730d32)) (q (w 0x271c76c87390782 0x17744b4904b003e 0x19de39a903084cf 0xb242e58bb108c1) (w 0x210c4de80931962 0x298439d8aef1352 0x136c3e88c4916c6 0x1e7c3d087a3097a)))) (q (q (q (w 0xfec44886190f36 0x26fc1e083e50e0a 0x1a644e08983130a 0x26f45798bdc88c3) (w 0x12f43e88c491086 0x261438886190b36 0x118439787399382 0x1a8435189cb1672)) (q (w 0x7c4e3892f0d32 0x17744b48ed92096 0x118611d8267121e 0x1cbe3f084f11a21) (w 0x172c35d84bd1a25 0x166c384872f137a 0x4b436489c1130a 0xf041fd87a315de))) (q (q (w 0x7c4e3904b0e6e 0x19f45de85dd12d2 0x23842308f572096 0xeda096c5dd2096) (w 0x180477b8461914a 0x4b4104831307c2 0x99c2ee8ed92096 0x99e23083b8825b)) (q (w 0x243c4e58b390e71 0x57470286990d46 0x4b41f1865b1a52 0x7c4e3892f130a) (w 0x17744b48ed92096 0x14a4083850e803f 0x7e00f8024820f 0x963cd85d51bed)))))) (q (q (q (q (q (w 0x3a9466881830185 0x31644b9412d8576 0xd9c0f68d8e82bb 0x86c1ff8aad1e66) (w 0x143e35d8f9c88c3 0xdf400f8fd517e9 0x18e402e8a2d0782 0x12cc31f908d0a1e)) (q (w 0x1784303908f0ffe 0x2d4c62085298d76 0x332445b80bb038e 0x21c1be801f1262) (w 0x405c3cd8a390972 0x28b41ee8fe10782 0x12cc31f863900ba 0x1784303850f211a))) (q (q (w 0x17763ff87e70d76 0x7e429481831881 0x1bbc55a80bb038e 0x405c3cd8a390bba) (w 0xf0425c80730fce 0x28b41ee8fe107ca 0x12cc31f863900ba 0x181c287908d0ffe)) (q (w 0x151a294c6bb0bc2 0x1b742eecb7d16da 0x153c63f8b27219e 0x9641fe84750f36) (w 0x106c6ab8b550582 0x18241be801f0bd6 0x3b0c25c80870bfe 0xf942de83c11bc2)))) (q (q (q (w 0x353c21487e7067e 0x17451683dd1fc2 0x1ffc259863f0c72 0x1784303850f211a) (w 0x2c9c2ee46018d76 0x97c2a7879b0582 0xe7436e847507f6 0x2bc0ee8055219e)) (q (w 0x106c300804f0a52 0x17fc304837d003e 0x378476184b9010e 0xcfc1f285bd0782) (w 0x3f846a784290fce 0x18e402e8a2d07ba 0x42343ff84b30c7e 0x1aec2f086070a1e))) (q (q (w 0x15442aa87b280ab 0x25045f0893888eb 0x1e6c40b8c808a1f 0x33dc374869e8a53) (w 0x1f142a285170cfe 0xec6be45519026 0x38ba2aacaa918a6 0x12ec31e8b8d100e)) (q (w 0x152421b892d0972 0x166c2e487db164e 0x1a2c49c870d183a 0xf4685811b0d76) (w 0xd40e689330ab2 0xee486b801f1afa 0x90442e892b07ba 0x29347ae88268483))))) (q (q (q (q (w 0x193c84145dd841a 0x38fc38685dd0aaa 0x435c70d831d1aee 0x404685892b0482) (w 0x275a120c3dd0772 0x367413c85dd8d7a 0x7240da8d0b0482 0x23420dacdc1038a)) (q (w 0x1af40a581471b06 0x360c35d8b68828f 0x1aec750414b84e6 0x51c80c8241817e) (w 0x2fc0a585551276 0x51e4958d5f16b6 0x180635d85e10c19 0x319a33fc5590b99))) (q (q (w 0x2d6c397c92b0aaa 0x1cde0038917017e 0x193c51784fd185d 0x250c38886550c7a) (w 0x249c42e8bf3078a 0x6f40cc81bb1266 0x6240e0819b037e 0x1cdc00480071262)) (q (w 0x249415e82c11f9e 0x3baa0ccc0bf1552 0x320c74385bd183a 0xb946e883b71722) (w 0x62413a8be91ada 0x24dc0df81cd0392 0xf161138009000e 0xa543458b911b15)))) (q (q (q (w 0x1bbc4a183b7127e 0x295c1fe86e90782 0x24cc2d185cb0fca 0x249c49884bd126e) (w 0x9d425d8481078a 0xb0439b817d110a 0xfc6ab8be901c2 0xeda14ac0bf0332)) (q (w 0x300451690cb0d26 0x1394180820d0f8e 0x2fa407082950b9e 0x12041e2822704ea) (w 0x66401f8d570976 0x319c48b80bf0e6e 0x6640a389168333 0x152434c87f6828f))) (q (q (w 0x250476690cf1ab2 0x66600f885d1256 0x357c0dc85551239 0x3c4958931122e) (w 0x357c0a58b56852b 0x52e14a88d1122e 0x6e448b80070e5d 0xb8479242958296)) (q (w 0x240038188878b 0x1b1a0c4c2950296 0x2fa448e42958d4a 0x17f451b84008aab) (w 0x7c1db84370782 0x1f9c1be8e87219e 0xabc48e8e250baa 0x8c449c85550582))))))))) (q (q (q (q (q (q (q (q (w 0x249c003892d042a 0x2aa448e42af9262 0x71c0c48931055e 0x52e0a3814b039a) (w 0x1bbc55141898366 0x100649882af8de6 0x23440c48911124a 0x7040a580b30172)) (q (w 0x62663b88288297 0x46c0da81030331 0x6244818de70372 0x9d449d89311232) (w 0x60c6a883191ac6 0x1acc59d89330546 0x24e421b814b0d7a 0x51c496893f0d76))) (q (q (w 0x2120c4cb8f177e 0x18b407181bd084e 0x19ec46882270062 0x2b41738273057a) (w 0x131c41b893d1fae 0xa8c25e89030992 0x52c4998147125a 0x2e3c49f86b30d76)) (q (w 0x175471240858312 0x11ec2d1893b0c2a 0x6e40be8c95110a 0x24cc4678929126a) (w 0x1af43598b3b1282 0x1aec49c84370296 0x2efc0a3892d127e 0x2e44988085171e)))) (q (q (q (w 0x46c5ab818911a2 0x1acc59d893318f6 0x24e421b814b0d7a 0x51c496893f0d76) (w 0x2160428b8f177e 0x1acc59d8c7b1265 0x24e421b814b0d7a 0x51c496893f0d76)) (q (w 0x3dea056cb8f177e 0x131c41b893d05ce 0x250c05684bd0992 0x51c49690810dd6) (w 0x214492814b1266 0x14a410a8e92815b 0x217449382bd0cf6 0x24f40e181c905ce))) (q (q (w 0x240c26484c7106e 0x250449982a3097a 0x52c35e86b31676 0x24fc35d8939086e) (w 0x2e3c5df8147125a 0x107428280668313 0x2d8c59380f30a8a 0x17343ed86f70dea)) (q (w 0x24940568189086e 0x1acc49c8b3b010a 0x24fc5df86bd0d76 0x24b40a58933171e) (w 0x19e4678929028e 0x34d2042c64f16b1 0xb2056c657120e 0x28f41fd41478d72))))) (q (q (q (q (w 0xafc037910e8297 0x410c45b418986ae 0x25120ccc8030a92 0x24fa0dac95f06d6) (w 0x5e44ad4357a222 0xdac559417993b2 0x107649f89791442 0x11ee62b82790f61)) (q (w 0x378a282cc411039 0x1a2c38645558c96 0x81c32d8b848c5b 0x1cde63c804e8e5f) (w 0x2ed239cc2cb054d 0x1f6c62d85c90ace 0x6a486d8a390436 0xdc442847738246))) (q (q (w 0xb846b5477f905a 0x12612280488f0b 0x178c201863b1a89 0x91635d86870d26) (w 0x10ea2f1cbcb0015 0x176489a8a0d1d56 0x2d243c487630aae 0x11644fe899d0abe)) (q (w 0x10ee51084c7099a 0x15242a585150a15 0x21e40ef89ea8a17 0xbf632882fc8a2b) (w 0x19123b1d1350b91 0x1e6c1308b631a06 0xf047898789a01e 0x73c72f47b18e22)))) (q (q (q (w 0x27fc4cf91428fc3 0x1fee7d983fc8fef 0x23c26b8c0d0355 0x201e0ea884e9007) (w 0x2832414caa10cd1 0x2d8c1ab8db50d86 0xc6c3f287db154a 0x1452421c8c50122)) (q (w 0x163c2c988430872 0xd5c3aa8af70952 0x213c0488a21005a 0x26d435a8a1b118a) (w 0x10e650d8ec71392 0x145617582f11b99 0x210e05c8227057d 0x42341f28cef13ad))) (q (q (w 0x3dec12d8adc90d3 0x24c0de90109123 0x18a4405872d0552 0x98468d804f0596) (w 0x192c0be83e50776 0x3f844eb864f2012 0x24c2314d08d037e 0x382452b88cd0d72)) (q (w 0x19a40dd880b211e 0x21144ec84d710b6 0x193c54e804f0c96 0x275c68d81bf1fc2) (w 0x1eba452c17d07ca 0x397c4e48a152192 0x286c42d81bb10f2 0x2a7445286ef109e)))))) (q (q (q (q (q (w 0x193c027900b037a 0x192c2e089d71a36 0x5f41f281bf1fc2 0x316a314c629211a) (w 0x2a7482582a9169e 0x6e46d386b7010e 0x79c0048a51018a 0x346c02782610b76)) (q (w 0xcdc38886af0b36 0x6fc7f083bb13ae 0x6ec84781bd0be2 0xf940be83b90c52) (w 0x3afc4c441e7a11a 0x1c32357c00d002e 0xf9431486af03ce 0x1bbc84841e7a11a))) (q (q (w 0x410c89646299b9a 0x35da357c845116e 0x22d620188a58052 0x237e37787972265) (w 0x1bbc80590bd1009 0x1b0c8988618900b 0x1c348848a210d32 0xbb46e683e11c8e)) (q (w 0x13d44488a691ef6 0x9243e187e5100a 0x267447b908d1dbe 0x274377899f13fa) (w 0x3e744eb864f2016 0xee40b28ad689eb 0x17419b82c104c2 0x5841678de31c7e)))) (q (q (q (w 0x13d47f0840307ba 0x275c7ce908d0c9e 0x372227ad00b013a 0x2a945b181ab0b2e) (w 0x286c18d87e50fb6 0x402c04e86ef09ea 0x984236912289eb 0x3b1c84f48058c8a)) (q (w 0x201432581e1109e 0x240e3bd8b8b13ae 0xf24141823f1219 0xff41ff82a90556) (w 0x11f44818fe11dbe 0x18c484683a308ee 0x2744fe88f713ae 0x1e6c3aa877b2016))) (q (q (w 0x3e742db889d1472 0x61c1dd49038dde 0x444466893f1dca 0x17c2cc81930a32) (w 0x9a402d800300d6 0x1c740ff876f0e82 0xf041e48283047e 0x1d343cd83fd07fe)) (q (w 0xaac3a88a390fae 0x42341d18aed0492 0x267447b89d70c62 0x69476f826113fa) (w 0x16e377889d02da 0x24fc32187091dc9 0x110487d87af1456 0x12e471c908f0886))))) (q (q (q (q (w 0x213c80584ed03ba 0x21c047809d054a 0x16cc13089d7211a 0x27fc4cf8f9d1612) (w 0x2adc02d41119dbe 0x166c50d811115da 0x1bbc7ce85b7113a 0x32cc30f8be280b7)) (q (w 0x27fc4cf8b090b66 0x1c245ce834a8223 0x28ac50686430436 0x64e4eb8f9d211a) (w 0x1ebc32187091add 0x3e740c98da500aa 0x28320c9d08d13ae 0xaa455680871856))) (q (q (w 0x21c6ba860c8883 0x2a7c25986c70c72 0x1604233856b19d6 0x3e746a581930ba6) (w 0x10a426f844104c2 0x24fc4eb89ff133e 0x321415281ac8c3f 0x110430f8e410246)) (q (w 0x28e41b48edf09be 0x23343cd8b1314de 0x27fc6598a1b127e 0x3e744eb899f0852) (w 0x27431b817a854b 0x1a24260869c8883 0x164c28085090952 0x2fec61f855d0a8e)))) (q (q (q (w 0x2e8c35a812b1442 0x2c9c530821b141a 0x1e6c3cf900716c6 0x71c84788cd06d2) (w 0x114437789fd133a 0xda40918b7c8a03 0x12a42cb8ad68c73 0x7742e98ec700b6)) (q (w 0x1f0c31c887918fe 0x11042808e410492 0x275c2138a691436 0x27fc4fe899d11ee) (w 0x402c76f8f9d133e 0x1b6438545018dde 0x15cc21889150caa 0x275c2808b090ba6))) (q (q (w 0x1bbc7ce899f13fe 0x10c41e08e7c8a03 0x3e7476f857307fa 0x1b664cf89ff13ae) (w 0x328460e86551869 0x72c76386f8920f 0x3f7c44888c51436 0x161451c8629211e)) (q (w 0x1e6c3d086551236 0x15cc36c8431122a 0x15ac4e489071fc2 0x423458487c70ba6) (w 0x3e744cf89ff13ae 0x355c48f4585a016 0x1b0c3348ec70c3e 0x2b4c3d08eab1716))))))) (q (q (q (q (q (q (w 0x72c42782d507fe 0x29bc5898c8f118a 0x30e410f889d0c96 0x10a44ed856f067e) (w 0x272423384730a9e 0x275c6488a1b0ad6 0x160c847837b1f3a 0x140219fc5811442)) (q (w 0x2834361893f054a 0x11cc2a789db1e1e 0x160c84785811442 0x3e744eb8c911436) (w 0x42c087857088e7 0x4ac1a68159064e 0x23146ab84e3127e 0x29843a28c8f0da2))) (q (q (w 0x1e6c3cf8a391626 0x2274239891f0c16 0x27241bd833f0b6e 0x119c2b58a21211e) (w 0x3e6c2a785810b06 0x267c84683a313ae 0x15c219fcf9d13b6 0x151c19380ed0a4a)) (q (w 0x2e8c095834d02b2 0x183c6598a1b0c22 0x3e747cd86d50da2 0x27fc84683a313ae) (w 0x1c242e94473933e 0x199416084bd1da2 0x286c3258eab1c6e 0x1b041be80650c86)))) (q (q (q (w 0x11cc2ae83d91746 0x423413a899f0d92 0xf6649f8f9d13ae 0x21c24280bf06ad) (w 0xd3c10a8aa91dce 0x2ef43f3812b0c92 0x1d145c583d91442 0x28e45898b2714c2)) (q (w 0x182c3cd879f0f42 0x109c4cf893f06d2 0x275c84682750852 0x3aac1608ad286af) (w 0x127450d864b2176 0x194321855d06f6 0x1ffc5df8a211bc2 0xd5c1a286c30d72))) (q (q (w 0x3e744eb908d04ea 0x74c85b85d286af 0x71c26f86490c86 0x11ce872889c87b3) (w 0x3b7c44e816d09a9 0x71c7f081d31c82 0x98413a804f03be 0x213c4ed89d7211a)) (q (w 0x11f4040450183ba 0x2be4069866908f2 0x403c4fe88f71d8e 0x1e6c3be873d109e) (w 0x5ec1548a6f1002 0x5ec38384a888fb 0x3b1c42789fd11ee 0x190c3ff8d828c3f))))) (q (q (q (q (w 0x121403b861f123e 0x18c4846864508ee 0x231230fd00b13ae 0x346c0b2882b038e) (w 0x1b6642789d7211a 0x13c37cc1c71569 0x19a44058aa50db2 0x3f8430f864b0e12)) (q (w 0x402c2db889d084e 0x3e740ee8a1b1d8e 0x135602d84d48db3 0x243613a8ee91a35) (w 0x9d41ec80551455 0x22740b684d5123e 0x74c72085d305aa 0x77c0e384df1fc2))) (q (q (w 0x10a44ed89d7211a 0x267c21389ff18fe 0x286c7ce81dd109e 0xf6623b86ec80ab) (w 0x3b1c64586ed8cd2 0x5b44eb908d05aa 0x276c57687551716 0x243e427900b0122)) (q (w 0x19451585ff15b9 0x15463f8fbc9223 0x74c44e890f1e92 0x27fc0ee81df1fc2) (w 0x244450d8275133e 0x1568468f9d13ae 0x12e41ee80b103c5 0x87c7f0490d921a)))) (q (q (q (w 0x1ad44278a2103c2 0x243480587ef1916 0x1d4c5928b210866 0x328c64781250b26) (w 0x423c4ed8e4102da 0x15ac4e4854f113a 0x275c4888a1b0ba6 0x12a23f7d08d1f3a)) (q (w 0x2aa42a380870b26 0x1e6c10a8b63164e 0xda4095860b1632 0x402c2718ec7127e) (w 0x42344ed899f13ae 0xc02271c84f05aa 0x138c05f8b471806 0x1fbc0e581cd1fc2))) (q (q (w 0x423c13a89111436 0x27242a7908d0f8e 0x3e744eb85d30ad6 0x245424081a089c7) (w 0xcfc2b985850862 0x267c4ff89d71f3a 0x1b1c5b584388343 0x16042339049005a)) (q (w 0x78448381cd0bbe 0x6847f08ebd07ba 0x174c2b584e3009e 0x267c4ff89d7211a) (w 0x1eea19fcf9d13b6 0x390455a816d1206 0x276c0f08ec7039a 0x286c8058441113a)))))) (q (q (q (q (q (w 0x10e64eb8f9d0fee 0x16e0b6805b15ad 0x11f453783770ff9 0x37c449f43778552) (w 0x202c0c28a57119a 0x192c38486690776 0x3b1c1bb82610c3e 0x3b7c02d88c50396)) (q (w 0x110450d84391fc2 0x18c4846900b0fee 0x16d444e89db13ae 0x288221cc9ff1f3a) (w 0x11061bd893f0d72 0x3c3a233cab3119a 0x2834510847d8aba 0xd1436186b9177e))) (q (q (w 0xda4490819289c7 0x29bc58984e3127e 0x352c76f84670f36 0x301c7bd419393ae) (w 0xa922b5c1111122 0x286c2718193196e 0x275c15181cb0ad6 0x3f840d085d31612)) (q (w 0x64e4ff899f1f3a 0x423c23484e30549 0x213c80581dd0972 0x16c26a8087013a) (w 0x286c76f89db02da 0x22744ff899f1612 0x3e740d085d30b6e 0x423c0c9843880b7)))) (q (q (q (w 0x16dc02d88c5038e 0x3f847ce81a10ba6 0x202c52b846680b7 0x98430f864b0cd2) (w 0x276c4eb863106ee 0x64e0bd900b1dbe 0x64c43c85010db1 0x2c2444e84ed09be)) (q (w 0x27fc2db85b50b66 0x3f8476f8f9d133e 0xa9602d84bd1436 0x202c0e98aa50df1) (w 0x5ec3d8864b0cd2 0x3e744eb81dd109e 0x402c25e8a1b1dbe 0xf9481583ba89ab))) (q (q (w 0xddc0c98261113a 0x423421384f302f6 0x276c4eb86311f36 0x402c25e8edf1f3a) (w 0x13ec32a87b08327 0x275c7ce884f02f6 0xdde80584bd1436 0x27412487c30c69)) (q (w 0x18dc4fe899d11ee 0x1354847819306ee 0x286c76f8f9b2016 0x30fc8254193897a) (w 0x288475586990d82 0x19a43258c7d0e16 0xda45308b8b0f4a 0x119c49f879f0f42))))) (q (q (q (q (w 0x3b7c0e3908f09c6 0x27fc4cf84df097a 0x41fc82543779f3a 0xf0436086c31f8e) (w 0x192c63e8ce51d56 0x924405866b0cd2 0x213c1bb8e41011e 0xa940c984df09ce)) (q (w 0x23dc50d805b097a 0x267c4ff89fd133a 0x16e7f08edf1f3a 0x5ec1e0878907f9) (w 0x13dc1c1900b109e 0x27fc25e84f109ca 0x3e744eb864f1dbe 0x1fdc6d0856a8327))) (q (q (w 0x64c0d085d31612 0x275c7f0805b0c9e 0xa8c7ce899f13fe 0x7348248b6a80b7) (w 0xbd462484650772 0x2c243fb840319ea 0x58471185b70b66 0x267c4ff8ebd0c9e)) (q (w 0x3b2c402419387ba 0x1d5456b877b04c2 0x390455a808f02da 0x22741ee89db13ae) (w 0x3e748468ca10b6e 0x7340f0884f059a 0xa960f0805a8343 0x2b5c1308ee91a15)))) (q (q (q (w 0xf744ed889d02da 0xbd67208f9d211a 0x734720808f03b2 0x286c152884f059a) (w 0x275c151805b0326 0xcfa1bbd08d1f3a 0x77c0df908f0872 0x165c55281ab118a)) (q (w 0x5ec33488291016 0xb341bb900b1d8e 0x276c32582a5109e 0xa8c02d81931436) (w 0x6848468f9d13ae 0xa8c02d81931436 0x5ee8468f9d13ae 0x423402d85cf1941))) (q (q (w 0x2ad20d0c17b1f3a 0xb3433481d90e9e 0x192c0f081cd109e 0x286c0bd84bd0342) (w 0x4234151805b0326 0x311202dcf9d13ae 0x61c515860900de 0x35bc0ec81cd223a)) (q (w 0x5ee13a83dd1a16 0x243c51586071a79 0x390488e81871d96 0x275c13a8d6f1a36) (w 0xc020c9c89d211a 0x2aa46018e871c02 0x13ea0d0c2750366 0x174c32a82271f9e)))))))) (q (q (q (q (q (w 0x3afc180908f06ae 0x2fb40e9856f1a2e 0x286c0d081930b6e 0x3e740bd8fe113b6) (w 0x267c76883b71a36 0x247c4eb82751ade 0x1c420d0d08d00b6 0x28aa088c64f0222)) (q (w 0x37488e8aa90c12 0x4440d081cb03ae 0x247c13a899f1da2 0x3e744eb908d00b6) (w 0x5b4597893e8223 0xb7c8478e412176 0x3f844ed81dd0396 0x275c02d891f02f6))) (q (q (w 0x37341f2889d0782 0x3e7408883e107c6 0x2f6425841a1a11a 0x35ac5158da90c92) (w 0x1e6a152c27517d2 0x93c1fe8aa914aa 0x78c02a82a50582 0x5ec7f089db1c82)) (q (w 0xf044eb805b123e 0xf8c6e683e5113a 0x42347ce811107c2 0x3f544e440558342) (w 0x314c157837d0606 0x6cc1008df11ac2 0x423c05980b9017e 0x373402a81c71806)))) (q (q (q (w 0x4441e083e107c6 0x9d44ed899f13fe 0x16c48f817b1fc2 0x1568468f9d13ae) (w 0x10ea02dc3690881 0x17242a087050dc6 0x30b43ed86431436 0x1d4c51c8a2b1c26)) (q (w 0x2bb46fa8d6b04aa 0x227479485a315f6 0x3b4415c83e507c6 0x267c4ff86311f3a) (w 0x9d402a89eb13b6 0x4460d2908d13ae 0x1b0c05e8a2b1ac1 0x21a46b78a2d0f5e))) (q (q (w 0x135c57d889d07ca 0xb8416f8a1b109e 0x276c7ce8dcd2272 0x275c13a805513d6) (w 0xf8c6b3417ba11a 0x42347ce811102f6 0x5ee1b5890a8223 0x288449f81650582)) (q (w 0x246c24e83bb1da2 0x444104820d07c2 0x275c13a899f1f3a 0xdac5ed4111a11a) (w 0x288449f83030343 0xf8448d849d076e 0xb0489c8f9d041a 0x2aa410a82750576))))) (q (q (q (w 0x42344eb8111010e 0x380476d8df8854b 0x21c89c82a51b0a 0x267c4ff8f9d0222) (w 0x44684689d704ea 0x286c16085a320b1 0xf943c28d6b113a 0x38946b78a2b0782)) (q (w 0x2e405f82012016 0x267c7ce91390166 0x9d402a89eb13b6 0x18a2152d08d13ae) (w 0x275c7ce908d0f8e 0x8c47558ad2855f 0x192c1b58a851dba 0x6143d782c10602))) (q (w 0x286c3898a21127e 0x12741dd8d6f1da2 0xf8466e8c831236 0x231415282af041a) (w 0x3e7484682750222 0x1544f5899f13ae 0x11187ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,9335174030109896605774),(8,1062978719844016334),(10,1026919682631073939),(12,44131105699797614385815567),(15,14362787926),(16,1188999232510689289),(18,1445780281935847462),(20,106115153797167),(21,1022662088029662530512739385375),(22,16644579511),(34,84629271881429188815798289),(36,9740205157030922625030),(39,1425454),(42,16242188402),(45,1089933786348986393),(46,1139540460647653546),(50,9335137998015013806255),(51,100067303481398),(52,9187568552324171063504),(62,16616688715103144019930474951534026758),(64,239462751331143693280736547030540920579630407182557194),(65,1089985470845526130),(66,9335137998013403193519),(68,1012654900665982928595003252751),(79,136905037275306),(82,936862535235281035),(86,626471110792823555704424341674),(98,4178656753193337445729113929236614),(99,927837191354318991),(100,1062978719843991756),(107,45199106610914672441202857689368068102),(108,626470808561436214839311949938),(116,86448526675474818955157523),(119,1040445325121503367),(121,562165413741641321675455296180960576946210),(127,9150666050926625734753),(131,121510397894811),(132,9150620989088540336225),(136,1089992067847700545),(142,136905438937190),(143,7464798320403150999799123879002129),(144,614090803521052000414050689121),(147,1040437079455482008),(148,2066283061724846432270),(150,4178656755611262944001057986052230),(153,1012721392766761445256419581966),(157,76473450479738993235148974),(161,6752197464743073595478),(162,7158160953350030549130),(163,1581239),(165,2398346976348290105366),(166,968374535870169230),(170,18777373921602618687869157904683769870),(174,886434588447054839993682411584),(175,626472622208523650349258932396),(176,139104932995265),(181,85765866643483),(183,711654509138894875),(188,1080966172666748955),(189,36572404367796484641603598),(196,480377259277109102104450130071),(201,4908808642434810027486629851963457),(204,846815671117875965491073966150),(206,121508115734677),(208,4464404830053416173606),(218,9150449853946866901047),(243,9335142459828568408161),(244,1072112596985051201050039861270),(249,1026919682631073959),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(255,14905419600110310195234),(256,873791246241448070),(257,873793445264703622),(258,7158151948349799022735),(265,107214464712872),(271,86749762600709384632279065),(272,10847144907794660253702),(273,128655343943704),(274,68611004897670781668360230),(281,1035927981531660455),(282,1035937327380496551),(283,1035927981128999046),(284,1035927981531652230),(288,601709589149281074296187338886),(290,1139544311622803643),(291,2271889873848535090615370587144226),(292,8782530966338704686193726175043598),(294,1139544859096866925),(305,2170465435547780508135207559380998),(306,76473745672688416541237442),(307,8633923006042299809964),(308,10994736881380184383498),(317,76473450479738993033724076),(318,1053937981860438154),(325,1589832797848731696),(326,1139543210836074669),(330,76473708779194222143520949),(335,76171182140359338062487722),(338,8929012354529616609345),(347,788223404620783751),(359,9335169527061367193785),(377,1085466478122246234),(378,40213366126256777467605935777137418254),(382,5050916749441006070399324900663490),(383,1080969475564880016),(390,11289920815357093109778),(397,1585329197751697487),(398,1089971177462849682),(405,1020137857006408304802432294960),(407,127243722429311588778786836),(425,1116998273120755879),(428,512565816066305284040427913354),(446,1859799),(449,76473450479740094089068732),(451,12618090908207934758934),(452,76472970675220451356410024),(454,911230263721065209849025265681),(457,8929093428119875035250),(462,1116998273120780440),(464,1116994424628682904),(466,18438295717155610424459286),(482,1085463728806281351),(483,7084252354570109820987),(485,1012731670813146649329471389730),(487,616567892599432052358900023449),(490,2515266397298923014271456770277404),(492,1058448728514207819),(508,279805581116697995178351648810),(512,6899902034917157134390),(513,1139544861982597307),(526,792356587472548405811358867503),(527,14794739153262386675778),(538,2028466291749552967052931537059858),(541,7261716729511002013688375292928081),(542,12027736546106405347334),(543,42041744291720667438282244645521866783),(548,1040445877024571527),(549,963883583378350214),(550,1035941177416278150),(551,7890565457472276409610088747319311),(554,12483428368),(560,3568530310478500476256545159893457356804448300),(563,96722994306774493689143321),(565,7416487435122425118868),(566,11142342353119804121105),(567,132506990485680),(569,4908729395833704663877973411356686),(570,123314123386405015691821122),(573,599234010305928438636254216331),(574,36574175471421785630957593),(575,12175328519691929477130),(577,8671005660219421343883),(578,113263389532298),(579,128656552321162),(585,1855545175393804336),(590,626470806790395641032617558130),(593,1058467422225785007),(610,4766935778193287541307972288839874),(615,122407908650548009959440401),(620,626471110756047178741516460226),(621,8892357580805304344770),(622,8412670175645416308881),(623,8412728724089973891266),(629,5132063720829809794315479663788201),(630,8412728724089973784721),(634,73147612582143180902096927),(641,15680196381248863199246),(642,767579347911589341587751493663),(645,846853145309220564801958363154),(646,2515308503280075497716417898545186),(647,931005871429744064899861381174),(648,133055135768722),(650,8929309605300572397682),(657,16617236399593237087901235419493253126),(659,119311374639250),(660,124528251687765581851271193),(661,8486466157489234174016),(664,512565815771121345115649622159),(668,114363102478471),(672,193528609906780),(680,123323051700608133906350132),(682,9335169527058145902701),(688,123314123386405014953541657),(692,2434136767347830231678982132613144),(694,1053956125546889354),(696,307044495029234019142147137554),(698,9187505488733100589209),(699,194068164870192),(701,1085497266461343889),(707,1026942225639678146),(708,42041865968848035861730669512099332253),(723,138553498763357),(724,123315045737123898500644930),(728,138548934877277),(733,9335079443521531822237),(735,138553297805468),(747,128657693171867),(748,194621209395299),(749,1089975025887764626),(750,1917143),(752,16242262243),(753,5132066196709888365064483851731022),(758,16175112400),(768,1053969871657287846),(769,8597119600884155211944),(770,128106460790951),(773,96722736412686121257410616),(777,1139544312226742453),(778,1349335297463611990350640413746811213680492578),(780,72846488431799449416114232),(781,500915584819723041118006952914951292125218),(782,1121528814205984944),(785,1933507),(787,5132046387855612801634709605466281),(788,133052987965608),(789,1080992019110232232),(790,1139544312226742451),(791,1117024664621359272),(793,9335142504913243177129),(796,2398324453952106733582),(806,307042076882487431396084695084),(809,2040042),(814,1080994218401956012),(815,9298244509316563935374),(816,9335115467920034455733),(822,121509860958363),(824,9150512907648506642489),(827,80095025335184220712615965),(831,1585320400987488281),(836,1819518576525467666),(838,4169432588351825117201),(840,936862535436583047),(845,13872496542212319518776),(846,14942313105852063088706),(847,13724936101522781667380),(851,1121528814205984976),(855,529893348768754918404078821418),(856,1117027414004367540),(875,747792257178849425033580109862),(878,963870386419859479),(879,168798831366662514353097306777193344630810),(882,936862535235395729),(883,76473450263543670596026540),(886,911194900205812717419707850800),(894,4612231005115496538168),(899,3735528645998027023593271840337698645522653198),(906,14351864145614343323654),(907,8486466158039661658246),(908,14499438098204019736582),(909,14647012050793696149510),(910,14315123789751604543522),(911,2312442300355490579888528234397714),(912,14942159955973048975366),(913,15089733908562725388294),(914,15089887040847405711394),(915,3449143),(916,97020761645105967415173167),(917,235851754471504),(918,3547439),(919,9335169526511208628397),(921,3318025),(922,3350793),(923,8486322025807008301102),(924,11142342363015744405542),(925,3481873),(926,3514641),(927,96722736412686113875361838),(928,3318037),(930,3449113),(931,3514649),(932,3547417),(933,1292558934397468686),(934,3416349),(939,3514655),(940,1085496717980852429),(941,14499591230488700059682),(942,14647165183078376472610),(943,14794739135668052885538),(944,129206173704365),(945,106394401390617084824395868),(946,869297544769192109),(947,27586980878749665626076606430770404511516331360285),(950,846779546699489450),(951,3186987),(953,240188174981497969877027340313),(954,262470491963684848499740205066),(955,2629935),(957,3481903),(959,9150269686871960772624),(960,3186995),(963,129204025663563),(965,2892087),(966,16624574910307145563291670),(969,3547447),(971,436899197472727065),(972,932341339932188702),(978,4169432579004432842800),(979,14647165200672710262850),(980,2515308503280075497729613917339700),(981,3318087),(982,1035908187906162790),(983,1089951383434608754),(985,15052993570294320398402),(986,1080944184179867760),(987,8264843986837359870045),(989,2951834876848101343246),(991,9335137963375833579550),(992,3514703),(995,1139539913106481325),(996,96722736412686113875361809),(998,596757225045801650684908077250),(1000,8892357580805304238225),(1001,3383643),(1002,73145878804388978780282937),(1004,1116972981198831736),(1008,73148276935174950690168919),(1009,1053922586415644778),(1011,2040035),(1012,4103505916690493054526937070523963172245274690),(1014,62476231120297846563851675032787419202),(1016,31435871654542306642878486),(1020,72542670417323005469589663),(1021,2398346971950243594254),(1023,1859767),(1025,279807093454510086037289779217),(1027,1089977223232765968),(1030,72846488039968137544212536),(1031,14757953769650516557876),(1034,9334921798841869369497),(1036,8929066404872709161106),(1037,4316799350066922192914),(1038,11437373169657520209951),(1041,1090000867430719627),(1042,122408203798455938494070850),(1043,9335151511563211866289),(1045,1288072926217846801),(1049,623996742093032377856596467912),(1050,13577348635934461657136),(1055,1585333595798167632),(1057,788223404620898439),(1067,9150548933144977547322),(1068,1067478468093370536),(1069,4169450602750334599185),(1076,139104462545035),(1080,134700644655253),(1088,1026919683100868776),(1089,4169432588351825379376),(1094,1085496717645291693),(1095,9298086840439994327101),(1096,1139543212648169641),(1106,74055635544820856545615919),(1107,1585335794821455960),(1114,5132048864036631384058825353732143),(1118,138550948593688),(1125,73449401725068867697614982),(1126,11806425149669825175577),(1128,819735405792378934),(1130,102264380407942),(1132,864790096045736000),(1133,9150427321111833264248),(1134,927821796849270862),(1135,436899193714581527),(1136,963869287847886934),(1138,80273610948698),(1140,1008886590141939808),(1142,8633918497494601515146),(1144,1445717610041311280),(1146,4169450593402942357552),(1148,282270278373146871828672757766),(1150,4464634531228745654297),(1152,1135006073687965820),(1154,1612416774937829414),(1157,2398328957551734112270),(1161,9335061411529963667552),(1162,5132063721132041249219137427275970),(1163,12483739702),(1164,57128644878783260614418486),(1165,1139547609687875765),(1169,138550679658550),(1189,13825949774),(1190,8265105217604838694970),(1196,16913350842),(1198,72846193301955953345216706),(1208,995394484165582994),(1210,869297543829495962),(1223,130881457249631660283256854),(1229,1080980472493310064),(1240,15705161806),(1259,1982698),(1273,1035926881885814886),(1275,1917157),(1283,7121285487298574753916),(1289,1441218405574451217),(1292,9298167937122211668057),(1295,138554573144176),(1297,71635164107590728847581198),(1299,1080969475833340078),(1300,864786795631353905),(1301,16242229475),(1302,8929070911221921120426),(1304,116560246309013),(1305,68915671611061580860604555),(1306,3383655),(1307,2941249),(1308,3383583),(1309,2629919),(1311,1612416766616059942),(1312,1616818657659502606),(1313,9150621011627119288416),(1314,9150621011629736509529),(1315,69518842983037269615321177),(1316,3088695),(1317,106394622792125097779667036),(1318,4746613740603850056077746822660248),(1319,6420237140058287759494),(1320,103366643605651),(1321,1058459725644046478),(1323,3547457),(1324,194068164837424),(1325,197366699720752),(1326,873804443132747949),(1327,103366643826715),(1328,3449209),(1329,36574175471422335386845231),(1330,1445722008624889912),(1333,1585329197751697425),(1334,8264979067335235330075),(1335,3383599),(1336,3088671),(1337,207264452149336),(1338,36574175471427284195803161),(1339,4464634536726706651192),(1340,13872496542763753201752),(1341,29319808829440772280672285),(1342,279803768724178321057532600345),(1343,34155733468823774910734358),(1344,16644522104),(1345,12483543070),(1347,193528073035868),(1348,3579064711049407315990),(1349,4612122915974116933661),(1350,16107651184),(1351,15436562534),(1352,8855473062466563088465),(1353,8855148803293056737310),(1354,3427974836415235819003942357270562),(1355,4464634531777360625712),(1356,3481959),(1357,15839617219),(1359,68916778559838786648817806),(1362,3547423),(1363,238046348001294),(1364,1058448728514674830),(1365,2515288693821595256373964144181282),(1366,11142297321521979711530),(1367,8486466158036507517062),(1368,648580475258617937),(1369,1441214007528063023),(1371,2482463),(1372,10551947485560669921311),(1373,15033909344),(1374,1585329197751664657),(1375,1917114),(1376,1116992773347090489),(1377,12987471685631076999248),(1378,124523824041332732282282032),(1379,8965991420966902775942),(1380,932354531118497878),(1381,1013423728900579470),(1382,11437526296992653131814),(1383,3023207),(1384,1085491219147604103),(1386,1523837),(1387,1771099123350428139534),(1388,1288059732078305294),(1389,139104596893867),(1390,1139543212648366288),(1391,1445681871819423758),(1392,1771099121151404851214),(1393,1139543212648317130),(1394,3935250505580004629115792775176214),(1395,2398346971950243561486),(1396,10551947485560401289245),(1397,963850593868234838),(1398,1288079523287638030),(1399,3514721),(1400,2892097),(1402,3579082725450198777904),(1403,3481935),(1404,24181431311148993462222862),(1405,3579078221848289452046),(1406,29319845686869334409003022),(1407,29319845736436971480891418),(1408,2064570),(1409,707150362641645626),(1410,1134987379708313724),(1411,76472970819354333076381890),(1412,9335079445721964413122),(1413,716150961873731630),(1414,5866722219609308217422),(1415,11437814539463432650783),(1417,3383607),(1418,4464634531777360658488),(1419,11843201539279130247199),(1420,2398324453952576495638),(1421,2810167),(1422,23878351220449002249248790),(1423,16980418780),(1424,3449175),(1425,1292580927314640918),(1427,3383639),(1428,3088727),(1429,1697905443869343766),(1430,10588822942266880737311),(1431,2398346975798534291481),(1432,1292563332980850710),(1433,7896026205551691227270),(1434,26599578080273431238426646),(1435,1139544862318485692),(1437,9150593984536427307062),(1438,1589819052812550214),(1439,29319845722928921377816598),(1440,9150593972441799458873),(1442,9335174003719671251113),(1443,932341891634380959),(1444,14315123807345938333762),(1445,1139516821147631770),(1446,16980418748),(1448,1589797059895279630),(1449,842260551895662682),(1451,842269348257251467),(1452,1062978718233223343),(1453,932341340804694166),(1454,76473450295073266436792473),(1455,1094504467595583658),(1456,2398346971951317434382),(1457,3383631),(1458,1508772402132869200),(1459,68010231755555856700014646),(1461,62871780463815627174445190),(1463,2941271),(1464,1035945575462789254),(1465,3247018808625449869326),(1466,1139543211641249949),(1467,1040432130981970062),(1468,1134992872366907451),(1469,13208413754460270542886),(1470,2398328957551734079502),(1471,932325396946477102),(1472,1117027414004408500),(1473,842269899086766219),(1474,9150670557827942449320),(1475,869297544702107818),(1476,72543814295617704243101838),(1477,3481969),(1480,1080987070167130256),(1481,1441187618644942865),(1482,34156139369243293977493518),(1483,7084382987553988771984),(1484,1035877396009836583),(1485,1035927975893524519),(1487,103366642786347),(1488,113812742193233),(1489,7651246166),(1491,102816753819802),(1492,31131869222130632009891854),(1493,2028448957264014187361744988487686),(1494,2028404384168011861222355525255174),(1495,6899798441129872670736),(1496,13872496542762679066649),(1497,85221748457502),(1499,136905438937174),(1500,16711041110),(1501,136355750281302),(1502,8053997654),(1503,7651115062),(1504,2398346971951317467150),(1505,4464580488031405129753),(1506,121509860958346),(1507,1116998270905163831),(1508,113808983597127),(1510,13872496542762075086873),(1511,13208332681418425950255),(1512,74962293200719307437891782),(1513,139104060145781),(1514,129207784136843),(1515,129207784259693),(1516,129207784038539),(1518,11806461178466844139537),(1519,111225640025575111036100625),(1521,1139543212648317098),(1522,2398346971951317467174),(1523,1103505068840812700),(1524,1058448728581857422),(1525,36574175493948579860906031),(1527,1139544862318485724),(1528,7084261359569871495198),(1531,1288114711418036255),(1532,76473524289237686672859340),(1533,34154552728568326877552662),(1534,2398346976349900914710),(1535,139102986346675),(1536,103915594293390),(1537,96218677321870),(1538,846779546229530781),(1539,7084346957107501006992),(1540,8855473062466562695215),(1541,1085481323139809415),(1542,1292595222710714416),(1543,911200341589544643311241584688),(1544,1085497268072218825),(1545,1080977169931051089),(1546,1855617744771940408),(1547,1013416029633888280),(1548,1085491220020134095),(1549,15680241428789941633041),(1550,1139544860908855483),(1551,34155069282441685553725471),(1552,7416487435123968778406),(1553,1053937981860438159),(1554,1080969473349263407),(1555,1288077325875011610),(1556,1085492319867273425),(1558,3449191),(1560,8855301946026721869968),(1561,74962293209726508034818248),(1563,114912589373578),(1564,124528694463666546408955960),(1565,8412710712440109154446),(1566,1540340479873966102),(1567,13872496542762007986201),(1570,1058442130840731787),(1571,1085491219147604166),(1572,8892357587952331268290),(1573,1094477526070542490),(1574,139104060383445),(1575,9039899997201130422428),(1576,3579082729848245289008),(1577,1058448728716075162),(1578,1661890391416995919),(1579,1058448728715944075),(1580,13208413754460270772294),(1581,1585320401323089945),(1582,170978420654128),(1583,72846488431799447537066040),(1584,6715263390866586460175),(1585,6715398548333900587023),(1586,4464580488581832212536),(1587,15704965174),(1588,3247018815222519644182),(1590,3579082729845963309078),(1591,1288077324264357913),(1592,2066283061724846407694),(1593,1441220604597829661),(1594,1085497268072095913),(1596,8486322025807343861928),(1597,3579064714900986707990),(1599,8412728726838417309849),(1601,134702725243050),(1602,34154552728566677006180377),(1603,114363102093451),(1604,1139544312227045589),(1605,4169319985712931749905),(1606,138554170064950),(1608,1139543212648243401),(1609,1589814654229102662),(1611,1544765462205054998),(1612,9335169527061703041229),(1613,1396214294534086678),(1614,1292563883072307222),(1615,2066283061724846440470),(1616,1139540462862344379),(1618,4464548965583463874585),(1619,9335137998013738647697),(1621,8670902062582504743057),(1622,111225640025577860218232911),(1623,3247018808627060531226),(1624,1585333595798102089),(1625,626470506330048875623198916802),(1628,1139544860908806301),(1629,1002758937318736161087940681743),(1630,102816485294234),(1631,65289853400927223210492040),(1632,132506990280809),(1633,106115489013809),(1634,235859270705244),(1635,819754099772031030),(1636,1288077325875011598),(1637,12618009843415447429145),(1638,911200341774156197037389709401),(1639,3514711),(1640,7158129430352400441490),(1641,5030636797278768260128403947790401),(1642,557137701925101506208675774598),(1643,103674724075314193145274424),(1644,26296534923594534450774047),(1646,1139543212648267957),(1647,1062978719844114637),(1648,1445717609303179343),(1649,36574175471427284195794969),(1650,1139540463198052540),(1651,4464634540573453680696),(1652,1022419930287661190),(1654,15201080974476223193168),(1656,931043344219167655751412547668),(1660,1585329197751664719),(1661,299610809352784943350660063249),(1662,36573585126071831024336951),(1663,9150454359204419666040),(1664,7627032798534148582955071864234054),(1666,12618099930801560543254),(1667,1441220608087564344),(1668,76473192009122789901680778),(1669,1139516821147566234),(1670,1103515515208163498),(1671,1585335794821431325),(1674,123616354638624696635285538),(1676,76171182131326297667141807),(1677,1058449279075868826),(1678,1058449279075852442),(1679,1058452027854921882),(1680,132506721845329),(1681,596758131740044746872449204366),(1683,1288059732078313497),(1684,1139544862318100653),(1685,8855504605810728960144),(1686,1013431426086387854),(1687,71335294353922738880110792),(1688,129205704016046),(1689,8707921672962181816519),(1691,569517707961641409315949715604),(1692,13023910282176974159889),(1693,4169450602750603296816),(1695,76473708761182573084483798),(1696,123160135016604),(1697,112736502093620529255030818),(1698,1139516821147631786),(1699,8486322025257252274310),(1700,114363102478351),(1702,596758434229898198144056254608),(1704,1094477525197996179),(1705,896312544523829383),(1706,1139544860908757149),(1707,936862535235526815),(1709,26297162157915291007500302),(1710,1094478076094881962),(1712,1058470171071824010),(1713,1094478076094660755),(1714,932341891634348177),(1716,1049465169229701254),(1717,1040428282691272873),(1719,103366643761299),(1720,29319698112935438443733009),(1721,968388282986668167),(1723,1103514961828012178),(1724,9335169526511208620205),(1725,1950085030084952078),(1727,8634008580482332352650),(1728,73148276944182149944909911),(1730,68915929865478614002499726),(1731,968361341193633882),(1732,67707557569739948162424879),(1733,9335151502765642449052),(1735,11031603344631304355874),(1736,34154552728566677006131222),(1737,72543814313632103021019278),(1738,1950120765420929071),(1739,1085473625619234989),(1740,1445686270402904102),(1741,56523849801464234482458638),(1743,8486511180284925698087),(1744,8892393607403165786257),(1745,716156463526002778),(1746,1040445877024710791),(1748,129207784546474),(1749,927828394320977935),(1750,16913006656),(1751,16913268832),(1752,13825450062),(1753,16913121358),(1754,12322888959833724805134),(1755,13577312602188029493265),(1756,16913399920),(1757,31133086873890274500878350),(1758,12617969311018801094687),(1759,31132238179530654429159446),(1760,16912924726),(1761,16913317990),(1762,3209985700644520189966),(1763,16912728094),(1765,7600923336362504347663),(1766,1089970077414260850),(1768,8412584591307564245127),(1769,73147133340642768407642226),(1770,564559297937638673671957897362),(1771,837768498281513018),(1772,75264044855604722401665196),(1773,846779545692659851),(1774,7158183480145401471146),(1775,837701418608730139),(1776,9335169527061300076717),(1777,9335169527061367193780),(1778,58035339234529919429312576),(1779,842260551761551502),(1780,4464634536726975152184),(1781,103371643597287042329468950),(1782,1085496716705276043),(1783,1094480267869478976),(1784,8670996648620509708426),(1785,102816753819818),(1786,101716571013289),(1788,76473487157030168680571050),(1791,1139539913509134509),(1792,1139539913509036205),(1793,842269349196808334),(1794,1139547611231781052),(1795,9150670557278186635437),(1796,1116976276981891161),(1797,72846340947976033335263408),(1798,36574175471427282584936465),(1799,1008908581582118970),(1800,3579082724901046837265),(1801,1139543212648366256),(1802,788217355763310608),(1803,788217356300238983),(1804,846779545692659855),(1806,7600878270131204579382),(1807,9335151511563211866284),(1808,626471413208682846405227020459),(1809,626470506330030859573341421744),(1810,8670987641421523443850),(1811,1058470170803527855),(1812,614092012926716688527108096178),(1813,9003105606939358675099),(1814,36574175493945280184918033),(1816,8892141388779454971934),(1817,76473265980763713637466300),(1819,13577348635934797389872),(1820,1058460275534078091),(1821,139104060121269),(1822,134705611301043),(1823,1139516821147680944),(1824,16241639454),(1825,15704768542),(1826,1139514620849135674),(1827,1139547610761617589),(1828,128653329915932),(1829,72846193360509896266252482),(1830,97025631923314147166126128),(1831,869297544030929050),(1832,9150422813659485626426),(1833,8670811988390866796691),(1834,9150404799260976144438),(1835,74959009283906837427200087),(1836,1117015863091470423),(1837,1117015867252736089),(1838,1914087023150120998),(1839,8929233021562488823895),(1840,4169432588351825109009),(1841,8892344068353730928655),(1842,127004197142558),(1843,128104850071694),(1844,1053956125748215946),(1846,238046347968526),(1848,31133418919791602235465750),(1849,52896666536813259746492494),(1850,1103511113872875695),(1851,111230510447942460804562992),(1853,8892199938323725557814),(1855,8855364996965891448886),(1856,76473487400253688770855081),(1857,7600878300365559554063),(1858,100949106403997718168330257),(1859,15235178663),(1860,5132063721736688653471193010454680),(1861,9335169527061702738093),(1862,74960522106096258035064984),(1863,7121262955002826727478),(1864,9298086833846011830353),(1866,1139516820879220912),(1867,108202698242195238399959087),(1868,114912791191690),(1870,9298194954321929101383),(1871,579425459516324627911827079302),(1873,70730646913613844503167147),(1875,1085481323139948679),(1876,8265069165717538734161),(1877,9150675058121249792105),(1878,8412584591307564245134),(1879,1116991675178483832),(1880,711654513434615946),(1881,8892272009660182266008),(1882,7600770212331275804806),(1883,138554170409056),(1884,111230326070529735120338992),(1885,1089957431218159640),(1886,9335137998014611202235),(1889,124806650757288),(1890,8412557571359201657000),(1893,7490224873471770607772),(1894,9150548930945954291766),(1895,13872496542763753201720),(1896,8670843516337842946223),(1897,3166841946425577600608726120151796729356886022),(1898,123615100178952994481725446),(1899,6789226075724801294471),(1900,14362820694),(1903,1089933786348920879),(1904,68915893003520062491336849),(1905,12618036865013211848726),(1906,846779546565165203),(1909,9298240006267967250602),(1910,8855148803289835233310),(1911,138554169868318),(1913,8671010152272834715817),(1914,8486430102296889712670),(1915,1139513522210095258),(1917,1026919682631098536),(1918,792729753094529159),(1919,8486430115490425069607),(1920,7895918111459421577231),(1921,9150620988537844391975),(1922,1094476967924981783),(1923,12322780866295170981919),(1924,100949106358957323512569887),(1925,11437373169657520111647),(1926,10588822941716789379103),(1927,36574175471422335386771481),(1929,1441214007528095791),(1930,3210026233041032364057),(1932,2914801762269296582678),(1933,1288072927291629590),(1934,9150666047630171045977),(1935,2398328957001978265617),(1936,8855301948225745174700),(1937,227051231723542),(1938,792729753027199111),(1939,1288055334031802385),(1940,68915671611059932532818076),(1945,747805852612901954708832616486),(1947,14905527722240192970804),(1948,123617129618052973334986786),(1951,932341891634380939),(1954,8744815151213861757070),(1956,1139539912234213546),(1957,1085496716705767594),(1959,1396207697397170198),(1961,96768768655375),(1962,1292595221972615247),(1964,11437733493362508881970),(1965,117570471175457090184601610),(1967,9335137998015349260457),(1968,7674777879852872949902),(1969,8597218666330316988586),(1970,13023667059206975119382),(1971,13577312604388260708369),(1973,1139547611231649980),(1974,36574175471427284128694297),(1977,117581244339748101828427814),(1979,122406174417886809864421391),(1980,1139544311153205436),(1981,1139543212648169648),(1982,1089957429137047568),(1983,71633319433196003417063471),(1984,1085495068646301872),(1985,1771099123350428106766),(1987,97025631923314147165863953),(1988,76473561160204537420161218),(1989,931043344219167655751412285492),(1990,5030634340139770394386162236645518),(1991,138555109081195),(1992,138555110015096),(1993,2064618),(1994,1441218405574606903),(1995,9150404801458388541468),(1996,16913465464),(1997,1982589),(1998,2064626),(1999,1135043453593067613),(2000,136355146342520),(2001,3209985700643714883610),(2002,9298276008673284546680),(2003,1734183115005848895502),(2004,138555110080632),(2005,1116958684795871261),(2006,1917111),(2007,932341891634348167),(2008,1771099121151404851217),(2010,188030850195478),(2011,129205167022126),(2012,26296165934664916056399886),(2013,7158129427602614665262),(2015,1441187618577784849),(2016,3209985700644520189978),(2017,26296165934664916056399889),(2018,932341341543014539),(2020,108202661326189092844003375),(2021,65288746528713412862705809),(2022,842268248410013742),(2023,932341341542989959),(2024,767579348133044891700750114838),(2026,3210026235790281293849),(2027,842269349196734606),(2028,138554169819160),(2029,450657932477955240280648253454),(2030,16912678936),(2032,16241918016),(2034,68915413320611903885770907),(2036,111230326070596805665177648),(2037,13960339651),(2040,136126905203972540194504757103782497804303),(2041,8194885798074592952549515871928349),(2042,1053939631262097546),(2043,596758433196515690610768224312),(2044,289712426013869455805281026054),(2045,15704752156),(2046,9039899958162292932664),(2047,128654941454504),(2048,15705309280),(2049,9335137998013738590353),(2051,4169256925423617753102),(2053,16242032718),(2054,15705047104),(2057,9150404794861318774800),(2058,13023946287331674546193),(2059,96723215973965195295293487),(2061,13577312604388730609711),(2062,34156139337732942140547119),(2063,100949475365900790123339790),(2064,1134986277444886544),(2065,8265136755452319170704),(2066,711654513434574991),(2068,1288072926217814033),(2070,130881457393760044109258766),(2071,16108044400),(2072,123314123386407213708361757),(2074,16912613392),(2075,15704653840),(2076,8634040080387332194393),(2077,4316911943906366947368),(2078,12886425664),(2079,106691504047167206748184593),(2080,206716307021912),(2081,963870381855465495),(2082,26296534905579585715617823),(2083,9335142476323255894044),(2084,86871888846983),(2086,4169432579004432842769),(2087,864776896872423488),(2088,1103507265045233832),(2089,6863008500583537827867),(2090,113643491624268673533354039),(2091,13208332681419566997542),(2093,1116942189973676087),(2095,74960116241692341310070841),(2096,702640713217318928),(2097,626468692683038006252437831874),(2098,93698687838172068329078806),(2099,1585333595798208537),(2100,138551351525440),(2101,1026919682966642856),(2102,1049464069583937707),(2103,9150269686874108518416),(2105,106114751733806),(2106,1139535513248047272),(2107,136355146842232),(2108,128655343992862),(2109,16644915320),(2110,15705358438),(2113,1080963428250927248),(2114,9335137974922652352681),(2115,138553498271835),(2116,1139543209829400749),(2117,12483493912),(2118,1982650),(2119,16241590296),(2120,98967590600794),(2121,15704719384),(2122,16913031354),(2123,1013396787307986972),(2124,8855473044873370263623),(2125,9150512885652569923662),(2126,12987588777571517210712),(2128,102266662387880),(2129,9150422813660022513722),(2130,8486466127797655748697),(2131,1288055334031769617),(2132,8744265651028440252433),(2133,9298122867041077305433),(2135,927820694115704847),(2136,7083986621301373788185),(2137,8892357570357997478059),(2138,31133086873890275574669337),(2140,71032730677460326423969948),(2141,8670811988390934077609),(2143,7600743172038122463310),(2144,42041886283445289423724593488393019563),(2146,69520134529876093897367686),(2147,9187325328253854843050),(2150,9335137998015013961932),(2151,1116998272919207993),(2152,4665464298171224442130085615886358),(2153,9297807599670978142223),(2154,10551893424771076136977),(2156,1080977166776877137),(2157,2066283055127776673814),(2158,1139543212648112304),(2159,8855364983771751915550),(2160,11807033199947460124720),(2161,10551947467966604615705),(2163,31132238202052500923998222),(2164,8486322008206566809616),(2165,73450656103665879947215002),(2166,10551893424772149927961),(2167,74960522092585459421347997),(2168,7158178969948368552070),(2169,96721223748140282277273656),(2170,106393073049398993081827392),(2171,8855473083357954695207),(2172,72544035498842526474166311),(2173,2398324453952576544793),(2174,128658296324187),(2175,279801047644856420970621222932),(2176,31132754692872166214721561),(2177,614064203131328508985445318712),(2178,1139516821147435051),(2179,299605367821352953635127107606),(2180,626472622171607642005485142204),(2182,1292595219824869423),(2185,1932092624492609558),(2186,529900603209179365515435851790),(2187,569517102317950776764696772622),(2189,55009445458627964172443662),(2190,71032730677460326759514268),(2191,1089998111067873369),(2192,2515288693821484652492157908172844),(2194,12322785372643577421855),(2195,1585320401255915597),(2197,626454483561325360477209296944),(2198,1771099123350428106769),(2199,8928940288138948984946),(2202,8929264529717450252377),(2203,9187505471138766872729),(2204,1058448728514699406),(2205,1058448728111824942),(2206,8929070911222122463402),(2207,9335174025162094452920),(2208,15839289450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e741f08c830e1d 0x2f7c3b342afa11a 0x2e2c1fe8bdd1426 0x29ac3f287df14ae) (w 0x29bc0f3889d0b46 0x23dc42784d7158a 0x334c19fc8c513fa 0x2884157826104f2)) (q (w 0xc7c66e891b1436 0x276c4eb8f9d211a 0x13c76f805513d6 0x27aa157c8c50222) (w 0xd5e088805519a6 0xf342e4872508e9 0x2f9457784930792 0x2ab410d877d14de))) (q (q (w 0x168c35c8bb9127e 0x79c35a889d141a 0x27f44ce88f71f3a 0x3b7c02a89eb13b6) (w 0x172a1bbc111009e 0x2e2c57786692242 0x1e943d087a30c2e 0x135c0fe83751566)) (q (w 0x28841ab884f067e 0x18c47ce8f9b06ee 0x1544f589db133a 0x2314088804f1dbe) (w 0x3bec11d827904c2 0x275c8468271055e 0x168c57a433f93fe 0xf041f2889d06ef)))) (q (q (q (w 0x193c4488711097a 0x9c477d833f1436 0x27fc4eb8f9d211a 0x3b7c02a89eb13b6) (w 0xcfe1578111009e 0x224444e84bd06ed 0x1c446e683c107ca 0x3e74846864f0f8e)) (q (w 0x1544f589db13ae 0xdde088804f1dbe 0xd5a21cce771f39 0x10e426b884f0d72) (w 0x2e2c1fe83c1145a 0x27ac3f287df14ae 0x4440278edf00aa 0x286c19f908d118a))) (q (q (w 0x172221cc2af06ee 0x22742d18bb91b02 0x213c71c835703ce 0x12f426384d72016) (w 0x27ac4ed89d71f3a 0xddc50d88c500aa 0xeea157c439055e 0x172a1abc3e502fa)) (q (w 0x22742d18439055e 0x4234462833f06ae 0x1544f589db1f3a 0xcfe3348a1a855f) (w 0x61c3228ded0c96 0x42341dd8d6f1d96 0x193c19f435793ae 0xf041ab433f8c96))))) (q (q (q (q (w 0x213c52b8b8b07fa 0x172c04787e50fbe 0x62c0d28edf15f6 0x44402785a309ea) (w 0x1544f582af13b6 0x147c0738baa86af 0x65404a80990922 0x1d3457681a9032e)) (q (w 0x1e6c3ce84591472 0x5b42d183fd18a2 0x412464387ae81cf 0x39c1e083bb1ade) (w 0x168c27a8357097a 0x267447b908d0316 0x13c76f89db13fa 0x27ac15781a50222))) (q (q (w 0x111c4e4435780aa 0x1664043853f0972 0x28e43e981ab0352 0x272221cc53908ee) (w 0x12e442784470fc2 0xaaa220c087011e 0x1d541ea877b047e 0x110456b81ab0506)) (q (w 0x10e43cd83ff0652 0x23dc84683a31f36 0x13d444e8edf13fa 0x8fe02a89eb13b6) (w 0x6a404788df1ef9 0x17243f28aa50492 0x35bc0b287af047e 0x27f44ce88f70776)))) (q (q (q (w 0x276c84683e51dbe 0x2274434805513d6 0x44402784bd1f3a 0x3e7211fc357055e) (w 0x1c4419fc9d7067e 0x8fc2e587df1716 0x27ac088804f1dbe 0xd5c44e83e500aa)) (q (w 0x3aea11fd08d1f3a 0x213c0d485cd02ae 0x44ac4018aa515de 0xcfc50d880b1012) (w 0x275c388864b0c9e 0xabc088804f1dbe 0x22741f2805513d6 0x55e8468f9d06ae))) (q (q (w 0x3a404a80990e29 0x1e7c51c87450356 0x423c02d84670f36 0x13444278b49039e) (w 0x1c443278a1b09ae 0x27f44ce88f713ae 0x27ac1578111009e 0x42347ce83e500aa)) (q (w 0x16740ab85c300b7 0x27ac4ed85910b3e 0x55e1ab889d00aa 0x213c0e78e5f176d) (w 0x193c50d84d70876 0x28d457785cb0e22 0xff4628879b0f46 0x22741f28157047e)))))) (q (q (q (q (q (w 0x18c47ce908d06ae 0x4440278edf13ae 0x30820abc05513d6 0x12cc218823901ba) (w 0x18f43548539096e 0x44dc388870f0caa 0x32145f288790782 0x24fc88f8a0d0436)) (q (w 0x3e7448d86b91b9a 0x13c76f899f13fe 0x42340ab827104c2 0xabc08889d71436) (w 0x107211fc05513d6 0x272452b8d7301fe 0x10ec2ab91350fea 0xfd4318823f1442))) (q (q (w 0x135c42784bd009e 0x286c263900b13ae 0x8fe02a89eb0222 0x92438880871e89) (w 0x172462887e50782 0x168c02d889c86af 0x8fc1ab85910b3a 0x286c26684c72016)) (q (w 0x267447b89d71f3a 0x13c76f89db13fa 0x1544f582af0222 0xdda02dc4bd02ae) (w 0x8fe4eb8f9d19ba 0x411c388405b80b6 0x202c2e5833f0b46 0x276c7ce908d0fca)))) (q (q (q (w 0x27ac088804f1dbe 0x50a1abc05b00aa 0x10747e585570282 0x14dc2e68dcd1442) (w 0x137457786ad0d52 0x12dc404887901b2 0x195431e833f08ce 0x213c80587110e1e)) (q (w 0x11b4043809d0782 0x295c396824907fa 0x8fc50d805b06ae 0x55c130827904e2) (w 0x4440278edf055e 0x275c7ce908d07ea 0x27fc4fe899d11ee 0x16e02a89eb133e))) (q (q (w 0x6ac0d480890ac1 0x754720908f109e 0x168c44e81bf03a2 0x172c2e685910b3e) (w 0x23dc19f880915de 0x27ac4ed89fd133a 0x16c7f08ca100aa 0x2efa044d08d1f3a)) (q (w 0x3904847879721c6 0x7540e481db113a 0x276c04484d7109e 0x3af450d805513d6) (w 0x3e744eb805b1fc2 0x1adc21d4089a11a 0x168c3cb85c91392 0x76c44e8e41211e))))) (q (q (q (q (w 0x135c42781d50392 0x30b45c587db0cd2 0x2243a987551472 0x1544f589db0c62) (w 0x3af450d8ca10c96 0x3e744eb805b1fc2 0x201c44e4089a11a 0x37a453b85a309ae)) (q (w 0x37345a28a210ace 0xd7c1c9833b211e 0x1a6404482c10812 0x3af460e87c71436) (w 0x423402d8fe107ba 0x27ac4ed89d71f3a 0x1dcc49f405b80aa 0x423c44e802902da))) (q (q (w 0xe4c0ea8e41009e 0x10240e48ed106be 0x276c4cf908d07ba 0x213c041805b0b36) (w 0x12f47bd8a1b09ae 0x275c02a89eb1f3a 0x3b7c655891e8113 0x213c80580891fc2)) (q (w 0x3dec50d84d7098e 0x275c7ce908d097a 0x366160805513d6 0x37343218d6b1455) (w 0x3b441f083e30e12 0x3902088c99f04ea 0x213c0e48ba30f2e 0x384c50d82cd14ea)))) (q (q (q (w 0x276c5a2825d1442 0xe4c847835f01b2 0x27ac014913d04e2 0x3f841ee840900aa) (w 0x16c088804f1dbe 0x42341608f9d13ae 0x438c0e488c48287 0x66c166889d109e)) (q (w 0x10243738ba71436 0x37320abc2c107ba 0xe4c84781570286 0xa449f913d04e2) (w 0x3b7c7f083dd0812 0x1f945528111009e 0x423416080d90b96 0x27ac4ed89d71f3a))) (q (q (w 0x36602d859b00aa 0x50e3ef8b8b067d 0x2245a285cb1bc6 0x1544f58f9d211a) (w 0x82406c805b0b36 0x27ac0a185ca82af 0x36402d859b00aa 0x390421f84728287)) (q (w 0x213c25b8087015e 0x402c0a184bd09ae 0x193c31e8a1b203a 0x275c7ce908d0c96) (w 0x166c02a89eb13b6 0x98402780d900b6 0x12646a48ad6847f 0x35042de816d1c66))))))) (q (q (q (q (q (q (w 0x423427a843f113a 0x276c4cf89ff13ae 0x3642cd805513d6 0x1c342998261009e) (w 0x34ba157c05b1f3a 0x3e740f38d410fce 0x1544f589ff13ae 0x1ad451541e780b6)) (q (w 0x23140f38bc50c82 0x378c4eb8279055e 0x1c342998209211a 0x79e02d8f9d047e) (w 0x16c08881571fc2 0x55e4eb908d1f3a 0x2e2c3618eab0cd5 0x172c72687df083a))) (q (q (w 0x166c02a89eb1f3a 0xcfe1fa80d900b6 0x213c1578cd31189 0x1544f5833f09ae) (w 0x38ca19fc23f009e 0xcfc50d8f7b21ba 0x4444cf823f1c8e 0x55c77d8f9d00b6)) (q (w 0x27fc4eb908d04e2 0x2240a18e3a847f 0x3bec11f8fe10812 0x9c44ff8f9d02ae) (w 0x397a044c9d7211a 0x1b245de81b9225e 0x3dec4628a1b0876 0x2bbc2e584bd01ce)))) (q (q (q (w 0x21c3cd87a3146a 0x3f846cd83fd18a2 0xf741d983af113a 0x9e404483c107ca) (w 0x27f44ce88f70c62 0x166c02a89eb13b6 0x16c088804f01b2 0x2268468f9d13ae)) (q (w 0x3dec50d809f0875 0x28d457785cb097a 0xff4628879b0f46 0x18c47ce83c10e12) (w 0x166c02a89eb13ae 0x39e04480d900b6 0x42340abc6b91459 0x2bbc21d85c8847f))) (q (q (w 0xcfe3cd87a3146a 0x61c0cf80ab01c5 0x3b941dd80530f5e 0xcfc233841d10f2) (w 0x402c71c823f19a6 0x373426b84c7109e 0x12f47bd80831436 0x166c02a89eb0c62)) (q (w 0x275c02d8111009e 0xfd4044908d1f3a 0x92c1ea408381ce 0x286c334866b051e) (w 0x10c4194818b21ba 0x14cc1fe83ff0b7a 0x1c3452b8b8b0932 0x50c3f287df0c8a))))) (q (q (q (q (w 0x3e6c07380830b96 0x42341d189d71f3a 0x267c4ff89fd11ee 0x16c2cd805513d6) (w 0x172041c08901b2 0x42347ce80890286 0x834104849c81cf 0x2ab41418460833f)) (q (w 0xcac53786b5141a 0x21e432587030aea 0xff4233805d083a 0x27fc4fe86310746) (w 0xc7c02780d9133e 0x16c088819f127e 0x131c8058f49211a 0x27ac1fa808301ce))) (q (q (w 0x2244eb8f9d00aa 0x183c89e86e2863f 0x391c2a0864b0cce 0xcfc5c58aef0d56) (w 0x39c18f87a10f46 0x1544f589d70c62 0xf8406c805b0b36 0x3e740448083033e)) (q (w 0x43741c140e7a11a 0x39c50d819f9ef6 0x3e74846808307c2 0x44f2041c9ff13ae) (w 0x3f841ee84090052 0x44402780890106 0x27ac4eb8f9d211a 0x12da041c05b00aa)))) (q (q (q (w 0x402c0e480dd1d96 0x12f426b84c7109e 0x193c0a1819b1436 0x27ac4eb8a2d00ba) (w 0xf74041805b00aa 0x42347f08f9d1a16 0x2e1c6e9891e8113 0x27ac6b780890052)) (q (w 0x3f841ee808300aa 0x472044cf9d211a 0x1f946f1872d155a 0x213c26b8a6b0286) (w 0x145477d8a1b05de 0x36402d859b13fe 0x9847ce83dd0106 0x13c014893f04e2))) (q (q (w 0x42344eb808904ea 0x39e7f0805513d6 0x423c1b885671bd1 0x1a6451081db0223) (w 0x16c2cd84031c8e 0x13c014893f1f3a 0x42344eb808904ea 0x39c7f0805513d6)) (q (w 0xbd421f8e40823b 0x402c25b8087015e 0x18f40a184bd098e 0x3e7433182fb023a) (w 0x36402d805513d6 0x13c1388fe10106 0x42344eb808904ea 0x442073c0e70412)))))) (q (q (q (q (q (w 0x28844628699038a 0x193c0b082af0806 0xa449f80e71436 0xf740448275009e) (w 0x275c7ce908d1fc2 0x16c2cd805513d6 0x28843ea86188113 0x1a6429986ab0fa2)) (q (w 0x79c38682f71df6 0x20c02d899f13fe 0x3e74327808907ea 0x331444840e793ae) (w 0xf841fe8efb0f46 0x39c46241118782 0x27fc8468111055e 0x16c2cd805513d6))) (q (q (w 0x275c327808901b2 0x15dc3b140e79f3a 0x1ad43198a210782 0x2f8c515805d1d86) (w 0x1544f5908d01ce 0x22406c805b0b36 0x39e7ce89d70c9e 0x213c2f184771c21)) (q (w 0xbb4745888d0ec2 0x3e7484680e707c6 0x27ac4cf89ff13ae 0x20c02d859b00aa) (w 0x39e027808907ea 0x9c46f08657013d 0x27e4eb8f9d211a 0xbe40f38a27047d)))) (q (q (q (w 0x20c1fa80e7013e 0x153c37141118112 0xf041f28c4f18a2 0x27ac7ce908d0222) (w 0x36402d859b00aa 0x27c17c825b1e42 0x20c04483f501ce 0x1e8c19f872a8223)) (q (w 0x3fc0e79048823b 0x21e41dd86c319a6 0x10741e0837b03ce 0x288408e83fd07fe) (w 0xbfc04f82f90222 0x423402780e71436 0x1544f589d70c62 0x20c06c805b0b36))) (q (q (w 0x64a04fc08907ea 0x127415282df0336 0x4741ff836b127e 0x166c02a89eb0c62) (w 0x22404180d900b6 0x346c7ce8de11442 0x42344eb809f04ea 0x193c02e8de281cf)) (q (w 0x9d47ce80e71436 0x39e84689d7013e 0x373408e82e11435 0x39c1e083e107fa) (w 0x18c47ce908d1bc2 0x166c02a89eb13ae 0x22404180d900b6 0x12747b040e7813e))))) (q (q (q (q (w 0x3f5c16f80ff9552 0x29ac805884f0162 0x9d40418f9d0636 0x12f484689d7013e) (w 0xff43d18aef0b96 0x1544f5808901b2 0x1a2088c05b0b36 0x44450d80650c9e)) (q (w 0x1e8c57785cb097a 0x275c7ce908d07fa 0x16c2cd805513d6 0x39c04f808901b2) (w 0xb6c02e862880cb 0x9d47ce864f05c2 0x1eba034d08d13ae 0x208c5158bc501de))) (q (q (w 0x22613a864316b2 0x402c16f8b7f01fd 0x12f426b84c7109e 0x286c04486570286) (w 0xf0468d8d6f00d2 0x27c151827500ca 0x27ac4eb8f9d211a 0x156041805b00aa)) (q (w 0x192c4e78d3914d5 0x2ffc02e81df0b36 0xb041718dd5108a 0x2d747688d6f13b2) (w 0x26244e983dd1a8a 0x62c2de405b84ea 0x92c38683d50a66 0x19a4335864b051e)))) (q (q (q (w 0x128c53587df1716 0x135c2e083a30b36 0xd646f840658652 0xc046bb913900de) (w 0x194041c7c70e1e 0x135c726912b07fa 0x238c4e889d31f36 0x346c7ce805b1fc2)) (q (w 0xb0413a8d6f076e 0x275c768806913b2 0x154377908d1312 0x20c7684065819a) (w 0x9d46b783b71a36 0x35dc35c86b08107 0x9d46b783b71906 0x28b40c481628113))) (q (q (w 0xc041048df504b2 0x28c4044870d0cae 0x16dc2da85b318fe 0x33403289cf0106) (w 0x346c7ce805b13a6 0x3b440348275076e 0x154377898913ae 0x73c6a04065a11a)) (q (w 0x226743911c8107 0x16ec06e81c31552 0x2ffc4e981dd0106 0x211416f82d90c52) (w 0x1bbc4c48ed100ca 0x9d41db8f9d00aa 0x3892032d08d13ae 0x28c6b580839456)))))))) (q (q (q (q (q (q (q (w 0x44e413a82df0162 0x2e2c35b8eb8813f 0xff457387a12086 0x192c5a382d51c82) (w 0x190c5ec8e2513b2 0x95451589d51c26 0x9d415c90bb1ad6 0x21c1e0805b1fc2)) (q (w 0x18a404f88452272 0x3e7403283e107c6 0x154377908d13ae 0x1c141e78eb881b3) (w 0x36a4073c6430c96 0x26244e98a2b13aa 0x1b0482140ff84ea 0x2fc7208ae70d86))) (q (q (w 0x2e2c07f9139010e 0x3f841e083fd0f42 0xb04034825b00b6 0xf8c3148df501b2) (w 0x1bbc032827507c2 0x42347ce89d700aa 0x132c37684a881ff 0x2e2c07f900b0223)) (q (w 0x27643cd87a116c6 0x364160806907fa 0x44e4043809f108a 0xf041f083e30c52) (w 0x1bbc02d8fe100ca 0x42347ce89d700aa 0xf841f1862880b7 0x2762032cf9d211a)))) (q (q (q (w 0x27c709884505aa 0xf7403282551fc2 0x3e741608ed10572 0x9d402a86ef1312) (w 0x1212034d08d13ae 0x19245ec88b7017e 0x24c451590fb1b52 0xae485d8d6b042a)) (q (w 0x423c13a80550dde 0x275c89c806900b6 0x2d8c08840d9a11a 0x3fe3d08b8b0f36) (w 0x18e40b28e531261 0x2f472088e50356 0xa8c8058b0b016e 0x275c89c808700d2))) (q (q (w 0x423c02a86ef211a 0x1e6c07f8a3900b6 0x211489c808700d2 0x276484689d7013e) (w 0x15437780d905c2 0xdec0ab89dc813f 0x27c1fe83ff0782 0x9d402a86ef0412)) (q (w 0x16c847908d13ae 0x1b0c498409f80d2 0x390471286391456 0x1bc47280b9017a) (w 0x1a402d908f010e 0x35bc68d80550dde 0x275c13a809f00ca 0x28ac70040d9a11a))))) (q (q (q (q (w 0xd2a07fcec5045e 0x3fc498836918ba 0xc0c06c8aa9042a 0x3e7404f8065076e) (w 0x9d402a86ef13a6 0x16c847908d13ae 0x1b8c704409f80d2 0x3504315885b0a5e)) (q (w 0x73411889cf1b16 0x66c4ec83dd16a6 0xb8c42282dd0112 0x2ffc0cd8c831be6) (w 0x17432582e51a16 0x35144e98d6f1baa 0x9d44c483dd1da2 0x1bc10281868113))) (q (q (w 0x2ffc0cd8089057e 0x35147688d6f1baa 0x27c7f083dd1a16 0x423413a805b00d2) (w 0x26244e989d71f3a 0x409202dc0550dde 0x1b144dd4069820a 0x48c09289310113)) (q (w 0x420c18e409f9f06 0x36645a80290c9e 0x38fc0ef81db139e 0x3e6c04f908f140e) (w 0x16c02780550dde 0x42341308f9d010e 0x76c84740ff93ae 0x3fc0048a4f013e)))) (q (q (q (w 0x1a468f8d0b04c2 0x13c02a86ef13ae 0x3e74846808700b6 0xa4498409f9c82) (w 0x7647c189cf0246 0x25d413081d1211e 0x16c02780550dde 0x1db489e40ffa11a)) (q (w 0x4467ce908d07ba 0x66c4e788a50e1d 0x27c07f810503b2 0x13c02a86ef1c82) (w 0x42341ee808700b6 0xe344ec409f9f3a 0x200406c83112166 0xaa43be8a6f15de))) (q (q (w 0x211468589cf04c2 0x38fc0e481b3039a 0x15437789d313ae 0xf74043805b009e) (w 0x276207fcf9d211a 0x378c709864b1c5a 0x18a41ca825d13ba 0x21148478d1f139e)) (q (w 0x7140d98407039a 0x15437789d70392 0xcc47ce908d07ba 0x384a04fc09f01fe) (w 0xb3431489d904ba 0x7240d988451a3e 0x13c02a86ef13ae 0xf74160840900b6)))))) (q (q (q (q (q (w 0x446a07fd08d1f3a 0x2054314908f070a 0x1543778f9d211a 0x66c034411d86be) (w 0x47468f87c70287 0x102419880ff1c82 0x275c181809f0582 0x3e7484683dd010e)) (q (w 0x3fe36089d4813f 0x30fc0abc21b1376 0xe54340893113ba 0x274c77d811d070a) (w 0x16c02780550dde 0x3e7440a908f06be 0x6264eb908d04e2 0x21145d881e1139d))) (q (q (w 0x277409482cd0d02 0x1b9c1c7893113b2 0x1dec15681891d2a 0x6ac3a9875514c2) (w 0x154377840715ae 0x594130805b009e 0x423c1af83dd0772 0x3e746a28271102a)) (q (w 0x21c0c4c9d7211a 0xee402a86ef1766 0x64e8468f9d07ba 0xb040d98ad71c81) (w 0x9840b281931c7e 0x16c0278d450772 0x3e7484683dd010e 0x3474314409f813e)))) (q (q (q (w 0x64e4eb908d00ca 0x3fe10d80ff2085 0x79e498900718e2 0x21c02d804f1c82) (w 0x154377809f1fc2 0x273c5588ac2840b 0x71c4ee86c10386 0x2bbc4ea81270732)) (q (w 0xffc80387a30436 0x3f841658931010e 0x2764102804f013e 0x64c12b825d1c26) (w 0x275c7ce805b020a 0xcc418e80550dde 0x2762093c30306be 0xd5409341939c26))) (q (q (w 0x74c40189ce824f 0x276432588451452 0x37c45f186430156 0x1bc03488e50ffe) (w 0x1a602789d302ca 0x276432587291e25 0x2f8c32189dd13aa 0xf043ff86b90d86)) (q (w 0x275c7ce80690776 0x16c02780550dde 0x423418a809f1fc2 0x18445ca40699c82) (w 0x378c325864f13b2 0x1b0c35c89d513ba 0xc3c0438261075e 0x275423e89d88157))))) (q (q (q (q (w 0x1b0c5f189dd1376 0x8163ff86b90d8a 0x3f840558069211e 0x1bbc02d804f013e) (w 0x42347ce89d700aa 0x276460d87a080d3 0xb24325864f07fa 0xeec42286450782)) (q (w 0x2c345a980a100e6 0x275c7ce908d11ca 0x16c02780550dde 0x37c2050c09f1fc2) (w 0x1a405080070176 0x3e7484683150156 0x15437789d313ae 0x27c7f0805b009e))) (q (q (w 0x42342ed8e1880d3 0x17fc12f40a180d2 0x36c06e8a2b1d0e 0x2762055c0c51ac2) (w 0x2af430784bd15ba 0x273c2ab90551586 0x27747ea908f038e 0x2bbc36086b51376)) (q (w 0x1e7c3d189d514c2 0xb245b083fd0436 0x19405580af108a 0x3c0828d6f0782) (w 0x3e7484680a10012 0x16c027898913ae 0xc0c04f8fe1010e 0x1bbc0348931024e)))) (q (q (q (w 0xd1c5b040a180aa 0x24c416581e715ce 0x2ac80189d88157 0x30406583c100ca) (w 0x4234004800f1ade 0x15437789d71f3a 0x3f84043805b009e 0x39040348303013e)) (q (w 0x50c5ff40c58142 0x3142ed831d0776 0x1a47ce908d0142 0x3161b481288143) (w 0x202065c0db02c5 0x3efc334849500c2 0x1cf43cd880101a6 0x132c57c877d14de))) (q (q (w 0x30948058bc10552 0x29c05d89d9108a 0x3e746bb81f5166e 0x238c4e889890c62) (w 0x3f84043805b009e 0x1bbc0348931013e 0x275c13c826100aa 0x18684680a1075e)) (q (w 0x211435a8b9902a9 0x71c0e189dd139e 0x2acc847836b06c2 0xaa4537879b119a) (w 0x238c4c389d10596 0x24c47f08087009e 0x27c050826100d2 0x20602a86ef00b6))))))) (q (q (q (q (q (q (w 0x2cdc6f182650021 0x276432786331122 0x18418880150102 0x1bbc4c489d31f3a) (w 0xebc4eb827100aa 0x1722030d08d0142 0x92456b87e5031a 0x273c4ec82cb0156)) (q (w 0x224c06f81dd1122 0x293c065854f039e 0xc4408080fd002a 0x27444e98f9d0012) (w 0x16c02788e3130e 0x2841388261024e 0x31484789d7211a 0x1a449880611c82))) (q (q (w 0x3f8418180550dde 0x2aca00ac087013e 0x410c3cd857920b6 0xb2c1548f8314de) (w 0xd401789d902c6 0x35dc0fa8335166e 0x3148478015063a 0x9e41d780611c82)) (q (w 0x1a449880a104c2 0x3e748468303024e 0x154377898913ae 0x3f84043805b009e) (w 0x98456b4015813e 0x1866cd83b702ca 0x390400a8087211a 0x13c04f8fe10596)))) (q (q (q (w 0x5946cd406980b6 0x3c4c3cd8a390356 0x423416580690782 0x3f84043805b009e) (w 0x1a67208015013e 0x3d7a040c073186d 0x9845158bc10582 0x224404086450c82)) (q (w 0x16c02783c100ca 0x193c04f8fe1010e 0x31a050cf9d13ae 0x182055c7d109b6) (w 0x14cc0558f7b0582 0x42340508711166e 0x16c027898913a6 0x5404f8fe1010e))) (q (q (w 0x1a44ec864f1c82 0x3e744eb80550dde 0xf0488681aa80d3 0xb2c6cd806102ca) (w 0x21141648d9a8157 0x31602781830386 0x173422b86770041 0xaac25580d50b96)) (q (w 0x29bc5b1873b15de 0x13243cd87a10f46 0x31e1ae89308043 0x32e2be85831229) (w 0x211416481b31b35 0x21c06288e5014e 0x42344eb801518ae 0x13c02a86ef00d2))))) (q (q (q (q (w 0x29e04f8fe100b6 0x31a062c3e51809 0x1e6c1ff835f06d2 0xdc16482a914de) (w 0x2d4c5d781b704c2 0x31e04383b9076e 0x132c25487870cd1 0x2d8c5c580bb2016)) (q (w 0x1e845a98baf0766 0xb2c7898d9b0f36 0x31c1e080a113b2 0x5403480a7211e) (w 0x4234043809f1fc2 0x13c02a86ef13ae 0xa143ba401580b6 0x12a4069806b0916))) (q (q (w 0x27e44889d880d3 0x18c403484bd0996 0x24c435c8eb880d3 0x2754321821b0c96) (w 0x2864488da51456 0x14841b98307065d 0x1dc43d3871b0eba 0xa1403f818f04d2)) (q (w 0x354069804700be 0x1a480580a1097a 0x1d345c5873b1da6 0x1e743cf87a116c6) (w 0x2d841fe8bc10f36 0x275c31883a30592 0x13c471898713a2 0xf9444983c100b6)))) (q (q (q (w 0xecc0b280650476 0x3f848478b530036 0x3e7402a86ef07ba 0x15943264047a11a) (w 0x19a42e685cb050e 0x139c28989d9139e 0x28425e84dd09d2 0x275c3188f9b2016)) (q (w 0x13c4c3898913a6 0xecc5a9806500b6 0x1e8c57787a11716 0x1bbc84783c107fa) (w 0x42341ee8fe100aa 0x19a44ec40699f3a 0x11dc322864b0c9e 0x1bbc4eb8f9d0952))) (q (q (w 0x72c4e7407f80aa 0x22444ec80a7898e 0x2e2c034807f097a 0x2f043cd87a116c6) (w 0x13c4eb8b6107fa 0x3f841d983c100b6 0x11c4228f9d07ba 0x423402a86ef00ca)) (q (w 0x27647408be2808f 0x273a034c2c10596 0x1b042728e5b0b9a 0x28ac25e8e990d6a) (w 0x193c5f188910c8a 0x15437789d71f3a 0x30fc3408fd480ff 0x277449890cf1376)))))) (q (q (q (q (q (w 0x1bbc35a87ff0d82 0x1a41fe879f14c2 0xf044eb805b009e 0x3e741ee8fe1211e) (w 0x15437780650766 0x29c85740d3a11a 0x1bbc25e8da52016 0x29e02d804f00aa)) (q (w 0x29c33480d317ad 0x1e845c5804716a6 0x1e8c577807f13b2 0x16c027806907fa) (w 0xf747f083c113ae 0x423403283b31f3a 0x19a2023c0550dde 0x27643d08b8b17ae))) (q (q (w 0xff43d18aef00fe 0x275c02d804f00d2 0x3e741ee8fe10782 0x28ac84680650766) (w 0x29e02a86ef008e 0x26ea069c64313ad 0x1ae422389311e2a 0x192424284b90142)) (q (w 0x34c32586551d72 0x28ac4ea80a7097a 0x2e2c577807f008e 0x423c1fe87a10f46) (w 0x1a45a983c1002a 0x42341ee8fe10766 0x1bbc02d804f00ca 0x11e7ce89d700aa)))) (q (q (q (w 0x1fe25e84d7013d 0x3a6425786090081 0x2f8c44886451456 0x1cd406b40418c9e) (w 0x117c32690310522 0x1044ec86690cd6 0x1fc2e685cb0a36 0x1e8c5c5873b15de)) (q (w 0x70c42283fd0f42 0x368c0e38051139e 0x6c034804702a6 0x18c47cd8b530766) (w 0x13c4c389d113ae 0x224c1e0801500b6 0x3f8402a86ef07ca 0x8ec7ce908d07ba))) (q (q (w 0x368c0dc401b80ca 0x11e35a89dc8083 0x86c34089d5187e 0x26ec4988fd506d2) (w 0x26240dc8d87028a 0x29841308be50dde 0xb2c04fc3fd0f3e 0x384c31286c68143)) (q (w 0x361c0a282c11ebe 0x2844ec81b9013e 0x6c1df8041211e 0x1bbc4c489d718ae) (w 0x5402d804f00aa 0xf747f080650782 0x277200dcf9d211a 0x402c6f5855d0d72))))) (q (q (q (q (w 0x26ec00a89d70906 0x30fa04fc0550dde 0x27741bd855d1a0a 0x23944dd809f0d6a) (w 0x4042ed8149029a 0xec400a81b90236 0x1e7c530879b164e 0x1a41e0908f07fa)) (q (w 0x13c032801b075e 0x275c02a86ef00b6 0x3e7484683dd1fc2 0x6e409f847a80d3) (w 0xec403480411bce 0x15437789d70036 0x376a00dd08d002a 0x42a44ec406984f2))) (q (q (w 0x3e743ff8be30c86 0x3f8416481c7139e 0x70c422804f038a 0x154377805b13ae) (w 0x27742ab8088813f 0x71c4e7809f0d72 0x34ea04fc0550dde 0x2ffc02e859b0c96)) (q (w 0x35dc59b89d909ae 0x3e741db809f063a 0x3f8416481c7139e 0x70c422804f038a) (w 0x546f389d70036 0x154377805b211a 0x15342ab89ba813f 0x1aac019851113ba)))) (q (q (q (w 0x153c1a181630d5a 0x21c408b8d8a8067 0x1c3a019c9cf0066 0x1440b1887112e2) (w 0x1bbc7ce80330c52 0x2762019c54f00aa 0xb3c5c9864f1f0e 0x274c7ce835f226e)) (q (w 0x13c16480550dde 0x275c846827100b6 0x275425e84488143 0xaa455685cd215e) (w 0x1e6c3d18a6f15de 0x17342699030814f 0x11843be8aef0b92 0x277439286b513aa))) (q (q (w 0x2f747df8361079a 0x18c405383ff07fa 0xb24471898713a2 0x28401940d3908a) (w 0x5f444983a301a6 0x7147f081c7139e 0x70c422804f1b46 0x9c41308de711ca)) (q (w 0x1a4020809f076a 0x5484689d70036 0x28602a86ef00b6 0x34e1c583812121) (w 0x3a142e68ba12015 0xa9c3be87c115de 0x8ac11a89d50066 0x34c1ae86c3042a))))))))) (q (q (q (q (q (q (q (w 0x28449886c51376 0x27c1308271076a 0x7144e78fe10592 0x5f40e181c7108a) (w 0x379c02088e51b46 0x16c02780550dde 0x275c00d8069002a 0x138474c4033a11a)) (q (w 0x193c884864118be 0xdec2ae8f0f13b2 0xb44dd89dd1fc2 0x13c7ce86c50d72) (w 0x28ac019908f00b6 0x6c03486c313aa 0x1bbc84689d71312 0x3664466402d80aa))) (q (q (w 0x1fe471f404186d2 0x1040958156813f 0x276404f8fe117f6 0x35dc104820d166e) (w 0xedc6b78a2d0606 0x16c02789d71f3a 0xcc847801b211a 0x154377802d1262)) (q (w 0x28606c83b88083 0x35675e8ffd166d 0x2764841855510b5 0x273c160884501aa) (w 0x42340e68e3f0392 0x6c02d89d71f3a 0xcc84789dd06e2 0x154377802d1262)))) (q (q (q (w 0x1a0434288fc81ab 0x2c4c60a8b3681af 0x35c5fd834d13b2 0x4ac2ae80d51fc2) (w 0x277436083711376 0x13c4eb8f9d0d6a 0xcc847801b00b6 0x154377802d1262)) (q (w 0x23343bb873881ab 0x2f147538d2e81b7 0x1c4459b86410a66 0x328206ec0690c9e) (w 0x3f840e6840317ce 0x12040dc817d01b6 0x16c02789d71f3a 0xcc847908d002a))) (q (q (w 0x154377802d1262 0x1c42080c04104c2 0x1a47ce8101178a 0x86c84689d70036) (w 0xb4498805b009e 0x276432080550dde 0x275c4e9801b01ba 0x154377908d1f3a)) (q (w 0x29bc4008f668203 0xb0417782a7108a 0x73471f809f139e 0x40432580db1fc2) (w 0x275410d80dd13b2 0x274c7ce80d51456 0xcc847805b009e 0x9c4130802d1262))))) (q (q (q (q (w 0x15437788e50082 0x42344eb801b00d2 0x1a145938cca81ab 0x4064668bfb0f36) (w 0x27c17781b10141 0x27640808fe11c7e 0x423c02d804f1f3a 0x9c401689310066)) (q (w 0x361c4dd811b0082 0x275c00d806901aa 0x27e02a86ef211a 0x35042ff8e3315b9) (w 0x3746bb8a2b018a 0x27c3278711166e 0x26244e98f9d139e 0x15437788e5005a))) (q (q (w 0x42344eb801b00d2 0x28ac2ff8cb2813f 0x28632780dd19ca 0x86c06b804713a9) (w 0x36e37780db17f6 0x276406d81cd1fc1 0x274c7ce809f0142 0x423c02d804f1312)) (q (w 0x98401689310066 0x26ec08d88e50082 0x6c03480d51b0e 0x154377908d13ae) (w 0x60c52881b8805b 0x423400a802d0083 0x3a643b0402d8036 0x1a9c30e9091094a)))) (q (q (q (w 0x1b8451586330016 0x2cdc06e8e3b059e 0x2e03489d30c9e 0x1b0c3258e3713a9) (w 0x27e4ee839d059e 0x24c489e82611559 0x27c35a89d50d72 0x1e6c3d08a6f1716)) (q (w 0x2c4ec82cb1566 0x3e747f0804111ca 0x16c02780550dde 0x275c00d8069002a) (w 0xb41af8033211a 0x1c3c31e8d928017 0x29da020cb370e1a 0xe7c4ee8e0900fe))) (q (q (w 0x10434c833b0db6 0xa489e81c9108a 0x275c80581cd139e 0x6c00a805b009e) (w 0x2c016835f0066 0x1543778f9d211a 0xe5488189dc8083 0xcc34c833b0c52)) (q (w 0x2114264802d06be 0x2c0e689cf0392 0xce02080550dde 0x166c1668c550cd1) (w 0x1c3438789d90c96 0x21142648033166e 0x275c0e681c9139e 0x16c02780550dde)))))) (q (q (q (q (q (w 0x1047ce800b0036 0x6e84689d704e2 0x6c00581110059 0x6e7048c6c8017) (w 0xb61c2837f2121 0x662019c6110fe1 0x1b042ae80d7192e 0x10cc01989d51592)) (q (w 0x5402d804f0976 0x2c72089310246 0x15437789d913ba 0x624181811c8067) (w 0x18f4019900b013a 0xe5412b8e13059e 0x16c027862904ba 0xd7c1ee800b1c82))) (q (q (w 0x3e747cd8a07211e 0x275c8468271005a 0x622020c0550dde 0x18f4019900b013a) (w 0xcc43738e3b071e 0x281c847802d0082 0x1543778f9b06be 0x2c720805b009e)) (q (w 0x275c84682711f3a 0x1c4433085bc805b 0xf7425b8a530c7a 0x784070900b2122) (w 0x211404e81d505de 0x1bbc091912d1f06 0x5402d804f00aa 0x9c4130800b1c82)))) (q (q (q (w 0xb471f82c113ae 0x42ca019cf9d211a 0x2f7c06c89d90622 0x29bc0b288010772) (w 0x1b041548ad713aa 0x211435789cf011e 0xcc84781db03be 0x16c02789d313ae)) (q (w 0xb04130800b1c82 0x42341ee802d1c7e 0x15437789311f3a 0xbbc35b86ae8067) (w 0x984005805b009e 0x42340168e3f0582 0x1bbc01989dd1f3a 0x180c371404180aa))) (q (q (w 0x14bc53e900b096a 0x362c2cd89cf211e 0x78407081db0c7a 0x391c355891b03aa) (w 0x2764020909105f6 0x24c401989dd02c2 0x16c02780550dde 0x9c40058e41002a)) (q (w 0xf740168e3f13ae 0x222019cf9d211a 0x423c422912d024a 0xa44e781df03c2) (w 0xb471f82c10066 0x13c02a86ef04c2 0x42340058e4100b6 0x321c80540299f3a))))) (q (q (q (q (w 0x276433484bd0996 0x61c322864b0c9e 0x15437789d71d96 0xa46b783bb0016) (w 0xb68468f9d07ba 0x5940168aa71015 0x42341ee80290776 0x2c720808f1f3a)) (q (w 0x273c0ec805b009e 0x13c4eb82c101b2 0xa46b783b700b6 0x21148468f9d07ba) (w 0x442016c0550dde 0x1adc4dd40338052 0x166c3ed801b18b6 0x48c6938bff1472))) (q (q (w 0x273c8478931145a 0xb40f081db1dc2 0xeec0b280331c7e 0x42341ee8029076e) (w 0x15437789d31f3a 0x289a00dc00b1c82 0x28b46bb8029966e 0xc72016c3b71ade)) (q (w 0x2fea014cd770052 0x14bc6c540338246 0x423c0b181cf03ba 0x1c3c4ec82ff0066) (w 0x1bbc4eb8f9d166e 0x390402d804f00aa 0x10600d8fe10016 0x410c5298a7f2015)))) (q (q (q (w 0x77435b8575139e 0x423c0b1854f1702 0x275c4ec82ff0066 0x16c027898913a6) (w 0x1543778931002a 0x6c7f0800b1c82 0x442c390c08067 0x1c4444886331bc6)) (q (w 0x96402080330c9e 0x294418880fd20d6 0x26244e983030052 0xb402a86ef1262) (w 0x3e744eb805b0036 0xdac30c4029a11a 0x13a472389dd00ff 0x274422900b05e6))) (q (q (w 0x1bbc8468061011e 0x390402d804f00aa 0xb0400d8fe10016 0x275c59b86990c9e) (w 0x294c2de40899f3a 0x2cbc0ee908e813f 0xc140ff809f079a 0x3ac407280331eee)) (q (w 0x402c0cd8893030e 0x14cc0ce8061013a 0x261c4e8870d0e22 0x390400a804f11c6) (w 0x9e41608fe10016 0xbfc51383b902ca 0x22417c82590476 0x15437789310052))))))) (q (q (q (q (q (q (w 0x3e7402d802d04e2 0x27e00d89d7211a 0x2f943cd83491e45 0xc140ff83cd07fa) (w 0x39402080a19eee 0x274444981871d62 0x15437788e3130e 0x2c720805b009e)) (q (w 0x984160801b1fc2 0x5944eb908d04f2 0x1c0c0ce80610336 0x2c720804f1f3a) (w 0x289c1dc82c11fc2 0x22417c82590476 0x275c846827100b6 0x38425b40418036))) (q (q (w 0x35436f900a81ab 0x42341d18f9b0316 0x16c02788e313a2 0x3f840058e41002a) (w 0x59402a86ef0036 0x394050803281ab 0x61c758887100c2 0x10438780d51126)) (q (w 0x8ec12c809f0c7a 0x276451382ff05f2 0xa41dc81650112 0x13c471898713a2) (w 0x24c47f0800b1c82 0x98416080550dde 0x6c016827104f2 0x275c8468f9d00b6)))) (q (q (q (w 0x2e5c37382f28053 0x15437780291e42 0x16c00d802d04e2 0xa64eb908d1f3a) (w 0x307c3dc806b08fd 0xae0158f070982 0x27478d80ff16c1 0x24c4720805b009e)) (q (w 0x1bbc1fe879b1472 0xf04160800b00aa 0xb600d8fe10052 0x3ae4019c6b72085) (w 0x190c341864b06a2 0x28ac2fe826117c6 0x13c2f9821b155a 0x29bc4988e4100b6))) (q (q (w 0x2e2c3cd8a351626 0x1bbc7ce83fd0f42 0xf04160800b00aa 0x275c00d8fe10052) (w 0x11e1b580468083 0x4dc2a58685103a 0x10cc02089d51592 0x2c9c58989311c82)) (q (w 0x15437783fd0f36 0xa41e082c10016 0xb4805801b1fc2 0xdac0b285048083) (w 0x26ec4ee863f184e 0x183436086b50976 0x3d245f180e680c3 0x2ab487d8261211e))))) (q (q (q (q (w 0x18451589d50436 0x2e2c016900b0082 0x1e8451c8a6f1626 0x96c12783fd0f36) (w 0xa41e0806504ae 0x275c7ce908d0582 0x16c027898913a6 0x3f840058e41002a)) (q (w 0x15437789310036 0x410c7d888448053 0xe6412f86b700a6 0x246c61d86e2805b) (w 0x7fc13f90910d56 0xd841b3830b1eee 0x410c7858ae106a2 0x26244e986b71376))) (q (q (w 0x24c4471898713a2 0x1bbc84883910dde 0x1b45e240419bfe 0x195c3e382a10c8a) (w 0x19541e7405384e2 0x1861c88e470d56 0x19402080530c51 0xb2c2f98a2b002a)) (q (w 0x2764642908f00c2 0x2c72080291c26 0x3f8402d804f0436 0x274c4c489310036) (w 0x3e744eb80550dde 0x29047e44041a11a 0x44fa029c21b013a 0x12e452984dd0aea)))) (q (q (q (w 0x2b84047884500d7 0xd4434180532016 0xe6435b89bb2086 0xb2c642908f0082) (w 0x274c4eb8e1313b2 0x2c72080151312 0x86c014801b1fc2 0x1bbc498805b009e)) (q (w 0x7a2020cf9d00aa 0x26ec8218aa517ee 0xb2c33586b71016 0x120425e85e313b2) (w 0x26244e984bb0972 0x129430789310436 0xda41a74053809e 0x17e473687f480db))) (q (q (w 0xcc10d83510d06 0x183c029900b013a 0x275c7ce908d0082 0x3f840058e41002a) (w 0x24c402d804f0036 0x3902020c0550dde 0x154377800b0066 0x1ac1cc90908067)) (q (w 0x14c4228dff00c2 0x3c6c0d6900b011e 0x274c4eb8f9d211a 0x13c02a86ef1312) (w 0x2c720801500b6 0x17cc515801b1fc2 0xcc02087910eae 0x2764653900a80a7)))))) (q (q (q (w 0x423c6428f1b0113 0xcc853884500a6 0x3e7402087910eae 0x3f840058e4113ae) (w 0x13c10d80290036 0x154377893100b6 0x3c6c55980888067 0x3c7c42289d71f3a)) (q (w 0x2c720805b009e 0x154377801b1fc2 0x1e4458987570f36 0x13c10d8029069e) (w 0x6c7f0836b00b6 0x10602a86ef1262 0xb240478adf0f91 0x14e4c481dd108a))) (w 0xb240478adf1725 0x183c30881928113 0x13bc2bd80c8813f 0x50c64f1ef6)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1982623),(8,1062978719844016334),(10,1982607),(12,44131105699797614385815567),(13,1982657),(15,14362787926),(16,436939176444021644564850537494545839562766),(18,1445780281935847462),(20,16241836209),(21,2531932572305482452714361574907068805276260592214274752543),(22,2776758589497072238686279084218219965672898591),(25,1121529361411260519),(32,1089971173502803990),(34,84629271881429188815798289),(35,1040380996308377655),(36,9740205157030922625030),(39,1425454),(41,39050636381378544818433900938457825311),(42,1982578),(45,1982639),(46,1139540460647653546),(48,5132066194896388955172599804371097),(50,16241893544),(51,100067303481398),(52,1058449279075737739),(53,2821383227902355541887055967769623025501216910),(54,11437274089914821189654),(62,16616688715103144019930474951534026758),(63,72846488431799449416114231),(64,14027415695),(65,73148683092340885102649482),(66,9335137998013403193519),(68,2398328957002448101393),(79,76473228853040000707387482),(80,9335137998015013716113),(82,936862535235281035),(83,436946488110845552421601453279240081760298),(85,56523849616816649693028366),(86,626471110792823555704424341674),(98,1139513522008613021),(99,3813556048864272453455562525761561),(100,1062978719843991756),(101,5132063721132041249219137762771097),(105,833266547921461338),(116,86448526675474818955157523),(119,1040445325121503367),(121,562165413741641321675455296180960576946210),(131,121510397894811),(132,9150620989088540336225),(143,7464798320403150999799123879002129),(144,614090803521052000414050689121),(148,2066283061724846432270),(150,4178656755611262944001057986052230),(153,1012721392766761445256419581966),(157,76473450479738993235148974),(163,1581239),(165,2398346976348290105366),(174,886434588447054839993682411584),(175,626472622208523650349258932396),(176,139104932995265),(181,85765866643483),(183,711654509138894875),(188,1080966172666748955),(189,36572404367796484641603598),(207,9335137998015148032176),(208,4464404830053416173606),(218,9150449853946866901047),(249,1026919682631073959),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(255,14905419600110310195234),(256,873791246241448070),(257,873793445264703622),(258,626468691022578770959705432089),(265,107214464712872),(271,86749762600709384632279065),(272,10847144907794660253702),(273,128655343943704),(274,68611004897670781668360230),(281,1035927981531660455),(283,1035927981128999046),(284,1035927981531652230),(288,601709589149281074296187338886),(290,1139544311622803643),(291,2271889873848535090615370587144226),(292,8782530966338704686193726175043598),(294,1139544859096866925),(305,2170465435547780508135207559380998),(307,8633923006042299809964),(308,10994736881380184383498),(317,76473450479738993033724076),(318,1053937981860438154),(325,1589832797848731696),(326,1139543210836074669),(330,76473708779194222143520949),(335,76171182140359338062487722),(347,788223404620783751),(377,1085466478122246234),(382,5050916749441006070399324900663490),(390,11289920815357093109778),(397,1585329197751697487),(425,1116998273120755879),(446,1859799),(449,76473450479740094089068732),(451,12618090908207934758934),(452,76472970675220451356410024),(464,1116994424628682904),(466,18438295717155610424459286),(482,1085463728806281351),(483,7084252354570109820987),(485,1012731670813146649329471389730),(490,2515266397298923014271456770277404),(492,1058448728514207819),(508,279805581116697995178351648810),(512,6899902034917157134390),(513,1139544861982597307),(527,14794739153262386675778),(538,2028466291749552967052931537059858),(542,12027736546106405347334),(549,963883583378350214),(550,1035941177416278150),(551,7890565457472276409610088747319311),(554,12483428368),(565,7416487435122425118868),(566,11142342353119804121105),(567,132506990485680),(574,36574175471421785630957593),(577,8671005660219421343883),(578,113263389532298),(579,128656552321162),(585,1855545175393804336),(593,1058467422225785007),(610,4766935778193287541307972288839874),(615,122407908650548009959440401),(620,626471110756047178741516460226),(621,8892357580805304344770),(622,8412670175645416308881),(623,8412728724089973891266),(629,5132063720829809794315479663788201),(630,8412728724089973784721),(641,15680196381248863199246),(645,846853145309220564801958363154),(646,2515308503280075497716417898545186),(647,931005871429744064899861381174),(648,133055135768722),(657,16617236399593237087901235419493253126),(659,119311374639250),(660,124528251687765581851271193),(661,8486466157489234174016),(664,512565815771121345115649622159),(680,123323051700608133906350132),(688,123314123386405014953541657),(692,2434136767347830231678982132613144),(694,1053956125546889354),(696,307044495029234019142147137554),(698,9187505488733100589209),(701,1085497266461343889),(707,1026942225639678146),(708,42041865968848035861730669512099332253),(723,138553498763357),(724,123315045737123898500644930),(728,138548934877277),(733,9335079443521531822237),(735,138553297805468),(747,128657693171867),(748,194621209395299),(750,1917143),(752,16242262243),(753,5132066196709888365064483851731022),(758,16175112400),(768,1053969871657287846),(770,128106460790951),(773,96722736412686121257410616),(777,1139544312226742453),(778,1349335297463611990350640413746811213680492578),(780,72846488431799449416114232),(781,500915584819723041118006952914951292125218),(785,1933507),(787,5132046387855612801634709605466281),(789,1080992019110232232),(790,1139544312226742451),(791,1117024664621359272),(806,307042076882487431396084695084),(809,2040042),(814,1080994218401956012),(815,9298244509316563935374),(816,9335115467920034455733),(822,121509860958363),(824,9150512907648506642489),(831,1585320400987488281),(836,1819518576525467666),(838,4169432588351825117201),(840,936862535436583047),(845,13872496542212319518776),(846,14942313105852063088706),(847,13724936101522781667380),(875,747792257178849425033580109862),(878,963870386419859479),(882,936862535235395729),(894,4612231005115496538168),(899,3735528645998027023593271840337698645522653198),(906,14351864145614343323654),(907,8486466158039661658246),(908,14499438098204019736582),(909,14647012050793696149510),(910,14315123789751604543522),(911,2312442300355490579888528234397714),(912,14942159955973048975366),(913,15089733908562725388294),(914,15089887040847405711394),(915,3449143),(918,3547439),(919,9335169526511208628397),(921,3318025),(923,8486322025807008301102),(924,11142342363015744405542),(925,3481873),(927,96722736412686113875361838),(928,3318037),(930,3449113),(931,3514649),(932,3547417),(933,1292558934397468686),(934,3416349),(939,3514655),(940,1085496717980852429),(941,14499591230488700059682),(942,14647165183078376472610),(943,14794739135668052885538),(944,129206173704365),(946,869297544769192109),(951,3186987),(957,3481903),(959,9150269686871960772624),(960,3186995),(965,2892087),(966,16624574910307145563291670),(969,3547447),(971,436899197472727065),(972,932341339932188702),(978,4169432579004432842800),(980,2515308503280075497729613917339700),(981,3318087),(982,1035908187906162790),(985,15052993570294320398402),(986,1080944184179867760),(987,8264843986837359870045),(989,2951834876848101343246),(991,9335137963375833579550),(992,3514703),(995,1139539913106481325),(998,596757225045801650684908077250),(1000,8892357580805304238225),(1004,1116972981198831736),(1009,1053922586415644778),(1011,2040035),(1012,4103505916690493054526937070523963172245274690),(1014,62476231120297846563851675032787419202),(1021,2398346971950243594254),(1023,1859767),(1030,72846488039968137544212536),(1031,14757953769650516557876),(1034,9334921798841869369497),(1036,8929066404872709161106),(1037,4316799350066922192914),(1038,11437373169657520209951),(1042,122408203798455938494070850),(1043,9335151511563211866289),(1045,1288072926217846801),(1049,623996742093032377856596467912),(1050,13577348635934461657136),(1055,1585333595798167632),(1057,788223404620898439),(1067,9150548933144977547322),(1068,1067478468093370536),(1069,4169450602750334599185),(1080,134700644655253),(1088,1026919683100868776),(1089,4169432588351825379376),(1094,1085496717645291693),(1095,9298086840439994327101),(1096,1139543212648169641),(1107,1585335794821455960),(1118,138550948593688),(1125,73449401725068867697614982),(1126,11806425149669825175577),(1128,819735405792378934),(1130,102264380407942),(1132,864790096045736000),(1133,9150427321111833264248),(1134,927821796849270862),(1136,963869287847886934),(1138,80273610948698),(1140,1008886590141939808),(1142,8633918497494601515146),(1144,1445717610041311280),(1146,4169450593402942357552),(1148,282270278373146871828672757766),(1152,1135006073687965820),(1154,1612416774937829414),(1157,2398328957551734112270),(1161,9335061411529963667552),(1163,12483739702),(1164,57128644878783260614418486),(1169,138550679658550),(1189,13825949774),(1190,8265105217604838694970),(1196,16913350842),(1198,72846193301955953345216706),(1208,995394484165582994),(1223,130881457249631660283256854),(1229,1080980472493310064),(1240,15705161806),(1259,1982698),(1273,1035926881885814886),(1275,1917157),(1283,7121285487298574753916),(1292,9298167937122211668057),(1295,138554573144176),(1297,71635164107590728847581198),(1301,16242229475),(1302,8929070911221921120426),(1304,116560246309013),(1305,68915671611061580860604555),(1306,3383655),(1307,2941249),(1308,3383583),(1309,2629919),(1311,1612416766616059942),(1313,9150621011627119288416),(1314,9150621011629736509529),(1315,69518842983037269615321177),(1316,3088695),(1317,106394622792125097779667036),(1318,4746613740603850056077746822660248),(1319,6420237140058287759494),(1323,3547457),(1324,194068164837424),(1325,197366699720752),(1326,873804443132747949),(1327,103366643826715),(1328,3449209),(1329,36574175471422335386845231),(1330,1445722008624889912),(1333,1585329197751697425),(1334,8264979067335235330075),(1335,3383599),(1336,3088671),(1337,207264452149336),(1339,4464634536726706651192),(1340,13872496542763753201752),(1341,29319808829440772280672285),(1344,16644522104),(1345,12483543070),(1347,193528073035868),(1348,3579064711049407315990),(1349,4612122915974116933661),(1350,16107651184),(1351,15436562534),(1352,8855473062466563088465),(1353,8855148803293056737310),(1354,3427974836415235819003942357270562),(1355,4464634531777360625712),(1356,3481959),(1357,15839617219),(1359,68916778559838786648817806),(1362,3547423),(1364,1058448728514674830),(1365,2515288693821595256373964144181282),(1366,11142297321521979711530),(1367,8486466158036507517062),(1369,1441214007528063023),(1371,2482463),(1372,10551947485560669921311),(1373,15033909344),(1374,1585329197751664657),(1375,1917114),(1376,1116992773347090489),(1377,12987471685631076999248),(1378,124523824041332732282282032),(1379,8965991420966902775942),(1380,932354531118497878),(1381,1013423728900579470),(1382,11437526296992653131814),(1383,3023207),(1384,1085491219147604103),(1386,1523837),(1387,1771099123350428139534),(1388,1288059732078305294),(1389,139104596893867),(1390,1139543212648366288),(1392,1771099121151404851214),(1393,1139543212648317130),(1394,3935250505580004629115792775176214),(1395,2398346971950243561486),(1396,10551947485560401289245),(1397,963850593868234838),(1398,1288079523287638030),(1399,3514721),(1400,2892097),(1403,3481935),(1406,29319845686869334409003022),(1407,29319845736436971480891418),(1408,2064570),(1409,707150362641645626),(1410,1134987379708313724),(1411,76472970819354333076381890),(1412,9335079445721964413122),(1415,11437814539463432650783),(1417,3383607),(1418,4464634531777360658488),(1419,11843201539279130247199),(1420,2398324453952576495638),(1421,2810167),(1422,23878351220449002249248790),(1423,16980418780),(1424,3449175),(1425,1292580927314640918),(1427,3383639),(1428,3088727),(1429,1697905443869343766),(1430,10588822942266880737311),(1432,1292563332980850710),(1433,7896026205551691227270),(1434,26599578080273431238426646),(1435,1139544862318485692),(1437,9150593984536427307062),(1438,1589819052812550214),(1439,29319845722928921377816598),(1440,9150593972441799458873),(1443,932341891634380959),(1444,14315123807345938333762),(1445,1139516821147631770),(1446,16980418748),(1448,1589797059895279630),(1449,842260551895662682),(1451,842269348257251467),(1452,1062978718233223343),(1453,932341340804694166),(1455,1094504467595583658),(1456,2398346971951317434382),(1457,3383631),(1458,1508772402132869200),(1459,68010231755555856700014646),(1461,62871780463815627174445190),(1463,2941271),(1464,1035945575462789254),(1465,3247018808625449869326),(1466,1139543211641249949),(1467,1040432130981970062),(1468,1134992872366907451),(1469,13208413754460270542886),(1470,2398328957551734079502),(1473,842269899086766219),(1474,9150670557827942449320),(1476,72543814295617704243101838),(1477,3481969),(1480,1080987070167130256),(1481,1441187618644942865),(1483,7084382987553988771984),(1484,1035877396009836583),(1485,1035927975893524519),(1487,103366642786347),(1491,102816753819802),(1492,31131869222130632009891854),(1494,2028404384168011861222355525255174),(1496,13872496542762679066649),(1501,136355750281302),(1502,8053997654),(1503,7651115062),(1505,4464580488031405129753),(1506,121509860958346),(1507,1116998270905163831),(1508,113808983597127),(1510,13872496542762075086873),(1511,13208332681418425950255),(1512,74962293200719307437891782),(1513,139104060145781),(1514,129207784136843),(1516,129207784038539),(1518,11806461178466844139537),(1519,111225640025575111036100625),(1521,1139543212648317098),(1522,2398346971951317467174),(1524,1058448728581857422),(1525,36574175493948579860906031),(1527,1139544862318485724),(1528,7084261359569871495198),(1532,76473524289237686672859340),(1533,34154552728568326877552662),(1534,2398346976349900914710),(1535,139102986346675),(1536,103915594293390),(1537,96218677321870),(1539,7084346957107501006992),(1540,8855473062466562695215),(1541,1085481323139809415),(1542,1292595222710714416),(1543,911200341589544643311241584688),(1544,1085497268072218825),(1545,1080977169931051089),(1547,1013416029633888280),(1548,1085491220020134095),(1550,1139544860908855483),(1553,1053937981860438159),(1554,1080969473349263407),(1555,1288077325875011610),(1556,1085492319867273425),(1558,3449191),(1560,8855301946026721869968),(1561,74962293209726508034818248),(1564,124528694463666546408955960),(1566,1540340479873966102),(1567,13872496542762007986201),(1570,1058442130840731787),(1571,1085491219147604166),(1572,8892357587952331268290),(1573,1094477526070542490),(1574,139104060383445),(1576,3579082729848245289008),(1577,1058448728716075162),(1580,13208413754460270772294),(1581,1585320401323089945),(1583,72846488431799447537066040),(1584,6715263390866586460175),(1585,6715398548333900587023),(1586,4464580488581832212536),(1587,15704965174),(1588,3247018815222519644182),(1591,1288077324264357913),(1592,2066283061724846407694),(1593,1441220604597829661),(1594,1085497268072095913),(1596,8486322025807343861928),(1597,3579064714900986707990),(1599,8412728726838417309849),(1601,134702725243050),(1602,34154552728566677006180377),(1604,1139544312227045589),(1605,4169319985712931749905),(1606,138554170064950),(1608,1139543212648243401),(1609,1589814654229102662),(1612,9335169527061703041229),(1613,1396214294534086678),(1614,1292563883072307222),(1615,2066283061724846440470),(1616,1139540462862344379),(1618,4464548965583463874585),(1622,111225640025577860218232911),(1623,3247018808627060531226),(1624,1585333595798102089),(1628,1139544860908806301),(1629,1002758937318736161087940681743),(1630,102816485294234),(1631,65289853400927223210492040),(1632,132506990280809),(1633,106115489013809),(1635,819754099772031030),(1636,1288077325875011598),(1638,911200341774156197037389709401),(1639,3514711),(1640,7158129430352400441490),(1642,557137701925101506208675774598),(1643,103674724075314193145274424),(1644,26296534923594534450774047),(1646,1139543212648267957),(1647,1062978719844114637),(1648,1445717609303179343),(1649,36574175471427284195794969),(1651,4464634540573453680696),(1652,1022419930287661190),(1654,15201080974476223193168),(1656,931043344219167655751412547668),(1660,1585329197751664719),(1661,299610809352784943350660063249),(1662,36573585126071831024336951),(1663,9150454359204419666040),(1664,7627032798534148582955071864234054),(1667,1441220608087564344),(1668,76473192009122789901680778),(1669,1139516821147566234),(1670,1103515515208163498),(1671,1585335794821431325),(1674,123616354638624696635285538),(1676,76171182131326297667141807),(1677,1058449279075868826),(1680,132506721845329),(1681,596758131740044746872449204366),(1683,1288059732078313497),(1684,1139544862318100653),(1685,8855504605810728960144),(1686,1013431426086387854),(1688,129205704016046),(1689,8707921672962181816519),(1691,569517707961641409315949715604),(1695,76473708761182573084483798),(1696,123160135016604),(1697,112736502093620529255030818),(1698,1139516821147631786),(1699,8486322025257252274310),(1702,596758434229898198144056254608),(1704,1094477525197996179),(1705,896312544523829383),(1706,1139544860908757149),(1707,936862535235526815),(1709,26297162157915291007500302),(1710,1094478076094881962),(1713,1094478076094660755),(1714,932341891634348177),(1716,1049465169229701254),(1717,1040428282691272873),(1719,103366643761299),(1720,29319698112935438443733009),(1723,1103514961828012178),(1724,9335169526511208620205),(1725,1950085030084952078),(1727,8634008580482332352650),(1730,68915929865478614002499726),(1732,67707557569739948162424879),(1733,9335151502765642449052),(1735,11031603344631304355874),(1736,34154552728566677006131222),(1738,1950120765420929071),(1739,1085473625619234989),(1740,1445686270402904102),(1741,56523849801464234482458638),(1743,8486511180284925698087),(1744,8892393607403165786257),(1745,716156463526002778),(1748,129207784546474),(1749,927828394320977935),(1750,16913006656),(1751,16913268832),(1752,13825450062),(1753,16913121358),(1754,12322888959833724805134),(1755,13577312602188029493265),(1756,16913399920),(1757,31133086873890274500878350),(1758,12617969311018801094687),(1759,31132238179530654429159446),(1760,16912924726),(1761,16913317990),(1762,3209985700644520189966),(1763,16912728094),(1765,7600923336362504347663),(1768,8412584591307564245127),(1770,564559297937638673671957897362),(1771,837768498281513018),(1772,75264044855604722401665196),(1774,7158183480145401471146),(1775,837701418608730139),(1776,9335169527061300076717),(1777,9335169527061367193780),(1778,58035339234529919429312576),(1779,842260551761551502),(1780,4464634536726975152184),(1783,1094480267869478976),(1785,102816753819818),(1786,101716571013289),(1788,76473487157030168680571050),(1791,1139539913509134509),(1792,1139539913509036205),(1793,842269349196808334),(1794,1139547611231781052),(1795,9150670557278186635437),(1797,72846340947976033335263408),(1798,36574175471427282584936465),(1799,1008908581582118970),(1800,3579082724901046837265),(1801,1139543212648366256),(1802,788217355763310608),(1803,788217356300238983),(1806,7600878270131204579382),(1807,9335151511563211866284),(1808,626471413208682846405227020459),(1809,626470506330030859573341421744),(1810,8670987641421523443850),(1811,1058470170803527855),(1812,614092012926716688527108096178),(1813,9003105606939358675099),(1816,8892141388779454971934),(1817,76473265980763713637466300),(1819,13577348635934797389872),(1822,134705611301043),(1823,1139516821147680944),(1824,16241639454),(1825,15704768542),(1826,1139514620849135674),(1827,1139547610761617589),(1828,128653329915932),(1829,72846193360509896266252482),(1831,869297544030929050),(1832,9150422813659485626426),(1834,9150404799260976144438),(1835,74959009283906837427200087),(1836,1117015863091470423),(1837,1117015867252736089),(1838,1914087023150120998),(1840,4169432588351825109009),(1841,8892344068353730928655),(1842,127004197142558),(1843,128104850071694),(1844,1053956125748215946),(1848,31133418919791602235465750),(1849,52896666536813259746492494),(1850,1103511113872875695),(1853,8892199938323725557814),(1855,8855364996965891448886),(1857,7600878300365559554063),(1858,100949106403997718168330257),(1859,15235178663),(1860,5132063721736688653471193010454680),(1862,74960522106096258035064984),(1863,7121262955002826727478),(1864,9298086833846011830353),(1867,108202698242195238399959087),(1868,114912791191690),(1870,9298194954321929101383),(1871,579425459516324627911827079302),(1873,70730646913613844503167147),(1876,8265069165717538734161),(1878,8412584591307564245134),(1879,1116991675178483832),(1880,711654513434615946),(1881,8892272009660182266008),(1882,7600770212331275804806),(1883,138554170409056),(1889,124806650757288),(1890,8412557571359201657000),(1893,7490224873471770607772),(1894,9150548930945954291766),(1895,13872496542763753201720),(1896,8670843516337842946223),(1898,123615100178952994481725446),(1899,6789226075724801294471),(1900,14362820694),(1905,12618036865013211848726),(1909,9298240006267967250602),(1910,8855148803289835233310),(1911,138554169868318),(1913,8671010152272834715817),(1914,8486430102296889712670),(1915,1139513522210095258),(1917,1026919682631098536),(1918,792729753094529159),(1919,8486430115490425069607),(1920,7895918111459421577231),(1921,9150620988537844391975),(1922,1094476967924981783),(1924,100949106358957323512569887),(1925,11437373169657520111647),(1926,10588822941716789379103),(1927,36574175471422335386771481),(1929,1441214007528095791),(1930,3210026233041032364057),(1932,2914801762269296582678),(1933,1288072927291629590),(1934,9150666047630171045977),(1935,2398328957001978265617),(1938,792729753027199111),(1939,1288055334031802385),(1940,68915671611059932532818076),(1945,747805852612901954708832616486),(1947,14905527722240192970804),(1948,123617129618052973334986786),(1951,932341891634380939),(1956,1139539912234213546),(1957,1085496716705767594),(1959,1396207697397170198),(1961,96768768655375),(1962,1292595221972615247),(1964,11437733493362508881970),(1965,117570471175457090184601610),(1967,9335137998015349260457),(1969,8597218666330316988586),(1970,13023667059206975119382),(1973,1139547611231649980),(1974,36574175471427284128694297),(1977,117581244339748101828427814),(1979,122406174417886809864421391),(1980,1139544311153205436),(1981,1139543212648169648),(1983,71633319433196003417063471),(1984,1085495068646301872),(1985,1771099123350428106766),(1988,76473561160204537420161218),(1989,931043344219167655751412285492),(1990,5030634340139770394386162236645518),(1991,138555109081195),(1992,138555110015096),(1993,2064618),(1994,1441218405574606903),(1995,9150404801458388541468),(1996,16913465464),(1998,2064626),(1999,1135043453593067613),(2000,136355146342520),(2001,3209985700643714883610),(2002,9298276008673284546680),(2003,1734183115005848895502),(2004,138555110080632),(2005,1116958684795871261),(2006,1917111),(2007,932341891634348167),(2008,1771099121151404851217),(2010,188030850195478),(2011,129205167022126),(2012,26296165934664916056399886),(2013,7158129427602614665262),(2015,1441187618577784849),(2016,3209985700644520189978),(2017,26296165934664916056399889),(2018,932341341543014539),(2020,108202661326189092844003375),(2022,842268248410013742),(2023,932341341542989959),(2024,767579348133044891700750114838),(2026,3210026235790281293849),(2028,138554169819160),(2029,450657932477955240280648253454),(2030,16912678936),(2032,16241918016),(2034,68915413320611903885770907),(2036,111230326070596805665177648),(2037,13960339651),(2040,136126905203972540194504757103782497804303),(2041,8194885798074592952549515871928349),(2042,1053939631262097546),(2043,596758433196515690610768224312),(2044,289712426013869455805281026054),(2045,15704752156),(2047,128654941454504),(2048,15705309280),(2051,4169256925423617753102),(2053,16242032718),(2054,15705047104),(2057,9150404794861318774800),(2058,13023946287331674546193),(2059,96723215973965195295293487),(2061,13577312604388730609711),(2063,100949475365900790123339790),(2064,1134986277444886544),(2065,8265136755452319170704),(2068,1288072926217814033),(2070,130881457393760044109258766),(2071,16108044400),(2072,123314123386407213708361757),(2074,16912613392),(2075,15704653840),(2076,8634040080387332194393),(2077,4316911943906366947368),(2078,12886425664),(2079,106691504047167206748184593),(2080,206716307021912),(2081,963870381855465495),(2082,26296534905579585715617823),(2084,86871888846983),(2086,4169432579004432842769),(2087,864776896872423488),(2088,1103507265045233832),(2089,6863008500583537827867),(2090,113643491624268673533354039),(2091,13208332681419566997542),(2095,74960116241692341310070841),(2096,702640713217318928),(2097,626468692683038006252437831874),(2098,93698687838172068329078806),(2099,1585333595798208537),(2100,138551351525440),(2101,1026919682966642856),(2102,1049464069583937707),(2103,9150269686874108518416),(2105,106114751733806),(2106,1139535513248047272),(2107,136355146842232),(2108,128655343992862),(2109,16644915320),(2110,15705358438),(2113,1080963428250927248),(2114,9335137974922652352681),(2115,138553498271835),(2116,1139543209829400749),(2117,12483493912),(2118,1982650),(2119,16241590296),(2120,98967590600794),(2121,15704719384),(2122,16913031354),(2123,1013396787307986972),(2124,8855473044873370263623),(2125,9150512885652569923662),(2126,12987588777571517210712),(2128,102266662387880),(2129,9150422813660022513722),(2130,8486466127797655748697),(2133,9298122867041077305433),(2135,927820694115704847),(2136,7083986621301373788185),(2137,8892357570357997478059),(2138,31133086873890275574669337),(2140,71032730677460326423969948),(2141,8670811988390934077609),(2143,7600743172038122463310),(2146,69520134529876093897367686),(2147,9187325328253854843050),(2150,9335137998015013961932),(2151,1116998272919207993),(2152,4665464298171224442130085615886358),(2153,9297807599670978142223),(2154,10551893424771076136977),(2156,1080977166776877137),(2157,2066283055127776673814),(2158,1139543212648112304),(2159,8855364983771751915550),(2160,11807033199947460124720),(2163,31132238202052500923998222),(2164,8486322008206566809616),(2165,73450656103665879947215002),(2166,10551893424772149927961),(2167,74960522092585459421347997),(2168,7158178969948368552070),(2169,96721223748140282277273656),(2170,106393073049398993081827392),(2171,8855473083357954695207),(2172,72544035498842526474166311),(2173,2398324453952576544793),(2174,128658296324187),(2175,279801047644856420970621222932),(2176,31132754692872166214721561),(2178,1139516821147435051),(2179,299605367821352953635127107606),(2180,626472622171607642005485142204),(2185,1932092624492609558),(2186,529900603209179365515435851790),(2187,569517102317950776764696772622),(2194,12322785372643577421855),(2195,1585320401255915597),(2197,626454483561325360477209296944),(2198,1771099123350428106769),(2204,1058448728514699406),(2205,1058448728111824942),(2206,8929070911222122463402),(2208,15839289450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158c2af848f1fe1 0x298c5f590070f4a 0x273c05089d90596 0x238c4c389d100a6) (w 0x86c1b58089108a 0x104091908f013e 0x17cc515803313ba 0x13c4eb8f9d211a)) (q (w 0x3f840058e4100b6 0x15437789310036 0x3b5422740338052 0x4cc2d780991692) (w 0x117c51c88932062 0x44ac3d2879b07ca 0x238c4c389d11566 0x4234023851b0596))) (q (q (w 0x390402d804f1f3a 0x1bbc00d800b1fc2 0x117c30d404180aa 0x19ac1b0836b06ce) (w 0x295c5c583ff1e26 0x1042e587e50fbe 0x3f8416589d511c6 0x1bbc00d805b009e)) (q (w 0x12e4805404180aa 0x5425e84c700a7 0x402c03589dc8113 0xd7c1b5908f108a) (w 0xffc466808f013a 0x1f943078a570492 0x22402085cd1106 0x26244e989d71f3a)))) (q (q (q (w 0x54471898713a2 0x3f84165800b1c82 0xcc02d804f0036 0x10602a86ef1262) (w 0x402c273801500a5 0x1bbc047809d108a 0x390402d804f00aa 0x11c5be40538016)) (q (w 0x24c40058e412086 0x13c00d8fe10596 0x1044e7805300b6 0x154377803313aa) (w 0x1bbc01989d50d82 0x194719404180aa 0x193c7bd90dd1ebe 0xcc4ea804113b2))) (q (q (w 0x26244e989d71f3a 0xce01480550dde 0x3d7c5158d330021 0x3dec86e8e3300ca) (w 0x274c4eb8f9d0c9e 0xa402a86ef1312 0xe6437140418066 0x27742ba84310d52)) (q (w 0x17ec5bd8f490c1e 0x2741308a352016 0x3c4c5b08be50f36 0x275c7ce83c100ca) (w 0xcc219898913a6 0x86c642908f0596 0x2c720805b009e 0x6c7f0804113b2))))) (q (q (q (q (w 0x14e02a86ef1262 0x1c3c35b85351a6d 0x3dfa035c6a90732 0x2264ee8de306d6) (w 0x224831857f00d5 0x28ac4ec898913a6 0x28fa035c20913aa 0x924044802d0fea)) (q (w 0x402c226809d007e 0x275c7ce820900d6 0xa4471898713a2 0x423c16580330866) (w 0x16c027821b190a 0x1044ec800b1c82 0x14c498801b1fc2 0x14e02a86ef13aa))) (q (q (w 0x2dea035cdff2121 0xcc219836b14b6 0x16c027821b0596 0x6c7f0804113b2) (w 0x22602a86ef1262 0x275404486b713b9 0x1aa050c0550dde 0x110c0308239005a)) (q (w 0x275c7ce908d08d2 0xcc014898913a6 0x2774642908f1456 0x410c78c900b0112) (w 0x24c44ea821b0142 0x1bbc02089d90596 0x13c00d8fe100aa 0xa60058e4100b6)))) (q (q (q (w 0x14c315806100d5 0x274c4eb8f9d211a 0x32148478a2b1312 0x390402d804f0436) (w 0x3f8402089d90016 0x2244ee89310036 0xa402a86ef13aa 0x2d8c01591248053)) (q (w 0xae16583ff0f36 0x2b2482183871039 0x2c9c015900b088a 0x18c41ff879b1626) (w 0x3904471898713ae 0xcc21989310016 0x1bbc02089d90596 0x13c00d8fe100aa))) (q (q (w 0xae01485f300b6 0xaa016c1dd1089 0x24c400d8fe1008e 0xa601480550dde) (w 0x202c335402b8d72 0x131c020c2490067 0xa2023c2cb013a 0x1b0c01440538ffe)) (q (w 0x13940ee8d4c80c3 0x1ae3278c99219a 0xa403283af1dad 0x302c5e24065a11a) (w 0x50403291090e22 0x544c489cf0212 0xac6f080d313ba 0x190402a86ef0052)))))) (q (q (q (q (q (w 0x14c5f182790c9e 0x1844eb908d1f3a 0x3e74846805300d6 0x14e015801b13ae) (w 0x211425e808f0081 0x261c4e881dd0ba6 0x276430882cb11c6 0x10436189d48083)) (q (w 0x390402d804f1612 0x277400d8fe10016 0xac06580530052 0x15437789d31312) (w 0x58a030cf9d13ae 0x28c4762805706b6 0x10404785b70156 0x1b0c0ee89d5108a))) (q (q (w 0x274c06580610852 0x27740058e411312 0x3e740158de101a6 0x2764014908d13ae) (w 0x3f8402a86ef00a6 0x10602d804f0036 0x15e4dd85571105 0x2a7c25c854d097a)) (q (w 0x10a44c489d30886 0x1b14263805680c3 0x10a428880612016 0x3f841658029002a) (w 0x184400d805b009e 0x2402a86ef13aa 0x1f3c4108d0080af 0x162408a816280c3)))) (q (q (q (w 0x3c4c7f983c11126 0x1a74219806114ae 0x1344266804d0972 0x39844418845097a) (w 0x144c36289bb0aae 0x15c023900b20c6 0x275409086110282 0x274c02089cf0d86)) (q (w 0x238c4c389d11312 0x27740058e41002a 0x3e740158de101a6 0xb2c014908d13ae) (w 0x154377805313b2 0x16c027801b1fc2 0xac3618a2a8057 0x11f44dd402b8052))) (q (q (w 0x1b0c36289dd13aa 0x13c02a86ef0d72 0xac847802900b6 0x27a020c01b1fc2) (w 0xdec2ae86d50582 0x9844ee89d51f06 0x298410286b90d86 0x275c7ce81ad0ea6)) (q (w 0x16c02780550dde 0x3904015908f0052 0x6e00d8fe10016 0x2b7472386c31f19) (w 0x402c2bd84e905e6 0x4234047809d108a 0x5402d804f13a6 0x193c014800b1c82))))) (q (q (q (q (w 0x154377804113b2 0xa200acf9d13ae 0x49400d40298d8a 0x423c00a80291376) (w 0x390402a86ef0056 0x2c8c664400b8016 0xb6c4404015826e 0x27943cb88728037)) (q (w 0xa64ea88bf1386 0x2e22015c5b5090d 0x27a2020c4b90ba2 0x78a023cc131d52) (w 0x9d4321404d85da 0x255c3758a1080a7 0x15e7f5898080ab 0x16e1288ba71df5))) (q (q (w 0x35ac306863b0c01 0x18663a82290c42 0x1564032c12b0a91 0x3c004824080d7) (w 0x137c34884c48113 0x1d45bb8aae8143 0x2ffc0cd8eca8157 0x32e1ee8d451a16)) (q (w 0x34e20a84170975 0x35625d84970971 0x35e047906f1e01 0x17b206cc0b10971) (w 0x299455940db89ca 0x3961068df881bb 0x2aca073c55714f1 0x155c2e440fd9b32)))) (q (q (q (w 0x19ea080c59b01ff 0x274124410985ce 0xb2404790e68223 0x379c09e8200822b) (w 0x6441fd41178372 0x3034415411d82b2 0x40e42a3412185aa 0x52c4b54125938a)) (q (w 0x17bc42c4127916e 0x2960528b6a8267 0x221a09fc43716f5 0x10ac5fc41419c92) (w 0x5162168f888287 0x30ca0a4c6b9218d 0x2d34719414d8bda 0x55e105862682ab))) (q (q (w 0x36120c4c42d09d5 0x1794123418d8426 0x6460b085e2831f 0x35a055c06f0155) (w 0x1c05240d7834a 0x64e2748da0814b 0x4820ccc1851465 0x3405041218996)) (q (w 0x8604980208143 0x6220a2c4230289 0x1c05541898846 0x66605981988157) (w 0x67604782c90ff5 0x27ba0d8c6bd003d 0x40ec36841b783be 0x1a6471441e78a8e))))))) (q (q (q (q (q (q (w 0x21d427f8c3f03d3 0x285c29d89d7024a 0x1b440138ff8840b 0x84e0318f0b103a) (w 0x52114c6bb1411 0x3c92115c4370122 0x1e4476422f817a 0x4f470b4235877e)) (q (w 0x184435d89728473 0x25ec17086d512ee 0x295c40b83fb1bca 0x8fe2a387cf164e) (w 0x38a434c8b152019 0x157415e823f09fe 0x3401d909320f6 0xf0477b853b029e))) (q (q (w 0x275c1df86b3219e 0x3e4c1dc83dd1f5a 0x2caa0a7c1b90236 0x15743688b151bde) (w 0x2244d8909320f6 0x5c0818e290d32 0x14ec0dc811b029e 0x275c35990cf0782)) (q (w 0x3e4c1dc83dd1f5a 0x151c09584008113 0x275c00b8e2909fe 0x41ec2ae853b1f5a) (w 0x7e420c86968207 0x1a64593810303ea 0x40341fd8b150f36 0x275c849907b0aba)))) (q (q (q (w 0x433c1df82730782 0x3e4c1dc83dd1f5a 0x275c35980890172 0x149407585708113) (w 0x2f340ac834d064e 0x1d242ae812b06e2 0x2c9c40b87cf0f26 0x53e11489d68207)) (q (w 0x1bcc114c6bb13a9 0x35fc4d88437029e 0x157408185490866 0x1bec33e86b320f6) (w 0x275c0c283a31f26 0x53e7d68c670256 0x424a11fc6f30fc5 0x812044c089029e))) (q (q (w 0x1e7c5938a610d66 0xf041b483fb0f36 0x275c6a283b7201a 0x3eb4633812b1f26) (w 0x40020a7c9972126 0x2f7462d884b0396 0x208440f8a5715de 0x38fc102858d201a)) (q (w 0xe841b88103024a 0x9f414c8e0520f6 0x265c0a783b31fea 0x1bec4eb867d0de6) (w 0x13c1d1853b1f26 0x3eb4633812b0112 0x38a092c1852126 0x211402189cf1892))))) (q (q (q (q (w 0x56c08e8c5b205e 0x1d2457788cd17ba 0x1b44410881f14ae 0x31c71486990d46) (w 0x38fc2a3900d09fe 0xe842ae83710206 0xa5c14c8e0520f6 0x19f41d98ff504fa)) (q (w 0xe8c29d86fb13ae 0x319c0958089009e 0x274c0c290931f5a 0x26247c980c51126) (w 0x86c1144043824a 0xfec3cd8b13069e 0xedc80683c106d2 0x275c09280431a8a))) (q (q (w 0x4ac044804f1f26 0x10e8498fad18ce 0x34241df826f1499 0x14ec7c98fad0086) (w 0x1aec78140438112 0x12f433d8c128113 0x2bbc82a8ac30c1e 0xfec3cf87a314c2)) (q (w 0x4034158900106d6 0x6e45ad83c1038e 0x319c29d83b9038a 0x275c359907b1f5a) (w 0x2d4a063c0430386 0x1c3a071c183047e 0x1a64083ce29020e 0x1bcc44c85a31bd2)))) (q (q (q (w 0x319c1b58f9313ae 0x275a08ed07b1f5a 0x2a52083cf93020e 0xf242d585af09a6) (w 0x37a453b8efb079a 0x41c34c86a5162a 0x261c4e88893108a 0xdac08e89d311c6)) (q (w 0x714800900d0aae 0xecc071800d038e 0x31429d81c3018e 0x41ec7d68c670086) (w 0x3e4c13582730d66 0x4f411f40c793ae 0x9cc06381391b46 0x300c7ff40c78086))) (q (q (w 0x38c1f183e10172 0x3e4c1df83b7030a 0x183c690902e820f 0x2bbc82a8cf90b9a) (w 0xfec3cf87a314c2 0x41a092c36b0aae 0x2ec4d840c7818e 0xb245ee80a70042)) (q (w 0x261c4e88893108a 0x31429d8557023a 0x3eb463381531f26 0x38c0e1800d009e) (w 0x10c06383b9030a 0x71c8004021a0f6 0x275c70280430042 0x71480640219f26)))))) (q (q (q (q (q (w 0x10c13382990042 0x4002010c261018e 0x3c66a89b1024a 0x308c751900d000e) (w 0xf8c1d983dd04fa 0x1acc83d80210782 0x14ec7c989d70d76 0x860638fad18ce)) (q (w 0x1c5c857821b21f9 0x403435d8d9b17ca 0x99c1e083dd0386 0x1c03a807100f2) (w 0x275c1608ff50526 0x3eb4633853b1f26 0x98402180c7009e 0x8341f0826680e3))) (q (q (w 0x1c401040799f26 0x1c2c24d84868043 0x26c434c859b096e 0x49425e8b150b92) (w 0x71c8008ac30aae 0x2c52038c36b0a76 0x29e2a7852703d2 0x1e8c57781b300e1)) (q (w 0x275c359907b202e 0x40340278fad18ce 0xedc1e08f931a8a 0x841df81850386) (w 0x275a038c043018e 0x38a2053d07b014e 0x58c08c88710a5a 0xbdc1b58051014e)))) (q (q (q (w 0x1acc038907b172e 0xf8c006813d0386 0x60c071900d0782 0xefc6a283b7030a) (w 0x319c06380790042 0x3eb44eb80c50086 0x8655f853b1f26 0x10e4fa86f512a5)) (q (w 0x1c6714841b0d2d 0x2f0a03cccd70a8d 0x31e10d80a78c22 0xee460e82451c55) (w 0x155c6f4410787ba 0x2a946138ef48233 0x30fc08188210a92 0x319c83d90930aba))) (q (q (w 0x14ec36e89d70cfa 0x174c213858a823b 0x79470584df0cba 0x1bcc4cb41259196) (w 0x359409281399312 0x94412e811d045e 0xb7471f835f140e 0x328414c813304ce)) (q (w 0xe8c01086fb1f5a 0xee40b28b4d1a8a 0x1a84352869907ba 0x14ec08386bb0d46) (w 0x30f208ec9d71f26 0x424c259855d0206 0x7942e78c6720f6 0x1bec4eb867d1aca))))) (q (q (q (q (w 0x30a092c53b0dba 0x4002099c19b2092 0x78472c907b1bd2 0x94415e81250266) (w 0xb7471f835f140e 0x1bec7d682671df6 0x1d45a683a30042 0x1a8435286991a8a)) (q (w 0x66c2cd89d7020e 0xf741dc811d0bae 0x3c0c7d141259f26 0x400408c88c71282) (w 0xe7c1af804f03be 0x494103876504d6 0x1a8435d811d0b36 0x59408386990d4a))) (q (q (w 0x275c1ee8d450772 0x2afc7c980211f5a 0xf8c1f08ec2823b 0x4ce329907a824b) (w 0x63a0a7cbf11151 0x1b441fd845f0646 0xb2c530879b0d9e 0x1d4c51c81eb0586)) (q (w 0x3c6c58e8b7d1b8a 0x3b8a0c7c137013a 0x10dc11041b9826e 0x7ec785854b0ed6) (w 0x23e45898b270e42 0x2ff43cd81ef01ea 0x5941dc83c107f6 0x332461380630136)))) (q (q (q (w 0x3d609b83a31e36 0x10f20f2c6bb1de9 0x3e42a541e98bea 0x29c461341fb83d2) (w 0x18c01388f8840b 0x309c785881d0792 0x2a943c983fb1992 0x40fd422994ae)) (q (w 0x204c3c08f8b061a 0x7fc392871d0f56 0xffc11e8323079a 0x1e6c785881d07f6) (w 0x4dc3a98a390e4e 0x8f40f341fb86d6 0xffc2ad83cd047f 0x20843cd81fb07f6))) (q (q (w 0x3f0486d8a390f9e 0xdac0b68ae90452 0x8f41ea4241826e 0xfec1ff83230512) (w 0x436c6138a390f36 0xf9452f81371f82 0x90412ac899048f 0x3e4c37d89d70cfa)) (q (w 0x319c1b58abf0746 0x4cc08e900d1f5a 0x27d447780211c86 0x952120c6f3132a) (w 0x2afc1d18f930df6 0x4cc08e900d06d6 0x3eb463380211c86 0x95637989f511de)))))))) (q (q (q (q (q (q (q (w 0x169423c85090b31 0x79c3c18825061a 0xf3411e875f03fe 0x1e6c1fd83ff0792) (w 0x28e43e787d71042 0x2ba41148fc121b6 0x2654120825502da 0x19f437988ef13ea)) (q (w 0xdac55f83a313ae 0x4dc099811d201a 0x3eb463380211c86 0x10dc0c782208483) (w 0xc3400080f90a96 0x1e0c3b485530d3e 0x1d7c3ad81e71026 0x1e6c1ff823d0e4a))) (q (q (w 0x309c1e483cd1472 0x4dc0938fc121b6 0x20843e789d111c6 0x61b589870452) (w 0x1e6c51c90290059 0x400438f83c907f6 0x79c61f855710d6 0x274447181371036)) (q (w 0x261c11488210f9e 0x275c33e83a306d6 0x26c1e48bac805b 0xdac0168c7117fa) (w 0x27444c388e3026e 0x2b9477b8f28805b 0xb441638845009e 0xdac55f8f930476)))) (q (q (q (w 0x4dc099811d201a 0x3eb463380211c86 0x63e120898913a6 0x23e451c809b1991) (w 0xf341fd8bfd0f36 0x8860b4813703fa 0x84c07a853d0a15 0x3b5451c8b130f8a)) (q (w 0x2df41ff809b0f36 0x8a441087cf026e 0x26e0b383a306d6 0x88404d818f0059) (w 0x40b2816702d2 0x1bec4eb867d0316 0xdac55f83a31f26 0x4748068fad18ce))) (q (q (w 0x238c0108e430266 0x224a000c241130e 0x1bec000802d848e 0xdac55f83a31f26) (w 0x390c099811d201a 0x238c7d68c670042 0xb2000c24113a2 0x2afc1d18f930df6)) (q (w 0x4cc08e900d06d6 0x3eb463380211c86 0xb612089d111c6 0x12f4273883f2001) (w 0x26c11a84b48137 0x3b543e2850b0866 0xa8c78f8099108a 0x44d888e3026e))))) (q (q (q (q (w 0x261c11487e50f9e 0x319c099836b0482 0xe8c08e900d1f5a 0x5944eb867d157e) (w 0x84721802d02ce 0x39a4218409b810e 0x400417084890286 0x156c15e8ed50f66)) (q (w 0x85401385530aae 0x1e6c5898f0b0426 0xf04848827307f6 0xee477b83bf1c06) (w 0x3e4c043809b009e 0x26244e888e313a6 0x8a441080011362 0xdac1208987005a))) (q (q (w 0x40347d68c670266 0xe8c0108e43023a 0x5944eb867d157e 0xfec1e681e68137) (w 0x7ec0c7879b0ab6 0x33245be8dc51472 0x3e4c37d81650136 0x44e888e3026e)) (q (w 0x8a441087cf0316 0xdac1208987005a 0x40347d68c670266 0xe8c0108e43023a) (w 0x26e4eb867d157e 0x1e6c2ad823f07fd 0x309c1e68a3903f6 0x26c0938fc121b6)))) (q (q (q (w 0xb411487cf1042 0x238c4c389d10002 0xdac72181370482 0xe8c0998c67201a) (w 0x3eb4010811d157e 0x3e4c37d89d70cfa 0x861608f528003 0x275c7d680010361)) (q (w 0xf745a68388805b 0x3d60b58dde8137 0x231a08ed0d31191 0x44e2093c8b920ce) (w 0x2ffc440413397b2 0x4ce0998e248287 0x19d20b3ceeb0575 0x1944008867920da))) (q (q (w 0x76c02c40119b52 0xf94465416982c6 0x6c61368c78831f 0x7ee004800f0185) (w 0x231a109c16d1109 0x6d44924221829e 0x25dc1b58a1c836b 0x448664229927a)) (q (w 0x21847b68976846b 0x25b44b3897312f6 0x8fe1b88e0c847b 0x219c4db909b1e1d) (w 0x26ca120c9af1366 0x4352123c8c3013a 0xf444b04255954a 0x2e6a12fcb79110e)))))) (q (q (q (q (q (w 0x9966e1821b1246 0x6a136c6a51aa9 0x1af4005401b85c2 0x9e608d8bfc84df) (w 0x9f610d90fd1735 0x319a142c531057d 0x2c016831704fa 0x2c4c61c427d957e)) (q (w 0x444a144cacd06d6 0x25f2148c7910866 0xa5e2cd85a117de 0x2aa40c1803f1ce5) (w 0xa9684c89b28543 0xabe49c8137117d 0x1f32158c227009d 0xfc2167c52f0b0e))) (q (q (w 0x2cf42e241a38346 0xbce359800a85df 0x15146de8e1d055d 0xabe2a28ef50a8e) (w 0x131c4d78e37136d 0xbcc54042f58cd2 0x38dc5678c5885f3 0x173426185a885ff)) (q (w 0x196438843058b92 0x305a183c5bb0862 0x231c454822106e2 0xc56766850e861f) (w 0x25ea18bc0070ad9 0xc764bb8973106a 0x68218fce050015 0xc0c633907b04fa)))) (q (q (q (w 0x5b40b788868657 0xb20b5c16b129e 0x19f4005416f8606 0xcc62ae8528865f) (w 0x55a19dc1df0db9 0x31ba0abc64f1912 0x87e03c821f0b2a 0x266a19fd0531261)) (q (w 0x192c25e84a10cca 0x2482488188687 0x84e10981aa8693 0xd5625685930029) (w 0x2c842a58595035d 0xd5e3e187bd154a 0x21521acc3b50059 0x28921adc8c70aba))) (q (q (w 0x105c324435d8dd2 0x182c1b4c2750836 0x275c189802c86ef 0xbf621582fc86ff) (w 0x22e21c0c5b91ef1 0x1d521c2c9331f82 0x40a426480910a06 0x351c01f8316870f)) (q (w 0x25da18bc0bf057e 0x1174291438995ba 0x3dec44882f68717 0xe362cb8d5a85ef) (w 0x249a1c7cac718a5 0x18441c44391802a 0x337c86643898c1e 0x139461243938c9e))))) (q (q (q (q (w 0xf5c6ae439589ce 0x190451186488733 0xe0e1c18adc873b 0x9221d9c6bf0015) (w 0x225a1e7c2c9011e 0x230a1e8ca1107a2 0x27921f8c84d011e 0x10064e18a0f107e)) (q (w 0x101e36a8d951041 0x101a20cc2cb1105 0x231a203c37b0aba 0x27b443d89dd0f2e) (w 0x2dc862441d9396 0x8246184429800e 0x1f9452b8d068857 0x2aca21cc1190b92))) (q (q (w 0xa7c321443b99c2 0x59c1cc8a2a853f 0x9d45f482e51d5a 0x21b45e189ec82cf) (w 0xa2c2e5443d9266 0x10fe05b87d88517 0x9d414f8eeb1a31 0x11062ab8d0e853f)) (q (w 0x48c69383711939 0xb345a88a6a8887 0xf8c32d8710888b 0xdec2b38d70888f) (w 0x12e02580d08893 0x2f8c16082611f05 0x155c2a440d19ef6 0xa6c388444d886e)))) (q (q (q (w 0xbde3278f7b05ee 0x9d471380cb1459 0x123c555444f828e 0xec01a8aa888b3) (w 0x11861b8834e806b 0x19e2032c55d00c9 0x275a0aac46f02aa 0x181425c446584ea)) (q (w 0xf5c1804467857a 0x19ea1ebc29b0412 0x2f242e6446788ce 0x28e459087db0a92) (w 0xf74227446f8ea6 0x19bc7b14473839a 0x3244626858a88eb 0x1aec00544798c9e))) (q (q (w 0x16742cf8b4888f7 0x11fe64985c488fb 0x47e40087db023d 0x23c0b291050551) (w 0x2b1c5a542a99e4e 0x3772243c1b30172 0xd661ee8ed106b2 0x12261ee868b1c3d)) (q (w 0x1845b98437222d 0x37640948e550912 0x7c1818fdb169a 0xf74204835f0d7a) (w 0x7942a44061828e 0x15741a68791199e 0x3f6c03088c71152 0x2b1c7d78039222a))))))) (q (q (q (q (q (q (w 0xd645a590eb0606 0x3b441af8087056a 0x376400f8ddd04e6 0xf742048b4d14ba) (w 0x18635e81470dba 0xed404d86a5020d 0xf745a6805b04a2 0xaf4243806080b7)) (q (w 0x29746ee827300b6 0x24b2030c3dd0812 0x26da0f2c8370122 0x182128c8510122) (w 0x102437d8a5d140e 0x2984369406187ba 0x32bc86d87530bea 0x264c34c88b1034e))) (q (q (w 0x1aec08380870366 0xd7c02d83b5057a 0x340098e571346 0x219409580170d66) (w 0xf7420486fb140e 0x51c030892b003e 0xe64440427382ca 0x2cfa15ac3b71bea)) (q (w 0x26343db84370992 0x7340df8e151302 0xc0c09488b10f32 0x1aec5a580871326) (w 0xad402d8273057a 0x281c4328e570256 0x10241af8b4d0df6 0x5c009800d07ba)))) (q (q (q (w 0x1acc0a3801f1256 0x3f04458405b80c2 0xedc0e281650606 0x81c13583a121d6) (w 0x16c0a3892b06be 0x7c20480610d66 0x16e1ee8b4d028e 0x26c1cc86a51c41)) (q (w 0x16c17282dd05ae 0xa8425c405b87ba 0x6cc6c584a51722 0x11cc713844f178a) (w 0xf7468d819b17aa 0x3a1c6224061983a 0x9d41db8d1b00de 0x6cc1a4427387ba))) (q (q (w 0x9cc0fb82311552 0x35bc1b480611456 0x346c13a819b076e 0xf740a38c1d1c3e) (w 0x18617282e300b6 0x18419b8e750059 0x44f2030c2dd0136 0x184204814708ca)) (q (w 0x392030c3dd00b6 0x51c02d806104d6 0x39413889d680b7 0x1a847464061828e) (w 0xf740a38adb0526 0x390c221907a81cb 0x8c6350909318ce 0x51c11886b31d11))))) (q (q (q (q (w 0xf741db830302ca 0x8c603080e51c9e 0x32847b58d2b1d19 0x9ce10383dd028e) (w 0x66c1188ecb0159 0x393c1db81e104e6 0x18402d83dd01ca 0x5841d08d96815b)) (q (w 0x7340a381df015a 0x25047e088c6815b 0x6aa118c3850232 0x3f0455282b598c6) (w 0x1b442238a931042 0x8c42ab859b14ee 0x9c40164231870a 0x7c1188303076e))) (q (q (w 0x714056805b07ba 0x51c1cb835f03b6 0x22e40478dc48463 0x166c08c8933108e) (w 0x2d2c14c83031942 0x7c11881651a16 0x71402d804f015a 0x8c60a3835f03b6)) (q (w 0x230a138cfc10569 0x9c4776883110b6 0x3fc2ab87e5154a 0xc0c7278165070a) (w 0x41c56d864b0b36 0x1a642018c1d1a52 0x1841ee801f0462 0x16c0a3804f015a)))) (q (q (q (w 0x8c61af81db038a 0x1d4c39380891e15 0x214409b808f035a 0xe5c1188941118e) (w 0x13c030801f06be 0x76c0e2805b028e 0x38fc14e862c8113 0x1841ee80890eca)) (q (w 0x424c1b88c668113 0x8c683d90010232 0x1a3c2de84990c8e 0x166c0cd86990d46) (w 0xa74139870d1c0a 0x7c71f908905d2 0x393c056805b028e 0x18404480e5076e))) (q (q (w 0x1acc1cf40ad87ba 0x81c0308089015a 0x22e2030c147041a 0x38fa044c847225a) (w 0x51c516913d2106 0x2e7c63840ad87ba 0x29c42440e59f06 0x23c416885121d2)) (q (w 0xdc4439427187e2 0x2b840728f030436 0x31c45f40e584e2 0x215445488c3118e) (w 0x86c3938b0e84e7 0xb0460487530812 0x9cc13880e5035a 0x1a6412640e5828e)))))) (q (q (q (q (q (w 0x2e2c3668667049b 0xb343a9875514c2 0x24f449c81ad0c22 0x39546318941106e) (w 0x13c36e827301ca 0x16c1ee801f039a 0x3072072c14705e6 0x344133802b0d16)) (q (w 0x311c36380a5048a 0x10cc21b892d1d66 0x318c42e893916e6 0x1841ee801f1caa) (w 0x13c0ec80e505e6 0x51c0e686dd00b6 0x98439390648057 0x86c0d68fa70ea6))) (q (q (w 0x12e4148834e814b 0x398c6d5808f0efe 0x86c052808701ae 0x2cdc14a90b281a3) (w 0xc0c13383b71c46 0x21cc04783710252 0x34450788491326 0xf745a6801f0056)) (q (w 0x13c07282f300c2 0x51c0e686dd00b6 0xab413188c08057 0x12e412280870dae) (w 0x10cc77a8eb30d8e 0x1524085810d0046 0x333c022815902b6 0x1e3c3c8877b0e8e)))) (q (q (q (w 0xc3c2ae821b069e 0x21fc3df8831117e 0x22ec45788551152 0x73402786dd0056) (w 0x18402d801f03b2 0x784072814705e6 0x219c77f80a68057 0x26cc49689af136e)) (q (w 0x1a941898106814f 0x2e6a06bc6c701a3 0x1f6c2a380ff0b1a 0x28e46cf8f031642) (w 0x396c0d68ae10ea6 0x13c13986dd0056 0x51c00f82f300b6 0x151c2ca8fe881cb))) (q (q (w 0x1f6c3ef8b271716 0x76623785c90352 0x27944f486110879 0x762138c9ed1b3e) (w 0x100c60e864b0b36 0x9c472d86c70d16 0x27405380870dba 0x16c027827301ca)) (q (w 0x51c00f82f30056 0x76634586c681cb 0x51c1798291983a 0x2074287893c852b) (w 0x1f943ee879314c2 0xd7c14a859b0b92 0xf7407282c10812 0x9cc01582711cb6))))) (q (q (q (q (w 0x7c179805b009e 0x2762072c303028e 0x1a64014841d01ce 0x17242cd858d183a) (w 0x1d4c51c8a610fb6 0xee40b281a918d2 0xf7436e827301ca 0x16c02782711cb6)) (q (w 0x51c00f82f30056 0x18f46a08ca08053 0x12e425d80d509fa 0xee413383b70366) (w 0x3560e483dd037e 0x8c2072c1470521 0x12e2073ce1f0d32 0x10945c88ac70176))) (q (q (w 0x39c034868b1b16 0x354072859b0016 0xbcc015805b00c2 0xf740df8147003e) (w 0xd3a034c0290392 0x3a3c26b821b0efe 0x1f6c84e81c9028e 0x2a443e78b270f26)) (q (w 0x1a42198c7b0a92 0x16c02782711cb6 0x51c00f82f30056 0x2ee01481c9037e) (w 0x35643b812b1279 0x21ec4168bdf10e5 0x24e45ef883681cb 0x39e072812b1282)))) (q (q (q (w 0x172455e858d1089 0x20245938aef0a8a 0x10cc06a80e71002 0x9c472d80bb00d2) (w 0xbcc015805b009e 0xa40e48147003e 0x2ee07380d480d3 0x30245e6824d05e9)) (q (w 0x10dc0728939141e 0x298405d8c7b054a 0x17343ef87dd1716 0x72403480a7008e) (w 0x7c02782710052 0xac1798e5b028e 0x42cc0cf402980b6 0x424c12280d117c6))) (q (q (w 0xa41ee8b4d0016 0x34473d819e80d3 0x4ac00580a798ce 0xa41ee8b4d00d2) (w 0x2ea2034c147003e 0xc0c1318aad019e 0xbc40cf826713ce 0x11436380d10136)) (q (w 0x72444a8847021a 0x16c1ee8b4d037e 0x262c4f089e500c2 0x24cc1b8815b02b2) (w 0x2ab2022c9ed028e 0x1c6413087310092 0x594031808f1a16 0x11445c90db014a))))))))) (q (q (q (q (q (q (q (q (w 0x151c07684570046 0x333c0ac815b0a92 0x1e3c3c8877b0e8e 0x24cc4368371069e) (w 0x367c4f288e71316 0xa402783dd13da 0x7c01582f31cb6 0x8e034805b028e)) (q (w 0x38fc17880d70135 0x116030814706be 0x12f460e859b0b8d 0x974133867b0d16) (w 0x26c1788409033e 0x2d340a386c701a2 0x126030805b07ba 0x1141a7879115de))) (q (q (w 0x396c014804f0436 0x1a402d802b05e6 0x1a6408340458046 0x29841a68bb10606) (w 0x1f943ee86c70f26 0x283c1b881470092 0xbcc72d8029008a 0x11601180690056)) (q (w 0xd3c04d835f2109 0x1f94363879301a2 0x8c03480610092 0x13c02288730436) (w 0xac1798e5b0052 0x31ea011c05b028e 0x1b1a015c4370992 0x2d340148023014e)))) (q (q (q (w 0x11ec0a382f307ba 0x57c19b8e1e8047 0x18f4065402984ce 0x198424c85bc808b) (w 0x1722022c0451942 0x1902024cabd20c2 0x275c034c64f008a 0x8cc17d80d10c12)) (q (w 0x51c0e8824f0136 0x7140ed81df1c7e 0x8c02d8061102a 0x11ac1678168814b) (w 0x183420a90491666 0x2ffc19a805d0cde 0x1b1c0348267076a 0x584178809b01a2))) (q (q (w 0x38fc0e88b4d028e 0x205405281c503be 0x8c02d83dd00c2 0x112c27e84b680d3) (w 0x183432a863d149e 0xa63638029145a 0x18f456b839d1185 0x36ac85c80a784c2)) (q (w 0x30427e84b9008e 0x5940278bd50caa 0x99c0ec8e1e8177 0xa435d8b710176) (w 0x11c6d580a68053 0x18f423584bb008f 0x3041008d6f01f6 0x1084213865d17aa))))) (q (q (q (q (w 0x2ccc0b2804f0052 0x18f438b80468053 0x52403a8a4f1fea 0xb0402780290d6a) (w 0xbec12d908302ca 0x38fc0e881472092 0x2940e281db03be 0x16c1ee8061102a)) (q (w 0x35da014c0690046 0x10c2023c1050d16 0x190454d84991a82 0x1c34299804704ce) (w 0x2d340a380291942 0xf7403081df03a2 0x222014c02300b6 0x1f940b1811b0b96))) (q (q (w 0x36ac6bd8471097a 0x98469f838315ba 0xd04841804512ba 0x378c2cd85331906) (w 0x7445a68ca10e1a 0x77c71f82c1009e 0x18440a81c503b6 0x116011805b07ba)) (q (w 0x114327863b0159 0x1f9c51585ff0c0e 0xa420d82450bc2 0xa6011805b03b6) (w 0x1162368a6f023d 0x22fa034d0e90f19 0x29bc556807588f6 0x20c446188b9023e)))) (q (q (q (w 0x342c13081471152 0x4dc23d80688113 0x13c0a38045106e 0x2d2c1818d0b04c2) (w 0x24f41f88fb8808b 0x9840278147008a 0x3f0c42340459a16 0x51c04480451266)) (q (w 0x342c13082c1009e 0x5442978168808b 0x3fd400385bd1a82 0xcd42018b370cb2) (w 0x42cc0a183370622 0x342c5a5804505e2 0x77c0ed81c50052 0x8c0e888151c7e))) (q (q (w 0xf745a6805b00c2 0xaaa014c147003e 0x1c9c10b8f0b0486 0x1163aa877b0ea6) (w 0x414202dc26f0db9 0x5b486d40618be2 0x22627284b680d3 0x83410390ef2111)) (q (w 0x22a2052c161028e 0x2adc79340a7839a 0x1d743ca83d2815b 0x306343800a8177) (w 0x407a065cd0d0e15 0x3d3c14240cf8122 0x33fc1db8d6f0606 0x51c4a089a31de6)))))) (q (q (q (q (q (w 0x14ec0148a251f42 0xa47d287530e4e 0x3460a386c1003e 0xae450e8d691c25) (w 0x4dc57382c105aa 0x2c44bd8851177a 0x351c1e083dd010e 0xecc6b78a251282)) (q (w 0x2401686e90dde 0x60c463810513ba 0x11ec50740d58be6 0xf3438f40d581aa) (w 0xd9c1b0850701f2 0x25ec1a8854b07fa 0x3443938b210f36 0x309c86d87531472))) (q (q (w 0x250410a8433026e 0x277444f82bf0976 0x2dc03b80ab1396 0x1f6436088c70302) (w 0x23ec50080ef11b6 0x334416083a302ca 0xecc21440ab9346 0x1c9c722906481a3)) (q (w 0x61c3748753144a 0x5940d28137184e 0x25044ee8c030746 0x9bc4e582150766) (w 0x3443ec8fcf017a 0x169c54340d18156 0xf8425c89ed15de 0x417c01f81c70f46)))) (q (q (q (w 0x236c0be82bf07fa 0x231c3cc82c10536 0x59406a81a919a2 0x433c4bd83c11346) (w 0x6b446340d799fe 0xefa072c087017e 0x28e4589834f01ae 0x3abc1fe83330f36)) (q (w 0xafc60082c1042a 0x33fc4bd83c10576 0xb047e840d79282 0x1d4c06a8ae70e4e) (w 0x2f407287d9118e 0x35c04380b7017e 0x33fc4bd83c11282 0x35e1dd80b78766))) (q (q (w 0x4384389897102c5 0x25ec1a980411c7a 0x37546918e010cae 0x1ba41898a251d5e) (w 0xd44589879b0016 0xedc4ee80e10606 0x15b425c88c702fa 0x250405b8a0301a2)) (q (w 0xacc10a82c10766 0x1c4d180d519a2 0x35c01f80310076 0xacc0558d4701de) (w 0x35c06a8cd10766 0x10fc15f403b9346 0x35c06a803b1f9e 0x1066a8800a8077))))) (q (q (q (q (w 0x2f43ec80ab81aa 0x80a05bcc031f8a 0xa6c6008f3f017a 0x268c65e83bb1d5e) (w 0x34406ac0ab016e 0x3dcc38e40d18156 0x28d41e483cd1f7e 0x1f943ed8c5114ae)) (q (w 0x172c28385430a7e 0x27b44bd85a315fe 0x4ac43d81c7038a 0x12f407088510076) (w 0x272c4a0863108ee 0x12e44ee8215141e 0x8b444f856d0976 0xafc077826f007e))) (q (q (w 0x1e6446d818502fa 0x334416080d1118e 0x23ec50080d502ca 0xee05580b71346) (w 0x23d43258b5920f5 0x21444bd8a1d0996 0x1cc1608dd50036 0x268c15f82b90146)) (q (w 0xefc6a8803b136e 0x280c65e83bb0782 0x28e598902880e7 0x26dc05181371775) (w 0x66446383bf0606 0x8544a08a03197a 0x8dc1278b8310a2 0xec0398c4b000e)))) (q (q (q (w 0x374477e8cfe80e7 0x2fa41f18f908157 0xae411380371d5e 0x2eea05bc3bb197a) (w 0xadc51c82511992 0xa6c1fe8eaf0f36 0xf0401d80b70582 0x32f41dd8941118e)) (q (w 0x280c055897b1896 0x3002055c3bb197a 0x210c75740b78172 0x1cc56380ab016e) (w 0x268c1df8cbd0776 0x18441340738016 0xedc6ee82d905be 0x198c4d186311f1e))) (q (q (w 0x2ae189800a80c3 0xedc16c82df1d5e 0x268c0308a171da2 0x2bdc21b835480c3) (w 0x6ac35e87551396 0x283c51589dd1282 0x44e46b590bb010e 0x1847cc812505be)) (q (w 0x59413a803b136e 0x3a644484061918e 0x27741ae8085024a 0x18450e82e71da2) (w 0x18613a803b1346 0x1ca05bcf0d1991 0x21ea068c27508f6 0x36dc0b1880b04aa))))))) (q (q (q (q (q (q (w 0x3563078a1d0c5e 0x3ea206bcb371f51 0x354306837d0052 0xec4db80d70856) (w 0xd44d18ed10582 0x8244a0913d10a2 0x9d435d8a2d066a 0x231c35d86c31aee)) (q (w 0x39d418980d681ab 0xec47688a030036 0x48206bc9a301a2 0x37544bd8c8b07b2) (w 0x35c50e80830626 0x4144db81651406 0x268c06883b11da2 0x9d401d8851118e))) (q (q (w 0x2a401c802f01aa 0x3b443ec82b30172 0x1bc4d183b1020a 0x1fec4bd402f81a2) (w 0xb041eb8dd10073 0x231c06181fb19a2 0xec4d18a03010e 0xf04068806f02ca)) (q (w 0x20e13a802f076e 0x3892054c0b911b5 0x1bc041806180c2 0x34405482750076) (w 0xec03780608107 0x18606880a904ea 0x334416082e50071 0x21c041806103f6)))) (q (q (q (w 0xf040b2803b1346 0x231c13a802f076e 0x275a017c0d10152 0x3c004802d158e) (w 0x3e017907a8013 0x7a017cc53009d 0x5744bb40398d7e 0x20e21a84a880c3)) (q (w 0x2a00cc01911b9 0x2744c040a996be 0x1a9400540d19162 0x35e563800a81ab) (w 0x2a070c68f0015 0x1a8c00540e58d26 0x3b634a800a81cf 0x2a077c67d0d8d))) (q (q (w 0xc6400541058d16 0x46e644800a820f 0x2a08fcd630015 0x43ac00541219e0a) (w 0x1c6038800a8287 0x2a0a4c67d13ad 0x55c0054151831e 0x576136800a82af)) (q (w 0x2a0afc3810015 0xe3c00541698732 0x66626c800a831f 0x2a0d9c6130015) (w 0xe400540cb8196 0xe6809883a8017 0x76648b836b05f1 0x27b2100c2871559))))) (q (q (q (q (w 0x2fc27c42039f56 0x47c87883ba842f 0x2cc13b8d46823f 0x155c4ee4007800e) (w 0x2cc40d740b3939e 0x89e6da8938835f 0xf3c16682a9124d 0x1cb449488cf126a)) (q (w 0x318c109422d954a 0x24dc27084e90b76 0x100c49342139256 0xa2c33282cb0c96) (w 0x39c23d89390c22 0x24f4116883709ba 0x1f7c5528b8b0426 0x24ac49b85cb0fca))) (q (q (w 0x250c2cd82a3097a 0x3a0c81642138dd2 0x84c3f287db125a 0x250449889170b96) (w 0xbcc2cd88a9097a 0x1c1c23d82268427 0xb2c2768885106e 0x24cc5b385b30b6e)) (q (w 0x7c01489270426 0x24d44968e8304de 0x12f44958937119e 0x1ba44a186f3122e) (w 0x84c49942279262 0x1ba44a18227160e 0x84e49b892b1262 0x87a113c3390735)))) (q (q (q (w 0x16dc0148927219e 0x1bdc49286e91286 0x21744a088a90dba 0x24c40e08ecd003e) (w 0x87e17981d304de 0x41ea116c26f003d 0x1cba118d00d00fe 0x90e14d823388f6)) (q (w 0x9161f7865b063d 0x403400f836b0231 0x9361a2826f2002 0x1a6438885b70b36) (w 0x41ec32d83ef0e1a 0xef455d424f848a 0x3a6457785cb00ee 0x18643d184bd09b6))) (q (q (w 0x40f2128c36b07fe 0xf52128c251076e 0x3efc1ff86f706c2 0x17e43fa8a57202e) (w 0x26dc26d86750c1e 0x27b44288f031c22 0x23ec4bd89dd141e 0x175407082511402)) (q (w 0x11dc0278be30152 0xb0417682db20d6 0x18c40cf91410ec2 0x8341a286fb049e) (w 0x62c13f820f040e 0x16dc2cd815f048a 0xfbc38686990e22 0x16f2052c0a50cb6)))))) (q (q (q (q (q (w 0x55421186790b9e 0x196c388870d0a66 0x22aa054c3e905d6 0x253c4a8894d14f6) (w 0x9161a2801f110e 0x31e2054c0a50151 0x339a127c20704d6 0x384c307825186d6)) (q (w 0x2a417c8abf207a 0x223455f42558746 0x1c4438685330b7a 0x196c1d182550536) (w 0x93483d4255814a 0xa6c660825084b7 0x196c223871112be 0x16f424f823084a3))) (q (q (w 0x2afc1f1870d0a66 0x94405480a50cb6 0x90c59b425d84aa 0x97444685bd01ce) (w 0x94612a80a504a2 0x14cc2de888d2019 0x25141f187110e1a 0x2a4052865b04a2)) (q (w 0x34a2128c2f304aa 0xbcc12886990486 0x8ce17982328487 0xbe481e81d90c31) (w 0x1a641d180a9068a 0x196c119829b0e1a 0x31241c1813884a3 0xa6c128867309e2)))) (q (q (q (w 0x196c08d820f0466 0x153c58a42338486 0x6d44a286991c96 0x111c385894912be) (w 0xbcc32d811b041e 0xa345e9861884a3 0x196c4af81b5128a 0x37fc1c4822484ab)) (q (w 0x8964b9821b201a 0xf8c386869900fe 0x30446bc804f04aa 0x312411982511612) (w 0xbcc107865b0236 0x97605483450486 0xab4379807b04d1 0x1d543a6877b032e))) (q (q (w 0x5b40478f270ea2 0x1c7441d82210ede 0xdbc1b281dd038e 0x25cc10d825d178e) (w 0x25bc46b896b1112 0x166c052827f00fe 0x1c3434c8d79009e 0x2c24608825507c6)) (q (w 0x83c08d8c4904a2 0x2a412182f30466 0x88203dc65b068a 0x7740e38039022a) (w 0x2b7203fc345178e 0x41ec51a8dff120a 0x3c0c03f83fb0f36 0x95403d897b141e))))) (q (q (q (q (w 0x31246088d79009e 0x196c08d820f1612 0x90c119825105e6 0x196c31183450152) (w 0x1fe32d862280f7 0x1a644bd82252079 0x2c246088d79009e 0x1c34299807f1892)) (q (w 0xf0418f820f0e22 0x456054865b00f6 0x3c0c1ff802517c5 0xb04835860f141e) (w 0x8347038add0c32 0x8c432d820f040e 0x35e40278699022a 0x1fc6248b091822))) (q (q (w 0x83c388870d0a66 0x196c03d83c1063e 0x2b2012c0a9068a 0x277478182ab02da) (w 0xd141b583f71f2e 0xdbc05d40ad811e 0x235c4b5897b0dee 0xe411080ad12de)) (q (w 0xca45e381dd038e 0x30446bc804f004a 0x1bec03f8b091892 0x29413f820f068a) (w 0x1c34299831f0152 0x196c03d83c10e22 0x16f4446825a804b 0x166c34c8533004a)))) (q (q (q (w 0xf04388870d063e 0x196c05280a900f6 0x1ee172819e804b 0x63203fc26f0051) (w 0x1e2c07f40a59cce 0x240437489d28153 0x2ee1b48ed0815b 0x45612f83c712f9)) (q (w 0x844107820b0159 0x13c82f83f8841b 0x255404d805311b2 0x98406d86f713f6) (w 0x10b42f586430192 0x17c438683c105e6 0x27cc10689d30bde 0x844105820f08f6))) (q (q (w 0x3264fb83b3126e 0x10bc21683eb0b79 0x17bc2f8870d0192 0x83c10881a3163e) (w 0x2c7c2f785f10e1a 0x238467e893681b7 0xbcc13783b31406 0x1c3458f859b0782)) (q (w 0x3244f185ef0be2 0x82c06d809b11b2 0x82c056820f0422 0x9a204dc211041e) (w 0x2ca436a40ad850e 0x289206dc5470193 0x97c4a241a39432 0x40842e54115822a)))))))) (q (q (q (q (q (w 0x1ba4582420b908e 0x83e3ed8a6a841b 0x463ac809b0021 0x31fa108c09b1891) (w 0x26c44042258136 0x8ce04d8e4a8463 0x3f92121c09b09b5 0x26c77d42518136)) (q (w 0x50e04d814284ab 0x63212dc09b0fa1 0x26c794418d8136 0x64604d819084bb) (w 0x2820f9c09b03e5 0x26c18340a18136 0x6e04d801a84bf 0x8d2131c09b05f9))) (q (q (w 0x26c0cc42358136 0x59e04d81668333 0x1ea0cfc09b033d 0x26c052407b8136) (w 0x29609584608137 0x12340ac838b02b5 0x20e04184aa84cf 0x9b64c181371f69)) (q (w 0x67a139c6f7130d 0x3e5413bc2c10782 0x262a146c36b07fe 0x258a148c863038e) (w 0x19ec16082e507fe 0x173436a84bd0c1e 0x2c9c52b87db102e 0x10342ab85450f9e)))) (q (q (q (w 0x2c9c19842958822 0x734431896300ca 0xa544c581c709ca 0xa5620682f31342) (w 0x2aa44a38ab9130d 0x10442068015010e 0x2a943c98f0b042a 0x22bc09b8fb50f9e)) (q (w 0x20f214ac983052a 0x24425e860f0212 0x2a6425684a70bee 0x4dc7da87cb15ee) (w 0x260c209840f081a 0x2692048c47b1322 0x2aa456e89470dd6 0x85404384bd0c1e))) (q (q (w 0x12b425381098bee 0x1e4c57b8a99069e 0x10347da87cf0f96 0x11ec4c88413081e) (w 0x129c08485fc8533 0x1f2c57b8a99095a 0x426209840f081a 0x155c14ec2f31341)) (q (w 0x4242a281c71316 0x4ac431840d0822 0x25fc04888af0532 0x11ec4c88983052a) (w 0x9cc4a3409184de 0x64414689a084e7 0x295c20584a51e96 0x1ba44d28d4512c6))))) (w 0xd2c1818273130e 0x104c2fe87f50f26 0x244484821b081a 0x14ac47b1322))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704932439),(2,14794586003383372562438),(3,8671005642625087955083),(4,128655881101459),(5,1753174),(7,1116995523670302840),(8,1085496717980836020),(10,3210102802481504575502),(12,62265066808017147323080719),(13,1085466478256726191),(15,14362787926),(16,96218407903247),(17,1139528366422450328),(18,139104395567159),(20,139102583791803),(21,31133418919791602167889937),(22,1917106),(23,1058448728715903022),(25,1945617168411000880),(26,1058448728514551943),(28,9150449851753615007760),(29,9150517408498885935224),(32,102815746965651),(33,15704997989),(34,86743637538542289527496718),(35,134702389682331),(36,12987210468605815431256),(37,45199106591100377962499118894051065862),(38,72844864978737964648726680),(39,1425454),(41,1062978719843836079),(42,138553901662310),(43,13960241230),(45,100066162573335),(46,1139540460647653546),(48,886437612163876186140134916160),(50,12618117929805699014681),(51,100067303481398),(52,27505128679287941501263894),(53,12618009843414642122777),(54,11437274089914821189654),(56,9150684067526239469746),(57,74961887160650264221007992),(58,10604036126),(60,5131994359914411246737367526473750),(61,9335137998012799221935),(62,16616688715103144019930474951534026758),(63,16980123835),(64,14027415695),(65,55497297290311987246705503494408912910),(66,9335137998013403193519),(68,1085491219147604110),(72,8892389085652200128567),(77,1049437680969285774),(79,76473228853040000707387482),(80,581901340000755290431814746247),(81,23878314304437908421132305),(82,11437526309087280939033),(83,1013416031244697630),(84,1400686011076018263),(85,12550840499),(86,10994750418568285085706),(89,1117015858930720855),(91,3209981194295308443662),(93,1058449279075877039),(96,2007267),(98,1139513522008613021),(99,36574175471421784959868953),(100,1544801199621603384),(101,1139540463869198506),(103,100949475365900790123454481),(104,927848736225615887),(105,13893132430),(106,16980549813),(107,873801144060690566),(108,936862535235526801),(109,36573843362474465589395478),(110,36574286196931570010882095),(112,16443531443),(113,8633918487047965851782),(114,1859763),(115,16980549845),(116,86448526675474818955157523),(118,1728691),(119,1117019165787865203),(121,562165413741641321675455296180960576946210),(122,837755294678491163),(126,34154552733074675485499430),(127,1585333595798208599),(128,1585388572990251095),(129,849264348114804446113095409689),(130,2007219),(131,12550824083),(132,103674281421040106347290691),(136,8782530970267750569991162705494047),(138,1135012671697158205),(139,480377258760510184502022226058),(140,4464634536726975143992),(141,139104060448981),(142,9297870661063897899023),(143,7158183480145334190214),(144,102258473951255),(146,1139535512979595432),(147,106394622720041111435591705),(148,2066283061724846432270),(150,4178656755611262944001057986052230),(153,8670987641421523443881),(156,1917123),(157,76473450479738993235148974),(159,108203325476538537428508710),(160,128655343976476),(161,846779546028277914),(162,1139544861915750605),(163,1581239),(164,1917043),(165,2398346976348290105366),(166,9150670557827942711496),(167,7084369466306188484638),(168,9334926302440825528454),(170,9335137998562622144688),(171,76473450479738444486033577),(174,139102986346653),(175,139102516641949),(176,139104932995265),(179,76170997641370311213834382),(180,106115422920874),(181,837756402578743323),(183,1916979),(188,1080966172666748955),(189,36572404367796484641603598),(196,76473708761182573151494313),(198,810744151738220686),(199,71031550081329411241623686),(200,76473745654670719161221198),(201,1085497266461548689),(204,9335106467318923387074),(206,2398346971400487780369),(207,1139543212648005808),(208,4464404830053416173606),(209,9298276029016866521177),(215,16624574865262352122691598),(216,71032878224385271357874344),(217,139104060145845),(218,9150449853955188408377),(219,1135013219238117472),(220,103366957998188231465033759),(236,102266795728953),(242,7600878292668978028559),(243,511841506800300719987525046715560516452374),(244,98531328466168114862940166),(249,98967590600871),(250,873792345753075846),(251,873796743799586950),(252,124804368777350),(253,927828394523099279),(255,14905419600110310195234),(256,91277921235013572783104045),(257,1117015860944019485),(258,1697904891965726746),(261,12987642858152588345360),(262,1134987379708313691),(263,1855545175393927185),(264,1085491219483205826),(265,8154402232967904018479),(267,554660311501097625746096128143),(271,123707273224246),(272,9150449851754554531870),(273,128655343943704),(274,1013429226861772953),(275,9150449855604658192552),(276,9150666030035837517881),(277,31133049957884130555584529),(278,1491030),(279,932341891634372743),(280,98968060395688),(281,8892344074404938547394),(282,9335137998015013961908),(283,1035927981128999046),(284,788217356300263559),(286,5030631862445970944704155878948920),(287,36574175471427282517827601),(288,5030631862445306618670890688716847),(289,1085484072456282306),(290,554661821994100195746759786551),(291,8855364983772758269967),(292,8782530966338704686193726175043598),(294,70730425453558485293432887),(295,8486344547104082747565),(296,6641602578040927518875),(298,98967590625448),(301,1085484072456175761),(302,6899893026069574566044),(303,76473450376141908490027165),(305,75264524660117768198791362),(306,1135033562148757543),(307,25577393817150391245302906748612830453105021763590),(308,10994736881380184383498),(310,1540348724801626143),(311,215),(312,5030631862445970836595770831593519),(313,1523779),(315,1139543212646965297),(316,5571209477225171050546),(317,76473450479738993033724076),(318,128658295873575),(322,62569069307998211073687698),(324,626464155262989642046305091622),(325,4169432588352093814832),(326,96723400707168341942870071),(328,87417617408024),(330,72846451533834637116112951),(331,604187585622731814663048880192),(334,983107),(335,9298240006267967332527),(336,4766859013517517274544288597885006),(338,8855473096552094556231),(343,846820507706706249576388157522),(344,92919940833326),(375,29319845722928921512116294),(377,249),(378,911198830801286066893874798640),(379,626470506329994821430339289232),(380,1523832),(383,36574175493948582075613232),(386,1010265462141132823407404638274),(390,11289920815357093109778),(394,7626800098753644282063944331755574),(395,70730646882074903283318943),(397,1585329197751697487),(398,911198831170329078187952701488),(405,614088990132318099605914255407),(407,115),(408,124528251687765581784162329),(413,8301998709604642701335),(415,837769589873172507),(417,111230030909170938604486760),(427,101250895091998261088796686),(429,9150296712869919252510),(436,129205704024239),(443,11806974655902626881592),(446,1859799),(447,15705006261),(451,31133418915283601272782865),(454,225331384312119664761597247502),(456,475423984420481293670821388302),(457,9335137998015014084814),(458,8301976199303757439023),(466,18438295717155610424459286),(473,183),(482,1085463728806281351),(485,1012731670813146649329471389730),(487,1072086299601892661338254336017),(488,9298194926832661831741),(490,2515266397298923014271456770277404),(512,106394622747099001271402576),(515,36574175475925385258328089),(524,34155991763778153507987503),(527,14794739153262386675778),(532,8486434621845811880075),(533,1080969475833340048),(540,309521583406471141107037642808),(541,34155733468823776118898735),(544,12987070844371909402653),(546,34155733486820580630077454),(548,36573585072016539659739153),(550,103367622153040725921095702),(554,12483428368),(556,2515288693821595278891962281033762),(563,72845455409661261185933454),(567,86748065148960638346387478),(570,72846525437937515333279914),(572,76473708761182572614697112),(573,231),(574,117269494288334069109948482),(575,29319845722925073020043334),(577,8671005660219421343883),(578,113263389532298),(585,1855545175393804336),(593,1058467422225785007),(615,122407908650548009959440401),(646,2515308503280075497716417898545186),(657,16617236399593237087901235419493253126),(661,8486466157489234174016),(680,123323051700608133906350132),(688,123314123386405014953541657),(692,2434136767347830231678982132613144),(694,1053956125546889354),(701,1085497266461343889),(723,138553498763357),(728,138548934877277),(735,138553297805468),(747,128657693171867),(748,194621209395299),(750,1917143),(778,1349335297463611990350640413746811213680492578),(806,307042076882487431396084695084),(815,9298244509316563935374),(822,121509860958363),(824,9150512907648506642489),(831,1585320400987488281),(836,1819518576525467666),(838,4169432588351825117201),(845,13872496542212319518776),(846,14942313105852063088706),(847,13724936101522781667380),(878,963870386419859479),(882,936862535235395729),(894,4612231005115496538168),(906,14351864145614343323654),(909,14647012050793696149510),(910,14315123789751604543522),(911,2312442300355490579888528234397714),(913,15089733908562725388294),(914,15089887040847405711394),(915,3449143),(918,3547439),(921,3318025),(923,8486322025807008301102),(924,11142342363015744405542),(925,3481873),(927,96722736412686113875361838),(928,3318037),(930,3449113),(931,3514649),(932,3547417),(933,1292558934397468686),(934,3416349),(939,3514655),(942,14647165183078376472610),(944,129206173704365),(951,3186987),(957,3481903),(965,2892087),(969,3547447),(971,436899197472727065),(972,932341339932188702),(978,4169432579004432842800),(980,2515308503280075497729613917339700),(981,3318087),(982,1035908187906162790),(986,1080944184179867760),(989,2951834876848101343246),(992,3514703),(995,1139539913106481325),(1011,2040035),(1012,4103505916690493054526937070523963172245274690),(1014,62476231120297846563851675032787419202),(1030,72846488039968137544212536),(1031,14757953769650516557876),(1038,11437373169657520209951),(1049,623996742093032377856596467912),(1055,1585333595798167632),(1067,9150548933144977547322),(1089,4169432588351825379376),(1095,9298086840439994327101),(1096,1139543212648169641),(1107,1585335794821455960),(1118,138550948593688),(1128,819735405792378934),(1130,102264380407942),(1132,864790096045736000),(1138,80273610948698),(1140,1008886590141939808),(1144,1445717610041311280),(1148,282270278373146871828672757766),(1157,2398328957551734112270),(1161,9335061411529963667552),(1163,12483739702),(1164,57128644878783260614418486),(1169,138550679658550),(1189,13825949774),(1196,16913350842),(1208,995394484165582994),(1223,130881457249631660283256854),(1240,15705161806),(1295,138554573144176),(1306,3383655),(1307,2941249),(1308,3383583),(1309,2629919),(1313,9150621011627119288416),(1314,9150621011629736509529),(1315,69518842983037269615321177),(1316,3088695),(1317,106394622792125097779667036),(1323,3547457),(1324,194068164837424),(1328,3449209),(1329,36574175471422335386845231),(1333,1585329197751697425),(1334,8264979067335235330075),(1335,3383599),(1337,207264452149336),(1345,12483543070),(1348,3579064711049407315990),(1349,4612122915974116933661),(1350,16107651184),(1351,15436562534),(1352,8855473062466563088465),(1355,4464634531777360625712),(1362,3547423),(1364,1058448728514674830),(1366,11142297321521979711530),(1369,1441214007528063023),(1373,15033909344),(1374,1585329197751664657),(1375,1917114),(1376,1116992773347090489),(1377,12987471685631076999248),(1378,124523824041332732282282032),(1381,1013423728900579470),(1382,11437526296992653131814),(1384,1085491219147604103),(1386,1523837),(1387,1771099123350428139534),(1388,1288059732078305294),(1390,1139543212648366288),(1392,1771099121151404851214),(1393,1139543212648317130),(1395,2398346971950243561486),(1397,963850593868234838),(1398,1288079523287638030),(1399,3514721),(1400,2892097),(1403,3481935),(1406,29319845686869334409003022),(1408,2064570),(1409,707150362641645626),(1410,1134987379708313724),(1417,3383607),(1419,11843201539279130247199),(1420,2398324453952576495638),(1421,2810167),(1422,23878351220449002249248790),(1424,3449175),(1427,3383639),(1430,10588822942266880737311),(1434,26599578080273431238426646),(1435,1139544862318485692),(1437,9150593984536427307062),(1440,9150593972441799458873),(1443,932341891634380959),(1444,14315123807345938333762),(1451,842269348257251467),(1452,1062978718233223343),(1453,932341340804694166),(1457,3383631),(1458,1508772402132869200),(1463,2941271),(1466,1139543211641249949),(1470,2398328957551734079502),(1474,9150670557827942449320),(1477,3481969),(1481,1441187618644942865),(1484,1035877396009836583),(1485,1035927975893524519),(1492,31131869222130632009891854),(1496,13872496542762679066649),(1503,7651115062),(1505,4464580488031405129753),(1506,121509860958346),(1510,13872496542762075086873),(1511,13208332681418425950255),(1512,74962293200719307437891782),(1514,129207784136843),(1516,129207784038539),(1518,11806461178466844139537),(1521,1139543212648317098),(1524,1058448728581857422),(1525,36574175493948579860906031),(1527,1139544862318485724),(1533,34154552728568326877552662),(1534,2398346976349900914710),(1536,103915594293390),(1537,96218677321870),(1539,7084346957107501006992),(1541,1085481323139809415),(1543,911200341589544643311241584688),(1548,1085491220020134095),(1554,1080969473349263407),(1555,1288077325875011610),(1556,1085492319867273425),(1558,3449191),(1564,124528694463666546408955960),(1567,13872496542762007986201),(1576,3579082729848245289008),(1580,13208413754460270772294),(1581,1585320401323089945),(1583,72846488431799447537066040),(1584,6715263390866586460175),(1586,4464580488581832212536),(1587,15704965174),(1592,2066283061724846407694),(1593,1441220604597829661),(1606,138554170064950),(1613,1396214294534086678),(1615,2066283061724846440470),(1618,4464548965583463874585),(1622,111225640025577860218232911),(1623,3247018808627060531226),(1624,1585333595798102089),(1628,1139544860908806301),(1629,1002758937318736161087940681743),(1630,102816485294234),(1631,65289853400927223210492040),(1633,106115489013809),(1635,819754099772031030),(1636,1288077325875011598),(1638,911200341774156197037389709401),(1639,3514711),(1643,103674724075314193145274424),(1644,26296534923594534450774047),(1646,1139543212648267957),(1649,36574175471427284195794969),(1652,1022419930287661190),(1654,15201080974476223193168),(1656,931043344219167655751412547668),(1661,299610809352784943350660063249),(1662,36573585126071831024336951),(1671,1585335794821431325),(1674,123616354638624696635285538),(1686,1013431426086387854),(1688,129205704016046),(1695,76473708761182573084483798),(1696,123160135016604),(1697,112736502093620529255030818),(1699,8486322025257252274310),(1705,896312544523829383),(1707,936862535235526815),(1719,103366643761299),(1727,8634008580482332352650),(1732,67707557569739948162424879),(1735,11031603344631304355874),(1736,34154552728566677006131222),(1743,8486511180284925698087),(1750,16913006656),(1751,16913268832),(1752,13825450062),(1753,16913121358),(1756,16913399920),(1757,31133086873890274500878350),(1758,12617969311018801094687),(1759,31132238179530654429159446),(1760,16912924726),(1761,16913317990),(1762,3209985700644520189966),(1763,16912728094),(1765,7600923336362504347663),(1771,837768498281513018),(1779,842260551761551502),(1785,102816753819818),(1786,101716571013289),(1791,1139539913509134509),(1793,842269349196808334),(1799,1008908581582118970),(1801,1139543212648366256),(1807,9335151511563211866284),(1810,8670987641421523443850),(1816,8892141388779454971934),(1819,13577348635934797389872),(1825,15704768542),(1832,9150422813659485626426),(1834,9150404799260976144438),(1837,1117015867252736089),(1838,1914087023150120998),(1841,8892344068353730928655),(1842,127004197142558),(1848,31133418919791602235465750),(1855,8855364996965891448886),(1857,7600878300365559554063),(1858,100949106403997718168330257),(1859,15235178663),(1864,9298086833846011830353),(1867,108202698242195238399959087),(1870,9298194954321929101383),(1871,579425459516324627911827079302),(1873,70730646913613844503167147),(1880,711654513434615946),(1882,7600770212331275804806),(1883,138554170409056),(1889,124806650757288),(1894,9150548930945954291766),(1895,13872496542763753201720),(1896,8670843516337842946223),(1900,14362820694),(1911,138554169868318),(1914,8486430102296889712670),(1915,1139513522210095258),(1919,8486430115490425069607),(1921,9150620988537844391975),(1924,100949106358957323512569887),(1925,11437373169657520111647),(1927,36574175471422335386771481),(1929,1441214007528095791),(1930,3210026233041032364057),(1933,1288072927291629590),(1934,9150666047630171045977),(1935,2398328957001978265617),(1945,747805852612901954708832616486),(1947,14905527722240192970804),(1948,123617129618052973334986786),(1956,1139539912234213546),(1957,1085496716705767594),(1962,1292595221972615247),(1964,11437733493362508881970),(1965,117570471175457090184601610),(1969,8597218666330316988586),(1970,13023667059206975119382),(1979,122406174417886809864421391),(1981,1139543212648169648),(1984,1085495068646301872),(1989,931043344219167655751412285492),(1992,138555110015096),(1993,2064618),(1994,1441218405574606903),(1996,16913465464),(1999,1135043453593067613),(2003,1734183115005848895502),(2006,1917111),(2008,1771099121151404851217),(2010,188030850195478),(2011,129205167022126),(2013,7158129427602614665262),(2016,3209985700644520189978),(2020,108202661326189092844003375),(2022,842268248410013742),(2023,932341341542989959),(2026,3210026235790281293849),(2028,138554169819160),(2030,16912678936),(2043,596758433196515690610768224312),(2045,15704752156),(2048,15705309280),(2054,15705047104),(2058,13023946287331674546193),(2059,96723215973965195295293487),(2061,13577312604388730609711),(2065,8265136755452319170704),(2071,16108044400),(2074,16912613392),(2075,15704653840),(2078,12886425664),(2079,106691504047167206748184593),(2080,206716307021912),(2081,963870381855465495),(2082,26296534905579585715617823),(2084,86871888846983),(2086,4169432579004432842769),(2087,864776896872423488),(2090,113643491624268673533354039),(2091,13208332681419566997542),(2095,74960116241692341310070841),(2096,702640713217318928),(2100,138551351525440),(2105,106114751733806),(2106,1139535513248047272),(2107,136355146842232),(2108,128655343992862),(2109,16644915320),(2110,15705358438),(2115,138553498271835),(2117,12483493912),(2121,15704719384),(2122,16913031354),(2123,1013396787307986972),(2126,12987588777571517210712),(2128,102266662387880),(2129,9150422813660022513722),(2130,8486466127797655748697),(2133,9298122867041077305433),(2136,7083986621301373788185),(2138,31133086873890275574669337),(2143,7600743172038122463310),(2151,1116998272919207993),(2152,4665464298171224442130085615886358),(2156,1080977166776877137),(2157,2066283055127776673814),(2158,1139543212648112304),(2159,8855364983771751915550),(2160,11807033199947460124720),(2164,8486322008206566809616),(2166,10551893424772149927961),(2168,7158178969948368552070),(2169,96721223748140282277273656),(2170,106393073049398993081827392),(2171,8855473083357954695207),(2172,72544035498842526474166311),(2173,2398324453952576544793),(2175,279801047644856420970621222932),(2176,31132754692872166214721561),(2179,299605367821352953635127107606),(2180,626472622171607642005485142204),(2195,1585320401255915597),(2204,1058448728514699406),(2205,1058448728111824942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576215 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f44488125076d 0x2f8c14a897f094e 0xc0c3f987c1081e 0x1fd43c9834b04e6) (w 0x17f44c386e9134a 0x242420684130436 0xa5623d89910122 0x25fc164857b1079)) (q (w 0x12f41ee84a712c6 0xa9c1608f7b033e 0x2694327829504c2 0x1f0413989870dd2) (w 0x17f43fa87f30e5a 0x103404889090436 0x11ec4c88413081e 0x5413789828123))) (q (q (w 0x2fa45a38087115e 0x5613a8411081a 0xb944b1836b0539 0x19ea00ac015052b) (w 0x268214ac091052a 0x14c4b1836b0fce 0xd147b1847505ca 0x3ed2029c27508f6)) (q (w 0x30b42fe834704de 0xa5425e84a70f7a 0x103c206810900a6 0x11ec4c880910826) (w 0x258c0ed886280a7 0x218a084c36b06e2 0xdac1b88963038a 0x261a14ac2f31342)))) (q (q (q (w 0x744047888b15da 0x4244b18863107a 0xbcc4d0836b06e2 0xa5445787f5154a) (w 0x1034209821b0bfa 0x24423d89911212 0x14c00a897e8213 0x5613980910212)) (q (w 0x544ca86f3130d 0x155c14888ae802b 0x10342a2826d00ca 0x31645b789830822) (w 0x104c20682f31342 0x264413780151332 0xecc494401588f6 0x840d64015802a))) (q (q (w 0x8652b8aa507fe 0x14e4f7802912d9 0x24604b81770355 0x2c0a04bc25b0cf1) (w 0x6040bf83a3041a 0x2aa489c82368213 0x32f40c64181809e 0x8de13a91391c06)) (q (w 0x24c20d8c2070361 0x332449542079992 0x40c032425b9162 0x9b6512887d1d3a) (w 0x7a139ca5914d5 0x16743d442758aae 0xe32148c0150b3e 0x2741ab84ad0b26))))) (q (q (q (q (w 0x6b465d81a8852b 0xe4c66e4299802a 0x7c482b88ea853b 0xa7411a42a783d6) (w 0x21c0b28236846b 0x1b4214eccc9184e 0x86c05242a99492 0x3e5451d8cc88567)) (q (w 0x2a341378022856b 0xc9c14840239b72 0x1f6c36885c9114e 0x1d4c51c845314c2) (w 0x309c6578a891f82 0x24f44fc8229026e 0x116c14842b7943a 0x1b542e488a7064e))) (q (q (w 0x28e453087db0da2 0x6a45448c9f0ea6 0xaee00a86148523 0x1215ec0150e35) (w 0x543914005802a 0xb3600a87e8857f 0x1a72167c015083d 0x545a442dd802a)) (q (w 0xba600a871485c7 0x1f2175c0150fd9 0x547bb407d802a 0xbee00a8f5a85db) (w 0x23e217ec0150c99 0x540794307802a 0xc3e00a84ce81e7 0x1582124c0150491)))) (q (q (q (w 0x542914311802a 0xc6600a85688627 0xc12088c0150221 0x541e74305802a) (w 0xca600a847c863f 0x3d200ac01504cd 0x6940b540f58316 0x99e0d2805a82d7)) (q (w 0x42d2150c2a1046d 0xba417143338ab2 0xba61a6869b0616 0xecc4a183a304d9) (w 0xbbc2c9847e84db 0x27bc2d381a31d22 0x3a744dc89df038e 0x9bc4e682f304da))) (q (q (w 0xf24168871e85df 0x2df46e280f9079a 0x47409b822b056a 0x28141b582ef1192) (w 0xecc4a183a311fe 0x9bc4e68a111372 0x228442982f3144a 0x4dc1c381b6823b)) (q (w 0x25f40e288531192 0x26e44a1826d023a 0x273417983b31422 0x42ac015411d84de) (w 0x273443e812b139a 0x1bbc08e8b008057 0x17cc06684a513be 0xe1a015c02b0376)))))) (q (q (q (q (q (w 0x273401588c9026e 0xac1d989428057 0x742cf83128057 0x5642e485cd08ba) (w 0x1e443a38aef02b6 0x4a41a68c9f00c6 0x5dc00a40cd8246 0x2b642e485cd003a)) (q (w 0x1d5c577815b0352 0x1a2200ac1230e8e 0x3ac29281130e82 0xc1a00ec32702b2) (w 0x9c2cf845b05d2 0x2b642e485cd02ee 0x1d2451c87e50352 0xd3c193801d0e86))) (q (q (w 0x207c3c88bb10daa 0x159c09180cd002a 0x761b48138802b 0x7d2013c1c912c9) (w 0x18443da40cd8272 0x72c00c41138686 0x1fd439682ad01a2 0x4fc575411d8436)) (q (w 0x269c571826f0f6a 0xbcc47289a30dd2 0x98408e841703f2 0x1eb41d988d10436) (w 0x334252804f08f6 0x9bc575411d83ea 0xab43be875704b6 0x13c468821b01a2)))) (q (q (q (w 0x32b43da40d1894a 0x20041798ae31346 0x4a63748a6f134e 0x86c20b81f9055a) (w 0x105c0fc8128827f 0x1ed439c80268253 0x83420b81f915c6 0x239409f80190252)) (q (w 0x192c08e88e901a2 0x98425280cd0c82 0x105c1d988d10436 0x11ec3d681f903ea) (w 0x44c4d14019809e 0x10840fc82f315c6 0x2622013c417084a 0x20040138b050dd2))) (q (q (w 0xab40668a6f0c82 0x98402b80d3010e 0x105c1d988d10436 0x13c23d87ad03f2) (w 0x660fa80191302 0x7d400c801d11a9 0x32c417d83288033 0x28143ab8aef0122)) (q (w 0xb8a00ec5a111fe 0xf6c05d40278abe 0xb0433c8c2480af 0x336058804e8177) (w 0x3e4a068c2e7009d 0xb3418d40d38052 0x17740698abe8227 0x1e4c64d807081a7))))) (q (q (q (q (w 0x172408c87e50d32 0x1234167880e80e3 0x1b54087810d08c6 0x17342e48d0f179a) (w 0x2bbc40b815902b6 0xd343c88b130e8e 0xdc401681490606 0x2a2c4e7410d8ace)) (q (w 0x43e449896b13be 0x335a08ec26b009d 0x1bfc08c41298b36 0x4661bd86fd194a) (w 0x4fe410898f102d 0x13a0a4c29d009d 0x8dc027415ba1e6 0x6de069900c82ef))) (q (q (w 0x6c20fac377009d 0x273a106c14705ae 0x28ec1bb422b94da 0x643244237853a) (w 0x93a00bc017082e 0x7ac156401985b6 0x9144af424f83da 0xdac1484245924a)) (q (w 0x39c121425b826e 0x9b616c81b084d7 0x35606a83ed166d 0xff41fd82d50071) (w 0xc6c07f89b68523 0xab65968cc8853b 0xad62ec82bf0fd5 0x4dc15fc26f1db1)))) (q (q (q (w 0xb3e0e98e50859b 0x5765ba815d1bad 0x250a168d061108d 0x28140d189ef04b6) (w 0x19443041a3944a 0x12fc2d685ca84b7 0xb66188830485af 0xb6e16b83730e4a)) (q (w 0xa7607f829d1439 0x7ae0f5873911e5 0x214a139c2d504e5 0x8940b1402b8056) (w 0x19ac147845885c7 0xdd41bc83f71c6e 0x333436a42e78c22 0x1e845308b8b1d9e))) (q (q (w 0xba630883fb0f3e 0x24920abc18902ad 0x1f9452b828d0766 0x2afc1378ed901fe) (w 0x5720c4c2f91602 0x6244a885b702ae 0x5764a48b01157e 0x9cc22a81cf10bd)) (q (w 0xecc49281b5002a 0x5e4469895301ea 0x5ac4a7859102ba 0x2e2c607401585f2) (w 0xffc17487a10782 0x20e416a86c5036a 0x11ec54782f903ae 0x1e207acb010b6e))))))) (q (q (q (q (q (q (w 0x24940da8137059e 0x16dc07a8ed90766 0x5740bc801512a2 0x2c044a785910b2a) (w 0x2ff200ac2f902d6 0xecc19f904303b2 0x1bdc1d583a704de 0x1f6c07f4015802a)) (q (w 0x28e409081a880f3 0x3d6492828d0f36 0x158c5c58aef0225 0x31943d087a30abe) (w 0x44e26386111f2a 0xffa090c4d72099 0x1e6c1918f8b1a86 0x1d4c51c814b14c2))) (q (q (w 0x3b646138fc1026e 0x3d44ad861104de 0x2afc1d98925036a 0x234c4af896112ae) (w 0x54197847b12a6 0x2b74234814c81eb 0x9bc821415d8c9e 0x4fe09f86d482f3)) (q (w 0x7640bc83a50295 0x3d437b83b3122e 0x20cc0444015802a 0x52044c4e50cbe) (w 0xffa00ad03d15aa 0x67a07ac36705a6 0x4ec5f1827b0526 0x9140e8908a8277)))) (q (q (q (w 0x42fc4db41798f2e 0x69c1d4874a8313 0x354c6a3419f835e 0x330c7b241a78976) (w 0x21140598abd0d1a 0x9bc0ea8ed92086 0x5ac17c861107d6 0x51c5478a8d1602)) (q (w 0xcfc37b82f308f6 0x11520d7c1470456 0x12f486c84d701b2 0x2cc6578a890866) (w 0x2a341378ed92086 0x24c44e782f3028e 0x3660a386f7035e 0x39740d7c1f10569))) (q (q (w 0x18441a880990f1e 0x2a3417c8b9b1752 0xeac1d682cd151e 0x1bc4318817502e2) (w 0xc240d741718dee 0xd442fc8099012a 0xbe45cd8611033e 0x1c9c6168a8f151a)) (q (w 0x5c416681a90ea6 0x13c0698631028e 0x1bdc378847b01b2 0x119a06cc147122e) (w 0x1ea058c4e90162 0x34c580816b07d6 0x51c821417181b2 0x12f441f417584de))))) (q (q (q (q (w 0x2c0417c864f0cf2 0x5d40d48a390fb6 0xb941378ed902e2 0x5c606c80d30dee) (w 0x3540aa82f12141 0x5ac012864f07d6 0x34c40a389171602 0x5ae37b817482ab)) (q (w 0x252c5cd809d033d 0x11ec0a386f7122e 0x5c40aa804f02d6 0x11ba0bac0d901a6) (w 0x2e6c059819f010e 0x5d41378ed9122e 0x13c0aa816b0352 0xbcc23d814702e2))) (q (q (w 0x2aec06c80d30dee 0xd3c190830681b3 0x18c10d809906a2 0x51c166892480c7) (w 0x9bc0bc8ed882ab 0x25440a381a5129e 0x6b206cc0d905e6 0x2a943c981a900c6)) (q (w 0x1b542ca820482d7 0x217c42b837101b6 0x9bc76c894f03be 0x257c3088147124a) (w 0x256c0aa895705e6 0xcea06dc0d908f6 0x69406c814704de 0x4fe1b8813e82ab)))) (q (q (q (w 0x422c09f855d057d 0x245c0aa80d903be 0xbe430880db028e 0x36e546847b151e) (w 0x5a09fc3710da9 0x6ca006c00d0026 0x55c7bd90a1080a 0x245c580864f004a)) (q (w 0x36c06c814709ca 0x6cc850401385e6 0x9411a815720ea 0x4c48b8b010c9e) (w 0xbcc06d80d9028e 0x105c57190948027 0x2afc06d80130836 0x5e25e867e8027))) (q (q (w 0x3663e787930565 0x36e1598b1b00c9 0x55600981c51505 0x255a0b8c0131505) (w 0x217c41c895f047e 0x2a3c671908a82eb 0x8c0ba86f713ba 0x5540b8847b0392)) (q (w 0x8c26b845482eb 0x5540b881c902ea 0x41e2011cabb05e6 0x4410b41558026) (w 0x3dec86e8e130136 0x4ec03d82e507ce 0xbe409f908a8023 0x217c09f895e80f7)))))) (q (q (q (q (q (w 0x183c530807a8137 0x10142e48e130fba 0x2fbc59b8e5b0b36 0x58400880c106fa) (w 0x7240e28023004a 0x554008cb0102e2 0x9bc0958ed880f7 0x41dc0a08223021a)) (q (w 0x4401181610086 0x256403d81bf038a 0x5c2008cabb0022 0x13a011c011039a) (w 0x2e40274043817a 0x2e615c804e80f7 0x13a05ec2e1009d 0x2fc027410d85ca))) (q (q (w 0x4ee16f804e817f 0x13a09fcc01009d 0x2d6402741419806 0x5866bf804e82ab) (w 0x13a0b8ce31009d 0x389402741759bea 0x67e554804e82f3 0x13a0d2c799009d)) (q (w 0x355c02741c996b6 0x7567e7804e839f 0x13a0f8cb57009d 0x128c02741438286) (w 0x85e1518c06840b 0x3a8a111cf63009d 0x634027422b8546 0x19e033804e831b)))) (q (q (q (w 0x13a096c12d009d 0x214027423f9da2 0x9161e2804e810b 0x13a13dcbe9009d) (w 0x8bc02742398472 0x4ce099804e845f 0x13a142c285009d 0xa84027401b8036)) (q (w 0xa8615182f68527 0x13a151c317009d 0x10a4027418f831e 0xa7e14f804e856b) (w 0x13a0b3c167009d 0x1cc0274035806a 0x3e007804e80e7 0x13a01dc03b009d))) (q (q (w 0x43c4027415182a2 0x6600c804e8573 0x13a08fc11f009d 0x840274007800e) (w 0x6c60d8804e8043 0x13a106c20d009d 0x8dc027405780ae 0x2c6058804e846f)) (q (w 0x13a0d3c1a7009d 0x2d4241404f84da 0x3620d800c816b 0x460088147122d) (w 0x29a136c10d0171 0x51c00980110046 0x4400a8a828023 0x428c539809a8027))))) (q (q (q (q (w 0x25440de81c31c1e 0x25144a881211072 0x18440088345036a 0x256c009895712be) (w 0x8e008903c802b 0xf0c22a81bd1125 0xdac3088c650242 0x2a3c4ec85570dee)) (q (w 0x5437b826f003e 0x2aec00983450046 0x203441f401585f2 0x7c55d809b8aae) (w 0xdac327834504de 0x8c14687a315de 0x3f244d64015802a 0x5600a82f8814f))) (q (q (w 0x2bc0aec15d0971 0x4483440af89d2 0x5600a8b00836b 0x32212dc52b04b5) (w 0x215a064c0650aba 0x1e7c53086d504de 0x20e430882d507fe 0x319215fc95712b6)) (q (w 0x2a3484586110aba 0xb341e18892859b 0x9bc00f8a8f0dee 0xd140e381cb057e) (w 0xdac00a80130382 0x157411640238046 0x84462f81c72116 0x3481e81d90236)))) (q (q (q (w 0xd1400880230c9e 0x322011c013002a 0x17d403240c9886e 0x1e6c5898b27014a) (w 0x4542ae8f9518ca 0x9bc0e088bd003e 0xdac1a28011038e 0x540118055036a)) (q (w 0x4617982f90026 0x42009c0d10161 0x2bc404d401188f6 0x2bbc04d4015851a) (w 0x15627486e48047 0x2042058c29d003d 0x4455f411585ba 0x15621980548023))) (q (q (w 0x30920dace9f0ad9 0x98c0c841c18396 0x10ec1204191894a 0x84616b82d883b3) (w 0x25f2008c011122d 0x98e4bd896d0882 0x2842008c3b30021 0xe8c008402b8056)) (q (w 0x1fe03f8010853b 0x230c1148237138d 0x441fa893d04de 0x2ae0558010857f) (w 0x42166c3e10021 0x3edc00842cf87be 0x35e06b801085a7 0x420c2c1850021)))))))) (q (q (q (q (q (q (q (w 0xec400842d5876a 0x5f60be801085af 0x420c1c1830021 0xedc008417f82fe) (w 0xb761dd801085b3 0x4216fc3e50021 0xa7413442e1877e 0xb9614e830c84d3)) (q (w 0x4208ec11d0021 0xebc0084107820e 0xbc61f1801085df 0x4217bc7c70021) (w 0x2464008415582aa 0x106020801085f3 0x42182cd6f0021 0x5e400843079bce))) (q (q (w 0x67e0cf801082f3 0x42184cfcd0021 0xa74799430b9be6 0xc4677b8010861b) (w 0x42189c29d07a9 0x7c400843179226 0xc86674801083e3 0x420adc15b0021)) (q (w 0x81400841438286 0x97612e8010840b 0x42017c02f0021 0x4b4008405d80ba) (w 0x8fe11f8010825b 0x42042c0850021 0x1cfc0084323a276 0x79e14e81e68653)))) (q (q (q (w 0x42092c1250021 0x9ec00843359bfe 0xcde14e871e84f7 0x42062c0c50021) (w 0xa740814117822e 0x38e07180108207 0x42099c1330021 0xdfc00841f583ea)) (q (w 0xa4e14980108673 0x4219dccb90021 0x63c008416982d2 0xad615a8010831f) (w 0x4214fc29f0021 0xd4008416782ce 0xa60148010806b 0x42004c0090021))) (q (q (w 0x32f4008407380e6 0x3e0078010867f 0x4201dc03b0021 0xae4008415182a2) (w 0x2b614e80ac8573 0x4200cc0190021 0x14c008411f823e 0x426084801080a7)) (q (w 0x420c0c1810021 0x524008417782ee 0x15e02b80108293 0x18a008c2370021) (w 0xa740b54063853a 0x8de0a0818c82d7 0x2f4117429d8612 0x283c0dc89b6845f))))) (q (q (q (q (w 0xabc59d8557118e 0x309c45641b9803e 0x295c55283fd124e 0x331c043817a855f) (w 0xb0411b817111b2 0x26e20b8c0bd021a 0x15b2015c9ef0056 0x84410417b807e)) (q (w 0x1844158813720aa 0xae412a836b0016 0x6dc721826f20fa 0x2419c902f18ce) (w 0xb4c83d82d3023a 0x7ca010c2d32002 0x7dc14282f10562 0x10419f82dd05c2))) (q (q (w 0x39c20f9c2b50042 0x131c0058557026e 0x41ec4d8826f20fa 0x7cc8178c671c86) (w 0xac6169900105a6 0x2a184c0e50265 0x390c137836b19b2 0x25da005cc67036e)) (q (w 0xc2400542bf857e 0xf0403981f30613 0xb7c12e82e10606 0xac416e82f1067e) (w 0xac61698f9303e7 0xb840fb80430539 0xa7a020c041067e 0x7cc7c981f781ca)))) (q (q (q (w 0xb20f9c2b105c2 0x10c0bd429d85aa 0xb6418280d7050a 0x28e42d8820e82f7) (w 0x3340d58321206a 0x36e46e380870086 0x1fc069829f02ce 0x66c38940d382ca)) (q (w 0x8c419a865701c2 0x412416f82d90156 0x6ac04381810646 0x9bc13a419b82ca) (w 0xbc411b80cd0092 0x12616c82df059a 0x12e425e8ac50639 0x3eec021803f0582))) (q (q (w 0x12408380d7050a 0x1d5451c8b8b0fb6 0x8da01fc03b056a 0x33402780490156) (w 0x4843d1883115de 0x88445686110652 0xec01f819b117e 0x31941b58dc0807f)) (q (w 0xb642ab83c11b5a 0x9bc30880e5003e 0xafc01f829f1b86 0x7cc06980210076) (w 0x5ec16b802c807f 0x8415a81f3007e 0xfe5ea81788043 0x8b2024cf9f0635)))))) (q (q (q (q (q (w 0x413c87a40d38292 0x41e1e082df1f2a 0x1c4c03b82050909 0x38417a864b02aa) (w 0x41c11f82d90582 0x28e45c5879b0fb6 0xfc16980d30eaa 0x2ac16c407780fe)) (q (w 0xc8c0278125198e 0x41e169808703ca 0x1eec0d5858f1ea9 0x39fc498892d020e) (w 0x1de01f816500ee 0x1e941e082c1047d 0x88445686110226 0x22ec45988bf21be))) (q (q (w 0x1bec31880771152 0xc6203bc07f057e 0x173409b845f0b3a 0xc0c1a885f90b96) (w 0x124c3938c2d0fb6 0x1d4c51c90fb05b2 0x131c10a81250582 0x67c191827b01a6)) (q (w 0x25044bd89b713ba 0x2804463800f141e 0xb4c03f82bf00ee 0x2c203bc03f0baa) (w 0x28e413785b10fb6 0x21c83981ab00ae 0x5a410681671d86 0x2c601f82d302ca)))) (q (q (q (w 0x19c41b587db0091 0x7c61380111472 0x37040588dad04de 0x59403b8db91b8e) (w 0x7a010c02103e6 0x9bc181836b1f82 0xb40db8c671c86 0x5940108049a0f6)) (q (w 0x4400f402183e6 0x1fc1378b4112da 0x1de45c89332002 0x421a058c37d053d) (w 0xbcc01089cf00ee 0x3ac401a83208043 0x5940438176806b 0x224203bc1a9035a))) (q (q (w 0x17476182370102 0xb4c5f1864f010a 0x410c25e8afc8103 0x9bc33d80870b62) (w 0x4340b3822300ae 0x4411640d385a6 0x34c008c96b06d6 0x59400c80811262)) (q (w 0x34e16982b50082 0x7c25e813715f9 0x9bc33d80870b62 0x4340b3822300ae) (w 0x68c00f405785a6 0x250c02b897d04de 0x10406981650dd2 0x6404082b5065e))))) (q (q (q (q (w 0x371c169803b0042 0xbcc01080190102 0x8400c80811b5e 0x32c336802e80af) (w 0x2f8c327808501ca 0x4b4017408585a6 0xdc09980df01ca 0x59c11187370cf6)) (q (w 0x214169810d04da 0xbec01385c8805f 0x2446589127003a 0x1e8c51c8aef00ee) (w 0x25f41b581f50f36 0x277c50289b9144a 0x277200ec94311fe 0x7437489310022))) (q (q (w 0x15c01780851b8e 0xbcc0428daf0042 0x97a008c02100ae 0x5440af80431816) (w 0x8bc12e401d85be 0xb419c801d01ae 0x840088019056a 0xa145898f58803b)) (q (w 0xb64182879b0606 0x3e4a010c36b02b6 0x1c200ec011003a 0x155c1b5844d0252) (w 0x41f483d80ed026e 0xb40db8c671362 0x74721826f003e 0x40040088f930022)))) (q (q (q (w 0x461d982f30022 0x5da00ec26f01dd 0x9e003818f00f6 0x20201bc36b0651) (w 0x12f403f831d0032 0x1c05f8293039e 0x59c6d64043894a 0x295c5c580370086)) (q (w 0x9bc56187e50fbe 0x60c7dd82c100ce 0x12f4169803b004e 0x1c05f8293039e) (w 0x14a01bc011094a 0x421c37d83170042 0xec0a08037139e 0x44033826f017e))) (q (q (w 0x2f14389402185a6 0x38476186570ec2 0xde09282d90156 0x1f941b58a5702b5) (w 0xb4c7cc80ff1b5a 0xdc2d381671b5e 0xfc0fc807b0646 0x5f40c18fbb0042)) (q (w 0x19c1698007004e 0x86008826f003e 0x6d401e829d0391 0x2fc15a81610546) (w 0x10e010801104de 0x7c2029c10300c9 0x47c06b83c104f2 0x345202bc3030472))))))) (q (q (q (q (q (q (w 0xffc5668551054e 0x295c3c98b27146a 0x1f6c1e683c90bd2 0x3fc67e824d0fca) (w 0x6dc1b5802d0606 0x2462ab907d086e 0x132447180f319d9 0x24483085a30b56)) (q (w 0x15c0be8ffb0386 0x10dc2ab80532126 0x26c483e907b06d6 0x7c01681b718ce) (w 0x84021801d04de 0x4004008807f0df6 0xecc0108f930042 0x58401e81b48023))) (q (q (w 0x2fc15a81c902ee 0xbcc008401d84de 0x861118f808023 0x3b3a01ec0ab0621) (w 0x387c5898699102e 0xc0c177836b103a 0x41f48178c67003e 0x390c83d802d036e)) (q (w 0x3e4c08e82d304de 0x21c122404385a6 0xdac15c83031b8a 0x2401681b718ce) (w 0x9bc00f82d320f6 0xb4c01e82551c86 0xb4c7c98043023a 0x4cc5ec80408013)))) (q (q (q (w 0xcfc178823101ca 0x7dc0bb82dd05c2 0x10201ec00905c2 0xf40054041856a) (w 0xf04170830300e6 0x1cda005c00905ba 0x104005801b0612 0xb8416e83030782)) (q (w 0x260048073067e 0x8dc04381ab0349 0x96412980b88017 0x433c2ae86d48037) (w 0x184400d82e310c2 0x33407d829112e6 0x8dc0c38eb102ea 0xb3416f82f104a2))) (q (q (w 0xec15a80090782 0x7c1698f4900fe 0x1d4c530801104de 0xcea01eca390f36) (w 0xb640c380470b6e 0xd6c6324041860a 0x53c45682e30c22 0x5d400d80fb117e)) (q (w 0x9440058eb10336 0xb3416f82f1007a 0xafc00f80410782 0x4403f826f1e92) (w 0xec15a800902ca 0x89465f400b85a6 0x2840c682270902 0x59c09f86dd0062))))) (q (q (q (q (w 0x6040a081a7033e 0x1dc0d580870162 0xd416981650022 0xad4004800b053e) (w 0x5a483982508037 0xc421583f28063 0x754066829b0212 0x17e410a819f0172)) (q (w 0x30b46e18db90c22 0xec004801b0ea6 0x2c14f85d505a6 0x6c07282d88037) (w 0x371c005829f05a6 0x16fc02c400b8016 0x78c11282e31832 0xb3c19e90491d62))) (q (q (w 0x2f4055830b05b2 0x4c010810d02e2 0x2c00c80811e96 0x59400882d30076) (w 0x122005c2b50012 0x2e005800902ca 0x433c0a590db124d 0x4ec11840138dba)) (q (w 0x14ac030401b809e 0xabc3fa83fd12f6 0xba44564021803e 0x1c2410a8013117e) (w 0x4ec0aa90cf0172 0x1bc061848503ba 0x4948248323001e 0xb640a283c105be)))) (q (q (q (w 0x9bc15f80e50182 0xb4c0b2801100fe 0x3e0058009007e 0x78483981fb1f75) (w 0x59c10681691d86 0xfca009c2d30022 0x3eec39b817f0412 0xc616981b1047e)) (q (w 0x3f0481a80cf0ce1 0xb6418180ab0036 0x1e6c6e180210782 0x5243aa8a3915ee) (w 0xb0415f801f05a6 0x4c0188dc11b8e 0xfc2ea800f04de 0x3e005800902ca))) (q (q (w 0xb3c8248eb50301 0xb6406880bd1d86 0x21401780e50062 0xb4c0078019007e) (w 0x594024800b0012 0xb62004c2f30012 0xbdc09f829f1d0e 0x73c69684e50602)) (q (w 0xa4c0cf832304f6 0x73405f84a505a6 0xa74151400b8396 0x4415a801d0016) (w 0x2c646d6400b8012 0x85401b8fdd0256 0x67c19181cd038e 0x7e47dd807b0582)))))) (q (q (q (q (q (w 0x19c01381790306 0x7c00882d3000e 0x1e005800904de 0x424a007c3151279) (w 0xdac30880570192 0x41f44d8902f18ce 0x7c83d802d036e 0x2c003800904de)) (q (w 0x6e03d82448027 0x424a00ec11f0286 0xc0c1b58fd500ae 0xf0483d802d036e) (w 0x7c0098067003a 0x4e003800904de 0x184406481c72125 0x26c48178c6706d6))) (q (q (w 0x4483d81b720fa 0x1c005826f003e 0x96c4bd400b8012 0xce400d82308023) (w 0x2c00c802d01c6 0x240038013030a 0xfea003c3b305e6 0x2cc0874009962e)) (q (w 0x4e1b582ac8017 0x2f8c327805d1d85 0x1e23d80068033 0x372c29583911159) (w 0x202c173401b803e 0xa0c6c7830c803b 0xa1c6c780ac8043 0x398c274820a804f)))) (q (q (q (w 0x3c4a017c4b9097a 0xb2c07a87390042 0x8401388f08043 0x235a013c2cb0e72) (w 0xfea018c1ed03d6 0xaa201acb7d04ee 0xde052855d06e2 0xba01dc2631111)) (q (w 0x75c447402f8866 0xb1c16d83ca807b 0x1f6c01fc2110586 0x406c4fc40418f36) (w 0xf42021c5e50bce 0x1b4433404783ae 0x362415540499dfe 0x13e25e85cb1b3e))) (q (q (w 0x91c49e90f70559 0x9c4120843b1186 0x396c23d90cf047a 0xbcc003826f003e) (w 0x2184199897280af 0x166456896d12ce 0x27451c879b0069 0x1e5c4d640359e36)) (q (w 0x18601a88671356 0x3bd4463810300d5 0x1bec42a88b91152 0x1b7423d805900c2) (w 0x1c02b826f003e 0x15e17990cf065e 0x249c4b3910112e5 0x2df202cc861115a))))) (q (q (q (q (w 0x395404e8b1d21f2 0x122030c35b0312 0x2df45898e83013a 0x12655982cb0f36) (w 0x287449e90f70025 0x231a024c049048e 0x12446188bf14c6 0x126867805900c2)) (q (w 0x6cc2db804d1d85 0x46c0928b850466 0x193c0ab823508f2 0x9bc00f86dd0092) (w 0xbcc003805708f6 0x1c9410840498766 0x43447d387db0502 0xd8c091821b1472))) (q (q (w 0x25cc02c8ad906da 0x259c430897d1b96 0x235c4b7896d124e 0xfc508404d915a) (w 0x367c10d887313e2 0x1e6c04e8b7d163a 0x15e78d8a390fb6 0x24cc42e803f1285)) (q (w 0x1f6c1278057126a 0x1d5451c877b0f36 0xfe04e8b7d1e36 0x2c641a78b130081) (w 0x15e1798ac08083 0x243f2870118b5 0x3bfc4d789b902d6 0xfc4d68867125a)))) (q (q (q (w 0x10201fc007065e 0x22a445f88c90436 0x22ec42a88b31172 0x15c003803f1146) (w 0x134137801f0dba 0xfe23d8049000e 0x1dc419b800304d1 0xa04393875d06a2)) (q (w 0x86c86887531f4e 0xdb4133836321da 0x21846e5897300b2 0x235c4b7892712ce) (w 0xe003832f115a 0x250c10f8c731109 0x86c02390e88083 0x1e6c1fd8041163a))) (q (q (w 0x99c78d8f1f1472 0xf41fd4041800e 0x3c7c58988410f36 0x24b477f8267069e) (w 0xc00380490082 0xf6318847b007e 0x20c43cd8c73212d 0x2c641a782c91626)) (q (w 0x16c020c8c9000e 0x215445488bf0436 0xc0038049007a 0x15c318847b007e) (w 0xe318847b0006 0x21844b980d90021 0xe1d980028023 0x2fea01ec2f3219d))))))))) (q (q (q (q (q (q (q (q (w 0xf4638403f82de 0x249c6e580010606 0x1b7400f8003000e 0x15c638403d84de) (w 0x1c0008303013a 0xc01e89b118ce 0xf613786dd003e 0x231c23d8ef500a5)) (q (w 0x1bec137801f05e6 0x3bbc4548855065e 0xc7d68003007a 0x25ec23d80108007) (w 0x1c137801f05e6 0x2502008c3b3124e 0x117c52382fd0402 0xbd43d28a450a36))) (q (q (w 0xb2c52584c70876 0x1e845c5879b14de 0xf655987a315de 0x11e15280531439) (w 0x90401e893d10ee 0xf60038271065e 0x76443b81191439 0x396c23d8271007a)) (q (w 0xbcc867826f003e 0xf600380110c62 0x24cc024c12b007d 0x124496404d90da) (w 0x40bc026843b10ce 0x433c137801f1cb6 0x44003803d05e6 0x17240538400807b)))) (q (q (q (w 0x1e8c25e8a3515de 0x166c1fd88910f36 0x2cdc5f783c1024a 0x1c11a85d50182) (w 0x36c2024ce5b0022 0x333c2a48e9d086e 0x3f74095834f0f22 0x1c02482651b86)) (q (w 0x11ec72d801f219e 0x12601e82f304de 0x12f459b82f90575 0x8d462f85d50182) (w 0x24c408c89430c9e 0x217449989391282 0x1244678935125a 0x396c00f90cf0022))) (q (q (w 0xf4179826f08f6 0x424c21b8052807b 0x12683e907b1362 0x3e4c19786fb08f6) (w 0x9bc00f803d18ce 0xb2c78a403d85e6 0x1366dc82651fba 0x132c049810b0105)) (q (w 0x410444b81590a4a 0x72c87480c50aba 0x2d8c5308745187e 0x3bfc7818b9b0436) (w 0x1e6c3cf81ef0606 0xb2c5598bfb1632 0x1c197812b008e 0x28dc74b40478df6))))) (q (q (q (q (w 0x21dc43986111566 0x134023886710f6 0x72c10b4047800e 0x55c0128019170a) (w 0x40d202bc0070c9e 0x99458c82c90396 0x15c7ee812b000e 0x11ec137801f008e)) (q (w 0xc867803d0022 0x9bc766400385e6 0x250442e80071e1e 0x46c6148c5e808f) (w 0x3954491864f046a 0x24c4023893d177e 0xc4a0847b1272 0x4419782f3219e))) (q (q (w 0x1246334003807a 0xc37d826f003e 0x3e4c179832f08f6 0x25b2001c3b30006) (w 0x4645688612162 0x2e6201ec3b3003e 0x3c2e4834f0b1a 0x2c9c5308aef0a8e)) (q (w 0x1e6c3cf87a31626 0x27c5e14047803e 0x287450590f70f2e 0xb04461893d10ee) (w 0x9c402390e11566 0x433c72d86dd003e 0xecc003803d05e6 0x25ea01ec26f08f6)))) (q (q (q (w 0x249c4bb8973018e 0xbb4344404990c2 0x151c28b8b7d01d2 0x429454b88bf10e6) (w 0xd341a78f030436 0x29843a28031001e 0x28e45378b13164e 0xb2c559879b0f3e)) (q (w 0x7c86780490dba 0x10cc0438aca801f 0x3c7c0298013109a 0x24f443b8a1d21ee) (w 0x433c024800f1186 0x7c36e803d05e6 0xcbc1d9800704de 0xf6001847b0df6))) (q (q (w 0xb044a08f0321f5 0x1663278f7b18be 0x22a445c8015118d 0x1e5c42240618c9e) (w 0x16602c84e9108e 0x16443d8ff71059 0x396c00880611e3e 0x433c36e801f0c9e)) (q (w 0x64c2db81e280b3 0x1642728c19029a 0x193c137819108f2 0xecc003847b007a) (w 0xcb4286403d8006 0xb0c1638dbd0a2e 0x242ae8103006e 0x23cc50e90f721f6)))))) (q (q (q (q (q (w 0x230c49e887713f2 0xbcc8678049001e 0x7c37d800708f6 0x2619783b304de) (w 0x217449887971265 0xa243f28100801f 0x41ec800830302d6 0xcbc000907d04fa)) (q (w 0x44721800f000e 0xf436e801f1cb6 0xecc179826f08f6 0x424c029907a801f) (w 0x2f442198c67065e 0x11ec179800f0332 0xf4137801f0012 0x2637d80030766))) (q (q (w 0x3f64003803f143d 0xb2c13290fa801f 0x466e080071fba 0x21544548dbf117d) (w 0x1b746dc82cb0022 0x246d64011800e 0x2c842ae81e6807b 0x11478182c314c2)) (q (w 0x37141568b7d0ea6 0x3dc0d7403f9992 0x12e4219854b179e 0x26404a87cf0fea) (w 0x5ac86d84e9010e 0x370c1329035007e 0x3c7c19783b31fba 0x18c40088dc1000e)))) (q (q (q (w 0x1b7400f847b0012 0xecc17990cf04de 0x12e2008c03d0006 0x10cc75b8aef002e) (w 0x207459a80890f22 0xfc2ae8303010e 0x3c7c88fd90002 0x4464683b3000e)) (q (w 0x24137801f0dba 0xbcc23d803d219e 0x49a000c0030766 0x1e442b38aef0dfa) (w 0x231c020834f1172 0x22fc10d805b1192 0x11ec00088551152 0x1c17990cf007a))) (q (q (w 0x8b2000c0090766 0xbcc1d980070092 0xa5c62d400988f6 0xdc3c8869915de) (w 0x15c00f896d014a 0x44b5800904de 0x86c179897b10c2 0xecc493847b12e6)) (q (w 0x266d681b7000e 0x6f4159878b2139 0x2acc6128a0b143a 0x433c095804721c2) (w 0x9c472d80010012 0x7c00382f308f6 0x21ca007c3b304de 0x3c43d887714c6))))) (q (q (q (q (w 0x433c23d80071cb6 0x9bc00483b305e6 0x3c0c6c88a1c801f 0x8643d581e88023) (w 0x185c07585190d12 0x43fc5fd8b19152e 0x157409582cb080e 0x43dc0e08b18802f)) (q (w 0x14c0818547002e 0x1c09580110aba 0x11ec17990cf0002 0xcbc00184a50766) (w 0x123c08a40118012 0x1e9406e83270d3e 0x18440d0855b0aa6 0xb2c10d8beb14c6))) (q (q (w 0x21bc43d887710e6 0x9bc00f800f0022 0xbcc867847b000e 0x1bec004832f0766) (w 0x21441648b18801f 0xacc20040119e06 0x1e8c25e8b1315de 0x441468c5f0f36)) (q (w 0x4600f864f0256 0x4443d801510d9 0x15c327801f1cb6 0x4003826f015e) (w 0xecc23d82f3219e 0x4600780030012 0x12f427284491265 0x2bc327883718be)))) (q (q (q (w 0x9bc7668a63127a 0x4442e89391282 0xbcc8678001000e 0x2400183b308f6) (w 0x1c45688d888023 0x38c198855d1632 0x9f42cd81850bae 0x1c3c16e8b1320f6)) (q (w 0x3f5409583c1069a 0x9411583b3003e 0x3b4181826f000e 0x4849802d020a) (w 0xc1d982f3219e 0x3c23d80110012 0x3c1d98c66801f 0x134116400f8022))) (q (q (w 0x241d9847b000e 0x39545314011801e 0x370c0088bbf1282 0xbcc86780071b72) (w 0x2419783b308f6 0x1540324011801e 0x1e441648ccf206a 0x3e6409582b31632)) (q (w 0x7c6e18fdd04ca 0xbcc000800704de 0x2400183b308f6 0xecc6e08011001e) (w 0xe03f8001801e 0x9946d991071f31 0xbcc00180070246 0x2623d8001028e))))))) (q (q (q (q (q (q (w 0x1fd42a486cb1d2d 0x10dc0b582ad0f9e 0x21ec439809d0436 0xcbc003800910ce) (w 0x51c13786dd003e 0x26179847b0002 0x3bd445f80db118d 0x11ec003800910aa)) (q (w 0x40a3826f003e 0x3b346dd400985e6 0x3a0c496885d1272 0x7c17980091152) (w 0x51c003847b04de 0xbc6dc40098002 0x18442a48087011e 0x2f0c3e787e5055a))) (q (q (w 0x9940b583710aba 0x1c6e18f991fba 0x9bc00f8267065e 0x2423d800305e6) (w 0xc6e38001028e 0x40a380031b82 0x36bc05482b28007 0x370c7cc8fdd0b4e)) (q (w 0x11ec1378029003e 0xc0df8147000e 0xc0e682f30002 0xa46e040038002) (w 0x40a3800304de 0x1e6c1b080208003 0x262ab8a628007 0x22e445f88c3118e)))) (q (q (q (w 0x20da007c8ad0442 0x1c16082c9012e 0x155c37e84388023 0x5e0318c26802b) (w 0xcbc0038a391626 0x1d5c00b4029826e 0x1c3bc877d0e4e 0x8200bc137065e)) (q (w 0xa43cd80170062 0x4114570804306c2 0x36e40b582cb1016 0x1c19782651b86) (w 0x163407f4021826e 0x5ac3e787e51b7a 0x9bc00f81370aae 0x25b44bd897312d6))) (q (q (w 0x11ec003832f124e 0x5c001402f85e6 0x3c0c57090450052 0xb2c5008a0f11f6) (w 0x3fa001c137000e 0x27944ea80178b22 0x28e40148aef184e 0x2acc5be879b0f46)) (q (w 0x7c09b800306d6 0xbcc23d863104de 0xe003802f0596 0x24b473f81110065) (w 0xc649a88cf0596 0x9245be801d15cd 0xa3c17f401d8596 0x10cc62881af0067))))) (q (q (q (q (w 0x12e42c8817303fe 0xdd425e81a90532 0x298c20c846f06f2 0x254137801f1676) (w 0xcbc00e80870132 0x1c16586fb0c62 0x18444998935119e 0x1674175401d9282)) (q (w 0xde3f2882101fe 0x6bc0ff84330065 0x21c04a82ed0972 0xdc52b82491e26) (w 0xdd425e84d1099a 0x4d4531841906f2 0x9bc00f8b3b025e 0x25043088031003a))) (q (q (w 0x24d449989311272 0xbc1658003119e 0x11ec0038631065e 0x8b2001c6fb05e6) (w 0x11ec1798003001e 0xa403c4003800e 0x7c15b82ad0b22 0x27a41148a0b21ee)) (q (w 0x24f450e8f1d13b2 0x1c19788c304de 0x9bc010801e801f 0xc6e38dc11b5a) (w 0x18c4179847b001e 0x10dc14a40038766 0x283c4ee89b7026e 0x9bc00f80071282)))) (q (q (q (w 0x26b2007c47b05e6 0xa3401a87a30046 0x76327813706d6 0x3dec073821317dd) (w 0x193c00382c10022 0x3c242c981b88023 0x4412487c30f9e 0x233c179826f003e)) (q (w 0x24b449c8933126a 0x7449880071d06 0x1c137801f001e 0x15ec428400f88f6) (w 0x572008c2c10592 0x2b84428808709d2 0x3c0c09b80111f62 0x367a008c64f1282))) (q (q (w 0x2c4c5778f0b0136 0xdac146879b0f46 0x9fc189401d8c9e 0x31441bc837520be) (w 0x90c2cd8c5f1122 0x35416f815f0e22 0xbcc32786fb110a 0x1c42010c935119e)) (q (w 0x31441e091091a82 0x193c010818b0b46 0x2cec498893308f6 0x20da010c2f304de) (w 0x8416082c90af6 0x9bc00f8011003a 0x193c003802f001e 0x3e00182f308f6)))))) (q (q (q (q (q (w 0x22b411080610459 0xe00182f3001e 0x543f2801713bd 0x4dc1b5816b21b6) (w 0x370c6e0832f000e 0x1c6d782651f32 0x11ec137801f1b5a 0xc6e382f30006)) (q (w 0x3e419b40038766 0x28c0228365058a 0x4dc66482ad21a2 0x77400f801b1076) (w 0xcbc4b38dcb04de 0x25bc46b80030002 0x25cc10d82f312f6 0x3e003892708f6))) (q (q (w 0xb0461283951ef5 0x2bb43aa877b0556 0x20ec0e9808f1112 0x36b4000800703ba) (w 0x25cc4b5821b001e 0xc23d8007124e 0x2b841b58f02801f 0x1a4417401196fa)) (q (w 0x5642290e90072 0x5404782c90021 0x74c137801f026e 0xbcc000800703ba) (w 0x46007800308f6 0x9a4228805f0095 0x1ccc3b79109043a 0x7fc38e893d0556)))) (q (q (q (w 0xde4173873b0ef6 0x1d541e083cd0792 0x6744858ad71016 0x3184164831f15da) (w 0x54c37d81dd106e 0x24d446786310002 0x5b400389391282 0x24c46e0821f110a)) (q (w 0xbcc23d800f0022 0x7f4134400f8006 0xaf43c1877105ca 0x23404580f1000a) (w 0x2c4c1558aad069e 0x2e4c0d0879b14de 0xb241798221118e 0x18c400081dd1062))) (q (q (w 0x86c45688a30006 0x22a41978e65117e 0xe1d98007001e 0x40461c4005836e) (w 0x155c3c88b1315de 0xdac00f8303103a 0x41ec137802d2002 0x460808288801f)) (q (w 0xbcc001800f0009 0xc7c9800318ce 0x7c2ab8010800b 0x2b343c88aef04de) (w 0xc0c23d88bf0436 0xc4548007005a 0x3bba007c8c7115a 0x1445c800f0006))))) (q (q (q (q (w 0xc7d6400585e6 0x74c0004005800a 0x9bc05b801e801f 0x25cc41d821b011e) (w 0xb41818007124e 0x1423d800103ba 0x23c00940118006 0x7c09b907b002a)) (q (w 0x9bc13e8c6705e6 0x774007847b0022 0x140018001000e 0x68410d8074801f) (w 0x20c417982c9118e 0x3c45688a903ba 0x4003802d0606 0xc7d680050006))) (q (q (w 0xc0e180008007 0x3e0dd8000800b 0x184426b904f0515 0x25cc4bd89771076) (w 0x460038c2512da 0x92c1b0872d004d 0x9cc145808b0fca 0x214410184450b96)) (q (w 0x280447d8f03113e 0x2f7442440139282 0x1f943088a571272 0x4c2ab883f1106) (w 0x214401c80088027 0x30940098a9109ae 0xc9c1878f368013 0x298c07e87a50a3a)))) (q (q (q (w 0x211c4f28d9f01ba 0x24cc4f68b411486 0x1bec197800913c2 0x44137801f0c62) (w 0xbcc0028c25001e 0x4e001847b000e 0x287444d85a319f5 0x24f44f48f1d109a)) (q (w 0x44137801313b2 0xbcc23d8007000a 0xb2008c003001e 0x30940db80138656) (w 0x1c1798011000a 0x246dc401188f6 0x7c6d6800f1b5e 0x18c4179800504de))) (q (q (w 0x4423d80070006 0x240088f928013 0x3504811814c8013 0x193c11a80c117de) (w 0x4600182f3001e 0x20ec4b3903f0075 0x2a00ac96d12e6 0x5481a82c90dd2)) (q (w 0x9bc00f802b0376 0xc00082f30022 0x11ec00380050012 0x13245b28e848017) (w 0x25cc41d896712f6 0xb44048401192da 0x4c8008ffb0592 0x2c83d89b118ce)))))))) (q (q (q (q (w 0x7c0088003001e 0x11ec00282f304de 0x3ce4409400b800e 0x183c28986d519e2) (w 0xb1405d8e130486 0x1bec19780070582 0x95c70940118c9e 0x17e409e860f02c6)) (q (w 0x17540fc897100a2 0x32c02e8019060e 0xaac13080870c86 0x28d45308011155a) (w 0x1f943ed87dd0e5a 0x9410d855701fe 0x25cc41d897b209e 0x235c4b7892712da))) (q (q (w 0x3c0028001000e 0x193c23d80b5003e 0xc179826f1a7e 0xa82008c0090016) (w 0x560038bef04d6 0x6540cb832500f9 0x8ec08b813102ca 0x21c04681a1069e)) (q (w 0x211c6c48d9f062e 0x24cc4f68b41112a 0x172c02789e111ce 0x29bc589874d15de) (w 0x405c3cd879d0f46 0x7c00080070022 0xf042cd826f016a 0x35040a684bd2212)))) (q (q (q (w 0xbcc0078005002a 0x24327800b0006 0xb2481b400988f6 0xbcc00481b70026) (w 0x26002847b000e 0x40544a1400b9b5a 0x43c2d386e901fe 0x36bc1648557001e)) (q (w 0x1400390351f32 0x9bc00f800b05e6 0x40e380030012 0x1fc001c3b30006) (w 0xc0ed8000800b 0x221409b816a8013 0xcbc003887f112e 0x81a005c003028e))) (q (q (w 0x1f94552800b15da 0x7c23d85a701fe 0x3e646d7814704de 0x40d4047800305e6) (w 0x1c0028dc70012 0x714001800103a2 0xc0ef80030002 0x4e400680018002)) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  intro h55 h59 h61 h80 h109 h123 h125
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576215 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z901 82),Z4149,(R u82 Z901 82),(R u82 Z901 82)⟩,(R (R Z1632 u16 16) u64 64),Z2624⟩,⟨⟨(R Z272 u2 2),Z3942,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1077 18),Z1881,(R u61 Z2919 61)⟩,⟨⟨(R u65 Z446 65),Z4016,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1234,Z2065,(R u61 Z3187 61)⟩,⟨⟨Z652,Z4080,Z652,Z652⟩,Z1423,Z2266,Z3553⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z940,Z4165,Z940,Z940⟩,(R u98 Z1730 98),Z2680⟩,⟨⟨Z328,Z3960,Z328,Z328⟩,Z1126,(R u98 Z1943 98),Z2992⟩,⟨⟨Z517,Z4032,Z517,Z517⟩,(R u18 Z1290 18),(R u34 Z2134 34),Z3325⟩,⟨⟨(R u80 Z712 80),Z4099,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1445,Z2332,Z3617⟩⟩,⟨⟨⟨Z139,Z3906,Z139,Z139⟩,(R u18 Z973 18),Z1778,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z347,Z3976,Z347,Z347⟩,Z1182,Z2014,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z546,Z4048,Z546,Z546⟩,(R u82 Z1334 82),Z2179,Z3418⟩,⟨⟨(R u80 Z807 80),Z4117,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1500,Z2435,Z3686⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3925,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1023,(R u34 Z1814 34),Z2805⟩,⟨⟨(R u80 Z399 80),Z3996,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1215,Z2043,Z3113⟩,⟨⟨(R u80 Z603 80),Z4064,(R u80 Z603 80),(R u80 Z603 80)⟩,Z1395,Z2236,Z3493⟩,⟨⟨(R u80 Z823 80),Z4133,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1533,Z2539,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z907 82),Z4153,(R u82 Z907 82),(R u82 Z907 82)⟩,(R (R Z1654 u95 95) u128 128),(R u123 Z2635 123)⟩,⟨⟨Z302,Z3946,Z302,Z302⟩,(R u18 Z1087 18),Z1905,(R u123 Z2941 123)⟩,⟨⟨Z455,Z4020,Z455,Z455⟩,Z1247,Z2077,Z3223⟩,⟨⟨(R Z669 u109 109),(R Z4084 u109 109),(R Z669 u109 109),(R Z669 u109 109)⟩,Z1427,Z2270,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,Z950,(R u98 Z1736 98),Z2694⟩,⟨⟨Z332,Z3964,Z332,Z332⟩,(R (R Z1153 u31 31) u55 55),(R (R Z1982 u47 47) u55 55),Z3003⟩,⟨⟨Z521,Z4036,Z521,Z521⟩,(R u18 Z1299 18),(R u98 Z2148 98),Z3335⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4103,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,(R u61 Z1465 61),Z2341,Z3632⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3912,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z984 18),Z1791,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z351,Z3980,Z351,Z351⟩,Z1190,Z2020,Z3071⟩,⟨⟨Z555,Z4052,Z555,Z555⟩,Z1355,(R (R Z2195 u47 47) u59 59),Z3439⟩,⟨⟨(R u80 Z811 80),Z4121,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1512,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3719⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3929,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1048,(R u98 Z1828 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4000,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1222,Z2047,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z620,Z4068,Z620,Z620⟩,Z1400,Z2247,Z3500⟩,⟨⟨(R u80 Z829 80),Z4137,(R u80 Z829 80),(R u80 Z829 80)⟩,Z1541,(R u34 (R u18 Z2561 18) 34),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3848,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z914 82),Z4157,(R u82 Z914 82),(R u82 Z914 82)⟩,(R u34 (R u1 Z1668 1) 34),Z2652⟩,⟨⟨Z309,Z3950,Z309,Z309⟩,(R u18 Z1095 18),(R u34 Z1918 34),(R u123 Z2952 123)⟩,⟨⟨(R Z483 u2 2),(R Z4024 u109 109),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1267,(R Z2115 u109 109),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z690,Z4091,Z690,Z690⟩,Z1436,(R u61 Z2286 61),Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3897,(R u65 Z117 65),(R u65 Z117 65)⟩,Z962,(R u98 (R Z1745 u66 66) 98),Z2700⟩,⟨⟨Z336,Z3968,Z336,Z336⟩,Z1158,Z1988,Z3015⟩,⟨⟨Z528,(R Z4040 u109 109),Z528,Z528⟩,(R u82 Z1316 82),(R u98 Z2157 98),Z3352⟩,⟨⟨(R u80 Z751 80),Z4109,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1479,Z2345,Z3639⟩⟩,⟨⟨⟨Z175,Z3916,Z175,Z175⟩,(R u82 Z998 82),Z1799,Z2782⟩,⟨⟨(R Z374 u16 16),Z3984,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1199,Z2028,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z564,Z4056,Z564,Z564⟩,(R (R Z1367 u31 31) u59 59),Z2224,Z3462⟩,⟨⟨(R u80 Z815 80),(R Z4125 u109 109),(R u80 Z815 80),(R u80 Z815 80)⟩,Z1516,(R u80 Z2479 80),Z3726⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3933,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1058,(R u98 Z1838 98),Z2901⟩,⟨⟨(R u1 Z420 1),Z4008,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1226,Z2054,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z630,Z4072,Z630,Z630⟩,Z1404,Z2254,Z3521⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4141,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1547,(R u98 (R u82 Z2587 82) 98),Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3860,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z934,Z4161,Z934,Z934⟩,(R u98 (R u65 Z1694 65) 98),Z2670⟩,⟨⟨Z317,Z3956,Z317,Z317⟩,(R u82 Z1109 82),(R u98 Z1936 98),Z2965⟩,⟨⟨(R Z510 u66 66),Z4028,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1280,(R u34 Z2126 34),Z3319⟩,⟨⟨(R u80 Z700 80),Z4095,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1440,(R Z2298 u47 47),Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3902,(R u65 Z127 65),(R u65 Z127 65)⟩,Z969,Z1764,Z2732⟩,⟨⟨Z343,Z3972,Z343,Z343⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z539,Z4044,Z539,Z539⟩,(R u82 Z1325 82),Z2166,Z3385⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4113,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,(R (R Z1496 u95 95) u125 125),Z2374,Z3670⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3921,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1008 82),(R u34 Z1810 34),Z2793⟩,⟨⟨(R u80 Z381 80),Z3988,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1211,Z2039,(R u123 Z3100 123)⟩,⟨⟨(R Z588 u16 16),Z4060,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u123 Z1382 123),Z2230,Z3467⟩,⟨⟨(R u80 Z819 80),(R Z4129 u109 109),(R u80 Z819 80),(R u80 Z819 80)⟩,Z1528,Z2513,Z3756⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3937,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1069,Z1854,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4012,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1230,Z2059,(R u61 Z3149 61)⟩,⟨⟨Z634,Z4076,Z634,Z634⟩,Z1412,Z2259,Z3539⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4145,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R (R Z1628 u31 31) u64 64),(R (R Z2616 u55 55) u59 59),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z902 82),Z4150,(R u82 Z902 82),(R u82 Z902 82)⟩,Z1643,(R u123 Z2628 123)⟩,⟨⟨(R Z295 u66 66),Z3943,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1081 18),Z1894,(R u61 Z2930 61)⟩,⟨⟨(R u65 Z447 65),Z4017,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,Z2067,Z3220⟩,⟨⟨Z656,Z4081,Z656,Z656⟩,Z1424,Z2267,Z3559⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z941,Z4166,Z941,Z941⟩,(R u98 Z1731 98),Z2690⟩,⟨⟨Z329,Z3961,Z329,Z329⟩,Z1129,(R u98 Z1948 98),Z2997⟩,⟨⟨Z518,Z4033,Z518,Z518⟩,(R u18 Z1293 18),(R u34 Z2135 34),Z3327⟩,⟨⟨(R u80 Z713 80),Z4100,(R u80 Z713 80),(R u80 Z713 80)⟩,Z1447,Z2333,Z3618⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,(R u18 Z981 18),Z1779,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z348,Z3977,Z348,Z348⟩,Z1184,Z2016,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z548,Z4049,Z548,Z548⟩,Z1337,Z2185,Z3432⟩,⟨⟨(R u80 Z808 80),Z4118,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1503,Z2446,Z3688⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3926,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1027,(R u34 Z1815 34),Z2859⟩,⟨⟨Z402,(R Z3997 u109 109),Z402,Z402⟩,Z1216,Z2044,(R Z3123 u128 128)⟩,⟨⟨Z615,Z4065,Z615,Z615⟩,Z1397,Z2240,Z3495⟩,⟨⟨(R u80 Z824 80),Z4134,(R u80 Z824 80),(R u80 Z824 80)⟩,Z1535,(R u34 (R u18 Z2551 18) 34),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z909 82),Z4154,(R u82 Z909 82),(R u82 Z909 82)⟩,Z1659,(R u123 Z2640 123)⟩,⟨⟨Z303,Z3947,Z303,Z303⟩,(R u18 Z1089 18),(R u34 Z1910 34),(R u123 Z2942 123)⟩,⟨⟨Z460,Z4021,Z460,Z460⟩,Z1251,Z2089,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z671,Z4085,Z671,Z671⟩,Z1428,Z2273,Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,Z951,(R u98 Z1739 98),Z2696⟩,⟨⟨Z333,Z3965,Z333,Z333⟩,(R (R Z1154 u31 31) u55 55),(R (R Z1983 u47 47) u55 55),Z3004⟩,⟨⟨Z522,Z4037,Z522,Z522⟩,(R u18 Z1303 18),(R u98 Z2151 98),Z3337⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z4104 u109 109),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,(R u61 Z1466 61),Z2342,Z3633⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3913,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z985 18),Z1794,Z2753⟩,⟨⟨Z352,Z3981,Z352,Z352⟩,Z1191,Z2021,Z3091⟩,⟨⟨Z556,Z4053,Z556,Z556⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2196 u47 47) u59 59),Z3445⟩,⟨⟨(R u80 Z812 80),Z4122,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1513,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3721⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3930 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1051,(R u98 Z1829 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4005,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1223,Z2051,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z621,(R Z4069 u109 109),Z621,Z621⟩,Z1401,Z2250,Z3505⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4138,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1542,(R u98 (R u82 Z2577 82) 98),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3849,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z4158,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R u34 (R u1 Z1669 1) 34),Z2653⟩,⟨⟨Z310,(R Z3951 u109 109),Z310,Z310⟩,(R u82 Z1103 82),(R u34 Z1922 34),(R u123 Z2953 123)⟩,⟨⟨(R Z484 u2 2),Z4025,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1268,Z2117,(R Z3228 u125 125)⟩,⟨⟨(R Z693 u16 16),Z4092,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1437,(R u61 Z2293 61),Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3899,(R u65 Z118 65),(R u65 Z118 65)⟩,Z965,Z1746,(R u61 Z2705 61)⟩,⟨⟨Z340,Z3969,Z340,Z340⟩,Z1161,(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z529,Z4041,Z529,Z529⟩,(R u82 Z1319 82),(R u98 Z2160 98),Z3357⟩,⟨⟨(R u80 Z752 80),Z4110,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1481,Z2367,Z3641⟩⟩,⟨⟨⟨Z184,Z3917,Z184,Z184⟩,(R u82 Z999 82),(R u34 Z1800 34),Z2783⟩,⟨⟨(R Z377 u16 16),Z3985,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1200,Z2029,(R Z3095 u59 59)⟩,⟨⟨Z565,Z4057,Z565,Z565⟩,Z1369,Z2226,Z3463⟩,⟨⟨(R u80 Z816 80),(R Z4126 u109 109),(R u80 Z816 80),(R u80 Z816 80)⟩,Z1522,(R (R Z2482 u111 111) u128 128),Z3733⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3934,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1063,(R u98 Z1839 98),Z2904⟩,⟨⟨(R u1 Z421 1),Z4009,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1227,Z2055,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z631,Z4073,Z631,Z631⟩,Z1406,Z2255,Z3524⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4142,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1552,Z2594,Z3791⟩⟩⟩,⟨⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z935,Z4162,Z935,Z935⟩,(R u98 (R u65 Z1695 65) 98),Z2671⟩,⟨⟨Z318,Z3957,Z318,Z318⟩,(R u82 Z1113 82),(R u98 Z1937 98),Z2968⟩,⟨⟨Z512,Z4029,Z512,Z512⟩,Z1282,(R u34 Z2128 34),Z3321⟩,⟨⟨(R u80 Z701 80),Z4096,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1442,Z2329,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3903,(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,Z1768,Z2733⟩,⟨⟨Z344,Z3973,Z344,Z344⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z541,Z4045,Z541,Z541⟩,(R u82 Z1329 82),Z2170,Z3395⟩,⟨⟨(R u80 Z804 80),(R Z4114 u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,(R (R Z1497 u95 95) u125 125),Z2375,Z3680⟩⟩,⟨⟨⟨Z194,Z3922,Z194,Z194⟩,(R u82 Z1009 82),(R u34 Z1811 34),Z2794⟩,⟨⟨(R u80 Z384 80),Z3992,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1212,Z2040,(R u123 Z3101 123)⟩,⟨⟨(R Z590 u16 16),Z4061,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u123 Z1383 123),Z2231,Z3488⟩,⟨⟨(R u80 Z820 80),(R Z4130 u109 109),(R u80 Z820 80),(R u80 Z820 80)⟩,Z1529,Z2525,Z3758⟩⟩,⟨⟨⟨Z249,Z3938,Z249,Z249⟩,Z1070,Z1866,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4013,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1231,Z2060,Z3177⟩,⟨⟨Z643,Z4077,Z643,Z643⟩,Z1413,Z2261,Z3540⟩,⟨⟨(R u18 Z891 18),Z4146,(R u18 Z891 18),(R u18 Z891 18)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2619 u55 55) u59 59),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3829,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u82 Z903 82),Z4151,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u80 Z1646 80),Z2630⟩,⟨⟨(R Z298 u66 66),Z3944,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1082 18),(R Z1900 u109 109),(R u61 Z2931 61)⟩,⟨⟨(R u65 Z449 65),Z4018,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1239,Z2068,Z3221⟩,⟨⟨Z658,Z4082,Z658,Z658⟩,Z1425,Z2268,Z3560⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z948,Z4167,Z948,Z948⟩,(R u98 Z1732 98),Z2691⟩,⟨⟨Z330,Z3962,Z330,Z330⟩,Z1141,Z1958,Z2998⟩,⟨⟨Z519,Z4034,Z519,Z519⟩,(R u18 Z1296 18),(R u34 Z2137 34),Z3328⟩,⟨⟨Z724,Z4101,Z724,Z724⟩,(R u61 Z1454 61),Z2338,Z3619⟩⟩,⟨⟨⟨Z158,(R Z3908 u109 109),Z158,Z158⟩,(R u18 Z982 18),Z1789,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z349,Z3978,Z349,Z349⟩,Z1185,Z2017,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z550,Z4050,Z550,Z550⟩,Z1341,(R (R Z2191 u47 47) u59 59),Z3434⟩,⟨⟨(R u80 Z809 80),Z4119,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1504,(R (R Z2456 u47 47) u64 64),Z3706⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3927,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1038,(R u98 Z1826 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z406,(R Z3998 u109 109),Z406,Z406⟩,Z1217,Z2045,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z618,Z4066,Z618,Z618⟩,Z1398,Z2241,Z3496⟩,⟨⟨(R u80 Z825 80),Z4135,(R u80 Z825 80),(R u80 Z825 80)⟩,Z1536,(R u34 (R u18 Z2557 18) 34),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3842,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z910 82),Z4155,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u34 (R u1 Z1663 1) 34),(R Z2643 u119 119)⟩,⟨⟨Z306,Z3948,Z306,Z306⟩,(R u18 Z1093 18),(R u34 Z1916 34),Z2946⟩,⟨⟨Z471,Z4022,Z471,Z471⟩,Z1260,Z2100,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z681,Z4086,Z681,Z681⟩,Z1432,(R u61 Z2282 61),Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3895,(R u1 Z104 1),(R u1 Z104 1)⟩,Z960,(R u98 Z1740 98),Z2697⟩,⟨⟨Z334,Z3966,Z334,Z334⟩,(R (R Z1155 u31 31) u55 55),(R (R Z1984 u47 47) u55 55),Z3010⟩,⟨⟨Z524,Z4038,Z524,Z524⟩,(R u18 Z1306 18),(R u98 Z2152 98),Z3339⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4105,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,(R u61 Z1467 61),Z2343,Z3635⟩⟩,⟨⟨⟨Z172,Z3914,Z172,Z172⟩,(R u18 Z986 18),Z1795,Z2778⟩,⟨⟨Z353,Z3982,Z353,Z353⟩,Z1192,Z2025,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z557,Z4054,Z557,Z557⟩,(R (R Z1364 u31 31) u59 59),(R Z2218 u111 111),Z3452⟩,⟨⟨(R u80 Z813 80),Z4123,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1514,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3722⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3931,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1053,(R u98 Z1836 98),Z2897⟩,⟨⟨(R u1 Z415 1),Z4006,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1224,Z2052,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z622,Z4070,Z622,Z622⟩,Z1402,Z2252,Z3506⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4139,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1545,(R u98 (R u82 Z2583 82) 98),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z4159,Z917,Z917⟩,(R u98 (R u65 Z1689 65) 98),Z2655⟩,⟨⟨Z314,Z3952,Z314,Z314⟩,(R u82 Z1107 82),(R u34 Z1924 34),(R u123 Z2954 123)⟩,⟨⟨Z498,Z4026,Z498,Z498⟩,Z1273,(R u34 Z2119 34),Z3317⟩,⟨⟨(R Z694 u16 16),Z4093,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1438,(R u61 Z2295 61),Z3601⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3900,(R u65 Z125 65),(R u65 Z125 65)⟩,Z966,Z1751,(R u61 Z2708 61)⟩,⟨⟨Z341,Z3970,Z341,Z341⟩,Z1167,(R Z2006 u111 111),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z530,Z4042,Z530,Z530⟩,(R u82 Z1322 82),(R u98 Z2161 98),Z3359⟩,⟨⟨(R u80 Z755 80),Z4111,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1490,Z2369,Z3642⟩⟩,⟨⟨⟨Z186,Z3919,Z186,Z186⟩,(R u82 Z1000 82),(R u34 Z1802 34),Z2787⟩,⟨⟨(R Z378 u16 16),Z3986,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1202,Z2030,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z574,Z4058,Z574,Z574⟩,(R u123 Z1371 123),Z2228,Z3464⟩,⟨⟨(R u80 Z817 80),(R Z4127 u109 109),(R u80 Z817 80),(R u80 Z817 80)⟩,Z1525,Z2488,Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3935,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1064,Z1850,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4010,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1228,Z2056,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z632,Z4074,Z632,Z632⟩,Z1407,Z2257,Z3525⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4143,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1606,Z2604,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3862,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,Z4163,Z936,Z936⟩,(R u34 Z1723 34),Z2678⟩,⟨⟨Z320,Z3958,Z320,Z320⟩,(R u82 Z1115 82),(R u98 Z1938 98),Z2977⟩,⟨⟨Z513,Z4030,Z513,Z513⟩,Z1285,(R u34 Z2131 34),Z3323⟩,⟨⟨Z704,Z4097,Z704,Z704⟩,Z1443,Z2330,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3904,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z971 18),Z1769,Z2736⟩,⟨⟨Z345,Z3974,Z345,Z345⟩,(R (R Z1180 u95 95) u119 119),Z2011,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z543,Z4046,Z543,Z543⟩,(R u82 Z1331 82),Z2172,Z3397⟩,⟨⟨(R u80 Z805 80),Z4115,(R u80 Z805 80),(R u80 Z805 80)⟩,(R Z1498 u125 125),(R Z2377 u109 109),Z3683⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3923,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1011 82),(R u34 Z1812 34),Z2802⟩,⟨⟨(R u80 Z387 80),Z3994,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1213,Z2041,(R u123 Z3106 123)⟩,⟨⟨(R u80 Z597 80),Z4062,(R u80 Z597 80),(R u80 Z597 80)⟩,(R Z1388 u95 95),Z2233,Z3489⟩,⟨⟨(R u80 Z821 80),(R Z4131 u109 109),(R u80 Z821 80),(R u80 Z821 80)⟩,Z1530,Z2537,Z3760⟩⟩,⟨⟨⟨Z261,Z3939,Z261,Z261⟩,Z1072,Z1867,Z2912⟩,⟨⟨(R u65 Z440 65),Z4014,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1232,Z2063,(R u61 Z3183 61)⟩,⟨⟨Z647,Z4078,Z647,Z647⟩,Z1414,Z2262,Z3542⟩,⟨⟨(R u18 Z894 18),Z4147,(R u18 Z894 18),(R u18 Z894 18)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2620 u55 55) u59 59),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z906 82),Z4152,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u80 Z1649 80),(R u123 Z2634 123)⟩,⟨⟨Z300,Z3945,Z300,Z300⟩,(R u18 Z1083 18),(R Z1903 u109 109),(R u123 Z2940 123)⟩,⟨⟨(R u65 Z450 65),Z4019,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1245,Z2076,Z3222⟩,⟨⟨(R Z666 u109 109),(R Z4083 u109 109),(R Z666 u109 109),(R Z666 u109 109)⟩,Z1426,Z2269,Z3561⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3872,(R u1 Z100 1),(R u1 Z100 1)⟩,Z949,(R u98 Z1735 98),Z2692⟩,⟨⟨Z331,Z3963,Z331,Z331⟩,(R (R Z1151 u31 31) u55 55),(R (R Z1979 u47 47) u55 55),Z3001⟩,⟨⟨Z520,Z4035,Z520,Z520⟩,(R u18 Z1297 18),(R u98 Z2145 98),Z3333⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4102,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R u61 Z1457 61),Z2339,Z3620⟩⟩,⟨⟨⟨Z159,Z3909,Z159,Z159⟩,(R u18 Z983 18),Z1790,(R Z2751 u125 125)⟩,⟨⟨Z350,Z3979,Z350,Z350⟩,Z1187,Z2019,(R u123 Z3068 123)⟩,⟨⟨Z551,Z4051,Z551,Z551⟩,Z1349,(R (R Z2193 u47 47) u59 59),Z3437⟩,⟨⟨(R u80 Z810 80),Z4120,(R u80 Z810 80),(R u80 Z810 80)⟩,Z1510,(R (R Z2457 u16 16) u47 47),Z3716⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3928,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1039,(R u98 Z1827 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z408 1),Z3999,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1218,Z2046,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z619,Z4067,Z619,Z619⟩,Z1399,Z2242,Z3498⟩,⟨⟨(R u80 Z827 80),Z4136,(R u80 Z827 80),(R u80 Z827 80)⟩,Z1539,(R u34 (R u18 Z2560 18) 34),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z912 82),Z4156,(R u82 Z912 82),(R u82 Z912 82)⟩,(R u34 (R u1 Z1666 1) 34),Z2647⟩,⟨⟨Z308,Z3949,Z308,Z308⟩,(R u18 Z1094 18),(R u34 Z1917 34),Z2947⟩,⟨⟨Z472,Z4023,Z472,Z472⟩,Z1262,(R Z2112 u109 109),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z689,Z4090,Z689,Z689⟩,Z1433,(R u61 Z2284 61),Z3577⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3896,(R u65 Z115 65),(R u65 Z115 65)⟩,Z961,(R u98 Z1742 98),Z2699⟩,⟨⟨Z335,Z3967,Z335,Z335⟩,Z1156,Z1985,Z3013⟩,⟨⟨Z525,Z4039,Z525,Z525⟩,Z1311,(R u98 Z2154 98),Z3351⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4108,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,Z1478,Z2344,Z3637⟩⟩,⟨⟨⟨Z173,Z3915,Z173,Z173⟩,(R u82 Z997 82),Z1796,Z2781⟩,⟨⟨Z359,Z3983,Z359,Z359⟩,Z1197,Z2027,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z562,(R Z4055 u109 109),Z562,Z562⟩,(R (R Z1366 u31 31) u59 59),Z2223,Z3460⟩,⟨⟨(R u80 Z814 80),(R Z4124 u109 109),(R u80 Z814 80),(R u80 Z814 80)⟩,Z1515,(R u80 Z2476 80),Z3724⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3932,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1057,(R u98 Z1837 98),Z2898⟩,⟨⟨(R u1 Z417 1),Z4007,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1225,Z2053,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z628,Z4071,Z628,Z628⟩,Z1403,Z2253,Z3517⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4140,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1546,(R u98 (R u82 Z2586 82) 98),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,Z4160,Z922,Z922⟩,(R u98 (R u65 Z1692 65) 98),Z2664⟩,⟨⟨Z315,Z3955,Z315,Z315⟩,(R u82 Z1108 82),(R u98 Z1932 98),(R Z2963 u125 125)⟩,⟨⟨Z501,Z4027,Z501,Z501⟩,Z1274,(R u34 Z2125 34),Z3318⟩,⟨⟨(R Z695 u16 16),Z4094,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1439,(R u61 Z2296 61),Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3901,(R u65 Z126 65),(R u65 Z126 65)⟩,Z967,Z1763,(R u61 Z2720 61)⟩,⟨⟨Z342,(R Z3971 u109 109),Z342,Z342⟩,(R Z1176 u95 95),(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z531,Z4043,Z531,Z531⟩,(R u82 Z1323 82),(R u98 Z2163 98),Z3378⟩,⟨⟨Z761,Z4112,Z761,Z761⟩,(R (R Z1495 u95 95) u125 125),Z2371,Z3649⟩⟩,⟨⟨⟨Z187,Z3920,Z187,Z187⟩,(R u82 Z1007 82),(R u34 Z1803 34),Z2788⟩,⟨⟨(R Z379 u16 16),Z3987,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1210,Z2031,(R u123 Z3099 123)⟩,⟨⟨Z575,Z4059,Z575,Z575⟩,Z1381,Z2229,Z3465⟩,⟨⟨(R u80 Z818 80),(R Z4128 u109 109),(R u80 Z818 80),(R u80 Z818 80)⟩,Z1527,Z2499,Z3741⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3936,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1065,Z1852,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4011,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1229,Z2057,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z633,Z4075,Z633,Z633⟩,Z1411,Z2258,Z3536⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4144,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1617,(R (R Z2615 u55 55) u59 59),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3863,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z938,Z4164,Z938,Z938⟩,(R u34 (R Z1729 u2 2) 34),Z2679⟩,⟨⟨Z322,Z3959,Z322,Z322⟩,(R u82 Z1120 82),(R u98 Z1942 98),Z2990⟩,⟨⟨Z515,Z4031,Z515,Z515⟩,Z1288,(R u34 Z2132 34),Z3324⟩,⟨⟨Z706,Z4098,Z706,Z706⟩,Z1444,Z2331,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3905,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z972 18),Z1777,Z2745⟩,⟨⟨Z346,Z3975,Z346,Z346⟩,(R (R Z1181 u95 95) u119 119),Z2013,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z544,Z4047,Z544,Z544⟩,(R u82 Z1332 82),Z2174,Z3399⟩,⟨⟨(R u80 Z806 80),Z4116,(R u80 Z806 80),(R u80 Z806 80)⟩,(R (R Z1499 u95 95) u125 125),(R Z2380 u109 109),Z3684⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3924,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1021,(R u34 Z1813 34),Z2804⟩,⟨⟨(R u80 Z388 80),Z3995,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1214,Z2042,Z3111⟩,⟨⟨(R u80 Z602 80),Z4063,(R u80 Z602 80),(R u80 Z602 80)⟩,Z1394,Z2235,Z3491⟩,⟨⟨(R u80 Z822 80),(R Z4132 u109 109),(R u80 Z822 80),(R u80 Z822 80)⟩,Z1532,Z2538,Z3761⟩⟩,⟨⟨⟨Z262,Z3940,Z262,Z262⟩,Z1076,Z1877,(R u61 Z2918 61)⟩,⟨⟨(R u65 Z443 65),Z4015,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1233,Z2064,(R u61 Z3184 61)⟩,⟨⟨Z650,Z4079,Z650,Z650⟩,Z1421,Z2265,Z3543⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4148,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u123 Z2622 123),Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
