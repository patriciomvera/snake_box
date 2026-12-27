import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131957099724906) (lf 90119) (lf 90119)) (lf 127005338427527) (lf 15906611405) (lf 991347)) (node (lf 25840603750411) (lf 11745452199) (lf 1761367) (lf 3408159)) (node (lf 118208171548823) (lf 136902151184537) (lf 9298167940976811344028) (lf 3318163)) (node (lf 8117288054694580748428) (lf 106115557171361) (lf 1062978719843958954) (lf 119857237147676))) (node (node (lf 11208302727) (lf 12416589993) (lf 16175079631) (lf 136905641238713)) (node (lf 7600842271574581174410) (lf 132503030849709) (lf 66526963769431) (lf 3309867)) (node (lf 101715094462601) (lf 1548349) (lf 16242229475) (lf 3244397)) (node (lf 18144022470681) (lf 127008023109831) (lf 139104396091597) (lf 1425454))) (node (node (lf 1812062219) (lf 129204361732267) (lf 1728595) (lf 139104597410012)) (node (lf 1812127763) (lf 133602810945683) (lf 990912328639266970) (lf 3522875)) (node (lf 32437673615371) (lf 139100906021045) (lf 127008761233574) (lf 3416479)) (node (lf 53330676293657) (lf 1646729) (lf 1990771) (lf 2064508))) (node (node (lf 9887797121271134789642) (lf 12684992683) (lf 1089990970819895442) (lf 3383707)) (node (lf 86321931657363) (lf 12416622741) (lf 139103322218715) (lf 3342663)) (node (lf 6862900449933387776138) (lf 1532079) (lf 136904835670185) (lf 131951059927056)) (node (lf 123705863905425) (lf 129207314768011) (lf 68727597867123) (lf 119860592590926)))) (node (node (node (lf 1138823) (lf 1384489) (lf 183623744045126) (lf 942167)) (node (lf 43433863667727) (lf 35737416622125) (lf 5839151175) (lf 3522847)) (node (lf 711652314142883974) (lf 1531963) (lf 1843297) (lf 3490145)) (node (lf 8117414157133615890572) (lf 1745097) (lf 62129722712141) (lf 136349911810076))) (node (node (lf 13355835527) (lf 15637749897) (lf 15101173905) (lf 136905574121656)) (node (lf 10035244966473436872716) (lf 132503030833297) (lf 53332287234073) (lf 3457327)) (node (lf 828750302635278484) (lf 68723839311931) (lf 7047274567) (lf 3482023)) (node (lf 18144022437905) (lf 963883583378350214) (lf 1080994218401956012) (lf 131953073193006))) (node (node (lf 9597722763) (lf 129205167022219) (lf 12470512451469814947858) (lf 1139544861982818492)) (node (lf 5570256915) (lf 3825639475) (lf 1810525) (lf 3408193)) (node (lf 87421711769747) (lf 106115557138589) (lf 62129454243881) (lf 3383707)) (node (lf 123705863954589) (lf 58829979639883) (lf 7718330419) (lf 123157785346106))) (node (node (lf 112710479126669) (lf 11879686285) (lf 7852433491) (lf 3326221)) (node (lf 954862087250813074) (lf 9002857885867424759956) (lf 139103053766861) (lf 3457359)) (node (lf 1286173) (lf 1581121) (lf 59930564976683) (lf 1245208)) (node (lf 8265006124671624773776) (lf 1053962173263995018) (lf 136905641320661) (lf 136353267253326)))) (node (node (node (lf 1105927) (lf 7046766631) (lf 13893198023) (lf 8121131113)) (node (lf 87420906365063) (lf 62126769446959) (lf 118211661586583) (lf 3260709)) (node (lf 963857191810515078) (lf 1414163272302936090) (lf 193520556769312) (lf 3342691)) (node (lf 1288047087694594062) (lf 47834058006599) (lf 68727060930605) (lf 105563719991326))) (node (node (lf 9740205152083657170950) (lf 58827831877675) (lf 16174882961) (lf 1711436585663037532)) (node (lf 11879456911) (lf 132504104607889) (lf 51133398212635) (lf 3309875)) (node (lf 1269787) (lf 68723570860061) (lf 6912794663) (lf 3342709)) (node (lf 53328528793617) (lf 5973286983) (lf 202317723697256) (lf 1753174))) (node (node (lf 11476787339) (lf 3288703019) (lf 133605361361107) (lf 3227907)) (node (lf 14161191059) (lf 4094107701) (lf 53332555816989) (lf 3547567)) (node (lf 120407060603027) (lf 139101174472861) (lf 136905372803303) (lf 95667175669776)) (node (lf 123708011454623) (lf 129206509478091) (lf 134706483585203) (lf 138550948364346))) (node (node (lf 918828892453732493) (lf 15906218125) (lf 7852433429) (lf 3424531)) (node (lf 17044108140551) (lf 35737953443865) (lf 123709890928797) (lf 3277139)) (node (lf 85837127663781805736280084) (lf 1441187618913452064) (lf 1630361895557480490) (lf 123155503644696)) (node (lf 1417385) (lf 6241755149) (lf 134706483601589) (lf 128657491050586)))) (node (node (node (lf 2617368583) (lf 7046897705) (lf 13893214353) (lf 8121032761)) (node (lf 113811198697611) (lf 35737416572945) (lf 14430027926) (lf 3211559)) (node (lf 88520954929301) (lf 103916399648923) (lf 1859683) (lf 3359083)) (node (lf 87421577519247) (lf 118211393167559) (lf 132507057873069) (lf 126454441230366))) (node (node (lf 900812294115631238) (lf 10994520702001000833034) (lf 1080977173958426768) (lf 139104664527069)) (node (lf 6493974569610265067656) (lf 63225878454323) (lf 1558295504352788506) (lf 3359035)) (node (lf 32437539397643) (lf 95509714816837451367415836) (lf 127558852821190) (lf 3187075)) (node (lf 53328528777233) (lf 1646791) (lf 16175177961) (lf 1917034))) (node (node (lf 13624500363) (lf 4094042157) (lf 133605092909203) (lf 3350935)) (node (lf 12013756563) (lf 12416622771) (lf 68725987057741) (lf 3293509)) (node (lf 120407194820755) (lf 9298023808194401697964) (lf 136904835915945) (lf 113259361976336)) (node (lf 106113677893777) (lf 129206375243915) (lf 134156727763122) (lf 126456722931776))) (node (node (lf 43431850270727) (lf 1360113478899417102) (lf 16443482325) (lf 3391773)) (node (lf 10256777027746147745798) (lf 136902151184565) (lf 139103053717661) (lf 3391835)) (node (lf 121506572230805) (lf 12953559201) (lf 129758144512202) (lf 1277980)) (node (lf 1368103) (lf 13758980237) (lf 139104664330421) (lf 128657893703776))))) (node (node (node (node (node (lf 155655) (lf 138554169589866) (lf 155655) (lf 155655)) (lf 95668787273862) (lf 14832738445) (lf 991335)) (node (lf 43432789794827) (lf 11745419407) (lf 5973401683) (lf 3440927)) (node (lf 118207768879239) (lf 136901614182553) (lf 9298167940976811278492) (lf 3375457)) (node (lf 8117414157133615939732) (lf 869298094524989600) (lf 129207784521898) (lf 123155772080156))) (node (node (lf 13355786375) (lf 15637815465) (lf 15101190289) (lf 16712106216)) (node (lf 7600842271574581174406) (lf 132503030849705) (lf 53332287348761) (lf 3326251)) (node (lf 101715094446217) (lf 35738222026805) (lf 16242262243) (lf 3375473)) (node (lf 18144022470673) (lf 118211393151111) (lf 139104396091565) (lf 105564793733166))) (node (node (lf 5033287691) (lf 102815948431499) (lf 63228026200147) (lf 139104597409980)) (node (lf 3422740499) (lf 133603213598867) (lf 120960977617050) (lf 3326269)) (node (lf 50029859659787) (lf 103916399599773) (lf 1908841) (lf 3473789)) (node (lf 53330676293649) (lf 15638012041) (lf 7852679251) (lf 105565599039546))) (node (node (lf 86321394720907) (lf 11611234445) (lf 1089990970954113170) (lf 3211529)) (node (lf 99516339658901) (lf 16443187381) (lf 123709890977949) (lf 3342667)) (node (lf 8043618172539944263826) (lf 1532063) (lf 1080992019110232232) (lf 138548129792016)) (node (lf 123708011454617) (lf 1053962173398221003) (lf 68727597867061) (lf 123159127523406)))) (node (node (node (lf 1204359) (lf 3288670247) (lf 183623744045070) (lf 843863)) (node (lf 87420906365067) (lf 35737416622121) (lf 5839151127) (lf 3178789)) (node (lf 963857191877664914) (lf 33539064422427) (lf 193520556802136) (lf 3514795)) (node (lf 1302559) (lf 1745101) (lf 62129722712109) (lf 138548935098396))) (node (node (lf 11208417415) (lf 1400875) (lf 16174915729) (lf 16712007864)) (node (lf 10035244966473436872712) (lf 106114751733905) (lf 66526963769369) (lf 3506479)) (node (lf 828746454143238280) (lf 33539064504349) (lf 7047274535) (lf 3506545)) (node (lf 35736342749209) (lf 1035941177416278150) (lf 1135037413930401964) (lf 1523770))) (node (node (lf 11476770955) (lf 837765199746654346) (lf 120410953392339) (lf 3162371)) (node (lf 5570453523) (lf 4094074931) (lf 53332555817045) (lf 3473729)) (node (lf 87421711769739) (lf 139101174472885) (lf 66528037642313) (lf 83572547584016)) (node (lf 88521357598865) (lf 50033081278475) (lf 7718199347) (lf 128655343566906))) (node (node (lf 112711552868493) (lf 15906250925) (lf 6241853525) (lf 3457297)) (node (lf 954862087519248530) (lf 1515577) (lf 121510733389981) (lf 3490127)) (node (lf 33537051025421) (lf 35738221944865) (lf 1630362445917470794) (lf 105563317338136)) (node (lf 368681) (lf 1679437) (lf 136905641320629) (lf 138552290541646)))) (node (node (node (lf 1543577607) (lf 3825606697) (lf 113813011087502) (lf 8121131097)) (node (lf 96216999387271) (lf 62125695688721) (lf 14430126278) (lf 3309861)) (node (lf 1253401) (lf 1414162721943142426) (lf 1585320401323098144) (lf 3211625)) (node (lf 1288047087694561294) (lf 56630687948871) (lf 13429788191944845393964) (lf 113260301500446))) (node (node (lf 84122371432583) (lf 58827831894059) (lf 16175079569) (lf 1711436585663037500)) (node (lf 97316510998665) (lf 8855301943827497320616) (lf 1558296054712647754) (lf 3326259)) (node (lf 32437673631771) (lf 68723839311925) (lf 128108608643271) (lf 3211639)) (node (lf 53330676293663) (lf 7047028807) (lf 1657386792527921200) (lf 1785946))) (node (node (lf 13624270987) (lf 4094009387) (lf 133604958691475) (lf 3285391)) (node (lf 10403111059) (lf 7852204085) (lf 68725718605853) (lf 3178821)) (node (lf 102814874558603) (lf 139100905971869) (lf 132506789404873) (lf 1179664)) (node (lf 88521223381137) (lf 113813212455051) (lf 133605898215603) (lf 113262583201856))) (node (node (lf 1171471) (lf 8707709976289488486540) (lf 14832804051) (lf 3211543)) (node (lf 47830836387863) (lf 66524816023577) (lf 139103322218701) (lf 3359063)) (node (lf 85837127663781805736280076) (lf 1441187618913386528) (lf 130307900334283) (lf 128653061865496)) (node (lf 1482921) (lf 1679563) (lf 139104933028053) (lf 131956025983066)))) (node (node (node (lf 2617434119) (lf 11879653543) (lf 15101190345) (lf 8120901689)) (node (lf 113810124955783) (lf 62126769446953) (lf 118211594469526) (lf 3309863)) (node (lf 84122774184073) (lf 12550824107) (lf 194621209362531) (lf 3391851)) (node (lf 10671579287) (lf 127007486189767) (lf 139104127639757) (lf 128653464518686))) (node (node (lf 900812294652502150) (lf 10994736874783114616842) (lf 1080987069697327248) (lf 139104664527037)) (node (lf 1204243) (lf 63225878437907) (lf 121510733439179) (lf 3391803)) (node (lf 50031738724379) (lf 106115557187741) (lf 127558852821158) (lf 3219847)) (node (lf 53330676293661) (lf 15638012103) (lf 16175177905) (lf 1966192))) (node (node (lf 7453250302387237781643) (lf 7315365933) (lf 133605361344659) (lf 3482023)) (node (lf 14161240211) (lf 12685058227) (lf 68725987057693) (lf 3342661)) (node (lf 120407194820747) (lf 1581243) (lf 136905372803273) (lf 119856431841296)) (node (lf 123705863938193) (lf 129207314800843) (lf 1099011914909499570) (lf 128655746220096))) (node (node (lf 25840603766799) (lf 1360113478899384334) (lf 14832803989) (lf 3490077)) (node (lf 87421443301523) (lf 136901614280857) (lf 139103053652125) (lf 3473755)) (node (lf 103914386137229) (lf 12953526449) (lf 129758144512170) (lf 102265050841116)) (node (lf 1324114368224616454) (lf 1810637) (lf 1117027414004367540) (lf 131956428636256))))) (node (node (node (node (node (lf 155659) (lf 138554572243056) (lf 155659) (lf 155659)) (lf 126455112851590) (lf 15906480269) (lf 991319)) (node (lf 25840603750407) (lf 792729753094504590) (lf 5973401671) (lf 3473695)) (node (lf 118208171532435) (lf 864792845361676440) (lf 9298154428528259072156) (lf 3408225)) (node (lf 8117414157133615939724) (lf 178126521466952) (lf 1941613) (lf 128653330300956))) (node (node (lf 10134610055) (lf 12416524425) (lf 16174932113) (lf 136905574121656)) (node (lf 1187857) (lf 106114751766673) (lf 53332287332377) (lf 3359023)) (node (lf 6789122479188201341064) (lf 35738222026797) (lf 1892455) (lf 3408241)) (node (lf 35736342749213) (lf 127007486173319) (lf 139104127393965) (lf 113261375242286))) (node (node (lf 2885902347) (lf 129205167038635) (lf 63228026216531) (lf 139104597278908)) (node (lf 5570224147) (lf 102266662445202) (lf 120960977551514) (lf 3350935)) (node (lf 50031738740763) (lf 139100906021037) (lf 66528037642343) (lf 3506557)) (node (lf 88521357631641) (lf 1663051) (lf 7852679219) (lf 113262180548666))) (node (node (lf 95118293049483) (lf 15906218155) (lf 1744981) (lf 3178765)) (node (lf 117108525703317) (lf 12685058197) (lf 139103053766869) (lf 3359055)) (node (lf 8043618172539944263818) (lf 1433759) (lf 1117024664621220008) (lf 85772107743256)) (node (lf 123708011454609) (lf 981897982156300426) (lf 13724918087124272185396) (lf 128656685744206)))) (node (node (node (lf 1204363) (lf 3825541159) (lf 183623744012302) (lf 1684412238985478230)) (node (lf 96216999387275) (lf 62125695688745) (lf 5839052823) (lf 3195173)) (node (lf 963853893275631750) (lf 1414163272303001642) (lf 1585320401323098144) (lf 3539297)) (node (lf 17044242358287) (lf 14228750536) (lf 68726792478765) (lf 1294366))) (node (node (lf 13355901063) (lf 32438747504683) (lf 16175079625) (lf 136905574121656)) (node (lf 9731956877) (lf 132504104607913) (lf 103972048106303450790821912) (lf 3522863)) (node (lf 828750302635278472) (lf 68723570860085) (lf 6913024071) (lf 3539313)) (node (lf 53328528793625) (lf 1035945575462789254) (lf 1135039063399170220) (lf 1572928))) (node (node (lf 13624254603) (lf 1053937981860438154) (lf 133605092925651) (lf 3187075)) (node (lf 82814444134824463330082835) (lf 3557187605) (lf 53332555817037) (lf 3506497)) (node (lf 120407194837147) (lf 106115557073053) (lf 66528037642281) (lf 85771570872336)) (node (lf 123705863954585) (lf 12175328519691929477130) (lf 134706483716307) (lf 131953878499386))) (node (node (lf 112711552966797) (lf 12684992653) (lf 7852466261) (lf 3490065)) (node (lf 1237015) (lf 35737953542169) (lf 139103053766813) (lf 3539279)) (node (lf 51129237069837) (lf 11806208974138999439392) (lf 1630362445917470762) (lf 113259898847256)) (node (lf 434217) (lf 6241755211) (lf 139104664576213) (lf 123159664394326)))) (node (node (node (lf 2617319431) (lf 7046832169) (lf 15101190349) (lf 8121131065)) (node (lf 113810124972175) (lf 35737416605713) (lf 14430126230) (lf 3326245)) (node (lf 48929945346057) (lf 12685107379) (lf 15101304993) (lf 3309929)) (node (lf 1288046537603203086) (lf 47834057990151) (lf 139104396091627) (lf 119857371365406))) (node (node (lf 92919001391241) (lf 58827026554891) (lf 1080987069697327304) (lf 1711436585662906428)) (node (lf 11879456909) (lf 8855234388183685070992) (lf 1558296054712647706) (lf 3473717)) (node (lf 50029859676187) (lf 68723839311917) (lf 128108608643239) (lf 3252619)) (node (lf 35736342732825) (lf 7047159881) (lf 202317723697200) (lf 1835104))) (node (node (lf 11476885643) (lf 3020251149) (lf 133605361377491) (lf 3293443)) (node (lf 12013723795) (lf 7852236853) (lf 68725987057749) (lf 3195205)) (node (lf 120407060603019) (lf 139100905906333) (lf 132506789404841) (lf 102264245534736)) (node (lf 106113677893785) (lf 129207314784459) (lf 134156727894226) (lf 119859653066816))) (node (node (lf 17043571204107) (lf 1433647) (lf 16443416787) (lf 3244315)) (node (lf 47830836371475) (lf 11511308765289616048152) (lf 123709890863261) (lf 3211609)) (node (lf 86322065875085) (lf 1441187618644951072) (lf 130307900334251) (lf 131951596797976)) (node (lf 1482925) (lf 14832738507) (lf 139104933028021) (lf 136354072559706)))) (node (node (node (lf 4764917767) (lf 12416524455) (lf 16174932169) (lf 66528306077785)) (node (lf 113811198697607) (lf 62126769446929) (lf 53332287348821) (lf 3326247)) (node (lf 101715094462613) (lf 12550824091) (lf 133606435250403) (lf 3457387)) (node (lf 720663361889681550) (lf 127008023060679) (lf 139104127639725) (lf 131951999451166))) (node (node (lf 1138699) (lf 10994736881380184383498) (lf 1080987069697294480) (lf 139104664395965)) (node (lf 1543675923) (lf 1378164161628233746) (lf 121510733439131) (lf 3473723)) (node (lf 32437673615379) (lf 139101174472891) (lf 1044962122311188646) (lf 3375485)) (node (lf 35736342700049) (lf 13490512009) (lf 16175145137) (lf 1982578))) (node (node (lf 1155085) (lf 7315234829) (lf 981902380739747986) (lf 3514795)) (node (lf 14161436819) (lf 16443154611) (lf 123709890978005) (lf 3162439)) (node (lf 120409073868947) (lf 1581231) (lf 136905372803241) (lf 123154966773776)) (node (lf 123708011454621) (lf 120410416439435) (lf 133605831098546) (lf 131954281152576))) (node (node (lf 43432789811215) (lf 1360112928808026126) (lf 16443416725) (lf 3522845)) (node (lf 118207768879251) (lf 106115288604825) (lf 9298167940976811344076) (lf 3490139)) (node (lf 121508719730837) (lf 12953526433) (lf 1062978719843958954) (lf 105563585773596)) (node (lf 127005338443943) (lf 1941709) (lf 1135041812513849524) (lf 136354475212896))))) (node (node (node (node (lf 141838208024582) (lf 126455515504774) (lf 1695823) (lf 942183)) (node (lf 43432789794823) (lf 1450033) (lf 5973401623) (lf 3490079)) (node (lf 118208171532423) (lf 1116998273120764072) (lf 9298167940976408625308) (lf 3473761)) (node (lf 8117414155484147122316) (lf 1679561) (lf 68727060930667) (lf 131951865233436))) (node (node (lf 11208351879) (lf 15637881001) (lf 16175079629) (lf 16712106168)) (node (lf 26939175854093) (lf 132504104607917) (lf 66526963769417) (lf 3408175)) (node (lf 720660063086346376) (lf 35738222026781) (lf 7047274595) (lf 3457393)) (node (lf 53328528793629) (lf 127008023044231) (lf 1135039063399416012) (lf 123156980039726))) (node (node (lf 5033385995) (lf 129204361715851) (lf 63228026183699) (lf 139104060407996)) (node (lf 3422773267) (lf 1482805) (lf 120410617757850) (lf 3375425)) (node (lf 85231410240267290920763402) (lf 139100906021021) (lf 62129454243913) (lf 3539325)) (node (lf 88521357631633) (lf 50033081294923) (lf 64329148424243) (lf 119859250413626))) (node (node (lf 95118293082253) (lf 12685025453) (lf 5973385299) (lf 3293453)) (node (lf 117110136348821) (lf 16443220149) (lf 121510733455517) (lf 3408207)) (node (lf 8043618172539877081226) (lf 105565599940766) (lf 1925227) (lf 86871619387416)) (node (lf 7084274890716363292816) (lf 1053955576194228362) (lf 139104933028083) (lf 131955220676686)))) (node (node (node (lf 9799024774) (lf 2751782921) (lf 1504245711217672206) (lf 2039929)) (node (lf 113809185431691) (lf 35737416622097) (lf 12617969311018801217558) (lf 3227941)) (node (lf 963857191877664902) (lf 1414163272303001626) (lf 193520556802080) (lf 3195235)) (node (lf 1288047087694594070) (lf 1630279) (lf 68727060930637) (lf 102265185058846))) (node (node (lf 13356032135) (lf 58827026571307) (lf 15101141137) (lf 2072701)) (node (lf 9731956873) (lf 132503030800529) (lf 1794139) (lf 3162419)) (node (lf 828750302635262088) (lf 68723570860077) (lf 6913024039) (lf 3309941)) (node (lf 35736342749201) (lf 1646665) (lf 1974385) (lf 1687630))) (node (node (lf 10403045515) (lf 1417261) (lf 118211795902611) (lf 3195139)) (node (lf 10134659219) (lf 7852171315) (lf 68725987057755) (lf 3522881)) (node (lf 102814874558611) (lf 139101174472877) (lf 13282196222757367775272) (lf 86871082516496)) (node (lf 123705863954577) (lf 120410416455883) (lf 134706483716275) (lf 136351925076026))) (node (node (lf 918828891648401546) (lf 15906349229) (lf 7852499029) (lf 3522833)) (node (lf 17044108140563) (lf 66524816023605) (lf 139103322218709) (lf 3162451)) (node (lf 85835946946058649289785356) (lf 1441187618913452080) (lf 1630362445917274154) (lf 119856968712216)) (node (lf 160532187676712) (lf 7315628109) (lf 139104664576181) (lf 123159932829786)))) (node (node (node (lf 1543626759) (lf 3825541129) (lf 16174932173) (lf 8121032793)) (node (lf 113810124955787) (lf 62126769446957) (lf 118211594469526) (lf 3162407)) (node (lf 48932092846103) (lf 12685107355) (lf 15101296800) (lf 3342697)) (node (lf 10805829783) (lf 12027736550504451858438) (lf 132507057873101) (lf 123155906297886))) (node (node (lf 110511187435657) (lf 58827831861259) (lf 1008919579920498832) (lf 1711436585126035516)) (node (lf 11879456905) (lf 1466419) (lf 1558296054712582170) (lf 3211577)) (node (lf 32437539397651) (lf 68723839311901) (lf 128108608413863) (lf 3449251)) (node (lf 35736342732817) (lf 5973286921) (lf 202317723664432) (lf 1884262))) (node (node (lf 13624369291) (lf 7315234859) (lf 120410953375891) (lf 3326211)) (node (lf 14161207443) (lf 93091568025198314593337364) (lf 53332555767837) (lf 3227973)) (node (lf 120409073885339) (lf 7084401006900703232156) (lf 136904835915977) (lf 105562780467216)) (node (lf 123705863938201) (lf 120410282221707) (lf 134156727894194) (lf 123158187999296))) (node (node (lf 17043571204103) (lf 1360113478899417126) (lf 14295916693) (lf 3375389)) (node (lf 47830836371463) (lf 106115288703129) (lf 139103322218653) (lf 3359067)) (node (lf 103914386186389) (lf 12953559217) (lf 130307900137643) (lf 86871887822876)) (node (lf 12081004712) (lf 15906480331) (lf 136905641074869) (lf 138553095848026)))) (node (node (node (lf 10134560903) (lf 15637749927) (lf 13893181585) (lf 66527500640313)) (node (lf 6420178585566483398790) (lf 97318524526737) (lf 53332287348809) (lf 3244331)) (node (lf 101715631349911) (lf 846779546229620890) (lf 15705358563) (lf 3506539)) (node (lf 1318945) (lf 118210990497927) (lf 130307900154029) (lf 138549069316126))) (node (node (lf 1812045835) (lf 96218878664843) (lf 1080987069563076752) (lf 139104127525053)) (node (lf 3422724115) (lf 133603213615283) (lf 120960977617098) (lf 3506491)) (node (lf 50029859659795) (lf 103916399665309) (lf 127558852591782) (lf 3391869)) (node (lf 53328528744465) (lf 1908937) (lf 132506990739632) (lf 2031736))) (node (node (lf 9887797121270329483274) (lf 11879686315) (lf 1089988771796639890) (lf 3547567)) (node (lf 29138736029715) (lf 12685090997) (lf 123709890977997) (lf 3211591)) (node (lf 120409073868939) (lf 1581215) (lf 132506789159081) (lf 128652524994576)) (node (lf 106113677861009) (lf 129206509461643) (lf 2007157) (lf 138551351017536))) (node (node (lf 43433863553039) (lf 11879702699) (lf 1098999269653364884) (lf 3359007)) (node (lf 87421443301511) (lf 136902151184553) (lf 8265136760400524181660) (lf 3539291)) (node (lf 6936696433977169445004) (lf 12953460897) (lf 129758144315562) (lf 113260167282716)) (node (lf 127004935774343) (lf 1679501) (lf 1135043461982617780) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9e3ae82930f4d 0x1e8e149829d0f45 0x1e8c3a882910ead 0x1e8e1dc84128ea3) (w 0x9e2403c103001d 0x1d2433f480980f6 0x1eda406c6c71017 0x1d24363480f8a8a)) (q (w 0x204e40683729023 0x27a40ac145031d 0x197c367481780a2 0xdd432e86cc8d9f) (w 0x5143e448198d0e 0x207628e85389037 0x1a9240fc459001d 0x6cc28848218e92))) (q (q (w 0x2096012800e9047 0x64c413c80b0e05 0x1ae63a486b89053 0x1a92415c0270405) (w 0xf6c25f46a59022 0x20b610f85649023 0xe32417c7490e45 0x1a22418c419083e)) (q (w 0x1cd439046898cbe 0x164e1c285930dae 0x1cac336c70b0cd9 0x1c8641087228daf) (w 0x1a12419c29106e9 0x126241ac6a90e52 0x5140c848378206 0x20ee30287be9073)))) (q (q (q (w 0x180c3db483d8f62 0x9e2420c7bf107f 0x6bc3ae48438466 0x187c2db48458366) (w 0x1c0c39183750a22 0xb0c007461f8d8e 0x1abe39c86ae908f 0x21260f782bd0d16)) (q (w 0x17fa425c32906dd 0xee424c484d85c6 0x214641a8190909f 0x190a429c2d90589) (w 0x1b1a42ac26104ca 0x1a440f748578d72 0x179c2ec46538ca6 0xdcc40681928d23))) (q (q (w 0x216e17b81f690b3 0x217639f87410e09 0x49a42fc6b705e9 0x1c2c38448618202) (w 0x143c432c6cd10c7 0x1ba639486e890cf 0x1bae355870b0dd5 0x143a434c34b03ed)) (q (w 0x1d04364486b904e 0x554007486d8e7e 0x54c007415182a2 0x1bda438c14f10df) (w 0x21d638188738e92 0x1aea43bc65d0d7d 0x21e634086bb8e82 0x1ed243bc8770df9))))) (q (q (q (q (w 0x21cc39e487b8a1e 0x21fe433837290fb 0x22060a4814b001d 0x1a541c286590db5) (w 0x137c20d838c9107 0x221e20a838c910b 0x222627984ef0719 0x124a42dc2fd10b5)) (q (w 0x196c354488b88aa 0x2236365827b0d53 0x58a447c097001d 0x3a0b1c165001a) (w 0xc3a0acc15902b6 0x34c0884165856e 0x1bce3a486f29123 0x1ab233fc82f0cfd))) (q (q (w 0x13a41c646ad8cbe 0x1ec425087be9127 0x1bcc38144a18f6a 0x1cfe3a0873e8de7) (w 0x7da343c65d0d0d 0x18143fe4895843e 0x1c2428747ed8fda 0x1b4c1c247fd8cba)) (q (w 0x7bc32c8694912f 0x1a561ee84c48cb3 0x189a44cc0d70985 0x1a340f7489b8bce) (w 0x227643283728d1b 0x197632e870910f5 0x15ea44fc5e70bad 0x22341b948a18a3a)))) (q (q (q (w 0x22963a486e49147 0x10b444448a78e06 0x22ae3a086f89153 0x188a456c301025d) (w 0x1ba434248af8bce 0x14fa459c40d1163 0x12fa45ac1fd0aaa 0xc9c3c548b787ba)) (q (w 0x20640c948b98652 0x9ec41a81929177 0x9042cf857c917b 0x113c24a424187a2) (w 0x22fe32d87268afb 0x134c3f748c18b6e 0x15fa461c7830ffe 0x16b2462c26104de))) (q (q (w 0xe2c21f48c787fa 0xb400748c98712 0x1d263a487189197 0x233619882330621) (w 0xfa2467c28f06e9 0x14405c48d187e6 0x20bc38c404b8096 0x16aa38cc56d0b66)) (q (w 0xf9a469c5bf07fa 0x235626184c707ea 0x1cf246bc86d06e1 0x112c1c648d98e92) (w 0x223e04d888e91b7 0x23760838105001d 0xdc246fc25f03ed 0x1ce432548e18d8e)))))) (q (q (q (q (q (w 0x7bc003868b11c7 0x239e117823511cb 0x23a613c86a506e5 0x192e326864b000d) (w 0x432326c3b90759 0x144a475c009001a 0x1cfc39248ed8956 0x1936326841291df)) (q (w 0xdc442bc8570621 0x23ce20e838c91e3 0x1b0247ac0d3001d 0x1ae439e465f8cbe) (w 0x23de1ed84128d83 0x23e602880530b05 0x1b9247dc5950af5 0x196c36546e5905e))) (q (q (w 0x20be1ba865b8e4e 0x224a47ec5950c81 0x23fe25f889389ca 0x1902480c7290e39) (w 0x15ba481c64705ce 0x1d0438d49058466 0x241e16d82c48e37 0x242607f80fb001d)) (q (w 0x1bba390c72104f1 0x2212377c6d30e72 0x242e28b888589ba 0x1d82486c5f30c89) (w 0xa443b0c7a9051e 0x1d443b047a984ea 0x243e2c386368ec3 0x16d2488c3990931)))) (q (q (q (w 0xe8420949138b0e 0x245e1cc838c922b 0x126a48cc4df0719 0xee41c6491b8746) (w 0x247e239838c923b 0x188c31582e30bf9 0x246626e89189243 0x188a491c1970a2d)) (q (w 0x158a492c5430bbe 0x249e3118627044e 0x24a6322826f0b51 0x106c443492b8c82) (w 0x198439e8636910f 0x1c47186d28cc3 0xb9c2ff46d3870a 0x10b41c642e78c7a))) (q (q (w 0x24b61df838c91c7 0xe32497c3fb0a2d 0x220c0f74931885e 0x24ce19086469107) (w 0x140a44ec89d0a19 0x104a280c5010716 0x1c2c395450380ae 0x24de22a8494926b)) (q (w 0x24e627483d50989 0x130c49dc4790ba9 0x89c313493d88a2 0x1ec3a942278c46) (w 0x130a4a0c7a1127f 0x63a4a1c4c707ea 0x1d04340494581e6 0xc3c43c8190928f))))) (q (q (q (q (w 0x1b4a4a4c329035e 0x14fa1e5c3c70796 0x17524a5c3bf0772 0x21e4188494d8a3a) (w 0x25460998945129f 0xf9a4a9c26f0c81 0x255626184bf00ae 0x10e24abc33706e1)) (q (w 0xe2c1c4851703b6 0x256e219875292b3 0x198625986610ded 0xea37bc5870ad5) (w 0x8941dec023077a 0x257e4a0819292bb 0x1be24b0c4870a19 0x12dc40a86f9928e))) (q (q (w 0x109c4714947828a 0xf2409a84b691c7 0x259639486fa92c7 0x209c288471d8e3a) (w 0x63a4b4c19112cf 0x112c1f2496b8266 0x6cc3d6496d871a 0x12d443a850c92df)) (q (w 0x25ce2cd857892e3 0x16ca384c9350e11 0x12e249ac54d0536 0x80a393c72712ca) (w 0x259629c8541043e 0x10224bac2b70bb1 0x63a4bbc511114e 0x155429d497992ce)))) (q (q (q (w 0x25f6132824a92f7 0x25ea36dc6db0709 0x25ee0fb85ad03fe 0x188a4bfc86d0c6d) (w 0x92442349818b72 0xb14006824a9307 0x209e413818e930b 0x12524c3c3df001d)) (q (w 0x104a4c4c493005a 0x246e48d83a3004a 0xb124c5c331061d 0xeac249498d863a) (w 0x21d4287498f9312 0x14ec10e862a9323 0xbec0fb49938ab2 0x14ec01783a8932b))) (q (q (w 0x15024ccc539132f 0x20b42a0499b874a 0x1544311482d8a72 0x267e2f38640933b) (w 0x18d2189c1450625 0x51425b49a18bbe 0x1b6636c83849347 0x17fa4d2c3d5097d)) (q (w 0x269e2ea85dd05ba 0x17920e8c1d1125d 0x229c287472f8e5e 0x26ae03e89a98816) (w 0x1bf2377c6ef0709 0x57c26346fd8e16 0x26be072847e935b 0x15ec2bc805907c9))))))) (q (q (q (q (q (q (w 0x26ce27786409363 0xf142bc49b58bda 0x26e626e8810936f 0x3a4ddc2610495) (w 0xe8424949bd81aa 0x27064de8494937f 0x6424e1c07d0321 0x1d82459c07d1166)) (q (w 0x11e4173476186d2 0x15f607e857c85cf 0x2562456c1e31159 0x1954003495989e2) (w 0x195e32b80068cab 0x1a327c64f000d 0x19c406640078ca2 0x194634581ee819b))) (q (q (w 0x7ba338c68f03dd 0x1ad416b41ef8d26 0xe1636a838485af 0x19e2306c7330c19) (w 0x1cdc06646798e82 0x19ae394866a819b 0x19ba33dc70b0cf5 0x1b4433e466f8da2)) (q (w 0x1a2e39c86dc8cfb 0x1c3a347c7390d2d 0x1cec32746938e76 0x1a3639d868c8c9f) (w 0x1a1c2c73b0709 0x1cd433840078e6a 0x199e38086668ce3 0x1b6232ac7010ca9)))) (q (q (q (w 0x1b1433446978e02 0x1a76362869c8cd3 0x1aca351c6c50d45 0x1b1436146b38d8a) (w 0x195e36286568d6b 0x1b9a361c1a112a1 0x4ec4c546c59156 0xc2e185856e8da3)) (q (w 0x7da36ac65b0b69 0x24ea36cc2a7055a 0x11d42ee46dd88e6 0x168c0fb47018bae) (w 0x1c3e45881908e17 0x1962394c9291365 0x21f425b4733866a 0xcc4269813b0c6e))) (q (q (w 0x1cde2f4899c8e6b 0xe461ca83910da5 0xe56194865b06e5 0x1bda369c4d312c5) (w 0x22fc2da47399202 0x1d0606e845c8e77 0x932494c5190bb9 0x1b541b9493b80a2)) (q (w 0x254647786328dab 0xadc4c5c4410bb1 0x1c3e387840a9367 0x110449449c580fa) (w 0x4d44a24929856e 0x271e1f984be928b 0xf2a4e4c4df08aa 0x21f425a43cb888e))))) (q (q (q (q (w 0x161c1e486609397 0xbe417f81f6939b 0x274637c84b4939f 0x4ec4e5c9cb0c69) (w 0x1ba420749d38662 0x1b442e384b493ab 0xd1c32245c78c6a 0x276613285ac93af)) (q (w 0x27762bc89db8b06 0x3a4efc0ed0931 0x1c524f0c0910116 0x16544d847158d2e) (w 0x27961ed84c493c7 0x7da4e9c4d313a5 0x163c44149e78692 0x1cfc31948838b22))) (q (q (w 0x27ae2c385b093d3 0x170c36886c10c69 0x7da2e5c4d30b96 0x17cc49549ed85be) (w 0x27be09884c49257 0x17cc32049f1878a 0x27761ed89dc93e7 0x12524fac5511331)) (q (w 0x177c31349f78882 0x4ec2e349f985d6 0x196c2db45c789a6 0x24942db49fb86ea) (w 0x4d426984b493fb 0x2806014849a93ff 0x12ca377c6ef0891 0x218c2854a038792)))) (q (q (q (w 0x281e0808494940b 0x282627c84fb0719 0x282e2f6844d135d 0x124a506c5870c61) (w 0x1024259838f0882 0x124c06b8460941f 0x154c29c4a118932 0xac1014a13873a)) (q (w 0x285e1ce8538942b 0x126250cc3bf0b7d 0x14744d34a1b8202 0x287e28e8578943b) (w 0x28862f6844d0ba9 0x195a511c5ef0bad 0x10342048043002e 0x289606b800e802f))) (q (q (w 0x289e2cb83d50af1 0x124a38bc6590e2d 0x21942864a29873a 0xf842624a2b86e2) (w 0x28be16e81f6945b 0x14ea518c2dd0589 0x191a519c5410776 0xfd44d84317862e)) (q (w 0x126251ac51d143e 0xee42494a37874e 0x28ee435818e9473 0x28f64d885cd0c85) (w 0x117e26280db08bd 0x130c2ec813102c9 0x29060178202947f 0x290e1c483b91421)))))) (q (q (q (q (q (w 0x29161c4839d1421 0x1312523c0ed13ed 0xd140fb4a49878a 0x291e52384b49497) (w 0x292a4e8c9d1031d 0x19643984a4d8682 0x29460128a24949f 0x13ae27584e70719)) (q (w 0x15e42c1840113b1 0xbac2ef862493b3 0x1b3c39f83710c6a 0x294e287870d0e0a) (w 0x8ee338869f0475 0x126252ac107146d 0x15445294a57820e 0x1c5638a854e94a7))) (q (q (w 0xcc4287885d0c6d 0x290429c4a5989b6 0xe7424c4a418a76 0x29764c98a4094b7) (w 0x15e252fc3d50719 0x155c29c4a618b2e 0x285e2ab8a1694c7 0x2674532c4791241)) (q (w 0x156c4904a678aa2 0x247c4c74a698712 0x117e22f84be94d7 0x29b62ce88c50c8d) (w 0x2972537c3010c55 0x4540c94a718aa2 0xca41b841158156 0x29d6194837294e7)))) (q (q (q (w 0xac53bc21d0405 0x239229ec4990a7a 0x1a6a53cc0870576 0x14f43154a7b8caa) (w 0x25ca53ec39d0a7b 0x166c18b497387aa 0xefc49043179272 0x150c29c49398712)) (q (w 0x291e523818e94ff 0x22fc31889250b61 0x2496382873f0e0e 0x1664540c99303ed) (w 0x2a161aa86469507 0x8843154a878b3a 0x2a262ca855d0b7e 0x7da1cac3950b6d))) (q (q (w 0xf2a545c35306aa 0xca444e43cb8886 0x227646b86348887 0x267a46bc45b0bb9) (w 0xca45294a8d9126 0x2a46384850e951f 0x283e4528873141d 0x263616c80d91319)) (q (w 0xe324f3c34d13cd 0xafc2ec4a9387f6 0x7cc1624a958bd6 0x2a6603380b8952f) (w 0x267c321834709fd 0x168c3214a9b8bce 0x17543a085d6953b 0x2a7e28e8a168e83))))) (q (q (q (q (w 0x171a550c51d14b9 0xf3c22f45c78662 0x2a8e1e8838c88bf 0x2a961c485f3124d) (w 0xe32553c08f0825 0x17cc1c64aa988ea 0x2ab62ce86429557 0x2abe23c84751021)) (q (w 0x117a495c92b0719 0xefc311445f8716 0x2abe55789809563 0x27ce44989f30719) (w 0x143c559c7090b69 0x2ade27584c4956b 0x18d2530c3d114c1 0xe1436f4ab98bc2))) (q (q (w 0x21a61a788689577 0x196255ec38909fd 0x1cba55fc2970536 0x17ac0fb46978d2e) (w 0x293e52785e48e5f 0xb5616a846d0d2d 0x113434bc5e90ba9 0x18dc16a86309583)) (q (w 0x116c0ae84c685ab 0x2b1620b88f29587 0x2a82563c4590929 0x3544294aa18aa2) (w 0x2b2e1fa891e9593 0x19142ed83190985 0x189a18cc5ed08a2 0xadc2eb45db9556)))) (q (q (q (w 0x16c438485109557 0x2b3e2a88a40959b 0xe8424c80d7137d 0x126410f8a1495a3) (w 0xb8c0fb4ad38a72 0x2b5e181862a95ab 0xe6c5314ad98ab2 0x2b6e1fe838c94c7)) (q (w 0x16da56ec4590589 0x67256fc5110e12 0xf740074ae18292 0x2b9643b831095c7) (w 0x1154573c3990925 0x2bae2fa862695d3 0x1912576c4790719 0x168c4e74aef8bde))) (q (q (w 0xbfe17f862a95e3 0x7da579cab30a21 0x1ba57ac2ab054a 0x4ec25a43f987f2) (w 0x20b628e882c95ef 0x1ef257cc02b1449 0x11543de4afb8baa 0x110e267844295fb)) (q (w 0x2bfe41e83a11081 0x1ef2580c57f0f71 0x161c3dc4b038bb2 0x2c1e17987be960b) (w 0x29d2584c1010ed1 0x2c22585c4cf10ce 0x14243df84a10956 0x2c2628e85828943)))))))) (q (q (q (q (q (q (q (w 0x1262586c3370f81 0x15344414b0f8746 0x196c489454b8a96 0x220e1e487b28a9b) (w 0x2c461a1833f03ed 0x2c4e09e81410cad 0x18d258ac33306e1 0x2c5e199837105a6)) (q (w 0x2c66144828b0ca1 0x2c6e194885714e9 0x195248bc9170931 0xe3258ec13f0286) (w 0xdc258fc4f509e2 0x2432590c32305da 0x8a43154b2389f2 0x1de24aec3bd12ba))) (q (q (w 0x13d42798b0d961a 0x29fe28c8a7e964b 0x2c2a593c3650f19 0x1e82594c1c3051e) (w 0x2740074b2b86ca 0x2642094b2d8132 0x2cc61fe857e965f 0x1eb2599c2db0c89)) (q (w 0x70c59ac78d06be 0x36c25f4b378362 0xd4c3224b39898a 0xb0616087bc9677) (w 0x14ea59ec35f0f19 0x21d42594b3f83fa 0x102a5a1c50d1683 0x9ac3234b45914e)))) (q (q (q (w 0x14744ed4b4784ce 0x211c46b49db943e 0x17ac2eb48d7801e 0x18743184b49857e) (w 0x2d2e09a81908c3b 0x3a5a6c39b0719 0x6e43bb4b4f809e 0x2334360890e8373)) (q (w 0x224c2614b518662 0x2996532862296a7 0x7c413382050509 0x2be424c4b5586ae) (w 0x8cc3904b578926 0x945a747219226 0x2d661f98436969f 0x2a4a42bc85706e5))) (q (q (w 0x2d6e26384c508e6 0x2d762ee8a310ba9 0x17725afc4550bb9 0x2d8622a85d505ba) (w 0x1772472c25311c9 0x2d8622a8b61058a 0x2d8e14e854d14e9 0xdca5b2c3e70981)) (q (w 0x25925b3c327036e 0x25f42bc4b69873a 0xe842a0497d8b06 0x104c1dc8b5a96d7) (w 0x2dbe1ce838c96db 0x144a5b8c3a112c9 0x13fa289c9130e12 0x2dce32286430802))))) (q (q (q (q (w 0x1d525bac2330f71 0x25442d94b778526 0x18ac31385430bbe 0x2de61fd843e92a3) (w 0x9da5bdc3a10931 0xe8429f46a58d4a 0x2dfe1dd849896fb 0x89c16f83810609)) (q (w 0x154429d43818c4e 0x2e0e27888869703 0x190a5c2c5a50c8d 0xb640fb859d068a) (w 0x374313822710a6 0x2e1e2f385d70baa 0x2e262bd83f70b05 0x2e2e03f80890e9d))) (q (q (w 0x2e2c3c9807b0eb1 0x2e365a285109717 0x21163d688450f19 0x15ea5c7c4db0a19) (w 0x1c9c2d84b918b32 0xf142a187bb0f66 0x241d489648e4f 0xa444174b9387ca)) (q (w 0x2e563d685b1105f 0x1fcc3ce81350f0d 0x67c2a18727172a 0x150457c8021024e) (w 0x2e4c1ef800f074a 0xc743d08305030e 0x11dc1b1836106b6 0xe3456086dd08a2)))) (q (q (q (w 0x2e441758441124e 0x9bc2c285831712 0x214c122857b04e2 0x89c31382d903ee) (w 0x175c2ea80dd0c46 0x1c9e14887ba8043 0x8631183bf0041 0x1e425c9c3bf0c51)) (q (w 0x102a5cac7d30112 0x11cc2304b978d8a 0xb641834b99897a 0x14742a04307843a) (w 0x2e7628e853a9737 0x15ea5cfc47308b9 0x13443c54ba18b3a 0x16542df4ba3899e))) (q (q (w 0x1964388851a974b 0x2ea61e48408974f 0x12cc1c789d50df5 0x2eae26787c093ab) (w 0x2e8c3c084db0fed 0x145c49785049747 0x2ebe2f38642975b 0x16a25d8c07f0ea5)) (q (w 0x17743de4bb38802 0x262e2ef898a976b 0x2ede1c383890a09 0x1ef2461cba31185) (w 0x2ecc3224ba38586 0x26240844bb38c86 0x10a44984bb9892a 0xefc2dc84349263)))))) (q (q (q (q (q (w 0x9940fb4bbb87fa 0xa8c15081f6977b 0x222444984fe977f 0x2f0623c8a0907f6) (w 0x2f0e1f081550989 0x561db80150061 0xc621d83870879 0x16fa21dc38b086d)) (q (w 0xee429c443d8442 0x49a2afc55f178b 0x2f043234bc7806e 0x15442df4bc18c86) (w 0x17d41a086429793 0x2f362fa86409797 0xe325e7c3c9096d 0x55c2614bd18862))) (q (q (w 0x7ec0f682bc97a7 0x31c32a869b0d62 0x9e418683110032 0x1b1c41086b904ee) (w 0xc42063c23306de 0x208435c82790082 0x8cc1b780c70d8e 0x7b6119856c818f)) (q (w 0x61a5eac5590a75 0x37416241878642 0x2f6628e8b8697af 0x15925edc5570719) (w 0xefc5764bdd877e 0x10e2576c92f0a2e 0x263a5efc3890716 0x19225f0c4930776)))) (q (q (q (w 0x16a61c584ef0b52 0x152e2db854b0b69 0x192621084331715 0x12542ea80d51461) (w 0x1e8a518c701089a 0x234a5f1c38707d2 0xeec3154be58aba 0x84438a4be78926)) (q (w 0x17be2f78b3a8e2b 0x15fa5f4c8a10f79 0x2fb63dc8beb8456 0x2244a084190f5d) (w 0x8cc58044198f42 0x1cb435682790456 0x10641f983fd0b6e 0xa9421f4bef8f42))) (q (q (w 0x11e42fb851703ee 0x16f43dd8bef071a 0xd741bf8287077e 0xd6c3d5835f0f1a) (w 0x18ac11185430c4e 0x6143bc443f86f6 0x2fbe09881330bef 0x16dc39686890322)) (q (w 0x1d4c15a81b104d2 0x2fc63dd82871282 0x13245f9ca910b6d 0x1de4275818297eb) (w 0x20e409881330f66 0x2fd45f84bf78322 0x1eec14381f7054a 0x11ac36d4bf18db2))))) (q (q (q (q (w 0x6c58983f1076e 0x2a405585110a1e 0x218c13d895f0322 0x1cac35686890cde) (w 0x25043a985b70e5a 0x1eec1438bf10556 0x17da5f8c7a10db2 0x17409881330992)) (q (w 0x218c05481910a1e 0x1ef202ec66d0d0e 0x16143dc88a10c02 0x9e42da822b0466) (w 0x1d4c02e86ab0e56 0x2fc440787a11282 0x2bd436c87bb050e 0x1b6627185168bef))) (q (q (w 0x20e409987b30ef2 0x16145f4472b8322 0x18dc55c8841101f 0x138c3e087790662) (w 0x228626487bf09c2 0x1ef41e28b091081 0x1ecc0a28601096e 0x145c3df84c91142)) (q (w 0x9e411582330f72 0x1a14455873f0d52 0x17dc3da872b0d02 0x1eac1bb837f050e) (w 0x10fc3df87a106b6 0xd741af878d1282 0xfcc59845f795ea 0xe344a588409143)))) (q (q (q (w 0x7e428b84f509e2 0x4b255cc6ab04f6 0x5140ca83c101da 0x13d427887b3071a) (w 0x2ae4343851709c6 0x68c3da87690ef2 0xa1c2fb81b10352 0xd6c3d5837b06fe)) (q (w 0x1e344a0843f0f42 0x2bd43a9835d06be 0x2dc00f80388bef 0x11ec55cc12f0252) (w 0x2cc61fd8bb70a0a 0x2fc647189310569 0x1bf452389450f61 0x1da435f81a10d0e))) (q (q (w 0x1ecc5988133061e 0x13743bc82b70662 0x13bc27882e90f82 0xd745f8847908f6) (w 0xd6c3d5837706f6 0x1e342fb81f503e6 0xba6264837f06be 0x2504158854b0f75)) (q (w 0x1c1c34488bf17ee 0xa1c0d688ed0e1a 0x152c55c87688a97 0x13241c4846508f6) (w 0x152e071812e88cb 0x3b4079884f0f61 0x291e04487ae928b 0x25144af8193083e))))))) (q (q (q (q (q (q (w 0x6b4476870d0d12 0x141c1e0854b0ed2 0xdec3e08465071a 0x1eac1ae87a106ee) (w 0xb1c0f987bf06b6 0xdfc1af878d0bee 0x10fc17487b50992 0x13b43bc446587f6)) (q (w 0x23b60a281330f66 0x3b44a2812d0ed1 0x152c3bc49458782 0x28ec0d681a70ed2) (w 0x2ad24afc3c1128a 0x16ec3bc87bb034e 0x257c5e08a090b0a 0xdec143846511da))) (q (q (w 0x17dc1ad87ab06ee 0x13241bf835f0f1a 0x2102174c2e90f6a 0x11962c187bd0a3a) (w 0x2fb2476c51d0f71 0x102c2c28233078a 0x1aa437485b504f2 0x17e41c6495f917e)) (q (w 0x7d446383fd0c8a 0x1ef44768a408bf3 0x1f0430088410e42 0x6544a285f90c8e) (w 0x2f745f7895f0d0a 0xa1c15880b50f76 0xd6c3d5837706f6 0x17dc0f9843f0f7e)))) (q (q (q (w 0x1e8404482e906fe 0xdee1af878d06ba 0x1e340d885170f69 0xdfc4a2c35f11db) (w 0x20743de495f85d2 0xe3c3008841156b 0x1ba55cc7bf1166 0x2fbc3d983ff145a)) (q (w 0x1d4c55c8131028a 0x17439587b480df 0x8cc13c86ab0d0e 0x16f44af806f0f72) (w 0x2241bd8753056a 0xd743d08377050e 0x7cc21f835b0f56 0xd7c3c685f703ea))) (q (q (w 0x14fa037c2e906fe 0x9ec0fc884115fe 0x16f43da805d0d56 0x1d4c15a895f0842) (w 0xd743d08377050e 0x7cc21f835b0f56 0xd7c3c685f703ea 0x17603787af06fe)) (q (w 0x2bfc15ac82d0f79 0x1c843dc86011082 0x1eec2fc86470f82 0xa1c02e82b1083e) (w 0x1eac1ae87a106ee 0x17dc21f87bf06b6 0x17603787af05d2 0x2bfc5bd8a150a7d))))) (q (q (q (q (w 0xac45ee8841107a 0x1bc3d7805d1282 0x1e3421f85f703e6 0x145a02ec35d06be) (w 0x21fa037c62708f2 0x5fa158c3270376 0x152c09382df0336 0xd5c32342e981c6)) (q (w 0x2e621bbc40500d2 0x1341fc437b81b6 0xfe61ae87a086ff 0x2f9200ac20f0029) (w 0x714174441f83e2 0xba62728318838b 0x28a035c06b06ed 0x43a050c0a10012))) (q (q (w 0x282a051c10b0016 0xcc42e5410b89f2 0xc5e2748316821f 0x175a035c40300d5) (w 0x280218cc7010bfe 0x14744cb4377804a 0x218c286443f903a 0x172e1e4873489cb)) (q (w 0x243a2fbc3f307c9 0x17722ffc7050e7e 0x28cc2b2472b8882 0x164125482d8a76) (w 0x153a125c57b0af2 0x2e242d647178e2e 0xf7c326487f8af6 0x21f431a495f8012)))) (q (q (q (w 0xea500c9ff132f 0x1c742b8403b8786 0x1b5e36b80aa8787 0x17522fec4750bf9) (w 0x11544c4471d88aa 0x17fe2ff850e9417 0x131255cc0f10cad 0xf844d64b3182ae)) (q (w 0x26864d086269733 0x23be48788ef1225 0x1d3a5f2c3bf0c55 0x262c31a4bed8526) (w 0x2b44007498b896a 0x2fbe182862695a3 0x16fa4a9c9530c89 0x2f0231dc6250c76))) (q (q (w 0x189c2f9838d0b42 0x1e025f8c62b0ab6 0x64441c8bf58266 0x2fe64348bf097ef) (w 0xc3c11981330f09 0x2fdc34086bb061a 0x1f8c1e487ee97f7 0x2fd60a28bf497fb)) (q (w 0x2fe4156855d0c75 0x18ee57882ad97e2 0x251a578c8890a2d 0x273c15649478792) (w 0x247e48f898897e3 0xab42df86211539 0x18ec5f8834f054e 0xab65ba87aa854f)))))) (q (q (q (q (q (w 0x188609d81450eed 0x1ec231dc1350ef5 0x1e3454ec76901e6 0x6a40d6875c96eb) (w 0x9e441a883897e3 0x9e4375840a97f3 0x2fe603d8bf897ff 0x20a2600c3b91115)) (q (w 0x1252601c50f0112 0xafc51148f591ea 0x2e861228ba0980b 0x16b2603c29106e5) (w 0x8442a74405880a 0x156417f42118a56 0x302604488bc85ff 0x302e147807b1175))) (q (q (w 0xaf42f286b30e61 0x2bb431545e5859e 0x1d443ee46b38c4e 0x210c3dc47318f52) (w 0x212e4bf884a8f53 0x28024bfc2210565 0x1252500c33709a6 0xe4c2064aed81aa)) (q (w 0x2b9657284b68727 0x514606c07b0321 0x2fe61198bf8981f 0x1b6a399c3330e65) (w 0x2aaa608c4d909aa 0xf842c14aab8bbe 0x305625385109827 0x17862f085e3174d)))) (q (q (q (w 0x1c5a2f1c2011335 0x640fd42198432 0x142a4cdc27704f2 0x15341b9461d8c3a) (w 0x305e031817e974f 0x266a4f2c15713c9 0x164a4cdc6510d1e 0x133c287459387de)) (q (w 0x195c37083969833 0x1d1430d84e48dc3 0x28aa272c635113a 0x139627286150c26) (w 0x1d2418889f10ae1 0x50432549f18d72 0x28ae2a886248283 0x14745eac1fd17a9))) (q (q (w 0x30761e8857e9837 0x13c44984c1f8b2e 0xa742db4c218a2e 0x1774380845c9847) (w 0x18dc2b484b6984b 0x11042ef89ca984f 0x30a639b88e29397 0x262e39f88ab1315)) (q (w 0x30ae2f582f90c4d 0xc3c616c7fd0d7d 0x30be198813309b6 0x30c60a284cf1475) (w 0x2bda619c6f912c5 0x179c3224c3589a2 0x2de63d18b78986f 0x5020f6c58503d9))))) (q (q (q (q (w 0x17cc5624141827a 0x21404086549873 0x30ee2f686448103 0x9e261ec3010c4d) (w 0x5144c54835906a 0x1545b64c3f899e 0x30fa620c58311f2 0x268a61fc14502ca)) (q (w 0x1bd42564c438792 0x9ac2bf44ad870a 0xa445d3425f84be 0x10ac5e8426b8652) (w 0xc36119830c8deb 0x2e9e17182df0c85 0x20e20a0c01b0281 0xf244824bd18112))) (q (q (w 0x31162178888920b 0x622623c1e10a2d 0xe3c29f4c4980ce 0x313642387bc9897) (w 0x313e0fb855d0f75 0x25c4286848b104d 0x120c24389d0904f 0x133c31a4827904e)) (q (w 0x314e03d885898a3 0x1ef22cfc59f0afd 0x174c0104c558c12 0x99c5e44c578ba2) (w 0x9142cf4c5984de 0x316e1e487b88b3f 0xa3c6294c5d8966 0x1edc2a887ba98a7)))) (q (q (q (w 0x318622289fe98bf 0x1ef2631c5590a7d 0x21458e4c65857e 0x31a630587b698cf) (w 0x1da2523ca470f19 0x7e46254b07960e 0x31ae04481929897 0xbec31340f381e6)) (q (w 0x166c60e4c6d8bea 0x179c11381f6983b 0x2a8e551857898df 0x31c607c864f0ce5) (w 0x31ce147807f11d1 0x16d263ac73b0d09 0xf842bf4c778522 0x2a465488c7698f3))) (q (q (w 0x31ee3b184cf0eb5 0x2d2a1d5c3ab092d 0x51441344978d12 0x1d4c59487c0904f) (w 0x1f8409d877e9653 0x31fe2a8862a98fb 0x85e32582170ca1 0x3a640c0670309)) (q (w 0x2c0b34c8381c2 0xc8413941678012 0x321e0a287aa990b 0x189a034c0690301) (w 0xd546404c898be6 0xe342ad862a9917 0x38c1a98182991b 0x16741aa8bae991f))))))))) (q (q (q (q (q (q (q (q (w 0x51a649c1f71923 0x1e06480070cea 0x32625b83cb0969 0x51e17d85eb0c4d) (w 0xf2e3f285870fcd 0x4ba25bc1bb0ef1 0x31a43d8467581ca 0xc0c2ac8624992b)) (q (w 0x325e07281288c4b 0x17542eb80dd10a5 0xe342cd8aa281bb 0x326e0d3877c9933) (w 0x258a189c2330625 0xf0c4d1496389a2 0x21f431843c38466 0x327e30387b6993b))) (q (q (w 0x125c37f4ca18f7a 0x258e4b181a7092f 0x328e1e481351389 0x303e3c98c0f0eb1) (w 0x3296268886b1695 0x329e0d381b10e99 0x1e72654c2031059 0x8cc4004bed97da)) (q (w 0x125c3694cab8f9a 0x329c0dc874e892f 0x2dde5bb87cc8373 0x1e0a653c1a712d5) (w 0x7043ee47838346 0x6b43b54cad8eea 0x7043b34caf8366 0x19bc08a4cb18366)))) (q (q (q (w 0x99450f41158d12 0x2245a54cb39612 0x1d9a65ac78b0fd6 0x1d2a65bc1b1037e) (w 0x32de65b874f035a 0x32e63f583cb0c6d 0x5fc0c2847b01d1 0x76415283829977)) (q (w 0x9c41f28580854b 0xa92131c26300da 0xfec27e42a5869a 0x1d6c0a287548b03) (w 0x32f60c9818f00f6 0x1f8265fcb510efd 0x2e32607c7c5181e 0x8cc4014b8d8112))) (q (q (w 0xf7c5534cc18fa2 0xcec0ec8382954f 0x330e124858283b3 0x10321a7c34f1559) (w 0x1ab4452827b0a62 0x16dc556c72d0e46 0x20543c04cc58526 0x214413c4cc792d6)) (q (w 0x332648787f290a3 0x101201dc2290075 0x9d4398422984e2 0x1ca62778728880b) (w 0x314a398c1d31841 0x6bc6054c21835e 0x314e0d18ca29817 0x452617c1a7185d))))) (q (q (q (q (w 0x34c5a741158352 0x1ca62f68728969f 0x3292425c3291095 0xe2421d4ca3834e) (w 0x32962c387f88877 0x8cc65582930ebd 0x332e09d878a8ebf 0x2d2a666c4f10a2d)) (q (w 0x1e2c03d8ccf8346 0x33463cf87630fee 0x334e3ce81a10f0d 0x1e5a66ac68917ed) (w 0x6e60dc875d0f06 0x277a3c1ccd30ee9 0x21cc4ff49df871e 0xc3c4d98af699a7))) (q (q (w 0x1c824d9c6b910e6 0x115425f47218526 0x3366099830e99af 0x4cc4594cdb8662) (w 0x28a6514838c99bb 0x337e24c892f16dd 0x7ea670c6dd134d 0x1a3442486990006)) (q (w 0x96416580038416 0x210c189831104fa 0x1aec354820b8466 0x9660a286810d0a) (w 0xc4a165c8890c8d 0x21d45e74ce3856e 0x339609d84d10a1e 0x339e3108bf50f29)))) (q (q (q (w 0x966044825917a1 0x32be6578cb10f21 0x17620dfc1bf0ead 0x74c60b4cb188f2) (w 0x1a96352837299d3 0x1c3430c86cf1065 0x2b7e148851115be 0x185c30d882f0b6d)) (q (w 0x6fc3b5482f8522 0x326e64d8790837f 0x1762609c2471825 0x74c0bf4ceb889a) (w 0x6ec0d9877699db 0x6cc3c94c9b9936 0x13b42614cef8fa6 0x1f640d9879899e3))) (q (q (w 0x1b163628ba88f33 0xd5a3ecc2dd1665 0x36c2ee4b3385be 0x7043a54cf381b2) (w 0x1b7427e4cf58386 0x254c1ab864499ef 0x33ae2f68cea92a7 0x125267cc5e9124d)) (q (w 0x33f64438cfb889a 0x10e267fc3d7097d 0x57c2624d019272 0xa444464d0387ae) (w 0x33fc4aa488d9066 0x1dfc66d87c499ff 0xf8425f4d058f26 0x11344df4d0792aa)))))) (q (q (q (q (q (w 0x340698b649a13 0x271e4e3895496cb 0x221a47ac8f50985 0x105621084150e52) (w 0x1b744d38acb13b1 0x1d4c5b187aa9a17 0x34363dd87c10f72 0x2552390c07f0e41)) (q (w 0x1d32687c38b08a2 0x2b1a688c1b5037a 0xa744774d13820a 0x28b60ad8a2c9a2b) (w 0x1eea68bc337121d 0x2dbc4454d19921e 0xbac2ef889c9a37 0x295a44ec62b0c46))) (q (q (w 0x23343d54a578746 0x1eea68ec7b90ef2 0x1f42611c7531846 0x1dec3e587cd1a2e) (w 0x14ec10d841e9a3f 0x145a29dcacf0aa2 0x11344c741cd839a 0x145a691c7371a43)) (q (w 0xd945b84d25963e 0x34a61f484129a4f 0x3452695c9190a2d 0x196c1b74d15866e) (w 0x1eec1ca87aa9a5b 0xff42bc43958f82 0x1f2c3628bce9a5f 0x1fda362c7c70f8a)))) (q (q (q (w 0x34c640187eb179e 0xf8a665cccb0fed 0x20843d443e387ea 0x1eac45c836d0d8e) (w 0x1ea666487f086db 0xdb468881b70ec9 0x1ea21b6cb07051e 0x1cfc4558d31096a)) (q (w 0x1bc410986529993 0x112453a8b1704a2 0x9461b8863508d2 0x112601480250931) (w 0x1f7c2e5c5870b95 0x1df43ea87db0fa6 0x172c3ce46538fba 0x1e543c9879b0eee))) (q (q (w 0xc3c06582508de3 0x1d4a128c3111992 0x1d32664c7af00fa 0x1dba3a6c1af034a) (w 0x1e0c3b9876d0b96 0x1b122e5c6f10342 0x1e3c3e3877b026a 0x1dbe0a284b48d8b)) (q (w 0x238a3b9c8150df2 0x10ec2c0478389e2 0x1ab45d888429a23 0x1ecc1e484b30dfe) (w 0x2fc43cb4bb18f72 0x1f8a5f8ccb70ee2 0x6cc3ed4cb799de 0x70c3ac4cef8ff2))))) (q (q (q (q (w 0x2122698c7e30fa6 0xa5c1648d338186 0xdc440a830f0426 0x1b3c344865f14ea) (w 0x5141948cb90e8e 0x1e4c3f387e10fa6 0x268c43e890e9a6b 0x1fe45fe87970652)) (q (w 0x34de3eb87fb0fde 0x346269cc873179d 0x34665e788730e7a 0x2b9269dcb1f0ca5) (w 0x1e4269ec3c90c42 0x34fe3be876b0342 0x1bc43b2c1ab0ec9 0xcc45724d418b96))) (q (q (w 0x35161e48d438276 0x110e22185130fb9 0x84c234858d149d 0x2c5c5398c510c6e) (w 0x161c18544698652 0x110c23487dd121e 0x1b3c5e783c90966 0x1c0c3a488730e1a)) (q (w 0x110e28687050e7e 0x11a63ea83290f51 0x144e2348a050e89 0x1ea63f58cb71a69) (w 0x1e72502cc4b04f5 0x2f3a621c7f31886 0x1d2443983c90616 0x347c43e86d28617)))) (q (q (q (w 0x312e3e887cb0ef6 0x147420086dd0a09 0x350c3bc4cb7946a 0x1e843dc83c90466) (w 0x1d6a69ac4c906ca 0x34d43d94d478866 0x22e45724d358f5e 0x1f7c6658cc10792)) (q (w 0x132469a88030fee 0xc241b287a10f5e 0x2eb245cc35f0f06 0x32dc4c784730a2a) (w 0x22e43c18bb71983 0x6944e1895a9173 0x1bfc3c687790d12 0x34d63dc8621179e))) (q (q (w 0x1eba69ec2331a79 0x1eb445c84c91a6a 0x233443c8bf69a6b 0x1eca466cbf50112) (w 0x14b40014bf79a6a 0x224421840f04fa 0x24043bb83130ae2 0xcbc356865f0dd2)) (q (w 0x1bfc37d8d43065a 0xf245e782331a7a 0xe2e087b90c42 0x1eba189cd2311c5) (w 0xd743d084c90006 0x351a001c8b917ee 0x1fc43c088cd0346 0xd743d080030f2a))))))) (q (q (q (q (q (q (w 0xe45c87af17ee 0x6944e184330ec5 0x1bfc344878b0f3e 0x14b62648803179e) (w 0xd743d0843319a1 0x1bfc344852d0fbe 0x200c3fb8ccb179e 0x22e426487af0006)) (q (w 0x262a001cbb71982 0x1e0c001416582ca 0xe1c1c484fc8007 0x14040e38d108a5b) (w 0x24a425947638006 0xf24119830d0ae2 0x15c63a488730d72 0x66c16282db182d))) (q (q (w 0x11e424a85d9001e 0x13f448f847308f6 0x344c296850107f6 0x1d8c18480031a22) (w 0x22e603f89a88ec7 0x33d43b881bd0eb9 0x233623985808ee3 0x125429980fd16b9)) (q (w 0x1be45e749298926 0xc3c32e86be9353 0x17643c682b7028a 0xfec27e847308f2) (w 0x16025fbc3290992 0x2fda60bc51f0dba 0x1e325fbc0030ec6 0x100467b47638ec6)))) (q (q (q (w 0x592660ca350a3a 0x59636386c90d72 0x1d8c665c1b30f69 0x270a5fbc00317ee) (w 0x2fdc3d64cd190d6 0xbac4d04bf78f66 0x332e665878c9343 0x1602670c51919c1)) (q (w 0x197c1054cf58e6e 0x2f3c04486ff0d5a 0x5141ae87b90f42 0x170426485250f5e) (w 0x33d460b420b9082 0x2fdc00187630416 0x1d8e239898e8417 0x330429683fb09fa))) (q (q (w 0xe001820b17ef 0x82e00580d50755 0x1eca1d5c4731251 0x214a001c7c10006) (w 0x11e42ec86270416 0xca465c420b88e6 0x13d45b749298fa6 0x1de460bc49309e2)) (q (w 0x161c4e687350882 0x1eec19487b90792 0xc3d784c90f5a 0xc3c55586349973) (w 0x1ecc65c88409557 0x22941c78ba89973 0x243c220873d0926 0x1eec3dc8cf7939a))))) (q (q (q (q (w 0x1ebc19484c91a47 0x185c4f54d358f5a 0x1fc42898743117e 0x1fbc3f984690fea) (w 0xc2648cb91a6a 0x240448283f888d3 0x28a422084b30df6 0x1cd43bc84f109ea)) (q (w 0x1eec2c387af0792 0xc26487b91082 0x187438b446988d2 0x16c448983b5042a) (w 0x1c0c391873d0a16 0xcbc29285870616 0x21043dd87b9065a 0x2412289cd230f6a))) (q (q (w 0x144c3d749059202 0x1ecc00184c908d2 0x11041e2866088d3 0x32e619487ac8a27) (w 0x348e2348cb71081 0x28a44ed85850a25 0x13d442084c9146a 0xc2348d2309e2)) (q (w 0x84c69945139972 0x348e5398a75102a 0x2102699c7050a1d 0x11a42898d359982) (w 0x337c0f88a148a27 0x16b46858a3306ba 0x13d42788a350a3a 0xc4208cb703ba)))) (q (q (q (w 0x11a469a851308d2 0x2f6c31144698f66 0x249a289c4f109ea 0x177c5584a159562) (w 0x34d62208a3899bf 0x1f926a1c5cd13b1 0x351265fc7e7197e 0xc2440087871956)) (q (w 0xbac0cf86b29957 0x32ac148836f14ea 0x1ace1948165197e 0x351648785710e79) (w 0x4ec63e87850f0e 0x32dc69d83290d66 0x14f2359c4c9176e 0x28a42ab839d0b9a))) (q (q (w 0x13c427a8513163e 0xd943d086b30a7b 0x348a359c4690006 0x341418882cd04aa) (w 0x19f432f817102e6 0x1dfc3a381a50d12 0x188437883091252 0xeac5d642558652)) (q (w 0xbac539819f1a82 0xb3618486270c46 0x1cf44398bcf0f71 0x95416685df0c6a) (w 0x188469d832902ca 0x17042648bb7196e 0x95635984690006 0x155c1ce85cd0a71)))))) (q (q (q (q (q (w 0x13d42898b1f1452 0x11a412a82cd89e2 0x18d4460874284ab 0x189c31585df0a86) (w 0xeae148836f05d6 0xa4442582eb12a1 0x144e1e587e70fa6 0x214c24c85330bad)) (q (w 0xbac5398cad0202 0x18d42ef86270c46 0x20042b886c70e7a 0xd943d08d130ff6) (w 0x27f431a45718612 0x1b24365873f117e 0x1e842b882910756 0x35143ed43ab86ca))) (q (q (w 0x1e8428983ab0fba 0xed438b43ab86ca 0x142c2d8828d0a27 0xc2c38187231226) (w 0x1f743ed87d70b0e 0xca4196832f0fa6 0x183c1b287a10756 0x197c128428d8a4a)) (q (w 0x2174287870d0e0a 0x84c52742518a1e 0x219c5398a75162e 0x18d42c6844308da) (w 0x1ff43a243ab8c6e 0x144a1d5c3ab0887 0x244c28589eb042a 0x161c18587030e46)))) (q (q (q (w 0x1f4c3ee87db0fae 0x856194832d065e 0x17043ce81b30755 0x942185ccf70fba) (w 0x1e6c0a281b302ca 0x29fa0b2c5c10fb6 0x2ea42b589eb071e 0x1d0c4528749117e)) (q (w 0xf2448785870e7a 0x1ea4185816484a3 0x330410a828d1a6e 0x1324240852504aa) (w 0x11a430780030b82 0x1cf44398c5c82cb 0x110450a85df0c6a 0xc264851f16ba))) (q (q (w 0xc242348d130f5e 0x2b2c6a1421582ca 0xc5db898f124e 0x95610a846902ca) (w 0x21cc25983c51a85 0x18d4249873d0882 0x2854146c5df0772 0x132410a8255163e)) (q (w 0x32e40b284690006 0x177c4cb876e842b 0x1bc44c789270882 0x1caa12ac4c9176e) (w 0x21cc187876f056e 0x1d1c39e81450cbe 0x2aaa185c9290f26 0x1bfc439865f0e7a))))) (q (q (q (q (w 0x1e746218145065b 0x2f9c56485dc865f 0x273419743ab892a 0x514196876e865f) (w 0xeac220832f0f36 0x147c12a8b1f0616 0x59400183090992 0x249a12ac21508d2)) (q (w 0x2edc310898f1396 0xa34558430b8992 0x9541858b1f0992 0x85423481650006) (w 0x161c64e8bce842b 0x85665c821484ab 0x12cc1e489d90f71 0x173431a873d10e6))) (q (q (w 0x249c22084c90bbe 0x13f41fa84690006 0x14b43d7898f08e6 0x59665c8165042a) (w 0x856487887d179d 0x25d2146c35f02c9 0x172c5d68bfb08e6 0x1bc43138c3d06fa)) (q (w 0x3352196c35d0f42 0x18d45d68747033e 0x1e1419685df08f2 0x1e8465f8d3d0112) (w 0x1bc431084c906ba 0x161c48286fa865b 0xcc46558785179e 0x32dc310832d197e)))) (q (q (q (w 0x1e8414680030992 0x14f40b2846906ba 0xcb6234816506ba 0x1752197c6bb187d) (w 0x175a236c6230a66 0x1bfc28c865f19c6 0x5141e48bcf0786 0xf0e3d7878d0f72)) (q (w 0x1ee40a282550f75 0x177c3d785138f1a 0x13241ae87a10786 0x594001832d1982) (w 0xbe456e432d851a 0x14f631385d50bae 0x1dfc3c382550f09 0x1324310830b0662))) (q (q (w 0xd7404487a084ab 0x1bfc34481950f5e 0x3b43c6876f028a 0x2c7c1d5884f0882) (w 0x147c29e85df04aa 0x11a40b283090992 0x656001832d051a 0xa3418583310ef1)) (q (w 0x9560018469065a 0x273c131834d1975 0x1734084800902ce 0x213c180849308b2) (w 0x77458f8be50772 0x65450a85eb04aa 0x11a40b280030612 0x1dba0b2c32d051a)))))))) (q (q (q (q (q (q (q (w 0x144c3c983cb193a 0x263c22085cd0af2 0x10041fa89270bbe 0x594296820b071a) (w 0xc24264828d065a 0x124a001c4690006 0x11cc23c816588da 0x1f0400187b282cf)) (q (w 0x6cc4c889a28007 0x82e0d28764832b 0x1e6a12acca50ff5 0xf2437b42639406) (w 0xbcc11988f0851b 0x1db43f28327036a 0x1f4c3f48c7d0efe 0xcb645480028617))) (q (q (w 0x2ec2185c30b1655 0xc2c595834d880a 0x24c41dc84930882 0xeae1dc8a1a8617) (w 0x13bc264832d0616 0xc2e00184f71112 0xf2e3f087730f25 0x1ecc3dc89470f19)) (q (w 0x110424c80ed0796 0xf2e4208a29073a 0x1f4c3c981af0eb1 0x9c4136864288d3) (w 0xa0c2e6805b00e2 0x252c29c8af90502 0x210442783b9077e 0x1104234834d0f42)))) (q (q (q (w 0x10bc1e583b90926 0x13241858163065a 0x222427784f307c6 0x58e001830909ee) (w 0x1eb2136c39f106d 0x1ed2141c7b5096e 0x1ebc3bc87b919ca 0xa0e0b182830f66)) (q (w 0xf242878a0f0e05 0x1262185c7b90f6a 0x142c204838f0942 0x283c37d87030dd2) (w 0x1ee43da83c90966 0x13e451484410992 0x58c3d987af09f6 0xa0e42080030506))) (q (q (w 0x1ed2196c32711c1 0x3542ee434d9936 0x6521e5c49516ba 0x1e343d687b90792) (w 0xa0c3d787b50992 0x10c4504416382c6 0x58e0b187b28507 0x11a6514851f0795)) (q (w 0x1e32131c76f04c5 0x3f409344b792de 0x18c007450b81c2 0x14e65b4838c8a27) (w 0x29542008a2106ca 0x1dca2b5ca350a3a 0xe74220849901da 0x21022b8c78d1452))))) (q (q (q (q (w 0x16360b180030ad6 0x100451085710719 0xc2648a350a3a 0x15c60b1858d1082) (w 0x1ed22c6c5951431 0x288427f45cb89ee 0x197e51a851d0802 0x2af22b8c5710f65)) (q (w 0xfec27f467d870e 0x263c378c4730d67 0xbbe17786508e2f 0x22241df83b91039) (w 0x58c00188410cbe 0x172e00185cb0e57 0xc1c0fb80370a95 0x2114657881d043e))) (q (q (w 0x15042ce86390bae 0x28d428e856b073a 0xdba183c509033e 0xc1c420436f8522) (w 0x15c42e5872b1412 0x22220b1c1630006 0xc1e2f38623077e 0xc1c2f386f102c9)) (q (w 0x214a2a5c00302c6 0x263c2b5c5d708b2 0x179c44d854b0a3e 0xc0b183070cfa) (w 0x15ac5f0454b8612 0x152c50485570a3e 0x179c311889b0612 0xd5a2a5c00302c6)))) (q (q (q (w 0x2dcc56582df118a 0x179c18483070cfa 0x1fea2b5c4731136 0x1eea2b8c7d713f6) (w 0x15c62b885cb97e6 0x15c43b881bf0fad 0x52c0bf8063080a 0xc14007835305c2)) (q (w 0x286c08387a1032e 0x6fe22c82eb06ca 0x1ecc07687730f19 0x32bc17d8c928ae3) (w 0x2dfc0df85710f6a 0x13dc504855b0776 0x2f645f084410ad6 0x89c44d84c90a96))) (q (q (w 0x58c2f386230a86 0x32bc3da41638006 0x13241e187b2837f 0x58c1af835d0f42) (w 0xf0e1af81628777 0xc2c3bc81a70f19 0x22243d987b50f5e 0x152e1e180030992)) (q (w 0xd743d080890815 0x1ebc2b5c78d0792 0x12d437d86e90f72 0x11a422087b30c42) (w 0xf0c2a583870612 0xeec2f681630992 0x15ac3dc43c38006 0x1ecc13186fb0dd2)))))) (q (q (q (q (q (w 0x11a4220835f0f5e 0x17b418481630992 0xeec00183c309f6 0xe745698a3284c7) (w 0x21041e1c51d0777 0x98c1ae888908d3 0x21022a5c00302c6 0xc131854b0cbe)) (q (w 0x28f451c838c8a97 0x11a41c6456b8b2a 0xd742a584fb09f2 0x98e131800302c6) (w 0x14cc1c684730925 0x2ebc28f84010aae 0xbe40fb8869069e 0x226c31182270a7a))) (q (q (w 0xc240b182630bce 0x2c1c1ba40038006 0x98e09d89b282c7 0x141217cc1350ef1) (w 0x1fc1b6446987f6 0x1e843e287c30eaa 0xdb6084836506c6 0x1c413882690b7d)) (q (w 0xc7418d80a100b6 0xdb450386c506c2 0x3541c785330866 0x1254249898f137a) (w 0x11e436e891f0bb2 0x1324234838b08e6 0x14041f18bb70006 0x1de40da876680e3)))) (q (q (q (w 0xa32050cd3f0416 0x11043a489a70a32 0xcdc68f89cd0e7a 0x1f443bd87c30f9a) (w 0x32d2105c7c50f96 0x1e2c401879f1866 0x34643dc42698fd6 0x1e3417c87af0f82)) (q (w 0x13243d68b2504e3 0x82c28283630a02 0x82e26480710006 0x1eb43bc81a50f19) (w 0xa3446c8d1685f3 0x1f443bd87c30f9a 0x9c21b6c7c50f96 0x13241b187ad161a))) (q (q (w 0x82c36e851906da 0x1c600184c900e2 0x1eaa105c3fb14d5 0x32dc10542718006) (w 0x1ecc5db80710417 0xdb61ad827080e3 0x27fc3c9407180e2 0x27fc3cd44698efe)) (q (w 0x12cc23483c90f0a 0x14045db831288d3 0x312c3c7431380e2 0xd841b287c50f86) (w 0x1f3468a87548a7b 0x1f2c3e8877b0f86 0x1eea2a5c1cf06c6 0x5922b8c337180e))))) (q (q (q (q (w 0x11a431a84410bbe 0x1b1c36488730e7e 0x15c63bc83370ae2 0x1f6c3c88b95092d) (w 0x9a43d785710efa 0x132429e87a10a96 0x1c40cf83130006 0x21b460344978a02)) (q (w 0xcdc68b87a10ae3 0x1f543f887f306c2 0x1b163fb87c70f02 0xc4c00184c9092e) (w 0x2c143dd4497833e 0x21cc39e87c10c62 0x1e842a5826908d2 0x249c2ef819f0a7a))) (q (q (w 0x1e82134c98f0882 0x9a4362446986c2 0xc264819f092e 0xc4c2808071176e) (w 0x59e0b38cf884d3 0x1dec3c78c530ea9 0x125e1ad87c50f96 0x19bc0c8816b0151)) (q (w 0x16d4477872d0d12 0x1e543ad85870526 0x1fdc3c087f10fe6 0xd743d08b8b092e) (w 0x9a40e881e5033e 0xc4c0b38505175a 0x1c45db80030992 0x1c65db820b0a02)))) (q (q (q (w 0x1d543e483c91171 0x59e3e287cb0f42 0x71c3d9836506c6 0x1e0c0cf80030992) (w 0x2bb45dc416b80e2 0xc1b087aa83a3 0x9a60818a368417 0xc4e03887831a21)) (q (w 0xe3424bc4731961 0x11cc0e8450187f6 0x74c28083fb071a 0x1c43c1852d0626) (w 0x1e4003416b82d6 0x102c2598bcf0082 0x143c38188a510e6 0x1e3cd874f0792))) (q (q (w 0x1c3a98c5b1355 0x59a003c7b50f5e 0x1a020c4c90f06 0x1043c1816906c6) (w 0x82c03880030992 0x1064d48190800f 0x1da42558b450a19 0x144c0bf40798112)) (q (w 0xe3448f847b0afa 0xc8403c852d07f6 0x10409883c909ca 0x13243d080890f72) (w 0x126422089d480f3 0x1e43df4167892a 0xd8c3da87af0f1a 0x9c43c1816b000e))))))) (q (q (q (q (q (q (w 0x1f043d680710416 0x1ecc038878319ea 0x1e63c187b4800f 0x12da0b4c1b30f19) (w 0xc3d5807906c6 0x1602003c071000e 0x147c36e80710f06 0x1782003c36d000e)) (q (w 0x1cf41468631126a 0x1bec43988bf1202 0xf244e684b3066a 0x18744f540798b0e) (w 0x1d2443187230e7a 0xa320b5c5870e3e 0x305c3e4816b19c2 0x1f343e780790882))) (q (q (w 0x1f143e587d10f86 0xa3203cc5250992 0x1eec0b5c6fb1202 0x1f043dc83c90966) (w 0x110426485190f5e 0xeec58f4313982e 0xc2a189c31306c2 0x1ebc3da87ad02d2)) (q (w 0x1e418984c906c6 0x1e60018071000e 0x1c8c287836b1225 0x5a638f874910c6) (w 0x244c0228d390e45 0x1c443518abf0472 0x5a437b856f0a36 0x9442c383350666)))) (q (q (q (w 0x1f0c3e687c90792 0x14943e287cb0fa2 0x318a11cc36104ea 0x262442341fd83fa) (w 0x8042a042518bba 0x132411c430b874e 0xb3400380030b82 0x23ba11cc07100f2)) (q (w 0x1e84146829102d2 0x1f443e187cd0f92 0xc7a0b4c7c50f96 0x2ee4006814f049a) (w 0x5fa146c1f715b2 0x47c08e80fd10de 0x100c14681f1060a 0x18ac23c85cf09fa))) (q (q (w 0x124c299836302ca 0x5a454a84951312 0x1c416682390a32 0x1e42648003000e) (w 0x95612a87fe851b 0x1e416688cd0519 0x11e42c0428d80e2 0xd0c19f81f7044e)) (q (w 0xb3428c8169051a 0x1324001800700e2 0x14fa0b4c23900f2 0x1c8a146c3a703fe) (w 0xf241488913141e 0x1f443e187cd0f42 0x243a189c7c50f96 0x1b94207433f8ae2))))) (q (q (q (q (w 0x25942a1838f0b66 0xf24148808914ba 0x1f5c3fd879704aa 0x2fca12ac7a10ff2) (w 0x207c128436b8522 0x1f7c4f587dc84a3 0x172c3c681b319de 0x1cc20688a50e46)) (q (w 0x90c139805b050e 0xe3c438825103ee 0x29744b289930a86 0x100c200836304aa) (w 0xb3418987af1692 0x2d5c2a0405b8992 0x16e02d8009074e 0xd0c121cb491501))) (q (q (w 0x13f4264831300b6 0xb3411c81690dba 0xf8c038800300f2 0x16e1b687b3000e) (w 0x2e5a03cc1b11355 0x34d43c684b30112 0x1e841b187b90792 0x1eac58f87af06c2)) (q (w 0x5a626480710006 0x16c428785290f31 0x22fc37487031752 0x1eec37d88730b0e) (w 0x263a11cc3c90966 0x1f043dc82390882 0x13243d787b506c6 0x5a429680030f56)))) (q (q (q (w 0x1eac1ad800700b6 0x1c2001c7b30006 0xf0c68540078f06 0xc00388410a3a) (w 0x1e0018bf70416 0x9940a98343063d 0x27644d883e50b5a 0xee431184930b9a)) (q (w 0x2c7c47184f5077e 0x1c4001827109e2 0x16c62b8a3880b7 0x1c40018007163e) (w 0x2fba001c00317ee 0x11cc23c8a95044e 0x16e08e817e800f 0x31aa038c8a90005))) (q (q (w 0x1a241b1878d034a 0x110407684b30dfe 0x22241ce8a290932 0x1de43dc87ad0792) (w 0x13241b087a10f66 0xc27784f304e2 0x10bc61141698f5e 0x5a4420420b917e)) (q (w 0x8e6044846882d3 0x1de41b1878d12c6 0x1ebc3dc87b30f6a 0xe320b4c16904e2) (w 0x288427983610786 0x9c4001851d0cbe 0xeac58389fa84a3 0x2d2c105868484ab)))))) (q (q (q (q (q (w 0xa4412a878d0112 0x1eb43dd88890a8a 0x1ecc3df87790f6e 0x1c41b087a10f5e) (w 0xc0b4825104e2 0x1ddc0db874e80e3 0x24c43a683630417 0x1c43d6800309de)) (q (w 0x15141b5407184e2 0x1efc3da87b70f76 0x5a4128871684ab 0x1d4a038c0710cfa) (w 0xd843d088b90506 0x5a626484f70f6a 0x1eec3c6882f1719 0x1ee41e4816906c6))) (q (q (w 0x1ecc3d787bf0f6a 0x9c427b83610f42 0x9520b4c00300e2 0x15ac1b087a10786) (w 0x13e427d84c902d2 0x9c41a38a0909ee 0x332a0b4c00300e2 0x13dc138816906c6)) (q (w 0xd6c3d6800300e2 0x16545e0407184e2 0x9c400386b282d3 0x1e0018071060e) (w 0x1d8c128ca4b16e5 0xc03885e704e2 0x11cc12842558cfa 0x89c17d825502ca)))) (q (q (q (w 0x9c418380071136 0xd6c00180710bce 0x13dc5dd400784e2 0x13dc54d85e70c46) (w 0x1c400384fb09f2 0x82a001c00304e2 0x18043df40078e9a 0x2c7a0b2c7bd00e3)) (q (w 0x1cbc3a0420b948a 0x95609d8ae484a3 0x99621385b91361 0x18ea138c87715ed) (w 0x64a141c18f102a 0x1ec0c942cd80fa 0xc4e19b8634860f 0x10321b6c6890599))) (q (q (w 0xb8c2fe43ab93be 0x6021ddc99d18fe 0x138452143c380c6 0x82e271820a8807) (w 0x11ee25284a90db5 0x2ffa25bc2e30609 0x1442119c3c90466 0x20340c844f190ca)) (q (w 0x1406375840c89eb 0x119e23384830ddd 0x1c8c28783ef0b69 0x156c55443ef8e06) (w 0x1032241c62b0c4e 0x133428745058112 0x14b6458840a8a27 0x64229ecb7f0ac5))))) (q (q (q (q (w 0x3bc32b454b8266 0x15ae41a81928ab7 0x259c635456f80f6 0x4e00982168ae3) (w 0x11400d820d11c9 0x64413d82790182 0xb4434486ad0326 0x6c0228656842f)) (q (w 0x64413d82790182 0x224405882118d6 0x16062f9899c8afb 0x2b7a2e5c5991791) (w 0x85c1b945e1905e 0xe0a10bc6cf06ea 0x13dc28b45fd90b6 0x18c0a581808c3b))) (q (q (w 0xbcc27888328c77 0x1444453840c85e7 0x197e19b8c0689e3 0x85a33ec4bb13b1) (w 0xa4c40446a38522 0x1bae0d4876a8d8b 0x2352377c8d10825 0x1b4a0aec15d01ae)) (q (w 0x1b94205416b82d6 0x189c16f86448da7 0x1be425c46f18bea 0xfd61fa83e48df7) (w 0x1d743fc8bf90f2d 0xe040fa85a88e23 0x27b43134381860a 0x15fc13f8bc88b53)))) (q (q (q (w 0xc4213fc5230a42 0x1eb238bc25b04ae 0x76c28b471f960e 0x2bc2397c4f70e57) (w 0x1d160e78743885e 0x14fc1b28a7717c9 0x1bb23a3c3bf0772 0x72428b436d86da)) (q (w 0x2f84311474d89ee 0x19023adc99d0eab 0x238c2f987639302 0x168c54247659152) (w 0x1dbe2ae8ad68edb 0x22bc4c98a890a45 0x160447147718aba 0x1e061e4870e8eff))) (q (q (w 0x218c28784c90c8d 0xa843d288cf0d9a 0x2f243ac87e31a62 0x168c37a8c590efe) (w 0x1dc42c087d303ee 0x31fc175899d0bea 0x12d23acc581158a 0x224c3224785888a)) (q (w 0xdc432e86cc8f1f 0x109421088450f5a 0x3224562465d8642 0x2f0232ec65d05d6) (w 0x1e4e0fb841d0b46 0x10745628a091219 0x197632e87928f2b 0x197456285f3044d)))))))))) (q (q (q (q (q (w 0xa0e14187c68cbb 0x1e4e2fa82df0c4d 0x2f2a141ccc70505 0x1a242fa82831302) (w 0x2dd23ccc50f0e1a 0x1ed23cdc0ed092a 0x11cc17d879b0f32 0x1e543c786450c4e)) (q (w 0x17d43c68ac50f26 0x1084422841d0cba 0x168c320465d884a 0xb7c11384c903ee) (w 0x132461c86450c4e 0x10f431642df8cba 0x18f42d4843d8aba 0x281c64a455d8c7e))) (q (q (w 0x226c1828ac508e6 0x15740fa863f087a 0x2f0221ecca10c7a 0x10f420e8c391302) (w 0x10f461c8762887b 0x26c221ec75905be 0x1eba2aec57907e6 0x2f144cc443d887a)) (q (w 0x16a6269898a8b47 0x131a316c48b031d 0x10b4692463f87b6 0x1d66267850c8cbb) (w 0x6023b1c3c900f1 0x188a3c9c00f01c2 0x16420987958a66 0x17ac5a4824d1276)))) (q (q (q (w 0xaca126c36103ea 0x18aa3ccc1f303ea 0x311a25bc623096e 0x17cc443479b988a) (w 0x7d42fa8bb28f3f 0x1ea60eb865c8f4b 0x130a3e2c4eb13c9 0x11722e8c5d1063a)) (q (w 0x12f623984bd01b6 0x12e23e5cc230f59 0x1d7c5bb47cd8792 0x1b6a3afc27b04fa) (w 0x1eb224ec49d093e 0x2dd445d449f96c6 0xbba3eec71f0fa3 0xdcc1b882950532))) (q (q (w 0x1444335870685df 0xa4413b466b8152 0x1f8643c8cda84ef 0x31da3f2c323157d) (w 0x9842bd465b8cb6 0x91c2c147e78c8e 0x9d41b347e987be 0x13d627a83728fd7)) (q (w 0x1fc603d8c750321 0x16d23f9c3db1881 0x34c44c46d38da6 0x196e32d8c068fef) (w 0x1c323fec1d3178d 0x53c0bf4801842e 0x2026044840e9007 0xc1a40ec07b1179))))) (q (q (q (w 0x204c4e14307835e 0xa444894813853a 0x1cae58f872a903f 0x20be27983451709) (w 0x1f7a230c47508c1 0x189a41ac8050522 0x22c4404484788c2 0xf7c291484b98d6)) (q (w 0x103242ecb6b122a 0x133c3b14485890a 0xa442c387da8ec7 0x1f6e2db85b1106a) (w 0x202c09a862d13fd 0x1b1c3c6862d90e6 0x9742388a4e906b 0x5c41898b170c6e))) (q (w 0x18b433b873d02e6 0x1814304878d026a 0xcdc1b9821309a6 0x5ce41a87ad12ae) (w 0x11a2109c4cf104d 0xa1c54c8753119e 0x25d86ea 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1094496220117393614),(3,711654512695713825),(9,17229111589063160728993801),(10,1188999232510689289),(11,15090940898005362073618),(16,1121530463943221474),(24,131956429406352),(29,128103306305670),(32,264946977058585738679398121486),(37,6494024117452704669832),(45,465521373494125413362618785932),(46,1581233),(52,66498483964537087903039633),(53,76472122120488911333630093),(55,1121520016569073824),(56,2031731),(60,3579082724901046706193),(64,1823983689688825871),(80,864778000343957537),(81,117658348617879),(99,2312459644814704246859858249646127),(100,856689267197407851383156326406),(102,127242468005662085500534803),(110,1099011914909302969),(121,86441406191725022686732313),(133,9335146994218279608473),(135,4612203982417885093917),(138,130869503709918554684006414),(160,14351832623166603354135),(163,136905506594969),(168,120407060603014),(172,120407194820742),(174,70730241049204429214081162),(177,11807033183448947097632),(178,2031858),(179,64985297241889629805297678),(180,1139543212648104124),(181,309519165923793816569373777949),(185,58034269075629479643316253),(195,8117274542246028476477),(202,29319845736432572427624479),(220,1008893188419747873),(223,1008911880251703329),(226,6678437513345541177480),(230,123709823377561),(232,968389380619354264),(236,7121285486749087408273),(246,13356510121307851415599),(247,222104838832168),(254,1121523314097250473),(261,8929264586899236511901),(264,1621361843598065703),(265,37782510941182860168790047),(266,309519165923766794971609792538),(267,130868618266211813188427790),(268,36271648864101102483046444),(275,16712106153),(276,138554573168781),(281,32342123337929554938683406),(284,102809639051279),(285,32038452888361113923944458),(288,8670987641972487217325),(289,9187573050425568878764),(293,8707921672960638042284),(294,616567590441777637444124319915),(296,616567590146571189319584022696),(298,27808651491857247890653213),(300,2312459644815663563120083462258719),(302,53172913070368134196964945892328538144),(303,129206173704365),(305,1022612225890252600466699935773),(306,72846451650959024357851342),(308,127008022667399),(309,37783101309038718284587040),(310,118210990121095),(312,11621863147636018077725),(315,11142342363015744405542),(319,75264561580639609352175791),(321,86446239720617418101612566),(326,1044962121572753543),(338,869295894763380881),(339,139104932995265),(342,128655343083563),(344,3579082717203458818077),(346,74962256311735308865028210),(352,99517816004722),(357,1139540463197946044),(358,10551893412126692392977),(362,7707625170669437038695704552898632),(363,128150416794022560659816468),(367,9335174030109292626078),(371,136355885326525),(372,9335147000265996673211),(375,117277610963797497126060049),(377,299615645240530842603917410329),(380,105563720744993),(383,136904701386921),(387,10551830369978246414353),(389,1040455773166362759),(390,11585037196439035723823),(393,14020088509750529499165),(395,1139539913039519931),(396,9298276039463032750258),(406,15200409883151800991773),(407,1032515439619671655611281924127),(415,309519165923766780676683456544),(422,1008911880251736097),(423,1139544861915488429),(437,34155991763780351524462624),(438,12359674331350228451345),(439,11806425149670160793647),(443,118211594018951),(445,133055739748507),(447,111611974123661),(448,2821383229397899311282636729155942239196946584),(450,216059672625224),(456,26297235985448724523532298),(457,1504258906229694478),(458,76171181910603728249290784),(469,1504320478343520270),(477,9298280542513911357651),(478,109412682498185),(481,66496823744058005491163275),(485,1094498968695095482),(497,1053963823470985419),(503,15200626076826045120544),(506,995415378242396298),(508,1581102),(513,9335142496116747722953),(514,1080969473349263407),(522,1139544312092827855),(524,112711619043343),(527,9298280541963685331113),(541,123159598186640),(542,1139547611097202766),(543,73450914556265487358607560),(545,209463475404832),(548,14429577351),(559,8929215044004330725581),(560,1103514964244193426),(562,1117021913761529970),(563,4206258514807447158802),(564,1531950),(566,9187577560622601748679),(573,1837521980254421017),(577,1121528812528042168),(578,1504251209648300046),(587,133605495578802),(590,1837521980254511180),(591,58033051536486213498437649),(592,1116980128896524377),(598,36271058496239748084465688),(603,1121523863450353816),(606,121510397894811),(626,37783396411922745173442592),(629,121510733349021),(632,3579064710502268796942),(634,19647258394216945615585294),(640,166581313781774),(641,932353984919879819),(642,1504245710949048351),(645,7932820613957418115208),(649,1585320401255899168),(662,157785220792334),(668,69823804979456633365446790),(669,76171514199766513923932334),(670,8855486620552029077654),(677,10551803340134145040398),(678,1445724207446843440),(685,15089576277628300640262),(686,1062978719844090062),(687,1085494518957547689),(693,14508844018487257410486286),(695,14508844018487257410486289),(696,29319698108421941600968726),(702,124836680667673518697349151),(704,1139547611097522389),(710,1139543212648112304),(713,37480722275694266527842348),(719,1058458625931436205),(721,1044962122311319758),(724,1032515441575152628214060523546),(739,940939013525403965817992208413),(741,9187564045425672847533),(744,9039999091788108751027),(749,1139547608614240440),(752,4464621025926280765472),(753,1040455772629491847),(754,4427745561524495081490),(759,1139544311152943261),(763,119860593516682),(764,8855504629451973951669),(766,7121289985950399856793),(767,37783101309056312685330464),(774,1765477032278147158),(782,139103321718941),(783,124523824041332731275509792),(784,711654509138894875),(786,1121530463137374361),(797,66496823753066854013345931),(799,1058466323049865370),(804,1085491215857999887),(805,213856219643910),(806,8486466158039661658246),(807,216055242899462),(808,213308745809960),(809,5111761502069282085085689812615227),(810,222652312666118),(811,224851335921670),(812,224853617901608),(813,4169450585156269498400),(814,132506251952285),(815,96718677764131256539545629),(816,37782916774058281973399612),(819,3318029),(820,3350797),(821,29319697968802105808502796),(822,3514641),(823,3547409),(824,218256548134952),(826,7859141725703172726920),(828,3416349),(829,3514653),(830,76171182131347190670123219),(831,3023135),(835,3514655),(836,3547423),(837,3187015),(838,216057524879400),(839,3186983),(840,1139547611231568050),(841,3219811),(842,990912328437547147),(843,1121529913046376658),(846,3350823),(849,130870389230204082970681358),(850,19647258394225192691089440),(852,3481903),(854,3547439),(855,3186995),(857,1008927827197329564),(858,3350845),(860,3383611),(861,3416379),(864,3121467),(865,26296350451642499535708185),(866,11142342353119804121105),(871,3547457),(872,11585118278274758623261),(873,4169450592853790425102),(874,4169450585156269506592),(875,13613913316773089886216),(876,123709756276893),(877,224306009833544),(878,133605831188693),(880,30830781564451929039388678),(882,3023183),(884,3481935),(885,7084234306634415071249),(887,8634058125027579117706),(888,139104932823221),(889,2892119),(890,16174973073),(891,13356005721448725102666),(892,2842911),(893,1292583126337929242),(894,3514715),(896,133605831123122),(900,3023201),(901,1139543212782157992),(903,2914918847612801204238),(904,38884462527692584542482336373040078880),(906,36271648864107700828045351),(907,1414190210337841178),(908,34156139382775536758947882),(909,3416427),(910,1099011914909573335),(911,136352327991353),(912,37783101309046414865981457),(915,131945757810735),(916,76473524289237686672859340),(917,123708481183889),(919,139103321694353),(920,123705595469969),(921,1842040971433844776),(922,4612172457219889520669),(923,1121529914053157077),(924,15680295474736128606282),(925,233653805088816),(927,3416445),(928,9003105606939157643476),(929,139103321718929),(930,139103321710737),(931,1121523314298445958),(932,3383659),(934,139103321710749),(936,864786795631353905),(938,9187577553474702426318),(940,12987070831177367224352),(941,9187577559522016379086),(943,747788327911460538984306098190),(944,1080959577744744497),(945,37782879903088132489469969),(946,139104932995297),(950,1139543211641249949),(951,136905372278937),(952,1139547611097522345),(953,27808651527885493341773846),(959,1139547611097522401),(960,32342123337914710390685710),(961,132506252451997),(962,12765664863547799822362),(967,1139544860841803964),(969,544741980111323183732053065862),(970,1121530463137849543),(972,1080969475833340078),(973,139103321661585),(975,1139547611365908687),(977,113813011112078),(978,9335174029561348718773),(979,8264925050529462878257),(980,132506251927705),(994,8670956116774760177821),(997,1657456617153757288),(998,12765628834200420999194),(1000,4340826890175451125205040338558990),(1004,139102986346675),(1005,911200040096166707217851809839),(1006,41210408780404306781052505768040062990),(1008,10588994080701652656157),(1010,15089945594790528114737),(1011,9335115480016877224109),(1012,1058470171138973835),(1013,105565599809583),(1014,136354475982944),(1016,279807091646724654967789142033),(1017,1058470171944542347),(1019,120960977133715),(1022,7416298266895443984529),(1024,106690101873919229694304270),(1025,56826413324833400558870668),(1027,968358042658816138),(1028,12322780866295170981919),(1029,3383583),(1030,2629919),(1031,1058472917434515565),(1032,1058466873409683663),(1033,279798327561780294207553093649),(1034,10551947470165694996502),(1035,6420237140058287759494),(1036,1292568830941724704),(1037,8264979067335235330075),(1038,14508844000472858901004305),(1039,13577366650333239451695),(1040,3383599),(1041,1585320401054474271),(1042,83022926962826),(1043,29319845736439718850330655),(1044,1589788262728384526),(1045,95668787273871),(1046,9150666051479267508390),(1047,1139534414541709485),(1048,14228775057),(1049,11806425149669892284448),(1051,118210788794503),(1052,10551947470165694996494),(1053,2031703),(1054,2031830),(1055,1884281),(1056,2031846),(1057,11142315338119512449038),(1058,1008911880251637793),(1059,9187568539678109270162),(1060,4206091864026900660242),(1061,23879015370789649801011222),(1062,1135043461982617785),(1063,14430052502),(1064,14508844018487257410519054),(1065,102266997989522),(1066,139104596893867),(1067,19647258443765338347929626),(1068,19647258394216945615552526),(1069,106115288629401),(1070,73148535450834849361936523),(1071,14462787817083144306712),(1072,7932820615056929751176),(1073,3514721),(1075,176478126571552),(1077,157786428899360),(1080,102814874558598),(1081,3383643),(1082,2892123),(1083,2842939),(1084,2580767),(1085,193529079627808),(1087,9298240006267967209642),(1088,87421711769734),(1089,119853948723275),(1090,123709890977999),(1091,15101231311),(1092,139103322218696),(1093,133605361377478),(1094,34154552733070276633559054),(1095,113810124980367),(1096,963857192078991494),(1097,139103053766856),(1098,128105185640615),(1099,213310893555784),(1101,139104933011640),(1102,75264192123261402676166688),(1103,1139547611231699122),(1104,15772262570),(1105,19647258394225192422604814),(1106,3383631),(1109,3416411),(1110,9187491964736656015496),(1111,139104933011688),(1112,2744607),(1113,2914900833214291722257),(1114,1085494517078286505),(1115,990912328639307915),(1117,19647110820264355939139598),(1118,14508844000472858901004302),(1119,3481969),(1121,1135030266030686301),(1123,138554573168812),(1124,131956429463696),(1125,109411541598346),(1127,11806208971939372072977),(1128,128657491845258),(1129,9298244509318241452204),(1131,8966135553747701547142),(1133,986406530055766216),(1134,118208171532426),(1135,98967926169768),(1136,1855518784631537696),(1137,16175079636),(1139,32340684347767820887670790),(1140,19647258394225192691040270),(1141,117657945956491),(1142,990879889555202065),(1145,132505379922124),(1146,8117553798962190827654),(1147,1058466322848465038),(1148,129207784038539),(1149,1139543212648317098),(1150,1139544862318485724),(1151,1139531116342493384),(1153,139104060407989),(1155,103916332540050),(1156,87421443301514),(1157,123709756661920),(1159,14020088508102268911676),(1160,118211393167510),(1161,1657393389933256752),(1162,1040449725315760270),(1163,968390482010407062),(1164,123709890977992),(1165,968389382498762887),(1166,14228750535),(1168,1135044011537268948),(1169,123709823377559),(1170,13024522781073219616860),(1171,1121530463741853896),(1173,76473745650166570851860680),(1174,15638102220),(1175,15101173920),(1176,15101231249),(1177,139104060407869),(1179,133605361377430),(1180,138555177189577),(1182,1094498968963555482),(1183,79167991570447),(1184,95667175546895),(1185,120410617782426),(1186,990898031631278097),(1188,309504657042854804172140847118),(1189,15503794342),(1190,1099011915513651410),(1191,1292566082363932698),(1193,76473561092630749182853276),(1194,8634067138824709456076),(1195,11806479192865420607517),(1196,1080987619922919581),(1197,16175079440),(1198,136902553567369),(1199,8671005660219421343883),(1200,12986944727638752886807),(1201,32342344752912628957028366),(1202,1040455772025503878),(1203,157786428866592),(1204,3579064684661128249358),(1205,10551803340134145040406),(1206,64987548258139110620332170),(1208,29319845736440270149648410),(1209,1139539913509396685),(1211,3579064710502537543712),(1212,3579064684661128249366),(1213,623993417178057513059625566343),(1214,8670987639222433071242),(1215,8855301948225745174700),(1217,8966176068551625236614),(1218,6862999541770848927915),(1219,1058459725509836934),(1220,14430126215),(1221,1032515441575152628765896966170),(1222,12416606363),(1223,1035946125889749192),(1225,136904701657257),(1226,1121498023584923801),(1228,8560329705974331457736),(1229,747746613255447441372409577512),(1230,136905574195431),(1231,1139547611231781084),(1232,14020646961052125724729),(1234,1058466873409683661),(1238,986403780672577675),(1239,9003002017000365203609),(1240,8707921672962785788108),(1242,1139544312227045589),(1243,129758144512075),(1244,8670983144970466771151),(1245,851282595832750218),(1246,98416425255046),(1247,127008023134415),(1248,968389380619190406),(1249,10551893412126692425745),(1250,2914918847612801204241),(1251,1053963273782313166),(1252,1094498419207758029),(1256,27808651527870649867649046),(1257,4612208486017445355549),(1259,1139544860908806301),(1260,9298240006267967611082),(1261,76171292834334579537576138),(1262,76171182131347190535807180),(1263,14428987415),(1264,87420973490319),(1265,76473450479738995181469900),(1267,106115557032093),(1268,1878069771875745852),(1269,1657393389933256808),(1270,103916265373864),(1271,120960977551387),(1272,1022604971449958754996294475818),(1273,9335174027361318961352),(1274,75264524642109967228846280),(1275,14429634643),(1276,16711065657),(1277,4169432570757491589152),(1279,12765709898993713274909),(1280,37783211917454912755327005),(1282,91282459710525253729247246),(1283,118211594150041),(1284,139103053611165),(1285,133605361377415),(1286,14020088509751939129436),(1288,1089990971021230278),(1289,1085494518957662409),(1291,1121523315976626377),(1294,76171477315286115515269330),(1295,1094504467595583690),(1296,1139544311555875029),(1297,1139544311555596466),(1298,116008611299462),(1299,1085496717980950733),(1301,1121530463808970936),(1302,1058466873409265803),(1303,134702188298408),(1304,1094498968695120058),(1305,127008761258150),(1307,127008022642823),(1308,14430126281),(1309,3579082699059637731350),(1311,777500098112323837167787278395),(1312,1044962122310992040),(1313,133055538454729),(1314,1089998118048161993),(1315,113260301246479),(1316,120960977158219),(1318,139100906021032),(1320,116008611340426),(1321,5050916748228279694518374927663136),(1322,127008022716551),(1323,118211392823431),(1324,4612172460517417549853),(1325,127008023060630),(1326,1121523866068074670),(1327,1058466323184050376),(1328,1085496717980852429),(1329,1121523315976560841),(1330,1135044011537268957),(1331,9298280542513911357661),(1332,1135044011537342665),(1334,1139539913106604205),(1335,136904768495769),(1336,1121528813870399662),(1337,11806479192865622130720),(1338,11806479192865622065184),(1340,19109254895859496708051656836041007114),(1341,162179173138438),(1342,75264192600716640523985070),(1345,75264524669136513936408756),(1347,1139539913106366621),(1348,1139547611097555113),(1349,139100905865373),(1350,9335174031210750632136),(1351,5050916748228279694518374927654944),(1352,34156139337732941200875552),(1353,14832795848),(1354,1121529911972421813),(1355,102266595254418),(1356,53199119357155448965939336),(1358,117657944973335),(1359,9187573052624927908041),(1360,9187573055923731357870),(1361,8707921672962383143112),(1362,1139547611030405333),(1363,1058459725174284427),(1366,13614161040593199161358),(1367,75264524669136513130995919),(1369,194071386488880),(1370,1058473471284658290),(1371,986399382491603098),(1372,15089576277628300705802),(1373,179775788908616),(1375,1842034374364004401),(1376,1121529913046393045),(1377,1094495119531794579),(1378,16174973135),(1379,133605092409491),(1380,102266997989527),(1381,121510196502728),(1382,4169450606599229603872),(1383,9187564043226314031272),(1384,1040449725315235974),(1386,134702590951592),(1388,136904701190297),(1389,15906537672),(1392,5903674262249538740366),(1393,986402131471908998),(1395,118211594543305),(1396,1094495120404373705),(1397,139104932528309),(1399,1139544311153000629),(1401,4169450602750334599200),(1402,106114953126033),(1404,116009685147786),(1405,134155586912370),(1406,120410953375858),(1407,16644694215),(1408,129755929460842),(1409,134154512908402),(1410,128651249983597),(1411,136349642924089),(1412,1094503917571096746),(1413,37782510941170765541015584),(1415,118211392749703),(1416,103916399558813),(1417,1842004685268148230),(1418,11806479192865420779552),(1419,114859759342597481028821024),(1420,1747432393037717551),(1421,37781330205425513064038426),(1422,1824007878944710662),(1423,123709890822301),(1424,11806208973589042167833),(1425,1139547609218121885),(1427,1433630),(1428,76167639734914062353915951),(1429,1302574),(1430,113811198722191),(1431,932356186829086859),(1432,990912328102273181),(1433,7084401006901038776476),(1434,524318),(1435,6509830161),(1436,120960977551507),(1437,1139544860908757149),(1438,1581086),(1439,1044962122311000233),(1440,1589821252104241226),(1441,29319845736440270149992480),(1443,139102986313901),(1444,1121529913046163637),(1445,10551947455322220896270),(1446,1040448076048335047),(1447,10403111055),(1448,309519165923766777377276010522),(1449,1139531116342476954),(1450,38219199569457789008807764962986541190),(1451,118210788909194),(1452,1008919579853389968),(1453,120410080870554),(1454,1094498968359354514),(1455,1094498968963571890),(1456,8966135553749580988562),(1458,579422437386256546727319494803),(1459,11806208973588706598929),(1461,1040455773166624934),(1462,986402131404865678),(1463,1040449725651321031),(1464,8523413693780991524998),(1466,117658348617751),(1468,72543814313632103021019278),(1469,127008023109782),(1470,1044962121573064870),(1472,1121528813870399654),(1473,123709890879645),(1475,1139547611231772898),(1476,129207784546474),(1477,927828394320977935),(1478,29319698108436786014584863),(1479,12987070831177165439005),(1480,1085496717980573866),(1481,136905573867704),(1484,1058466323049701515),(1485,1094503917571063974),(1486,1094503917638443174),(1487,995415378779332754),(1488,1139539913509134509),(1489,102816350888050),(1490,1139543212648366256),(1491,139104060121269),(1492,1504261105521385542),(1493,138544975421531),(1494,9298172442926768193692),(1495,1139547611231781052),(1498,124258908258418),(1500,968389379210018962),(1502,130304208887976),(1503,132503232192687),(1505,1058466873409249419),(1508,1121528814205984944),(1510,1139547610761887925),(1512,86441553765684210439553055),(1513,990912328639144093),(1514,1121523315976298665),(1515,116010960453811),(1516,1139547611231772903),(1517,1121524415823773900),(1518,136355549880488),(1519,131955691208848),(1520,1049465171444646094),(1521,8634058125027780444298),(1522,16711753912),(1523,1121514518809747640),(1524,1062978720179241074),(1525,129758144315435),(1526,8855148803289835233310),(1528,1008893188151312417),(1529,4169432588352093552672),(1530,981870484633411611),(1534,8265123242997524987979),(1536,133605361377481),(1537,29319845682374531277381654),(1538,1139544311555645621),(1539,11806425149670160719904),(1540,23878056036510077672480790),(1541,2398328957001978265617),(1542,10551749296938616569873),(1543,5801308950768048777645503533146144),(1544,1837537373954220104),(1545,1058470171944280203),(1546,1585333595798052896),(1548,1585335794821455904),(1549,9187573052624927580329),(1550,1139539912234213546),(1551,1085496716705767594),(1552,2398346971400487747601),(1554,8966135553199758000274),(1555,7708172341677700124820318760296474),(1556,1121529914053157089),(1557,136905506693301),(1558,173179591688224),(1559,4612122900030191558685),(1560,37782510941167465194053654),(1562,12765583798204147130397),(1563,1139547611231649980),(1565,1139544311153205436),(1566,136905573802137),(1571,123709823328401),(1572,66497856833787026402869393),(1574,842271545871089778),(1575,1121524412400894064),(1576,14020088509750865256508),(1577,3948013102772724670481),(1578,1982551),(1579,1121529913650340019),(1580,1121528813870096557),(1583,136904834941030),(1584,104576695600647841765384221),(1586,102816485367922),(1587,14942272553111431372815),(1588,1884247),(1589,10551893420373096783894),(1590,139104932503705),(1591,1139547611231322284),(1592,3172948079714691530758),(1593,23878683284360327426474001),(1595,1657386792527601711),(1596,1062978719373934731),(1597,9298140877039728304144),(1599,136905372786872),(1600,66497856833787026402918545),(1601,707149264137044102),(1602,8707655931444491026493),(1603,102260688543771),(1604,139104932765880),(1605,76472675437228434505547921),(1606,1121528812595151032),(1607,76472675473257231524511897),(1608,9335174031210683146397),(1610,1884374),(1611,7859141725703172726934),(1612,9335110971468507898056),(1615,1884275),(1616,1982694),(1617,436899193714614286),(1619,10551974491763392094230),(1620,74962256293718159831400582),(1625,1094503917571096749),(1629,465519862336850895076083253388),(1630,708167595791243854139286085654),(1633,1058470170803527819),(1634,34155991790794801254899726),(1636,113259361591311),(1637,123155906043937),(1638,123709353623709),(1639,10551947454772330766350),(1640,29319845682366284873023505),(1641,15237573604870793191453),(1643,1094495670428688586),(1644,11584825526706189361181),(1645,11585118260681968443421),(1646,23878867747289217819189265),(1647,16711753845),(1650,32342344752912630836101149),(1651,981871590654828571),(1652,56825306493165181198278795),(1653,1139544310817661106),(1654,56825306493165181198278796),(1656,1139531116342124698),(1657,133605830647955),(1660,9187573055373639852232),(1661,133605092925590),(1662,1094498418939256982),(1663,8634067138824709456011),(1664,76171514204273410408284304),(1665,990912328303599755),(1667,8117553796213143863435),(1668,1094501717474189519),(1670,76171182126821595641552928),(1671,8966171583096624423118),(1673,133605092483219),(1677,8966158071747718054092),(1678,94909310753730187271462938),(1680,8966153565948933161160),(1682,123708481208477),(1683,8523413693780991402118),(1684,70730204160229230425260170),(1685,123709756604576),(1686,1661864000654606384),(1687,129207784546506),(1689,228704928890912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd840bf80671281 0xd0c0c781930262 0x200c033809e88e3 0x941b08111001a) (w 0x11c440586c704ba 0xbac08f811d0242 0x28c07683430f1a 0x224400f812e84bb)) (q (w 0x7e05181d302fe 0x133c601829f0f41 0x24c441887b50f5e 0x46c08880250172) (w 0x74c00f80e501c2 0x28c076878d00ce 0xd8418387a0803f 0xc1e60c870d0d12))) (q (q (w 0x1ed431585571a49 0x1d4c3c680ed060e 0x32541a1825d003e 0x11c624086050f7e) (w 0x11c40eb83070f69 0x28c12e801f0ea6 0xd0c240878d01da 0x143c1478800803f)) (q (w 0x2941b087a11282 0x1cdc37a40a3899e 0x133c386850e84bb 0x74c64b8830860f) (w 0xb440f782f10ed2 0x301c04087af05d6 0xd843d08c031066 0x1a240c78193027e)))) (q (q (q (w 0x9743dd83070d9e 0x93c62a80a30ea6 0x325430287bf0f1a 0x5cc3bc801f0902) (w 0x7e3da84cf0f5a 0x19443d0828b042d 0x1cfc3258361162e 0x1c14023818d0d9e)) (q (w 0x25845a189710e1a 0x3d424380f70916 0x1eb43da84cf003e 0x333200fc78d049e) (w 0x108c3d740a383ae 0xd843d089410112 0x1e8207bc78d0322 0x3dc0c683610d46))) (q (q (w 0x30a43dd878d0d12 0x18143df8481192a 0x221c3d740f798aa 0xf2465987b888e3) (w 0x120464a8c55078a 0x12e40c6840e8c5b 0x1bb437f84710c5a 0x2a7424580a301ee)) (q (w 0x28e240878d091a 0x25040ed8ccd08e1 0x8f207bc23906c2 0x1a7c0fd8001103e) (w 0x83434686710d32 0x301c2b588bd0666 0x1a1445f82911066 0x11a40c9880b0d8e))))) (q (q (q (q (w 0x30a43dd80a301ee 0x1efc3bc8c95003e 0x182c240824f0f1a 0x31543d681730c0a) (w 0xbac17d87d08003 0x31fa00fc5eb1456 0xa1c00f81f70442 0x1e34317855111a6)) (q (w 0x315428e86050f7e 0x207a00fc481192a 0x3de10b80a38e5a 0x1ee400f87bb0522) (w 0x32543c68c550a3a 0xd843d082430902 0x325430287bf18aa 0x10943d7401f8902))) (q (q (w 0xd843d089410112 0x2c7407a818e83b7 0xcd44cd81ef11ce 0x1ab434483730666) (w 0x1cac3da42398d9e 0xe6c3dc8239060e 0x182c62a853f173a 0x32543d787bb0522)) (q (w 0x8e405142438902 0x61a051c2910c16 0x3441c682290802 0x1c0455186a5029e) (w 0x8ac124800f0bba 0x147443f898314c6 0x7e40ff80a30f72 0x21414887af0486)))) (q (q (q (w 0xd843d089410112 0x8242ac81db0f76 0x18143df8c550c5e 0x34a2051c481192a) (w 0x21c422e83a50716 0xc7a0a7c153029e 0x2243d7814f049a 0x2a5415f80730f42)) (q (w 0x2c441b08b490a3a 0x325400f80a303ee 0x12043c687bf0ef2 0x462a84af0c0a) (w 0x20a2000c7ad02e6 0x43d5401f80e6 0x28e63f87ba8003 0x1e5a0a7c3f30825))) (q (q (w 0x61e3fd87a7117a 0x117a0edc7e112d5 0x804519420989d2 0xe242f9878e8453) (w 0xe242258b528473 0x9362ab88928487 0xaae15582fd0705 0x1df43c881a30ead)) (q (w 0x179c2ea4007800e 0xc1e153843c857f 0xaaa207c2451721 0xe2c39442ab83be) (w 0x117e0e3863a887b 0x341a245c8b719fd 0x340ae462d916e 0x18de1c48cf882bb)))))) (q (q (q (q (q (w 0x334231dc0d716c9 0xa4c3f846718362 0xbce25582f28cef 0x3312132c42104c9) (w 0xa3c27a469f80fe 0x179c4ce44f580f6 0x19142008bae8d47 0x14b629681928e53)) (q (w 0x2d5a3c7c8311281 0x2dc45b583a10012 0x1f863d18ada8fa3 0x145a3f8c5cd0925) (w 0xd2c577480183ba 0x200e2c38a588697 0x1fbc5fe81451389 0x2d6a414c75d080e))) (q (q (w 0x176241ac04f00a6 0x17a423648659592 0x12d437c819088db 0x21a622084b48df3) (w 0x1572436c5ad1361 0x2ea43dc486f8b2e 0x77c01c487d8f5e 0x1f3201cc12b0252)) (q (w 0x1f6c3dd412b828a 0x116416185dc83bf 0x177641088428587 0x1f8c3fc88290f91) (w 0x21bc4f147978f2e 0x1bd41dc84368fb7 0x267a3fcc5bf0b42 0x3202137cc3704de)))) (q (q (q (w 0x142a414c13103a6 0xdd43d6450b83a6 0x27fa448c70d0d9e 0xc5432248998882) (w 0x124c1dc838d0bda 0x15e45de8582914f 0x133c47e87de9153 0x26ec2bf47df8992)) (q (w 0x22e62cd8647116f 0x1752429c0d910a5 0x264c45445d58cfa 0x17ac010467d8a3a) (w 0x26241f088f4917b 0x49a460ccd708aa 0x22a20e5c0330396 0x36434848c5917a))) (q (q (w 0xca444e40d981b6 0x2124002823a913b 0xe342d08646800b 0xd1c05048cd9412) (w 0x10bc39540a1867a 0xe4c37285b6867b 0x16f42b145458a8a 0x314c3dc4563877e)) (q (w 0x2f6a372c7790ea6 0x1ef2277c4f309de 0xf2420544f3975e 0x4b417081268e57) (w 0x4d4310877a85c3 0x89a310cbf50f8e 0xe3c282477b8bce 0x16544da88e28f8f))))) (q (q (q (q (w 0x204e0d7881291a7 0x16d246acc870f65 0x1c0c28748d99a5a 0x23be2e08a6891cb) (w 0x2f223f3c59d0fcd 0x263431348f187fa 0x2d6c2f484510bb2 0x23d61ed841d158a)) (q (w 0x1e3403d813312d1 0x64c0a086649203 0x1a2401f806104f6 0x163c33589690d5a) (w 0x2bcc03d870d0b22 0x1ddc3c585110526 0x6e43da89010f0e 0x136c2874141814a))) (q (q (w 0x1ec2a5880b0e06 0x135c1da85928b23 0x143c2db88430e2e 0x164440282930cee) (w 0x1aec45f86a90e06 0x152c34086851016 0x1de43c6807b0266 0x2940dc87b50282)) (q (w 0x50630b8210814b 0xed41db86d70b6d 0x226c3bd89ec8423 0x147467943b7986e) (w 0x17e1f8805e89af 0x14741ce8b571465 0x11344e0870087e3 0x13e627c8c3a8b23)))) (q (q (q (w 0x189a332ca2710dd 0x10bc48c40dd81ba 0x9be13783b68cd7 0x1eb43a981af0f19) (w 0x1d5c3d486ea876f 0x6bc3d4874a8cef 0x2cba33bc6770356 0x2b441d086d787be)) (q (w 0x24407f819c8dd7 0x3a417281848e2f 0x85a172c00d00c6 0x1ca23bbc28f00f6) (w 0xf444be47298bce 0x189c23e838c8f0f 0x203440a478b97ca 0xa1c642480594e6))) (q (q (w 0x612437c37506e2 0x1b603682730802 0x9ce06b80d30c7d 0x100624984751589) (w 0xd32480c42f1a55 0xbd2482c0070846 0x195435b860101e2 0xb240f7868d1092)) (q (w 0x2f2463442f58186 0x1efc31980f90b0a 0xbbc33982d31642 0xca4325864f0ca2) (w 0xb4e14a8299050e 0x2dec102841f1081 0xb4c07a87b1161e 0xa143d786c70e7a))))))) (q (q (q (q (q (q (w 0x1cc03e80770d72 0x8dc17a8949061e 0x1e8431785670456 0xa1c076832909ea) (w 0x314214ac2950532 0x189c3da87b30bbe 0x328442087a916c2 0x5bc5bd87790a3e)) (q (w 0x3bc05e87b10ed2 0x29c16980bb01ea 0x6443d7807500ee 0x1a1c363873d1386) (w 0xc4435f86b90cf6 0xca42b38309052a 0x3e2053c2eb01da 0x1ac433982bd0c12))) (q (q (w 0xbd432a864f05e2 0xc3c03b80c30592 0x8c440586b90322 0xdcc58d86c7046e) (w 0x16fa053c329014e 0xb3c3198585177e 0x31a415e8551058e 0x2b1207cc6091076)) (q (w 0x2dec28f8ca11462 0x179207cc0f90f62 0x11bc14e85b30c22 0x161c48786330b8a) (w 0x195435880f90f76 0x1ebc03a80770186 0x22fc4e18191061e 0x1b2c40586b90e7e)))) (q (q (q (w 0x159c18486c70d92 0x3b419484f50f42 0xa7405387ba80eb 0xca403a8a7506e2) (w 0x327c63f816480eb 0x15a431940778b82 0x1ecc2eb84b90bbe 0x31fc28f8c9516c2)) (q (w 0x159c17580770f7a 0x8041bb8284814f 0x1ecc22a848b001e 0x18d42b484c90972) (w 0x20f442086150c66 0x2ec06580a70f7e 0x1abc03b87bd057a 0xa7417586510f76))) (q (q (w 0xadc16482870532 0x29d41b8822b0462 0x1cfc3638311061e 0x1a0440586bb1156) (w 0x159c1848075031e 0x1d619484f50f42 0x1de48382e70bb1 0x29e0a5808b0339)) (q (w 0x32e4b2849116b9 0xe341dc87f11425 0x3e64788737133a 0x2b120b2c14f0719) (w 0x189a100c0031a12 0x11342f4849510ca 0x348214cc38d052b 0x348215ec8e3085a))))) (q (q (q (q (w 0x28e44c742c78712 0x6ec131832c859f 0xb9e0e380a685a7 0x26fc22683a102c9) (w 0xbbe3ca849282cb 0x124a17ac8650c51 0xf2a196c38d08da 0xb0a1bbc4930a66)) (q (w 0xdde24983770a66 0x4a1d0c64f0cc5 0x2c5c19a80c10286 0xdcc0c981910156) (w 0x1a24337873f119e 0x143c38687050d9e 0x4e03d828f099e 0xf2e66d88790a95))) (q (q (w 0x168a216c58d02d1 0x156c23d44558aa2 0xe8c04e841288df 0x1014421409d87b6) (w 0xaf621082bc8917 0x156e31687f7001d 0xb122c6c4e10401 0x1f6424a88a701aa)) (q (w 0x238c2138ceb089a 0x13bc457458d8b1a 0x268453944ef84de 0xeac16645d78652) (w 0x100c21c45d980fa 0x147a201c3fb1a02 0x179c63780dd069e 0x1ef206ecc2b09de)))) (q (q (q (w 0x133444b434f9736 0xb9422f45e58996 0x184639487bc85cb 0x1ef230acb870f79) (w 0xcbc3de462d96be 0xa4c0d4856e865f 0x198e0f287428ca3 0xc3a339c1dd0c39)) (q (w 0x18aa195c32b0572 0x1a443de467b8aae 0x1abe56387bc8d23 0x108c4808003188d) (w 0x161c4f486e68d63 0x194c3e146b78e56 0x1d3c0d5874a8ca7 0x6f40d787668357))) (q (q (w 0x99421f41ab8356 0xca418741af8a3a 0x17c44a646bf828a 0x69c40145f1943a) (w 0x1ca628e88bc8dcf 0x1ef22f5c5eb0f79 0x17042fd451d8a3a 0x148e2e085228bf7)) (q (w 0x1ef22e7c5cf0f79 0x17343de45d38ba6 0x179e2f387bc8b9b 0x1ef22f6c5ed0f79) (w 0x11443de444d889a 0x114e22987bc88a3 0x1ef2231c5c108c5 0x11643de445b88b6)))))) (q (q (q (q (q (w 0x17a62f487bc88b3 0x2482290c5c10a41 0x24f43de47438b82 0x1d3e4cf87bc8e97) (w 0x1ef23b3c9b50f79 0x27243de443d887a 0x1f0e50e87bc8f2b 0x1ef23f8c5c11421)) (q (w 0x28843de47378e6e 0x42e08587bc8fef 0x1ef236ec6dd0f79 0x2b043de47018e02) (w 0x210e2e08a669007 0x1ef2432ca9f0f79 0x287c3de48979542 0x24362e08a44914f))) (q (q (w 0x1ef2445c88b0f79 0x170449c490f947e 0x24862e08a42923f 0x1ef23a0c7410f79) (w 0x2ba43de49299586 0xba617487bc926b 0x1ef249ccb610f79 0x276c3de40218042)) (q (w 0x24f65a487bc9277 0x299246bc8d70f79 0x17041bd49478b82 0x227e44f87bc86f7) (w 0x1ef218cc3190f79 0x282c3de443f887e 0x1c7638e87bc9293 0x1ef24a8ca310f79)))) (q (q (q (w 0x2a543de49619446 0x25c65ae87bc92df 0x1ef24baca8d0f79 0x24dc3de49819802) (w 0x260e60287bc926f 0x1ef24c6cc370f79 0x30943de489b9136 0x262e4c587bc9323)) (q (w 0x1ef24cbcbd90f79 0x306c3de499b9612 0x25364a687bc933f 0x1ef231bc6370f79) (w 0x33f43de49a199d6 0xe00187bc9347 0x1ef24d3cd0f0f79 0x98c3de49a999ae))) (q (q (w 0x26ae64887bc84c7 0x1ef24d9cd1b0f79 0x315c3de49b59a26 0x9fe2e0827e9377) (w 0x1ef21ddc5c10775 0xafc3de425184a2 0x22be45787bc857f 0x1ef24e0cb9d0f79)) (q (w 0x9743de45d18ba2 0x105620a87bc84bb 0x1ef2423c5c1108d 0x16a43de49c99852) (w 0x8262e082088b53 0x2172351c6a30f79 0x1704230485d8b82 0x11b623687bc88c3))))) (q (q (q (q (w 0x1ef234bc6970f79 0x31bc3de40d981b2 0x230646087bc9397 0x1ef2469c8d30f79) (w 0xd2c3de467d8cfa 0x17be2f787bc8697 0x1ef245ec8bd0f79 0x23d43de477b8ef6)) (q (w 0xb0e16187bc91eb 0x1ef22eac5d50f79 0x8043de48c5918a 0x13e627c87bc8403) (w 0x1ef2169c2d30f79 0x135c3de43f187e2 0x1de03b87bc89af 0x1ef2196c32d0f79))) (q (q (w 0xbd43de40cb8196 0x5960b287bc85eb 0x1ef2137c26f0f79 0x16443de4295852a) (w 0x273667d87bc8b23 0x1ef207cc0f90f79 0xddc3de42c7858e 0x82e2e0820a86ef)) (q (w 0x1ef215ec2bd0f79 0x16343de4497892e 0x13be27787bc8b1b 0x1ef2201c5c10805) (w 0xa643de40dd81ba 0x170635887bc8533 0x1ef20a3c1470f79 0x17c43de41af835e)))) (q (q (q (w 0x1ac639487bc8be3 0x1f2a335c66b188d 0x1ca6175862b0a86 0x134c1988c270621) (w 0x115c24a47bd8276 0x9c613886d0939f 0x4aa360c6c10c65 0x30b418849d58882)) (q (w 0x276e09d832709a2 0x216a3cec5b50f39 0x2cf24f1c3511892 0x1e6c3a949e5834e) (w 0x17602e838293db 0x1724fec1c90db1 0x6cc3b487ad0602 0x1adc58041b3835a))) (q (q (w 0x2adc00787b30096 0xfcc20c80250f5e 0x2e41c683fd1062 0x33c0bb817b01ca) (w 0x4bc2b08c4f0bbe 0xd43158227025a 0xd441a489e70f82 0x1e340d38779054a)) (q (w 0xe0c1af832106ba 0xac2025c19f0602 0x1d4a067c7790992 0x128c4b342279062) (w 0x23044aa40f381e6 0xa964d48afd07e6 0x213a1a4c19f0a2d 0xff44f1838d023a)))))))) (q (q (q (q (q (q (q (w 0x42c57a86470706 0x17ea1a5c3510696 0x191417b89e308fa 0xd441a581b300ba) (w 0x1eb43bc87690ea6 0x332c0d381ad0362 0x67c3c683490f6a 0x6b40e08b348693)) (q (w 0x6d40d08b348697 0x1ed427b84198ef2 0x1ed223ec7690696 0x6ec0db856193da) (w 0x69c0d185608bf7 0x15862fd87ad167a 0x2cdc3da45fb88fa 0x17ec3bc84f70d6f))) (q (q (w 0x29c136800e92ab 0x9b601b81010a16 0x142e0538c830ff9 0x188c5f2863d00b5) (w 0x18c1df86050f7e 0x1ec4440850b1212 0x1ff202dca0904da 0x16c38b80ff02f2)) (q (w 0x252c41f405b9412 0x216c57a8a991056 0xaac02e87bf05ee 0x1eb41a881b306ba) (w 0xdc02d878d1996 0x13dc3da89550ea6 0x11f42fd87791412 0xd2441e405b833e)))) (q (q (q (w 0x332c3d683510366 0x1ed402d819f0f1a 0x22043c9426d8f36 0x2b6056808b0122) (w 0x404111862b1079 0x322c0ce82b312fe 0x1bd4056835f06ca 0x25fc09642ab81ca)) (q (w 0x52c4848365168e 0xd7c07286f50556 0x7dc11081248557 0x117c1a983551212) (w 0x2b405c82ab0312 0x22040ba81ca824b 0x4940318909033a 0x323c0fb40ad815a))) (q (q (w 0xcc01a88811916 0x16c0cf826d015a 0x2b42b08778815b 0x2b420c8768815b) (w 0x70439787b4824b 0x2b43b4835f0f5a 0x18743da41c1824a 0x4940e0878d035a)) (q (w 0x2b60cf80ad0ed2 0x1d4c02d819f11d9 0x4961af805b815a 0x1eb40e1874d0f69) (w 0x2b43a9805b024a 0x68c0db8b3480b7 0x2b43a9805b0ef2 0x2b64f287b480b7))))) (q (q (q (q (w 0x1da43da8c470ea5 0x1e340d081a70346 0x1de2092c77906be 0x30f441e40ad815a) (w 0x67c0378070834f 0x70418080708383 0x7060cf85c11262 0x7044988479034d)) (q (w 0x6843b481a30ea6 0x1de41af878d024a 0x98c36340ad815a 0xd8c1b787ab0c12) (w 0x281c1b287b10f42 0x10cc23984790f76 0x132419b82eb175a 0x19ac3e087b3188e))) (q (q (w 0x6943c681b50ed2 0x6dc3a9819f00b6 0x2b43d681bb0f6a 0x281c41e41258ef2) (w 0x311c5d6847300de 0x1e340da87690cd6 0x1d4c0cf805b034a 0x1eb40dd87b5036e)) (q (w 0x1be0928779015a 0x3c3d687171995 0x5ec0ba80e10706 0x4bc0378063033e) (w 0x24c2056c0b5033e 0x1bc0cf80ad0cea 0x2d60cf812e815b 0x496133836306b1)))) (q (q (q (w 0xfec080878b1079 0x1bc0cf8185033a 0x52c484812c82f7 0x1eb4665812502f6) (w 0x1cc405a80e315ea 0x16c0cf80ad0172 0x9409640ad80de 0x11943dc40b5833e)) (q (w 0x133c0a282150c02 0x14402984c50f66 0x1eac3df80b5001e 0x12c190817d02ee) (w 0x332c3d6838303b2 0x1ebc3dd89e10f1a 0x39407088310dea 0x2b4058805b0f82))) (q (q (w 0x67c03787310f6a 0x332a025c19f025e 0x1c5c00740ad8e62 0x242409380e102ea) (w 0x2b40378063033e 0x1bc033885b0f5a 0xcf403740ad8096 0x2d613383588163)) (q (w 0x2e41b181c519da 0x332c484808b0296 0x16c0cf83690162 0x12c08e80ad00de) (w 0x2e45a7817e8163 0xbdc17e8af513ce 0x49608e806f033e 0x1eb2096c9311995)))))) (q (q (q (q (q (w 0x12c05681250162 0x236412f8b048163 0x1eac0a683290bee 0x332c1b180a7033a) (w 0x1bd449881f70f76 0x2e414382211062 0x12c175805b0f82 0x49c07282e1015a)) (q (w 0x29e037819f0162 0x39405389e10259 0x67c058812701c2 0x112441e40a780de) (w 0x2bd405c804b0602 0x2b417080a70f5a 0x1ec2092c19f0162 0xe34427812d8c0a))) (q (q (w 0x3c028804f00da 0x1efc4f380b9024a 0xc0417e885b15ea 0x39407080a70f5a) (w 0x2b4058812705c2 0x12e037819f0096 0x1cc4037406d815e 0x1dc2f48a92814f)) (q (w 0x2e7c30489071606 0x3ec3d8845f09d6 0x67408d81011212 0x2c443d68ccb1102) (w 0xdc037819f13ce 0x1b402580350066 0x33a448440ad814e 0x67c440819d0236)))) (q (q (q (w 0x1b4025803300de 0x48402e406d815a 0x29c0368ccb0f5a 0x2be02580ad033e) (w 0x1b43c681b300e1 0x67c05680a70f6a 0x2c0c43888528163 0x1bc1fd838d08f2)) (q (w 0x1bc0bf84bd0072 0x27344184039833e 0xcc05880390006 0x332c3d680ad006a) (w 0x1bc27580a700da 0xce057804b006e 0xcc033885b0251 0x332c3d6806f033e))) (q (q (w 0xce05780a700da 0x38c0918af50705 0x17f201ac06f033e 0xcc0c480670166) (w 0x1b466587ad006a 0x67c02580a7015a 0x67c4a2403380de 0x1ed201ac0330ea6)) (q (w 0xedc01bc1c3039a 0xcc3a980350f5a 0x161c1e486d2806b 0x1ee43048ab48073) (w 0x1fc30587b70072 0x1ebc3d883650f42 0xf0443087b3053a 0x1eec1df841b0772))))) (q (q (q (q (w 0x1ed43d48b1f09c6 0x67c3d683b70386 0x1d4c037805b0f82 0x2ad2025c0350066) (w 0xe43db87b900e2 0x1e8403f82930c06 0x1ecc45687bf06ba 0x138c1df83b90782)) (q (w 0x1f043dd80310872 0x1d4c025806f00b6 0x1ebc01a83fb0066 0x1ed40d88b3c8063) (w 0x1bc01887a900cf 0xc602580330ea6 0xc45c180670ea5 0x12c01a803300de))) (q (q (w 0x1edc304834e8063 0x1ec4390860b0f72 0x1ed43d484990f76 0xd8c3d687ab0386) (w 0x1f04014802706be 0xcc3a9890900b6 0x38400783650f42 0x9e3d7806f0062)) (q (w 0xd7c0bc80370f59 0x67c4848027033a 0x1bc01880330ea6 0xa6304899a804f) (w 0x1f0a01ac05100a6 0x24bc3c587bf0c02 0x1edc01a819d023a 0x3943d8845d0c16)))) (q (q (q (w 0x52c36c803101c2 0x1ea43dd87210f72 0xd7c3d681c30f6a 0x67c03783650f42) (w 0x16c3e083630f56 0x2c7a01ac0330ea6 0xd40808517109e 0xd7c3d681c30f6a)) (q (w 0xcc3a9806f033e 0x2c0a013c7af004e 0x21343d8845d0c12 0xee4180811d0932) (w 0x5f458f84e300ba 0x67c1ad82c50a2e 0x38407180e500b6 0x6c43da83b70062))) (q (q (w 0xcc3a980270f1a 0x394443402780de 0x1adc013806f0062 0x2cd2013c0330ea6) (w 0xc63a981a9037a 0x2832019c91f1a49 0x132458f873f19be 0xd648985170e4a)) (q (w 0x145c58f842f0061 0x9c3b4806f033e 0xc41a587b48063 0x29ca013c0270ed2) (w 0xc601387ad0e3e 0x11a201bcb831001 0x2dd2025cb751816 0x221a029c0ed16f6))))))) (q (q (q (q (q (q (w 0x1c457f8493089a 0x1fc119405b907a 0x1b659387a080cf 0x1be41e80710005) (w 0x145c58f84e30836 0xa4c59540a78392 0x1d4c45387b9006a 0x1eec3a687c1067a)) (q (w 0x29c0e485170f06 0x1edc497893b0b4e 0x2e0c00187b10c16 0x27f43a685170f06) (w 0x2ad41f140358392 0x1ec430587b7006a 0x2e0c1df83b90006 0x7244fe8517163e))) (q (q (w 0xd43a68032806b 0x1fc2019c1c9014e 0xcf43a94035871e 0xbac2a189fa814f) (w 0x189c311829d015b 0x108444384750f76 0x1762057c027137e 0x1f2a058c80b114a)) (q (w 0x1eaa059c5430aa2 0x1dc43e0836114e6 0x233c14e87a10f76 0x18ac25b82eb06ea) (w 0x2c436387230166 0x1eb40eb80af0f5e 0x82c3a988010a2e 0x1c430487b1067a)))) (q (q (q (w 0x327c019878d004e 0x842f4888681c7 0x27a436440fb8a3a 0x200424f87c08237) (w 0x2c7c07d87b909de 0x38c3d580270836 0x3ee3dd833d0ea6 0x38c08ec637110d)) (q (w 0x138c52440fb81f6 0x51445287b30816 0x29d440986c70262 0xcc3c680270652) (w 0x13dc1374121853a 0x1d4c07181210f82 0xd444c64121867a 0x48440087ac8247))) (q (q (w 0xcc3c6833d1992 0x122445941218f5e 0xc0a287b10df2 0x48426484e30f66) (w 0x1eec07d87af1992 0x38c019878d004e 0x3ee19e87530f56 0x3252090c221096d)) (q (w 0x3ec07181259392 0x4a62718002824f 0x5d647187370579 0x3ee07d80e3024e) (w 0xcf4664412780b6 0xcc3c680271072 0x29a0bcc1270f56 0x2bf426181311386))))) (q (q (q (q (w 0xcc3c680270f62 0x1ecc41d80e309c6 0x49c3d780fb02f2 0x5e607d883a814f) (w 0x5e43d881290a2d 0x202c363803103ae 0x49c07d80e3014e 0x4a440040318f56)) (q (w 0xc441e812701c6 0x10b43dd403181f6 0x58c1908287053a 0x202c3dc86c706e2) (w 0x1ecc0a288390f02 0x1eac013871f054a 0xcf466487530f5e 0x1eb4019878d024e))) (q (q (w 0x1f0407184f70ce6 0x5e43d880fb0062 0x29c0eb8516814f 0xc601887c109ee) (w 0x2e0c09480010f61 0x38c019802706b6 0x13dc3e080310612 0x29e36c87b30a2e)) (q (w 0x1e3207dc3611481 0x2c4363404b8096 0xd843d088cf024f 0x1c7c3d7804b004e) (w 0xc4019878d00b6 0x7743d6833d0ea6 0x492025c0a703ae 0x12e071804b02ea)))) (q (q (q (w 0x1ecc2c387c50f71 0x26343e080010b6a 0x1a14190841b117e 0x1e34013819310b2) (w 0x38c01883090066 0x7743d687bb053a 0x16c19e8753014e 0x2bc08e41258096)) (q (w 0x1ec45ba8124815f 0x1eb40eb8753015e 0x250402580a703ba 0xc4071805b06c2) (w 0x1454019878d067a 0x2dd41b6405b814e 0x2f4c1e28afd0816 0x49c3ee40af9662))) (q (q (w 0x9c4eb85e702c6 0xa740eb80e30062 0x332405381dd0f5a 0x16c3d780330f1a) (w 0xcf43a9804b0f76 0x9c0938162824b 0xa740eb80330f1a 0x1ebc05381dd0f5a)) (q (w 0x1d4c02587bb00b6 0x1ca41ba4127867a 0x49c05886c70e46 0xa74019878d004e) (w 0x1ebc05381dd0f5a 0x1d4c02587bb00b6 0x43e0404b867a 0x9c05787b3024a)))))) (q (q (q (q (q (w 0x774018830901c6 0x16c3d7878d1992 0x12c3d8833d0ea6 0x145405381d70066) (w 0xa845674031814e 0x14e2019c1f11792 0x22fc2d9404b8012 0x35449b405b8d96)) (q (w 0xe32053c9390c5a 0x2bf43a589431302 0x174438e40af8a3e 0x2ba06ac0a70c5a) (w 0x25244d9800f1732 0x18b45d18afd1286 0x252446b40af814e 0x2ba092c0a702be))) (q (q (w 0x2be06a81250dba 0x252400780d3126d 0x2bf44d484c300ae 0x56c51d878c81ab) (w 0x18fc1398131001e 0x26fc48c851f0f6a 0x2bc57e8027126a 0x3b44a480d50992)) (q (w 0x14741674125926e 0x49e57e8125015e 0x18d2094c73f0c69 0x1ed426480270886) (w 0x13ac3bc83311232 0x147c1ce88930f82 0x58e06a888b015e 0x1e341af84e50f59)))) (q (q (q (w 0xbd415b87bf185e 0xcc40b185df1606 0x132457e80270f56 0x13ac3bc8533126e) (w 0x224c3e089190f6a 0x222c057851f073a 0x11a2057c12701aa 0x3c4d683c51096)) (q (w 0x2bc1b1815d0f1a 0x252457e8027024e 0x24dc076888b071e 0x1d4a057c1250f5e) (w 0xc4335877919ba 0x182c3d840d5804e 0x185441e4125815e 0x1b8c1e683eb1276))) (q (q (w 0x103400b83c50086 0x159c05784af0812 0x144200bc51d0b5e 0x5c4528703090e) (w 0x1ec401381250f6e 0x115441e4017815e 0x10e20380af0a3a 0x3252092c2eb14e5)) (q (w 0x3d400b87bb0086 0x1ed200bc0af0f62 0x2dd43d5801701aa 0x1ec200bc0af0316) (w 0x5e00b80af091a 0x1032021c7d1193d 0x2b544ce40d5940a 0x57615182a118fe))))) (q (q (q (q (w 0x175a0b1c8ef13e9 0x5ee36781758e7a 0x143a0bec2570479 0x25c41241898992) (w 0x68e5a0850e8343 0x1f543eb8ca30ef9 0x69e0a286fa834b 0x6c642e894b02c9)) (q (w 0xe320d3c1a71029 0x53c291894b08a2 0x6ce012854111ee 0x13602680570301) (w 0x11420dac1d30785 0x6cc64a41b78c12 0x35c088802d0056 0x6f61a78c948377))) (q (q (w 0x104c1c583e90056 0x44401680250012 0x6ec06b846308ba 0x1d7463d850e8223) (w 0x104c1e281a28377 0x20c20d1c025005a 0x1eea0e0c111089a 0x70e0c986850e76)) (q (w 0x2104375851d12c9 0x71608884910206 0x10143d688bb0f19 0x2e4c1758301108a) (w 0x15fc2e683fd071a 0x205c1ef88f9158a 0x1cc22687a1013e 0x35c07681c5165a)))) (q (q (q (w 0x27e08881030382 0x40c04f89870825 0x27e088849101ae 0x1ecc3e084cf0345) (w 0x7165f881a38f6a 0x11040e288af1081 0xefc015834f0382 0x1244012814f071a)) (q (w 0x35c04f8109089a 0x23f40d1409f8222 0x11040848bf11192 0x1fc423980d708c2) (w 0x7060888491013e 0x7163eb87df0a1d 0x7143da80130f81 0x1ec0c9880b0e06))) (q (q (w 0x143c00f8412838b 0x3c3ae8c7b07be 0xd6c1b087a1038a 0x7540c0401f88c2) (w 0x143c3b987c88303 0x7145d587b4838b 0x110465e880b0e06 0x1e8436b800e838b)) (q (w 0x23243d9801f038a 0x60200fc78d0fe2 0xf7c209804f0092 0x60642281b9001e) (w 0x60400f88fd1191 0x118407681c10206 0x1fc4239847701ae 0x7e0888491013e))))))))) (q (q (q (q (q (q (q (q (w 0x60608880d7100d 0x60408484410345 0x15cc32041a381ae 0x68c0388aa516d6) (w 0x42401284250826 0x11cc06b84610302 0x444248809f0fe2 0x2a9c0138af9003e)) (q (w 0x7e0888491003e 0x22fc0c98bed0f39 0x143c38687070d12 0x231c27681b9030e) (w 0x16140fc820303e2 0x13142bf894b0992 0x14441a85210f42 0xf6c3f986d7009e))) (q (q (w 0x20c400788f700e6 0x112c47b8025158a 0x35c076801f15fa 0x327a00fc1110922) (w 0x60657c809f96d6 0x44400f8afd0a46 0x61c5978042830f 0x44457e85230922)) (q (w 0xf740c04043803e 0x2bf400f85230086 0xc8418f40438222 0x1ecc0d387aa8303) (w 0xf141ae8845030f 0x2dc40d1cb2f06c2 0x81a0dcc4250a46 0x2d5c21281b90346)))) (q (q (q (w 0x6e65b882068347 0xd320e0c02b06c2 0x6e40e0818706ba 0x104c1e28057036a) (w 0x4240d188c9011e 0x11040768b570056 0x7c29180d70f1a 0x12443f8847308ee)) (q (w 0x104a02bc0430222 0x15c04f40498092 0x15e00f81110a46 0x27e0fc881d0ea5) (w 0x1a141a388bf03bd 0x1cc0288193063e 0x27c29f81b10a86 0x2dc42e9835b080a))) (q (q (w 0x113456283610f42 0x240848153036a 0x7c3c6805701ae 0x27e07681110922) (w 0x1ec3e085870385 0x1ee43d0826f0526 0x1d4c1b088410f76 0x3b40a981b5013e)) (q (w 0x1134562878d003e 0x35c00481090222 0x23943da409f80ae 0x64c46181879016) (w 0x1d4c420807b04de 0x80a0d1c3610f42 0xf04097821d06c2 0x4be00481650362))))) (q (q (q (q (w 0x1d8442c85d30301 0x26402881a516e2 0x240f4812f00e6 0x4be1ad844d158a) (w 0x68c097804f0a05 0x10c076809f1062 0x124402b844d0f1a 0x35c00481090222)) (q (w 0x80c5ee853e813f 0x7cc0d18361028e 0x2b1400480eb1062 0x30843a940eb889a) (w 0x1e84190833b0f5a 0x1941bf8048825f 0x54c1b0812f030a 0x27c08c80eb1062))) (q (q (w 0x1e34021849101da 0x4240888057089a 0xc7a024c0d70012 0x245402580590ba6) (w 0xd1c1b088af1082 0xfec1c684fd077e 0x64a025c153089a 0x13240258073030e)) (q (w 0x1962f389268097 0x3b4024804b0d65 0x15c226878d0086 0x1dcc3d940498222) (w 0x1324025c4410f56 0x3ae02187b2813f 0x4663fd87a70e21 0x1eec2db82930ea5)))) (q (q (q (w 0x1d7c0fc8b7d0a86 0x2102097c91500e6 0x133c09787c104de 0x1aa459787a10232) (w 0x69c34283c5117e 0x3ac3d58831102a 0x12c2268ac50882 0x1e3402b8049013e)) (q (w 0x444248801f0086 0x1bba024c02701da 0x124406b800f004a 0x444024801f0086) (w 0x9648a8c9e803f 0x108c1be803103cd 0x10c31380708087 0x11d451281030a2e))) (q (q (w 0x106c4438acb089a 0x4442488a510826 0x1c42264043803e 0x126088801f110e) (w 0x11cc423811f0a2d 0x124443844b089a 0x24084801f0222 0x248a00fc0d70086)) (q (w 0x10e00f888708e6 0x12628886f3091d 0x1ed2025c4bb173d 0xc1c3e040578086) (w 0x12cc28884cf0942 0x2caa04fc6fd10c6 0x1d4c04f86cd119e 0x3c1ee87b3084a)))))) (q (q (q (q (q (w 0x35c2208407020e 0xfa204fc3c5003e 0xb4562814f036e 0x1ec408688eb0136) (w 0x15c00f80d7013e 0xb40a78482813f 0x7c06b810d0136 0x124420086268137)) (q (w 0x27c175871f0136 0xb40de409b8f5a 0xf6c06b810d08c6 0x237404d83df15f2) (w 0x26e00f809b07be 0x27e00f81071449 0x1eb4075c5e10f7d 0x2e4c088c7bb0207))) (q (q (w 0xd943d08203043a 0x349c29185cd02ca 0x306208cc0970362 0x22bc3e089130e12) (w 0x210441883bf0ea2 0x11341c68365193e 0x1ee43d987bb193e 0xf741ef83d30232)) (q (w 0x15c00f8107013e 0x6cc46840578136 0x434016802b192a 0x26e02b88eb01ae) (w 0x27e1c583cf08b9 0x26c1ed84630379 0x15c086802b005a 0x15e00f835f01ae)))) (q (q (q (w 0x7c02b83df1211 0x436313883c8137 0x1344175832705a5 0x4343da87790f56) (w 0x65c02687ad0f66 0x11dc23a835f06c6 0x10c231845d07d2 0x15c080809f0096)) (q (w 0x2b8c04d80d7003e 0x7c06b805701fe 0x35c4478b6d0097 0x684209404d803e) (w 0x664025841280af 0x56c465804d003e 0x13600f80d7009a 0x7cc52085b90bf1))) (q (q (w 0x1c0466182c5120e 0x1474453800f048e 0x143a04dc3891336 0x1f042678587124a) (w 0x267413787b50f76 0x26c41d87b30f72 0x11741c48475075a 0xb43d88b9f08c6)) (q (w 0x12c02180d70922 0x35c02b402d809a 0x9c00f804b005a 0x124a016cae7003f) (w 0x1dc0bf4043803e 0x1f040138c308097 0x1363da87ab0f66 0x1de07680578f1a))))) (q (q (q (q (w 0x1764f381d500b9 0x18204fca610cc9 0x1a1c054819102da 0x50413d40618cda) (w 0x19a438980610d56 0x162c2c486db070a 0x84423585b50b6e 0xe8400a40618526)) (q (w 0x644055801b0182 0x19bc08a827b0326 0x18439686ad0d12 0x5614985110a1e) (w 0x195434d852b03f5 0x16dc00d80c1041e 0x9ec0c981910156 0x1ab4344866f117e))) (q (q (w 0xa4c00a870d0e0e 0x1aac33680a8802b 0x8d442886c5007e 0x5603980150526) (w 0xfe4df801f16f5 0x18624a80ed1475 0xd3a054c5e90719 0x132403040ab83fe)) (q (w 0x3fe1938cd880c3 0x4361ea896d0985 0xf9444385e917b9 0x22a45f48b890b32) (w 0x25c416e831b03ee 0x2ad410f8afb176a 0xd3c28e800b0012 0x26ec13282b4822b)))) (q (q (q (w 0x2ad428e83890e02 0xe3421382b48233 0x45408c845d07e2 0xe3208ac0090016) (w 0x155c46285e907e6 0x87c28e81150042 0x24b208ac34f156a 0xd8414089511712)) (q (w 0x14744b28ab5069e 0x114c34b411f822a 0x221c1328bdd025f 0x50610f800f07ca) (w 0x344b8811908b9 0xa044cd8b890282 0x259455a834f06c2 0x45608f81150a3a))) (q (q (w 0x45428e8b891239 0x1c044dd86968233 0x10fa08fc51d0232 0x1594017800f07be) (w 0x14742d681f1105a 0xf9400483a8805f 0x114c226802f0842 0x4545c4899b17d2)) (q (w 0x47c28e81190712 0x1ba440487ae805f 0x1e3432481930d0a 0x145c1b180ed033e) (w 0xea44b887a1092a 0x28bc4bd8555167e 0x2fa41c78b910842 0x4545c4899b078a))))))) (q (q (q (q (q (q (w 0x46438086dd0712 0xbc2f8851d15f6 0x3ec4b84141823e 0x5042d681f10aca) (w 0x4641c48b8917d2 0xbe017811f0a3a 0xbc006841107c9 0x147408a8b891336)) (q (w 0x10444ac8356805f 0x1f6428b8379062a 0x23ec2ce85ed0c8a 0x46438086dd005e) (w 0x45428e8be91336 0x7942f68952805f 0xee421c838d0e5e 0x1d0207dc5170fb2))) (q (q (w 0x3ec36e86390006 0x2534229809a81f7 0xe6c1c688890bda 0x147418d80fb074a) (w 0x166c2ca802f0aee 0x1c0448e409b822a 0x45428e859b0136 0x3ee443855c8137)) (q (w 0x26e28e809b0ece 0x26c207dc51d01f5 0x229c07d838b0822 0x254207dc1150a3a) (w 0x24ec21081af0636 0x14741c4838b0e02 0xbc07d85770136 0x14740f98a40822b)))) (q (q (q (w 0x2a5c2b24119858a 0x2b6c07d41198232 0x238c49d411f822a 0x3ec2bb809b070e) (w 0xbe08f8115005e 0x26e04181430321 0x9ba07dc0ef1571 0x11c37041158006)) (q (w 0x25a4060801d0766 0x2245c6857109e2 0x63c4068370803b 0x47e40c8190808f) (w 0x5064ee83db1a5d 0x53e2628b3902c1 0x1e820a9c94f031d 0x6a43c84161933e))) (q (q (w 0x5960d5876b0eae 0x229a0b6ca5b0719 0x1fdc0b6859b07e6 0x16443e1417f8a3a) (w 0x60628e800d08b2 0x46418c81f31951 0x5b41c38b89048e 0x3c28e8971089a)) (q (w 0x5b208cca370302 0x330c08c416d939a 0x14742cb800f07ee 0x229c51b818102da) (w 0x28dc0c0800f00b2 0x16628e816d1712 0x5b41ec88bd0cf9 0x1660bf80590a3a))))) (q (q (q (q (w 0xa0410181f11309 0xddc5da89c10582 0x16400784590586 0x14740b68b89146e) (w 0x4660e38ae080b3 0x5b60c98c67031d 0x5fe37684850a21 0xd3a0c0c4a30a21)) (q (w 0xae51b802b074e 0x3fa0c3c5590519 0x1620cccca710f2 0x219c539419f820a) (w 0x221c21c41a1899e 0x24bc5f285e91262 0x68e0f18301187a 0x3ca0d2c18b0c41))) (q (q (w 0x19dc00340f3835a 0x2d543234007908a 0x224c22587e11206 0x5541b087a311fe) (w 0xf7448a805506ba 0x920d3c0990012 0xa12012c09907ba 0x7d410285ad0b76)) (q (w 0x15fc24b82c503e6 0x24641fd851f0a0e 0x69c01289a9014e 0x34004805502aa) (w 0xf7448a83610f46 0x2641ee8b6d0132 0x69e228846c804b 0x1eb20d4c7b10c12)))) (q (q (q (w 0x6a441881ab9a1a 0x264012864d165e 0x56c48283dd0012 0x6a61ae815f02aa) (w 0x69c42183bb097d 0x193459781a9158a 0xf740048099004a 0xff410489748353)) (q (w 0x6a444982df1256 0x941ee80990f46 0x1ec441d835d02b6 0x1b9c3da41a9804a) (w 0x1ee43d587790f82 0x1ec401481a8835b 0x1541ee80990c9a 0x2645b680250012))) (q (q (w 0xf745b6402587ba 0x15644286948053 0x1d4c3dd80150f71 0x1d4c05287aa802b) (w 0x1ed400a878c8133 0x23c01287a1158a 0x1540138029012e 0xf7426384c508e6)) (q (w 0x13142398ac4802b 0x2aca052c3dd098e 0x1d4c3dd887b0526 0x15fc2c287a1014a) (w 0x1314264801500a2 0xa4047802700aa 0x2ba00ac3dd004a 0x13c3f9895f0a42)))))) (q (q (q (q (q (w 0x29c64a4029802a 0xa428f8051993e 0x262014c01502be 0x1f84562888712ea) (w 0x1e8441e81a71062 0x56c0af8155004a 0x13c48a84130f46 0x1824014801507ba)) (q (w 0x13c01489150f62 0x130a00ac3dd002a 0x1fc13c402595fa 0x140413d4029851e) (w 0x2ab42db852b0a52 0x15623d8758809f 0x23e457877b0a79 0x1e1204cc51d12e1))) (q (q (w 0x20e2052c31110ee 0x31e2053c4cf10d6 0x4144e741a7848e 0xb441da82188353) (w 0x1c0c1b983750a22 0x110c31841af8d8e 0x3c4266846e8363 0xe5c1e38aba8367)) (q (w 0x1c0c452840d0816 0x64c07881b30a1e 0x12a425286890136 0x153c2c985b08367) (w 0x6ba0dbc29b052e 0xdcc2db85b504b6 0x64440586c7036e 0xe1426784b10e26)))) (q (q (q (w 0x102c39585130a1e 0x6cc376870d0e5a 0x16d20d9c4a9094a 0x1bb43968ba90b26) (w 0x45c40a8338836f 0x1a241b9837505da 0x63a0dbc1b70d9e 0x153c09f85b70cfe)) (q (w 0x6dc0f580fb0cae 0x1a2c35a8713072e 0x13342f2847b070a 0x12a425284cf09a2) (w 0x4fe0d980870106 0x32628788750191 0x33606f80cd0d05 0x37e04d80fb031d))) (q (q (w 0x1f042c284cf0361 0x177c11087711792 0x317c4ce8c7f096e 0x21c63841b18f76) (w 0x26e04d8839102a 0x2c0a0dbca870f71 0x29020dcc2c10bd6 0xf5c55b41bd8a3a)) (q (w 0x70e1ff80b88383 0x3a0e2c14b05c9 0x22c428241cb889e 0x39607281b4839b) (w 0x6d622685e91605 0x1aba016c02d1221 0x88c2b140fd81fa 0xa6426781c3113a))))) (q (q (q (q (w 0x9bc011839f0f82 0xd7c3d680270932 0x6740a68b0f0006 0x210404881c7020e) (w 0xd8c3da87b3193e 0x71c083819d029a 0x1eac0078a550122 0xfd4034402386c6)) (q (w 0x41424a406987ca 0x1ee450488b88123 0x2c2c119838d0f82 0x1ed43d78a5b0522) (w 0x1a43d687ab0f66 0x116422780d1193e 0xd7c1b18027092a 0x71c0d483650f42))) (q (q (w 0x46404a80730292 0x1bd2034c023020a 0x1a43dd8091089e 0x26842d540238046) (w 0x1c42df82c50132 0xec05b81f303e2 0xb3c21583bd12ba 0x117a034c493084a)) (q (w 0x12dc07380710096 0xabc2de82a903ee 0x52c00680690172 0x18c17381010dea) (w 0x12e0e380090116 0x71431580711341 0x2a2c504897f0446 0xb1465d80b504ce)))) (q (q (q (w 0x52c00681c70f32 0x1a6173810100c6 0x2e44ae81030f69 0x12c1dc87bb00d2) (w 0xd8c0e380270926 0x22c1b287a106be 0x8c173810100c6 0x24608887b48097)) (q (w 0xec3158225096d 0xefc0908be48077 0x24401d80b900d2 0xd7c1b181c7004e) (w 0x22c00483650f42 0x8c173810100c6 0xabc2de84b680d3 0x71201dc03b0172))) (q (q (w 0x1c4057844d00de 0x12c00f80690076 0x22c004835f038e 0x8c173810100c6) (w 0xcb41c489b28013 0x9bc12688ae8047 0x12e19283728077 0x1a5a034c51d0fb5)) (q (w 0x84c000408b88a2 0xf4405440918316 0x2d640d87ee8153 0x1de205bc4c913a1) (w 0x2e601887b318c2 0x209a068c6090f61 0x1eac3bc80e789a2 0x40e3d887b30f6a)))))))) (q (q (q (q (q (q (w 0x1f3c3fa80e70f11 0x39e3d886050fda 0x5fa00bc0170f5d 0x41e40586890e06) (w 0x1f63a982cd00fa 0x446243848d09e1 0x1f63d78cc900fa 0x10c421589cd0719)) (q (w 0x19c4653875301da 0x1de43d584d110d6 0x1ecc0c5834d0f6a 0xd340738071034a) (w 0x275424a40e78316 0x1a640fd41198f72 0x7444d041218c9e 0x22d43fc844d0216))) (q (q (w 0x1db40fb82a30aaa 0x101c41e806f0bde 0x1ed426784e480df 0x1eb43df87c10652) (w 0x62c03787ab0293 0xd9a037c07101ce 0x1ecc013806f0316 0x39e2c6883c80df)) (q (w 0x1f043dc807512b5 0x51401780e70f5a 0x39e03780710f56 0x62c0738433000d) (w 0x342003c7b300de 0x1c3d7406f807e 0x39e01f883c800f 0x52e3dd8007800e)))) (q (q (q (w 0x16da0bfc03f0f61 0x1f9436d419d835e 0x186c253861f008e 0x25e440584cb099a) (w 0x6be0a288151476 0x144460a80c508cd 0x202c45587030256 0x1ba416b412b8d02)) (q (w 0x2f455f84090646 0x26c36d838f0186 0x12ac253849913f6 0x3b430b86130c36) (w 0x65426684cb035e 0x21cc4ea849a8137 0x14444bb8703071e 0x654266812b0136))) (q (q (w 0x3b402c87b90792 0x20ec3d587bf035e 0x1ecc3da87af107a 0x24c204dc0710296) (w 0x161c39a40bd887a 0x1d4c3bc80bd0f82 0xf240a289c50062 0x1ee43d987af0f56)) (q (w 0x1c0a5809b005e 0x24cc1b8400780e2 0x1e07380068137 0x1eb205ec03f0259) (w 0x143a003c027000e 0x11ec28840c389b2 0x30c17686590257 0x2f0c0868ab68297))))) (q (q (q (q (w 0x656391819c821b 0x262025c6c70096 0x14743a5845109ae 0xe341df85a2835f) (w 0x236a0e1c51d12e6 0x5560aa84c30382 0x1c40e0c0af1079 0x26ca003c007038b)) (q (w 0x1dd20e3c4dd09be 0x1e8414887610f36 0x1344193825483ab 0x776115828483b3) (w 0xdc20ebc1d70c39 0x1ed208dc5850236 0x2b120efc7790062 0x7a628f81e78fee))) (q (q (w 0x1ecc3dc87cd0f5d 0x7ce212875283d7 0x2302003c0071081 0xa6c002420589c2) (w 0x29d460382c9052e 0x202c35d86c70d7e 0x201440a81530d02 0x301a002c1450652)) (q (w 0x27dc25a4207901a 0x82626786811156 0x8ac3d08b8b11d1 0x5a4450827f0642) (w 0x248421b828716b2 0x82e2ca87db174a 0x82c107c43b0e85 0x15440c586090f62)))) (q (q (q (w 0x17cc37a420b800e 0x1dc24a42118c46 0x18243d880778776 0x1c2a882110316) (w 0x16041c6420b8416 0x2f3401981f68423 0x23c42d083fb0436 0x1c5c08a170422)) (q (w 0x148c2a88455041e 0x1bd2019c0070416 0x1dc0b1420f8b02 0x82c2918033041e) (w 0x26c2019c0070316 0x1ac428e809f1506 0x303c2ec81ba80ef 0x1b3440588a510c6))) (q (q (w 0x5741ba87a10d8e 0xbac0c580f9050e 0x1f43d8409f98fe 0x62c3cb86a3013e) (w 0x974003803300ee 0x1c8a019c0070066 0x2cc3a987af0162 0x27e30487b1000e)) (q (w 0x1d4c3d788d51165 0x3443f8838f01f3 0x1c04f86230be6 0x1fec1948812813f) (w 0x1f8c05a875d0ffe 0x29c3d540b58f92 0x58e3e08cc90f66 0x27e019809f016a)))))) (q (q (q (q (q (w 0x2afc22382bb0199 0x1b6c237864b01be 0x32409f84cd0bca 0x6cc2528083010e) (w 0x28240db40b58952 0x328c38787790792 0xec4543887c8193 0x134437484ad0ef2)) (q (w 0x1a1426484cb099a 0xa12066c8151476 0x2ec29b800f047e 0x3340768c710932) (w 0x3240398083010e 0x31b413481f7053e 0x149430780b50ed2 0x12e206fc5590902))) (q (q (w 0x4642208533136e 0x161443984950932 0x25e4566870301da 0x1ecc2a180df1046) (w 0x37e48687ab11aa 0x31c424a80bb08c1 0x25e205dc48101da 0x20c04380bb019a)) (q (w 0x12dc0fb81130192 0x188c2fa84810c1e 0xfec04d40bb8f66 0x166c411870d0d9e) (w 0x2f543b48523016a 0x183c3d980bb0606 0x18ac17584810a4a 0x243431185f3071a)))) (q (q (q (w 0x1eec06f87ab11aa 0x1ebc0198007013e 0x3440c587b506ce 0x125443988688137) (w 0x1ec428780ed0e06 0x51410984cf1862 0x1ed43d587c10f66 0x1324137409b8136)) (q (w 0x4543d8809f904e 0x2d63da87b30f56 0x8543d880590f71 0x3b41948213099e) (w 0x15c3e087af0f76 0x2d43d581450316 0x1c019809b0f66 0xeac0c940338f6a))) (q (q (w 0x1c0c452870d0d12 0xce0198c9e8137 0xca4267832f1a65 0x2d6001826f0f82) (w 0x132405dc26f0f81 0x2d43d88213104e 0x1c01987b30f56 0x1bfc439817a8067)) (q (w 0xce01987b4816b 0x1cb2066c9d90989 0x22414885b7042e 0x444083819281bf) (w 0x4c4360830e820f 0x2bec26182b70bbe 0x12740244111976a 0x4f40c68b130722))))) (q (q (q (w 0xc3a024c083010e 0x1a0455f86bb0592 0x25e40c78047093a 0x2bf42f3875a8233) (w 0x2bf42f38754827b 0xbec3858bc8827f 0x1dc463f815d096e 0x5ee1b381458aa2)) (q (w 0x177c08dc11b1791 0x26740ae832905d6 0xd9c0aec7c118fe 0x1eac003818b02f6) (w 0x63637a875282f7 0x5ec028c52100a1 0x2c4025417b8066 0x5dc59940b1853a))) (w 0x112c23f859d0c4e 0x27cc2f982390486 0xbbc893071a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,995415378846400626),(2,20771499908640615574866232932517011478),(3,136352328269855),(4,1008924524702572689),(9,309514329630070904713856147473),(10,14698537099),(11,71032472504107534267965463),(14,2129905577471137752055272991621151),(15,14161666199),(16,1121530463406276722),(17,75264155653179249926963314),(18,990912328974418034),(19,33),(20,11142189240628413808657),(21,1058472920454586482),(22,14430101705),(23,1058472921126355058),(24,1843357),(25,554663031657942712200563261471),(26,981902930494775367),(27,123708951240861),(28,37783101309053013277933582),(29,1139547610426335346),(31,15503909071),(32,264946977058585738679398121486),(33,118211393142935),(35,19647258430245742634549270),(36,132044015423703737536179402780061512982543),(37,8356649896469834682721456196288544),(38,9298167939325394935830),(39,4169428074853908733966),(40,126458535559283),(41,1040445323980505111),(42,1010265462141119309309181952025),(43,9298167939325395976214),(44,1058472920454709362),(45,1445717610041507888),(46,869295894427836569),(47,9887873682463994781706),(48,66801084579469207219200026),(50,9335174029561080381554),(51,32342123337929554938683409),(52,76473450479741743960539250),(53,76472122120488911333630093),(54,376862),(55,15503843443),(56,2031731),(58,309517350985362219609727647761),(59,75264524660127114785833074),(60,3579082724901046706193),(62,7600707130046829297695),(64,1823983689688825871),(69,1121520566727778418),(71,76473745650164371492618354),(72,58033051464419825246535711),(76,8671010161618616205426),(77,13024369633391685132302),(78,8670956121173276352647),(79,5132066158321401673878184277573663),(80,9334903784441547784225),(81,136904701313136),(82,284754017687187867269845041178),(83,37782510941167465194053646),(84,75264672234066509316030578),(85,8671010155020405497970),(86,8597015966406484033568),(87,14698602610),(88,292662776264108706616614698964160799301649),(89,13577925162666053599376),(90,104883501893118323581214752),(91,66796509210442440751923222),(92,104580385413352038872047647),(93,136903962624114),(94,15503843449),(97,1585335794821341216),(99,2312459644814704246859858249646127),(100,42040892276975268216198140984174002190),(101,4685796232327918636607165634232434),(102,76171182131347190535766170),(103,8154163495452168118320),(104,1753203),(106,827035228702344553284390739982),(108,1139547605325471858),(110,9335174021312260030578),(111,34155991682700713616736287),(113,15100780659),(114,66498779098929819039178891),(115,16644890831),(117,9150094020648506875936),(121,3579060206901097914393),(123,2535581007246501266555069062701070),(124,65894058065304358582747167),(125,1841989291702673418),(126,118207768846450),(127,11584848044704326213661),(129,67707889642707956455964703),(131,3579060206900091281422),(133,9335020892325443477618),(134,581898317464849825274986209434),(135,4612203982417885093917),(136,4584369330238999902557572564484155),(138,9335174017465445892210),(140,1260124147732241609861770687863587571042041878),(141,41377110001501482094820368448185892896),(142,9187559539076864008306),(143,19647110820264355939172366),(144,3763315956463528132614),(145,9335174018563480723570),(146,11806749441829015871520),(147,129207314866290),(148,1878069771875614780),(149,15054128484547243016217),(150,1753209),(151,1121520566324584562),(158,76473745654661923806494834),(159,76473745605122327905419378),(160,9298240006267967594703),(162,9335174030110903238831),(163,136901345615986),(164,76171477229694073698738208),(165,7139717694814058793411867662614553),(167,66499000662538279307149450),(168,120407060603014),(169,18136064199188913963876374),(170,8117553798961519894667),(172,120407194820742),(174,623997044324473740468840521760),(176,9187537021624724111406),(177,623987673857896962909553295391),(178,864778000075456545),(179,64985297241889629805297678),(180,1139543212648104124),(181,309519165923793816569373777949),(182,122414291183444772564230166),(185,58034269075629479643316253),(186,1020159315623764066093530308640),(187,5132066194895909281285386630856890),(188,123707541659735),(189,4888615373884416520144906304618527),(190,10994750418568285085706),(191,15503843414),(192,1585320400987095065),(195,1121523315238051975),(196,193528878342176),(198,16174972944),(202,8356649896469834682721455458058272),(204,29318849468124207614500886),(206,68462706006797076615730131380839219232),(207,8671010164365583343730),(208,37782510941170765541081120),(209,9187559536325937012850),(210,981886983817388059),(211,1062978719373975691),(212,120410952949907),(213,76171182126824896995655712),(214,76170960720856715658928159),(215,8671010166568230797426),(216,5050891977641463437409716924014624),(218,1121514519010885746),(220,1121511768084078706),(222,8671014676762310541426),(223,1008911880251703329),(224,16644792434),(225,626468692793686946597150769266),(226,2031835),(227,8523409193480704680050),(229,968391032034115718),(230,1292576528462635039),(232,968389380619354264),(234,76473413541186253917397016),(235,139103321694361),(236,29319808766378283138105373),(237,37781108803955435071840278),(238,792729752825872427),(239,786460),(243,9335137993066473447538),(244,76473450475237594376036466),(245,12766200861180406939674),(246,13356510121307851415599),(247,222104838832168),(249,16174931984),(254,1121523314097250473),(256,8892371096552592826482),(258,9335110970919221911666),(259,10588940040805330313248),(260,86748360332910008484978714),(263,1139547611097522321),(265,37782510941182860168790047),(267,130868618266211813188427790),(275,14228774928),(276,1040455772226838663),(284,1139547609620979900),(285,32038452888361113923944458),(288,8670987641972487217325),(293,8707921672960638042284),(296,616562451916671906465533198450),(300,2312459644815663563120083462258719),(302,1121528813869736050),(308,127008022667399),(309,37783101309038718284587040),(311,139104932823154),(312,37782326473739374294351901),(313,1058466322848080019),(315,11142342363015744405542),(321,86446239720617418101612566),(330,1121514519010951282),(338,990912328974844018),(339,139104932995265),(342,128655343083563),(344,3579082717203458818077),(350,1085493969134739570),(351,1139547610090717298),(353,1017931725836279922),(355,1035946126091075698),(357,1139540463197946044),(359,126458267320526),(362,7707625170669437038695704552898632),(367,9335174030109292626078),(372,9335070435223637811314),(375,9187577554025263587538),(377,36574175444388092030746649),(380,105563720744993),(383,136904701386921),(387,139104932995150),(389,1040455773166362759),(390,11585037196439035723823),(393,14020088509750529499165),(395,1139539913039519931),(405,11585073224685896048666),(407,1032479775902164654429017956383),(414,15100780689),(415,309519165923766780676683456544),(423,1058472919313989746),(437,34155991763780351524462624),(445,121510196109427),(448,2821383229397899311282636729155942239196946584),(450,216059672625224),(457,1504258906229694478),(458,76171181910603728249290784),(469,1504320478343520270),(477,9298280541963484291187),(485,37781108803955435071840270),(503,15200626076826045120544),(508,1581102),(513,616566683415326501548518932595),(514,1080969473349263407),(519,1085496717980688557),(522,1139539363686375538),(527,9298280541963685331113),(541,123159598186640),(543,71032952232058840738758770),(550,118211795902578),(552,120410819158130),(556,118211661160562),(557,120410684416114),(564,1531950),(568,15101231182),(573,1837521980254421017),(581,747788326361744865268194467854),(598,36271058496239748084465688),(603,1121523863450353816),(606,121510397894811),(619,1058472916428152946),(626,37783396411922745173442592),(629,121510733349021),(631,1139547610426384498),(633,1139547610761625714),(634,19647258389713345988214801),(636,1139527816330846322),(642,1504245710949048351),(649,1585320401255899168),(654,129208120270962),(656,15436898419),(657,15705333875),(662,2914918847612801171470),(669,76171514199766513923932334),(674,36574175471421786570489870),(677,10551803340134145040398),(678,1445724207446843440),(685,8117553796213009211526),(687,1085494518957547689),(693,14508844018487257410486286),(695,14508844018487257410486289),(702,124836680667673518697349151),(710,9335137995815923671154),(713,37480722275694266527842348),(719,1058458625931436205),(724,1032495794575179479080858001434),(736,8302003195060381950066),(739,940939013525403965817992208413),(741,9187564045425672847533),(742,134705409843314),(743,134705409581170),(746,623995533130323776481479319666),(749,1139547608614240440),(750,15237492522483032907790),(752,4464621025926280765472),(753,1040455772629491847),(755,139104933027954),(756,136905641074802),(767,37783101309056312685330464),(774,1765477032278147158),(776,1139547608681250930),(778,1139547610694828146),(786,1121530463137374361),(790,1017933926738837618),(795,1121528264047370354),(797,70730278001249820706267283),(808,34153888587224431340994577),(809,5111761502069282085085691826634816),(811,224851335921670),(813,4169450585156269498400),(814,132506251952285),(815,96718677764131256539545629),(816,37782916774058281973399612),(817,139103321989265),(819,3318029),(821,123709756219537),(828,3416349),(829,136904701452472),(836,3547423),(838,216057524879400),(839,3186983),(840,1139547609016713330),(841,3219811),(846,3350823),(847,4169432591649756012561),(849,1139547611097522290),(850,19647258394225192691089440),(852,3481903),(856,1121525515335147634),(860,3383611),(861,3416379),(865,26296350451642499535708185),(866,11142342353119804121105),(871,3547457),(872,11585118278274758623261),(874,4169450585156269506592),(882,8633778867208884707359),(884,3481935),(888,139104932823221),(890,16174973073),(891,13356005721448725102666),(892,27808651527870649867649038),(896,124259109585010),(900,3023201),(903,2914918847612801204238),(906,36271648864107700828045351),(908,34156139382775536758947882),(909,3416427),(911,136352327991353),(915,131945757810735),(921,1842040971433844776),(924,15680295474736128606282),(927,3416445),(929,1135044010866016371),(930,139103321710737),(931,1121523314298445958),(932,3383659),(933,1017933926604423282),(935,1139547610761887858),(940,12987070831177367224352),(945,37782879903088132489469969),(946,139104932995297),(951,136905372278937),(952,1139547611097522345),(955,15975173127648921772049),(957,139104932405362),(959,1139547611097522401),(960,32342123337914710390685710),(963,71032730763038616022532234),(967,954876932133216271),(970,1013430327111688306),(973,139103321661585),(975,1139547611365908687),(978,9335174029561348718773),(990,940939013525403961419945697309),(995,1504311682250694687),(997,1657456617153757288),(1000,1040455773166624942),(1011,1139539913509404845),(1012,1058470171138973835),(1013,105565599809583),(1019,1139534964968824946),(1025,1121520566459342962),(1028,12322780866295170981919),(1029,3383583),(1031,1058472917434515565),(1032,1058466873409683663),(1033,34155069282443883503108113),(1034,10551947470165694996502),(1039,13577366650333239451695),(1040,3383599),(1041,1585320401054474271),(1043,29319845736439718850330655),(1044,66497856833785376866967579),(1046,9150666051479267508390),(1047,1139534414541709485),(1048,14228775057),(1049,11806425149669892284448),(1051,118210788794503),(1054,2031830),(1056,2031846),(1057,9298280541963484373107),(1060,4206091864026900660242),(1061,23879015370789649801011222),(1066,139104596893867),(1067,19647258443765338347929626),(1068,19647258394216945615552526),(1071,14462787817083144306712),(1073,3514721),(1074,9187537021627811831922),(1078,623994324019996184319509495980),(1079,792352958149339777467081490464),(1081,3383643),(1085,193529079627808),(1087,9298240006267967209642),(1088,87421711769734),(1089,119853948723275),(1090,123709890977999),(1091,15101231311),(1092,139103322218696),(1094,34154552733070276633559054),(1096,1589876225336541216),(1097,139103053766856),(1098,128105185640615),(1099,9187564045425672831090),(1100,12766097227253968789533),(1101,139104932528242),(1103,1139547610090455154),(1105,19647258394225192422604814),(1106,3383631),(1108,1058470170803470504),(1109,3416411),(1111,139104932921458),(1115,71335294236808805858263178),(1117,19647110820264355939139598),(1119,3481969),(1122,9187537018878160076914),(1126,9335137985368885264541),(1129,1139543212648308850),(1130,119859249930267),(1135,98967926169768),(1136,1855518784631537696),(1139,32340684347767820887670790),(1140,19647258394225192691040270),(1143,1135044011469906035),(1145,132505379922124),(1146,9187564045424867795058),(1152,123709756276881),(1153,139104060407989),(1155,103916332540050),(1157,123709756661920),(1158,1040451375120064627),(1159,777500097263769101223275757627),(1163,968390482010407062),(1164,123709890977992),(1165,968389382498762887),(1171,1121530463741853896),(1172,986399381619105906),(1173,76473745650166570851860680),(1176,15101231249),(1179,120410952876146),(1182,1121520564580032626),(1183,79167991570447),(1185,120410617782426),(1187,1135044010866090099),(1189,15503794342),(1193,76473561092630749182853276),(1195,11806479192865420607517),(1200,1139534962686836850),(1201,32342344752912628957028366),(1202,1040455772025503878),(1205,10551803340134145040406),(1207,1121511768487010418),(1208,1017928976990093426),(1209,1139539913509396685),(1212,3579064684661128249366),(1214,8670987639222433071242),(1217,1139534963089514610),(1220,14430126215),(1221,1032495794575179479632694444058),(1222,1139547609687883890),(1223,1035946125889749192),(1224,8338910223695174844530),(1225,136904701657257),(1226,1121498023584923801),(1227,1139547610694869106),(1228,8560329705974331457736),(1230,136905574195431),(1232,1139528917520367730),(1233,1013428127551111282),(1234,1058466873409683661),(1235,8634067138824910782578),(1237,9335174026808475754610),(1239,9003002017000365203609),(1242,118208171499634),(1244,8670983144970466771151),(1245,1121525513992953970),(1246,98416425255046),(1249,10551893412126692425745),(1250,2914918847612801204241),(1251,1053963273782313166),(1252,1121528813870391410),(1253,1139547607003398258),(1257,4612208486017445355549),(1259,1139544860908806301),(1261,29319808725842586815954973),(1263,14428987415),(1269,1657393389933256808),(1271,120960977551387),(1272,1022604971449958754996294475818),(1276,16711065657),(1280,37783211917454912755327005),(1284,139103053611165),(1289,1085494518957662409),(1291,1121523315976626377),(1299,1085496717980950733),(1302,1058466873409265803),(1305,127008761258150),(1307,127008022642823),(1309,3579082699059637731350),(1315,113260301246479),(1316,120960977158219),(1318,139100906021032),(1321,5050916748228279694518374927663136),(1322,127008022716551),(1323,118211392823431),(1326,1121523866068074670),(1327,1058466323184050376),(1328,1085496717980852429),(1329,1121523315976560841),(1334,1139539913106604205),(1335,136904768495769),(1336,1121528813870399662),(1337,11806479192865622130720),(1340,19109254895859496708051656836041007114),(1341,162179173138438),(1342,75264192600716640523985070),(1348,1139547611097555113),(1351,5050916748228279694518374927654944),(1352,34156139337732941200875552),(1358,117657944973335),(1367,75264524669136513130995919),(1370,1058473471284658290),(1371,986399382491603098),(1375,1842034374364004401),(1378,16174973135),(1382,4169450606599229603872),(1383,9187564043226314031272),(1388,136904701190297),(1397,139104932528309),(1406,120410953375858),(1408,129755929460842),(1409,134154512908402),(1411,136349642924089),(1413,37782510941170765541015584),(1415,118211392749703),(1418,11806479192865420779552),(1420,1747432393037717551),(1422,1824007878944710662),(1425,1139547609218121885),(1428,76167639734914062353915951),(1429,1302574),(1432,990912328102273181),(1436,120960977551507),(1437,1139544860908757149),(1438,1581086),(1445,10551947455322220896270),(1446,1040448076048335047),(1448,309519165923766777377276010522),(1451,118210788909194),(1459,11806208973588706598929),(1463,1040449725651321031),(1466,117658348617751),(1468,72543814313632103021019278),(1476,129207784546474),(1477,927828394320977935),(1479,12987070831177165439005),(1484,1058466323049701515),(1487,995415378779332754),(1488,1139539913509134509),(1489,102816350888050),(1491,139104060121269),(1494,9298172442926768193692),(1498,124258908258418),(1500,968389379210018962),(1508,1121528814205984944),(1512,86441553765684210439553055),(1514,1121523315976298665),(1515,116010960453811),(1517,1121524415823773900),(1519,131955691208848),(1520,1049465171444646094),(1521,8634058125027780444298),(1523,1121514518809747640),(1524,1062978720179241074),(1525,129758144315435),(1529,4169432588352093552672),(1537,29319845682374531277381654),(1539,11806425149670160719904),(1540,23878056036510077672480790),(1541,2398328957001978265617),(1542,10551749296938616569873),(1544,1837537373954220104),(1545,1058470171944280203),(1548,1585335794821455904),(1550,1139539912234213546),(1551,1085496716705767594),(1552,2398346971400487747601),(1559,4612122900030191558685),(1560,37782510941167465194053654),(1562,12765583798204147130397),(1574,842271545871089778),(1580,1121528813870096557),(1586,102816485367922),(1588,1884247),(1589,10551893420373096783894),(1593,23878683284360327426474001),(1595,1657386792527601711),(1599,136905372786872),(1604,139104932765880),(1606,1121528812595151032),(1610,1884374),(1612,9335110971468507898056),(1615,1884275),(1619,10551974491763392094230),(1633,1058470170803527819),(1636,113259361591311),(1639,10551947454772330766350),(1641,15237573604870793191453),(1650,32342344752912630836101149),(1651,981871590654828571),(1656,1139531116342124698),(1665,990912328303599755),(1678,94909310753730187271462938),(1689,228704928890912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29b4007818703ed 0xf540d389031672 0x148c44981770b36 0x7dc2ce81a6830f) (w 0x14fc0fe85f516ae 0x61c2ab839d0c46 0x5da0c3c52306ce 0x10220d3c973142e)) (q (w 0x22942b4818f13be 0x12c36a88571016 0x1a3423d885e8367 0x11c4bc82b9157e) (w 0x66614d81330332 0x6441958a7901fd 0x21bc363880b0d72 0xa1429b862b05d6))) (q (q (w 0x115c007803d011a 0x66407684950932 0x1de409981b30536 0x191c190835504c2) (w 0x1ac127829f0b4a 0x24ac1f586f103ee 0x2f541858a171126 0x14943dd80b10ea6)) (q (w 0x61c0d387b90c1e 0x12a01ec0070316 0x1e8414880890bba 0x61c0d387b9007a) (w 0x1c30787af0f76 0x2cea01ec5250316 0xf43d5406b8bea 0x144068803302f6)))) (q (q (q (w 0x11e42ad403d8066 0x112c17784951312 0x2345ed8742811b 0x24c0ee8152811b) (w 0x55455b800f0262 0x35c0cc877909d6 0x124c143829701da 0x14d429983950932)) (q (w 0xfac1ea87430a86 0x183c04683870716 0x1eac3e083290f76 0x1eec05887530a46) (w 0x183c29287ab0f5e 0xed426a87148127 0x74451858f0a1e 0x37c148865b0136))) (q (q (w 0x7619484810112 0x125406989430869 0x34e609800f08ae 0x18ec08480e507cd) (w 0xe3422584950982 0x27e431940d789d6 0x1c94367873f14e6 0x1d0c2a189eb0e5a)) (q (w 0x35c1c585870652 0x34c3dc81ad02a2 0x1e840498a170616 0x1eec0588753003a) (w 0x183c3d787ab0f82 0x149401e817b0066 0x144068818b000e 0x2bc019401d8066))))) (q (q (q (q (w 0x97403e403d803a 0xf43d88007003a 0x1b3c092862880a3 0x1444566870d0a86) (w 0x17340248119090e 0x135426c89c70882 0x161c2ff86d50992 0x1f04194851d0f72)) (q (w 0x41c3d587bb0076 0x1c1203ec7af0f62 0x175428785df0252 0x135c26140938992) (w 0xf5446240b192e2 0x116c0078229071a 0x304c0d780930162 0x2f543d587c10652))) (q (q (w 0x150c1d789988127 0x121c32b8acd1822 0x1104024811901ea 0x132426a84d90222) (w 0x1ee42c385ff0daa 0xec3e083290126 0x20c04387ab0f76 0x1ec40838a470f42)) (q (w 0x14403e818b0f5e 0x1c00e8033007a 0x1260578c94807b 0x1ee4028c25907f1) (w 0x1ecc3d787ab00fb 0x14940388087805e 0x2c60f289008127 0x9c2049c1c50125)))) (q (q (q (w 0x34e4e984d30b8a 0x34c3e0866301f1 0x125424c8441071e 0x1ec407187790f66) (w 0xd206bc7ab0c12 0x198c15380f917be 0x22ac39f85c70f82 0x3b414186810d76)) (q (w 0x1de430487b101ae 0x24c07187b30f56 0x8a01ac525010e 0x18ca011cafd0f2a) (w 0x54c2ef822b101e 0xcc428e80170042 0x1cfc35d81331a3a 0x62c523854b0d02))) (q (q (w 0x1f02043c7ab0ef2 0x5e404380d789de 0xd743d080230f62 0x2c02011c0350126) (w 0x161438783c50ad2 0x17140a986330456 0x1de409983cb0662 0x16745f5408781c6)) (q (w 0x7dc36282ad078a 0x1eec37887a1138a 0xbfc15384e106ba 0x1d4c4e186850d52) (w 0x38c3bc81330162 0xeac04340df8f56 0x18243d880df0f82 0x1a04342873f0dd2)))))) (q (q (q (q (q (w 0x4cc3a98cc91386 0x1ebc3d587790162 0x24c01a802301c6 0x15c4cb807c8047) (w 0x1ecc3d785250316 0x149402840358f56 0x1e843e3896480a3 0x1ee4015851d06ba)) (q (w 0x1ba401a883d00a2 0x1ebc3d988150d0a 0x16403e40358f56 0x1ebc3d9852500a3) (w 0x226c3e0407d8f56 0x2dd410983010127 0x1ed40c5807d0f62 0xd407687ab0f66))) (q (q (w 0x14441e407d8046 0x149401a80ed00fa 0x1eac3d787b30046 0x1e840e68bd0806b) (w 0x1ecc24c838f06ba 0x1ac0fb40518f5e 0xd743d080890192 0x28ec26484d10ef2)) (q (w 0x243402880ed00ae 0x1c417f86090f62 0x1ecc3d788d50f56 0x8c0c580350f6a) (w 0x20244498a48806b 0x2dba028c38f073a 0x15e24a84990896 0x642035c1ff03ed)))) (q (q (q (w 0x143c34484c913de 0x291c282809b0dda 0x3c1eb835d0f42 0x126424a838f08ae) (w 0x1ebc0c58a3700ae 0xd407680d100fb 0x422058c0230f6a 0x1b7c08983970022)) (q (w 0x124c1c284ad08ae 0x102c1c783b107da 0x1444374846b0a0a 0x31ac04d86850a1e) (w 0x1f41ae87a1148e 0xd4292818b0902 0x1ed4038860f0f5e 0x4606880b10046))) (q (q (w 0xd743d08a47020d 0x1ebc00880af0f62 0x62c01180350f6a 0x8e0f1890a8023) (w 0x4201ac30100b9 0x8c3da405d80de 0x1f607380108047 0xd601a855914dd)) (q (w 0x1f204dc5e90c4d 0x2e3c0494035806a 0x1c0c0118779090e 0xd43bc854b1016) (w 0x1eac008835d0f1e 0x2dd4180809b0f62 0x8e02e807d0316 0x2c61808c7f0345))))) (q (q (q (q (w 0x2c43da82130125 0x2dd418080230f66 0x1eac02e818b0f62 0x8e008803f00fa) (w 0x177c26d83310c69 0x1cfc01d86270f82 0xd43bc8ca70d02 0x1eac03e80230602)) (q (w 0x139c261403580ba 0x63c3c7813108a2 0x60438686890326 0x1de409989788127) (w 0xd43b484a30126 0xd743d880230f56 0x194201ac01100ba 0x53c3a983db055a))) (q (q (w 0x24643dd87690846 0xdc20d84210162 0xd743d080350f6a 0x174008818b002a) (w 0x48a01ac02300fa 0x209c08187c10992 0x1ec43d585090426 0x1ef406b40938f66)) (q (w 0xdc01787790f72 0x22ac39f80930f6a 0x1ecc40a86810d76 0x1eac02e8011006a) (w 0x4401f802300fa 0x154c2af81bc8023 0x7c4de8bb48047 0x210c1dd8810806b)))) (q (q (q (w 0x8e28e8022806f 0x327c008c0270021 0x1f602488d480bb 0x2ea049c0110091) (w 0x62c5238003014e 0x1f02053c8410f66 0x2c64208209011e 0x29c0588c0d044d)) (q (w 0x1ecc0768841052a 0x1743d0807d0126 0x32541ae80110f6a 0x18413740938022) (w 0x29c058801f009a 0x210464a80af0f66 0x17403e8093031e 0x441ae87a10f6a))) (q (q (w 0x1bd40b1404d804e 0x21041538295158a 0x440268c9f015e 0x9c3da8011192a) (w 0x10c48b404d8f56 0x53a021c38d0732 0x13400a8031110a 0x210203ec3db0316)) (q (w 0x22643e040938346 0x1a0406e84951156 0x268c5ba40a79082 0x1340c580ed0126) (w 0x18d2049c01100ba 0x1f042ef833109a6 0x1cfc01680dd124e 0xa0c3408841192a))))))) (q (q (q (q (q (q (w 0x24c01887b30ef2 0x134008805d00fa 0x29c5e8407d8f56 0x134008835d0f42) (w 0x1ecc3bc87af192a 0x3b402e80170062 0x4403e87ab009a 0x4402e8048802f)) (q (w 0x134c4dd898a8127 0x1de416786810662 0xc446a88150f82 0x210464a87b301ba) (w 0x1f400b809300ba 0x5e3d5804d0022 0x4403ec2bd1929 0x9c02e8017009a))) (q (q (w 0x176018804c802f 0x1f042698b5107f1 0x1ee43d980dd0ef2 0x327c42087bb0f56) (w 0x69400b8011009a 0x1eba008c09300ba 0x10cc02640a78dca 0x33243c040b18022)) (q (w 0x2c43dc87b30f5e 0x44210805d034a 0x9c00b804d0126 0x14ac13d4011967a) (w 0x1a7c149807f002f 0x227c5eb82be809b 0xf6c00a814e80bb 0x9d41014093910a)))) (q (q (q (w 0x2ee12087a08163 0x2972064c275112d 0x9d453840dd84ea 0x38e13a897c81bf) (w 0x2b3a072c27512c9 0x9d412540f584ea 0x3fe13a853a81f3 0x1e82081cbd50f41)) (q (w 0x1fa43d041118616 0x48e13a87d08233 0x1e1a065c2750195 0x2743d0412584ea) (w 0x4a62f187a0813b 0x22da0a7c2750379 0x9d453e415184ea 0x58e13a81d482ab))) (q (q (w 0x1e82011c2750045 0x5743d04145828a 0x5e62ab85da82bb 0x221a0bdc4a302fd) (w 0x43c069417f88a2 0x43e0bf881081a7 0x4fe137813f0005 0x2b120bfc407060d)) (q (w 0xe8c41b4181852a 0x23bc557838c8317 0x14840bf83db0af2 0x3c13984948333) (w 0x27600a809d0896 0x15ec1e285850cc1 0x1b1c0ba41a38b06 0x26c64641758d72))))) (q (q (q (q (w 0x26c17581a08137 0x1640cf80ca8137 0x18aa065c51d0056 0x28b40a8417982f2) (w 0x166c27483d50c8e 0x67e14885b282a3 0x7da0d0cba715d5 0x13843f389930de2)) (q (w 0x69e2678a8e834b 0x6b663f8ad91329 0x6ce08083bb0929 0x1eb20dbc5850b69) (w 0x2a446241bb8022 0x2ec1c640a98042 0xd402c812f04a2 0x5840948119001e))) (q (q (w 0xd628e8a630282 0x3409781250719 0x3e62d680f88177 0xb1422e81f50716) (w 0xd405d80991322 0x14744cb814114c6 0xf840ad80cc8133 0x53c0f880f88177)) (q (w 0x38c1ea838d0aae 0x14744cb81af0176 0x17416d87a48177 0x6243a740cd913e) (w 0x196c366858510c6 0x161454840e3980e 0xc844c684f30992 0x11444d740e381c6)))) (q (q (q (w 0x3e641885e909ce 0x564007845b0985 0x17416c889a824b 0x1dc407a405d913e) (w 0x4a609e811481eb 0x130a097c1c90cb9 0x1c3c6413d88a2 0x56e59581598022)) (q (w 0x18400fc01f011d 0x3254057826f11aa 0x56c64f878d0f6a 0xcbc382887a80c3) (w 0x325405787b3099e 0xca43c687b5193e 0x1eb43d580610f82 0x2da030cb2b0022))) (q (q (w 0x2bac17d86f100a6 0x23e037806080a7 0x1eca01ac9970069 0xfc3d8803b013e) (w 0x18404787b50f56 0x1ce435e409f82b6 0x13ac25f890f078a 0x146415b8c2f0ef2)) (q (w 0x17a4228808b1606 0x440d540b78712 0x1ecc05b88308313 0x62401f87b10122) (w 0x1eb404f87c10652 0x1ed43dd87ab0022 0x18404780350f72 0xd6013806d02b6)))))) (q (q (q (q (q (w 0x19407680050f81 0x2bc01689a30f66 0x181c64a87bb0ace 0x1eac00887ad000e) (w 0x9c03680350f6e 0x1d42118752800b 0x4cc02e802d8f82 0xc43bc851f000e)) (q (w 0x1eb43d587b9193e 0x1b401a80050022 0x1e7c4a94005804e 0x1eac673888900a6) (w 0x443c680070836 0x24c01787b3088a 0x1401f87b10062 0x134c05a4053806a))) (q (q (w 0x1ecc02987c10172 0x1e340498007005e 0x1de43d580110f5a 0x1401f87b10062) (w 0xb2029cb2b006a 0x1c099806f09de 0xc43bc80050f1a 0x1eac00887ad006a)) (q (w 0x9c59580530f72 0xb620b8198800b 0x3b458781cb0929 0xd604e87b31862) (w 0x133c052822b0345 0xb43d988d5088a 0x1f0419480350f62 0x148408c87ad0f56)))) (q (q (q (w 0x101c18388ef071a 0x140088007082e 0x1eca016c7b50f1a 0x1ed401688f50136) (w 0xc1c3e087ab0f5a 0x1e340038407082e 0x1421080050022 0xc1c0ae402d9656)) (q (w 0x1eb40028407006b 0xb601687ab0022 0xb4029c00700d9 0x1d2c562402d8022) (w 0x1f0403a813111aa 0x10943a98c9f00ba 0x443d68005000e 0xb428f87b90f56))) (q (q (w 0xd4029402d80da 0x443d68005080e 0x16013802d0f56 0xb603980950915) (w 0x210201ac0150249 0x262029c7bf017a 0x241c3d24061807e 0x148c18380fe80cb)) (q (w 0x1400887ea80db 0x13fc4d589ca80eb 0x21541ab408f84de 0x23c60e861109f6) (w 0x179c008826f052a 0x14bc38c408f80a6 0x24614882770a56 0x12d2049c2d50a19))))) (q (q (q (q (w 0x202c439816d018a 0x2060428b1d0102 0x1c0c39e83ef0125 0x24e5cf826e810b) (w 0xf7c04b883116f1 0x3c22c81b8812b 0x2bc137808f012a 0x1d40298a57052a)) (q (w 0x23c58587c0811f 0x325414880af0f66 0x143d587b50f76 0x1f02047cc9f0376) (w 0x1eec3dc826b019a 0x1400887ad0f56 0x23c28f8c9f00a6 0x14c0378060811f))) (q (q (w 0x1941624061811e 0x1a4401d809280cb 0x196029803f00ca 0x116c01a8cf1019d) (w 0x9ba01ac0d90016 0x1ed44ed87791412 0x13ca04ac7b317c6 0x1a9c190871b03da)) (q (w 0x254039802d11d2 0x1464032800d006a 0x9ac3e0806f00ba 0x1eec15687b90522) (w 0x443d687ab0f6a 0x184047807500a6 0x5fc029400d800a 0x69c01b87b2805b)))) (q (q (q (w 0x60201ac7c10192 0xb401a8c95193e 0x443d68053000a 0x6d456240358f56) (w 0x5d464f830d056e 0x1ee400a87b3099e 0xde01f87c10652 0xdc0078c9f1369)) (q (w 0x4f201bc03f14ae 0x1ecc4798779029a 0x69c20b84c909b6 0xdc64a806d151e) (w 0x1ed401a802d0f82 0x101c00887ad0f56 0x14c0068075000a 0x14c64f811d001b))) (q (q (w 0xb4210800c805b 0x48201ac06f005b 0x4dc09c820d0032 0x215c47486a5018e) (w 0xa4419382ad0f72 0x1eec01887790132 0x1400887ad0f56 0x34016803f0a4a)) (q (w 0x34210803500a6 0x743da4005804e 0x1400887ad0f1a 0xcc01e8048801b) (w 0x443d6878d0f6a 0x552006c00d000a 0x2cac00640198aae 0x1ecc0a88056805b)))))))) (q (q (q (q (q (q (q (w 0x1d4c0048779186a 0xe3c220840d00fe 0x1ebc3d58499092a 0x29543a34035800a) (w 0x440a88176806f 0x60c59180e880a7 0xbac3bc8aeb1412 0x301c4198321064e)) (q (w 0x1c54116827680bb 0x144425284a90b26 0x31dc2db850f0a26 0x1b2c36688bf10c6) (w 0xdc02987b300ba 0x4040cb819b0ed2 0x20843178035020a 0x181c0258873114a))) (q (q (w 0x327c2b382910f56 0xd600887ad0f7e 0x251c0d48a2d001d 0xe5458585430f66) (w 0xa443d580350f82 0x17843df8c9f14aa 0xb400887ad0f76 0x17244f84035801a)) (q (w 0xac43d9830d0992 0x243bc8ce5064e 0xab43dc80290ea6 0x12c41086b9006a) (w 0x1ebc00687ab0c0e 0x1401685e10522 0x3443dd80110f5a 0x38c3e040298f6a)))) (q (q (q (w 0xa443d988411616 0x443d687ab015e 0xd664a802d0052 0xde01680eb0375) (w 0x2c2c3dc80bb0f65 0x1eac07187c104d6 0xa4401a8029001a 0x1eec01b802d0376)) (q (w 0x327c024400d8f6a 0x1d4c31b89308053 0x1de41938813005b 0xc43d7800711aa) (w 0x1eb43d5878d0f76 0x327c002800d0022 0xb2003cb2b0052 0x20843038841009a))) (q (q (w 0x1de41938c070d8e 0x1eec01887af0f6e 0x3400887ad0f56 0xb3a003c007000a) (w 0x2bc0e1402995fa 0xab409d8856805b 0x2bc06583270f66 0x1c441e82910ef2)) (q (w 0x443d687ab0062 0x5640ad8007001a 0x61c0d240358f76 0xde30487b10022) (w 0x8ea025c42900ad 0x21c17882570106 0xbb42e2873f0c66 0x11c0a981db0d02))))) (q (q (q (q (w 0x1f0402580ed12d6 0x1ebc3358769006e 0x443d68327000a 0x1e3401887790266) (w 0x159c30487b10f56 0x24c42f98952806f 0x34c3e088890de2 0x4401b87b3121a)) (q (w 0x1ec401887790f56 0x10a431d40378c12 0x19ac02589190212 0x32242f983808097) (w 0x1e6c44485171262 0x12c3d980d30f82 0x148c0818111142e 0x4430487b1006e))) (q (q (w 0x1eac0038035000a 0xde00680310ef2 0xc141ea867b0719 0x1ac404588a90cd6) (w 0x12e28e8161005e 0x2fc0b7805f02e1 0x7bc18786671092 0xbc417686790d76)) (q (w 0x11c11882370d02 0x2a743b486c312d6 0xc9c057866b0f62 0x1de409980110f5a) (w 0x11e3a987ab0062 0x1a4c3e0851b02d5 0x1494240860d09de 0x13601887790c1e)))) (q (q (q (w 0x1343d8817301ad 0x12c3dc80470f66 0x4cc4098753006e 0x1ebc3c68779064e) (w 0x443d687ab0062 0x1c0068035000a 0xc9c103854a806f 0xc43c68a470ef2)) (q (w 0x1400887ad0f56 0x12e2018516808f 0x1eec0068047006d 0x2402023cb2b006f) (w 0x2cc06a404d839e 0x1b2c41088a5117e 0x1de403f8b670d8e 0x1eb43d587af0ea6))) (q (q (w 0x12c0e480050022 0xa441ca404b880a 0x145c4a385430f5a 0xdc00881cf0e8a) (w 0x12c023800d006a 0x4430487b1008e 0x3401a8007000a 0x2b43114047806e)) (q (w 0x194c2f482910c4e 0x1400884ef1262 0x134017833d1656 0x340238035006e) (w 0x2ec0d5404b800e 0xd4595804b0022 0x13bc0038047006e 0x1c023800d006a)))))) (q (q (q (q (q (w 0xab41938c72806b 0xc43d787530ef2 0x1400887ad0f56 0xbc02ecb2b00a7) (w 0x34023804b006a 0x9c3dd8037000e 0x1ed400e8048800f 0x6ec00280110066)) (q (w 0x1edc303807c801b 0x363c6800d000e 0x57400380110289 0x7600387ab0376) (w 0x1ed2019c0c30255 0x6ec0028011007a 0xbac4704035801a 0xc9c2a58c7f1016))) (q (q (w 0x1eac0188a470ef2 0x1c00280110f5a 0xd40068159003a 0x2cac006c0270f1a) (w 0x5a40d983a8803b 0x148c62c853f1296 0x2b6406e81f70162 0x26741718551000a)) (q (w 0xea201ac00718fe 0x210c20f853f021a 0x1dc4110821d11de 0xd40d884b70f66) (w 0x327c292855118fe 0x16bc00280111102 0x4bc3da801d004e 0xde0038071001a)))) (q (q (q (w 0x18243d88a55193d 0x1f0201bc037001a 0x12dc3b882210236 0x18243d88a55006a) (w 0x31fc4ce82eb0bbe 0x1eb43d58779064e 0x3400385510022 0x327c00e803700e2)) (q (w 0xa3c0334035804e 0x7643bc80090ea6 0x2cac3dc82ad0792 0x20f43d9814900d2) (w 0x1eac3d787b50382 0x3400280110f5a 0xde0038841006a 0x17201ec0350381))) (q (q (w 0x1c01e802f0866 0xdc4208035001a 0x32464a4037804e 0xdc59580af007b) (w 0x11e003800d006a 0xd401b86a3000d 0x31cc4d3818c8093 0x1f0454783290992)) (q (w 0x11c1568c950092 0x1c00680af1656 0x443d68035006e 0x143d780270f56) (w 0x2459440478f6a 0xd400680070252 0x1eac00887ad006e 0x11c3d987b5000a))))) (q (q (q (q (w 0x22bc3e04009803a 0x2464a8551034e 0xd400380470f66 0x1eac00887ad006e) (w 0x34ca004c7b5004e 0x5d436882b70b52 0x1dc64a81290f82 0xd401b8007000a)) (q (w 0x9c00887ad064e 0x1ecc09d87b509a2 0x243bc87ab008e 0x7641568b2a8093) (w 0x1ecc02487b90792 0x1ed40048779008e 0x1eac00887ad001a 0x14a002c0050f5e))) (q (q (w 0x2bc0268b2b007a 0x340028027006a 0x1f2004c007006e 0x1c0028035005e) (w 0x10cc02940098012 0x9c0028009003a 0x24c15f4005800e 0x261848004800f)) (q (w 0x1eb4006c35b0009 0x7623480048023 0x1201acc650009 0x91400240378682) (w 0x11e1248004807b 0x12024cc4d0009 0x55c002404b82be 0x14e18f8004809b)))) (q (q (q (w 0x1202ec3470009 0xc74002405f86c6 0x19618a800480c3 0x12033cba30009) (w 0xd0c002406d868a 0x1d618b800480e7 0x1203bc9290009 0x24f4002407d85d2)) (q (w 0x20e5cc800480ff 0x12043c96f0009 0x167c002408f9306 0x25652680048127) (w 0x1204bcd030009 0x330c00240999662 0x600480008137 0x1204ec82f0009))) (q (q (w 0x103c002409f9742 0x2860508004814b 0x12056c2c30009 0x240be400593ae) (w 0xf1426480988013 0x2ce01a81f68163 0x29a05ac4dd0279 0xdca053c7b30062)) (q (w 0xc43bc87c1066e 0x2f9c4c740b78f5a 0x24dc5ba40b995fa 0x255c3bc40bb81da) (w 0x12e025800e817b 0x63e080010f65 0x1ec205fc3130f59 0xeac45d40018002))))))) (q (q (q (q (q (q (w 0x8ac02940c38522 0x1444418808818b 0x14600e8499071e 0x148c64f80f500e1) (w 0x25c49540c7803a 0xdec09881eb001e 0x1254028844101b6 0x643d787b9146e)) (q (w 0x1bfc376801d0a46 0x1ed42c282ca80a3 0x8bc19081950b6a 0x64c2b588591016) (w 0x85c396805101da 0x6430085250522 0x18243d8801d0a46 0x443dc87bb00e2))) (q (q (w 0x1e3464f80c700de 0x440378a468023 0x2f6a008cc9f003a 0xbac190862b0472) (w 0x15c07688bb10b2 0x2740fb401980ea 0x17cc2ac87b5071a 0x189c575862b033a)) (q (w 0x15ac40582eb04a6 0x149463588bb10b2 0xa4410b872d0c1e 0x1f1c24c4051803a) (w 0x64486805101da 0x1eb414882170dda 0x1ebc068801d001a 0x13241e280788033)))) (q (q (q (w 0x1d4c3da86470afe 0x2a240d0809511be 0x16545e4820f0efe 0x1ebc52380190f76) (w 0x327c3c68011003a 0x460388c9f00de 0x1de200cc8e704f9 0x136c1e284c90132)) (q (w 0x1c34376840b0a1e 0x7ec0608a7a80a3 0x30c022801b041a 0x23a445188590322) (w 0x1de436383371016 0x1443da8031016e 0xa4410b86ed0f82 0x202c5a5401b8f5a))) (q (q (w 0xc405b87790d8e 0x6c3d98c190f6a 0x182410b87b10e1a 0x343e087ad0522) (w 0x743d785250f76 0xeec4d2808c8037 0x1c43d8884301be 0x10ea022c01d0c12)) (q (w 0x6b43a185cb0552 0x1c400685510362 0x1462d785250f6a 0x170c006873f017d) (w 0x134c5a586f90d02 0x1440188779026a 0x1f0400d80450f66 0xa4419b86d4808b))))) (q (q (q (q (w 0x6c07f807080a3 0x7452380450a46 0x1bc008878d193e 0xdc3d24011993e) (w 0x52c39983708037 0x1c0c01982890516 0x8d413e40378d8e 0x3c434e80fb03f6)) (q (w 0x1a3c0fd8018808b 0x2c5200cc28b1632 0x1c34367801905da 0x3c414580450066) (w 0x202c0c88c6b0182 0xdc4108089006e 0x2241e481668033 0x15e1ef809a808b))) (q (q (w 0x4602f80270021 0x1be26d8337067d 0x1c600e80f501fd 0x1d63da80e30f75) (w 0x21c2ba84bd00a5 0x2541828643006a 0x179c44d877b04de 0x265c09f80538c2a)) (q (w 0xe7407240798022 0x21e008801d0a3a 0x147402c80ad0211 0x1e40088841011b) (w 0x26600880ae812f 0x1e404b802b1081 0x1e603c883d0022 0xb2046c02b0119)))) (q (q (q (w 0x4428e802f00fa 0xa4452388ba805b 0x28427c893080fb 0x25e00882f902ca) (w 0x1f5c3e980f30ed5 0x22fc0db8be8813b 0x31ac2b586850456 0x7414880110112)) (q (w 0x7404e87af0f76 0x2345ba87b10f1a 0x7406481bf0022 0x44046883d0022) (w 0x23142ab8a5e813b 0x740458993029e 0x4401780a18a3a 0x22439388ba817f))) (q (q (w 0x1e343d687af003a 0x1343a589308183 0xbc28e82f902ca 0x2cc38040c38022) (w 0x8c21f838d0aaa 0x30c06080a5144e 0x27401780bf0e3e 0x7428e808d16ea)) (q (w 0x15f4019408d8022 0x22402787b6813b 0x1ebc00e87bb0522 0x234027c7ad0f1a) (w 0x74147818c8167 0x1b1c386809c8183 0xb1c0608375042e 0x2243e087b50ed2)))))) (q (q (q (q (q (w 0x1e343d7801d0022 0x45c3998858813b 0x133c386850d0066 0x2bc06087b3042e) (w 0x1f043da876905e2 0x1e34008801d0112 0x2cc04e87af058e 0x2343d681bf0022)) (q (w 0xce0468c9500f2 0x2763e080310179 0x7403e82bd0f75 0x334c363407d8022) (w 0x2743d984410ef2 0x3b405d84950062 0x443e08c9500fa 0x23401987ad00f2))) (q (q (w 0x1104500407d8f1a 0xc42ef8be10ef2 0x2e4313862b0f66 0xbac03c87c1192a) (w 0x1eb403e8b070022 0x9c3c68033011a 0x4409480748067 0x3ac3da4075803a)) (q (w 0x1e63dd801d00ea 0xe7450985cd0925 0x13e4002c005119a 0x1ecc4b1877900ba) (w 0x1ebc04480990402 0x7403c87b50f72 0x41c3da40798022 0x1e43d88a470f5e)))) (q (q (q (w 0x1eb40df801d0066 0x2bc01c87b280f3 0x1eec14887b90f82 0xe600e80890022) (w 0x1ed405781b10f65 0x1f62d780110a4a 0x1ecc25588910eb1 0x1da405787bf0032)) (q (w 0x1c7c3da87b90f82 0x74008803900fa 0x6fc01987af0a4a 0x52a01cc0790f5a) (w 0x15ac38182f1045e 0x64c00c880b1176 0x291c3d787690f6a 0xe45ba87c10f72))) (q (q (w 0x74019852500f2 0x210200cc7ad037e 0x643d681bf00ea 0x14c401b8c088073) (w 0xde635884b1016 0xf2401b80ed0089 0x2bc3db87b3099e 0x1ee43e087b50ed2)) (q (w 0xe43d78011003a 0x643d681bf0066 0x663c68019192a 0x1de41e481350e1d) (w 0x1ee405780310f66 0x1ebc00e80110112 0x13ba019c0190066 0xbac05140378022))))) (q (q (q (q (w 0xdc3e0809d0cbe 0x64c3bc880b0d8e 0x1eb441e8a470062 0xcc3d88b7518d2) (w 0x1e340138019003a 0xe1c2ac843e8033 0x1fc01e886d03ee 0x17c00c40338a3a)) (q (w 0xe600880528033 0x9600881c70049 0x116008803f003d 0x4402281d10d21) (w 0x11401f8840808b 0xe601c80458032 0xe6c519806b01c9 0x2584380809f1932))) (q (q (w 0x14e008801d0a3a 0x1240fb83a50155 0x14c0478057013e 0x2102029c0110a3a) (w 0xe600c80530072 0x2b140b480651341 0xe464a8011083a 0x6201cc01900a6)) (q (w 0x440f34065807e 0x11403281e880d7 0x11601c80190022 0x6c44d877b0609) (w 0x1efa03ac0390022 0x1da43dd87b505e6 0x105403a87ad003a 0xe601c80190022)))) (q (q (q (w 0xe203acc0b03e5 0x11441e801905be 0xe404b81be8073 0x11628e81408073) (w 0x1e640f87091045 0x1ed43dc87c102f6 0x4402287690f76 0xe43d6878d003a)) (q (w 0x161c028407d8032 0xc43dc87c10ef2 0x1f43d6801d0f76 0x4400c8039008a) (w 0x14601c80650002 0x7463f82eb00e9 0xfc5ba87ad0f1a 0x246a028c01900a2))) (q (q (w 0x1dc0078c9515fa 0x14400883db002a 0x2b45dc40158032 0x147c64a801115fa) (w 0x6d200ac051002a 0x20c4032c44d03a2 0x74605875300eb 0xfbc02a40778022)) (q (w 0x85c40587330e1a 0x156148819310b2 0x4400e8075127d 0x15419b81de80eb) (w 0x1dc178807510b2 0xa443e087690f66 0x2413c4077803a 0x2c74410819f0d42))))))))) (q (q (q (q (q (q (w 0x47c363852b0286 0x261488375111a 0x45c3ac811d0f69 0x85c386872d0012) (w 0x1da407887b700ea 0xe403b87b30f82 0xa4400c8567002a 0x1443d680110f76)) (q (w 0xcfa004c78d003a 0x7bc37b83330962 0x67c11785270a92 0x22fc0c7816d0122) (w 0x1b2c40588210e92 0x21203ac5870d8e 0x1545f980810a8e 0xcd43da81ef099e))) (q (q (w 0xdcc05b82f105da 0xa44008807506ea 0xdd202ac587003a 0x67a03ac2910a9a) (w 0x1c6c391856d0a4e 0x239c04886a71042 0x3bc03a82f105da 0x161c3db805501e2)) (q (w 0x1ee43e087690f66 0x1eec004878d003a 0x183c01c87ad192a 0x2b12004c01500a2) (w 0x4400c800900ca 0x2d32004c051192a 0x7402480e50e02 0xd444a40158022)))) (q (q (q (w 0xe944c88ab5069e 0x39a005c0150016 0x2442080190012 0x26006805f004e) (w 0x12200ac0110141 0x2bf4316802b0106 0x1c0200cc0110a3a 0x20f201ac74b00c2)) (q (w 0x8c1c640198032 0x147401a801d144e 0x5400c40238022 0x2542ce84f2802b) (w 0x440a3877b1396 0x4409340198012 0x5600a8c95006b 0xe3400783d91189))) (q (q (w 0x219401580ad15b2 0xe6008851d0012 0x264c5c48bdb029d 0x17a401c801d0066) (w 0x444cb851d0042 0x298c56c80a88043 0x54004851d0042 0xce02780218022)) (q (w 0x1ecc3d684cf06d5 0x7400a87b50f82 0x18ac2a187bb0032 0x51c04981f70606) (w 0x4431b804307a2 0x401080090066 0x2e22010c0150032 0x21c007838d008e))))) (q (q (q (q (w 0x147401580ad0fee 0xf1442540338022 0x1f042678c028073 0xfc01980ed0f5e) (w 0x20f43da87b300b2 0x54008801d0f1a 0x8601088410042 0x2104008805300d1)) (q (w 0xce01080150032 0x11e00880c90039 0xb1c37a80130ea5 0x32543da87b30f82) (w 0xcc008801d0f5a 0x4e00a8021008e 0x10c1ef80490369 0x166460f857f0316))) (q (q (w 0x7dc0088009007a 0x4c64a876f028e 0x8402380090022 0xe404d40138f1a) (w 0x3b4072800f071e 0x1ebc02c802b015a 0x1474009801d107a 0x15c005402b8022)) (q (w 0x294015812314c2 0x54008801d0a3a 0x1e3400988410042 0xe4c05a84708017) (w 0xcdc37684f50262 0x1d4c49f87790eee 0x1eb43e080310f6e 0x19ac05f8011003a)))) (q (q (q (w 0x1ec400580190012 0x10cc31b4013806a 0x13d43a981e1175a 0xc43bc8135066e) (w 0x643d687b30f82 0x4400e80bf0026 0xb2009c00b0012 0x44469401580a6)) (q (w 0x1384008810e8033 0x1eec2a287ae8043 0x845c587bf0f6e 0x543d6801902c6) (w 0x743cd82050f62 0x2c00481130022 0x7c443f40158026 0x23a40fc822b105a))) (q (q (w 0x1de414883371146 0x1f0401887bb148e 0x147401180450f5a 0x4c0058011003a) (w 0x11444dc4015802a 0x1ddc37683928033 0x291c3d7866b0ea6 0x86004801d0f6e)) (q (w 0x1ec40108019110d 0x4400a87ad006a 0x3f400440158016 0xbc42040198022) (w 0x2c0088013002a 0xea005c0270f1a 0x173c4ce40138022 0x2c429640158022)))))) (q (q (q (q (q (w 0x24fa010c0891806 0x24008801d01f2 0xa4401087af01ee 0x8600e806f0ef2) (w 0x1f04010848700f1 0x743dc87bb0026 0x8600880af0f62 0x8e26d833714a5)) (q (w 0x312015c01104b9 0xa3c610856f0642 0x121c411402d803a 0x1d4c3bb870d005a) (w 0x8c3bc804d0056 0x1c400a80130f82 0x1ec400e87ad0042 0x2bc64a8011015e))) (q (q (w 0x4e00580110f6a 0x19c003801f0229 0x56008889f057e 0x1d8c02088290ea5) (w 0x7400187af0112 0x1ecc26780090022 0x16c419400380e6 0x5e445782eb0a86)) (q (w 0x1b427986110b0a 0x6c2f3862503ee 0x1eec14880110012 0xfc3d7401b803a) (w 0x161c548401f8002 0x1eec00d87c1099e 0x2c3dc87b30f5a 0x44457401b803a)))) (q (q (q (w 0x1d4c3b1801e8043 0x154401087c10056 0x2c3dc87b30036 0x208404080168037) (w 0x151c2a4808503de 0xcfc5f98333066a 0xa443e084cf0b0e 0x183c00887bb002a)) (q (w 0x5e3db801d0f66 0x19c003806b0229 0x1de2003c011113e 0x291c3d7800312c6) (w 0x2b1464a87b3003a 0x32543b7880303ee 0x1fc00b80070f82 0x1ed43dc801b0a3e))) (q (q (w 0x2c00480130f5a 0x72001c78d0022 0x1efc3da87ad0bc2 0x712003c7bb0006) (w 0x42c00240138006 0x1ebc4b1877900ba 0x74100803f148e 0x2c3dc80110012)) (q (w 0x1efc009812d0f66 0x1600380030f6a 0x18c0708269001d 0x4c40e981850306) (w 0x1ebc3b180410ea6 0x133c004801d148e 0x1ecc0088201007e 0xc8419b8779107a))))) (q (q (q (q (w 0x1f043d984cf09ca 0x1eb43da87b90f7e 0x2c00380050026 0x1e3400188410006) (w 0xfc1524003804e 0x22002c4e10022 0x44137400783ae 0xdc002883c801f)) (q (w 0x16343e540058006 0x1cb408f883d0c32 0x1ecc1478777026a 0x1d4c49f87790f7e) (w 0x7401b80050f5a 0x1c004879b0022 0x138400a40058006 0x147c4208765001e))) (q (q (w 0x1e34001800b000a 0x1cb440f87ba800b 0x1d4c3e087771392 0x7433587ad0f72) (w 0x2400880050016 0x170400040078006 0x24002801103c2 0xfc053400f8006)) (q (w 0x4e00780030016 0x140038001000e 0x6402580248003 0xc41e800904d2) (w 0x441e80130002 0x24335800e8003 0x10c01440078006 0x3254008808b0f2a)))) (q (w 0x2c000851f0006 0x1b1c4058cce8013 0xa3c01880b70ef2 0x243a987b300f6) (w 0x1400180070f5a 0x1e340008841003a 0x6805f004e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h55 h59 h61 h91 h95 h104 h108 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4158,(R u1 Z8 1),(R u1 Z8 1)⟩,Z962,(R u98 Z1948 98),(R u63 (R u59 Z3019 59) 63)⟩,⟨Z314,(R u95 Z1166 95),Z2170,Z3462⟩,⟨Z545,Z1439,Z2378,Z3756⟩,⟨Z719,Z1644,(R Z2751 u125 125),Z3951⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1007 82),(R u104 Z2045 104),Z3112⟩,⟨Z350,Z1212,Z2229,Z3524⟩,⟨Z599,Z1500,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3813⟩,⟨Z778,Z1789,Z2793,(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z205 1),Z1053,Z2064,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u1 Z417 1),Z1271,(R Z2324 u111 111),Z3596⟩,⟨Z632,Z1533,(R (R Z2646 u119 119) u123 123),Z3875⟩,⟨Z796,(R u104 (R u98 Z1838 98) 104),Z2912,(R (R Z4049 u27 27) u91 91)⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1107 82),(R Z2115 u97 97),Z3341⟩,⟨Z486,(R u82 Z1328 82),Z2358,Z3651⟩,⟨Z665,(R u127 (R u95 Z1594 95) 127),Z2693,Z3914⟩,⟨Z821,Z1898,Z2966,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z970,(R (R (R Z1979 u40 40) u47 47) u55 55),(R u63 (R u59 Z3030 59) 63)⟩,⟨Z320,Z1184,(R u59 Z2184 59),Z3467⟩,⟨(R Z559 u91 91),Z1447,Z2435,Z3762⟩,⟨Z723,(R u98 Z1736 98),Z2756,Z3959⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1012 82),(R u104 Z2052 104),(R (R Z3121 u108 108) u123 123)⟩,⟨(R Z377 u40 40),Z1224,Z2241,Z3540⟩,⟨(R Z614 u108 108),Z1504,(R u59 Z2602 59),Z3830⟩,⟨Z782,(R Z1794 u97 97),(R Z2802 u114 114),Z4030⟩⟩,⟨⟨(R u65 Z221 65),Z1069,(R Z2088 u33 33),(R Z3229 u128 128)⟩,⟨(R u1 Z424 1),(R u18 Z1290 18),Z2329,Z3615⟩,⟨Z645,Z1538,Z2654,Z3881⟩,⟨Z807,Z1866,(R u59 Z2927 59),Z4056⟩⟩,⟨⟨Z288,(R u82 Z1114 82),(R u34 Z2125 34),Z3380⟩,⟨(R Z509 u66 66),Z1337,Z2363,Z3684⟩,⟨Z671,Z1606,Z2710,(R (R Z3923 u27 27) u91 91)⟩,⟨Z827,(R Z1903 u97 97),Z2994,Z4112⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z974 18),(R u104 Z1985 104),(R u59 Z3073 59)⟩,⟨Z331,Z1191,Z2211,Z3493⟩,⟨(R Z564 u91 91),(R (R Z1471 u31 31) u61 61),(R (R (R Z2460 u40 40) u47 47) u64 64),Z3774⟩,⟨(R (R Z748 u31 31) u47 47),Z1751,Z2768,Z3966⟩⟩,⟨⟨(R Z165 u2 2),Z1032,(R u104 Z2056 104),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u104 Z389 104),Z1228,Z2285,Z3560⟩,⟨Z618,Z1510,(R u59 Z2614 59),Z3849⟩,⟨Z786,(R u34 Z1801 34),(R (R (R Z2880 u40 40) u55 55) u64 64),(R (R Z4039 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1077 18),Z2096,Z3321⟩,⟨(R u65 Z441 65),(R u18 Z1299 18),Z2333,Z3620⟩,⟨Z651,Z1542,Z2678,Z3900⟩,⟨Z813,Z1881,Z2948,Z4064⟩⟩,⟨⟨(R Z299 u66 66),(R u82 Z1121 82),(R u34 Z2137 34),Z3405⟩,⟨Z517,Z1411,Z2368,Z3703⟩,⟨Z694,(R (R Z1629 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),Z3931⟩,⟨(R u82 Z906 82),(R u34 Z1923 34),Z3001,Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z985 18),(R u104 Z2041 104),(R u59 Z3080 59)⟩,⟨Z342,Z1199,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3500⟩,⟨Z592,Z1479,Z2488,Z3801⟩,⟨Z761,Z1777,Z2783,Z3975⟩⟩,⟨⟨(R Z190 u66 66),(R Z1044 u17 17),(R u104 Z2060 104),Z3220⟩,⟨Z400,Z1242,(R (R Z2302 u47 47) u61 61),Z3589⟩,⟨Z626,Z1525,(R (R Z2641 u119 119) u123 123),Z3866⟩,⟨Z792,(R u104 (R u98 Z1826 98) 104),(R u104 Z2897 104),(R (R Z4045 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1087 18),Z2106,Z3328⟩,⟨(R u65 Z449 65),(R u82 Z1316 82),Z2343,Z3639⟩,⟨Z657,Z1548,Z2682,Z3906⟩,⟨Z817,Z1888,(R (R Z2961 u123 123) u125 125),Z4073⟩⟩,⟨⟨Z307,(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),Z3452⟩,⟨(R Z536 u27 27),Z1433,Z2374,Z3735⟩,⟨Z704,(R u95 Z1635 95),(R (R Z2747 u119 119) u125 125),(R (R Z3944 u27 27) u91 91)⟩,⟨Z917,(R u98 Z1938 98),Z3010,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4161,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z964 u81 81) u91 91),(R u98 Z1949 98),(R u63 (R u59 Z3023 59) 63)⟩,⟨Z315,(R u95 Z1172 95),(R u59 Z2173 59),Z3463⟩,⟨Z547,Z1440,Z2379,Z3758⟩,⟨Z720,(R Z1658 u128 128),(R (R Z2752 u119 119) u125 125),Z3952⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1009 82),(R u104 Z2046 104),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z351,Z1215,Z2230,Z3525⟩,⟨Z605,Z1501,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3826⟩,⟨Z779,Z1790,Z2794,Z4019⟩⟩,⟨⟨(R u1 Z207 1),Z1057,Z2070,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u1 Z420 1),Z1280,(R (R Z2325 u111 111) u125 125),Z3604⟩,⟨Z633,Z1534,Z2647,Z3877⟩,⟨Z797,(R u98 Z1841 98),(R u59 Z2915 59),Z4050⟩⟩,⟨⟨Z275,(R u82 Z1108 82),(R Z2116 u97 97),Z3352⟩,⟨Z497,(R u82 Z1329 82),Z2359,Z3670⟩,⟨Z667,(R u127 (R u95 Z1595 95) 127),(R Z2696 u114 114),Z3917⟩,⟨Z822,(R Z1899 u97 97),Z2978,Z4105⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z971 18),(R (R (R Z1982 u40 40) u47 47) u55 55),(R u63 (R u59 Z3035 59) 63)⟩,⟨Z328,Z1187,(R u59 Z2186 59),Z3488⟩,⟨(R Z561 u91 91),Z1455,(R (R (R Z2456 u40 40) u47 47) u64 64),Z3763⟩,⟨Z724,(R u98 Z1739 98),Z2757,Z3960⟩⟩,⟨⟨(R u65 Z128 65),Z1023,(R u104 Z2053 104),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R Z378 u40 40),Z1225,Z2242,Z3542⟩,⟨(R Z615 u108 108),Z1506,(R u59 Z2603 59),Z3831⟩,⟨Z783,(R Z1795 u97 97),(R Z2804 u114 114),(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1070 u81 81),Z2091,Z3317⟩,⟨(R u1 Z426 1),(R u18 Z1293 18),Z2330,Z3617⟩,⟨Z646,Z1539,Z2664,Z3895⟩,⟨Z808,Z1867,(R u59 Z2928 59),Z4060⟩⟩,⟨⟨Z289,(R u82 Z1115 82),(R u34 Z2128 34),Z3395⟩,⟨(R Z510 u66 66),Z1394,Z2364,Z3686⟩,⟨Z679,Z1620,(R (R Z2721 u55 55) u61 61),Z3925⟩,⟨(R u18 Z890 18),Z1905,Z2995,Z4113⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),(R u59 Z3074 59)⟩,⟨Z332,Z1192,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3495⟩,⟨Z565,(R (R Z1473 u31 31) u61 61),(R (R Z2461 u40 40) u64 64),Z3794⟩,⟨(R (R Z749 u31 31) u47 47),Z1763,(R Z2778 u50 50),Z3969⟩⟩,⟨⟨Z172,Z1038,(R u104 Z2057 104),(R (R Z3199 u61 61) u64 64)⟩,⟨Z391,Z1230,(R (R Z2297 u47 47) u61 61),Z3561⟩,⟨Z621,Z1513,Z2623,Z3852⟩,⟨Z787,(R u34 Z1802 34),(R (R Z2881 u55 55) u64 64),(R (R Z4040 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1081 18),Z2100,Z3324⟩,⟨(R u65 Z443 65),(R u18 Z1303 18),Z2339,Z3632⟩,⟨Z652,Z1545,Z2679,(R (R Z3901 u27 27) u91 91)⟩,⟨Z814,Z1882,Z2958,Z4067⟩⟩,⟨⟨Z300,Z1126,(R u98 Z2148 98),Z3424⟩,⟨Z519,Z1413,Z2369,Z3716⟩,⟨Z695,(R (R Z1630 u31 31) u64 64),Z2732,Z3935⟩,⟨(R u82 Z907 82),(R u104 (R u98 Z1932 98) 104),Z3003,Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z997 82),(R u104 Z2042 104),(R u59 Z3081 59)⟩,⟨Z344,Z1200,(R (R Z2222 u111 111) u123 123),Z3505⟩,⟨Z593,(R u95 Z1484 95),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3803⟩,⟨(R u95 Z762 95),Z1778,Z2787,Z3976⟩⟩,⟨⟨(R Z191 u66 66),(R Z1046 u17 17),(R u104 Z2061 104),Z3221⟩,⟨Z406,Z1254,Z2307,Z3591⟩,⟨Z628,Z1529,(R (R Z2642 u119 119) u123 123),Z3868⟩,⟨Z793,(R u98 Z1828 98),(R u104 Z2901 104),(R (R Z4046 u27 27) u91 91)⟩⟩,⟨⟨Z244,(R u18 Z1094 18),Z2109,Z3335⟩,⟨(R u65 Z450 65),(R u82 Z1319 82),Z2345,Z3641⟩,⟨Z659,(R u127 (R u95 Z1583 95) 127),Z2690,Z3908⟩,⟨Z818,Z1892,(R Z2963 u125 125),Z4074⟩⟩,⟨⟨Z308,(R (R Z1154 u31 31) u55 55),(R u98 Z2161 98),Z3456⟩,⟨Z539,Z1436,Z2375,Z3738⟩,⟨Z714,(R u95 Z1637 95),(R (R Z2748 u119 119) u125 125),Z3945⟩,⟨(R (R Z941 u17 17) u27 27),(R u104 (R u98 Z1942 98) 104),(R Z3015 u114 114),Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4164,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z967 u81 81) u91 91),(R u98 Z1950 98),(R u63 (R u59 Z3024 59) 63)⟩,⟨Z317,(R Z1178 u119 119),(R u59 Z2178 59),Z3464⟩,⟨Z551,(R Z1441 u91 91),Z2380,Z3759⟩,⟨Z721,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2753,Z3956⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1010 82),(R u104 Z2047 104),(R (R Z3119 u123 123) u128 128)⟩,⟨Z353,Z1222,Z2236,Z3536⟩,⟨Z612,Z1502,Z2594,Z3827⟩,⟨Z780,Z1791,Z2799,Z4022⟩⟩,⟨⟨(R u1 Z211 1),Z1058,Z2076,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u1 Z421 1),(R (R Z1282 u81 81) u91 91),(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨Z634,Z1535,Z2652,Z3878⟩,⟨Z804,Z1852,(R u59 Z2916 59),Z4053⟩⟩,⟨⟨Z281,(R u82 Z1109 82),Z2117,Z3372⟩,⟨Z498,(R u82 Z1331 82),Z2361,Z3680⟩,⟨Z668,(R u127 (R u95 Z1599 95) 127),(R Z2699 u114 114),Z3918⟩,⟨Z823,(R Z1900 u97 97),(R Z2989 u50 50),Z4109⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z972 18),(R (R (R Z1983 u40 40) u47 47) u55 55),(R u59 (R Z3042 u27 27) 59)⟩,⟨Z329,Z1189,(R u59 Z2190 59),Z3489⟩,⟨(R Z562 u91 91),(R (R Z1469 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3764⟩,⟨Z735,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2762,(R (R Z3964 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z129 65),Z1025,(R u104 Z2054 104),(R (R Z3123 u108 108) u128 128)⟩,⟨(R u104 Z383 104),Z1226,Z2247,Z3543⟩,⟨(R Z616 u108 108),Z1507,(R u59 Z2608 59),Z3832⟩,⟨Z784,(R Z1796 u97 97),(R Z2805 u114 114),(R (R Z4035 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1072 u81 81),Z2093,Z3318⟩,⟨Z429,(R u18 Z1296 18),Z2331,Z3618⟩,⟨Z648,Z1540,Z2665,Z3896⟩,⟨Z810,(R Z1877 u33 33),Z2946,Z4061⟩⟩,⟨⟨Z293,(R u82 Z1119 82),(R u34 Z2131 34),Z3397⟩,⟨Z512,Z1406,Z2365,Z3688⟩,⟨Z680,(R Z1627 u31 31),(R (R Z2722 u55 55) u61 61),Z3928⟩,⟨(R u18 Z891 18),(R u34 Z1910 34),Z2997,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u18 Z983 18),(R u104 Z2039 104),(R u59 Z3075 59)⟩,⟨Z335,Z1196,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3496⟩,⟨Z574,(R u95 Z1474 95),(R u104 Z2476 104),Z3799⟩,⟨(R (R Z750 u31 31) u47 47),Z1764,Z2781,Z3971⟩⟩,⟨⟨Z184,Z1039,(R u104 Z2058 104),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u104 Z395 104),Z1231,(R (R Z2299 u47 47) u61 61),Z3568⟩,⟨Z622,Z1515,Z2624,Z3854⟩,⟨Z789,(R u34 Z1813 34),(R (R (R Z2883 u40 40) u55 55) u64 64),(R (R Z4041 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1082 18),Z2102,Z3325⟩,⟨(R u65 Z446 65),(R u18 Z1306 18),Z2341,Z3633⟩,⟨Z653,Z1546,Z2680,Z3902⟩,⟨Z815,Z1886,(R (R Z2959 u123 123) u125 125),Z4069⟩⟩,⟨⟨Z302,Z1129,(R u98 Z2151 98),Z3445⟩,⟨Z525,(R Z1418 u27 27),Z2370,Z3726⟩,⟨Z702,(R (R Z1631 u31 31) u64 64),Z2733,Z3936⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),Z3004,Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z998 82),(R u104 Z2043 104),Z3085⟩,⟨Z345,Z1202,Z2224,Z3506⟩,⟨Z594,(R u95 Z1485 95),Z2525,Z3806⟩,⟨(R Z772 u111 111),Z1780,Z2788,Z3977⟩⟩,⟨⟨Z194,(R Z1048 u17 17),(R u104 Z2062 104),Z3222⟩,⟨(R u1 Z408 1),(R (R Z1259 u17 17) u27 27),Z2309,Z3594⟩,⟨Z630,Z1530,(R Z2644 u123 123),Z3873⟩,⟨Z794,(R u98 Z1829 98),(R u104 Z2904 104),(R (R Z4047 u27 27) u91 91)⟩⟩,⟨⟨Z247,(R u18 Z1095 18),(R Z2112 u97 97),Z3337⟩,⟨(R u65 Z452 65),(R u82 Z1323 82),Z2356,Z3642⟩,⟨Z663,(R u127 (R u95 Z1588 95) 127),Z2691,Z3909⟩,⟨Z819,Z1893,(R (R Z2964 u123 123) u125 125),Z4075⟩⟩,⟨⟨Z309,(R (R Z1155 u31 31) u55 55),(R u98 Z2163 98),Z3458⟩,⟨Z542,Z1437,Z2376,Z3739⟩,⟨Z716,(R u95 Z1638 95),(R Z2749 u119 119),Z3946⟩,⟨Z950,(R u104 (R u98 Z1943 98) 104),(R Z3016 u114 114),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z969 u81 81) u91 91),Z1958,(R u63 (R u59 Z3029 59) 63)⟩,⟨Z318,Z1182,(R u59 Z2180 59),Z3465⟩,⟨Z556,(R Z1442 u91 91),Z2381,Z3761⟩,⟨Z722,(R u98 Z1735 98),Z2755,Z3957⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1011 82),(R u104 Z2051 104),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z356,Z1223,Z2240,Z3538⟩,⟨(R Z613 u108 108),Z1503,(R u59 Z2596 59),Z3829⟩,⟨Z781,Z1792,(R Z2800 u114 114),Z4025⟩⟩,⟨⟨(R u1 Z212 1),Z1065,Z2083,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u1 Z423 1),Z1288,(R (R Z2328 u111 111) u125 125),Z3614⟩,⟨Z639,Z1536,Z2653,Z3879⟩,⟨Z805,Z1854,Z2922,Z4055⟩⟩,⟨⟨Z287,(R u82 Z1113 82),(R u34 Z2119 34),Z3378⟩,⟨Z504,(R u82 Z1332 82),Z2362,Z3682⟩,⟨Z670,(R u95 (R Z1600 u91 91) 95),Z2700,Z3919⟩,⟨Z824,(R Z1901 u97 97),Z2992,Z4110⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z973 18),(R (R Z1984 u47 47) u55 55),Z3071⟩,⟨Z330,Z1190,(R Z2192 u47 47),Z3491⟩,⟨(R Z563 u91 91),(R (R Z1470 u31 31) u61 61),(R (R (R Z2459 u40 40) u47 47) u64 64),Z3767⟩,⟨(R (R Z747 u31 31) u47 47),Z1746,Z2767,Z3965⟩⟩,⟨⟨(R u65 Z130 65),Z1027,(R u104 Z2055 104),Z3177⟩,⟨(R u104 Z386 104),Z1227,Z2276,Z3553⟩,⟨(R Z617 u108 108),Z1509,(R u59 Z2609 59),Z3848⟩,⟨Z785,Z1799,Z2859,(R (R Z4038 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z231 65),Z1076,Z2094,Z3319⟩,⟨(R u65 Z434 65),(R u18 Z1297 18),Z2332,Z3619⟩,⟨Z650,Z1541,(R Z2671 u50 50),Z3897⟩,⟨Z812,Z1880,Z2947,Z4063⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1120 82),(R u34 Z2134 34),Z3399⟩,⟨Z513,Z1407,Z2367,Z3697⟩,⟨Z692,(R (R Z1628 u31 31) u64 64),(R (R Z2724 u55 55) u61 61),Z3930⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1922 34),Z2998,Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z984 18),(R u104 Z2040 104),(R u59 Z3079 59)⟩,⟨Z341,Z1197,(R (R Z2220 u108 108) u123 123),Z3498⟩,⟨Z575,(R u95 Z1476 95),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3800⟩,⟨(R u95 Z756 95),(R Z1770 u33 33),Z2782,Z3972⟩⟩,⟨⟨Z185,Z1043,(R u104 Z2059 104),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u104 Z398 104),Z1235,(R (R Z2300 u47 47) u61 61),Z3582⟩,⟨Z624,Z1516,Z2630,Z3861⟩,⟨Z791,(R u34 Z1814 34),(R (R (R Z2884 u40 40) u55 55) u64 64),(R (R Z4044 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1083 18),Z2103,Z3327⟩,⟨(R u65 Z447 65),Z1311,Z2342,Z3635⟩,⟨Z654,Z1547,Z2681,Z3903⟩,⟨Z816,Z1887,(R (R Z2960 u123 123) u125 125),Z4070⟩⟩,⟨⟨Z305,(R (R Z1151 u31 31) u55 55),(R u98 Z2152 98),Z3451⟩,⟨Z530,Z1432,Z2371,Z3733⟩,⟨Z703,(R u95 Z1634 95),Z2736,Z3940⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1937 98),Z3007,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1000 82),(R u104 Z2044 104),Z3091⟩,⟨Z347,Z1211,Z2228,Z3521⟩,⟨Z597,(R Z1498 u125 125),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3808⟩,⟨Z777,Z1781,Z2789,Z3980⟩⟩,⟨⟨(R u1 Z199 1),Z1052,(R u104 Z2063 104),Z3223⟩,⟨(R u1 Z414 1),Z1268,(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨Z631,Z1532,(R (R Z2645 u119 119) u123 123),Z3874⟩,⟨Z795,(R u104 (R u98 Z1837 98) 104),(R (R Z2907 u119 119) u128 128),(R (R Z4048 u27 27) u91 91)⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1103 82),(R Z2114 u97 97),Z3339⟩,⟨Z462,(R u82 Z1325 82),Z2357,Z3644⟩,⟨Z664,(R u127 (R u95 Z1589 95) 127),Z2692,Z3913⟩,⟨Z820,Z1894,Z2965,Z4078⟩⟩,⟨⟨Z310,(R u95 Z1157 95),(R Z2166 u108 108),Z3460⟩,⟨Z543,Z1438,Z2377,Z3741⟩,⟨Z718,(R u95 Z1640 95),(R (R Z2750 u119 119) u125 125),Z3949⟩,⟨Z953,(R u104 (R u98 Z1944 98) 104),(R Z3017 u114 114),Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
