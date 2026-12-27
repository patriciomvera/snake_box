import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2400130 : Store4 := (node (node (node (node (node (lf 1138823) (lf 106115288719529) (lf 136904835915945) (lf 13825359950)) (node (lf 12013707411) (lf 118211393167559) (lf 136905641238745) (lf 12013707411)) (node (lf 1008911880117485712) (lf 132506252353743) (lf 10939990040) (lf 1008911880117485712)) (node (lf 96768768688270) (lf 8265118743802991411352) (lf 11677958190) (lf 96768768688270))) (node (node (lf 13355901063) (lf 279255615845777434) (lf 7584211051) (lf 15033319520)) (node (lf 14429659287) (lf 14564270279) (lf 974959) (lf 14429659287)) (node (lf 1368103) (lf 14564368595) (lf 10201563160) (lf 1368103)) (node (lf 132503030849681) (lf 15101305045) (lf 548922) (lf 132503030849681))) (node (node (lf 7453250302387237781643) (lf 4228309039) (lf 132507057856689) (lf 16643981418)) (node (lf 1269787) (lf 14832738507) (lf 8657838145) (lf 1269787)) (node (lf 11879653543) (lf 4353854988144777674774) (lf 10469998620) (lf 11879653543)) (node (lf 12148170901) (lf 15101305049) (lf 123158187999296) (lf 12148170901))) (node (node (lf 11745222795) (lf 1630403) (lf 8121147495) (lf 11745222795)) (node (lf 1286297) (lf 114363102478534) (lf 95667175669776) (lf 1286297)) (node (lf 12685025453) (lf 123709622509781) (lf 1335420) (lf 12685025453)) (node (lf 100617327796375) (lf 4353927054535982366758) (lf 15436636262) (lf 100617327796375)))) (node (node (node (lf 1204363) (lf 136901614297257) (lf 8855486620552901755048) (lf 15369683030)) (node (lf 14161240211) (lf 127008023109831) (lf 136905574121656) (lf 14161240211)) (node (lf 1859747) (lf 132506252353737) (lf 105563317338136) (lf 1859747)) (node (lf 35737416622097) (lf 1810643) (lf 13087719478) (lf 35737416622097))) (node (node (lf 900812294115631238) (lf 68723570860061) (lf 7449960551) (lf 1876074)) (node (lf 12282159251) (lf 15638077641) (lf 909375) (lf 12282159251)) (node (lf 100616656707719) (lf 14832836821) (lf 10469457948) (lf 100616656707719)) (node (lf 132503030800529) (lf 14832738461) (lf 15033172026) (lf 132503030800529))) (node (node (lf 918828892453707914) (lf 576496490592567352) (lf 132506990543024) (lf 16107143280)) (node (lf 10537361555) (lf 15906513101) (lf 3227973) (lf 10537361555)) (node (lf 12416589993) (lf 119311441649815) (lf 12886237248) (lf 12416589993)) (node (lf 16443187381) (lf 63229100089443) (lf 131954281152576) (lf 16443187381))) (node (node (lf 13892706439) (lf 11953940565911115726914) (lf 7986896983) (lf 13892706439)) (node (lf 1253521) (lf 113813011087502) (lf 13087408144) (lf 1253521)) (node (lf 15906218125) (lf 136904298930391) (lf 11677491246) (lf 15906218125)) (node (lf 101167352037526) (lf 127558852821158) (lf 16107724912) (lf 101167352037526)))) (node (node (node (lf 1597587) (lf 136902151184553) (lf 495455339820105770) (lf 14362230870)) (node (lf 954862087250813074) (lf 8486466157489772093634) (lf 576529479565672540) (lf 954862087250813074)) (node (lf 1482915) (lf 8855446076609772716176) (lf 117657945423896) (lf 1482915)) (node (lf 106114751783085) (lf 1728667) (lf 15369420854) (lf 106114751783085))) (node (node (lf 11476770955) (lf 105565801316508) (lf 7449927727) (lf 1876092)) (node (lf 14429642887) (lf 1663051) (lf 8658067569) (lf 14429642887)) (node (lf 127005338427527) (lf 16443416725) (lf 117658213859356) (lf 127005338427527)) (node (lf 8855301943827363070096) (lf 6376054863) (lf 16107044922) (lf 8855301943827363070096))) (node (node (lf 9731956875) (lf 12953559217) (lf 531488535422451762) (lf 9731956875)) (node (lf 1286173) (lf 1695823) (lf 3342687) (lf 1286173)) (node (lf 1400875) (lf 118761685926038) (lf 15033172003) (lf 1400875)) (node (lf 1499191) (lf 1876195) (lf 13825065027) (lf 1499191))) (node (node (lf 1187857) (lf 1745097) (lf 7986667575) (lf 1187857)) (node (lf 1843345) (lf 62127843434513) (lf 15369109520) (lf 1843345)) (node (lf 4058562945784431853582) (lf 136903762043033) (lf 123156980039726) (lf 4058562945784431853582)) (node (lf 35737953558553) (lf 1908841) (lf 1015875) (lf 35737953558553)))) (node (node (node (lf 10134610055) (lf 34638576115755) (lf 68727060930605) (lf 15369764960)) (node (lf 10268893331) (lf 8486466157489704943750) (lf 1056887) (lf 10268893331)) (node (lf 1482925) (lf 14295916691) (lf 10201415704) (lf 1482925)) (node (lf 97318524493969) (lf 68725987057749) (lf 12214747190) (lf 97318524493969))) (node (node (lf 13624270987) (lf 4362592311) (lf 4722875450107926216784) (lf 136354877866086)) (node (lf 12416393367) (lf 13893197963) (lf 8658034785) (lf 12416393367)) (node (lf 8486322021408760414342) (lf 4353854988144777773126) (lf 10469851164) (lf 8486322021408760414342)) (node (lf 98968060313746) (lf 576514084926357592) (lf 12885450816) (lf 98968060313746))) (node (node (lf 113809185431687) (lf 581699) (lf 68727597867123) (lf 113809185431687)) (node (lf 1269911) (lf 114912858300615) (lf 3219847) (lf 1269911)) (node (lf 94569476931722) (lf 66526963769431) (lf 1335402) (lf 94569476931722)) (node (lf 4353710855362368028694) (lf 1892455) (lf 15033172035) (lf 4353710855362368028694))) (node (node (lf 14026940557) (lf 1876181) (lf 4722911483303528562776) (lf 14026940557)) (node (lf 15101075613) (lf 114912858316945) (lf 9664610320) (lf 15101075613)) (node (lf 97318524510351) (lf 136904298930377) (lf 11677810734) (lf 97318524510351)) (node (lf 66524816023577) (lf 136905372803303) (lf 15369617486) (lf 66524816023577))))) (node (node (node (node (lf 1204359) (lf 106115288719513) (lf 136905372803273) (lf 136353267253326)) (node (lf 12013723795) (lf 127007486189767) (lf 136905641238713) (lf 12013723795)) (node (lf 1368227) (lf 123709085573265) (lf 95667712540696) (lf 1368227)) (node (lf 96768768655502) (lf 9150562459341049888920) (lf 12214288438) (lf 96768768655502))) (node (node (lf 13356032135) (lf 1548349) (lf 7584211047) (lf 136354475212896)) (node (lf 100615582834823) (lf 15638012103) (lf 974943) (lf 100615582834823)) (node (lf 56628540203047) (lf 14832804051) (lf 10940022812) (lf 56628540203047)) (node (lf 132504104607917) (lf 15101305037) (lf 1597498) (lf 132504104607917))) (node (node (lf 112710479093899) (lf 1581121) (lf 132506789224625) (lf 1015914)) (node (lf 10537361555) (lf 15906480331) (lf 3350935) (lf 10537361555)) (node (lf 12416524455) (lf 4353854987594686316566) (lf 11678277678) (lf 12416524455)) (node (lf 16443154611) (lf 15101305041) (lf 15369502784) (lf 16443154611))) (node (node (lf 13892706443) (lf 1663171) (lf 8121147479) (lf 13892706443)) (node (lf 1286289) (lf 936862535504150670) (lf 100065222246416) (lf 1286289)) (node (lf 11879686285) (lf 136903762043093) (lf 100067235512366) (lf 11879686285)) (node (lf 828762948696850582) (lf 4353927053985891008550) (lf 868419) (lf 828762948696850582)))) (node (node (node (lf 1335435) (lf 136901614297241) (lf 9150634525732254580904) (lf 126458199326806)) (node (lf 14161436819) (lf 118211393151111) (lf 136905573990584) (lf 14161436819)) (node (lf 10773348927599370633250) (lf 132506252353681) (lf 10201096216) (lf 10773348927599370633250)) (node (lf 62126769446959) (lf 1810635) (lf 113261912113206) (lf 62126769446959))) (node (node (lf 900812294652502150) (lf 68723839311901) (lf 7449960527) (lf 16108003440)) (node (lf 14429642899) (lf 15638143177) (lf 778303) (lf 14429642899)) (node (lf 127005875314855) (lf 16443449557) (lf 105563585773596) (lf 127005875314855)) (node (lf 7084346957107568115856) (lf 1008927826794610844) (lf 1876026) (lf 7084346957107568115856))) (node (node (lf 918828892453732493) (lf 576496490592567344) (lf 132506722107568) (lf 16643981426)) (node (lf 10537361547) (lf 15906611405) (lf 3293509) (lf 10537361547)) (node (lf 11879653513) (lf 118211661586583) (lf 1597603) (lf 11879653513)) (node (lf 16443220149) (lf 125359560868002) (lf 12885835840) (lf 16443220149))) (node (node (lf 113811198697607) (lf 1646787) (lf 7986896951) (lf 113811198697607)) (node (lf 1581209) (lf 1712209) (lf 113259361976336) (lf 1581209)) (node (lf 8707709976289488486540) (lf 123709622509721) (lf 13087653934) (lf 8707709976289488486540)) (node (lf 100617260679318) (lf 1044962122311188646) (lf 1597554) (lf 100617260679318)))) (node (node (node (lf 873787397950750854) (lf 7084382990303170461848) (lf 495454789460115498) (lf 136353804124246)) (node (lf 954862087519248530) (lf 7896134315035445444742) (lf 576529479565672508) (lf 954862087519248530)) (node (lf 1417385) (lf 1728595) (lf 123155503644696) (lf 1417385)) (node (lf 97318524526737) (lf 1663131) (lf 126456051843126) (lf 97318524526737))) (node (node (lf 13624254603) (lf 105565801250972) (lf 7449731119) (lf 15435907174)) (node (lf 14429905047) (lf 13893214411) (lf 8658067553) (lf 14429905047)) (node (lf 127005875298439) (lf 1761367) (lf 123155772080156) (lf 127005875298439)) (node (lf 1466419) (lf 1576312652513853518) (lf 933946) (lf 1466419))) (node (node (lf 96216999387275) (lf 12953526449) (lf 531488535422320690) (lf 96216999387275)) (node (lf 10537361549) (lf 4058644027621966921742) (lf 3211625) (lf 10537361549)) (node (lf 58827831894059) (lf 118761685827734) (lf 15033720928) (lf 58827831894059)) (node (lf 31339772796951) (lf 1908965) (lf 13826023502) (lf 31339772796951))) (node (node (lf 11879456911) (lf 1876169) (lf 2039929) (lf 11879456911)) (node (lf 1843393) (lf 62128917192721) (lf 126453501706256) (lf 1843393)) (node (lf 4058562945784431820814) (lf 136904298930389) (lf 11677769774) (lf 4058562945784431820814)) (node (lf 66524816023607) (lf 66528037642343) (lf 1597564) (lf 66524816023607)))) (node (node (node (lf 11208351879) (lf 279256166205636650) (lf 132507057627309) (lf 126458870415456)) (node (lf 118207768879251) (lf 7047028807) (lf 1056879) (lf 118207768879251)) (node (lf 1876141) (lf 14430134419) (lf 131951596797976) (lf 1876141)) (node (lf 132503030849705) (lf 68725987057741) (lf 136351656640566) (lf 132503030849705))) (node (node (lf 11476885643) (lf 4362592303) (lf 4722875450107926216752) (lf 15436054630)) (node (lf 14563877015) (lf 927853687049044106) (lf 8658034753) (lf 14563877015)) (node (lf 8486322024707295297670) (lf 3468384250458863616022) (lf 131951865233436) (lf 8486322024707295297670)) (node (lf 100067571941522) (lf 576514084926357584) (lf 13087801408) (lf 100067571941522))) (node (node (lf 11745239183) (lf 614467) (lf 136905641074869) (lf 11745239183)) (node (lf 1269903) (lf 114912858300559) (lf 83572547584016) (lf 1269903)) (node (lf 11879686315) (lf 53332287348761) (lf 16107462768) (lf 11879686315)) (node (lf 4353710854812276670486) (lf 65427989127207) (lf 15033983072) (lf 4353710854812276670486))) (node (node (lf 114910844559501) (lf 1026937276964864194) (lf 4722911483303528562744) (lf 114910844559501)) (node (lf 15100747921) (lf 123709085573321) (lf 136349106503696) (lf 15100747921)) (node (lf 97318524477583) (lf 136904298930329) (lf 131953073193006) (lf 97318524477583)) (node (lf 106115288719541) (lf 132506789404873) (lf 126457662455886) (lf 106115288719541))))) (node (node (node (node (lf 1335431) (lf 136902151184567) (lf 136905372803241) (lf 13825441870)) (node (lf 14161207443) (lf 127008023060679) (lf 136904835801273) (lf 14161207443)) (node (lf 1400995) (lf 132505178595473) (lf 100065759117336) (lf 1400995)) (node (lf 96218677297294) (lf 9150593986187708924056) (lf 105565330604086) (lf 96218677297294))) (node (node (lf 7305658333200028598407) (lf 35738222026781) (lf 7584211023) (lf 15033401440)) (node (lf 118207768879239) (lf 13490512009) (lf 974911) (lf 118207768879239)) (node (lf 100617059377319) (lf 16443416787) (lf 95667980976156) (lf 100617059377319)) (node (lf 132503030833297) (lf 15101304989) (lf 13825065018) (lf 132503030833297))) (node (node (lf 774704907479523466) (lf 292768064666533936) (lf 132506990739664) (lf 16107061360)) (node (lf 10537361547) (lf 13758980237) (lf 3326245) (lf 10537361547)) (node (lf 11342766217) (lf 119311441748167) (lf 12215148598) (lf 11342766217)) (node (lf 12685090997) (lf 15101272273) (lf 126456722931776) (lf 12685090997))) (node (node (lf 113811198697611) (lf 1728707) (lf 8121147447) (lf 113811198697611)) (node (lf 1581213) (lf 114363102478478) (lf 9664151568) (lf 1581213)) (node (lf 15906250925) (lf 119311441764505) (lf 11677417518) (lf 15906250925)) (node (lf 101167352135846) (lf 128108608413863) (lf 1597546) (lf 101167352135846)))) (node (node (node (lf 1597579) (lf 136902151184565) (lf 9150666052578913616040) (lf 14362165334)) (node (lf 7748434236364146507923) (lf 127007486173319) (lf 136904768684216) (lf 7748434236364146507923)) (node (lf 1384611) (lf 8265082710607389065360) (lf 13087473688) (lf 1384611)) (node (lf 62125695688721) (lf 1728715) (lf 117659958689846) (lf 62125695688721))) (node (node (lf 9597722763) (lf 106115557138589) (lf 7449960495) (lf 1876082)) (node (lf 118209782145171) (lf 15638012041) (lf 576525630872207422) (lf 118209782145171)) (node (lf 100617059360903) (lf 16443482325) (lf 13087506460) (lf 100617059360903)) (node (lf 8855301943827497320616) (lf 6510338135) (lf 15435874362) (lf 8855301943827497320616))) (node (node (lf 1171471) (lf 576496490592534576) (lf 65428660183091) (lf 1015922)) (node (lf 1269907) (lf 14832738445) (lf 3244381) (lf 1269907)) (node (lf 15637815465) (lf 118761685926086) (lf 13825761358) (lf 15637815465)) (node (lf 16443154581) (lf 860261) (lf 136352327729216) (lf 16443154581))) (node (node (lf 13892968591) (lf 1679555) (lf 7986798679) (lf 13892968591)) (node (lf 1843353) (lf 62128917192783) (lf 117657408552976) (lf 1843353)) (node (lf 1433647) (lf 136903762043081) (lf 113261375242286) (lf 1433647)) (node (lf 1515577) (lf 127558852591782) (lf 16643981379) (lf 1515577)))) (node (node (node (lf 11208302727) (lf 9150418326558640242840) (lf 1941613) (lf 14362312790)) (node (lf 1237015) (lf 8486430125394151096454) (lf 576529479565541436) (lf 1237015)) (node (lf 1482921) (lf 14430150867) (lf 15369175064) (lf 1482921)) (node (lf 132503030849709) (lf 120960373571738) (lf 12214681654) (lf 132503030849709))) (node (node (lf 10403045515) (lf 103915929829532) (lf 1974385) (lf 131956831289446)) (node (lf 118209782145159) (lf 113813212455051) (lf 8658067521) (lf 118209782145159)) (node (lf 6715398561535624495238) (lf 52232775721031) (lf 15369207836) (lf 6715398561535624495238)) (node (lf 63225878470707) (lf 1843297) (lf 16643981370) (lf 63225878470707))) (node (node (lf 113809185431691) (lf 106115490054320) (lf 531487984525656114) (lf 113809185431691)) (node (lf 14832345229) (lf 4058707078566841466894) (lf 3309929) (lf 14832345229)) (node (lf 96218878664843) (lf 118211594469526) (lf 1876131) (lf 96218878664843)) (node (lf 4353710855362368127014) (lf 1941733) (lf 14362001475) (lf 4353710855362368127014))) (node (node (lf 14026940559) (lf 1745101) (lf 66528440393817) (lf 14026940559)) (node (lf 12953297049) (lf 123709085573325) (lf 9664544784) (lf 12953297049)) (node (lf 4058562945234340462606) (lf 123709622493337) (lf 15369355310) (lf 4058562945234340462606)) (node (lf 31339772715033) (lf 108807456308923179341512744) (lf 117661569302606) (lf 31339772715033)))) (node (node (node (lf 13355835527) (lf 279256166205636634) (lf 131957302001836) (lf 15033253984)) (node (lf 10268893319) (lf 7047159881) (lf 1056863) (lf 10268893319)) (node (lf 1876149) (lf 963886882651390098) (lf 10201481240) (lf 1876149)) (node (lf 106114751783057) (lf 68725987057693) (lf 12214829110) (lf 106114751783057))) (node (node (lf 13624369291) (lf 4228341815) (lf 4722875450107926020144) (lf 16107044970)) (node (lf 14564139161) (lf 7315628109) (lf 8657969249) (lf 14564139161)) (node (lf 7046832169) (lf 4353854988144777773078) (lf 10469916700) (lf 7046832169)) (node (lf 12416622771) (lf 576514084926324816) (lf 113262583201856) (lf 12416622771))) (node (node (lf 13892722831) (lf 680003) (lf 134705476960436) (lf 13892722831)) (node (lf 1237135) (lf 114912858267791) (lf 85771570872336) (lf 1237135)) (node (lf 12684992683) (lf 66526426882073) (lf 1335410) (lf 12684992683)) (node (lf 101717107957927) (lf 4353927054535982596166) (lf 1876163) (lf 101717107957927))) (node (node (lf 14027202705) (lf 1630279) (lf 4722911483303528431672) (lf 14027202705)) (node (lf 15101075609) (lf 132505178595529) (lf 9664692240) (lf 15101075609)) (node (lf 96218744414351) (lf 136903761928345) (lf 11677876270) (lf 96218744414351)) (node (lf 101717107974297) (lf 132506789404841) (lf 13825294414) (lf 101717107974297))))) (node (node (node (node (lf 1597575) (lf 101717107875993) (lf 136904835670185) (lf 123159664394326)) (node (lf 12013756563) (lf 118210990497927) (lf 136905574121688) (lf 12013756563)) (node (lf 1466531) (lf 132506252353741) (lf 10201022488) (lf 1466531)) (node (lf 1450033) (lf 14832787659) (lf 12214362166) (lf 1450033))) (node (node (lf 756688309946753158) (lf 68723839311931) (lf 7584210991) (lf 15436914790)) (node (lf 118209782161559) (lf 14564335817) (lf 909407) (lf 118209782161559)) (node (lf 127005338443943) (lf 14295916693) (lf 100066027552796) (lf 127005338443943)) (node (lf 132504104607913) (lf 14832803997) (lf 14362001466) (lf 132504104607913))) (node (node (lf 918820095555379338) (lf 4722659250934311747632) (lf 132506990739632) (lf 136355548954736)) (node (lf 1286299) (lf 14832771277) (lf 3195205) (lf 1286299)) (node (lf 15637749927) (lf 119311441748119) (lf 1335354) (lf 15637749927)) (node (lf 12416622741) (lf 123709823844560) (lf 12885770304) (lf 12416622741))) (node (node (lf 11745222791) (lf 1859779) (lf 7986896999) (lf 11745222791)) (node (lf 1843357) (lf 114363102445710) (lf 105562780467216) (lf 1843357)) (node (lf 15906349229) (lf 123709622509769) (lf 105564793733166) (lf 15906349229)) (node (lf 101167352135830) (lf 127558852821190) (lf 16107044931) (lf 101167352135830)))) (node (node (node (lf 1335443) (lf 136901614280857) (lf 495455339820105802) (lf 131955757547606)) (node (lf 954848893111279762) (lf 127008023044231) (lf 68726792364093) (lf 954848893111279762)) (node (lf 1417379) (lf 8855378520966094717072) (lf 113259898847256) (lf 1417379)) (node (lf 62126769446929) (lf 14161633435) (lf 123157516910646) (lf 62126769446929))) (node (node (lf 10403029131) (lf 106115557073053) (lf 7449927759) (lf 16644874360)) (node (lf 12282159239) (lf 8560262142083443769480) (lf 8658067577) (lf 12282159239)) (node (lf 127005875364007) (lf 14832803989) (lf 113260167282716) (lf 127005875364007)) (node (lf 8855234388183685070992) (lf 6510338127) (lf 868410) (lf 8855234388183685070992))) (node (node (lf 43433863553039) (lf 12953559225) (lf 531488535422451794) (lf 16644014200)) (node (lf 1269899) (lf 8707854109071898132620) (lf 3318163) (lf 1269899)) (node (lf 15637881001) (lf 972895731106496662) (lf 14362632278) (lf 15637881001)) (node (lf 9002857885867424759956) (lf 893029) (lf 12885917760) (lf 9002857885867424759956))) (node (node (lf 7600842263877932630150) (lf 1679561) (lf 7986798647) (lf 7600842263877932630150)) (node (lf 1581201) (lf 53331750412305) (lf 123154966773776) (lf 1581201)) (node (lf 4058562945784431853606) (lf 119311441666201) (lf 117659421818926) (lf 4058562945784431853606)) (node (lf 31339772813337) (lf 127008761233574) (lf 16644595832) (lf 31339772813337)))) (node (node (node (lf 13355786375) (lf 9150449853405299277976) (lf 68727060930667) (lf 15033213024)) (node (lf 47832447000599) (lf 8486466154191170060422) (lf 576529479028670524) (lf 47832447000599)) (node (lf 1876137) (lf 118211795902611) (lf 126454038577176) (lf 1876137)) (node (lf 106114751783081) (lf 1810525) (lf 131953610063926) (lf 106114751783081))) (node (node (lf 11476787339) (lf 4362592315) (lf 62129856946225) (lf 15435972710)) (node (lf 7896026202252887867526) (lf 13758980235) (lf 8658034801) (lf 7896026202252887867526)) (node (lf 8486285992611741450374) (lf 52232641470487) (lf 126454307012636) (lf 8486285992611741450374)) (node (lf 100617462112403) (lf 4722803383716721393744) (lf 1015866) (lf 100617462112403))) (node (node (lf 9731956871) (lf 1597507) (lf 2007157) (lf 9731956871)) (node (lf 8117414155484147122316) (lf 4058707078016750108686) (lf 3252619) (lf 8117414155484147122316)) (node (lf 95669055742114) (lf 1777753) (lf 15436374118) (lf 95669055742114)) (node (lf 4353710855362368126998) (lf 2007269) (lf 14362894422) (lf 4353710855362368126998))) (node (node (lf 11879456909) (lf 1876173) (lf 66528440393785) (lf 11879456909)) (node (lf 12953297041) (lf 132505178595533) (lf 131951059927056) (lf 12953297041)) (node (lf 97318524510375) (lf 136903762026649) (lf 126455514972206) (lf 97318524510375)) (node (lf 66524279136281) (lf 108807751456828358694338600) (lf 123159127523406) (lf 66524279136281)))) (node (node (node (lf 11208417415) (lf 279256166205571098) (lf 130307430383788) (lf 131956428636256)) (node (lf 12282175639) (lf 14027399367) (lf 1056831) (lf 12282175639)) (node (lf 1026919682631073954) (lf 6241853525) (lf 136349643374616) (lf 1026919682631073954)) (node (lf 132504104607919) (lf 12839492372788570325020) (lf 12885426234) (lf 132504104607919))) (node (node (lf 13624500363) (lf 4228341807) (lf 4722875450107657584688) (lf 933994)) (node (lf 7969822186296669536392) (lf 14027432139) (lf 8657969217) (lf 7969822186296669536392)) (node (lf 7046897705) (lf 4353827965996922093590) (lf 136349911810076) (lf 7046897705)) (node (lf 12685058227) (lf 576514084792107088) (lf 117660629778496) (lf 12685058227))) (node (node (lf 113811198713999) (lf 811075) (lf 8121147507) (lf 113811198713999)) (node (lf 10335993998) (lf 113813078204559) (lf 10939924496) (lf 10335993998)) (node (lf 15906218155) (lf 66526963769369) (lf 16644333688) (lf 15906218155)) (node (lf 101717107859607) (lf 4353927054535982596134) (lf 15435874371) (lf 101717107859607))) (node (node (lf 7674638247921714299016) (lf 56630687948871) (lf 4722911483302723125304) (lf 7674638247921714299016)) (node (lf 15101075601) (lf 114912858284177) (lf 85772107743256) (lf 15101075601)) (node (lf 96768768688294) (lf 9150593986187843240136) (lf 136351119769646) (lf 96768768688294)) (node (lf 136901614297269) (lf 136904835915977) (lf 131955220676686) (lf 136901614297269))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1946277818d0ae1 0x194e0c6818f0acd 0x194c270818b09cd 0x108c21285fa8cab) (w 0x1966153827a8caf 0x196e174829f05c9 0x15da32ec655087d 0x15ea32fc635084e)) (q (w 0x197e32f84230862 0x188a330c1890499 0xb92331c61b07e6 0x932332c05f05f2) (w 0x19a60f88667831e 0x9ea335c2a70709 0x7e4126436f86de 0x19be0c7843e8cdb))) (q (q (w 0x19c631a82f309e5 0x752339c4230959 0x79a33ac23903e6 0x51c206467783da) (w 0x19ee00c82e68cf3 0xb9c33ec2bf0cb1 0xbe417f827a8cff 0xad615a827a85ff)) (q (w 0x932340c12302dd 0xbcc1de46838316 0x1a1e03681828d0b 0x1a2611b82390b05) (w 0x1a2e23084630c15 0x1a3621084290c69 0x1a2c31c846d0c25 0x8dc03685648d17)))) (q (q (q (w 0x11c42cd468f8476 0x11942c6469188c6 0xba2348c6910c26 0x11942c9467f8cfe) (w 0x11bc31c469388c2 0x1972349c6930b36 0x54c0b8465d87e6 0x8ec11b85648d2b)) (q (w 0x1a6605980de8d2f 0x1a6e15183e50815 0x5ba34ec227048d 0xb24223469f8316) (w 0x5401546a18896 0xa7c15383528d47 0x10a41f983e08d4b 0xfcc23f46a788c2))) (q (q (w 0x1aae23084af0d53 0xa7c14a82f704f5 0x1abe11382488d5b 0xfe4358c12f07d1) (w 0x17242b385850b8a 0xdc424646b38b9a 0x175c2a780128d6b 0x158c036858a8d6f)) (q (w 0x1aee03080128d73 0x1af62b185890a8a 0x15842f986bb0b01 0x1afe11b824a8d77) (w 0x4a360c4b50c49 0x4a361c5610be6 0x4a362c5bb0a92 0x4a2a9c5530bb6))))) (q (q (q (q (w 0x9ea2a3c5a30a8e 0xa2417046c785f6 0x1b1e1d186c68d93 0xdba365c2b90b79) (w 0x18c2fb436f86ca 0xec430346cd8aa6 0x1b42b846cf875e 0x7b40ec46d18bee)) (q (w 0x17041d685be8da7 0x17d4036856e8dab 0x10236bc6d1075a 0x1b662fb85530572) (w 0x1b6e2b783ad0ae1 0x16f436ec2f504f5 0x155400946df8b86 0x33406780128aab))) (q (q (w 0xec42eb854f0dc3 0x16fc23885848a9f 0x16242a280128dc7 0x1b960aa81808a8b) (w 0x16fc2c681f30c25 0x1ba609781ea8dcf 0x188a375c3710915 0x1bb62c785c103e6)) (q (w 0x602377c3a104f5 0x158408f46f180da 0x130c26245618c62 0xd2c174410b8216) (w 0x16a41d685a68987 0x1bce18d8350898b 0x15b237ac0630d89 0x7aa37bc06300c2)))) (q (q (q (w 0x37a37cc103020e 0x1bd42de46fb80c2 0x98413283548deb 0x170411c858e8dfb) (w 0x1c0603680de8dff 0x1c0e2e6845f0b95 0x1c162df84690b95 0x4a383c19f04a9)) (q (w 0x4bc0c14709819a 0x12bc2e6470b833e 0xa24173470d896a 0x16040cf86488e1f) (w 0x183c1fc860a8e23 0x12cc25786228e27 0x91612285c08e2b 0x15da38bc261052d))) (q (q (w 0x15fc2bd85790d4e 0x1c6e09783ec8e33 0xfc38ec12f0309 0x19417382e5052e) (w 0x89c11285408e3f 0x16b411285368e43 0x149411585808e47 0x98413383ee8e4b)) (q (w 0x11240af817e8e4f 0x4a394c301032a 0x1bd22a1c5430ad6 0x4a2a7c54f019a) (w 0x4a37cc6fd0df2 0x24a2a6c5d30a9a 0x1ab422540938382 0x1cb60ca86a08e57)))))) (q (q (q (q (q (w 0x4da397c31706a1 0xaa420541378206 0x18f2398c449088e 0x6e2399c4290846) (w 0x65c0c147358386 0x119c3084737824a 0xf5c244473988da 0xaac225473b87a6)) (q (w 0xafc188473d854e 0x1cfe17382e9054e 0x1d0631e842d0af5 0x1d0421384210af1) (w 0x15bc1ac857e8e83 0x1d16216861c8e87 0x9d418847478ae2 0x198c21c474984e2))) (q (q (w 0x1d3622c847c8e97 0x9223a7c28d05cd 0x54c10f47518456 0x31c2d485330452) (w 0x8523a9c4ab0182 0x198210ac1130232 0x8723aac4ab093a 0xb2420f4757836a)) (q (w 0x45c0a7844b088e 0x105c1f984388eb3 0x1d760a481aa8eb7 0x12741ce822b0929) (w 0x1d861af847c8ebf 0x1142248c4170921 0x63421e4763836a 0x2c405580128ecb)))) (q (q (q (w 0x1da6224863c8ecf 0x1d6a3b5c3d5083d 0x87a3adc4a7093a 0x6d40ed476d8452) (w 0x1dc60a981748edf 0x75a3b9c4ab094e 0xcde2558453066e 0xf8a3bac1870891)) (q (w 0x7dc28947778242 0x74431186ed01d6 0x19040f985c68ef3 0x129c0c481708ef7) (w 0x8a424a477d8956 0x1c5a3c0c39d0eff 0x2a40094783853e 0xd7c1df4785815e))) (q (q (w 0x1e2622c84948f0f 0xb9a3c5c417092d 0x7dc19b478d8042 0x1164229433788b2) (w 0x1e460da821a8f1f 0x1e56114879382a6 0x7623cbc0cd0aa5 0x7c40ec479983ee)) (q (w 0xba43c182e48f37 0x5623cec2b90f07 0x6140c1879f82b6 0x1e8e0c3824a8f43) (w 0x1e96255849d0d5d 0x4840ec47a783e2 0x1eae0c3824c8f53 0x1eb60f881f30a3d))))) (q (q (q (q (w 0x1d8a3d7c3c90825 0x8d412a47b188b2 0x4543dac1a70f67 0x54c2bf47b78226) (w 0x7cc2b347b98b6a 0x1d7c29747bb8ac6 0x1d7e22c83af0b7a 0x1ef631083af0c01)) (q (w 0x1efe2c783af0b15 0x1f0631183af0c05 0x1f0e30283af0c49 0x12523e2c3c90ec5) (w 0xbf413d47c7873a 0x17dc1d685f48f93 0x1d2e178874a8f97 0x187c169c2f105a5))) (q (q (w 0x4840a881848f9b 0x1f460da81d48f9f 0xfcc3e9c2f3087d 0x11560da84548fab) (w 0x1f5e2ed83af0ba5 0x1dca3e5c6cf0f95 0x2540ec47d98246 0x5740b081808fb7)) (q (w 0x1f7e0a081808fbb 0x1f862a983af0a99 0x9523f1c3250639 0x129c0b847e58402) (w 0xebc2d447e78956 0x1343ec47e98b4a 0x186c1d785fa8fb3 0x1fb604b81d68fd7)))) (q (q (q (w 0x1b1a384c5ef0e11 0xc041e346c78742 0x1a403685428fdf 0x1fce1f8847e8fe3) (w 0x199a3fac0cd0a8d 0x159a333c4ab093a 0x62427b47f780da 0x5b40c587f98af6)) (q (w 0x1fe632a87f88ff7 0x1ff6251849d0d51 0x121a3ffc0cf0d89 0x197421f85cd07e2) (w 0x5be0a9816e8cbb 0xe84400c3190729 0x1bd417d82f504f6 0xba417080690a9e))) (q (q (w 0x16f436a85c30b76 0x10f22a7c5bf0762 0x2dc09788038caa 0x37c1ca80ed0632) (w 0x9c438b84a7093a 0xb7418182eb0046 0xc042e484170a9e 0x171c36a83b10b7a)) (q (w 0xf1a402c5bf0b9e 0xe5436a88050642 0x15242a780230dc2 0x1dc43fb48058b76) (w 0x214403c0df009a 0x129c1ca8805063a 0xec42de81210956 0x153c01186e10b8e))))))) (q (q (q (q (q (q (w 0x16fc2cf85bb0a92 0x1343b987f68a9f 0xe8c13d82fb05ca 0x16ec2cf854f0742) (w 0x16f436a81210b86 0x153e2e385bf0762 0x1732402c1f70b99 0xdd41b98509066e)) (q (w 0xb6414183c704f6 0xacc2e185bb0946 0x37a19bc3b10b7a 0xf9a404c069003e) (w 0x4ec09a8337028e 0x15241e5838b0daa 0x20242e785bb0b86 0xec42de854f0726))) (q (q (w 0x167c2e58585036a 0x2540ed480b8b7e 0x202c03680df101b 0x12ac2518585036a) (w 0xe4c2e5859f0242 0x16fc1d885bd0a9e 0x202c05488069017 0xe4c2cf88090026)) (q (w 0x16f42e3854f0572 0x12ac25385bf0762 0x153e09085490b76 0xd841b382b304f5) (w 0xa041b0827a900f 0xc6c405c35506a2 0x16ec15c82b30026 0x1b12407c5490b86)))) (q (q (q (w 0x204e05688118572 0xa52407c54f101e 0x4bc1aa83510542 0x3c4009806f0636) (w 0x2cc37080df0072 0x20562a785490b76 0x205240bc2df06a9 0xc6c40b480f901e)) (q (w 0x204c370801301be 0x16ec1d785bd0572 0x203c2e048138a92 0x37a407c54f1026) (w 0x7c0118355071e 0x203e2a7880f0036 0x204e1aa839101bd 0x205e00f88158046))) (q (q (w 0x10f240cc54f0036 0x1dc42b3481b882e 0x13409084ab094e 0x1b8405985c701be) (w 0x153c2dd85491032 0xe541e08350903b 0x18440e859e903f 0x37c40f831b0d8a)) (q (w 0xebc2e080b30dc2 0x203c2a785490b76 0x1dc42cf480f9032 0x13403685670b8e) (w 0x12ac25386e101be 0x206409085490b76 0x153c059880f0b7a 0x207614482e8901f))))) (q (q (q (q (w 0x16f42dd82fb0dbd 0x207e1a283c68dbf 0x14aa410c3a304f5 0x2543b748238452) (w 0x11ea412c59f0b96 0x8c1aa482787e6 0xca413d4829803e 0xb1c35283511057)) (q (w 0x167c0da880d105b 0x20a437083950b96 0x170c2dd84ab0946 0x16142a781210a92) (w 0xa2409d482f901e 0x20a417282e100da 0x20bc407854f0a92 0x20c603682e4905f))) (q (q (w 0x128c1b3880d06a1 0x16142a781210956 0x167c0da86ef101e 0x1b841ca85cb0746) (w 0x16f41d785c11052 0x15242e185bb105e 0x20be40785850a9e 0x159a419c28105c1)) (q (w 0x20d6362877300c2 0xd1c06f804d0036 0x20d241bc54f0242 0x37c1a9804d003a) (w 0x20dc406854f0242 0xc6c09084ab0946 0x167c0da85c70722 0x20bc2e5880f0b0a)))) (q (q (q (w 0x1a437a480d8a9e 0x33406f46f58b7a 0x8c37080de905f 0x173241ac5bb0a92) (w 0x20de22b8459090e 0x12ac25188251069 0x203e40785850242 0xb7c14a826f0575)) (q (w 0x139a412c0230072 0x111407885c905a6 0xd8433e827b0586 0x209414283e506a2) (w 0xebc2e087670636 0xb7c01c85bd0026 0x9f4011880f009a 0x15242e185bb094e))) (q (q (w 0xb4e40682b10a9e 0x153c18d80ab06a9 0x16ec2a4801305a6 0xd9c1c6834c901f) (w 0x203416983af0b82 0x203c40686cb0a9e 0x20d61d786ca904b 0x9ec18a83610699)) (q (w 0x153c2e185bb056e 0x20d42e0882505a6 0x1dca169c80d101e 0x2064169454f809e) (w 0x20360c2856685a7 0x1114224814d0815 0x1db6255876c901f 0x20661b0836704f5)))))) (q (q (q (q (q (w 0x7b40fb81e90b09 0x5440a9880c904b 0x20e61458354901b 0x1e6241dc39301bd) (w 0x9ea41ec4ab0946 0x1164227483f86f2 0xd3e40c834e9083 0xf2c1f787af0b89)) (q (w 0x170c2dd84a70b96 0xb7c15882d30a92 0x167a421c5c71076 0x171c3fb884302a6) (w 0xc6c37a48439076 0x211e0898216908b 0xec42df838d06a9 0x173a424c8430b7a))) (q (q (w 0x20942e5884b8e9a 0xdac1b485090b9a 0xc6c426c35106ae 0x1274424801d0026) (w 0xb4c2a485bb0946 0xebc2e0883b0072 0x210c2de83b10b7e 0xb041c3834e9077)) (q (w 0x210e40c8352869f 0x128c24e88251095 0x14241ab85cb05a6 0xd4c1b583690b9a) (w 0x1b8403482e8904b 0xc6437a4849872a 0x16f417082e90dbe 0xec42de88491097)))) (q (q (q (w 0x15242dd88250b7e 0x1bd417448259076 0xd541d7831b0b7a 0x20ec41286d50b82) (w 0x1a94191827a904b 0x170c2dd82c706aa 0x20ec2de82e1104a 0x17041d188428647)) (q (w 0x170c2dd8323075e 0x1b7c1704323904a 0x1b541d885bd0742 0x20ec41283230b7e) (w 0x12340e4845c8647 0x20dc24a4825890e 0x54c3b648438b96 0xb9400e86e08edb))) (q (q (w 0xc8c41d85490b76 0x128c24e884c909f 0xc8c40f884d85a6 0x213c2de83b10b7e) (w 0x21461d08820903f 0x16fc3708287103e 0x16ec42785bd0762 0xa1e19185490b86)) (q (w 0xa841cb849d1085 0x167c11483230546 0x16ec1d083a304f6 0x173c1d2852b0b86) (w 0x8a43c98584903f 0x16f429581eb0fee 0xec407380df0116 0xc841a285bf063a))))) (q (q (q (q (w 0x172c2e785c70b3e 0xa1c40f8395078e 0x20ec16985bb0956 0x1db42b342878646) (w 0x129c24e865c8f27 0x17142e482eb0caa 0x1524009803b030a 0xb4c19182dd0b76)) (q (w 0x37c14383010606 0xd844058317064a 0x170c2dd82890516 0xbd419182dd0dbe) (w 0x1e4a32ec2870b7a 0x16ec14b80010f42 0x171c2cf82d30a92 0x1e8414686e08f43))) (q (q (w 0x304063852b0b9e 0x16f416e865d01be 0xa1c14f85490b76 0xe44426465d8646) (w 0x1e8632e83b10b7e 0x17242b386550d29 0x4c03a830700c2 0x742e3859f04f6)) (q (w 0x37c18a831b009a 0xec42df87a1072a 0x16ec25584a70cba 0xa7c41d85490b86) (w 0x1bba32ec323050e 0xa1c14f865d058e 0xa1e19185c30b76 0x7a42e687b10b09)))) (q (q (q (w 0xea408080bd06e2 0x128c2e7832904f6 0xd4402e828105a6 0x21142e383c90b3e) (w 0x1b842e585c301be 0x17142dd85490516 0x17041d785bd0512 0xe5414386d50646)) (q (w 0xa2c37080df108a 0x1b542e083af0b7a 0x16ec41d8323050e 0x130c1ca42878a92) (w 0x1d9c06780630647 0x55a261c5490b76 0x60c02084090226 0x1f403c8305106e))) (q (q (w 0xe9c1e481010ec6 0xd24144827b0b8a 0x171c2cf829f058e 0x130c17282e90b9e) (w 0x18c41a80cf0b96 0x2cc3b380a10b0a 0x128c2e083af0b7a 0xb4c2a485c30b76)) (q (w 0x8a410d4079850e 0x1f142cf44c3836a 0x172c41b84a30b8e 0xa8c14285c50b9e) (w 0x2cc2c28389069a 0xe841d1827b1032 0x1e414385c30b76 0x1e8615982e28cbb)))))))) (q (q (q (q (q (q (q (w 0xa1c2a485bb0ecd 0x1614261852a8ecf 0x159c0a980b301ce 0x6142e385cf0b3e) (w 0x12ac1ca803f0072 0x197403c828705a6 0x171a03cc7670b96 0x14ac0c285cf0f26)) (q (w 0x32c01d80350b3e 0xb4c3b380790182 0x2cc22a858480f3 0x167c1f785c50792) (w 0x16ec25185c70796 0x172c16985490b86 0x1e4143834b0626 0x11561f9843a80f3))) (q (q (w 0x102232ec1231079 0x1d9e243848b029e 0x1e4e253849d087d 0x6c40a4814d0919) (w 0x1ec60c1818502aa 0x1b54169833707dd 0x173c2e183cb0716 0x16142cf85cb036a)) (q (w 0xec42de82b90f0a 0x16ec2a482870b7e 0x2034209433780f2 0x37419b85c50792) (w 0xb4c25385cb0b3e 0xcde14385c70562 0x17241f884170871 0xa5c175830107d2)))) (q (q (q (w 0x1bd4138802105ca 0x1274042831d1096 0x1b5414382d3094e 0xf2c19b83b10b7a) (w 0x173c2dd85c30a92 0xb4e03c85bf0b8e 0xe5442480210dc1 0x1b7c06e82e48dc3)) (q (w 0xcdc16986e10742 0x16fc36a83b10b7a 0x16ec2a4828700f2 0xa1e17d86dc80f3) (w 0x17943f884170ec9 0x13a42f482e90be6 0xb8417583030602 0x1274006801104c2))) (q (q (w 0x129c34a42d3894e 0x1b417443378956 0x1b5618082e08a93 0x7ac0f38143026d) (w 0x143428080128dbb 0x43608680128a03 0x9ea36fc4590efd 0xf5c41246e18612)) (q (w 0xfcc21f46f5890e 0x18241d885f88ecb 0x15341d886b68eff 0x128c24e847e8f0b) (w 0x13b41d884ea8f8b 0x15b41d8856e8fef 0x183c1d885fe9017 0x12ac24e824c901b))))) (q (q (q (q (w 0xb4e13182d2903f 0x20d62b181f10a05 0x20de2fe83af0c39 0x20ee2b683af0ae1) (w 0x210e25984c10b9d 0x1afa422c2a10525 0x6dc0f34849844a 0x213622f84ac9097)) (q (w 0xd42427c4b30959 0x12d43a8485386d2 0x215625d82488ea3 0x12b220fc2cb083d) (w 0x105c2074857897e 0xa94015440f8842 0xfe42254017802e 0x20fe1b9883e8057))) (q (q (w 0x107a370c3070dc1 0x2166225844502ca 0x1cf4223841b04f5 0xfcc1af847e90b7) (w 0x217e144835490bb 0xb923efc7df0309 0xb9a430c03d006a 0x2541a0486380ba)) (q (w 0x4ac1fe83e890cb 0x21a61af83b890cf 0xef2435c3f107b9 0x9fc1a0486d85de) (w 0x21c61ce83b890df 0x37a439c0a70a05 0xbac1dd487580c6 0xd34010835090ef)))) (q (q (q (w 0xb9400e82e090f3 0xede17583b690f7 0xd3243ec72510a9 0xa5a43fc879052a) (w 0x10e214bc2e110f6 0xda41e3488187e2 0x221607985669107 0x7c09b48878d2e)) (q (w 0x1232444c1e503ce 0x89c10d488b9102 0xb241e3488d846e 0x2140f3488f8596) (w 0xfa40a1848c9123 0x4ac1f448938802 0x9a244bc401112b 0x8c14944c98992))) (q (q (w 0xfba44cc3e707d2 0x19e41f7489b851a 0xfe4243467987ce 0x227e00d82e6913b) (w 0x1022450c23d0ac9 0x229624688a3828e 0x9a2453c86b0919 0x12dc23c44cb8996)) (q (w 0x21fa454c3f308c2 0x12d425648ab86d2 0x22be4358444915b 0xf72458c3570771) (w 0x54410d48b384fe 0x1eec0fc8872916b 0xe5c1dd47bb8ace 0x22de144834c90e7)))))) (q (q (q (q (q (w 0x12b245cc3f90889 0x1a5c2b348bb8962 0x22f64508563040a 0xb5245fc1f910a9) (w 0x7c412648c184fa 0x2316102848a9187 0x24a0a2c1450d45 0x41c0dc40818102)) (q (w 0x4d608181348127 0x117209dc1030275 0x4241e541b987ae 0xa6613082988797) (w 0xa4a148c2610521 0x4140ab429384c2 0x566082815882af 0x4e218ec2650639))) (q (q (w 0x41c0dd41398206 0x11761e9869a8377 0xaea14ac2610529 0x98c33e42bb84c6) (w 0x10261e984088cfb 0x1072206c3d30819 0xf4c205441d87aa 0x1a6e08387348817)) (q (w 0x1fc2351c2430ff1 0x9943f1473580c6 0x1e7e082879e8fc7 0xfd23f8c2611089) (w 0xf341fb43f5879a 0x1fe625e868487ef 0x1a72356c2610d59 0x157c384469d846e)))) (q (q (q (w 0x20b637e882c8e13 0x1c7a422c46b08a1 0x8f40ed471f801a 0x1d8e2358762918f) (w 0xee2464c3ad0681 0x98c1a748cb8982 0x1cae130872a869f 0x91242ec4b910b9)) (q (w 0x1843d842458dfe 0x9a626382688dff 0x9a21d9c4d10765 0x135c264426989b2) (w 0x132626784ca898f 0x4a081c1030025 0x42400941118222 0x41608280128213))) (q (q (w 0x4a083c1070025 0x155c009410f821e 0x133e2ae80128997 0x4a268c55b0025) (w 0x157c00944d78a46 0x148e2ac801289b3 0x47a009c4df0025 0x2c08f4005800a)) (q (w 0x3e007811e8017 0x155208fc54b023d 0xf441e544df8bba 0x11760a3845c8797) (w 0x47a084c2670211 0x1b3c36b411f8bba 0x132e2f084ca8a97 0x1342267c5eb099d))))) (q (q (q (q (w 0x14b426b44d18bd2 0x13662f784d889af 0x4a291c5e50a45 0x12d434e401389d2) (w 0x14b6232867489d3 0x21722aac0010e3d 0x10a4256455788c2 0x44c205844a8ab3)) (q (w 0x41a2adc76b02ca 0x11222aec00b000a 0x21436e455f8596 0x89c35f45dd8006) (w 0x1a7615982968ceb 0x12b236bc7410959 0x5943b5471f8856 0x200a3d8c4450896))) (q (q (w 0x15e2401c2eb0606 0x8ac125485d8e3e 0x1eae3d58448919b 0x2c00780050a85) (w 0x23461fc8858919f 0x112a33bc1b30ced 0x792469c3f90f46 0x11ac25648d58282)) (q (w 0x10a445948d78ac6 0x15ac2ba86ee9167 0x236600d81028ddf 0x150a264c4c909a9) (w 0x116445444d58072 0x2376189833891b7 0x199a46fc1ed0499 0x105c24948e183f2)))) (q (q (q (w 0x1c7e22f871e91c7 0x1c7c2b687ef0dad 0x117c3778579110e 0x24a38fc57d0afe) (w 0x3342a148e5801e 0x89c42a48e7819e 0x1604079856703f2 0xdd428188870aca)) (q (w 0x15ac2ba827b0e3e 0x105c401471f8afe 0x202c07987ef0af6 0x1eec3a848e9894e) (w 0x39c07985250ace 0xf1c474831506a2 0x8ac45f47bb8956 0x3cc292856711d3))) (q (q (w 0x1eec1ba850301ce 0x1c7c25585790b02 0x15ac2ba827b0afe 0x11a425643758dde) (w 0x1eee46f848a8e3f 0x15dc475c4670959 0x23be1fc889891db 0xfa4478c1df06a1)) (q (w 0x81444548f3891a 0x1d0420b880311ae 0xf1c078830e9117 0x15ac2ba827b06e6) (w 0x15b246bc3750dde 0x23ca47ac88710ba 0x15bc2bb831507f2 0x11ac23484670ac6))))))) (q (q (q (q (q (q (w 0xdcc2be88d711ea 0xf2c2ba827b06ea 0x222c2bd48d78ad6 0x221c2c088d70fde) (w 0x15f41e382eb0af2 0x9ec1ba83730dde 0xfa2445c56b0aea 0xfe444980b3026a)) (q (w 0x21fc1a888790796 0x202c078830f062a 0x15d413d8373078e 0x89412548798ad6) (w 0x23ce102848c91af 0x160420b80f31005 0x15ec1e384a70af2 0x222c43c83730fde))) (q (q (w 0x15d413d86ef06ea 0x22c2ee43758ad6 0x1bbe2ba88ce8bbb 0xd4209fc13f07e9) (w 0xfec1f343f58142 0x29c09a4803850a 0x1124154844690f3 0x233e05083529117)) (q (w 0xaea47ac1870d7d 0x4fc23e48f78586 0x4fe13484d308f2 0x9a626384cd073d) (w 0x6cc0e981e70ac5 0x74e0f6809508a6 0x15f21cfc0cb0a85 0x114e2bf885d08be)))) (q (q (q (w 0x12420e9c1d30679 0xa8c1f4449188b2 0xbb41de44c787de 0x134e0f68248899b) (w 0x150a47cc28f06a5 0x79a04dc0a50136 0xaac3d840a5810e 0xc24183837491f7)) (q (w 0xfec3d848fd878e 0xe741dd43fb84de 0xea41d3827a91ff 0x234e43b88d2874f) (w 0xeea480c2a31049 0x13241fb490385da 0x1326102825487ef 0xb0c41283450729))) (q (q (w 0x11143d8889904ea 0xf2c1fc83e707f6 0xf9c0118134920b 0x6f4049490787d2) (w 0x4cc484c1eb03d2 0x23442bd490b815e 0x21cc2ba82eb05da 0x15e421588ed08a6)) (q (w 0xa141b6835290e7 0x19f6190867c921b 0x9ea487c40304f5 0xf9a488c36d06c6) (w 0x2d447c491387fe 0xf9c150889891f3 0xdf41bb827a922b 0x79c0e181b886fb))))) (q (q (q (q (w 0x24661968824922f 0x196248dc3f9113a 0x209232cc329058e 0x209248ec2710806) (w 0xc54478491f87fe 0x226424683e9120e 0xfe448e8893104a 0xa7409e83f69243)) (q (w 0xe641cd8439087a 0x15a42b983bb077a 0x160417683d908e6 0xb44490857b08a6) (w 0x105c229856b0aea 0x15d42b589210af6 0x114c2c0842b05a2 0x1494064839e827b))) (q (q (w 0xee4175839d120a 0x16042ba856b077a 0xfe448a83e7051e 0x4f41ab845305a2) (w 0xe7e2bc856b0796 0xd5c1cf84cd0af5 0x15e42b583cb027a 0x10ac2b8857d11da)) (q (w 0x21cc2be413d8af2 0x209209ec571027a 0x20921cfc2710552 0xe7c1ba82751102) (w 0x114c1e382eb0aea 0x16042bc8417084a 0xfde09e88fd0af6 0x15dc21788eb0af9)))) (q (q (q (w 0xe841d18375123e 0x15d4229813d07ee 0x15bc234885c87ef 0x114c09e83f706d2) (w 0x824246413d8afa 0x9c413a837487ef 0xafc160888288a7 0x102408a81b88583)) (q (w 0x21ce449890690bb 0xfea440c22711a5 0xfe42bb48d3854e 0x23b62bc84290e82) (w 0xf9a458c8b10ae1 0x239c1ca48fd8512 0x111442c87b10586 0xa8414b48e78aea))) (q (q (w 0xf241ee490585c2 0x1b2413e8577123f 0x19ec1a9492185c2 0xfe409b467b8516) (w 0x21dc1704923880a 0x23e418d85430572 0x15dc2b188b70512 0x11a4233846b0ade)) (q (w 0x21ca43bc13d0ada 0x12b247cc48d0416 0x22042b2492590ee 0x123443982050ace) (w 0x1604492874111da 0x15f42b8856b0796 0xbcc1dd48739162 0x15dc2ac857891db)))))) (q (q (q (q (q (w 0x15f42b8887710e6 0x135417348739162 0x135614486c90cf6 0xa2426a808506a5) (w 0xdc17244d5916e 0xd4c04d85028cf7 0x21e204dc35706be 0x26c1a985030002)) (q (w 0x217a04dc35706be 0x150c09a8315015a 0xacc15c801b04f6 0x135436482e70556) (w 0x51c14485750ad6 0xfbc0a3809b076e 0x15fc2b8828911fa 0x15b42b583cb10e6))) (q (q (w 0x1d0c1dc409b827a 0x26e43985710136 0x26c1dbc5590aed 0x21cc2bf845f0af2) (w 0xa8c170409b8afa 0x1d0e161844489ab 0x21ce17b83f90d92 0x1ec23e4c2f70f91)) (q (w 0x21de13d82fd0806 0x1b22419c2fd1065 0xb0c2ad48798566 0x22c63a187b08ab7) (w 0xd022adc55b101d 0xfe447e492584fa 0xd5416f8394924f 0x24861f889209253)))) (q (q (q (w 0x1cd4055831b1251 0x159c41a86ae9257 0x37c07280e10166 0x20d62b280c71256) (w 0x239a36bc4690dad 0x25418980df05ba 0x15f423483410672 0xf9c146827d07f2)) (q (w 0x1b5c2b583cb07f2 0x149441a856f018e 0x4f42b68397073a 0x15c42c0809b0afa) (w 0xe5416f80de91cf 0xd0418980951257 0xfc414d81d307ce 0x15cc23c813f08fa))) (q (q (w 0x11641ec84690ad2 0x15ac1e588e70afe 0x15bc06386d7086a 0xe5c1ce8525106a) (w 0xe6c2be813d0ada 0x15c42c0809b0732 0x15bc2348579076e 0xe5c1ce8525106a)) (q (w 0x26c2be813d0ada 0x140a09fc5710b02 0x15bc09f835b01c2 0x4f42b68397106a) (w 0x26c2c0839d0a4a 0x4cc44d409b8ae2 0x74e14683ec827f 0xa241a98085116d))))) (q (q (q (q (w 0xf9c15586788537 0xe6e14189128733 0x4d21f6c0cd0e69 0x119c2ac44798282) (w 0xdbe1b788ce8ad3 0xb941a283ed0729 0x20641d182b305c2 0x15b404d8453050e)) (q (w 0xfb62b58575027a 0xfb42b9c6d70add 0xa1c47d83748cf3 0x1b5e2b5857508a6) (w 0x1cc0a080f30355 0x111422583e90836 0x20d615982e507f2 0xe0a467c31d0729))) (q (q (w 0xf2c41a88e781da 0x19e436b826f0d3a 0x26c229828707da 0x15ac2ba813d0ada) (w 0xb8406e834e87db 0x114c143828105ce 0x15ac2ba813d0ada 0xd3e04d83a306ea)) (q (w 0xa1c1f683c70ae6 0x15b42b5857508a6 0xeda2b9c09b027a 0x15bc234857907f6) (w 0xe8c1ba8573069e 0x114c14383ed078e 0x15d409e856d0136 0x111204dc57d0ad6)))) (q (q (q (w 0x231a09ec27b0596 0x12cc2c0434f836a 0xfe41f343b78136 0x160425a888487db) (w 0x26e04d83b70ae2 0x12321dbc2f5107d 0xbcc47f456b8422 0x3bc07284e10a4a)) (q (w 0x16042bd809b093e 0xcac0dc45738ae2 0x122236bc4890cf3 0x127c1de48358396) (w 0x244e0548092918f 0x24b6254849f0879 0x24be252849f0e99 0x40a498c49f0f11))) (q (q (w 0xd4a499c01f010a 0x10ac2c549358516 0xa2434949378b2a 0xe7446546918d22) (w 0x24ee0fc859a9273 0xba249ec3bd0b1d 0xe3e41c828b071e 0xa2c1a983210cfd)) (q (w 0xd7c3fc493f9072 0x206e210881a9283 0x6024a1c18f0495 0x62c12547a38f46) (w 0x3c0058544928b 0xbbc27149478b22 0x10843d885969293 0xa9c155826f0b2a))))))))) (q (q (q (q (q (q (q (q (w 0x6c0bd84789297 0xb9c21686b888f3 0x25362ca842b0b16 0x6024a3c005128d) (w 0x62433a494f8342 0x254e0ca818092a3 0x2556066809901bd 0x163c1ab84a70779)) (q (w 0x162c175849b0602 0x165421085970856 0x194174494d929a 0xe74465858492af) (w 0x604293859d033e 0xc841ca803b0196 0xc0417b858f04f6 0x19644a584a706ae))) (q (q (w 0x16242c8806505ca 0x165c210859492b3 0x6124acc95912b7 0x25624aec7df0272) (w 0x10b42ca49598572 0x158a4acc9590ac6 0x165c180842d1062 0x20824afc5950842)) (q (w 0x1e7c0c248218652 0x1ec41f289618306 0x257c16f82b312c7 0x158c4ac894d0602) (w 0x164c2108597085a 0x158a4afc5950852 0x10842cb842d12c6 0x25642ca84290b26)))) (q (q (q (w 0xacc4a682d905be 0x1a8423c83e885bf 0xdfc17b83f905ca 0x165c4a5859104f6) (w 0xf2c4af82890842 0x1654214859305be 0x149a4b1c589129a 0xc841ca80c910e2)) (q (w 0xd5c16f859d12c6 0xa342a284a70936 0x25342ca84290b26 0xb7e4af858f12b2) (w 0xca432c88d106fd 0x16442c4895f05be 0xa2421085971296 0x25342ca84290b26))) (q (q (w 0xdfe0d0818285bf 0x24da4a5c12707d1 0x1b417342df85be 0x25660108716929b) (w 0x12b24a3c591128d 0x51c09c495f8982 0x2596093817e92c7 0x259e27182ef0b1d)) (q (w 0x158c35c805b1291 0x165c17884e29293 0x25ae114878a92d3 0x92236fc39d0dbd) (w 0x25be255896d893a 0x10544b8c1530821 0x23ee47d855a92e7 0xba432c80350729))))) (q (q (q (q (w 0x121a4bac2b905c2 0x21743b349199232 0x21ac42c485d904a 0x8a41ce878a92ef) (w 0xd34499835292f3 0x25f61e583ee92f7 0x104a3d4c7a907dd 0x654398497f82a6)) (q (w 0x116442249818226 0x128c25581d6908b 0x2616331843e9307 0x1e2a4c3c1530ef9) (w 0x8a441b8397093a 0xe9c29987c30b52 0xd5415080cd072a 0x1f8418d80ab06a2))) (q (q (w 0x5b42a5806700c2 0x26262ed861900da 0x2f43d581e90dd9 0xf940cf838500f2) (w 0x187c222844911a2 0xca413d82cb1312 0x12ac24e8395105a 0xa5430c85db019a)) (q (w 0x2ac1aa83510542 0x1b403087e10636 0x20b6033816d0a96 0xfe43e0877908fd) (w 0xd5c251849d07e2 0xd441aa82a1052a 0x1843f0831b0156 0x1b40b6854b00ce)))) (q (q (q (w 0x112c350830c9313 0x263615f830c9317 0xe143df80bd03d1 0x1d0c45c83e51312) (w 0x9d402d898d052a 0xd5415082bb0586 0x1f8418d80ab06a2 0x1b40b6854b00ce)) (q (w 0xac43e6882d00c2 0xc6c1aa827d105a 0x152c3f084ef0156 0x1b4402d806700da) (w 0x5b4253804d00c2 0x1d0e055882e8a97 0x1f843e6c82912c1 0x152c3e58743019e))) (q (q (w 0x3942e0482d8722 0x1f0c11482270a66 0x263e0f882489313 0x6124c8c4ab093a) (w 0x12ac0ed8121116a 0x1efc04a854b0946 0x1ef40da87cb0166 0x264e3e580b30f7e)) (q (w 0x75a4cac2251321 0x26244c9499783e2 0x16a42a5882d01be 0x264e0418106905b) (w 0x3bc05b870b0e91 0x3a4188470b81d6 0x4bc3b58447016e 0x6040c1815507ca)))))) (q (q (q (q (q (w 0x9124ccc29f0e2e 0x110c1f4812f0dda 0x61c03e8749113a 0x1c2c03c82271332) (w 0x1c5c3f182750642 0x16a42a5834b063a 0x176c1e5829f0aa6 0x6ec0e742458c4a)) (q (w 0x2c119809f0172 0x66c0cf81950202 0x188a376c07d0e92 0x6d41e48487108a) (w 0xa242c7861b12c6 0x1bb40c189990166 0xe9c1d5832d065e 0x9141ca82c70cb2))) (q (q (w 0xa7c30e86210c4a 0xae406785491062 0x152c2ed86190aa6 0x2582122c5a9105a) (w 0x1c2e00086ed803e 0x128c255876f0c41 0x484054858f012a 0x1c2c122800912c2)) (q (w 0x1522122c54b0b52 0x266e01189998726 0x3342a9899d92c2 0x152c12280df019e) (w 0xf241f14245905a 0x61401d89608a97 0xb9c33e8352905b 0xa2c41c85490cfb)))) (q (q (q (w 0x2686112898e933f 0xd444d1c2a10529 0x269e18d89a586aa 0x44b083911051) (w 0xeb42fa80b101be 0x26a612283af00ce 0x265e25184ab132d 0x17fc179881b0f85)) (q (w 0x1e4077819f09d6 0x254050850f132e 0x61c01d80df106e 0x1d0c0c181850a9a) (w 0xeb41d785f5093a 0x20da4d5c9a9048a 0x12740cf85ff0f16 0xebc072852f073a))) (q (q (w 0xdc43e049ad848a 0xebc2fa81010ebe 0xbcc337475f875a 0xfa445c83f10bfe) (w 0xb0c42a83cb0f82 0xe540f882bb057e 0x1d7c07083a70a1e 0x12ac24e85bd044e)) (q (w 0x1f0c27587bd094e 0x17e61d785f90fae 0x8a44d688b502fd 0x1f0c2fc80e50a5e) (w 0xd541a882a1052a 0x36c06e87e10636 0x6d44d5806100b6 0xeb41d785f50956))))) (q (q (q (q (w 0x16943de89a9048a 0x1f822fcc245075e 0x19d2337c0cf019a 0x25e4297475f831e) (w 0x12743af807901ca 0x262c2ff47c1875e 0x1f0c2d288370f82 0xa84275829507ca)) (q (w 0xd541a8805b02f6 0x40c055831b0e86 0x9141d683af0bea 0x1f064d485f90fae) (w 0x128c255876f0f79 0x37c04a85f90242 0x26a433787c100c2 0x17e612283af0b4a))) (q (q (w 0xca43e0c2bb0729 0x12143f0c38504ea 0xa5409781e907d2 0xc6c1aa83510542) (w 0x37c03080670df2 0x17d42fc87bf0166 0xf2c12283ad075e 0x4b44b047d78fae)) (q (w 0x33c06d866f12f3 0x7a24c5c5f90f7e 0x2f414a89a9825e 0xc6c1aa83510542) (w 0x1f5c03080670df2 0x1efc059898b01be 0xebc1d685f50bf2 0xb1c1ca45f9848a)))) (q (q (q (w 0x110c3a48311063a 0x60c1e5807d07d2 0x20c414f8717025e 0x175c35b82b90a92) (w 0xeb405980a9015e 0x17e403680df048a 0xfa4221860e8faf 0x1e41e586150ebe)) (q (w 0x1c5c27684c501d6 0x9141d6849d016e 0x2400687d701be 0x60c03e8549053e) (w 0x17e403682b91062 0x16ac0da89969317 0xe9c31685150b22 0xc440cf80790202))) (q (q (w 0x2841a58395058e 0x2540c1807d1316 0x343eb806d01be 0xae42a48831053e) (w 0x1eb4124498b8bf2 0x165a4d5c4ab093a 0x166c2ca85930eb6 0x1a9c2d8475b8b3a)) (q (w 0x1c8439185af0b6a 0x95403c875b1356 0xe9c48c8447046a 0x45408b8143083e) (w 0x4e41ca815502ee 0xd2c1a4895d12c6 0x1b406f80a10512 0xa7c175827d001a))))))) (q (q (q (q (q (q (w 0x48415c85491062 0x184c39087888d4f 0x13143088615073a 0xf942988079091a) (w 0x38407580bb0172 0x262c35380b70e2e 0xae42a48831053e 0x9141d6849d0012)) (q (w 0x1f5c2fc806d01be 0x1d6e09081da8d4f 0x18442628961036a 0x163404a84a30956) (w 0x1b406f86a70fae 0x91612283ad0bf2 0x1f5e08281030309 0x262e13082630a91))) (q (q (w 0x1a9c12287430fad 0x1c2c2fc898b00da 0x9162fc806d01be 0x262c066899d0fad) (w 0x17e40368245019e 0x1b4058899e848b 0x1a9e0af84468bf3 0x1522385c19f0201)) (q (w 0x50c01f81390512 0x267603681830302 0xb94144803f12b9 0x51c09a499f85ce) (w 0x187209ac3e707de 0x54c30e416f82de 0x26b613e83e09357 0xd4a4d7c1891091)))) (q (q (q (w 0x26c614588390642 0x26ce25184ab03b1 0x1e5a209c2b10825 0x21242994797819e) (w 0x26d624e80c70b52 0x1efa4d5c9ab0b51 0x26de0d981b503d6 0x7ac0f481fb0125)) (q (w 0x48c3b985469373 0x26ee14483ee8ee7 0x26f60c4849d0ce9 0x4d24dfc1231365) (w 0x8a436149c18512 0x133c0da84ab043a 0x135c2a386f90a8a 0x30406380cf019a))) (q (q (w 0x128c253854a9387 0x24c0f349c58246 0x242409b81150286 0x27260778078938f) (w 0x19440c580ef0b81 0x270a4e5c2450ae2 0x62c35f49c381b2 0x3641c789c2939b)) (q (w 0x10ea4e1c0df071f 0x19fa4e7c48d07e2 0x10644e7834906c6 0x144c0fa81ef0216) (w 0x7b43bc89c30142 0x176c30c84a7093a 0x18944e585510c2e 0x42e19982d10766))))) (q (q (q (q (w 0x42c06f80951365 0x9142b8838f0246 0x42e1c786990b1e 0x1e4a0f7c73b0c5d) (w 0xbcc1ab848d07e2 0x12744df81ed077e 0x206c2bc41f585e6 0x7d6179849d03ea)) (q (w 0x15e42b2849d12d5 0x25412281f5031a 0x1e432988c283eb 0x12ac24e852501ca) (w 0x39440d85388767 0xecc0c688c300f2 0x12ac24e82f303ea 0x54c27241f5848a))) (q (q (w 0x105c27c83c90822 0x230a1d9c0ef09ea 0xecc03c83bf8316 0x106625384ab093a) (w 0x38c03c87251321 0x7d420c84e101de 0x89c28341f5848a 0x1546255849d128a)) (q (w 0xbcc0c6881b0a31 0x140c2a880790766 0x914253849d03ea 0x63446141f58142) (w 0x150c255849d0832 0x140426b80e500f2 0xe5c1ce83230572 0x2ac085824503ea)))) (q (q (q (w 0xe3c06f80b10142 0xece163831083eb 0x106617482e50502 0xc8c1df807901de) (w 0x160429086178572 0x914255849d0d86 0x2c405080ab086a 0x15fa329c38f01be)) (q (w 0x127426c851f0c2e 0x2ac21a82450956 0xe3c06f80b10142 0xc8a30bc65303ea) (w 0x197428047258832 0x3bc39282b90a86 0x2ac04a8435048a 0xe3c06f80b10142))) (q (q (w 0x1a0c2a1465d8c2e 0x12741df85508d07 0x12442bc45518956 0xc8c1cb85510afa) (w 0x1e43d686830572 0x194c0fa86170cba 0x37c05580a10162 0xe3c12284ab093a)) (q (w 0xd7c0fc86aa83eb 0x15460c5881e8923 0x7b41748349139d 0x62c248859b0aa2) (w 0x105c15c84a7093a 0x3bc39244918b3a 0xae42ca849100f2 0x28405885450a0a)))))) (q (q (q (q (q (w 0x158c08584350156 0xe3c34c81f5048a 0xefa085c38f01be 0x189a0fac4ab093a) (w 0xefe1e883d311fa 0x207409a82b90211 0x7d403c44918512 0x164c21a841901de)) (q (w 0xc8c05085170aee 0x1a6424884cb0572 0x37c3a180b1048a 0x217a085c38f0216) (w 0x7d6144881d0cfa 0x3bc29d899500f1 0x146c2d88419074e 0xc8c050810b0c56))) (q (q (w 0xba41408261071e 0x192c3dc84c28217 0x122a20cc64f0c82 0x260a20cc4190da6) (w 0x6d4261c48b03da 0x20f420c853d0a7e 0xcb412284a30956 0x16cc2a585ae8aa3)) (q (w 0xe9c2a885ad0c2f 0x9f425184a70d5a 0x354020455184c2 0x46c13c81570756) (w 0x11643b140d5848a 0x146427f83c90832 0x145c283851d0a42 0x128c255810b0aa2)))) (q (q (q (w 0x2c424880a1012a 0xd2412286990156 0xb1c13d832d074e 0xba4130828105ca) (w 0x1662085c38f0646 0x42c2c985950a96 0x2c424884a3094e 0x35413e86990156)) (q (w 0xc8c12282e5058e 0x166a1d5c2e9071e 0xf741f889190f0e 0x14142ca85990792) (w 0x129c24e858f0b26 0x15fa20cc3970946 0xf240da88450986 0x48c2bc857d0b02))) (q (q (w 0x18dc3ca85368987 0x130c2bb863b0c66 0x16b2261c2450956 0x106426185650246) (w 0xe9c13d832d0756 0x1244050809501aa 0x91434c80ab0162 0xd24140826104fa)) (q (w 0xb9416382eb05d2 0x42a06ac38f0646 0x151426f84cb0246 0x2c424880d50a86) (w 0x9141c786990156 0x133c0a987ae81ab 0x150c29184cb0a8e 0x124406a82b10572))))) (q (q (q (q (w 0x1a6425380ab0162 0xe3c06f8245071e 0xaac151835281ab 0x12ac24e88d68217) (w 0xe4441489088647 0xeae0278172871f 0x35406f838f0cdd 0xa3c4e287ea871f)) (q (w 0x20dc3de835504fa 0x19bc122883b0722 0x35406f838f0f7e 0xebc289438f8e86) (w 0x5a402044198a1e 0xebc297416982be 0x12ac10d89890452 0x54c3d3807901ca))) (q (q (w 0x6d43e182451076 0x1fa441b87bf0f7a 0xe3c05980a10832 0xebc29940d581aa) (w 0x8a403c80e50a5e 0x12ac10d438f844e 0xd4400e89a28833 0x6c484449186aa)) (q (w 0x741f744c3938e 0x26dc10d44df8036 0xe3c3de80dd0956 0x4840ba438f8fd2) (w 0x1fa441b8153071e 0x13425384ab0f86 0xe3e122883b01aa 0x151426587730a45)))) (q (q (q (w 0x37402686f90e6a 0x3541c7806900c6 0x152e3ec80d48a87 0x5cc0c3818d0ed1) (w 0x18a427a827b0596 0x13425384ab0a96 0xe3c02e80dd0dfa 0x48c30b812301aa)) (q (w 0x21622a5c4a3094e 0x8a43c5857b1242 0x15f42c083a70a4a 0x152c2ba85650af2) (w 0x91425184a7093a 0x3541c780dd0dfa 0x18d22a5c38b072e 0x8a43c587e70eea))) (q (q (w 0xe9c0a982cb0a6e 0x16b4319863b04f6 0x12742a583bf0aee 0xe5c37e804d048a) (w 0x9f406d89290652 0xe3c1aa82dd0502 0x3742a1831b06a2 0x25dc2cb42cb81aa)) (q (w 0xf2429382290f16 0x16742c18599074e 0x12742c885930b2a 0xe5c37e84a3094e) (w 0xa0413e80db1252 0xc6c1c7835505ba 0xb2c06a80dd0a86 0x18a44c385aa8597)))))))) (q (q (q (q (q (q (q (w 0x4041d3857509e2 0x2f41c2820500f2 0xca414082cb03d2 0xc6c494835506a2) (w 0x1bf406d804d048a 0x3541c7805d01ba 0xca41a842cb8a86 0xc6c0844543862e)) (q (w 0xb2c144885f07de 0xe3c034806301ba 0x261c31e42cb81aa 0x152e2d884f70af6) (w 0x1e435181730e31 0xe9c244823504aa 0x51c0a0872b0372 0x6dc08981170286))) (q (q (w 0x150c13e82810dba 0x24a41aa813b026e 0x484081831b10be 0x18c02e80690596) (w 0x36c06e86fd071e 0x129c25580d5009a 0x91436d40d5848a 0x21406f413b81aa)) (q (w 0x2a435b42cb819a 0x206c30a438f815e 0x400480b68a87 0x62c4e484ec8aa3) (w 0x150c3064575831a 0x3bc27682f30a87 0x4ec1d68575093a 0xe3c06f461781aa)))) (q (q (q (w 0x197624e86be8ca7 0x89c30a466f80f2 0x131430b80790cde 0x4ec06a83ad0aea) (w 0x15d411386248aeb 0x14cc11486248c2f 0x15d430b807901ca 0x4ec0a984190c2f)) (q (w 0x19bc0da86208cdf 0x15d42c785750c3a 0x15d44e586be8cdf 0x1b6233ec49d0c2e) (w 0x1b3c12281570096 0x2bc4c9468381aa 0x1d32355c1e903ca 0x7b4102862306ba))) (q (q (w 0x35430384a3093a 0x188a35fc0eb0a26 0xfc422b84590912 0x1e435f843b0926) (w 0x1884312867d082e 0x127430b866f0c3a 0x13142ba89cb094e 0xeb430f457581aa)) (q (w 0x15d62ba80d50c1e 0xb9a30bc22b10a9 0x19be17e87b10546 0x14ca33ec097132d) (w 0x89c114807901ca 0x1b3e06a8625098a 0xe02369c3f907d1 0xe6c244848d0656))))) (q (q (q (q (w 0x15d406a87cb07f2 0x131236dc2050db3 0x35409d89ab0832 0x5043d944198d9e) (w 0x2bc09b81150226 0x1afc38cc1e703ca 0x6cc0728625048a 0x131420c81b50b1e)) (q (w 0x163a392c0d50c42 0x189420c81b50d7e 0x1afe06a84c50c42 0x1a0c0d18169088d) (w 0xb9417482f708ba 0x2bc05485530572 0x1afc0f381e501ba 0x4ec3e585750ea6))) (q (q (w 0x3bc07286250c3a 0x10640da858f0366 0x1b6c06a8621098a 0x10640da858f0e4a) (w 0xf2c31084c501d6 0x245a0b4c0d50bb6 0x1224246809f06ee 0xdde2ba83f90db2)) (q (w 0x1df44da804d01bd 0x3a404f84ef0312 0x5a403c813b1356 0x6ce0d9821a8833) (w 0x26ac26284ab03ce 0x1a0e06a86cf0276 0xba417ec2fd0e2d 0x2a42a982b905ca)))) (q (q (q (w 0xddc34180dd015e 0x176c1e587cb0aea 0x12ac3c8468381aa 0x188409d89ab098a) (w 0x1e235fc6cf01aa 0x12ac367816912da 0x7e434186228d9f 0x106428986cf03da)) (q (w 0x5a403c86bf0b1e 0xe4c15c865282d3 0x106602e830505ca 0x15d420c89bd09d9) (w 0x5a41d686150f96 0x106609d80d5098a 0x10642bac7910b19 0x18340a986110956))) (q (q (w 0x185426282270276 0x106606a8169075a 0x81430984590ec1 0x6cc38c468383da) (w 0xf2c12284ab06ee 0x4ec30681530bae 0x14c434184c50452 0x1e4075851101ca)) (q (w 0xeb430886150832 0x127425180d502d2 0x6cc3c486128367 0x13141148611093a) (w 0x1e40728531073a 0x5a41d686150832 0x14c4114857501aa 0x54c20c807901ca)))))) (q (q (q (q (q (w 0xeb430686110c2a 0x35409d84c502d2 0x1340b940d58956 0x5a604b87988277) (w 0x92a0d9c0690e9d 0x7e43aa42458312 0x1066151871686ef 0x19b2262c2a10e2d)) (q (w 0xb522bac4ab093a 0xbc421f468384fe 0x133625e84cc8d7f 0x10e2367c4bf0c91) (w 0x6742e544398962 0x1426746d989f2 0x1236dc62d0016 0x1572392c1970322))) (q (q (w 0x3a2aec1970322 0x142a3472b8b56 0x1cac3a9c5ab0016 0x1d864a3823d0e57) (w 0x1d8e2a2823d0a8d 0x5fa3b4c2411141 0x2c00281050206 0xd446c4773823e)) (q (w 0x1dca3bac18102fe 0x127c23d4773801e 0x3c362447b894a 0x129424f88268efb) (w 0x14005877c8f0f 0x19c362477d8b86 0x112c164876a8f17 0x11642e54791888e)))) (q (q (q (w 0x161411e859e8f27 0x4423ccc20b0f2b 0x1e2a3d7c06100ce 0x19c082478b80c2) (w 0x6540bf818302aa 0x159c11f859e8f67 0x1e4e07587928f73 0x4da3dec4a5089d)) (q (w 0x16fa3dfc01b00da 0x1e042e047c386b2 0x384076859f0a56 0x1e4e075849f0f26) (w 0x3ac3c987990b99 0x1e5409787b88f27 0x1f2e17783ba8f33 0xa4a3ecc5bb12f9))) (q (q (w 0x9fc2df47e7898e 0x50c0bf47e98b8a 0x1f9c3ec47eb8292 0x21c0f5481f8b8a) (w 0x3ac3c985ce904f 0x1e1a41bc6970f27 0x127c47f478788b2 0x8dc17785b70956)) (q (w 0x1a3e34780de9077 0x3b4294883b0b51 0x37c02d84e501c2 0x8dc41b868f0b4a) (w 0x19c06f468f8f26 0x1a3c04f8582906f 0x1a3e3c98239046e 0x17fa41dc6890f25))))) (q (q (q (q (w 0x61241ec2ef05e6 0x1fd2422c83b025a 0x1f5427248a1819e 0x127c2da85b10b5a) (w 0x22823eac2370952 0x1a3c3c98237108a 0x151c066868e908b 0x8dc422806700c2)) (q (w 0x21163c986970f26 0x60a46cc2370e55 0x1a5c096891780ce 0x7f410388d902b6) (w 0x7f642287931076 0x1a3c01d82370fe9 0x7f60fe88450f26 0x85a347c7491061))) (q (q (w 0x17223c9c10106d2 0x33437c47f58d52 0xd7c27f483b8166 0x1a5c3dc48458a7e) (w 0x20ee067883a8f73 0x1b446cc31b0921 0x1a6405980610df2 0x42c20549219076)) (q (w 0x25ae370844a8217 0x12a44b6c2f105a9 0x25de27285a50956 0x85c0a4814f12d5) (w 0x21b24bec0f306c2 0x16c24c1c4ab093e 0x16a41b4897d12ee 0xd541ab827d1306)))) (q (q (q (w 0x7ac0de808b06a2 0x13437e81fd025e 0x1b42d285ab0166 0x248434c805b09ca) (w 0x20ec34c80610df2 0x1bcc37c49218166 0x25de059869900c2 0xc6c1aa82a10fc1)) (q (w 0x7f4273820512fb 0x18437c806d00b6 0x25dc11b80b30d32 0x1f824c4c83b1242) (w 0xa844c185bd040a 0x4bc0f5808b06aa 0x1a623f0c35703fa 0x2cc3f080b311b2))) (q (q (w 0x8dc34c806100da 0x187c20a874a8fc3 0x5f4023844b02d6 0xe1433581eb04de) (w 0x124408583170116 0x17dc0fe84a9093e 0x18640fd800f040a 0xc3422440478402)) (q (w 0xe14206816b84ea 0xd541e582a107d2 0x7ac0bf808b02be 0x93c0078047025e) (w 0x8140fd820104a6 0x1f8430c85c101ca 0x1bf40fe89771312 0x18437c806d00b6))))))) (q (q (q (q (q (w 0x8dc059883b0d32 0x5644b240479242 0x6f410b81130292 0x1fd2335c12f03d6) (w 0x50c0bd810b12d6 0x12442e2808b03d6 0xd841b485cd0cd6 0x7b4252849f06ae)) (q (w 0x170c03086fd03fa 0x2cc079869900da 0x248402386f3046e 0x20ec34c80610df2) (w 0xd7c4c140478166 0x13942da85a906c3 0x24a248c5070b4a 0xd8437b474b8116))) (q (q (w 0x15fc28184e10ae2 0xa240378491047e 0xd441a9874b0dba 0xc6c42f43618166) (w 0x1f8611f87350def 0x15c427089830ad9 0x155c2bd456d847e 0x22c1aa82dd0896)) (q (w 0x1f8436e810b0aee 0x140c2b8856d0e6a 0x7f40f6823f0afe 0x15b610082050166) (w 0x22c2bbc2dd06a9 0x2cc03186f90896 0x1bc00484c28af7 0x16b42ab85b10af6)))) (q (q (q (w 0x16d405986dd0216 0x15ee42f84908aaf 0x1cf439ac7f90b61 0x155c2bd8321070a) (w 0x15b428384e50b52 0x94c077836106ae 0x8140fd820101e6 0x20ec34c80470f72)) (q (w 0x2cc0fe81ed0956 0xd86001890a808f 0x85c09681bd03d5 0x16922abc1fd0f72) (w 0x245c3dc456d90da 0x15ee10081490286 0x15ec2ab80031371 0x20522bdc0b3008e))) (q (q (w 0x11c059857b0036 0x1f8609689088af7 0xc2bd82050f72 0x1e52023c0b3008e) (w 0x1843b1457b8d12 0x94c0c1476380ce 0x1e5602387630af6 0x1d4e3a9823d128d)) (q (w 0xfa23fac00912c1 0x269424288158796 0xc6c008800306a2 0x1e5405587f500da) (w 0xd441ab89828f2b 0x3cc2c787f58636 0x8f435c80ab0af6 0x5b40c0805b09c6))))) (q (w 0x1d8c0c0486d847a 0x251c0c8886d90da 0x15ec1068211047a 0x205c08248d9808e) (w 0x5540be8743102f 0x8f42c4894711b2 0x11c2bd820d0422 0x8d98f2a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,657604719695413264),(11,109412682498185),(21,1121528813870252208),(35,118209916624959),(60,12885680192),(64,116560246309013),(73,12081062034),(77,95663820357678),(82,828762947153215635),(106,1835103),(129,873790146729820294),(130,873792345753075846),(131,873796743799586950),(132,124804368777350),(133,9150634525731381903510),(134,873791246241448070),(135,873793445264703622),(136,873797843311214726),(143,107214464712872),(154,8523413684433464967302),(155,1035923583082487942),(156,1035927981128999046),(157,5276264235128024588326),(158,596757225045801650684908077250),(159,1040455772629557383),(162,109962371203209),(171,11678351531),(172,11544125578),(180,36574359866791184122036249),(181,596758433824011280628315455632),(183,554630386601943883225057583142),(217,127007553347719),(220,16443408564),(221,12215279762),(233,1044962121035858055),(247,15369437304),(250,8523422700980246069390),(254,12416393279),(266,1116994424628682904),(290,4722659250934311673873),(308,307039356319737415769300418588),(323,8412728724089973891266),(328,1035945575865450695),(329,963883583378350214),(330,1035941177416278150),(331,69521130771167260737863874),(332,1035945575865442438),(333,1040450275608486035),(346,68916594069877852527411339),(349,113263389532298),(352,1121520016703463627),(357,14161174670),(361,123708951257183),(367,119309226336310),(382,72846267097940547285344390),(383,8412670175645416308881),(398,117661972979858),(401,427877702687916061),(411,3948031106177258872846),(423,4353949547791886106646),(432,15503646855),(439,8412683683694915371161),(442,8301953677456122576942),(443,4464539943539593912337),(446,9187505488733100589209),(447,1085463728604979342),(455,963870935705796694),(460,74962256293719262833090758),(461,1121523315976560841),(463,1121521666038046921),(467,1026942224498704541),(469,33248374904215516744040465),(473,8855446083207178027152),(475,75264044999737504878420162),(479,125908511481958),(485,1859778),(502,1121528813870399686),(506,118761685926041),(507,1121523865061089449),(509,132506654998729),(516,1080992019110232232),(517,1117020816129196200),(518,1117024664621220008),(519,563012083009732682),(521,914291204677189674),(524,1049465171377447046),(526,16108069036),(527,130307430523052),(540,4612194985665668907088),(553,1013427025824710702),(554,38690090848701209583083568),(558,136355079839911),(572,100067437764751),(573,544999333566079032),(584,74961665885277126497132602),(609,8486326528305781686415),(610,1035947225669755014),(611,127008761258150),(612,1121502422705299632),(613,1035908187906162790),(614,508960090515767375),(615,80273610948722),(616,1080944184179867760),(617,833236304170303548),(618,1049453076279804105),(619,702641815480746012),(620,1116972981198831736),(623,127008760782983),(628,562985691509096496),(640,684627416971264024),(657,80273610948714),(662,544971292731129894),(673,7895782986428170502192),(674,819735405792378934),(675,80273610948666),(676,113813011087535),(677,72541969292395326774714382),(678,927821796849270862),(679,32342270911882144547913745),(680,963870386017198219),(681,1008886590141939808),(682,64685206127272410331078795),(683,614076294751009676923738579007),(684,4722897966456460001342),(685,74962293182703809416749256),(686,564559297937638673671957897362),(687,1085489020191482032),(688,98967590600828),(692,4722884455657577889854),(693,1121523865061171369),(694,62264402513537118950080529),(697,8855446067811665559598),(698,544987786076618777),(699,7933045822529712865423),(701,12886392895),(750,1035943925054292115),(764,1026938926433427591),(779,4612230989720588845085),(808,8264925050529462878257),(809,7896030706951422820438),(810,864786795631353905),(811,126457662546031),(812,1026942225639678146),(813,113813011112078),(814,427877702755115056),(815,131956831797359),(816,4722659250934043238417),(817,9150621011627119288416),(818,932357836364963985),(819,508958989057720337),(820,38689795484596856279998481),(821,5030609568039029571890343912325258),(822,4722911454162846089241),(823,1085481323341619342),(824,8855473062466563088465),(825,4722897969754994884670),(826,576529476142719024),(827,100615380738099),(828,16443449524),(829,936862535503929483),(830,3505273222910215340057),(831,68916778559838786648817806),(832,33249260347934903160397866),(833,33249260492067685570043918),(834,4722875442960160981009),(835,113811266068646),(836,12214345791),(837,136354878636151),(838,131956831281259),(839,72543814277603306002309264),(840,1117006520397512823),(841,136354878374007),(842,33249407921889691860066318),(843,11677474879),(844,118209782169742),(845,16443138194),(846,69521130771167260939190466),(847,34156212980577554080808998),(848,132506722082992),(849,1080959577744744497),(850,118211527385238),(851,1085495065357689003),(852,38690090871220856651710520),(853,873799495061913738),(854,72846267160992591470190726),(855,4722929468561355661368),(856,1044962122311065775),(857,559606930624056423382736355374),(858,1121523864993988761),(859,963850593868234838),(860,819733752497750062),(861,657604169671082030),(862,6715272446999947296814),(863,38689795687281930866655249),(864,123153960140865),(865,80273610948732),(866,864771402066083904),(867,8412728729037776216258),(868,1040449725382910154),(869,914336286801248320),(870,8264798949191549976654),(871,131950053392449),(872,1008884938055467054),(873,1121528813870399654),(874,1085491219147604166),(875,1121523865128206516),(876,797233348962942992),(877,810742502202163314),(878,8486326530506415587462),(879,38690238458685344318971933),(880,8892357587952331268290),(881,963875885588340800),(882,792729753295634571),(883,9150548936445525671993),(884,1040432131183337622),(885,1121530462063755417),(886,788212957448323207),(887,810743601982406702),(888,113811266068650),(889,118761685434515),(890,136904768684244),(891,1040449725315334291),(892,7932924192900087103622),(893,96217603424395),(894,14430003350),(895,616566683083154481839636349067),(896,113811198787734),(897,136352327721024),(898,117660630048832),(899,1085473625686343855),(900,1116977929001156728),(901,72846045570359781437407376),(902,136352327803005),(903,1040449725382910094),(904,869292043183980590),(905,9187528005075795230806),(906,136354475286653),(907,1035945575462789254),(908,69520355899816578129445020),(909,1044962120432017583),(910,1040432130981970062),(911,4722884457306241294398),(912,85766269542459),(913,1035913683047817277),(914,8412584591307564245127),(915,15503745190),(916,8892344067255361183910),(917,98967590600762),(918,1085495067303862445),(919,972895731307430035),(920,74962293209726508034556072),(921,16107036775),(922,8854874056227392274449),(923,869295345141883022),(924,14362271847),(925,16711983288),(926,132505715417264),(927,72543814295617704243101838),(928,16107552879),(929,14429610126),(930,123152752181295),(931,123156980162656),(932,1080987070167130256),(933,14161445043),(934,38690238458686994794610744),(935,1040445877024571527),(936,562985691710423069),(937,6715425585332478951487),(938,427877702486581265),(939,4243030393119402549274),(940,1085469226834428073),(941,6161743979463571816470),(942,7084382987553988771984),(943,4722929494949836054545),(944,819754099772031039),(945,819751349247926335),(946,38690090848701209247350832),(947,75264635363109006095352008),(948,11677458487),(949,15906472108),(950,37782879894063338901184538),(951,35667554709024130031992854),(952,33249407921889691792883726),(953,8412526042313250930856),(954,7158129430352400441490),(955,6161744005855072501830),(956,1117015859333111863),(957,1116998267818156087),(958,864790096045736000),(959,125908444364895),(960,4722929496601250979869),(961,8486466158039661658246),(962,7896134285344537362527),(963,37783396492999085888364600),(964,4722929499351238279228),(965,864787345521631296),(966,936862532081139847),(967,4612231018861203963954),(968,132506721845420),(969,4401815256244570643064535446126736),(970,9187446924343812341823),(971,123155705282656),(972,1040437078246555711),(973,35665710034614558912618518),(974,8486466158035635101830),(975,11879669898),(976,936862535705477262),(977,52896777140706607834316860),(978,563002184586190904),(979,4612113896130075877401),(980,571996609764096025585397456918),(981,72846488431803294284234808),(982,1116976274834137143),(983,873797845257437327),(984,132506722107596),(985,8892204438074592379026),(986,72844901903755158689751196),(987,1085473625417785500),(988,12886327359),(989,75264635254966529005436976),(990,522480785270915135),(991,1035941725024346255),(992,8117513261617339646090),(993,7896071221203106996288),(994,544992735892537400),(995,4722929496601250988061),(996,8892357580805304344770),(997,4722803383716721319953),(998,7933045803833653018759),(999,96216797241383),(1000,35667554709024130099240998),(1001,38689795687281932074614801),(1002,614090803520876339683859619888),(1003,7158124910807975280774),(1004,1040440378459996224),(1005,5571448169104933314598),(1006,103915594293390),(1007,96218677321870),(1008,824254949143756935),(1009,134704537428114),(1010,869298094457880745),(1011,69823804974949734867583110),(1012,8486466149785069477952),(1013,101716571013289),(1014,35666521691354353029759001),(1015,1085491220020134095),(1016,977398780709625990),(1017,8596759265629327523896),(1018,64985297489590907845468177),(1019,963883579619401744),(1020,508960090515767313),(1021,1080943079768596527),(1022,4464621029226829250616),(1023,864776350405279808),(1024,990909029567119507),(1025,1085494518957662409),(1026,9150449786876590481433),(1027,68917073730266362789060802),(1028,113810661916807),(1029,963883581632667694),(1030,1080981572138434655),(1031,74962293209726508034818248),(1032,7637866382803025838144),(1033,118210788769934),(1034,127558852559014),(1035,64986920911194272746815626),(1036,8412728726839155589314),(1037,4722929494952654798896),(1038,1040449725315760270),(1039,559613582889264607680499859520),(1040,8412728729038313029826),(1041,7084252354570109820987),(1042,1121523865866666196),(1043,824250001677009043),(1044,118211594215559),(1045,8412710712439907877058),(1046,96218408771726),(1047,10067533966),(1048,114363102478511),(1049,1085485721589465289),(1050,1121523863249158325),(1051,96217603424391),(1052,968389382498336903),(1053,118209782177926),(1054,1080977166776803345),(1055,9187505493132019597506),(1056,4612231018861204095058),(1057,12885958753),(1058,9150287705671201398812),(1059,9150449853405299318936),(1060,576496490391142429),(1061,828762948898046099),(1062,4722911481653858385982),(1063,4612217503663067480126),(1064,1026944424931295426),(1065,1121520016703504534),(1066,544971293200973880),(1067,4353940568632795340862),(1068,1085495068847743184),(1069,596757225045783636285458874541),(1070,75264487744119319828267208),(1071,1040449725517127830),(1072,114363102093451),(1073,114363102445713),(1074,5571448186699267104838),(1075,1085494518957400233),(1076,4722911471757179977753),(1077,8596714223584733315142),(1078,64986478211858901510905915),(1079,35667112131297494145032214),(1080,4722929486155689426973),(1081,9187564043225576104141),(1082,113809789468811),(1083,75264524628591471295561922),(1084,1040449725382910157),(1085,114363102478471),(1086,52594029082358659680763950),(1087,69521204589670402503540930),(1088,338961285132181299076296216168329539731515),(1089,1121520017039089872),(1090,123706735591470),(1091,123706735583278),(1092,8486331036855090659496),(1093,132506990485680),(1094,562985691509047338),(1095,130307229155533),(1096,950360688727310483),(1097,1121523315976634537),(1098,1044962122311065769),(1099,1121523315976364201),(1100,70126220951341723301773506),(1101,1040455772629418119),(1102,1121530463808970968),(1103,936862535235461255),(1104,10402971706),(1105,8855486620552901755047),(1106,616566683599825468032359530663),(1107,616559428347311871236395253830),(1108,544999334170386520),(1109,616563661100750440629039333570),(1110,4612217503662865915966),(1111,596758433233287575521941274694),(1112,132506722107595),(1113,35667259750294327170621519),(1114,770149625167831090),(1115,1040450275608510671),(1116,1121528814205984976),(1117,4612217505313207337022),(1118,1121498023718281262),(1119,544971293200973849),(1120,7342299588977828159502),(1121,4722659250933976137753),(1122,1121530462130938039),(1123,436900846807679039),(1124,4353868498943659786262),(1125,436900847076180033),(1126,4722929468561355571229),(1127,8117531279314249793682),(1128,9187564043226448634064),(1129,132506655072457),(1130,828762948696940713),(1131,4722659250934244573213),(1132,9187446924343811498043),(1133,4612231017211802476632),(1134,7785057475544413298758),(1135,833236304170303536),(1136,4464621024826768957457),(1137,4722929496602325114940),(1138,1026919683100868776),(1139,9150598489787470610632),(1140,4612230989720588623897),(1141,4722884457306845331518),(1142,4722875442960161013777),(1143,616566985868164851538708725954),(1144,7969961829223548510375),(1145,1121523865061171383),(1146,797207507151323195),(1147,130305953980554),(1148,75264192600716640590872729),(1149,614091105752709611690147807435),(1150,1044962122311327951),(1151,4722929486155689361437),(1152,9187505488183881703623),(1153,4722875442960161013839),(1154,69521241478653850850771138),(1155,8560329705972183711912),(1156,100616455241874),(1158,1121523315238314134),(1159,75264524651118265860980930),(1160,9187505488733838868674),(1161,100617395003543),(1162,70126220951343373106135234),(1164,1121523865866707160),(1165,9187564043226448634072),(1166,1121528813668991177),(1167,35667554925223303713710150),(1169,9187564044322335940742),(1170,7342335617775384059926),(1171,9187564043226314367183),(1172,66498853124626031253307535),(1173,8117513262166759915670),(1174,508966136889991216),(1175,4612231017210124427320),(1176,4612231017210392862780),(1177,950366185211486346),(1178,972895730904776839),(1179,113261912383542),(1180,4612122919274195460125),(1181,9150404751430072582169),(1182,67706561089774499316498486),(1183,68916704750337343626526855),(1184,4464621025928226742289),(1185,4722875425365827223569),(1186,4722875425365827223599),(1188,6715258910908740976686),(1189,1044962122311000233),(1190,114363102445743),(1191,1085463728873414798),(1192,4722929468561154236433),(1193,1085463729074946190),(1194,10268860558),(1195,932356186829086859),(1196,1035945575462789271),(1197,131953610055734),(1198,8486322025257252274310),(1199,4353927050687087648830),(1200,96218408665226),(1201,1049465169229701254),(1202,1040428282691272873),(1203,8264961079324334219318),(1204,8855256889683039871030),(1205,72846340947976033335263408),(1206,34156213111191290666688526),(1207,52231164887096),(1208,4058770143806306607151),(1209,8744252145727787458607),(1210,68916778550831587394076811),(1212,824254948606820487),(1213,7969961822627082592394),(1214,41210611666414574447604504961240686730),(1215,4058765635257266298927),(1216,74962293209726508034547885),(1217,436897547668676625),(1218,5030607101828254313934712820334640),(1219,32342270848831749764554766),(1221,13893132463),(1222,8265082710607321956496),(1223,4722659250934311739417),(1225,873796744135131270),(1226,3505174140419878133785),(1228,113812742463643),(1229,932341341341573255),(1230,532376785629993634439898423430),(1231,532377088673105276788441964678),(1232,38688024583653332013522969),(1234,8486470663288824971398),(1235,8486470661086043594886),(1236,1040432681274695830),(1238,7342335626572550955046),(1239,4722659249284171669521),(1240,968391031765778567),(1245,1040455773166624934),(1248,69823804979453883109982342),(1251,8486326528305781686406),(1254,4722875425365692997679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400130,get4 s2400130 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400130 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc05588a101bd 0x6040aa88169217 0x844106890b0ea6 0x15ec12987950b46) (w 0x16923a9c8d9008e 0x1b43b180dd0fea 0x3cc27285a90ea6 0x11c46c857b01de)) (q (w 0x22f411f85828ea7 0x1d4e02387530ed2 0x127c2ce86df0b31 0x163c0728527047a) (w 0x1d4c2cd857b01e6 0x15b236fc047047a 0x1da4255849f00da 0x40ac476386be))) (q (q (w 0x60a3cac1430272 0x141c10a87950ec6 0x160c3b485b503fa 0x124603684908ec7) (w 0x4c40ac899d0ad9 0x127c3b184910306 0x160c3b482150956 0xd7c1da8071008e)) (q (w 0x1b7c28387530b6a 0x12440c0456d83fa 0x11c2c187690ada 0x1b7c3a983b500e2) (w 0x67c39a407183fa 0x1da42bd84ab00e2 0x16d41af80470b06 0x7f436f85070ea6)))) (q (q (q (w 0x11c079857a80e3 0x1c636f80710b52 0x1b7c03880ef09c9 0x20da038c0470af6) (w 0x2cc37c44918162 0x14402b86f88adb 0x1bc06f40578166 0x1d4e1ce88688dbf)) (q (w 0x1d8e27e845909f1 0x10fa3b4c35f125d 0x124a3cac4a9093e 0x1d4a3fac417093e) (w 0x60a3a9c4ab093e 0x7c0c148178262 0xaac45148378032 0x2292434c4890916))) (q (q (w 0x21a40dc832b04e2 0x2366213843e914b 0x562485c2750619 0x1fac48bc183006e) (w 0x1fae0a481430226 0x9c413586e107f5 0x24be1fc84469243 0xf724a3c6e1078d)) (q (w 0xe5c24a497788ce 0xc0c02f82e49313 0x8c408c82329323 0x189425c864e8463) (w 0x1b042e042338e2a 0x8140f246c19086 0x16d41ae85068e2b 0x67c3e985969087))))) (q (q (q (q (w 0x138c079858f030e 0x72c11a47d381de 0x8f42c680710916 0x268e011897a932f) (w 0x9544cb815d10d9 0x1c424683f10fa6 0x3cc2c7835b0b1a 0x12a424f835701ca)) (q (w 0x8fc2b182370b0a 0x3cc2c747d3847a 0x1f4c2cd835f10db 0x8f411b85850a0a) (w 0x2bc09680248fa7 0xd74289499780ce 0xd6c31149ab86b2 0x14424d5c9ab0a3e))) (q (q (w 0x1d2a4d9c60706be 0x33c06f49b58386 0x16ec3c58103136f 0x9fc1f049b9846e) (w 0x37c03683e18b7a 0x4b42e289b9010e 0x79c0f48121025e 0x26e611b84a9094a)) (q (w 0x228a496c4171259 0x26f61e389470552 0x26fe245832d0371 0xaa420484430301) (w 0x270c4df83c69387 0x55448981e5025e 0x2a436280dd0efa 0x12341f889b9015e)))) (q (q (q (w 0x26f2489c2370b7e 0x794114812f1312 0x244c0e1845b0b9e 0x14ac2dd85c3093e) (w 0x122c22b823701ce 0x1bfc3554913891a 0x12344898125080a 0x244e11b80f10b76)) (q (w 0x2bc36287b30dfd 0x7fc3be85bb0152 0x265c3ff49898412 0x1ecc20482a3055a) (w 0x26240f580df010e 0x8240ff877d0b76 0x171c1f8891e8f67 0x1b42de827f0b96))) (q (q (w 0x12a425285c50f66 0x244c11b80f10b7e 0x1b414987d88f67 0xffc37f896100ce) (w 0x8dc07887b307f2 0x8dc2dd88148f67 0x172c22b87bc8fff 0x24b42e447bd846e)) (q (w 0x1f0240ac187032a 0x60c030806d01b6 0xf1c13a82eb102a 0xc4c2e78919104a) (w 0x171c1e485c30f7a 0x121c3ff85c50b96 0x9d418747bd846e 0x246441283c704e2)))))) (q (q (q (q (q (w 0x8dc3de85c08fff 0x8240ff877d0f66 0x1ece11b85c11226 0x1b438b899901bd) (w 0x170c41287ff04e2 0x105424947bd846e 0x8a43de8195088e 0x115c11b849f0b9e)) (q (w 0x15242de47bd8906 0xaa418084088fff 0x10641f0806d05ce 0x12943de848707e2) (w 0x14ac2e685bf0952 0x171409080f101ce 0x33c08143e1846e 0x205606f87bd819a))) (q (q (w 0x4bc0ef812d07c1 0x8240ff877d0f66 0xd6c2e685c11226 0x1f4c1ab85bf06ba) (w 0x1a621aec2370a12 0x4b43c586f9019e 0xd440f381e90116 0xd5c1ae80b3008e)) (q (w 0x184a1aec7d3046e 0x7923d9c9ab1366 0x26d40f3491f8386 0x1be435b492d86a2) (w 0x1c410286129313 0x33c4c4812d03d2 0xd7c1ad80d9019a 0x8144d58510932f)))) (q (q (q (w 0x140409681e900e2 0x266606c80cd019e 0x1c410289ab0c0d 0x3643cb812d03d2) (w 0x1f4c0798999132e 0xadc1ca499786ba 0x104c1ca49998746 0xd34151887e8827)) (q (w 0x18418d810290ff 0x1a64248835103d2 0x11e05980470dfa 0x22940dc840302d5) (w 0x18520b5c8c511e6 0x127c30385310f02 0x18741ad85189367 0x13fc3c085209373))) (q (q (w 0xc4c20949bd86b6 0x1294228844f0432 0x12541cb83c90952 0x14cc31286210452) (w 0x188210cc49f137a 0x26f2209c51d06b6 0x86430d444f893e 0x115c4d989b9089e)) (q (w 0xd5c3e987b3118a 0x265c02380e5025e 0xd7407983570fa6 0x794054869a8433) (w 0x1ecc462821903d2 0xd740798997008e 0x1ecc10283570fa6 0x1f4c1ab80f3008e))))) (q (q (q (q (w 0x5aa023c99706ba 0x70c12a877302ce 0x1b40bd8125025e 0x1cec06f81e903ce) (w 0x2c081416b918a 0xd7601b817e8433 0x794227c0830125 0xb7414a445183d2)) (q (w 0x2314059892c932f 0xd6c2bf856f117a 0x140c079857106be 0xd5c3e980470f72) (w 0x3ac3dc4047847e 0xd641b785be8fa7 0xab4152848d0b9a 0x494096802904de))) (q (q (w 0x16ec2e1835703d2 0x1f0c2e64029813e 0xc9c19883f50916 0x38401480bf0102) (w 0x27c0f3835701d2 0x3ac0fe857b0b82 0x3b402382370fa6 0x1944cf4029808e)) (q (w 0x2061ae8182808f 0xa960a681470305 0xab620c89c305cd 0x1e42193c26f0cdd) (w 0x63c21e435d880a 0x9fc464436f897e 0xf4c1c0848687eb 0x19be13983d704f2)))) (q (q (q (w 0x1f0e081898b0a99 0x12b2019c0330091 0x10b434a4049885a 0x1f4e13a83808d2b) (w 0x24ca1e5c2670795 0xb4c06a48bd84ca 0x107e1ea841e85a7 0xe3a451c3d31145)) (q (w 0x12d433a438f8166 0x206e258881a8ceb 0x24723c4c4af0f11 0x3542b9491d84e6) (w 0x194e34c86528ae7 0x1afa481c4bd1205 0x44ce46bf884a 0x11e0008046925b))) (q (q (w 0x21a23afc4bf0ebd 0x44c1ae48698e76 0x12be257884c86bb 0x1a72426c11b10b5) (w 0x12d424a469d84de 0x1f1e25987c690b7 0x230a499c23b02e1 0x344ba48c38472)) (q (w 0x24fe003893e92eb 0xef24cec2370959 0x2f43c9499f8972 0x1eae25d87aa8f27) (w 0x22023d4c4650f51 0xebc4814881846e 0x25c621689709207 0x25421d7c3af0999))))))) (q (q (q (q (q (q (w 0x46c4c044cd896a 0x23fe25988fe92a3 0x150a4c0c4b51339 0x1f7c1564543897a) (w 0x22062608880855b 0x26762d684290b5d 0x1d424d9c22b10b5 0x3cc49e49bd83da)) (q (w 0x8f401484ab093e 0x26fe2428446927b 0x1bb605b85510dd9 0x9524e2c1cb0ee5) (w 0x24f42bd49c9842a 0x61401f879e927b 0xbac17281831397 0x6740cf8968939f))) (q (q (w 0x15ec4e7858b0306 0x24f411e823f0ac6 0x3bc079896692d3 0x259e49e823d0af6) (w 0x273e01183e512c5 0x3cc27182f30b1d 0x112c4e8c59701de 0xbac17389cf0af6)) (q (w 0x8f44b3858b127a 0x67c4e8496792d2 0x8fc2b1857b12ce 0x21b24b3c93d047a) (w 0x15ec49e89671292 0x1bba11ec23d047e 0x11241e981670ee6 0x127c438486d8896)))) (q (q (q (w 0x14942c0893d8956 0x3cc07280290ae2 0xbbc27e4949847e 0xbbc29749678c0a) (w 0x259c49e896989ba 0x57c0ac49d18052 0x6044eac03f13a7 0x23124ebc06d1062)) (q (w 0xec20586990702 0x1dac0ac826f04ea 0x9540e589d982be 0x4bc0af877303f6) (w 0x8f40c18181054a 0xf2431049db87a6 0x186c25484a507be 0x277611e8121025e))) (q (q (w 0x18744ee89d302fd 0x275c4e889db00c2 0x112c22483f11292 0x3ac07780f301ca) (w 0xa449e494985d6 0x5fc04089d293a3 0x27760fd825493b7 0x277e10081fb0ee5)) (q (w 0x1b124f0c26f0ed5 0x5124f1c00d0022 0x1dac03f826f01d2 0x6040af81590062) (w 0x73a0a2c9db00b6 0x102c04784810462 0x3b407381df03c2 0x37c1378275111e))))) (q (q (q (q (w 0x57c01d876b0efa 0x4bc00480610302 0x79a047c9db024a 0x9bc0db840b03fe) (w 0x244a447c76b0efa 0x11cc41f897b07c2 0x4bc2e1840b052a 0x1b1405489e3024a)) (q (w 0x8f411b87b9025a 0x279611487889227 0x39c1cb852b0b96 0xaac20189470b9a) (w 0x223c20d891304e2 0x170404786c50152 0x278c0a284e705de 0x16f40978125025a))) (q (q (w 0x112c22489d713b6 0x1ee42e182eb047a 0x23e4a482370b9e 0xf7a0a2c0a91095) (w 0x12a425283df87e2 0x171c1e484470b8a 0x172c2e281830242 0x604097815902be)) (q (w 0x243dc82370306 0x1a0c2e2484b847a 0x13404784ab0952 0x1ee4425806d0b7a) (w 0xf2c263488f846e 0x223c09787d90526 0x8dc199884b00da 0x1f6611e80030f72)))) (q (q (q (w 0x4bc06f806d1349 0x79c355808b010e 0x2a43ec85bf00e2 0x8dc00180110012) (w 0x37a3ecc7b9047a 0x129413f884b90ca 0x4bc2e280290956 0x1b1401d86990b7e)) (q (w 0x8f40c08183025a 0x8dc3dc87d90f16 0x20c417e8548911f 0xbf444785bc85fb) (w 0x1b1401d803f0d32 0x60c0c0812f025a 0x8dc3dc87d90f16 0x12941a047d9847a))) (q (q (w 0xef4303488f8956 0x12ac24f888f1227 0x252413f89129293 0x23c01484ab093e) (w 0x122c3e9830c9227 0x276439884491116 0x189c3b981cb0f22 0x95407780f31226)) (q (w 0x1cdc04a81df013e 0x8f40c1812f0fb2 0x79a489c18102aa 0x1dcc12a8949837e) (w 0x244c06f49d793be 0x1cc2489c23d0d32 0x46c0af87dd0992 0x60c09787370302)))))) (q (q (q (q (q (w 0x132c1fa855293b3 0x194c04a80a901e6 0x4bc096891301be 0x8f401484a50306) (w 0x260c2b849138fb2 0x244c07780f309c2 0x13863ec8029047e 0x18142fb89d10a5d)) (q (w 0x1f6427080f301ca 0x181c47f861489c3 0xec0ac49138a62 0x1be404589a493cf) (w 0x279a37cc07103ce 0x1f6411e818113b2 0x12ac46344e189c2 0x15c404788c78052))) (q (q (w 0x1384079823f13cf 0x3cc4f344e18fb2 0x24c001813693cf 0x8fc4f387d893d3) (w 0x1f5c01f82fc93cf 0x6044eb81450166 0x4bc4c589d90e6e 0x8d408e8183025a)) (q (w 0x275e12780e513b2 0x27ae1e983d5088d 0x27ac4ef89d704a9 0x8f427089e713b2) (w 0x3744a444e18fb2 0x138411e81fb04aa 0x1f4c0b549498fb2 0x36c06e830d0df2)))) (q (q (q (w 0x102c10280eb01e6 0x5fc223888b025e 0x8fc436815d02ce 0x184033806d047a) (w 0x25243b984e100b6 0xfba3e9c7d913d6 0xa4c097886d8796 0x18ea149c88b12a2)) (q (w 0x186a4ebc60504fe 0x4bc46386d10d06 0x814149891313b6 0x95407980e500e2) (w 0x12a44a487730fa6 0x23c11e823f0956 0x1b43ec89eb009a 0x8d2047c4e100ce))) (q (q (w 0x44c100825501ca 0x1f6411e808f022a 0x640f4408f93ce 0x138648b817e8527) (w 0x16fa3e9c9e10815 0x1c42e286838d06 0x244e09788688fb3 0x60c48bc0dd03d1)) (q (w 0x9fc4b649499226 0x16c2de84e712db 0x12ac254804d00da 0x79c09787d893b3) (w 0x13425584a903d6 0xbc411e878b0152 0x1b42de805b09ce 0x1ee23ecc2370f72))))) (q (q (q (q (w 0x207c4ecc23713b2 0x77440fc5bf0796 0x19c036894900e2 0x23c2e487d9047a) (w 0x22924efc2370f72 0x6dc2e1812f03ba 0x1e2c2e487d9047a 0x17124f0c2370f72)) (q (w 0x16fc1e583e913b2 0x6dc22880710906 0x23c2e487d9047a 0x277c11b87b90f16) (w 0x2052241c08f13c2 0x1ee411e812d13c6 0x9fc43287d9846e 0x171401484ab094a))) (q (q (w 0x8f42418183025e 0x1be240ac2370f72 0x16fc05986990076 0x60411b82d1102a) (w 0x120c0c1812d025e 0x1e0a40ac7b9047a 0x2cc3628865807e 0x20542de87d90152)) (q (w 0x4b40978181046e 0x1ee411e84830306 0x1f744e289488907 0x11cc0f784c90e6e) (w 0x8fc0798573040a 0x1f66241823d011e 0x205611f88870ae5 0x25240b581cb0cf1)))) (q (q (q (w 0x3bc07980db01ba 0x1f6440a82050992 0x5ae11e808f0906 0x4b401d89e3020d) (w 0x21c3c581830302 0x7b435485c48907 0x127c0f581e70f32 0x120c2e68029094a)) (q (w 0x1ee40b5808f0b92 0x1dd2241c237047a 0x278c36287758076 0x8f424180af0152) (w 0x1ffa241c2370f72 0x1714447827d04fe 0x60c0c0812f007e 0x2a42df878b0d8a))) (q (q (w 0xa404a80af0166 0x1e6611b87b9047a 0x1c6a3ecc48301be 0x6f410b814f1182) (w 0x12a40f481eb03fa 0xbc4026823d0956 0x16f43ec805b09ce 0x172424187990e02)) (q (w 0x1ee40b5808f046e 0x171437c86828fff 0xbc411e84ab0952 0x8dc3dc87010b7a) (w 0x1a0c09787fe8d07 0x16c033806109ce 0x120c3cc87d9009a 0x8f411b85c90f72)))))))) (q (q (q (q (q (q (q (w 0x131c2064483811e 0x1a0e1e5840d87d2 0x23c0f487998402 0x1ee611e848302d6) (w 0x644c9879903c9 0x1c9c0c180810f72 0x120c0b5808f047a 0x129424f86a88f33)) (q (w 0x1ee60f680290d53 0xbc407983bd0c35 0x127c3dc84f30bf6 0x1ee624180290956) (w 0x18e4309896d09f5 0x12ac25487b90c06 0x1ee6038804d02d6 0x17fc07989830c3d))) (q (q (w 0x16c03687b909ee 0x1e64241808f0052 0x60c11e89170306 0x1b444b686068f33) (w 0x8fc25584a909de 0xa44c146d1809a 0x12ac252886e8f73 0xfd625283f48fb3)) (q (w 0x193a3ffc145001d 0x253240ac63b07e6 0xbc42fb886f935a 0x1294331861b09de) (w 0x4bc090816b0952 0x3bc079823d0f32 0x21ba443c2eb0906 0xbcc27d84eb07e6)))) (q (q (q (w 0x1294443867105da 0x4840b5808f0952 0x3bc11e8799025e 0x1c020b5c2eb0906) (w 0xfc26880a9019a 0x20f403688310302 0xbac0b5861f09ee 0x8f43cc812d011e)) (q (w 0x5ae24180ef01e6 0x120c07983bd0c3d 0x12ac24f8029011e 0x1a6438b486f82d6) (w 0xfc01d82e90cb6 0x40c054882e910f 0x1b44c58181110e 0x8f43cc812f025a))) (q (q (w 0x2a400486f8910f 0x1f1e22c87c69183 0x1ef434c49178452 0x2cc37e86f900c2) (w 0x231c303812f025a 0x120c079823d0f32 0x37a37cc88702d6 0x9fc44780950f2e)) (q (w 0x231c30d85f70da2 0x4bc01486f90666 0x5ac11e8799025a 0x3cc077888710de) (w 0x15cc241416b8906 0x3cc0b5823f011e 0xed42b9408f8906 0x10d411f82370ace))))) (q (q (q (q (w 0x5ac079857082d7 0x5ae11f82370ace 0x120e11f82371109 0x149424189d10ae1) (w 0x8fc11b856701ca 0x8dc2b3816b0e22 0x12220b5c23f011e 0x61c3ca423f87f2)) (q (w 0x4b40814483811e 0x15c615c85258d56 0x16f44c5823d028a 0x5ac0cc81930efa) (w 0x612368c237011e 0xfc38086f983be 0x155a3cac83110c2 0x17122abc23d015e))) (q (q (w 0x1b14054866b0d52 0x5ac11e80290aae 0x8dc2e681fd03da 0x16c11e81ff0f2a) (w 0x23c0cc81930efa 0x1f5a0ccc16b046e 0x1b42335c0a9015e 0x139c2de88310332)) (q (w 0x15c20ccc16b046e 0x65c0c8823d0ffe 0x674275898b09e2 0x20c4129816b011e) (w 0xbb40cc819d09d6 0xbac0b5808f05e6 0x13bc07984e68333 0x94c3ff852489e3)))) (q (q (q (w 0x3cc30c85f71316 0x1b122b8c191032e 0x11cc1f046a992f2 0x1c5c08c82a1042e) (w 0x50c038812f0362 0xc04381e703d6 0x19ac38080ed0d52 0x1704036898b129a)) (q (w 0x13c417885710b7a 0x5ac047823d046e 0x50e0cc82eb086a 0x50c0ce80f10b81) (w 0x6640b5808f046e 0x25444785be8287 0x218413e87010d32 0x139c17885bd129a))) (q (q (w 0x8dc01485c101e2 0x1840cc82eb047a 0x50c07983e182d6 0x254447860689e3) (w 0x218413e87010d32 0x13bc17885f7129a 0x1841f0819d09e2 0x23c11e80290286)) (q (w 0x50e0cc82eb02d6 0x66627782f10bed 0xf8624481c303cd 0x1a0a278c3cb07d1) (w 0x127c4c24571825e 0x50c04781870952 0x1e5600787d68da3 0x65c08f87250016)))))) (q (q (q (q (q (w 0x50c24147978322 0x2c00784ca8907 0x1e660cb81910e4a 0x1e62437c7f90c35) (w 0x1e6631385c503f6 0x1362442c1fb001d 0x18bc002800b001e 0x6440fd8205110f)) (q (w 0x1aa411e49498292 0x1aa611b816b0f16 0x5ac11e86f901bd 0x1e2c0ad86a9019e) (w 0x8f40ff877d02d6 0x1aa611b808f0292 0x8dc0b5806d103d 0x1f9e3f383ee8df3))) (q (q (w 0x258400180710df1 0x1be60b586a90012 0x2a437c817b105d 0x8dc4a485cd0d52) (w 0x1aa60b5808f047a 0x1c04052c0a90149 0x262c03685250cd6 0x55444b81b08df3)) (q (w 0x20c438e807d0796 0x33c15c86990f06 0x16f403686f90002 0x6c408a8450903f) (w 0x17141fa85c101e2 0x2542df83cb0fce 0xec0f480010d32 0x5e40bb815b0f3e)))) (q (q (q (w 0x10d440f82d10052 0x8dc11e808f02d6 0x184067884a87eb 0x5ac01484ab094a) (w 0x2a406f482f84fe 0x40c0bd87bd1097 0x14924a4c9e30d56 0x25264a48003000e)) (q (w 0xfd438e882f0b89 0x1a642df8435103e 0x23c4a48061019e 0x173411b816b047a) (w 0x12a1fac6a9046e 0xb360208395059a 0xa4255886f09e5 0x17dc3fc84ea903f))) (q (q (w 0x181a437c0290956 0xae416645438a86 0x20bc3f1886f059b 0x1c740c2881f1226) (w 0x1aa40c88009033a 0x3cc0728543086a 0x8f4067869907ea 0x61c0a1816b00c2)) (q (w 0x1a3c3f34543811e 0x122415584090702 0xfc0f2869b118a 0x6741e5854302ee) (w 0x27c34c80090002 0x1aa40cb80f301be 0x23c1fa8061019e 0x150e11e816b086a))))) (q (q (q (q (w 0x3cc2a183bd0c45 0x50c01484ab093e 0x1c26c454387ea 0x1a3e31787ff0a4a) (w 0x61c361881b0a45 0x1ffc29280070286 0x1aa42a1868f0e76 0x5ac1fa8191032e)) (q (w 0x1bf21fac23d011e 0x150e00386b7071e 0xef41fa84730da1 0x12ac24f81fb1352) (w 0x3cc0a1823d0052 0x1d94313468f82d6 0x8f4254849f1352 0x2c1fa8143030e))) (q (q (w 0x23c0cb81910d1e 0x1a3e047825302d6 0x7ac1f483d111c9 0xfc41f98799025e) (w 0xfd411e82370906 0x23c0b581970322 0x5ec05280de8d53 0x47c35481e90a4a)) (q (w 0x5ac0cb8191047a 0x231c2a940a5811e 0x5140f4812d01e6 0x8f434780a503f6) (w 0x1712052c16b0286 0x127c4d4868f8eca 0x61c11e82370952 0x2940a1816b011e)))) (q (q (q (w 0x4bc2e246a987ea 0x120c0de83f303d6 0x1aa40fe8149042e 0x23c11e8237014a) (w 0x2961fa847302d6 0x1c6a354c27d1191 0x1294341814d124a 0x10d404780290956)) (q (w 0x11cc05985bf012a 0x5ac11e80a507ea 0x12a424f868f046e 0xfd40a1808f030e) (w 0x4bc34740a5846e 0x8dc254849f014a 0x50c0b5808f030e 0x18ca052c23d07ea))) (q (q (w 0x11cc40a83f31036 0x61c254849f087e 0x23c09783f50286 0x207a0a1c23d02d6) (w 0x23c052819d01e6 0xfd424183f302d6 0x2940cb81430d06 0x23c21a83f508e6)) (q (w 0x1d241c040a582d6 0x231441883b70287 0xf2c263840d0fce 0x79434c809f0386) (w 0x7ec01f803b1352 0x4030800b030a 0x1c921dbc12f0e4e 0x18ac268852503f6))))))) (q (q (q (q (q (q (w 0x221435543f5833e 0x65c31583b707ea 0x1c9c0ce819f0322 0x2a408843b7825e) (w 0x7fc0f5855707eb 0x1df411e86ab037a 0x2942e4819b032a 0x120e11b808f02d6)) (q (w 0xfa43f384431061 0xec34c83cb0aaf 0x40308185007e 0x1c9c1db85c90906) (w 0x23c11e8237025e 0x223a1dbc0a502d6 0x1a642df827f0052 0x8dc1db85c5047a))) (q (q (w 0x1a3e04a80de8d07 0xbf42de86838d06 0xedc05285c902d6 0x1b4611b823d0d32) (w 0x37c33586830d95 0x278c0b5823d0da2 0x3343eb4683846e 0x1b4603881e68d97)) (q (w 0x8dc4f186cb02d5 0x1a0e34180cf0d06 0x9fc06688dd0119 0x16f40f185bf038e) (w 0x5ec05481b71182 0x1294341878b00da 0x171411e80290956 0x66c0ca877d076e)))) (q (q (q (w 0x23c0b580a50b92 0x4b42414029846e 0x8f40148001000e 0x33c37c402982d6) (w 0x18ac036879703f6 0x23c0b580a5033e 0x19aa0e3c029047a 0x1a6406f80af0f3a)) (q (w 0x8f4036898b038e 0x187a0e3c16b076e 0x67427b87b901e6 0xa40cf81c70bfe) (w 0xa6052808f02d6 0x24f2047c9db0891 0x117417340a586b2 0x69c3f2416b8306))) (q (q (w 0x78e05381e6838f 0x206a11bc3f30d7d 0x1164318423d85e2 0x4221dbc62f0c5a) (w 0xf44002800b001e 0x1a0e00781028907 0x6e235fc11f0016 0x65c12a471b864a)) (q (w 0xaa426a47258422 0x98417044d58812 0x1e2e1e28765920a 0x240a3ccc02305cd) (w 0x127c47647b9873a 0xa8441547e58956 0x20561a883550dfa 0x1232149c01b0525))))) (q (q (q (q (w 0x1122154c2a9054e 0x20fc1b986e10836 0x1fd622c87f4903f 0x79a3e9c7d30f21) (w 0x4bc0f2482b815a 0x21be36b88f2905f 0x1224442c6790919 0x230605989a8911f)) (q (w 0x60c4b0803f0aad 0x4bc3f3806d0e3a 0xb822abc3cb06c2 0x8ac4a148c78716) (w 0x142411582449193 0x140c02e84db01e6 0x12741c5883105ca 0x14841d284ff0956))) (q (q (w 0x1274464424581aa 0x1b1c12248c98956 0x91606a850d0a2a 0x1422363c4591365) (w 0x147c22c80f31366 0x232428448dd81aa 0x237448e851b01e6 0x13fc28e80f109b6)) (q (w 0x14841d0827b074a 0x35428a83a31032 0x143c1d885110a1a 0x1402122c397048a) (w 0x5aa286c0a9015e 0x14082416b80da 0xa410f48dd801e 0x10c42168632843f)))) (q (q (q (w 0x2416014856491db 0xf2445949258136 0xa434a48b388ce 0x24f61e489708d2b) (w 0x160a4a1c3f9120d 0x1f424a4c0290482 0x1f46120846f0246 0x18da4b6c1b50b5d)) (q (w 0x11ac0eb497188de 0x142a94985836a 0x268a4d6c00b001e 0x6024d1c001000e) (w 0x2716000801b02b2 0x132a4d6c6191359 0x189c005800f000a 0x1b6e00786da93a3))) (q (q (w 0x112a4ecc0d50959 0xa445d49df860a 0x876014821c9177 0x278623584710c21) (w 0xf5e1eb83d3090d 0x1fee3fd86550b91 0x278e219842d0bf9 0x3524f3c0290b49)) (q (w 0x20435549ed81da 0x27c602d894e93df 0x226a423c119108d 0xa94206489b8262) (w 0x108445d42a587d2 0x27d6032818093e7 0x11de24a84770491 0x1544fbc2b905c9)))))) (q (q (q (q (q (w 0x27ee0c3867493f3 0x89c25a80290491 0x24bc0af879093fb 0xf64307871313ff) (w 0x280e01484ac9403 0x1c4c500817707d1 0x7cc4fe4a018c16 0x6543de82cc940b)) (q (w 0x1f8c14687c301c2 0xfb41f489550302 0x182c036894f047e 0x28042fa860f0e26) (w 0xf2c21584210852 0x3544c085d70c1a 0x1b9c0f8851101da 0x27842df89fd03da))) (q (q (w 0x1a72166c5a70b1a 0xc04015469d85ea 0x35442786068dcf 0x183c210860c9303) (w 0x22d40c04a01833e 0x280416648b58052 0x3cc25889d89403 0x67c30789e11402)) (q (w 0xb342d3858d0052 0x129c24d87ca93b3 0x1b445a47cb873a 0x14c411487cb0bea) (w 0x3bc072860709da 0x163430881b501e6 0x1f2e4ec82cd0b4e 0x169c01480f31301)))) (q (q (q (w 0x1f2c166858d13c2 0x6fc0de8706859b 0x181c26088f48f97 0x181c260824a916b) (w 0xa1c1e348f58052 0x235e26088d69303 0x1d5a4ecc40312d5 0x156430647578052)) (q (w 0x196c1d982e48ab3 0xb3616686148767 0x1832500c18b0ce9 0xa42694a07885a) (w 0x282e11384b51413 0x1e44246832b1099 0x175c3078713047e 0x281c2b747138c16))) (q (q (w 0xa44568614909b 0x169c06a884d13c2 0x22b62df82cd0b1a 0x281e0c480f109d9) (w 0x13a40f880ed0a21 0x16342df88ad140e 0x169c30a82cd0ade 0x86e014821a89d3)) (q (w 0xb3442648ad836a 0xb344f084ac859b 0xa406a86070966 0xb362d386150b1a) (w 0x122506c3a3107d 0xbac40d40498052 0x13a407982cc941f 0x13a6180844a859b))))) (q (q (q (q (w 0x89c01488550c25 0x257a508c5a70c2a 0x10a4306495f8052 0x110c2aa4a138c16) (w 0x1ac4263840d0fce 0x4544c983cb0102 0x26a422881e50146 0xb342eb8a13025e)) (q (w 0x257e22f895e898f 0x3544af84c71099 0x184430985a70c0e 0x28440f681f90a22) (w 0x106c48744c78c26 0x2822426c4490896 0x257e113890f8982 0x1854113890f0c0d))) (q (q (w 0x89c45a490f8b4e 0x1c4a45ac5a70c2a 0x22d412481ed0ad2 0x130406a80290c1a) (w 0x169c30a82270c0e 0x282621a8611098e 0x169c30a822711e9 0x257e4af85a691eb)) (q (w 0x79404088371325 0x182a508c12f1352 0x175c4af8a1111d6 0x181c26080d50052) (w 0xb342b786110b4e 0x61c30a860d0842 0x23d6504860f11ea 0x23aa45ac8b50b7d)))) (q (q (q (w 0x22d448787130862 0x181c26080d50052 0x23d430884c70b4e 0x181c26089cd0b7e) (w 0x23d42d38615044e 0xa447544c18b7e 0x21a40e188a4898f 0x23ae22f8610916b)) (q (w 0x19ca44ac14f1129 0x7140f248f58052 0x1a2c2ac490f837e 0x185425a80290c16) (w 0x28422acc5bf0b4e 0x19d4124818703da 0x1a2e11384b50052 0x169c30a85d70ab2))) (q (q (w 0x14422acc2cd0b7e 0xa412481f913da 0x169c30a8227096a 0x15662ac86130b7e) (w 0x15ba3d2c1f90f49 0x89c10f45598ab2 0x7e407d851092bf 0xa4266824909da)) (q (w 0x184c2ac8227096a 0x169c2df84c10c2a 0x1566503867481f7 0x182c4e6c0290ad1) (w 0x185425a85d70d16 0x184430685bf0b4e 0x25ca345c2cd0ade 0xc2c38984490792))))))))) (q (q (q (q (q (q (q (q (w 0x62c27681ed0c1e 0x19d42668249030e 0x12d426080290c22 0x16fc2d38615044e) (w 0x1a2c306842d01f6 0x1c4e18e89988d17 0x175c304883f06e6 0xe3c3f086b692e7)) (q (w 0xe3e16680cd019e 0x2a407889730dfd 0x1f9c03687010ca6 0x130409783610aae) (w 0x281e166838f0796 0x128c25383df0919 0x25cc29243df8792 0x207c45245258bae))) (q (q (w 0xf7c29281450ffe 0x7b44f78121024a 0x182c33a8249030e 0x1824308838f140e) (w 0x12d426080290bae 0x16fc2d38615044e 0x1a2c30682cd01f6 0x3ec2ac856e81f7)) (q (w 0x13042df85a70c2a 0xe3e092845081f7 0x18ca1efc04f1265 0x1802260c68d0e66) (w 0x192a292c63f0856 0x277a2acc46308d2 0x10b438f456f87fa 0x18262b486408baf)))) (q (q (q (w 0x1a2e12c825d0685 0xdba399c06b102d 0x24ba1b7c421082e 0x17fa0b0c16702c2) (w 0x12b240fc42b0842 0xbb427b49338982 0x17ea27bc83d09d6 0x191a41ec4330862)) (q (w 0xeec1dc82f306b2 0x1f961ce87e492e7 0x187a4f7c5d70c39 0x11b42c94a078962) (w 0x24ec2824a0988e2 0x2014284493b8f5a 0x2c46e48058f5a 0x23b425648dd823e))) (q (q (w 0x1b6e31686da9427 0x17fa1efc18907bd 0x23da50ac433084e 0x40c0f248f7807e) (w 0x16f402784e6942f 0x192c30486389433 0x286e163830c8c13 0x287629d822b0c91)) (q (w 0x114250fc7210495 0x19d43024a218256 0x28961fc848c9447 0x289e133826107cd) (w 0x1142514c39d0a79 0x41c50b4a2b828e 0x28b611284dc942f 0x184a0d4c1a90add))))) (q (q (q (q (w 0x17fa2acc55911d6 0x16322b7c5fd082e 0x23ae504860b08de 0x2c002800f09ad) (w 0x182c234863689af 0x8ec12547398e72 0x111c0b387909413 0x56e0ad88dc945f)) (q (w 0x28c623584670b25 0x25c651889710b31 0x28ce32587d10b69 0x28d62da81530c81) (w 0xef44b3887112d1 0x12f4259864892cf 0x16c40a9863c897b 0x28de0cc881a92d3))) (q (q (w 0x6ba51cc5590959 0x18ca0d7c1150232 0x25244924a3b88ce 0x143c1af86029293) (w 0x28fe1af85b4947b 0xbbc27d835f09b5 0x29061dc83bb147a 0x290e290835f0c9d)) (q (w 0x14fa51fca3f0a0d 0xd6c30a4a45873a 0x29143274a478a42 0x1854236863a948b) (w 0x292e1ad85169493 0x11422b7c56f0c09 0x7bc4724a4d921e 0x29462168642949f)))) (q (q (q (w 0x7a41aa80231349 0xd3424083e694a7 0xd4c1f286a08903 0x200c0d1838504f6) (w 0xe641a94a558236 0x117c230863694af 0x28a6514864c94b3 0x28e6306842d1471)) (q (w 0x27ca52dc4670c95 0x32c1ca49f388ce 0x8141f0886e8197 0x180417784f894bb) (w 0x1b2422188fc94bf 0x298609989890572 0x298409b84c3127d 0x6fc0db89dd1472))) (q (q (w 0x27761e5816d023a 0x28e61e589bb0f81 0x112c530c2d90729 0x68c51c89a50216) (w 0xca413c827511ca 0xd541a882a1070a 0xc00480870116 0x295a51cc90903d6)) (q (w 0x12b252bc289077e 0x54c3214a6394b2 0x27cc3234a658b6e 0x193c32586390c82) (w 0xf6452b49f38b6a 0x130c3cc89c694af 0x8c4e347999212 0x2882533c5dd1212)))))) (q (q (q (q (q (w 0x296c31c4a21822a 0xf4c1f34a5994b2 0x29a652c84ac94b7 0x191a535c2011441) (w 0x119c31a4a6d88be 0x17ec233860094df 0x29ce144835294e3 0x2c08f80050d05)) (q (w 0x1a0e52c8a12823f 0xd441aa82a10709 0x284e131867e870b 0x1e4253ac289103a) (w 0x69e08981a707fa 0x1fc601083490fe1 0x14e2509ca1305d1 0x16bc31f8641122e))) (q (q (w 0x23ca53bc42d14a2 0x72c2644a7987f2 0x22942284a7b835e 0x8c09b4a7d8e76) (w 0x22244f4845094ff 0x238e22c88e293d3 0x2a06095814d07d1 0x1ed226bc53509ad)) (q (w 0xd241c047b58226 0xfb44698a5d0656 0xf2c53c83f9047e 0x98c15c8a1691a7) (w 0x18c1308a169507 0x2a0e54182e505c2 0x29de2ac8a770959 0x2a161da88d301ca)))) (q (q (q (w 0x28a6522845f1451 0x217c4ee831b0125 0x12b24eec33314d6 0x278c514ca411452) (w 0x2cc0f381e913ba 0xed446980e5150a 0x14a43a985b493bb 0x1d4e01485070b6e)) (q (w 0xed407288d313ba 0x1e640578a8291a7 0x12241ab844312ce 0x9540e18145118a) (w 0x1c643db89e9037e 0x29a24b3c16d01ca 0x23b407289670ea6 0x280c395475391a6))) (q (q (w 0x1374179853a91a7 0x26e64dc860c92cf 0x277629b846d0a61 0x2a0e283835b0b4d) (w 0x259e1de887112cd 0x1a1627e86850c91 0x1a1239ac73509c9 0xd6c298468592ce)) (q (w 0x1ecc3424a8589fe 0x6fc12a4a87876a 0x29a453e8719035e 0x21bc53d84888e33) (w 0x14a43f285b090df 0x1f9601485b709ca 0x2a0c52387811509 0x6e41f283250902))))) (q (q (q (q (w 0x122c22b8a7b08a2 0x5b4437868506ae 0x6e63a980e50796 0x193c32482f3133d) (w 0x2902240c96709fa 0xe7405983530512 0xd5c52188450f66 0x3941da81b90902)) (q (w 0x1f943a087190ea6 0x3bc0b6875301ca 0x1da42da41b981d6 0xa428385b70b66) (w 0x8140728a770903 0x1c660dc81ed0406 0x217c1ca803900dd 0x1d4e13a8315102a))) (q (q (w 0xe1452a831b0431 0x28e43de80df0ea6 0x2cc37e83610796 0xed40b689eb0e32) (w 0x804102820303f6 0x28a210cc1b904a6 0x5b41e5874114ae 0x120410c8a870166)) (q (w 0x80c10280e503da 0x7b424086830372 0x3bc0dc8203040a 0x86605986d08373) (w 0x1432129c16d0ff5 0xa41104385813e 0x143613989208443 0xf822a1c00d0a85)))) (q (q (q (w 0x12dc22a43e183fe 0x1a0e136869c88ab 0x1cc2330c23b0cc1 0x9cc1cf469d93d6) (w 0x5a62328168873f 0xf7a368c27113b1 0x12e423e43df8866 0x91e11d824688fb)) (q (w 0x25ca38cc11b1099 0x10b43b843ad875a 0x1d4e230847e8e63 0x11da3b4c73b1149) (w 0x1cec45a44778932 0x1e0625589488ee3 0x26122a1c0110a85 0x108c22a47e58052))) (q (q (w 0xe7e153839e88ab 0x235a368c26b0da1 0x129423b47fb8052 0x2056138890a88ef) (w 0x28aa422c15f11b9 0x42e08581150402 0x1d2e0f3874b14a5 0x16a401481b913dd)) (q (w 0x6e407986210c0e 0x21be50185a8909b 0x21ba0c6c18d0479 0x8f60dc816d0e8e) (w 0x16da22ac41708a9 0x210c2d3486f9406 0x22d61908394914b 0x221e116822f110d))))))) (q (q (q (q (q (q (w 0x15ca46bc1971249 0x8044268115071e 0x242c07c82349217 0x235c12a8113022a) (w 0x13ea11ac201109a 0xeb63118613075a 0x187c30e84550c35 0xa439a48d78c4a)) (q (w 0x61c46b84c114c6 0x1a1239ac19d0f66 0x1a1607a8255033a 0x105c1f982f30871) (w 0x183c306860b09da 0x130434283590c2a 0x15cc2d48255033a 0x13042ac87351406))) (q (q (w 0x10e6426857304aa 0x29143fc80f51355 0x184c32384fb075a 0x9540ce84390c46) (w 0x298a1d6c84d0ae6 0x80c0f684c10902 0x12bc331847a8873 0x1894310861f08b2)) (q (w 0x10e60f684c10872 0x192c31c84c70b69 0x13041d6843908f7 0x10e6097840c875b) (w 0x15cc11a83cb075a 0xd642d443ad909a 0x10bc2ff44af8b4e 0x18e2276c6570c6a)))) (q (q (q (w 0x198e2da864711ea 0x16dc2d884550b59 0x236a22aca030b5e 0x16cc2d885ad1086) (w 0x12b401485a70b6e 0x16d2342c4c10ab2 0x156426086851406 0xeb61d680fd0d0b)) (q (w 0xeb41e584391249 0x14a21d6c235109a 0x169c2db85a9014a 0x13042ac84ad0052) (w 0x8b411788d2814b 0x2962608559014a 0x193c3118a45092d 0x191c3208417110e))) (q (q (w 0x29611180a50c9e 0x29420bc12f1499 0x93c11a884d0ae6 0x1c9c50840a5875a) (w 0x1a144928235825e 0x93c12880a501fa 0x16a2052c84d075a 0x18ea07ec0290902)) (q (w 0x14943a686430ad2 0x3f43048559095a 0x18da07ec7b30f7e 0x18ea1d6c63f0852) (w 0x602240c6430852 0x1dcc0af817f01fa 0x7b40fd869d13d6 0x71c4928707033e))))) (q (q (q (q (w 0x3f642680a501d6 0x11241f782dd0fcd 0x1dcc0af83cb09be 0x7ec0bf818313d6) (w 0x2494383812f033e 0x29442681c701fa 0x71e3e9869c81fb 0x169e30d842f0bed)) (q (w 0x94434e8167038d 0x29407e824f0f6e 0x8bc1c787728c13 0x9444f58609045a) (w 0x93c4268925082e 0x29607980a501fa 0x138207ec4c108a9 0x8b63c881c7028e))) (q (q (w 0x93e29b84290a71 0x187c31288e30c39 0x283c17242518c42 0x11440a089e8882f) (w 0x61c52c80fc88ab 0x16ba07ec4c108f6 0xa42d985b10fea 0x88c52c84c1095a)) (q (w 0x2964260886e8c13 0x1a14304847a8d0b 0x3f607e84c104aa 0x16cc2d887870b59) (w 0x130425680290b6e 0x27cc07e81ed14b2 0x11ee07985a881fb 0x141c2d4894109c9)))) (q (q (q (w 0xe3e08a838e8c13 0x646117819104a9 0x14cc2d4822904a1 0x24940dc80f30c4a) (w 0x39407e8a6b0ae2 0x94651b861c845f 0x14ce10081971421 0x15c609787270ae2)) (q (w 0x15fc0dc80f30c45 0x3f42b8822f0d0b 0x117c11e892481fb 0x24940dc80f30c42) (w 0x143413d422f8d0a 0x1ed211ec3a10746 0x1a52286c1150402 0x10ac2fd4571830e))) (q (q (w 0x60401d89d28d0b 0x1a94186870100da 0x3bc085844b0d42 0x1a740cf80b301e6) (w 0x294117819f0a1a 0xc542bb469d81fa 0x112c352827b061a 0x6040ef86fd0216)) (q (w 0x6440af841b13b6 0x67c4f5822d12a2 0x8b6100838e8217 0x1a7407c80f70215) (w 0x42e07e822f014a 0x80c05980f31471 0x1c9c2998a1103f6 0x8bc0cf810b025e)))))) (q (q (q (q (q (w 0x2222052c0a501fa 0x4b43de40fd91aa 0x80e25785b48217 0x1bca117c1250101) (w 0x38c29444af815a 0x2964499453390e2 0x28fc29986088aef 0xed401485b70b62)) (q (w 0x63c3ea45338aee 0x167c2d880e909ca 0x29429985770052 0x15de11385b28a67) (w 0x18260f5808b1211 0x40234ec98b0fad 0x280432746f380b6 0x14ce29986628e6b))) (q (q (w 0x14ca331c0610d31 0x2a4380453394b2 0x12e17b804a8e9b 0x1e1e2e284290b8d) (w 0x1a5233dc03f0cf5 0x66c11747b58312 0x14643da84da845f 0x9dc161880e8f6b)) (q (w 0x1efe06e866a84ef 0x1f4e2d6842f0b49 0x271a3eac08b1121 0x1c0415d47f58bba) (w 0x1fa42de480f8df6 0x1a1634286328fd3 0x210e08d81ab13d5 0x14aa426c7c905c1)))) (q (q (q (w 0x17f2437c5cf073a 0x1a14443c429085e 0xf401a87828d0b 0x167c49e85ca806b) (w 0x27e201ec5c70b8a 0x19dc10e4891860a 0xa34436421d8492 0xe4c174428d8266)) (q (w 0x19de00189090046 0x2336255849d1199 0x2332469c0f101a9 0xacc41f48cd8316) (w 0x14bc19185a491ab 0x3ec07381890762 0x4b440580f300f2 0x2bc00180d51212))) (q (q (w 0x26ba191c8d30fee 0x1c8432e48d3893a 0x19042ba85188cbb 0x16d42ba850691af) (w 0x1a433b80de91b7 0x1482191c0af0646 0x14fa33bc64f0aea 0x13fa471c49d1092)) (q (w 0x238c2ba84db11a6 0x15d428148d391b6 0x234e35188d30afe 0xcd6253833512ed) (w 0x129e096806b12c1 0x2d43f0c0030fc1 0x20a41c8869891b7 0x2d400189090986))))) (q (q (q (q (w 0x238a414c32311b6 0x13ec2da857f0312 0x18142a784fc91eb 0x14a22a7c5b70c86) (w 0x153c42a82270456 0xa3c436454f8956 0xc8e19188290266 0x16d2414c6a311bd)) (q (w 0x242e27d864f099a 0x1a7243ac0cf10e9 0x288c2d2469d80da 0xe417349218762) (w 0x1e5c372800a9267 0x24604880d68dcb 0x13923cbc8e30b69 0x238e1248667145a))) (q (q (w 0xb8219ac3351151 0xd32454c26104c6 0x4a49ec26504c2 0xe2443f49418ebe) (w 0x25462ba850e9293 0x285c0f5809f042d 0x4440868103020e 0xfcc1e4833492cf)) (q (w 0x148c26584cf08b2 0x1b0c26886b709b2 0x3c44698078866b 0x1d3407980ed01ce) (w 0x1e7235bc0d5019a 0x1adc19a88d380c6 0xf0449443358646 0x26242ee84af0d6f)))) (q (q (q (w 0x20ec43a870101be 0x35419a83330166 0x254430143358646 0x8dc2fa49518762) (w 0x63c4a8860b0c26 0x3b407880790fee 0x203406a849d01e6 0x198c4e34237866a)) (q (w 0x2694079831b12ce 0xccc059883b0a86 0xc8c06a8335046e 0x1bbc4668078846f) (w 0x39c07987bf09ae 0xb4c0878111021a 0x2422088c32301aa 0x134408889c70f86))) (q (q (w 0x234c16883230d86 0x20a453e41118646 0x3cc07881b700f2 0x2a4066874d0dba) (w 0xc8c255849d0222 0x2622088c0d5046e 0x2cc1b48875095e 0xc8c06a81110666)) (q (w 0x63c4904111846e 0x1fdc079807901f6 0xcd640680d501e2 0x240414a44d78222) (w 0x26941eb8353062a 0x44426b80b306d2 0x44619180d5046e 0x215211bc0870d31)))))))) (q (q (q (q (q (q (w 0x127447142958e46 0x23ec3c544d78956 0xf4c45845f5907e 0xaac458455b8ab6) (w 0x1fba305c7650ab6 0xb84131838b0bea 0x1a0c3d883d30832 0x44406a83010646)) (q (w 0x1fd435b83508833 0xc8c41d86990e02 0x106620c80b301aa 0x11161e983d50889) (w 0x180c28788e90a5d 0x1e407d83b10c0a 0x12ac07680e701e6 0x65422a45f581aa))) (q (q (w 0x1e1422481450ffe 0xadc1618405090a 0x17d43bf83231162 0x112a22ac1110832) (w 0x1f54304848502f6 0x33406f839500de 0x3c419187850152 0xec42e9827b08aa)) (q (w 0x1dfc1b980f301f6 0x44420c85f506f2 0x33c389445581aa 0x174c13d84550012) (w 0x1dfc07980fb0762 0x10642fa837306f2 0x115606a83c101aa 0x100c15783f7004d)))) (q (q (q (w 0x340088784804f 0x9ec01385f4855f 0xe8c1d080ed01e2 0x3540888455078e) (w 0x1064157877f0532 0xf1406a40278646 0xaec06688008533 0x115606a83a10f0a)) (q (w 0x6144e181df0919 0x37c266880b045e 0xc2c3fb8039007e 0xec42d2860500f2) (w 0x115406780f301f6 0x1dfc37082990bea 0x4440138307055e 0x8be20c832301aa))) (q (q (w 0xe5419289bd0915 0x14bc22a80cf045e 0x3ec2fa83b10c0a 0xa6407380f300f2) (w 0x9c18386e10742 0xc8c255877f055e 0x9e20c80d50222 0x2162088c0ad134d)) (q (w 0x130a117c38910fe 0x44434c898900c2 0xc8c05983331076 0x1f52013c419004e) (w 0xc8418e8383017a 0xae443083948833 0x184e44a843888ab 0x259c05480cd1255))))) (q (q (q (q (w 0x984141841908aa 0xe6652d83988833 0x98c46a44558832 0xc7446f87d48d6f) (w 0xb9435180db072a 0x12ac24e86b71062 0x11541b9807901e2 0xc8c06a83c701e6)) (q (w 0x197222ac0270796 0x18ac2d586b10caa 0x3c403c845507a6 0x3541e580e701e6) (w 0xddc2834455804e 0x12ac485873109ca 0x14641bb84f48cbb 0x134090865d0c82))) (q (q (w 0xe0c17383ef08a6 0x1fbc191849d0832 0xfec1e5855701e2 0x3cc03c80ed004e) (w 0x6aa1fdc0d508aa 0x22e41fc844b02ca 0xf2c079886707f6 0x35422a80f10aae)) (q (w 0x195419b43fb804e 0x18ac2d5862901e6 0x984141827b06ea 0xb94170804d00ba) (w 0x9c24e838b1062 0xa0e06a83a10746 0xe2c11e82610da9 0x3541fd8283088a)))) (q (q (q (w 0xcd619a8283804e 0x1f9c48a89230be9 0x8f41e58557078e 0xa0c3bf82af066a) (w 0xa0e013832301aa 0xa6c4bd81091375 0xe440381098512 0x1b2414482e704c6)) (q (w 0xf6419180d5077e 0xd3214dc283004e 0x230219ac2850712 0xe5401c806f0c26) (w 0xf1c1e58399068a 0x20ec34c80d501e2 0xc8c013829b0506 0xf041c483508073))) (q (q (w 0xa0c06a80b30072 0x9ec1ff89188073 0x220c49e83a30742 0x35401c836907ae) (w 0x282201cc283004e 0x13f42c087210312 0x140a19bc49d0b6e 0x7e428385190e62)) (q (w 0xfc447a84ab0f8a 0x24241a2812107ce 0x2cc004899900c2 0x3b407380f11106) (w 0x1e41e3881906ae 0x1114199854301e6 0xe406a80270796 0xc8c41d8699009a)))))) (q (q (q (q (q (w 0x6f43c943758506 0x1bc09788c103d6 0xf2c34c886706ea 0xf1c07380f31076) (w 0x2cc14d832301e2 0xe406a80270506 0xe406a8445047a 0x9c14183330a86)) (q (w 0xa0e52682548073 0x251a14dc315050d 0x15e21bac0d51086 0x206c28c84f506ee) (w 0xdd42a586a30f2e 0x4ac1f283370dea 0x262418a86631212 0x1e4257835306a2))) (q (q (w 0xf141e180e701da 0x1a64079804d00ea 0xbac19180d51076 0xccc2a180b30072) (w 0xa6401c4075804e 0x14bc46486048533 0x3ec1fc83b1101a 0xe7c44c87f700f2)) (q (w 0xf2c07380f101e6 0xe401380d50bea 0xabe03a8323055e 0xcde32385750a35) (w 0x16da1bac8951441 0xcdc46b881b143e 0x1a8c24e82eb0956 0xe406a83030602)))) (q (q (q (w 0x12ac24e86a30f76 0x35401c83030602 0x1bfc21c4337855e 0xe543f18337025e) (w 0xc0c18080cf0572 0x1e407680e70072 0x1d406a829901e6 0x9c15783cb06ea)) (q (w 0x151c4a086c280eb 0xc04191807509a2 0x1e415780390606 0xa1a03ac0d501e6) (w 0xf9c18c83d30022 0x37c16d82dd072a 0xf2c03a80a9019a 0x9c157803901aa))) (q (q (w 0x9e06a80390786 0x22c201cc263100d 0xffc4a440758fe6 0xabe1e080d48533) (w 0x135216dc9950b6d 0x1402191c4070716 0x151c36183378f4a 0xe5406680cf0e12)) (q (w 0xdde06a80f300f2 0xff40d58743021d 0xadc458844900de 0x4d41a283770586) (w 0x3cc078836b004e 0x1be06a88190796 0x166c28281f90f55 0x204a15bc0270956))))) (q (q (q (q (w 0x1bc14784df0162 0x261c2c1406f8796 0x1af42ca84e30733 0x3cc03c80f1004e) (w 0x18e21e1c04d01aa 0x48c2a743fb852a 0x1e407880e71466 0x15fa091c0d501e6)) (q (w 0xfec091840790fa 0x37c1e18123900a 0xddc18d83470722 0x1e4073836b0956) (w 0x160a1e1c0d501e6 0x149c2ca85630eda 0x30409180270b3a 0x3cc03c80e70956))) (q (q (w 0xe642b143fb81aa 0x3c4013859509c6 0xe6606a80f300f2 0xfec06f804d0246) (w 0x1bc2ad83c30162 0x1e4073836b0956 0x1f5a037c0d501e6 0x1d0c06783910f9a)) (q (w 0xd1c1bb412381be 0xe4606a836b0162 0x1aec2a3833709b1 0x19c03083770636) (w 0x1e41b583910246 0x48e0b680d501e6 0xadc0c388050499 0x1bc09182c30892)))) (q (q (q (w 0x1e41b584ab093a 0x1be06a881901e6 0x1d5427e861709b9 0x1e407880e70956) (w 0x13ea091c0d501e6 0x1e407881230eaa 0x48e20380d501e6 0x1bf415bc0d90729)) (q (w 0x1ba19bc26504c6 0x160a037c337088a 0x167419bc4e30ebe 0x21521e1c5970723) (w 0x1e407384ab143a 0x135c1fdc0d501e6 0x1e407880e7080f 0x191a20cc0d501e6))) (q (q (w 0x193c27d85b50ebe 0x9c1e188050832 0x3cc03c80f106d6 0x1ff41fd441981aa) (w 0x1be037841887f7 0xa52017c02f0089 0x185c29a429587f6 0x1ba1fdc4ab0c62)) (q (w 0x3cc06a406f855e 0x14ec33384dc855f 0x1bc1e380d48833 0x8ac1db885a88a7) (w 0xe9413d86310a6a 0xe961cb83a30742 0xabc03c80d508a6 0x37c06f127a)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,657604719695413264),(11,109412682498185),(19,1499231),(20,516155),(21,1121528813870252208),(23,774704908217745549),(25,918845935957803149),(26,8486466158036507517062),(28,8412728726839155613899),(30,1035933474659762223),(35,7933036814229268979851),(36,4722897966455855734831),(37,72845492303143909704466573),(43,968374534997680271),(55,9150553448842857611359),(56,14429921343),(58,596749970568127874425217024056),(60,12885680192),(64,96768768655499),(71,1085481871218172070),(72,4462655056206179551408873255616652),(73,12081062034),(77,95663820357678),(82,1116998822741934174),(101,990907380299702411),(106,1835103),(125,14362869846),(126,8486331036855090684078),(129,873790146729820294),(130,873792345753075846),(131,873796743799586950),(132,69823436044572409723961478),(133,873798944769237147),(134,873791246241448070),(135,873793445264703622),(136,8486470661088258187398),(143,1026919682631073959),(145,74959820985658432790446136),(154,8523413684433464967302),(155,1035923583082487942),(156,1035927981128999046),(157,5276264235128024588326),(158,596757225045801650684908077250),(159,1040455772629557383),(161,594278926709731764407953981584),(162,101167352160403),(171,11678351531),(172,11544125578),(173,1026919682966642856),(176,1121528813870096557),(180,4464503913093844484121),(181,9150634513636217192623),(183,554630386601943883225057583142),(198,4612194984014454841361),(200,869295894897729693),(204,8265069165717538734161),(211,132506654875817),(212,1085494517682217105),(215,1080963428250927248),(217,127007553347719),(220,7121267441558950232111),(221,12215279762),(227,9150670554525783654568),(233,1044962121035858055),(241,968375087236792473),(247,15369437304),(250,8523422700980246069390),(254,12416393279),(257,1117015867252219962),(266,1116994424628682904),(268,118209782366271),(269,32989308665898),(270,453131393819343980141442719770),(271,32989308600346),(272,32438948806682),(278,106115154436265),(279,4888630235815049998907914709483714),(280,12886450332),(281,16644833409),(282,1040432681274704047),(283,968374537212289166),(286,8892371100401353334978),(287,1121530463808970936),(290,121506236194840),(291,4722659249834531618863),(295,126454307086364),(296,67707446605564675520987184),(297,1080969473349263407),(308,307039356319737415769300418588),(315,74962293182692814099144904),(321,869295895434625190),(323,8412728724089973891266),(326,127007486042247),(328,1035945575865450695),(329,101167351849095),(330,4868347804447043681600516905222200),(331,69521130771167260737863874),(332,616564567647545705359650398402),(333,68917073721256964645314754),(338,74962256293718159898493070),(340,136903225057464),(342,576949579437753854169768378502),(343,1581151),(346,68916594069877852527411339),(347,120960373571735),(349,113263389532298),(352,1121520016703463627),(357,14161174670),(358,14362787926),(361,13893132383),(365,4575220407982388125721),(367,119309226336310),(382,72846267097939447437975686),(383,8412670175645416308881),(398,117661972979858),(401,75264487757631218557509833),(403,132505044328590),(410,1040453024454729929),(411,6715263429903678709814),(423,4353949547791886106646),(430,136905372336297),(432,15503646855),(439,4612194984014522097681),(442,127008761110697),(443,74961518329366423658348639),(446,9187505488733100589209),(447,1085463728604979342),(450,100615448510488),(455,101167352111273),(456,819734304602464310),(460,95663887400974),(461,1121523315976560841),(463,16711819465),(466,9150598491985554194497),(467,1026942224498704541),(469,33248374904215516744040465),(470,15435972719),(471,62128917250127),(473,72543814313632103021019278),(479,125908511481958),(481,1080963975791255606),(485,227),(491,16711983320),(495,355820107844632593),(496,1121523862846480534),(502,1121528813870399686),(506,7158160958847051710598),(507,1121523865061089449),(509,8449311413827673792568),(515,72541305209613621033181240),(516,1080992019110232232),(517,1117020816129196200),(518,9150666051479267508390),(519,563012083009732682),(521,1008889887065841751),(523,62569364289242712597422128),(524,72541305209599325368680476),(526,16108069036),(527,15906611372),(540,74962256293718160435437736),(546,16175112400),(551,12081062039),(552,101167352152230),(558,136355079839911),(571,4612231019409416134716),(572,100067437764751),(573,12952797242),(574,4464643554371925901368),(576,15436054639),(577,124806650757288),(584,118209245298823),(595,932345739924816007),(599,118761685704851),(606,16107184225),(608,16108011631),(609,8486326528305781686415),(610,1035947225669755014),(611,4722884457306845331515),(612,1121502422705299632),(613,1035908187906162790),(614,562985691509022737),(615,80273610948722),(616,1080944184179867760),(617,833236304170303548),(623,127008760782983),(624,96768768704678),(628,1085495068646301872),(630,131956832059503),(632,15571148966),(635,1080977169931051089),(640,684627416971264024),(646,1085473625350676636),(657,80273610948714),(658,13825359983),(662,544971292731129894),(665,74962256289190917616443486),(673,13087727702),(674,819735405792378934),(675,80273610948666),(676,113813011087535),(678,927821796849270862),(680,963870386017198219),(681,1008886590141939808),(682,64685206127272410331078795),(683,1085494518152093871),(684,16644751479),(686,564559297937638673671957897362),(687,1085489020191482032),(688,98967590600828),(692,4722884455657577889854),(693,1121523865061171369),(694,968374534997622918),(695,131955220652110),(696,797195961876471822),(697,1080987068824666158),(699,68727127679037),(701,12886392895),(723,1035951073422860384),(747,38689869460741929801596975),(750,1035943925054292115),(762,136353804828767),(764,1026938926433427591),(772,116010759012502),(773,74962293182697762505490639),(808,8264925050529462878257),(809,824243403734728790),(811,126457662546031),(812,1026942225639678146),(813,113813011112078),(815,131956831797359),(816,576496490189807633),(817,968374536943911051),(818,932357836364963985),(819,508958989057720337),(820,38689795484596856279998481),(821,7158160955548516860042),(822,4722911454162846089241),(823,1121522216330772632),(824,8855473062466563088465),(825,4722897969754994884670),(826,68723839295536),(827,9150269675879394713648),(828,16443449524),(829,114363102224523),(830,3505273222910215340057),(831,68916778559838786648817806),(832,33249260347934903160397866),(833,1035951623716331725),(834,15436726383),(835,113811266068646),(836,12214345791),(837,531476438915244054),(838,131956831281259),(839,10335928343),(840,1117006520397512823),(841,136354878374007),(842,481917598943272974),(843,11677474879),(844,118209782169742),(845,16443138194),(846,932341339932147846),(847,34156212980577554080808998),(848,132506722082992),(850,118211527385238),(851,1085495065357689003),(852,7342335619424651501590),(853,873799495061913738),(854,72846267160992591470190726),(855,4722929468561355661368),(856,1044962122311065775),(857,559606930624056423382736355374),(858,1121523864993988761),(859,9187505493132019622091),(860,819733752497750062),(863,8412526040113757872262),(864,15033958529),(865,80273610948732),(866,864771402066083904),(867,4612231017210392879133),(868,1040449725382910154),(869,7158124915755777605766),(870,8264798949191549976654),(871,131950053392449),(872,9187564041576979701936),(873,1121528813870399654),(874,1085491219147604166),(875,1121523865128206516),(876,797233348962942992),(877,98967590600818),(878,8486326530506415587462),(879,62266099870727869073277062),(880,8892357587952331268290),(881,963875885588340800),(882,68915892971990466314748043),(883,9187564043226247192752),(884,1040432131183337622),(885,1121530462063755417),(886,64684246752438998931751054),(888,113811266068650),(889,8265006132368071917711),(890,136904768684244),(891,1040449725315334291),(892,932346290217803914),(893,96217603424395),(894,14430003350),(895,616566683083154481839636349067),(896,113811198787734),(897,136352327721024),(898,117660630048832),(899,1085473625686343855),(901,72846045570359781437407376),(902,136352327803005),(903,1040449725382910094),(904,869292043183980590),(906,1121502422369714342),(907,1035945575462789254),(908,75264524556531677361733805),(909,16443400372),(910,1040432130981970062),(911,4722884457306241294398),(912,85766269542459),(913,1035913683047817277),(914,1121502422705234089),(915,15503745190),(916,8892344067255361183910),(917,98967590600762),(918,1085495067303862445),(919,972895731307430035),(920,3947882487389488463886),(921,1040445325188653191),(922,9150125554641991589935),(923,869295345141883022),(924,15436791927),(925,16711983288),(926,132505715417264),(927,72543814295617704243101838),(928,16107552879),(929,14429610126),(930,123152752181295),(931,123156980162656),(932,1080987070167130256),(933,69521167655635563243274390),(934,932345739924947091),(935,1040445877024571527),(936,562985691710423069),(937,4722911475606074622008),(939,517946946456313882),(940,1085469226834428073),(941,6161743979463571816470),(942,7084382987553988771984),(943,563012080190840849),(944,819754099772031039),(945,79172958330896),(946,8486479672687237652682),(947,75264635363109006095352008),(948,9187559539074112323751),(949,15906472108),(951,35667554709024130031992854),(952,9187559539074112315559),(953,8412526042313250930856),(954,7158129430351393734795),(955,6161744005855072501830),(956,1117015859333111863),(957,1116998267818156087),(958,864790096045736000),(960,12215238719),(961,8486466158039661658246),(963,126456723005504),(964,563016481593065532),(966,936862532081139847),(967,4612231018861203963954),(968,132506721845420),(970,4624869764775942602002249773301894),(972,69520909405721580576882834),(973,35665710034614558912618518),(974,8486466158035635101830),(975,11879669898),(976,936862535705477262),(977,52896777140706607834316860),(979,4612113896130075877401),(980,571996609764109536384279568406),(982,1116976274834137143),(983,873797845257437327),(985,1117015867252736089),(986,45944494100415551516114958),(987,1085473625417785500),(988,563012082338488349),(990,106663836344454),(992,8117513261617339646090),(995,4612231017210728382493),(996,8892357580805304344770),(997,1085473625216540847),(999,96216797241383),(1000,4243215040154167599151),(1001,126457662529594),(1002,116010826260627),(1003,7158124910807975280774),(1004,3800425643785434161174),(1005,5571448169104933314598),(1006,103915594293390),(1007,96218677321870),(1008,100617059221639),(1010,517946396499173398),(1011,8523413693231168536710),(1012,8486466157489234174016),(1013,12416573609),(1014,35666521691354353029759001),(1015,1085491220020134095),(1016,119310837670039),(1018,8486452634044761030790),(1020,508960090515767313),(1021,436884901942657053),(1025,1085494518957662409),(1026,1116998270905163831),(1028,113810661916807),(1031,918845936159113366),(1032,7637866382803025838144),(1034,1008923428546789520),(1035,1040428282691043463),(1036,8412728726839155589314),(1037,563012083009585200),(1038,1040449725315760270),(1039,131955220668523),(1040,8412728729038313029826),(1041,7084252354570109820987),(1042,1121523865866666196),(1043,824250001677009043),(1045,968375087236792467),(1046,96218408771726),(1047,1040432681274720431),(1048,114363102478511),(1049,1085485721589465289),(1050,1121523863249158325),(1051,96768768532615),(1052,968389382498336903),(1053,118209782177926),(1054,126457662529583),(1055,9187505493132019597506),(1056,4612231018861204095058),(1058,1067478468093370536),(1059,1116998273120706712),(1060,576496490391142429),(1061,100615649910926),(1062,72846193301955953345216706),(1063,4612217503663067480126),(1064,1026944424931295426),(1065,1121520016703504534),(1066,544971293200973880),(1067,4353940568632795340862),(1068,1085495068847743184),(1070,75264487744119319828267208),(1071,1040449725517127830),(1072,114363102093451),(1073,114363102445713),(1074,69521130766643865874161798),(1075,1085494518957400233),(1076,9187577558973266985127),(1077,8596714223584733315142),(1078,15503769766),(1079,864776896872423488),(1080,4722929486155689426973),(1081,9187564043225576104141),(1082,13892763787),(1083,75264524628591471295561922),(1084,1040449725382910157),(1085,114363102478471),(1088,5050916748228279694519476251271227),(1089,1121520017039089872),(1090,1121531012960420020),(1091,13825335399),(1092,8486331036855090659496),(1093,132506990485680),(1094,562985691509047338),(1095,136904768422068),(1096,132505043869835),(1097,1121523315976634537),(1099,1121523315976364201),(1100,70126220951341723301773506),(1101,1040455772629491847),(1102,1121530463808970968),(1103,936862535235461255),(1104,10402971706),(1105,1080992019110232231),(1106,1117010365533331514),(1107,616559428347311871236395253830),(1108,13960339651),(1109,616563661100750440629039333570),(1110,517946946456313898),(1111,596758433233287575521941274694),(1112,132506722107595),(1113,4243233079294843084879),(1114,990911229328965786),(1115,1040450275608510671),(1116,1121528814205984976),(1117,4612217505313207337019),(1118,116009685147786),(1119,544971293200973849),(1120,1040449723772100783),(1121,576496490122706969),(1122,1121530462130938039),(1123,121509995208902),(1124,4612194977416445403153),(1125,436900847076180033),(1127,8117531279314249793682),(1128,9187564043226448634064),(1132,4722875446807511826479),(1133,118209782341767),(1134,1026919682631098536),(1136,4464621024826768957457),(1138,1026919683100868776),(1139,9150598489787470610632),(1141,126458199982199),(1142,15435948079),(1143,616566985868164851538708725954),(1144,7969961829223548510375),(1145,1121523865061171383),(1147,130305953980587),(1148,75264192600716640590872729),(1150,1044962122311327951),(1151,563003286044147741),(1153,62128917282895),(1154,11677458478),(1155,8560329705972183711912),(1156,100616455241874),(1157,1116971880478679087),(1158,1121523315238314134),(1159,103916131229862),(1160,9187505488733838868674),(1161,75264635363083714307678375),(1162,70126220951343373106135234),(1163,4612231017210728374301),(1164,1121523865866707160),(1165,9187564043226448634072),(1166,136905372664009),(1167,1103483076057931942),(1169,9187564044322335940742),(1170,11677712430),(1171,9187564043226314367183),(1172,66498853124626031253307535),(1174,64987400589598832329089163),(1175,1121528814205984944),(1176,4612231017210392862780),(1177,936862535571259531),(1178,972895730904776839),(1179,113261912383542),(1180,4612122919274195460125),(1181,1116992773347090489),(1182,14497276099),(1183,8412683685340961161351),(1184,361522017892742082341798158395),(1185,75264524642109965081100456),(1186,4722875425365827223599),(1189,1044962122311000233),(1190,114363102445743),(1191,1085463728873414798),(1193,1085463729074946190),(1194,10268860558),(1195,932356186829086859),(1196,1035945575462789271),(1197,131953610055734),(1198,8486322025257252274310),(1199,562985691508981786),(1200,96218408665226),(1201,1049465169229701254),(1202,1040428282691272873),(1203,74960559017599351705911430),(1204,131948911910955),(1205,72846340947976033335263408),(1206,63229032587315),(1207,52231164887096),(1208,15436529783),(1210,8412692694193309008011),(1212,824254948606820487),(1213,7969961822627082592394),(1214,41210611666414574447604504961240686730),(1215,4058765635257266298927),(1216,68917073743777711762563266),(1217,436897547668676625),(1221,13893132463),(1222,8265082710607321956496),(1223,4722659250934311739417),(1224,1013423729169260689),(1225,873796744135131270),(1226,3505174140419878133785),(1227,8486443636193032790150),(1229,932341341341573255),(1230,15435948090),(1231,544988887534731344),(1232,38688024583653332013522969),(1233,118761685573767),(1234,8486470663288824971398),(1236,1040432681274695830),(1237,1117015863091470423),(1238,1008905284121591904),(1240,968391031765778567),(1241,563013731270271005),(1242,16443400371),(1243,10067493003),(1244,1008923974476578905),(1245,1040455773166624934),(1247,9187564045974489211056),(1248,69823804979453883109982342),(1249,70428415436174596618125454),(1250,792729753228730503),(1251,8486326528305781686406),(1252,74960522106096258035064984),(1253,914328042880680078),(1254,4722884455657577889851),(1255,128106460790951),(1256,1035926881885814886),(1258,15906463915),(1259,1035941172315086919),(1261,130303940485286),(1262,1035945572509343772),(1263,1085495067438088337),(1264,14362271799),(1265,13825335343),(1266,4612231017210392829981),(1267,13825065023),(1268,8486331036855224877224),(1269,16175112368),(1270,1253471),(1272,132502896590993),(1274,932341891634380939),(1275,114363101986955),(1277,97315168198715),(1278,68723839295544),(1279,9187564043776405405867),(1280,563012080190840879),(1281,576525630872207419),(1282,563016478237351991),(1283,1080987064529297504),(1284,576496490458251311),(1285,101713214709819),(1286,9187505493132288139458),(1287,941321049181347888),(1288,8523269561548874842287),(1289,8412692695292820635790),(1290,131955220668463),(1292,7600923328665922953231),(1293,8265136755452319170704),(1294,1080949679992610877),(1298,1121528813870317752),(1299,15571148995),(1303,132506721951920),(1304,126456051982451),(1306,136347495292971),(1309,126451824091242),(1310,9150512885652569923662),(1311,1116976276981882938),(1314,1116978477548707933),(1315,963853891463290969),(1316,126458199507063),(1317,8486186877131357364311),(1318,103916198355110),(1319,6789212565475876470904),(1320,8322408495),(1324,16644882551),(1326,1121523863517585558),(1327,927820695726727249),(1328,8117513263266808783002),(1330,8321884203),(1331,8486452642841458229398),(1334,1117024656970113136),(1335,1080990362393010288),(1336,126457662595150),(1337,1040450275608486038),(1338,69823878775441777262977166),(1340,9187564043225643098295),(1341,616568195125877223662843969680),(1342,9187559539074112348340),(1343,1035937327380496551),(1344,1040455771018895529),(1345,963853889651286074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400130 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18121dbc9950b49 0x1bc2fa44538762 0x3b449d875080df 0x115601380d50956) (w 0x137226ac64f0a7e 0x135e3b184fd1366 0xabc1e383a500f1 0xe9603788a901aa)) (q (w 0xb8443d834506ed 0xe441080d506d6 0xe9403788a901aa 0x3cc1fd80788073) (w 0x164428a81f701ce 0xe941b580390c5e 0x1d201cc02701aa 0xe941ab84a3093a))) (q (q (w 0x3b407980791276 0x39c203802701aa 0x3cc03c893b01e2 0xc840d98377004e) (w 0x214407680390706 0xe9406a806f1152 0x1d4305829480eb 0xe407383570956)) (q (w 0x3cc03c893b074a 0x354037802701da 0x14fc4ca85b480df 0x1e4037859b0a3e) (w 0x35407380ed01e6 0x9e4473406f804e 0x1bc06a83a50072 0x3541b383348073)))) (q (q (q (w 0x1d64ca85b080df 0x354076893b0ccd 0x135c27d4279804e 0xf0c20c807504f2) (w 0x39c139826b045e 0xabc03c893b01e2 0x3b41228397004e 0x3541b383c700de)) (q (w 0x114c30a406f8072 0x14c41d8852e80eb 0x1d40738455045f 0x354079807900de) (w 0x9e61c383c680df 0x1e407388e11439 0x8ac26e80d501e6 0x3cc03c80f101ce))) (q (q (w 0x63c33b429581aa 0xa8c46343358c92 0x1bc01c827310b2 0x127414a824886cf) (w 0x3cc03c893b0956 0xcd401380d501da 0x1e407880e709ae 0x135406a80ed01e6)) (q (w 0x39c1cb824506ce 0x354079807901da 0x140c3da8506852b 0xa844a68122866b) (w 0xe42558295078e 0x1e449d80e700de 0x9c06a80ed01e6 0x1be115898e8073))))) (q (q (q (q (w 0x9c2c683b10b15 0x143c1d885108247 0xa860f88750852b 0x47408b82130e75) (w 0x24f414c885086cf 0xf0407983671232 0xa6601380d501da 0x8bc03a806f0245)) (q (w 0x39c255849d0532 0x3b4079824500f2 0x2452037c03901aa 0xec41db424587f2) (w 0xa540918027059a 0xe40378883045e 0x3cc03c80ed01ce 0x22a443b406f81aa))) (q (q (w 0x21441ff8322845f 0x8bc1e089191152 0x9c07680f306ce 0x1bc06a83a30742) (w 0x111443b422f8072 0x3cc33e80788533 0x5041ae432381aa 0xdae4a183f907d2)) (q (w 0xc4c19f80970669 0x13406d8399072a 0xb8417282cd04fa 0x128c1b386b71062) (w 0x1e407880ed004e 0xd5c441806f01e6 0x35401c822f078e 0x116c109848c8073)))) (q (q (q (w 0x1be44e889307f2 0x8be0c78a0f0071 0x1154294872112dd 0x9c076893b01ce) (w 0xb6c290433581aa 0x39c07682db8a82 0x9c06a83350b3a 0xcd41578078866b)) (q (w 0x13e43af85b2866b 0xd9e0798078867f 0x35417d82d310a1 0xb6415b43778072) (w 0x206418a8351069a 0xbec17a82d304f6 0xade1bb803901aa 0xf5c01c839f10a1))) (q (q (w 0xb4e06a8369127a 0xb04187806f04f5 0x22ac1a880d9072a 0xadc49e8039004e) (w 0x3c415789ed07ae 0xade06a836905a6 0x165c29d82a10a35 0xa8601384ab0c92)) (q (w 0x39c157807913da 0xc541eb893d0dc2 0xf2c01c839f056e 0xb0606a833506d2) (w 0xb4e26d87a709c9 0x63c46488c309fd 0x9c24e83c305a6 0x39c157807913da)))))) (q (q (q (q (q (w 0xc5449e86e101e2 0xf2c01c839f056e 0xcd406a836907ae 0x19a429042b78582) (w 0xb0415b859d09fa 0x27b401384ab093a 0x35407882af00f2 0xabe11784da80f3)) (q (w 0xa5403a87a70b49 0x1e416683b10246 0x39c1504075804e 0xabc28c412381aa) (w 0x8bc4b68322852b 0x1e4166829505a6 0x9c19f8337004e 0x1e416d859c80f3))) (q (q (w 0xc0401380e70246 0xe406a80750606 0x35407680d506ce 0x161201cc4ad004f) (w 0x109431e4075900a 0x58c0d84079903e 0x7400c835281ab 0x8be01486ae8247)) (q (w 0xee214ac0271175 0x7dc3d442a1804e 0xade4fd8448855f 0xb062de842b0b8d) (w 0x157a169c0271405 0x10bc2e242c7858e 0x9c42742db8b7a 0xc3e20283f685eb)))) (q (q (q (w 0xc8e40f80790bf9 0xcd6319846f0b29 0x1d9a0f1c20b03c5 0x12d42e4433787ae) (w 0x11bc01c433f8962 0xdde237859c86cf 0xe0e2fb842b0c39 0x173a1c3c4d31351)) (q (w 0xe66386864f0976 0x18121d1c23b1289 0xfba1d2c5f70966 0xeea147c28f0262) (w 0x1b3c2e743b1804e 0x281c312433f867e 0xcb419b43b7897a 0xeee0c388c28773))) (q (q (w 0x192a1e0c6f301bd 0x166a1e1c46508d6 0xfde1e1859908be 0xfee301842b0c81) (w 0x101e302842b0c85 0xef219cc0270671 0x9c3fc43bd804e 0xd0601383408833)) (q (w 0xcf21a1c0270685 0x9c19d433d804e 0xb5601382d48677 0x220216bc02705ad) (w 0x9c47f4453804e 0x127601384c688ab 0x24e204dc0270135 0x9c2b444a3804e))))) (q (q (q (q (w 0x12b6013899e8957 0x232a258c0270e3d 0x9c49244bb804e 0x1260138048897b) (w 0x175a263c0271399 0x9c34544d3804e 0x135e013885689ab 0x19ca0dcc0270371)) (q (w 0x9c43844d9804e 0x29601380a489b7 0x2212013c0270a65 0x193226ec23f07f2) (w 0x3cc2e544ff8966 0x141632684b50a07 0xda4441891d10a1 0x14462f5862d0c22))) (q (q (w 0x84436b84050ad5 0x1712202c115080a 0x126c24c87e907ba 0x185425a85be8a2b) (w 0x1d9422286b68a3f 0xba298c3690602 0xb3c03b816301a6 0x12d4290402f8892)) (q (w 0x12d42e240d38a12 0x98412245338c76 0x12d42e1453587da 0x12d42dd45418c62) (w 0xc4c19c454b8be6 0x156e13e83408a9f 0xb9403988310355 0x181402784fc80e7)))) (q (q (q (w 0x16f22afca19096a 0x190a2b4c605096a 0x6fc4f4456b896a 0x6c09c45759112) (w 0x15fe42883c68af3 0x22a429888510fdd 0x160636883010dce 0x26ea2c6c9030c01)) (q (w 0xacc48883cb12f6 0xae414485eb0c5a 0x7444b889e10786 0x42609181088baf) (w 0xbe4322841909f1 0xd8c4888621109a 0x17ac316835706d2 0x175c36482890786))) (q (q (w 0xbe64f081d112e2 0x4244ab83cb1381 0x175c40e82f90246 0x25c44f085eb0512) (w 0xe74326410983a2 0x188417783b105f3 0x14f407480ed09f2 0x424300849901c2)) (q (w 0x17ce1ce83b08baf 0x1c6a2fac6750b65 0x182e44e8a250392 0x15dc25284990491) (w 0x1ba309c1ed0aef 0x35c29e46158796 0x18be24c83bc8c2f 0x84a117c22f0b65))))))) (q (q (q (q (q (q (w 0x7c411742138392 0x18c62eb851d0932 0x3cc31081090b19 0x3cc29e862105f2) (w 0x18c4326458d81ca 0xc322c6c58d0b96 0x67c22586a101de 0xfe41e589431006)) (q (w 0x7444b889e1080a 0xf0c2c686450212 0x8bc3264631876a 0x172c0f8822f8932) (w 0x18c62eb851d0c62 0xda441280f30c29 0x19141fc86310c42 0x27844b885d70b1a))) (q (q (w 0xf0e31681d10786 0xf2c1f488f11131 0x182c48e891b0fde 0x16642f5862d091a) (w 0x4ea2c6c3f90786 0x61c2be82e50242 0x22c4358824507d2 0xdcc18383cb12d6)) (q (w 0x18b42c68369107e 0x166425084a50bd6 0x22aa09dc3f90786 0xc04370858d862a) (w 0xda448e85eb0c5a 0x11b4288813b0e72 0x122a09dc13b0c6e 0x1932288c1ff123e)))) (q (q (q (w 0x3c427c45d78cea 0x63c2fa864c8c63 0x3c427c813b0c8a 0xff43b9413b8a06) (w 0x7ac2788847037a 0x26c09788c101da 0x18b40c781890c8a 0x2942e58a59094a)) (q (w 0xf0c2cc80b30932 0x18c40c3813b0ab2 0x3b4336851c89e3 0x172c32584a509e2) (w 0x166424c813b014a 0x6dc415413b8786 0x140e056872e89e3 0x1564209820b1449))) (q (q (w 0x1d3c15c84ce8beb 0x1444228463185ca 0x191e05a89348c6f 0x7a44d4877103cd) (w 0x12640dc809b0cab 0x814252813b0c42 0x18da32ec3c30b32 0x1b6231bc739025e)) (q (w 0x17ac50886678832 0x188424c81b90136 0x172c10284a50276 0x1322334c3c30b32) (w 0x6e404d81cb0cce 0xf0c2cc84990b96 0xd5c09d8621094a 0xdb420484890cf2))))) (q (q (q (q (w 0x10d41ab86690e72 0xf0c2cc85cb040a 0x10d4059865c8ccf 0x18dc1e185990b96) (w 0x188424c81b90136 0x172c10284a50276 0x199a31bc3c30b32 0x26c1028637071e)) (q (w 0x166424c85cb0372 0x129409d86210786 0x126405285ca8c6f 0x18dc32ec3c30b32) (w 0x1f2c05981e68c6f 0xbe417583b08ccf 0x6440b3853d0892 0x284439c86670db6))) (q (q (w 0x197410284050992 0x26c31b8645033e 0x12642f585cb0372 0x18841e18599094a) (w 0x2cc3a541918276 0x284439c8a1100da 0xf0c2cc81810bd6 0x6042f587ae8c6f)) (q (w 0x1ce431b84f10c6e 0x17ac1e185991422 0x14f417c82a08c6f 0xd5c48882c701ae) (w 0x6fc0e181c10916 0x188424c85eb0c5a 0xb1c1ca40d78276 0x17ac3168911068e)))) (q (q (q (w 0xb1c17c86168383 0x193413d8227092a 0x115c0e581cd08b6 0x704246848b0806) (w 0x284439c84990c5a 0x16cc2f583c30b32 0x79c09d86210322 0xc401d803f01ae)) (q (w 0x284439c84f10206 0xf0c2cc812d0bd6 0x8dc41540d78c6e 0x35c36d81550206) (w 0x494096863702fa 0xf0c2cc8a110e72 0x2b426740d78bd6 0x60c04081e90526))) (q (q (w 0x1664508873901ae 0x123206bc5eb0786 0x2cc39c417d8692 0x17ac1e185991422) (w 0x24c0e188688383 0x7040f381e901ae 0xf0c2cc85eb1422 0x35c53e40938012)) (q (w 0x4b40498103036e 0x7a42f58a1103ce 0x24e1e185990382 0x6c206bc07d0361) (w 0x175c0c8407b80f6 0x184c04981870b66 0xe3a049c64d0322 0x8bc0c841c18292)))))) (q (q (q (q (q (w 0x296409781e903da 0x2cc1e185990126 0xf0c2cc80930ab2 0x7fc48f823e8127) (w 0x8be17583bc839b 0xbb402886310c01 0x10641de84f905d6 0x1ce409d86210932)) (q (w 0x104c05480af099e 0x27c09d80b30c22 0x193217cc3c30b32 0x644310853d0946) (w 0x27c09d86110826 0x115e1e185990166 0x5940d583cb1501 0x1664175844b1172))) (q (q (w 0x24c0c882430786 0x115c07183bd07f2 0x184420986210932 0xbe4322809f0276) (w 0x166405985590e72 0x18bc31042f98786 0x17d430844578276 0xd5c09d83c30b32)) (q (w 0x14f41ce89b2892b 0xd7c23a851d01c2 0x12541a8860b0c96 0xbe40c8813b0c42) (w 0x299c1a8447586ae 0x11d424ac73906a6 0xf0c2cc82f90126 0xaa23ac64d06ae)))) (q (q (q (w 0x8bc0b2c8b902ca 0xfe418783e10db6 0xbe409d86210932 0xc3e23a83c30b32) (w 0x14f222bc47508ad 0x115c52f80e30946 0xc3c2ac83530512 0xbe40c8813b0c42)) (q (w 0x24c24a864d08ea 0xc3e1e1859905f2 0x64222bc5dd0f31 0x248c24444958aee) (w 0x6dc0f686790d56 0x1b743cc84950012 0x18b43e484571072 0x166417c80930bd6))) (q (q (w 0xc3c39c83630786 0x17744d2445794b2 0x30410e44958006 0x16cc11384c301be) (w 0x12540c884a50932 0x24c17c873908ae 0x115e32683c30b32 0x244435081870bad)) (q (w 0x6442f5862d07f2 0x91a2bbc457061e 0x147427c81f90312 0xe7429e80e101c6) (w 0x188424c822708ee 0x24c2be81910276 0x19342d985770c96 0x91e1e582448313))))) (q (q (q (q (w 0x1b6a23bc5590bd6 0x11dc0d489df034a 0x8fa0d4c55907f2 0xac0b286790eba) (w 0xfe41f081a9045e 0xc3c22b81890ab2 0xf0c2cc849908ea 0x644121813b0c42)) (q (w 0x193209dc2f90126 0xe8c0c885b3044e 0x4ec32281910932 0xe2049c0930afa) (w 0x24c01c413b884e 0x64617a864c8313 0x23cc05241a98126 0xbe601485b2845f))) (q (q (w 0x1844a941898312 0xf0e2108038861f 0x115e17c80930c7e 0x135a23ac0090ee9) (w 0xeb401c44778476 0xe8e11583a289af 0x41a23bc42708ed 0xbc416a410780ca)) (q (w 0xb94025804089f3 0xd0e13e83428097 0xfba158c2b105ad 0xc040b242d7825e) (w 0x175e17584ac8aef 0x167a2eec07d0621 0x39c36045f58052 0x150435b83988c03)))) (q (q (q (w 0x45433c46138d82 0xac3ae81ab0912 0xa5c41883f90aee 0xde41b480f10c26) (w 0xe642a5883f060e 0xa5e19f86c10a82 0x15041cc854b1419 0x2446746138d82)) (q (w 0xb3c0b18077008a 0xda41b9802f0892 0xe642a5883f060e 0xbe360833f0a82) (w 0xf2424d849910d5 0x147c4eb85050c86 0x18ec360839906d2 0x52c0d54045852e))) (q (q (w 0xf8c0908185004a 0x36406681590d86 0x126407880cf01b6 0x141432183c90936) (w 0x153c1ca40258d82 0x106c02286a1004a 0x18ec4eb8291005e 0x147c1bc83570932)) (q (w 0x184c14b860106d2 0x15041cc854b107e 0x152c12386c1067e 0x1b041cc8369067e) (w 0xf244574025852e 0x141424d84990c86 0xb0c45c89d70c76 0x152c41f8307004a)))))))) (q (q (q (q (q (q (q (w 0xda428f833f0a82 0x9614b86c10732 0xd3a022c2cb0639 0x4840968585012e) (w 0x33c06689610d8a 0x12d424c859f072a 0x3661f8851480ef 0x159c02280771162)) (q (w 0x147c1b9804d0abe 0x3c41bd80d306d2 0x20fc183837910a2 0x17141e485410a96) (w 0x141401284b50b8e 0x1163608399067e 0xf203bc49b0561 0x161201ec025096a))) (q (q (w 0xd0404a809707c2 0x1264350819b0efa 0x105420d803d0ace 0x39c2b48077005e) (w 0x20fc28f837b01a6 0x152c428833f06ae 0x1fa402283790a82 0x12d4360839906d2)) (q (w 0x17141e480d9004a 0x12d42e383690a0a 0x9143608399004a 0xcfc1e583690a96) (w 0x1ca012c6c10732 0x15dc01583e90282 0x94159853107f2 0x152c41f83070796)))) (q (q (q (w 0x1b041cc833f0a82 0x150442c87ee804b 0x1b0419f80250602 0xbc2018850805f) (w 0xcfc2a0854b0fde 0xbe01286c10732 0x22cc01ec56b0b8d 0x15a428f885907e2)) (q (w 0xf1c48d8533005e 0x9436085050a82 0x1e52022c399067e 0x14ca002c00b000a) (w 0xcfc13e827f07da 0xbc2b4851f0732 0x126c1e582d50017 0xcfc185855f0ad2))) (q (q (w 0x114175802f0d82 0x654353895280e7 0x1fac16a804d000a 0x2c17585690936) (w 0xbc1e580730136 0x94243845b093e 0xcfc02286e10732 0x21ac36085410a96)) (q (w 0xf24005849b0932 0xc241e588ef0a66 0xf42a5802f008a 0x1b041cc833f0a0a) (w 0x23bc29983c9114e 0x9424d84990016 0x1142a58309005e 0xe6419f85050796))))) (q (q (q (q (w 0x1632002c03d0d82 0xe640128005123a 0x152c19f86e10602 0x1852005c6c10a82) (w 0x28941a880b90166 0x94002800b0c16 0x15042a586e10732 0x24742bf86c1067e)) (q (w 0xe642a58541004a 0x2192002c6c1067e 0x55c0ac800100ca 0x19ec03280408017) (w 0x289a012c2b910c2 0x24ec03a402f87f2 0x26a424286b0807b 0x2262022c6350b2e))) (q (q (w 0xe2039c3f9144e 0x18c4fb4075800a 0x34e236803880ef 0x242206cc4290c39) (w 0xf9a0a0c003015e 0x11220a5c899053e 0x11c42ca4245860a 0x71441a42478c1a)) (q (w 0x121c109848c838b 0x6042bc817e8427 0x112c16e83ea8523 0x7cc42a42978306) (w 0xac623c82e6853f 0xe2165c42d0071 0x10c434042cf8862 0xc26014858285ab)))) (q (q (q (w 0x1674185c4b309b5 0xd3e2178038867f 0x167a1b9c4df0e39 0x6b21bcc5b503e6) (w 0x6020d6c10f021a 0x23f440e8443007e 0x11e03080b3008e 0x1b4430803b1385)) (q (w 0x1a6400582ac8733 0x7fc37c80010732 0xab608c811500da 0x24a153c2a70621) (w 0xaac204431188ce 0x29f424481150733 0x14744d0853c87c7 0x121e29280388837))) (q (q (w 0x239225ac357075d 0x11a40494515832a 0xca299c0390a3f 0x8ec2fa4033858a) (w 0x15060028039058b 0x152e17383c50e7d 0x153e2e48a1d0495 0x66627b81990c3d)) (q (w 0x19ba2afc3490e2d 0x27aa2b4c73b0416 0x117c01c456b833e 0x118623084d88af3) (w 0x13bc30e804f0e61 0xbc2f444d98b52 0x3cc2f985a88b1b 0x16dc41882eb093e)))))) (q (q (q (q (q (w 0x8e42fa80e50a52 0x206c2db45f38052 0x151c1c988088c03 0x272c01482b90c27) (w 0x2a0c1de461580da 0x33438080ab0c2f 0x16a417980eb0c5f 0x16c424f861501e6)) (q (w 0x17d40ce84e5033e 0x184a30ac0290472 0x60401f81830052 0x112a309c06d0c2a) (w 0xb9c2d88631939e 0x139431782eb05e6 0x3cc2d480ef01d6 0x17cc30a81830c26))) (q (q (w 0x74424f802900da 0x15944f382390bea 0x11ea2b2c0290482 0xb1424f81b90052) (w 0x159401489050b06 0x11ee2b28308858b 0x262c33586cb0e01 0x16c22b2c4a700da)) (q (w 0xc0427285af06de 0x1dc2fa802905d6 0x3cc162847b0aca 0x159601485b686df) (w 0x15922f9c83f0919 0xcac33f436f86de 0x19aa195c489098a 0x1596036898b0572)))) (q (q (q (w 0x1294309c6a90a91 0x16a407d8a830aca 0xa404a80b3013e 0x15961b782c508f6) (w 0x26a437c80010069 0x40201ac70103fa 0xd63808035018e 0x16ac01a893f1075)) (q (w 0x159403687010052 0xd61b782c508f6 0x7f61f089a90559 0x262c156832b045d) (w 0x1be4000873b00da 0x50a195c0a5040a 0x19ec28881cd0cb6 0xcac38e812f007e))) (q (q (w 0x1b940fe80b3013e 0x294102873b0df2 0x127c1b780350e6e 0xd6162806d08f6) (w 0x4bc33d807d0305 0x2cc335879d0e3a 0x736036898b015e 0x7f623a807d10c1)) (q (w 0x6121b7c8270fad 0x1b4380810b0016 0x42c1b7828b1316 0xdbe4c5806d0e02) (w 0x6cc37480870fad 0x64c03e894d06de 0x734380806d03fa 0x42c0c141fd9316))))) (q (q (q (q (w 0xd40e6870103fa 0x11ec162898b00da 0x195201ac0290b4a 0xe2085c0a5040a) (w 0x7f618881cd806a 0x4bc32b82c58bf6 0x21b4204436f8bfe 0x70c3f884890556)) (q (w 0x1cec0cb855d0a22 0x1c5404185d3040a 0x8141b78283014a 0x13820cbc10b014a) (w 0x29f2141c773024a 0x95452689130396 0xdbe0528205046a 0x4bc53e80b30655))) (q (q (w 0x50a195c0a5040a 0xa24082867b01e6 0x2ec0c2854b0042 0x41400c8106820b) (w 0x12241f182ab0e4e 0x114404185110386 0x294102832b0e2a 0x42c0cb836f033a)) (q (w 0x98413182e8820b 0xba415f82e6820f 0x12241f2854a8217 0x50e0528205118a) (w 0xe428f80f30c0d 0x9ec19288b70e82 0x23141ff83e50216 0x26c0dc873b045e)))) (q (q (q (w 0x65e0528205020e 0x65c07786790285 0x22240a3888e832f 0x7840528205032e) (w 0x29453d8142828f 0x147c1b186068287 0x231424483e50cfe 0x65e08382050e76)) (q (w 0x147c17f870f0c0d 0x3fc01c819708b6 0x41c05282050e76 0x187a0cbc1b9084e) (w 0x4dc0a1819701fe 0x26c0dc8147022a 0x114207fc0dd003e 0x29410284c9035e))) (q (q (w 0x81452680ff01de 0x5ba07fc0ff014a 0x7a409086510372 0x16a4052820501fe) (w 0x6e4079861f084e 0x17da07fc0ef0136 0x26c07f81b901e6 0xeda07fc035020a)) (q (w 0x3fe07f810581e6 0x50406e855f05cd 0x50648784c90886 0x122420188c5047e) (w 0x1c540f480830d36 0x81422880ff040a 0x51e07982328287 0x50422741438286))))))) (q (q (q (q (q (q (w 0x8fc46284890806 0x1c540f480830d36 0x3fc0a180a5040a 0x8fc22187988107) (w 0x7840db81c307c2 0xc9c1c04141840a 0x2ec07980dd0166 0x3f453c823f08b6)) (q (w 0x2ee102814103ce 0x6fc0e5823f1111 0x2ee10280bb0992 0x222400f81610d7d) (w 0x5842ba40fd83ce 0x11cc26480fd149e 0x47a07ec2050e76 0x81439d80fd0346))) (q (q (w 0x51c05240bb8176 0x3fc04180bb01fb 0x4dc53f889e8107 0x4de11980a48177) (w 0x20c28680f9080a 0xe940dc408381fe 0x26c04180f30bee 0x221c1624083806a)) (q (w 0x29410282350bf6 0x3fc041819f074a 0x1cf43f7414181e6 0x4bc36a840b0716) (w 0x814274872908ba 0x27ac0fd82010ee6 0x8140528233033e 0x1c1c15681c4814b)))) (q (q (q (w 0x4dc0cf80a5046a 0x1dcc0ae86f0826f 0x29438389eb026e 0x44c1414137833e) (w 0x67c4f58137022a 0x14342c081c6826f 0xc0407c844902ce 0x2943838235026e)) (q (w 0x20c0cf89eb0282 0xf94451408381fe 0x3e600281cc814b 0xcf207fc3d51089) (w 0x62c4b4413786ae 0x1e616880788283 0x12084c46b0211 0x9cc368414381e6))) (q (q (w 0x446001811082df 0xc3a0cbc00d08e9 0x90416a41af82aa 0x7ee21284f8837f) (w 0xd2100c93d12f5 0xa4398422f9306 0x90622f878e847f 0x1a7a139c4bf0745)) (q (w 0x111442c423b8476 0xab61eb89188557 0x52a15fc7d90069 0x11b41a7414b944e) (w 0xb5625b847e858b 0x153a187c4b909b5 0xf5c42e432b800a 0x876014821c867b))))) (q (q (q (q (w 0x92a1a7c029070d 0x8ea125c243000a 0x12dc230423b884e 0x46608c84dc86df) (w 0x8021c3c0ad0929 0x137c144800114ea 0x1c42100c9c11376 0x7921d1c1870d2a)) (q (w 0x11cc0f78a4f023e 0x2921d2c0fd040a 0xa4c4b040a58546 0x13bc32883aa8547) (w 0x181c23682948757 0x1da21dbc3550b52 0x45607e8205022a 0x29fc0f089b5076d))) (q (q (w 0x81443481151112 0x187c041843301fa 0x15cc0dc861b0c4a 0x814355810501e6) (w 0x15cc0dc85db01fa 0x1aaa08ac0f3020a 0x6e42ed80fd040a 0xede07981050ae6)) (q (w 0xd54303851f0529 0x78452e85a9014a 0x189430f80830866 0x3cc08285730372) (w 0x78607e82050faa 0x154c0f080a903cd 0x6e408a83b70266 0x41407e82050ae6)))) (q (q (q (w 0xa8c4c9411581e6 0x4bc41789a90e4e 0x12220f0c0fd040a 0x8b40e185110732) (w 0x4540f0820514fa 0xcf20e1c0fd0e2a 0x4c135841906ae 0x514081855309a2)) (q (w 0x72c22d8255033a 0x78410288690ed2 0x70c09680fd01e6 0x26d44344115822a) (w 0x2cc0f381e9134a 0x3f4102808305a2 0x291a0a2c1150002 0x29220e1c3bd05ea))) (q (q (w 0xa40e189dd08aa 0x41427b80eb0c2e 0x51404182d109da 0x181c01480d283c3) (w 0x4140f085a90c36 0x20c16884ed01e6 0x34e07780e5028a 0x1894077865104a1)) (q (w 0xb442b981b90c3e 0x51607981050106 0x157428887f110d9 0x1c540f48145046a) (w 0x11cc0f7808305a2 0x2400680fd040a 0xeaa08ac0d3022a 0x187c04184330242)))))) (q (q (q (q (q (w 0x15cc0dc85a90052 0x4140698115025e 0x13f2069c0ef01e6 0x190a08ac04f01de) (w 0x20c2db8115047e 0x6e625981b8828b 0xa404180ef09b1 0x4840a281b90b52)) (q (w 0x95408a83a2828b 0x8140418435149a 0x34c0dc86430b6e 0x95208ac14501fa) (w 0x16a41028a4d0ae2 0x3f407784ef009e 0x18740418115028a 0x1f541ca404f822a))) (q (q (w 0x1dac22441158206 0x2cc1c08275102a 0x72c0f38403118a 0x1f7446e87cb038a) (w 0x7bc04182d10302 0x3ac077870708e6 0x12f40cf80e50f6e 0x34c07e8205009e)) (q (w 0x9b41638114828b 0x1124445898d061a 0x7a43e583a502ce 0x37406d806103ce) (w 0x3943db81450526 0x12f40cf870701de 0x81404182d1009e 0x13e07980fd01a6)))) (q (q (q (w 0x20e28381f90b69 0x34e4a5814d12c9 0x160a07ec3770c75 0x8ac2db411586f2) (w 0x14520a2c7210a52 0xbb42b7414d8336 0x1b120b3c43f0876 0x1d20dcc0cf019a)) (q (w 0x204440e40758bea 0x1c0403680b10156 0x28920e2c5f50136 0xd6428485cd0172) (w 0x16fc1de835706b6 0x1e1c21085c9038a 0xbac002870100ea 0x172a0e2c5f50136))) (q (q (w 0x1e1c1b341cb8ede 0x4b409885850b8a 0x1b42fa800512c2 0x79e036896083c3) (w 0x1c0404a85f50395 0x1b8c0f381210b3e 0x1b143a687430b0a 0x6e603681e10372)) (q (w 0x1a642c241cb819e 0x1d2084c1090e0a 0x170418085c90842 0x1dc2e38109038a) (w 0x1b40b681cb0372 0x42624d884880eb 0x4f619486590279 0x3ee07d804f0599))))) (q (q (q (q (w 0x6e62e482ed0b79 0xb520e2c3290771 0x24cc41941cb87e6 0x15fa0f0c2810f92) (w 0x4f448d41e78a62 0x10bc287413d87f2 0x16c421085ae83df 0x8ae16881cc840b)) (q (w 0x8b649782c90055 0x16b211fc29d087d 0xe2128c5af0792 0x9cc31d426b8582) (w 0xd642eb426d8a6e 0xa4e033881684e7 0xa56284835f0959 0x1c1214ec2ef0779))) (q (q (w 0x10842e342a3809e 0x13c16880f8858f 0xb4401a82ca81f3 0xb2602785c7000a) (w 0xd416484a70135 0xa8c02786c505a2 0xb261ac83388547 0x1ae035800112f1)) (q (w 0xb5610580a303d1 0xaa4245833104f5 0x42c2b4837d017e 0x82c05180070176) (w 0x4a4099801b00d6 0x5616a80150046 0x6e2d68a010c75 0x16a430f8a010c49)))) (q (q (q (w 0x2ee1b486468147 0x130401c851f01f5 0xd40278005051a 0xa6205fc0bb05a2) (w 0x14c43f786830742 0x1c05d80bf0602 0x1ce407c40bb851a 0x4a600c878c817f)) (q (w 0x23b407d851f01f1 0xd4035809b051a 0xacc488413385a2 0x1114099864710f6) (w 0xef430c4133800e 0x1c32383571222 0xbac05d804f000a 0x145a14cc13305ee))) (q (q (w 0xaa607d835b059e 0x1ce415482cf0c35 0x13c00282d1006a 0x186c23682ce85ab) (w 0xb541de82d1006a 0x3ec03580150136 0xd409982eb0532 0xa34027800505a2)) (q (w 0x5452541338176 0xa341ab864701f6 0x13c00283bd0176 0xc4414681330ce2) (w 0x4cc0b6865f01f2 0xbfc3d04015851a 0x8ac18886271222 0x191c05a828b1362))))))))) (q (q (q (q (q (q (q (q (w 0x197c0278005000e 0x164146813302da 0x5b432f80bf002a 0x7f200ac28d0266) (w 0x197c027800505a2 0x2ec00a828d0c36 0xd4035809b0266 0x12cc321401585a2)) (q (w 0x44b1808080b3 0xa440ae81590f22 0x2d6383819f06ba 0x103205dc0a71351) (w 0x14e205fc3e9029e 0x10dc24b40f98842 0x11ac04941338966 0x47c24186d2829f))) (q (q (w 0x26ec22182b0823f 0x9ea0fec28911fa 0x63c27e410b8216 0x12644fe824d0c92) (w 0xefc085422b894a 0xd843f3410b8512 0x1c4460428b825e 0xf2c01a82d10516)) (q (w 0xa6607688a4851b 0x6a2158c093090d 0x64431041a985f2 0x24c17c82ca8323) (w 0x10b40c842cf8a0a 0xb3c04982f90c7e 0x18820c8c57d0c7e 0x1c2a167c4ff0a0a)))) (q (q (q (w 0xac216ac18306fe 0x66c14b42b185f2 0x1e4214bc3fd024e 0x110c322432982ee) (w 0xeb4210812907d6 0x8431f83cb0a4a 0x7e0c88837003e 0x4a617283e51161)) (q (w 0x1b6a0c4c2cf0311 0x10843228297032a 0x6441e5863f0a4a 0xeb409482e6852f) (w 0x19341ce86210602 0x4a60c8806d0a7a 0xbe410f81510f45 0x91210fc1910452))) (q (q (w 0x68418282e513aa 0x8a60c8806d129e 0x192c30883590945 0x188408084530142) (w 0x5aa122c2430a7a 0xeec18084e907f2 0x166412280ed0a3a 0x30438083ad025e)) (q (w 0xb3c0948229043e 0x1b432685b30a7a 0x4220b5c6450322 0x16cc0b58183030e) (w 0x4260c8806d0a7a 0xec4175863105cd 0x3cc0c186210252 0x4242e5804f033e))))) (q (q (q (q (w 0x19140c8806d059e 0xb3c17c80930072 0x5ae210863e8213 0x42608482cf08ad) (w 0xbd210fc2cf0561 0x42410f4229884a 0x257c122c5cb01ca 0xbe404984d68563)) (q (w 0xac43264305859e 0x192c1078a248563 0xed41ab841306b2 0x5941fc814a841f) (w 0xd560de86e88673 0x27fa1acc09f1351 0x273c173436787f2 0x4a425d43778306))) (q (q (w 0x7f42e58611041e 0x19140c2871d033e 0xeb4210806d052e 0x3441e5863f0a4a) (w 0x172a094c1a90322 0x1c740cf85991186 0xeb4210806d0c8a 0x13fc0c8863f0a4a)) (q (w 0x7f628e81870352 0x544094853d01c2 0xae430941298562 0x133c0238611041e) (w 0xeb414b83cb0126 0x25431f84210c8a 0x3042928701003e 0x6a40c885b30252)))) (q (q (q (w 0x2643cf81fc803f 0x1494380801f0012 0x4a406081a90322 0xddc225401f8b66) (w 0x3943cd85ca808f 0xac408480c10d1e 0xeb409785990b66 0x1b40a881830242)) (q (w 0x64417c80930de2 0x149428e801f0352 0x424292401f8352 0x7e0d4801f01c2) (w 0xac1fc82dd07cd 0x166405d851c8213 0x7b40c881f303f2 0x192c1b48a248177))) (q (q (w 0x7c31081ed0176 0x67c00285cb049a 0x61c308819105f2 0x2ec22b86448177) (w 0x1b2424340bb859e 0x20641e284490586 0xbe404985eb0c5a 0x7c31082cf0176)) (q (w 0x1fbc10f40938c22 0x8f400f86210126 0x7c31085eb0c5a 0x24c0b586448127) (w 0x13a40a540938312 0x106a05dc3f90056 0xbe42d980e701da 0x90c002801f0c42)))))) (q (q (q (q (q (w 0x4bc343828a8253 0xccc0c881290b32 0x24e12283cb0126 0x67c32284210311) (w 0x4a631f80930322 0x24c0c388490b65 0x14f409485cb000a 0xc1400f862101ce)) (q (w 0xb5c16e8448803f 0x9ac11a812f017e 0x159c1e585f5000a 0x12bc3f34093809e) (w 0x2fe0278567025e 0x24c23983c30d65 0xf642fa800503a2 0x24e02783cb0b8e))) (q (q (w 0x1c1424289bb017d 0x56408780930e06 0xdc26f823513b6 0x1ac409785bb02f2) (w 0x24e02785670796 0xb5c09787f10a21 0x26ec25885be817f 0x11cc3598421017e)) (q (w 0xf642fa800503a2 0x4bc1e5801f0b8e 0x9aa05fc04f0ace 0x10343818443004a) (w 0x240188909017e 0x24c0c1896102b6 0x170c2fa800506ea 0x159c1e586b1025e)))) (q (q (q (w 0x18438e4031809e 0xfd402785670062 0x16ec20681950efa 0xdcc069812f02fe) (w 0x13c2b380310796 0x16f40fd84e68127 0x2a4362806500a6 0x74404984730d66)) (q (w 0xdcc16b827d07b2 0xc438e804d0796 0x16f2029c04f0ace 0x172427381fb00da) (w 0x6f43be814d0326 0x13402989a90dd2 0xc438e817f01a6 0x170c1e582d704fa))) (q (q (w 0xc60278567025e 0x7a029c42d0a81 0x117c00f40938af2 0x28bc4e48790817f) (w 0x782069c04f033e 0x108428c412984e2 0x5ae0f7851682b7 0x5e628984b30a41)) (q (w 0x16602c81430c39 0x54c2d484b314c9 0x12cc2b0405980b2 0x3cc02c4153935a) (w 0x12cc31d4059800a 0x12cc2ce417f8c36 0x626002804f0b1e 0xd420c8c3cb06d5))))) (q (q (q (q (w 0x12cc2db4193936a 0x22b400f41a98b52 0x6a4111818900b2 0x6460278190837b) (w 0x5b40c881bf02fd 0x8cc1068255030e 0x62402c8005037a 0x7b43e881a880b3)) (q (w 0x54c0bf81a304aa 0x13c1e5840506d6 0x14119818902da 0x50c00f8059037a) (w 0x5fe18082e480b3 0x98413186d50ba5 0x1402c81048347 0x844106815280b3))) (q (q (w 0x51c0024153800a 0x6f60758004828f 0x26c0dfc19f0209 0x786002849f00b2) (w 0xc32082c1050009 0x51c116802b073e 0x7bc1ae829083df 0x4140a180ef0de2)) (q (w 0x16404d804f03c2 0x7860a38005093e 0x7c0f7c8ad0351 0x6240f081510446) (w 0x12643f641fb8286 0x6d40f681bd02f2 0x7ec38381890352 0x127c02c809b000a)))) (q (q (q (w 0x265a0bcc1050286 0x4841a98183003a 0xb343f281d5012a 0x13c24c81b502f2) (w 0x222c22481ed0312 0x3fc0a181a9125e 0x67c0f08725041a 0x26c08281fb0e0e)) (q (w 0x51c002849f00b2 0x26fc383401d803e 0x26c002815d02be 0x7840a3849f00b2) (w 0x88c0f7401d803a 0x50c0a9818904aa 0x5440a38005003a 0x6fc082801f03c2))) (q (q (w 0x1424f80590136 0x1a4c00ec039000b 0x16602d80de8073 0x32a082c00504d5) (w 0xb4a065c2b9074e 0x140e64143800a 0x54e002824c828f 0xa820bcc0050779)) (q (w 0x1421e4189800a 0x6f6002843a8353 0xec20dfc0050925 0x1412441cd800a) (w 0x786002849c83ab 0x21220f7c0051185 0x1446c41fb800a 0x83600284aa83fb))))))) (q (q (q (q (q (q (w 0x122107c0050961 0x142634049800a 0x87e00284d28423 0x1d4a119c0051411) (w 0x140134235800a 0x876002821c804f 0x198211ec005069d 0x141624245800a)) (q (w 0x93600282ca8493 0x70a131c0050a65 0x140b341c3800a 0x8fe002823e82cf) (w 0x4ea135c0050551 0x1414e413b800a 0x160028092852f 0x64a049c0a30b81))) (q (q (w 0x1bac0f180a706e2 0x7842d440a38416 0x26a400f861b0b4e 0x1842a980a900da) (w 0xa42d440a780ce 0x7ac04380de8327 0xc4400e41e38152 0x4bc0c9c61b0326)) (q (w 0x36430d429d83c6 0x78e0f1812f01b3 0xa72150c4670039 0xc4430d41e383c6) (w 0x2444396822a853b 0x11a43038351090a 0xa74374801f0116 0x17040f680a90022)))) (q (q (q (w 0x7fc00785a9009e 0x16c05386190412 0xe0c0a1408b83c6 0x78c03685a90116) (w 0x29e03681f48117 0x1d620f1c2390be9 0x11ac00e422b8226 0x3f607e801c8473)) (q (w 0x7214eca310039 0x15b42a242a98856 0xb0e2bd801c8563 0x53c2bd80750209) (w 0x41606286fa80eb 0x124437e86fb0205 0x1a7401f86f0858b 0x16ba165c06d103a))) (q (q (w 0x1bea167c5a50856 0x54c0c381970fb6 0xb4e090846b03c6 0xb4c040818702a5) (w 0xfdc00e42d383c6 0x90c33182c285f3 0x2840f8851b084a 0xb4c0f8850f0df6)) (q (w 0xb0e37d80a10486 0x254050876f0a0d 0x4844db846b03c6 0x18416983e903e2) (w 0xec16143058486 0x76c09081851376 0x18418281b507f2 0x7c401e85010a0e))))) (q (q (q (q (w 0x2840558095051e 0x11ac05986890486 0xb4c3f2854683b7 0x2ac04a828f03b6) (w 0x67c0e341db8486 0x15ec07280b50f6e 0x1e42121c0710cc6 0x13c0cf808112c6)) (q (w 0x90c00e42c38002 0xec1ca8275063a 0x107c3b5841d0012 0x90e0af815902ae) (w 0x89c208844d0435 0x13c2e285ad0c76 0x23dc12184671462 0x86e20a81510d0a))) (q (q (w 0x1dac1ca82750639 0xec004815f083e 0x28ec0a185ae8487 0x10e210dc6850436) (w 0xd2407f84410a22 0xb5c1ba81831212 0x241e5812f0d62 0x3fe0af8157006e)) (q (w 0x67c1b382410c81 0x171a169c1b50c86 0x16540da82d3111a 0x90c1ca80ff0626) (w 0x107c20e86430076 0x5440ac81570b5e 0x54610d88f702be 0xb4e369817706cd)))) (q (q (q (w 0x50a182c32907d1 0x902194c5b7080e 0x10ac1fd858b036a 0xb3c00e424185f2) (w 0x1f1a120c3f70482 0x1c1c29485a90446 0x15ec2da80e501e6 0xca4120802900e2)) (q (w 0x3fc18982d307ee 0x107c20e8243072a 0x54410d83cb11ee 0x3fe0af81570076) (w 0x546254842d0135 0x3fe0af80ff02b1 0x7a0abc14f0039 0x19ec0ac40ff81fe))) (q (q (w 0x3fc0af876b05ee 0x16bc10685ac81ff 0x57c07f841c841b 0x57e1d785a881ff) (w 0x7210dc3af0b15 0x1d0400e422385be 0x6fe20a81be8483 0x90e2c183f70285)) (q (w 0xbe217bc2df05f1 0xca618482df06d2 0x163c2938357067d 0x3b401e43298652) (w 0x83c166433f81e6 0xca616f83090652 0x98a1a7c2630599 0x721b9c2cd05be)))))) (q (q (q (q (q (w 0x39c19443778612 0xbde18482f686f3 0xdda1bec2d1028d 0x10a42ca43779462) (w 0x164c184829d0733 0xe8e1c1801c853b 0x721d2c0c10ead 0x5544fa43ab91da)) (q (w 0x54e0a985cc875b 0x164c36480f50701 0xb7c50082a10b0a 0x16742b1827504de) (w 0xacc194858306f2 0xb7c1b582f881eb 0x5e21d8c3cb0b2e 0x244416643b785d6))) (q (q (w 0x16442c4846907ee 0xee618482df003a 0xbac1dc80f50435 0xec451840f582f2) (w 0x163c1ab80f50446 0x8b207ac78106f2 0xbbc2cb84e30342 0xdca0d0c58b05da)) (q (w 0x21e40d0421b8612 0x3d410d817905d6 0xde42c783570772 0xc2416f801d1462) (w 0x10942cb40f585ee 0x86e1e5814a8343 0x14e42e386c70c81 0xac0cc42238c86)))) (q (q (q (w 0x72408f42ed85d6 0x66c0ca8a25113a 0x1cc29a891c85ef 0x51441185ce80e7) (w 0xdce0cf802a8613 0x16aa1bcc4210c51 0x87c04d43b18052 0xeee1d8801c8773)) (q (w 0x27aa1dec6b10c4d 0x18aa1dfc675030e 0xefc3be437986f2 0x47408d81170ac2) (w 0xef42c843bf8b56 0xeea1dec46b08ce 0xef21ddc3bf06f2 0xeec00f83d307a2))) (q (q (w 0xeec500809a8777 0x45c3be85ab0ac2 0x18ac1d8811b023a 0x82c35a43b1877e) (w 0x13c0a785908777 0x10c44e843bd8762 0xf4408e809b120e 0x13c1e9811b022e)) (q (w 0x15ac1d843bf8762 0x46c3b083bf06f2 0xec40278117023a 0xec40278761003a) (w 0xef408e811b022e 0x46e1a182e8822f 0x45c09482b51099 0x4a61d5809a823b))))) (q (q (q (q (w 0x51618481450b3d 0xb8a15ac24d09e9 0xc54143827984f2 0xa6a171c11704ca) (w 0x1bb214dc11704ca 0x21414d806d01da 0x270419b80388537 0x2141688035016e)) (q (w 0xd3a01cc3cb0e82 0x3b43a080390162 0xc84192830105f6 0xd414d8265050e) (w 0x2da01cc11705a2 0xb8a14dc08501da 0xb8e1a3834b01ba 0x84475813704f1))) (q (q (w 0xb3414d81b300d2 0xe4189809505c6 0xe61c483c68043 0x21401c83210639) (w 0x98a01cc0210166 0x1a63a082d1006a 0x1a209bc0b301f5 0x4bc00540698602)) (q (w 0x1f5a005c183075a 0x6c20d9c2650f3a 0x5540c181c18382 0x1f5c0d9871d025e) (w 0xc0406e813700d2 0x2bc05980390606 0x2141328021009e 0x1b400586f08043)))) (q (q (q (w 0x9d42ee85548017 0x1f5c005831d04e2 0x84042826500da 0x173a005c0b3015e) (w 0xe629585c108aa 0x7c23481c30125 0x2c04d81370e82 0x2cc17582d1006a)) (q (w 0x1a604f804f0042 0x5e2049c9ab0675 0x2141c2855306b6 0x6ce09b80af0042) (w 0xca0e1c06900ed 0xb9400b807f01c6 0xbcc009805d05ce 0x43426881ad0366))) (q (q (w 0x1a40e18553021e 0x8404282650016 0x2e057809f009e 0xcea00bc1ed03c9) (w 0xd6c189809504fa 0x4a019c385026e 0x26c0198863048a 0x5c16880350d3a)) (q (w 0x2cc15182651326 0xedc04280af117a 0x4e09b838506b6 0x227428b846d04d5) (w 0xc8419287b306b6 0xd417587c902f2 0x1dc08b826505a2 0xce44e8092802f)))))))) (q (q (q (q (q (q (w 0x1eca034c2b905d1 0x1a438b8179113a 0xc84192855505d6 0x5c04d831d04e2) (w 0x27c01082d1006a 0x18c0058137015e 0x4e04280b30026 0x1f2419083250065)) (q (w 0x99404a82e50f06 0x1b3400581370626 0x2bc009809f05a2 0x45c04280b30042) (w 0x4c15c85528017 0x2c01080af010a 0x1b342a9806904fa 0x21416880af0026))) (q (q (w 0x7bc290400b8042 0xba400c81348027 0xc4c04a83430016 0x5e00582cd0796) (w 0xb3400b806d0235 0x2c1c68313012a 0xd2c2a489c0802f 0x2c00b80198162)) (q (w 0x256200bc3cb071a 0x1b4174865b0696 0xb4401a80170252 0x641664017871a) (w 0xf2c00b84691462 0x2e1c6800b003e 0x45c1a483651425 0x6608b827a802f)))) (q (q (q (w 0xa1a010c1170d59 0x45c40c4033822e 0x1fe08b86e080d3 0x3a042c11711a1) (w 0x45c488400f822e 0x2c608b86588127 0x17e2086c117074d 0x45c4ba410f822e)) (q (w 0x4a608b81f48237 0x25aa09ac1170f91 0x45c46e4137822e 0x6ce08b86b6835b) (w 0xbfa0e1c11710a1 0x45c14141e5822e 0x80608b820083eb 0x17ca0f3c11703cd))) (q (q (w 0x45c0a64245822e 0x4f608b813c829b 0x260208fc117023d 0x45c0654265822e) (w 0x29e08b80a68197 0x50a08bc11705ed 0x53c0cf826b8e8e 0x9c62d4804f0b1e)) (q (w 0x13c2c7814f04d5 0x9e60a7814284d7 0x1bc213dc04f0b1e 0x10a41c1861b06ce) (w 0x13c30e821504f6 0x24b405b421584d6 0x271400481970df6 0x1b4378818302b2))))) (q (q (q (q (w 0xa407582150746 0x9ac027858f029e 0xe8a10ac2710b52 0x163c0a780290de2) (w 0x9c4135827b809e 0xd9c09c427d8b52 0x762141c04f06ba 0x1a3c09082830ef2)) (q (w 0x40cb8081006e 0x53c014827d02b2 0x16a4135804f0b1e 0x57413d403784e2) (w 0x9ac10a8255006e 0x16a201bc5a904e2 0x1084027858f04f2 0x76630e80370c3e))) (q (q (w 0x13120e3c22b038d 0x97c4204215868a 0x25fa135c5f104ba 0x97c12d84bd02a2) (w 0xb242ec42718b42 0x11c14183010bda 0x96403686f10306 0x53c0e8819f04ba)) (q (w 0x22dc0058a7284b3 0x29c05582ca84bb 0x1ccc12c85d504f3 0xaa42e84259833e) (w 0xa40a7827104b2 0x10ac0ab42598b42 0x174412c81e302af 0x21cc049825c84f7)))) (q (q (q (w 0x11c42f685d504fb 0x1ef2143c25708ca 0x254380882d0262 0x9ec138806d04ae) (w 0x95e13d828709aa 0x61c05081ef0a15 0x17540878279014e 0x9642dc827104ae)) (q (w 0x55a053c5e304f6 0x51c2f185a10052 0x177c2f1842908de 0x9c42f140a7814e) (w 0x55e01485a0828f 0x179c00e84210bc5 0x29e0a78157014e 0x60a0abc40f0bcd))) (q (q (w 0x117c13541ef8336 0x55a12bc01f0bda 0x96c2f183cb0da6 0x161c0a3812f04be) (w 0x29e12b85f1014e 0x177c2d082110bc5 0x7ba053c01f014e 0x8244474127824e)) (q (w 0x1d7c2d441478802 0x170427786250c3e 0x7be05686f682af 0x2400180e30dbd) (w 0x902001c0a90186 0xd8c085421182da 0x16c2085c3d904ba 0xbbc22a42578052)))))) (q (q (q (q (q (w 0x3bc07284e50a52 0xa42db80f30b52 0x229415f4259806a 0x97e04a834084b7) (w 0xdfc02c812d1141 0x78c014858300b6 0x16612c85f50d2e 0x25402c822f09c9)) (q (w 0x9fc25285a90682 0x16601a80290b5a 0x16e2db81451261 0x160c06f87e11141) (w 0x17d434b802903c6 0x9fc252825f04b2 0x8be01480350b5a 0x9fc25484a50eed))) (q (q (w 0xe52135c03504bf 0x23c0e18307101e 0x18240ff814d02de 0x94413581e903d6) (w 0x16b42d181e30b06 0x9642fa86970052 0x9bc1838276811f 0x18241ca414d8576)) (q (w 0xa41cb805a82df 0x211c0e3405b84b2 0xe540b787d502f6 0x160c01a82d1029a) (w 0xa4030854703c6 0x9642fa869700ce 0x37404785b500b6 0x39c076822f01b6)))) (q (q (q (w 0x72a02cc02900b2 0x129401485b50106 0x180202dc2590bea 0x95c01a82f1031e) (w 0xa412c85f50b5e 0xa402c80f109ca 0xd402c825702be 0x33c16240838052)) (q (w 0x1d2c0db81e90562 0x2cc10c80710fc2 0xa42c1803505a2 0x9642fa869703c6) (w 0xa414c8202811f 0xab413a87c081b7 0x18241ee83f10dea 0x12a4252825104d6))) (q (q (w 0xd42d6827f05a2 0x1f8445086fb06ae 0x23c07d808301b6 0x78c2c185f50d2e) (w 0x3ea06ec2590052 0x1bfa01ac03504be 0xd4288872b035e 0x2a0c2d4825101e2)) (q (w 0x2a4057809f0a8e 0x16b42fa869701ba 0x3ec04180db06ae 0x78c0148583011e) (w 0x160c146801f04b2 0x17d434b81e30052 0xa342c1403584b2 0x9642fa869703c6))))) (q (q (q (q (w 0x8241c740838052 0x78c2c18035011f 0xa412c85f50d2e 0x2cc12d80fa8153) (w 0x4940f48095013e 0x1a5c0f18583006a 0x16b401482590bea 0x16c12b409f8052)) (q (w 0x81c45285ad00b2 0xd412c81e30b06 0x27c03880fb0052 0xa604180a9003e) (w 0xa400e40358492 0x1bd202cc685003b 0x75a02dc02b102a 0x1a415340718052))) (q (q (w 0xba4170834d00aa 0x1a60b686dc80ab 0x7a041c4c10039 0xc2c29d409f94de) (w 0xd5c022861f0006 0xf2c324885f10a6 0x183c059831b095e 0x11ac2348a6d0b2e)) (q (w 0x11604f83d9003e 0x7204fc02904c5 0x1e602285ff00f2 0x18f2054c0290481) (w 0x26c2d880450092 0x1d6c4b0409b8052 0x24380806d012a 0x6d404d80cd008a)))) (q (q (w 0x116014801f0b62 0x165c066874d0135 0x285400e4045808a 0x36e191801c8137) (w 0xa7a022c04500f1 0xa40b940798052 0x496014817081bb 0x92a0a6c02902e9)) (w 0xa40ea415f8052 0x5c6014885482df 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,927842140230492307),(2,8121073726),(5,14161666199),(7,98967590600851),(9,684615317443764272),(10,136903090692231),(11,8006855315719552426126),(12,116561924391106),(13,1035890043547820079),(14,966766),(15,114),(16,8892366588004559020166),(18,936862533691736203),(19,1117024664419754081),(20,63),(21,1121528813870252208),(23,136905372786883),(24,127005874454574),(25,1013426478418354370),(26,6912925775),(27,132506185113696),(28,1008911880116895808),(30,1116998272919207993),(34,16107331696),(35,72845455409661261185933454),(36,64878367170607),(37,40047192331988312521137636160897663115),(39,1581239),(41,105561035989039),(42,4868310682569537015925482305634443),(43,968374534997680271),(44,15436726390),(45,5050916748534422431190990506557584),(52,8486326530504804843567),(53,113811735830663),(55,5050916748232006472816148891484312),(56,531455546046693398),(57,9187564043226314358990),(58,864791195757838391),(59,13960339595),(60,66524816048183),(61,72543260780689007853240461),(63,1085491219483205826),(64,96768768655499),(65,16108011638),(66,1121528813870358736),(69,9187487455640946892896),(71,136901480013993),(72,4462655056206179551408873255616652),(73,1121515618656944322),(77,131955220725807),(79,901207),(81,136903627563161),(82,131957033328807),(83,67),(84,16107552886),(88,121510599205058),(90,75264524637588223646154927),(93,75264524642109967967109296),(95,991351),(101,7748564866045060554891),(105,9150670555626436157592),(106,8855301943827094438029),(107,8855378513267701153960),(108,126458870489184),(109,16107815030),(110,495422350444249102),(122,119309226369078),(124,85769491177500),(125,1753174),(126,1035927978175742014),(127,1941675),(129,873790146729820294),(130,96217804750987),(131,13893132430),(132,75264524642109966758838415),(133,75264155635160452699799694),(134,121509458231453),(135,118211392954503),(136,1035946125621125267),(138,1116998272918437945),(139,9187564043225642967215),(140,1121528813870055597),(141,977396581753471115),(142,72845713686610036628406411),(143,9187564043223227007144),(145,118761685377159),(146,495422350444281870),(147,1085494515534733454),(148,1040449725315334286),(153,37783101327070711194812465),(154,1085484072456282306),(155,8892375602350840627376),(156,1035927981128999046),(157,64878769848367),(158,9187564043225978699970),(159,1040455772629557383),(160,1080899647985541163),(161,7919747131),(162,12886179901),(163,1121523313090658473),(165,8560329705974331482318),(166,495421800352890894),(167,974903),(168,11677851755),(169,9150449817663251611696),(171,1080987068757311584),(172,11544125578),(173,83570467921944),(175,4362567728),(176,1121528813870096557),(178,1121528813870252205),(179,72543149744403356830146608),(180,4464503913093844484121),(181,1035941174194331672),(183,4362567736),(184,66524816048184),(188,6510280784),(190,9187523502031762817175),(191,1085491219147604110),(196,6510313560),(198,4612194984014454841361),(200,1121528813870129326),(201,126458870480992),(203,96768768565387),(204,1080987069696835665),(208,1080963973576777782),(209,132506252238926),(211,132506654875817),(212,508967238280806448),(214,98967590625448),(217,1121520016837697739),(220,8855365002463449587776),(221,12215279762),(222,508967238281003056),(223,130300517449788),(224,72542633550858105283510416),(225,123709890822338),(226,9187559539076595622088),(230,6510313552),(233,1044962121035858055),(236,15033966688),(237,571996610391542078202509271095),(240,63229301415995),(242,954878033860771985),(243,616566985831266856493194477762),(247,1040449725315604627),(250,824257699667894444),(253,35738087718941),(254,508963937866612783),(256,69823804979456633566838958),(257,1117015867252219962),(258,16107036730),(262,126451555221562),(263,63229301284926),(264,131949314687023),(265,75264192533143952200892568),(266,1035947225468428422),(269,1044962121505972430),(270,6752183906659956383770),(271,517972786858672175),(272,32438948806682),(273,9150449837458018091100),(276,4612217505312334798910),(277,132503567728809),(278,1121528813870227632),(280,12886450332),(281,35738154827823),(282,544992736429408312),(283,968374537212289166),(284,63229301080119),(285,508942495175229478),(286,69822218379288215059660859),(287,4169459605551006162992),(289,136351656558646),(290,9187523507529656582328),(291,117659958960234),(294,64878367195183),(295,126454307086364),(297,1080969473349263407),(302,127008090284239),(306,8302025743848804311234),(308,307039356319737415769300418588),(310,8486204897577516146735),(313,114907086069847),(316,8523364149784963571846),(318,9187564043225576104130),(321,75264524470945690712072326),(325,8523413693231168676015),(327,1040455773166362759),(328,8486322025807343861928),(329,127005405601927),(330,7084234337974791831616),(331,53332220174353),(334,126456051949622),(336,63229301415998),(338,74962256293718159898493070),(341,132506722214096),(342,136904768725208),(343,571996609764109536384212213782),(346,648583221688524816),(347,8892393607397661745211),(352,113262583472192),(353,8892366577556916633739),(354,7932888173449453944978),(355,105560700477504),(358,14362787926),(359,13825335354),(361,9187564043226314039467),(362,72846045561347634380341390),(363,1040455772025577647),(365,1035941176878686272),(367,119309226336310),(374,75264155675692297979297873),(378,563014831990120510),(380,136351656558654),(382,72846267097939447437975686),(386,72846340961487379489980587),(389,68725987016733),(391,563016480385073181),(392,974951),(401,16107815023),(403,132505044328590),(404,977381185167450166),(405,8855301932278463578160),(410,126456051982442),(411,9187577558973267247304),(412,75264524642109967228846253),(414,9187559539076260069576),(415,136354542829625),(426,8523229028602338467990),(428,1040432681274695833),(430,136905372336297),(432,15503646855),(435,1121528813869990059),(437,9187564043226314096814),(439,66528037625918),(441,9187564043225106227375),(442,127008761110697),(443,1035927977571762230),(446,13892501614),(449,123159127646304),(451,8486470661088258408595),(456,819734304602464310),(460,100063008055350),(461,1121523315976560841),(463,16711819465),(466,698121168188039223),(470,932341891634405515),(471,62128917250127),(473,72543814313632103021019278),(476,783689564262424638),(477,1121523864993980569),(480,67706930236359245284180118),(485,227),(495,355820107844632593),(496,1121523862846480534),(502,1121528813870399686),(507,16644489335),(509,136353267253359),(514,136905372475561),(515,13825441903),(516,1080992019110232232),(517,1117020816129196200),(523,62569364289242712597422128),(524,62128917250065),(540,74962256293718160435437736),(553,616566985867709923647262564411),(554,68725986951197),(571,64878769872943),(572,100067437764751),(574,4464643554371925901368),(576,15436054639),(599,118761685704851),(602,119304595710031),(606,1425454),(608,16108011631),(609,8486326528305781686415),(613,1035908187906162790),(614,562985691509022737),(616,1080944184179867760),(630,131956832059503),(632,968375087236817043),(641,972895731307700371),(657,80273610948714),(662,544971292731129894),(664,9187564042676491460815),(666,75264524642109967430238414),(673,13087727702),(675,80273610948666),(678,927821796849270862),(680,963870386017198219),(683,1085494518152093871),(684,16644751479),(685,896281202939060246),(694,968374534997622918),(699,9187564043226247192749),(710,136904701403248),(723,1035951073422860384),(747,114907086069848),(772,116010759012502),(773,1121528813870317779),(809,824243403734728790),(813,113813011112078),(815,131956831797359),(818,932357836364963985),(821,7158160955548516860042),(826,68723839295536),(829,114363102224523),(833,1035951623716331725),(834,15436726383),(838,131956831281259),(840,1117006520397512823),(841,136354878374007),(844,118209782169742),(846,932341339932147846),(848,132506722082992),(850,118211527385238),(856,1044962122311065775),(860,819733752497750062),(865,80273610948732),(866,864771402066083904),(873,1121528813870399654),(888,113811266068650),(890,136904768684244),(891,1040449725315334291),(894,14430003350),(896,113811198787734),(897,136352327721024),(898,117660630048832),(908,75264524556531677361733805),(909,16443400372),(910,1040432130981970062),(913,1035913683047817277),(922,9150125554641991589935),(924,15436791927),(928,16107552879),(930,123152752181295),(932,1080987070167130256),(942,7084382987553988771984),(943,563012080190840849),(957,1116998267818156087),(961,8486466158039661658246),(963,126456723005504),(964,563016481593065532),(968,132506721845420),(982,1116976274834137143),(985,1117015867252736089),(987,1085473625417785500),(988,563012082338488349),(990,106663836344454),(995,4612231017210728382493),(999,96216797241383),(1001,126457662529594),(1002,116010826260627),(1003,7158124910807975280774),(1007,96218677321870),(1010,517946396499173398),(1013,12416573609),(1018,8486452634044761030790),(1021,436884901942657053),(1028,113810661916807),(1034,1008923428546789520),(1038,1040449725315760270),(1046,96218408771726),(1048,114363102478511),(1049,1085485721589465289),(1053,118209782177926),(1054,126457662529583),(1061,100615649910926),(1065,1121520016703504534),(1075,1085494518957400233),(1078,15503769766),(1079,864776896872423488),(1082,13892763787),(1096,132505043869835),(1099,1121523315976364201),(1101,1040455772629491847),(1102,1121530463808970968),(1105,1080992019110232231),(1112,132506722107595),(1114,990911229328965786),(1119,544971293200973849),(1120,1040449723772100783),(1127,8117531279314249793682),(1133,118209782341767),(1142,15435948079),(1148,75264192600716640590872729),(1156,100616455241874),(1157,1116971880478679087),(1158,1121523315238314134),(1163,4612231017210728374301),(1166,136905372664009),(1171,9187564043226314367183),(1172,66498853124626031253307535),(1179,113261912383542),(1181,1116992773347090489),(1184,361522017892742082341798158395),(1185,75264524642109965081100456),(1190,114363102445743),(1194,10268860558),(1195,932356186829086859),(1197,131953610055734),(1198,8486322025257252274310),(1200,96218408665226),(1203,74960559017599351705911430),(1208,15436529783),(1214,41210611666414574447604504961240686730),(1221,13893132463),(1222,8265082710607321956496),(1224,1013423729169260689),(1229,932341341341573255),(1230,15435948090),(1233,118761685573767),(1234,8486470663288824971398),(1236,1040432681274695830),(1244,1008923974476578905),(1245,1040455773166624934),(1251,8486326528305781686406),(1255,128106460790951),(1265,13825335343),(1266,4612231017210392829981),(1272,132502896590993),(1274,932341891634380939),(1278,68723839295544),(1280,563012080190840879),(1282,563016478237351991),(1285,101713214709819),(1290,131955220668463),(1292,7600923328665922953231),(1293,8265136755452319170704),(1298,1121528813870317752),(1304,126456051982451),(1306,136347495292971),(1310,9150512885652569923662),(1311,1116976276981882938),(1314,1116978477548707933),(1320,8322408495),(1324,16644882551),(1328,8117513263266808783002),(1334,1117024656970113136),(1335,1080990362393010288),(1336,126457662595150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400130 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x83a053c0a704d1 0xa40b441738052 0x5d6014821e82d3 0xaba0c7c02906dd) (w 0xa412641af8052 0x71e01482f4836f 0x4ea0e5c0290655 0xa445f413b8052)) (q (w 0x75e014822883ab 0xbe2002c0290009 0xa415041e38052 0x81e014823883d3) (w 0x54a104c0290771 0xa410641538052 0x3f601480fc841b 0x842107c0290569))) (q (q (w 0x11426840298052 0x86602789668423 0x1d210fc4630039 0x13c05a407583a2) (w 0x3ec49385b4816b 0x72114c46908be 0x110c172422f82a2 0x4bc03286b10102)) (q (w 0x16bc114822e8473 0xae400f83cb0472 0xae411c822e8453 0x13c26685c6845f) (w 0x8e425e822f0c86 0x83c11482b90796 0xf2c11c84bd1122 0xc8408d420f8572)))) (q (q (q (w 0x34144825d023a 0x83c23480fa8237 0xdf208dc01f0236 0x19425e811d91da) (w 0xccc2348783041f 0x8a600f82b90002 0x1a62117c8ed0039 0x3643fd8187032e)) (q (w 0x1e1c476824f097a 0xc54065801d133a 0x340bf82e5026a 0x8a407d8833009e) (w 0x46c10782b90236 0x1fd40218024832f 0x2c18a8019026a 0x20cc00680010196))) (q (q (w 0x115430d40258572 0x14dc03b82eb0602 0x65c233863b004a 0x46c00f822901f6) (w 0x173c20b85c6804b 0x11a434c80fa8087 0x13c129804308ee 0x5540d880808087)) (q (w 0x1c7409782a5112e 0x13c0e0411b809e 0xf840ff817c832f 0x5f452c814282fb) (w 0x2040fa88a3041a 0x5f62608155032e 0x1043ef80d513e9 0x196c08d878302fa))))) (q (q (q (q (w 0x13c15c800112ae 0x72a06ac01f0796 0x35425e82530086 0x13c012801f0572) (w 0x3ea021c0cf00c6 0xae440e80d5813e 0x46e03180250e82 0x5f615c80010f05)) (q (w 0x7140c9c0270325 0x7940d8c315072a 0x5f432d82e50606 0x9415c87410236) (w 0x10c00680cf00c6 0x13040d8817c8237 0x6c600680190572 0x4bc040818702bd))) (q (q (w 0x264432d81b10062 0x10c08d816d0cca 0xae40a280cf00c6 0x55a021c025009e) (w 0x9940f2833d004e 0x4bc0be8215062a 0x32c086800b0c12 0x1944ab865b05ca)) (q (w 0x13c15c800d0002 0x15208dc043004a 0x34065826f0502 0x2c3fa40558572) (w 0x7202ac00100aa 0x197c02a81578e72 0x3ec23480a880ab 0x2a6012811b003e)))) (q (q (q (w 0x15405480631039 0x9415c80430236 0x10e0898138804b 0x2074000803b12b9) (w 0xee01280650572 0x1e1c12787fb01b1 0x1e2407e4055933a 0x73c0f6815300aa)) (q (w 0x2c4196832f055a 0xe540a28231072e 0xb0c18a81ad0196 0x196c09a819b0886) (w 0x7c00481bb05ca 0x3401d895d02aa 0x415c881d004a 0x28c4041818700ca))) (q (q (w 0xae4012881d003e 0xc541ca405580ca 0x196c00681c30066 0x2a615c806505ca) (w 0x2044e787910105 0x25740aa80a900aa 0x401d801f1462 0x19415c881d12ae)) (q (w 0xe442c2403b804a 0xecc46740558b2e 0x2a617280090e92 0x33c01d82b900ca) (w 0x44e07980ef01fb 0xeb408dc9cf0f21 0x94089819f0102 0x202089c2b912ae)))))) (q (q (q (q (q (w 0x2c380411b8236 0xc1402580cb02a7 0x944ab811b0886 0xec3c182e50796) (w 0x33c44880010cb6 0x12e00680650572 0x12e02581950759 0x32e0aa81630081)) (q (w 0x32c02087df00f5 0x2c445a404180ca 0xa9420080d680f7 0x32c020817707d2) (w 0xec000878305ca 0x19406782b90796 0x24ea01dc04b0226 0x5bc0f6848d01d2))) (q (q (w 0x1ec07181450072 0xb94175899103ca 0x255c01289cf0226 0xae4067803b0102) (w 0xe5201dc00d00ca 0xec07e81c302a6 0x19432d80cf0096 0xb3201dc2b9001a)) (q (w 0xe841ca8315013e 0xae40bf8741004a 0xcc17240418076 0xce00682b90082) (w 0xcc19982b90151 0x12e518801c8083 0x104166881d003e 0xec3a080250572)))) (q (q (q (w 0x289410482228083 0x28405c82cd02fa 0xec01288750202 0x4d403d801f0066) (w 0x196c086839705ca 0xce00682b90082 0x1902020c8ed0095 0x16542e385af140a)) (q (w 0x2c43a40818c86 0x2e15c8033072a 0x1a44518810b0599 0x2074117403388d2) (w 0xcc43a80eb016e 0x2c00f865b05d2 0x9415c80090002 0x26006803b097a))) (q (q (w 0xae417480330039 0x244488741004a 0xae432d800d0076 0x8ac3db4009803e) (w 0x33c03180088017 0x7f41ed80dc8013 0xce0f6816e804b 0x16e1fc811700b5)) (q (w 0x14ea031c9e30039 0x68c2f440a981f2 0x7a058c4210856 0x258205bc4cb03d2) (w 0x2da021c1590086 0x156c0d740b7885e 0x32e23580970796 0x11ac3f282cf0039))))) (q (q (q (q (w 0xb340fb81af0512 0x35e1e5804f0196 0x3cc22c847d03b1 0x1bdc08140f9880e) (w 0x81c07c803b1376 0xa3c06b80950dfa 0xb340fb846b0796 0x7201dc04f0196)) (q (w 0x24c44e40cb88be 0x4643c840d7845a 0x24c51240f987f2 0x35a07ec02f045a) (w 0x3f607e802f0392 0x882086c3551351 0x5c2089c52d0f9e 0x32c3114119844e))) (q (q (w 0x54e103801e8237 0x5e094801704b9 0xe52094c9610979 0xb92064c31b0192) (w 0x27c425e415f83ca 0x17344f285ce82c7 0x12f20b7c59f0a56 0x2ac1a8405f80be)) (q (w 0x48c4b040ab8636 0xb52091c0011346 0x67c005805b0272 0x17f407781d70c7a) (w 0x148c00480e500c2 0x11ac32181230156 0x26e41af8641003e 0x13c2ca83b506ae)))) (q (q (q (w 0x13d2030c0eb0a32 0x17f403080ef052e 0x86c1b941398012 0xd431e863307f2) (w 0x18342fe8061075e 0x1c60f6807082ef 0x5f604b84c1016a 0x67c16981090301)) (q (w 0x574038825482ff 0x91c09c86f102b2 0x3ac28c860d012e 0x13c2ca85af036a) (w 0x25e20c84f480e3 0x5fc31e8071033a 0x16bc0da809f02fa 0x1834123806102ee))) (q (q (w 0x13c2ca80eb0a32 0x18f2038c01f0796 0x25e0cf819d012e 0x27e29c80f709e9) (w 0x18f40bc830b05e6 0xd3207bc0610c86 0x48c18a804305ba 0x111c2248485026a)) (q (w 0x249c05a829101fe 0x10140cf83cb009e 0xa5c185809e8087 0x190c07b80430bfa) (w 0x1c409c80610bca 0x18f42eb844a8087 0x190404b8633031e 0x8d2038c0610086))))))) (q (q (q (q (q (q (w 0x7dc319807107e2 0x165407585190c82 0xec0308043009e 0x10c3208061003e) (w 0x13c2ca80eb0a32 0xd8c1e582008077 0x10e01d804f04ba 0x13c0218335045d)) (q (w 0x72021c03b097a 0x10e021804f048e 0x10c3a0819111d9 0x12f4031803b097a) (w 0x13c2ca814f0076 0x10e07285388077 0x190a030c45908f9 0xd7c0c48043073a))) (q (q (w 0x3ac28c803b0c82 0x10e0ca84bc8077 0x27f2038ca0b1449 0xdd421c409783e2) (w 0x18e42148640813f 0x165c2118592816b 0x1924210864281ef 0x48e105835881ff)) (q (w 0x162c29387b90b2d 0x5340a080dc8273 0x50611e84bc81bb 0xada0a6c1f913f9) (w 0x56622c8227037e 0x80a0aec1b70b8d 0x3ea0bbc35704ba 0x7ec293417d84ba)))) (q (q (q (w 0xf341e781bc82ff 0x63e4ad801c8303 0x16dc29481450f8d 0x13ac26686048323) (w 0x66e1138232832b 0x1e204fc09f0979 0x6842c54079828a 0x68616b84bc833b)) (q (w 0x25820d6c34b0c11 0x40a0d7c71d007e 0x4fc00489bb03de 0x6c62168004827f) (w 0x63a0b9c95b02e5 0xe642c9418f87ee 0x1ae03584bc8377 0x1d720dec42f0a5d))) (q (q (w 0x14d40158a25022e 0x52e1fc814b0672 0xd420dfc1ff09e1 0x8b406b80930e36) (w 0x7060d683ee81af 0x16720e1c36d1239 0x42a038c0f500e2 0x97406a410b820e)) (q (w 0x9cc02341c581ea 0x16544ad8151033e 0x109430f41c9809e 0xbc13e41cb8bee) (w 0xee01d861c839f 0x20a07bc0f70039 0x11a40be41d792e2 0x13c4b8801f01ea))))) (q (q (q (q (w 0x67c149417d803a 0x79641884bc83b3 0x240f6c89b09a1 0x1d043468421008a) (w 0xec235801d0796 0x7d63d9817883df 0x7c23581ef01b5 0x6f60de853683df)) (q (w 0x12f40fbc06d05a9 0x7f60cf86f083f7 0x13c0cf806d008d 0x2c193840a808f) (w 0x2e0cf806d01a6 0x2c141899b1011 0x5440cf81f703fa 0x7bc07580e502a6))) (q (q (w 0x28fc14b400b8076 0x162069c4e50b4a 0x7d2005c14f0016 0x11c13c836705d6) (w 0x7640cf80eb03fa 0x7bc01d815302a2 0xc3c1fd40478016 0x11520fac407147a)) (q (w 0x101c29781f505da 0x10ac0a8819f008e 0x3ac07780e502a6 0xdc0f7803b0016) (w 0x100c155400b83de 0xc0429881e7078e 0x11e09684bc806f 0x12f2096c1310979)))) (q (q (q (w 0x60c25e406780ce 0x5460cf84bc8263 0x12f20c1c16d0355 0x4bc25e4185830a) (w 0x67e0b6865e825f 0x12f20bdc17b0979 0x1b425e406580ca 0x5560aa84bc80db)) (q (w 0x23e20d5c16d0e81 0x5b44e341e782da 0x43e08784bc83df 0x130a0fac7d70979) (w 0x262c25e41f782da 0x8063f584bc83ff 0x12f2101c9910979 0x19ac25e42098e02))) (q (q (w 0x8364a684bc8417 0x12f2107c2fd0979 0x155c25e42158e3a 0x88635884bc8437) (w 0x250a111c8c10979 0x5b43fa422982da 0x8b60b6836a8457 0xe1a118c3c10979)) (q (w 0xa2c25e423582da 0x8f64ae84bc8473 0x12f2120c2c50979 0x226c25e4117822e) (w 0x76e0ed84bc848f 0x12f2124c2d30979 0x22c25e407580ea 0x92e34e84bc8117)))))) (q (q (q (q (q (w 0x12f2082c1050979 0x9e425e424d905a 0x49e09384bc84a3 0x12f2001c16d0005) (w 0x16c25e416d832e 0x48e09184bc80b7 0x12f2086c10d0979 0x7f425e408f811e)) (q (w 0x6be0d784bc832f 0x12f20f6c1ed0979 0x76425e41fd91b6 0x44e08984bc83b3) (w 0x166a0bec00b02f9 0x76416682830392 0x1ae40fd819702a2 0x256c0dd842d04ba))) (q (q (w 0x163c168817d05be 0x13c00580eb01ca 0x8a402d403b8076 0x69c1e5832907ee) (w 0x71c09c8971003e 0xec49b80e50b3a 0x13c005858f01de 0x2c42f2400b81e6)) (q (w 0x25406082088077 0x19d2027c7e50226 0x5140b8405b8266 0x2c60668208812b) (w 0xdc4050860b06a1 0x3963af84f2819b 0x7b2075c46b0105 0x1722077c0450012)))) (q (q (q (w 0xe7402d40f3858e 0x187428c80e10152 0x27f40f882270842 0xc8c07f83cb01de) (w 0x81c102800b01e6 0x56c077405b81d6 0x27f40f8805b01da 0xc8c07f820501e6)) (q (w 0x3ac1e5800b040e 0x16e00f846b0052 0x82204bc0970a31 0x1d2054c06d049a) (w 0x171c02980758016 0x92a029c14f0016 0x1b40048955048e 0x13a077c3cb01d7))) (q (q (w 0x13e03681f3036a 0x2d2079c1b70c81 0x2c3c38481140a 0x27f424040b5933a) (w 0x3fe4ce800b0f0e 0x22c44e780770251 0x73417581e5041a 0x1464070824f073a)) (q (w 0x74407f806d03e2 0x1204005878700b6 0x82203bc68511da 0xfc2654113874a) (w 0x27404c820f047a 0x10a428b81130142 0x3fc0f8806d00ee 0x23b44ce8685044e))))) (q (q (q (q (w 0x54c24080d90f0e 0xfe02d81d10016 0x1a1401d80370169 0xde02d803f02a6) (w 0x7a01dc0430e31 0x2e406b4037806e 0x4dc1b480fd00de 0x10d42c680bb01f2)) (q (w 0x5dc030403f87f2 0x16dc2da81150b52 0x128401b81d1059e 0x193a021c00b02a6) (w 0xfea027c407009e 0x27f40f987ad01de 0x14c0a98037009e 0x1dec08c404f8086))) (q (q (w 0x13c21686430c82 0x54c00580530086 0x61c0094043803e 0x1b40878251002e) (w 0x2c07080788027 0x2a42a88128802f 0x5c29081690242 0x193c0368013059a)) (q (w 0x54c01b81d1080e 0x10b4040401380ea 0x4540738094802f 0x2c0e8859f0b6a) (w 0xcfc4fe404f8086 0x744027801300ea 0x2c0e880170086 0x4b40e9401382a6)))) (q (q (q (w 0x4d418c8a60802f 0x22c423c82e48087 0x1ea027c3f90056 0x13c109838105b2) (w 0x1b4c1f380eb0f7a 0x16340e8800b0796 0xfe400b81cf086a 0x1b41938037024e)) (q (w 0x22c200bc05b0026 0x8c412080c9131a 0xa140ed80cd02c6 0x1cc124812d0f7a) (w 0x7c1e586d307ce 0xe0c1678453072e 0x2c00b84070582 0xfe421a858d02a6))) (q (q (w 0x5e02d80370026 0x5c027c3cb0459 0xdc02d801303a2 0xfe445881e4802f) (w 0xdc02d80170602 0x25c2d740538026 0x14c2168a510b8e 0xc0404283c706f6)) (q (w 0xdc00981530016 0xfa029c01700b6 0xf2c0398369022e 0x4c00b805313c6) (w 0x74402d803702a6 0x5e07b80138016 0x5a01bca590105 0xfe26081930d26)))))))) (q (q (q (q (q (q (q (w 0x4c1e5809f031d 0x28c400b403f807e 0xacc0af80e4802f 0x7d425783630126) (w 0x18ec2f080150012 0x14e00585c50b5a 0x18ec029805f01c9 0x1ce423385ad0b8a)) (q (w 0xfc005808314de 0x2c40fa4017802e 0x7fc03680090416 0x5e00b801e807f) (w 0x3d412e81730599 0x16e00b801300a7 0x55433d807d02d9 0x4bc10a81290262))) (q (q (w 0x5e00b806d00b6 0x16e009800b00a9 0x214a00bc017003d 0x232030c0ad0636) (w 0x91419881dd03be 0x9941cf8409066e 0xe4c1c6838b078e 0x1843c186830366)) (q (w 0x41c004812903ea 0x1be00b808f00d6 0x151c36189410d89 0x17e032805f0016) (w 0x84402f806102ad 0x5c01b806f00ca 0xde0eb806b0982 0x14e00f801300a6)))) (q (q (q (w 0x5b202fc3cb013d 0x4c40d781550406 0x4bc03681850252 0x5e01b801700a6) (w 0x7c01bc0130539 0x167401e811880a7 0x160c038859b01d6 0x4c00580170b0a)) (q (w 0x5e00f83cb00a6 0x70c04985030031 0x5c035803e8033 0x1a404381ee802f) (w 0x5a01ec0b30d32 0x18652c803f823a 0x5c2168013038a 0x1960098595003e))) (q (q (w 0x1a600b800b02b9 0x7e429c80e10a31 0x16bc3218119122e 0x3cc00b80690362) (w 0x14311406b802e 0x1ae00b806b0e8a 0x117c2ac85ef027d 0x19403083cb00d6)) (q (w 0xa6014801680cb 0x1652032c065003d 0x5c00985830092 0x5c0db85ae8093) (w 0x5640ba864280d7 0xf2c00b813f01f6 0x18416881a30602 0x124014806b00d2))))) (q (q (q (q (w 0x5c079801f00ca 0x1562032c0bf0093 0x166c2f783cb027e 0x184009804900ca) (w 0x1614500859c8093 0x4c2cb800b0b06 0x13c0294061802e 0x14e0308049002e)) (q (w 0x67c00581e90b89 0x119c00d4061802e 0x84400b80610052 0x240298049002a) (w 0x4fc382401b803e 0xa400585bb0796 0x372030c01b00a6 0x26ec0858121009a))) (q (q (w 0xf2c234839b01f6 0xa400b81ab0092 0x6e00f801b00c2 0x402014c041002d) (w 0x17400c89290752 0x20ec2b685430456 0xccc05980a3007a 0x12400a80170016)) (q (w 0x5c47681570012 0x60a00cc01b00a6 0x10c02e810902ca 0x1ef4081813d1096) (w 0x1b4c44b83ed0736 0xf2c0048019005e 0x14c00a80170016 0xd42004c0490036)))) (q (q (q (w 0x1ce41b480b30456 0x5c0148015007e 0x5600f80090092 0x13c44b80f10305) (w 0x15dc00b800b0796 0x5400483010056 0x90a004c01b0092 0x560048013033a)) (q (w 0x4a200bc05f004d 0x6000804700ce 0x4e200ac0170029 0x4c2ce805b01c6) (w 0x20ec12040178012 0x182400cc0b30222 0x2cc0fe8009134a 0xd42013c0170037))) (q (q (w 0x88c11081c1090a 0x5c0598027025e 0xc8c06a83cb002a 0x4bc00c40158012) (w 0x240fe80b31212 0x64045811a8033 0x72c06a80130b1e 0x4ea00ac009002a)) (q (w 0x4ec00a402788d2 0x242411b81ea8053 0x8ec0928121009a 0x117c381818b146a) (w 0x5450a800b0052 0xa600b80b30012 0xae004809b0029 0xe40c680e309cd)))))) (q (q (q (q (q (w 0x16f40dc85cf0b8e 0xe600480150016 0x242401184b506a5 0x2411a81ef14e2) (w 0x123c05340238166 0x8fc068831f057a 0x8cc0bc81cd0352 0x2c02b81990202)) (q (w 0x59c1f883bb0302 0x8c1b0883b0d32 0xe40c58a150056 0xa400a80170012) (w 0xc0a282328047 0xe40c5800b0046 0x8e00b80150012 0x54011802701f5))) (q (q (w 0x28540f086348047 0x8c00485b1002a 0x94c0cd8648804f 0x172441d869900ae) (w 0xa602285b10016 0xa2015c0c10439 0x8c00a802706c2 0x285406a4017802e)) (q (w 0x5e00a80170012 0x17042d4819b0c49 0x2c2e0818b0016 0x7c00a80170c3e) (w 0x33c02880de802b 0x132c01a854c802f 0x4c00d83768047 0x13b40ab800909da)))) (q (q (q (w 0x5200dc01f0012 0x3c400a402781ce 0x286417880248053 0x17242de85c509ce) (w 0x2c129800909da 0x94013826c804b 0x6c04183110052 0x6e04183110c6a)) (q (w 0x502012c00901b5 0x16d429f80b3044a 0x6c018845f0ab2 0x7c00a802501ce) (w 0x1c0a00dc02507ee 0x16d2013c0250016 0x9c00f845f0e6a 0x7a00dc0250036))) (q (q (w 0x6e012801b14da 0x2ac00c80f100a9 0x6c1b480130016 0x9423480fb002a) (w 0x16140bf8582804f 0x1bd2014c0130016 0xd4c4848315014a 0x39c01480b310a6)) (q (w 0x2c05580f104a6 0x9423480fb06d2 0x7c01380150036 0x6e0048058802b) (w 0x4c00580310b09 0x9e1e58220804b 0x5400980710b05 0x541fc8027004a))))) (q (q (q (q (w 0x18940a68512804f 0x2c2d485c10c46 0xc652c801a8053 0x2c0c880e101a5) (w 0x24dc00240358012 0x1600480130b36 0x43405580bd042d 0x8e405980190446)) (q (w 0x2c00283cb10ce 0xe600a80310012 0x2c2e0886f02dd 0x8644be80aa807b) (w 0x24059883b002e 0x32c522401781d2 0x5c3d980290312 0xd8407180e913c6))) (q (q (w 0xe40188009000a 0xbbc0708294800b 0x16f42e684e7007a 0xd200bc0090016) (w 0x5c485845f0286 0x10cc0ca85a48053 0x1400480170052 0x133431240178072)) (q (w 0x5c2d485c109de 0x1601c800b000a 0x1c0c0a1401781e2 0x85a014c00b0b3e) (w 0x2cc111810d0402 0x2c00e8a590ab2 0x7600280ed03c6 0x13ec00e8a3507bd)))) (q (q (q (w 0x2401480cb0c06 0x4c49b4017802e 0x9416d401d8012 0x752012c0090016) (w 0x1f4c0de816b044a 0x1407380ed0012 0xd42014c017004a 0x5640d680b3078a)) (q (w 0x21b410d8407059e 0x140048029025e 0x5c012801d002a 0x278c00b800907f6) (w 0x12a002c009002e 0x12143504017804e 0x84352830d06a6 0x3c329817b0076))) (q (q (w 0x30c3ea83170c12 0x6408289a5037e 0x9c00483330166 0x39c00b8001011e) (w 0x55c0718005002a 0x9c3428005004e 0x10400bc0050012 0xfe41e581e6803b)) (q (w 0x8600a801301ea 0x84109814906b9 0x2c00e83f9144a 0x3d400a8005002e) (w 0x286c048401d8026 0x47c0b28161102a 0x4ac06f83e1005a 0x242406283f9121a))))))) (q (q (q (q (w 0x38c059856d03de 0x860048003002a 0x8407d8469045d 0x38c1e5814a804b) (w 0x2c0708021004a 0x74002801501ce 0x37a010c0170012 0xd8405781f7018e)) (q (w 0x5c00e80030042 0x9c01b40038012 0x28c39c801a802f 0x6e00280170246) (w 0x644d280890461 0x4004800b0166 0x439c80588003 0xc00b8009076a))) (q (q (w 0x55a00ec01b000a 0x5c00480010b4e 0x7400d80050006 0x3c03f803a8003) (w 0x641b481bf0a06 0x1400b808f002a 0x24342800102ae 0x12a000c005004e)) (q (w 0x3e0048001107a 0x1a6200bc22f0001 0x16b439181f70056 0x119c05982350b8a) (w 0x2400580170e72 0x3e00780010006 0x149c11280331449 0x2c2c2858301ea)))) (q (q (q (w 0x18a00bc0150026 0x402000c0010012 0xda4305400b8016 0x69408f401990a6) (w 0x2cc1f080d7028e 0xfe4000846901f6 0xc0078017002a 0x64005401b800a)) (q (w 0x3ec05980a30036 0x1400b800108d2 0x7c0078003002a 0x68405b85e08003) (w 0x34130800704ce 0x174c00985890022 0x8a001c0010012 0x442b680fb0012))) (q (w 0x4c2c48007001a 0x87c2f740058002 0x15b407d8005005e 0x1c00a80030866) (w 0x4c2c48011001a 0x80090ba6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h80 h95 h109 h125 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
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
  have u126 := (R u127 (R u125 (R u109 Z3153 109) 125) 127)
  have u121 := (R u127 (R u125 (R u109 Z3162 109) 125) 127)
  have u117 := (R u127 (R u125 (R u109 Z3164 109) 125) 127)
  have u93 := (R u127 (R u125 (R u109 Z3166 109) 125) 127)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2400130 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1425,Z2682,(R Z4111 u121 121)⟩,⟨(R u65 Z440 65),Z1777,Z3111,(R u65 Z440 65)⟩,⟨(R u80 Z829 80),Z2045,Z3921,(R u80 Z829 80)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2271,(R Z4033 u126 126),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1473 u61 61) u157 157),(R u63 Z2808 63),(R Z4138 u121 121)⟩,⟨(R u79 Z545 79),(R u98 Z1827 98),(R u63 Z3241 63),(R u79 Z545 79)⟩,⟨Z917,(R u98 Z2145 98),(R Z3939 u126 126),Z917⟩,⟨Z1218,(R u109 Z2356 109),(R Z4051 u93 93),Z1218⟩⟩,⟨⟨Z244,(R u63 Z1571 63),Z2898,(R Z4160 u117 117)⟩,⟨Z618,(R u98 Z1936 98),(R u63 Z3274 63),Z618⟩,⟨(R u82 Z997 82),(R Z2195 u171 171),(R Z3960 u126 126),(R u82 Z997 82)⟩,⟨(R u82 Z1322 82),(R u80 Z2474 80),Z4070,(R u82 Z1322 82)⟩⟩,⟨⟨(R u79 Z340 79),(R u98 (R u65 Z1689 65) 98),(R u63 Z3023 63),(R u79 Z340 79)⟩,⟨(R u80 (R u79 Z804 79) 80),(R (R Z2005 u111 111) u119 119),Z3900,(R u80 (R u79 Z804 79) 80)⟩,⟨(R u82 Z1113 82),Z2250,(R Z4016 u126 126),(R u82 Z1113 82)⟩,⟨Z1381,(R Z2619 u179 179),Z4092,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1429,Z2696,Z4117⟩,⟨(R u65 Z450 65),Z1789,(R (R Z3119 u123 123) u128 128),(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2054,Z3925,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1190,(R u125 (R u109 Z2308 109) 125),Z4037,Z1190⟩⟩,⟨⟨(R Z190 u66 66),Z1510,(R u63 Z2817 63),(R Z4144 u117 117)⟩,⟨(R u79 Z550 79),(R u98 Z1837 98),(R u63 Z3245 63),(R u79 Z550 79)⟩,⟨Z951,(R u98 Z2154 98),(R Z3945 u93 93),Z951⟩,⟨Z1227,(R u109 Z2364 109),(R Z4056 u93 93),Z1227⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1629 u16 16) u160 160),(R (R Z2909 u119 119) u128 128),(R Z4164 u126 126)⟩,⟨(R u109 Z651 109),(R u98 Z1943 98),Z3635,(R u109 Z651 109)⟩,⟨(R u82 Z1007 82),Z2205,Z3988,(R u82 Z1007 82)⟩,⟨(R u82 Z1329 82),Z2499,Z4075,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z344 79),(R u34 (R Z1729 u2 2) 34),(R u63 Z3030 63),(R u79 Z344 79)⟩,⟨(R u80 (R u79 Z808 79) 80),(R (R Z2010 u111 111) u119 119),Z3905,(R u80 (R u79 Z808 79) 80)⟩,⟨(R u82 Z1121 82),Z2255,Z4020,(R u82 Z1121 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z4096,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1438,(R (R Z2722 u61 61) u181 181),(R Z4121 u121 121)⟩,⟨(R Z509 u66 66),Z1793,(R (R Z3198 u61 61) u190 190),(R Z509 u66 66)⟩,⟨(R u82 Z903 82),Z2063,Z3929,(R u82 Z903 82)⟩,⟨Z1210,(R u125 (R u109 Z2321 109) 125),Z4043,Z1210⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1549 u93 93) u126 126),(R u63 Z2824 63),(R Z4152 u126 126)⟩,⟨(R u79 Z556 79),Z1852,(R u63 Z3266 63),(R u79 Z556 79)⟩,⟨Z962,(R u98 Z2163 98),Z3950,Z962⟩,⟨Z1234,(R u63 Z2399 63),(R Z4061 u93 93),Z1234⟩⟩,⟨⟨(R u79 Z328 79),(R u80 Z1646 80),(R (R Z2934 u61 61) u185 185),(R u79 Z328 79)⟩,⟨Z671,Z1958,Z3757,Z671⟩,⟨Z1023,(R (R Z2219 u111 111) u123 123),Z3999,Z1023⟩,⟨Z1341,(R u98 (R u82 Z2577 82) 98),Z4079,Z1341⟩⟩,⟨⟨Z353,(R u98 Z1736 98),(R u63 Z3037 63),Z353⟩,⟨(R u80 (R u79 Z812 79) 80),Z2021,Z3911,(R u80 (R u79 Z812 79) 80)⟩,⟨(R Z1153 u151 151),Z2259,Z4025,(R Z1153 u151 151)⟩,⟨Z1400,Z2647,(R Z4101 u126 126),Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1458,Z2768,Z4134⟩,⟨(R u79 Z539 79),Z1798,(R u63 Z3233 63),(R u79 Z539 79)⟩,⟨(R u82 Z910 82),(R u109 Z2097 109),(R Z3935 u117 117),(R u82 Z910 82)⟩,⟨Z1214,Z2341,(R Z4047 u121 121),Z1214⟩⟩,⟨⟨(R u65 Z233 65),(R u63 Z1560 63),(R Z2880 u184 184),Z4156⟩,⟨(R u80 Z597 80),(R u109 Z1893 109),(R u63 Z3270 63),(R u80 Z597 80)⟩,⟨Z967,(R Z2191 u171 171),(R Z3956 u117 117),Z967⟩,⟨(R (R Z1286 u93 93) u121 121),(R (R Z2458 u16 16) u176 176),Z4065,(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨Z333,(R u34 (R u1 Z1663 1) 34),Z2966,Z333⟩,⟨(R u80 (R u79 Z751 79) 80),Z1985,Z3868,(R u80 (R u79 Z751 79) 80)⟩,⟨(R (R Z1074 u93 93) u117 117),Z2229,(R Z4008 u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1366 u155 155),Z2594,Z4085,(R Z1366 u155 155)⟩⟩,⟨⟨(R u80 Z394 80),(R u98 Z1742 98),(R Z3092 u188 188),(R u80 Z394 80)⟩,⟨(R u80 Z819 80),Z2041,(R Z3915 u121 121),(R u80 Z819 80)⟩,⟨Z1158,Z2266,(R Z4029 u117 117),Z1158⟩,⟨Z1413,Z2678,Z4107,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1426,Z2690,Z4112⟩,⟨(R u65 Z446 65),Z1778,Z3112,(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2046,Z3922,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2273,(R Z4034 u93 93),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z130 65),Z1500,(R u63 Z2811 63),Z4139⟩,⟨Z546,(R u98 Z1828 98),(R u63 Z3242 63),Z546⟩,⟨Z935,(R u98 Z2148 98),Z3942,Z935⟩,⟨Z1223,(R u109 Z2357 109),(R Z4052 u93 93),Z1223⟩⟩,⟨⟨Z282,Z1606,Z2904,(R (R Z4161 u117 117) u126 126)⟩,⟨(R u79 Z645 79),(R u98 Z1937 98),Z3328,(R u79 Z645 79)⟩,⟨(R u82 Z998 82),(R Z2196 u171 171),Z3982,(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R u80 Z2476 80),Z4072,(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 Z341 79),(R u98 (R u65 Z1692 65) 98),(R u63 Z3024 63),(R u79 Z341 79)⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z2006 u111 111),Z3901,(R u80 (R u79 Z805 79) 80)⟩,⟨(R u82 Z1114 82),Z2252,Z4017,(R u82 Z1114 82)⟩,⟨(R Z1388 u95 95),(R Z2620 u179 179),(R Z4093 u117 117),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1430,Z2697,Z4118⟩,⟨(R u65 Z452 65),Z1790,(R (R Z3120 u123 123) u128 128),(R u65 Z452 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2057,Z3926,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1191,(R u125 (R u109 Z2310 109) 125),Z4038,Z1191⟩⟩,⟨⟨(R Z191 u66 66),Z1516,(R u63 Z2820 63),Z4146⟩,⟨(R u79 Z551 79),(R u98 Z1839 98),(R u63 Z3246 63),(R u79 Z551 79)⟩,⟨Z952,(R u98 Z2157 98),Z3946,Z952⟩,⟨Z1229,(R Z2381 u126 126),(R Z4058 u93 93),Z1229⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1630 u16 16) u160 160),(R (R Z2910 u119 119) u128 128),(R Z4165 u121 121)⟩,⟨(R u109 Z653 109),(R u98 Z1948 98),Z3639,(R u109 Z653 109)⟩,⟨(R u82 Z1008 82),Z2211,Z3992,(R u82 Z1008 82)⟩,⟨(R u82 Z1332 82),(R (R Z2539 u117 117) u121 121),(R Z4076 u121 121),(R u82 Z1332 82)⟩⟩,⟨⟨Z345,(R u98 Z1730 98),(R u63 Z3031 63),Z345⟩,⟨(R u80 (R u79 Z809 79) 80),Z2011,Z3906,(R u80 (R u79 Z809 79) 80)⟩,⟨Z1126,Z2256,Z4021,Z1126⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2643 u119 119),(R Z4098 u121 121),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1441,(R (R Z2726 u61 61) u181 181),Z4122⟩,⟨(R Z510 u66 66),Z1794,(R (R Z3199 u61 61) u190 190),(R Z510 u66 66)⟩,⟨(R u82 Z906 82),Z2064,Z3931,(R u82 Z906 82)⟩,⟨Z1211,(R u125 (R u109 Z2322 109) 125),Z4044,Z1211⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1550 u93 93) u126 126),(R u63 Z2826 63),(R Z4153 u117 117)⟩,⟨(R u79 Z557 79),(R u109 Z1880 109),(R u63 Z3267 63),(R u79 Z557 79)⟩,⟨Z963,Z2170,Z3952,Z963⟩,⟨Z1235,(R (R Z2404 u15 15) u45 45),(R (R Z4062 u93 93) u121 121),Z1235⟩⟩,⟨⟨Z329,(R u80 Z1649 80),(R (R Z2935 u61 61) u185 185),Z329⟩,⟨(R u80 Z699 80),(R Z1981 u167 167),Z3794,(R u80 Z699 80)⟩,⟨Z1038,(R (R Z2221 u111 111) u123 123),Z4000,Z1038⟩,⟨Z1344,(R u98 (R u82 Z2583 82) 98),Z4080,Z1344⟩⟩,⟨⟨(R u80 Z387 80),(R u98 Z1737 98),Z3071,(R u80 Z387 80)⟩,⟨(R u80 (R u79 Z813 79) 80),Z2031,Z3912,(R u80 (R u79 Z813 79) 80)⟩,⟨(R Z1154 u151 151),Z2261,Z4026,(R Z1154 u151 151)⟩,⟨Z1401,Z2652,(R Z4102 u126 126),Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1469 u61 61) u157 157),Z2795,Z4135⟩,⟨Z542,(R u34 Z1802 34),(R u63 Z3234 63),Z542⟩,⟨(R u82 Z912 82),(R u109 Z2103 109),Z3936,(R u82 Z912 82)⟩,⟨Z1215,Z2343,Z4048,Z1215⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z1562 63),(R Z2881 u184 184),(R Z4157 u126 126)⟩,⟨(R u80 Z598 80),(R Z1901 u117 117),(R u63 Z3271 63),(R u80 Z598 80)⟩,⟨Z969,(R Z2192 u171 171),Z3957,Z969⟩,⟨(R (R Z1287 u93 93) u121 121),(R (R Z2459 u16 16) u176 176),Z4066,(R (R Z1287 u93 93) u121 121)⟩⟩,⟨⟨(R u79 Z334 79),(R u34 (R u1 Z1666 1) 34),Z3007,(R u79 Z334 79)⟩,⟨(R u80 (R u79 Z752 79) 80),Z1988,Z3895,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1103 82),Z2230,Z4010,(R u82 Z1103 82)⟩,⟨(R Z1367 u155 155),Z2603,Z4086,(R Z1367 u155 155)⟩⟩,⟨⟨Z395,(R u98 (R Z1745 u66 66) 98),(R Z3093 u188 188),Z395⟩,⟨(R u80 Z821 80),Z2042,Z3916,(R u80 Z821 80)⟩,⟨Z1161,Z2268,Z4030,Z1161⟩,⟨Z1421,Z2679,Z4108,Z1421⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1427,Z2691,(R Z4113 u126 126)⟩,⟨(R u65 Z447 65),Z1780,Z3117,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2047,Z3923,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2275,Z4035,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z139,Z1503,(R u63 Z2814 63),(R Z4140 u126 126)⟩,⟨Z547,(R u98 Z1829 98),(R u63 Z3243 63),Z547⟩,⟨Z948,(R u98 Z2151 98),Z3943,Z948⟩,⟨Z1224,(R u109 Z2359 109),(R Z4053 u93 93),Z1224⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z1627 u16 16) u160 160),(R (R Z2906 u119 119) u128 128),(R Z4162 u121 121)⟩,⟨(R u79 Z646 79),(R u98 Z1938 98),Z3496,(R u79 Z646 79)⟩,⟨(R u82 Z999 82),Z2198,Z3984,(R u82 Z999 82)⟩,⟨(R u82 Z1325 82),(R u80 Z2479 80),Z4073,(R u82 Z1325 82)⟩⟩,⟨⟨Z342,(R u98 (R u65 Z1694 65) 98),(R u63 Z3025 63),Z342⟩,⟨(R u80 (R u79 Z806 79) 80),(R (R Z2008 u111 111) u119 119),(R Z3902 u93 93),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u82 Z1115 82),Z2253,(R Z4018 u93 93),(R u82 Z1115 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2630,(R Z4094 u117 117),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1433,Z2699,(R Z4119 u117 117)⟩,⟨Z455,Z1791,(R (R Z3122 u123 123) u128 128),Z455⟩,⟨(R u82 Z901 82),Z2059,Z3927,(R u82 Z901 82)⟩,⟨Z1192,(R u125 (R u109 Z2319 109) 125),Z4039,Z1192⟩⟩,⟨⟨(R u65 Z221 65),Z1538,(R u63 Z2821 63),(R Z4148 u121 121)⟩,⟨Z554,(R u98 Z1841 98),(R (R u63 (R Z3247 u61 61) 63) u191 191),Z554⟩,⟨Z960,(R u98 Z2160 98),Z3948,Z960⟩,⟨Z1230,(R u63 Z2388 63),(R Z4059 u93 93),Z1230⟩⟩,⟨⟨Z300,(R (R Z1631 u16 16) u160 160),Z2927,(R (R Z4166 u121 121) u126 126)⟩,⟨(R u109 (R u79 Z657 79) 109),(R u98 Z1949 98),Z3745,(R u109 (R u79 Z657 79) 109)⟩,⟨(R u82 Z1009 82),(R (R Z2217 u111 111) u123 123),Z3994,(R u82 Z1009 82)⟩,⟨(R u82 Z1334 82),(R u34 (R u18 Z2557 18) 34),Z4077,(R u82 Z1334 82)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1731 98),(R u63 Z3035 63),(R u79 Z346 79)⟩,⟨(R u80 (R u79 Z810 79) 80),Z2019,Z3907,(R u80 (R u79 Z810 79) 80)⟩,⟨Z1129,Z2257,Z4022,Z1129⟩,⟨Z1394,(R (R Z2645 u119 119) u123 123),Z4099,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1444,Z2753,(R Z4123 u126 126)⟩,⟨Z512,Z1795,(R (R Z3200 u61 61) u190 190),Z512⟩,⟨(R u82 Z907 82),(R u109 Z2091 109),Z3933,(R u82 Z907 82)⟩,⟨Z1212,(R (R u109 Z2324 109) u111 111),(R Z4045 u117 117),Z1212⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1551 u93 93) u126 126),Z2859,Z4154⟩,⟨Z558,Z1882,(R u63 Z3268 63),Z558⟩,⟨Z964,Z2175,Z3954,Z964⟩,⟨Z1248,Z2435,(R Z4063 u93 93),Z1248⟩⟩,⟨⟨Z330,(R (R Z1654 u95 95) u128 128),(R (R Z2938 u61 61) u185 185),Z330⟩,⟨(R u80 Z712 80),(R Z1983 u167 167),Z3799,(R u80 Z712 80)⟩,⟨Z1052,(R (R Z2222 u111 111) u123 123),Z4004,Z1052⟩,⟨(R Z1363 u155 155),(R u98 (R u82 Z2586 82) 98),Z4081,(R Z1363 u155 155)⟩⟩,⟨⟨(R u80 Z388 80),(R u98 Z1739 98),Z3074,(R u80 Z388 80)⟩,⟨(R u80 Z815 80),Z2039,(R Z3913 u117 117),(R u80 Z815 80)⟩,⟨(R Z1155 u151 151),Z2262,Z4027,(R Z1155 u151 151)⟩,⟨Z1402,Z2670,Z4103,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1470 u61 61) u157 157),(R (R Z2801 u117 117) u126 126),(R Z4136 u117 117)⟩,⟨(R u79 Z543 79),(R u34 Z1813 34),(R u63 Z3235 63),(R u79 Z543 79)⟩,⟨(R u82 Z914 82),(R Z2114 u121 121),(R Z3937 u121 121),(R u82 Z914 82)⟩,⟨Z1216,Z2345,(R Z4049 u126 126),Z1216⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z1566 63),(R Z2883 u184 184),(R Z4158 u117 117)⟩,⟨(R u80 Z610 80),(R u34 Z1922 34),(R u63 Z3272 63),(R u80 Z610 80)⟩,⟨(R u18 Z983 18),(R Z2193 u171 171),(R Z3958 u121 121),(R u18 Z983 18)⟩,⟨(R u82 Z1316 82),(R (R Z2460 u16 16) u176 176),Z4067,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z335 79),(R u34 (R u1 Z1668 1) 34),(R (R Z3016 u121 121) u126 126),(R u79 Z335 79)⟩,⟨(R u80 (R u79 Z755 79) 80),Z1991,Z3896,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1107 82),Z2233,(R Z4012 u121 121),(R u82 Z1107 82)⟩,⟨Z1369,(R Z2615 u179 179),Z4090,Z1369⟩⟩,⟨⟨(R u80 Z399 80),Z1746,(R Z3094 u188 188),(R u80 Z399 80)⟩,⟨(R u80 Z822 80),Z2043,(R Z3917 u126 126),(R u80 Z822 80)⟩,⟨Z1167,Z2269,(R Z4031 u121 121),Z1167⟩,⟨Z1423,Z2680,(R Z4109 u117 117),Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1428,Z2693,Z4115⟩,⟨(R u65 Z449 65),Z1781,(R (R Z3118 u123 123) u128 128),(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2051,(R Z3924 u93 93),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R u109 Z2307 109),Z4036,Z1182⟩⟩,⟨⟨(R Z188 u66 66),Z1504,(R u63 Z2815 63),Z4142⟩,⟨Z548,(R u98 Z1836 98),(R u63 Z3244 63),Z548⟩,⟨Z950,(R u98 Z2152 98),Z3944,Z950⟩,⟨Z1226,(R u109 Z2362 109),(R Z4054 u93 93),Z1226⟩⟩,⟨⟨(R Z295 u66 66),(R Z1628 u160 160),(R (R Z2907 u119 119) u128 128),Z4163⟩,⟨(R u109 (R u79 Z648 79) 109),(R u98 Z1942 98),Z3633,(R u109 (R u79 Z648 79) 109)⟩,⟨(R u82 Z1000 82),Z2200,(R Z3986 u93 93),(R u82 Z1000 82)⟩,⟨(R u82 Z1328 82),(R (R Z2482 u111 111) u128 128),(R Z4074 u117 117),(R u82 Z1328 82)⟩⟩,⟨⟨(R u79 Z343 79),(R u98 (R u65 Z1695 65) 98),(R u63 Z3029 63),(R u79 Z343 79)⟩,⟨(R u80 (R u79 Z807 79) 80),(R (R Z2009 u111 111) u119 119),Z3903,(R u80 (R u79 Z807 79) 80)⟩,⟨(R u82 Z1120 82),Z2254,Z4019,(R u82 Z1120 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z4095,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1436,(R (R Z2721 u61 61) u181 181),Z4120⟩,⟨(R Z507 u66 66),Z1792,Z3197,(R Z507 u66 66)⟩,⟨(R u82 Z902 82),Z2060,Z3928,(R u82 Z902 82)⟩,⟨Z1202,(R u109 Z2320 109),Z4041,Z1202⟩⟩,⟨⟨(R u65 Z225 65),Z1540,(R u63 Z2823 63),Z4150⟩,⟨(R u79 Z555 79),Z1850,(R u63 Z3265 63),(R u79 Z555 79)⟩,⟨Z961,(R u98 Z2161 98),Z3949,Z961⟩,⟨Z1231,(R u63 Z2390 63),(R (R Z4060 u93 93) u117 117),Z1231⟩⟩,⟨⟨Z310,(R u80 Z1644 80),(R (R Z2933 u61 61) u185 185),(R Z4167 u126 126)⟩,⟨(R u109 (R u79 Z659 79) 109),Z1955,Z3756,(R u109 (R u79 Z659 79) 109)⟩,⟨(R u82 Z1011 82),(R Z2218 u111 111),Z3996,(R u82 Z1011 82)⟩,⟨Z1337,(R u34 (R u18 Z2560 18) 34),(R Z4078 u126 126),Z1337⟩⟩,⟨⟨Z349,(R u98 Z1735 98),(R u63 Z3036 63),Z349⟩,⟨(R u80 (R u79 Z811 79) 80),Z2020,Z3909,(R u80 (R u79 Z811 79) 80)⟩,⟨(R Z1151 u151 151),Z2258,Z4023,(R Z1151 u151 151)⟩,⟨Z1397,(R (R Z2646 u119 119) u123 123),Z4100,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1446,Z2755,Z4133⟩,⟨Z522,Z1796,(R (R Z3201 u61 61) u190 190),Z522⟩,⟨(R u82 Z909 82),Z2094,Z3934,(R u82 Z909 82)⟩,⟨Z1213,Z2329,Z4046,Z1213⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1557 63),Z2863,(R Z4155 u121 121)⟩,⟨Z562,(R u109 Z1887 109),(R u63 Z3269 63),Z562⟩,⟨Z966,Z2183,Z3955,Z966⟩,⟨Z1264,(R Z2456 u176 176),(R (R Z4064 u93 93) u126 126),Z1264⟩⟩,⟨⟨(R u79 Z331 79),Z1659,Z2965,(R u79 Z331 79)⟩,⟨Z722,(R Z1984 u167 167),Z3854,Z722⟩,⟨(R (R Z1071 u93 93) u117 117),Z2223,Z4006,(R (R Z1071 u93 93) u117 117)⟩,⟨(R Z1364 u155 155),(R u98 (R u82 Z2587 82) 98),Z4082,(R Z1364 u155 155)⟩⟩,⟨⟨(R u80 Z393 80),(R u98 Z1740 98),Z3075,(R u80 Z393 80)⟩,⟨(R u80 Z817 80),Z2040,Z3914,(R u80 Z817 80)⟩,⟨Z1156,Z2265,Z4028,Z1156⟩,⟨Z1404,Z2671,Z4105,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1471 u61 61) u157 157),(R (R Z2804 u117 117) u126 126),Z4137⟩,⟨(R u79 Z544 79),(R u98 Z1826 98),(R u63 Z3236 63),(R u79 Z544 79)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2128 34),Z3938,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1217,(R Z2354 u45 45),(R Z4050 u93 93),Z1217⟩⟩,⟨⟨(R u65 Z239 65),(R u63 Z1568 63),(R Z2884 u184 184),(R (R Z4159 u117 117) u121 121)⟩,⟨Z615,(R u98 Z1932 98),(R u63 Z3273 63),Z615⟩,⟨(R u18 Z985 18),(R Z2194 u171 171),Z3959,(R u18 Z985 18)⟩,⟨(R u82 Z1319 82),(R (R Z2461 u16 16) u176 176),Z4068,(R u82 Z1319 82)⟩⟩,⟨⟨Z336,(R u34 (R u1 Z1669 1) 34),(R u63 Z3019 63),Z336⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1997,Z3899,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2242,Z4014,(R u82 Z1109 82)⟩,⟨Z1375,(R Z2616 u179 179),Z4091,Z1375⟩⟩,⟨⟨Z402,Z1763,(R Z3096 u188 188),Z402⟩,⟨(R u80 Z823 80),Z2044,Z3918,(R u80 Z823 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2270,Z4032,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1424,Z2681,Z4110,Z1424⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
