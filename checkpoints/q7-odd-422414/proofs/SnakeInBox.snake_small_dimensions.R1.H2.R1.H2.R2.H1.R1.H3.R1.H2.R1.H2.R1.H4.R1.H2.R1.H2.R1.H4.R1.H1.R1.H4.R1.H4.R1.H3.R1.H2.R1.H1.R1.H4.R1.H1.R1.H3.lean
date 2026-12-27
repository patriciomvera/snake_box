import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 97318524526737) (lf 118761685827734) (lf 3342703)) (node (lf 30238650343447) (lf 66524816023577) (lf 436900847076180000) (lf 95668115193886)) (node (lf 87971601793166) (lf 1876173) (lf 15906726061) (lf 126456320278586)) (node (lf 7046832169) (lf 4058707078566841499718) (lf 8255135803) (lf 983141))) (node (node (lf 110512261177481) (lf 133602945179827) (lf 119311374647496) (lf 9664225296)) (node (lf 3246879176145877778452) (lf 103916399583387) (lf 1908965) (lf 12214255651)) (node (lf 35736342732817) (lf 1035945575865450695) (lf 1908945) (lf 1015872)) (node (lf 129204361732267) (lf 114912858316945) (lf 909407) (lf 129204361732267))) (node (node (lf 10671497359) (lf 12416622741) (lf 1810525) (lf 102264782405656)) (node (lf 50029859659795) (lf 68723839311917) (lf 127558852821190) (lf 117659421818926)) (node (lf 352291) (lf 1663051) (lf 134706483716275) (lf 128656685744206)) (node (lf 11611234445) (lf 119861130461395) (lf 3309861) (lf 11611234445))) (node (node (lf 6493974569610265067656) (lf 101167352037526) (lf 121510666272924) (lf 100066027552796)) (node (lf 121506840682651) (lf 35738222010401) (lf 61030211084363) (lf 12214599734)) (node (lf 10847144907794660253730) (lf 5436448781) (lf 66528306077785) (lf 126458467762266)) (node (lf 97318524510351) (lf 14564368533) (lf 3293509) (lf 97318524510351)))) (node (node (node (lf 1630345) (lf 11879702673) (lf 53332287348809) (lf 3252619)) (node (lf 47832447049751) (lf 101717040857240) (lf 63229100089443) (lf 10603749406)) (node (lf 18144022470681) (lf 47834058006599) (lf 7449960551) (lf 12483264570)) (node (lf 12416524455) (lf 114363102478534) (lf 68727731888189) (lf 128658296356966))) (node (node (lf 2885902347) (lf 133053122248883) (lf 67626206978131) (lf 9664462864)) (node (lf 119307817394313) (lf 103366643761306) (lf 61029942616163) (lf 14362001443)) (node (lf 53328528744465) (lf 5973352521) (lf 129757943038128) (lf 786499)) (node (lf 128654538801323) (lf 14027432081) (lf 3162371) (lf 128654538801323))) (node (node (lf 113810124972175) (lf 1499191) (lf 53332555816989) (lf 117657945423896)) (node (lf 102815008792731) (lf 103915929829532) (lf 127008761233574) (lf 15369355310)) (node (lf 10773348927599370633250) (lf 120410416455883) (lf 134156727763122) (lf 119861129461846)) (node (lf 12684992653) (lf 1744981) (lf 3244331) (lf 12684992653))) (node (node (lf 7674638256168252833928) (lf 31339772813337) (lf 6510338127) (lf 113260167282716)) (node (lf 8117288054694580748428) (lf 292768064666468384) (lf 130307900334283) (lf 128655075131446)) (node (lf 127005338443943) (lf 14832738507) (lf 66528238960696) (lf 14630748250)) (node (lf 792729753094504590) (lf 1761367) (lf 3162451) (lf 792729753094504590)))) (node (node (node (lf 1368215) (lf 1466419) (lf 66526426882073) (lf 83572547584016)) (node (lf 12282175639) (lf 67624059232307) (lf 128658297356515) (lf 10603986974)) (node (lf 18144022437905) (lf 13893181639) (lf 7449927727) (lf 14630469696)) (node (lf 12416524425) (lf 113813011087502) (lf 563017031416119388) (lf 133056611369066))) (node (node (lf 112710479126669) (lf 7852171315) (lf 4501428942933745811482) (lf 128652524994576)) (node (lf 7969822190145161576596) (lf 35738222026797) (lf 61029808136231) (lf 16241279011)) (node (lf 88521357631633) (lf 7047028745) (lf 64329148424243) (lf 983107)) (node (lf 3020251149) (lf 63227757764691) (lf 3350935) (lf 3020251149))) (node (node (lf 13892968591) (lf 279253416822489110) (lf 68725987057741) (lf 126454038577176)) (node (lf 102265185861787) (lf 4362592287) (lf 13282128667113555558440) (lf 11677925422)) (node (lf 1482925) (lf 119860593524939) (lf 68727597867123) (lf 126458199326806)) (node (lf 1433647) (lf 7852499029) (lf 3162419) (lf 1433647))) (node (node (lf 3422773267) (lf 66524816023607) (lf 6376087583) (lf 10469810204)) (node (lf 1302559) (lf 614467) (lf 129758144512202) (lf 12482773050)) (node (lf 12282355879) (lf 15906513101) (lf 8389615723) (lf 16241279072)) (node (lf 1450033) (lf 423386199232135190) (lf 3342691) (lf 1450033)))) (node (node (node (lf 10268844169) (lf 32439284424723) (lf 53332287234073) (lf 95667175669776)) (node (lf 14429708439) (lf 4501284810151336165402) (lf 860261) (lf 128653464518686)) (node (lf 53328528793617) (lf 127008023109831) (lf 15906709681) (lf 15435874368)) (node (lf 58827831877675) (lf 53331750412305) (lf 563013732344234044) (lf 16241361010))) (node (node (lf 25840603766799) (lf 12685058227) (lf 120960977617098) (lf 85772107743256)) (node (lf 1269787) (lf 68723570860077) (lf 128108608643271) (lf 102266258800686)) (node (lf 88521290514576) (lf 14564335817) (lf 549502933931933746) (lf 13825212494)) (node (lf 4094009357) (lf 120410953392339) (lf 3178789) (lf 4094009357))) (node (node (lf 2951695242168969052168) (lf 100617327796375) (lf 121510733455517) (lf 10201563160)) (node (lf 1286173) (lf 4228309039) (lf 15638012073) (lf 12214362166)) (node (lf 1368103) (lf 5436448843) (lf 112434528969722038816768052) (lf 14362312790)) (node (lf 4058562945784431853582) (lf 16443416787) (lf 3178821) (lf 4058562945784431853582))) (node (node (lf 117108525703317) (lf 35737953542169) (lf 53332555800657) (lf 133051376877596)) (node (lf 88521357582479) (lf 1679561) (lf 1941613) (lf 119859250413626)) (node (lf 1384489) (lf 61028331806795) (lf 8255332443) (lf 15436914790)) (node (lf 35737416605713) (lf 118761685926086) (lf 3244397) (lf 35737416605713))))) (node (node (node (node (lf 1171593) (lf 11879702701) (lf 118211594469526) (lf 3277173)) (node (lf 47830836387863) (lf 101717107974297) (lf 436900847076114464) (lf 100066161770526)) (node (lf 87971601760398) (lf 1876181) (lf 130307900154029) (lf 128655343566906)) (node (lf 3825541129) (lf 4058707078566841499662) (lf 114248065300118170422165562) (lf 1876088))) (node (node (lf 900812294652559497) (lf 133603213615283) (lf 119311374549144) (lf 113259361976336)) (node (lf 3246879176145877778440) (lf 102816351084699) (lf 1941733) (lf 12482723875)) (node (lf 53328528777233) (lf 1646665) (lf 1908913) (lf 13825065027)) (node (lf 129205167038635) (lf 14027448521) (lf 909375) (lf 129205167038635))) (node (node (lf 11745239183) (lf 16443187381) (lf 53332555817045) (lf 10201071640)) (node (lf 32437673615371) (lf 68723839311901) (lf 127558852821158) (lf 119858445107246)) (node (lf 417827) (lf 58829979639883) (lf 133605898215603) (lf 133054732320846)) (node (lf 15906218155) (lf 133055269994707) (lf 3326245) (lf 15906218155))) (node (node (lf 7674566190327676371080) (lf 100617260679318) (lf 121510263619740) (lf 102265050841116)) (node (lf 121506572230805) (lf 35737953509409) (lf 59930565173323) (lf 12214640694)) (node (lf 10847144912192706764834) (lf 7315628109) (lf 66528305946681) (lf 128657491050586)) (node (lf 97318524477583) (lf 16443482325) (lf 3342661) (lf 97318524477583)))) (node (node (node (lf 1237135) (lf 11879686289) (lf 66526963769431) (lf 3162491)) (node (lf 10671562903) (lf 101717040758936) (lf 106993846205060452603936802) (lf 113260301500446)) (node (lf 18144022470673) (lf 56630687948871) (lf 7449960527) (lf 548928)) (node (lf 15637749927) (lf 936862535504150670) (lf 68727329366109) (lf 133056342933606))) (node (node (lf 5033517067) (lf 133053390684339) (lf 51133398278171) (lf 9664503824)) (node (lf 119309428072601) (lf 102816283967642) (lf 57731273482311) (lf 14630469667)) (node (lf 53330676293657) (lf 7047094345) (lf 1990771) (lf 15435874371)) (node (lf 128655344107691) (lf 14027399313) (lf 3187075) (lf 128655344107691))) (node (node (lf 113811198713999) (lf 279253966913945638) (lf 68725718605853) (lf 119856968712216)) (node (lf 120407194837147) (lf 4362592315) (lf 1908841) (lf 126455514972206)) (node (lf 1417385) (lf 129206509478091) (lf 1099011914909499570) (lf 14362083414)) (node (lf 15906349229) (lf 6241853525) (lf 3326251) (lf 15906349229))) (node (node (lf 3422724115) (lf 66524279136309) (lf 6510338079) (lf 117658213859356)) (node (lf 8117414157133615939732) (lf 292768064398032928) (lf 130307900334251) (lf 133053121708086)) (node (lf 12282306727) (lf 15906480331) (lf 66528238829624) (lf 1876064)) (node (lf 96768768688270) (lf 423386749323591750) (lf 3293523) (lf 96768768688270)))) (node (node (node (lf 1630359) (lf 32439284441139) (lf 66526963769429) (lf 85771570872336)) (node (lf 14429659287) (lf 67624059232299) (lf 133056343867619) (lf 10604027934)) (node (lf 35736342749209) (lf 127008023060679) (lf 7449731119) (lf 786496)) (node (lf 15637881001) (lf 1712209) (lf 563017031416119356) (lf 15704457322))) (node (node (lf 112161729937549) (lf 3825639445) (lf 4501428942383386017818) (lf 133050571571216)) (node (lf 7969822186296669536392) (lf 35738222026781) (lf 495453140528414758) (lf 983075)) (node (lf 88521357598865) (lf 14027399367) (lf 67627683307571) (lf 1015875)) (node (lf 4094042157) (lf 63228026216531) (lf 3178773) (lf 4094042157))) (node (node (lf 113811198828687) (lf 101717107957927) (lf 53332555702301) (lf 128653061865496)) (node (lf 119857371906203) (lf 4228341815) (lf 13282196222757233557544) (lf 11677958190)) (node (lf 1876141) (lf 128656686547147) (lf 66528306159669) (lf 128657222615126)) (node (lf 61026184060971) (lf 7852433429) (lf 3277107) (lf 61026184060971))) (node (node (lf 5570453523) (lf 31339772715033) (lf 6376054863) (lf 15369207836)) (node (lf 34636696870935) (lf 680003) (lf 129758144512170) (lf 12482797626)) (node (lf 127005875364007) (lf 15906611405) (lf 8389615707) (lf 983136)) (node (lf 35737416622125) (lf 119311441748167) (lf 3211625) (lf 35737416622125)))) (node (node (node (lf 11342651529) (lf 63225878470707) (lf 66526963769369) (lf 100065222246416)) (node (lf 118209782210711) (lf 4501284809600976371738) (lf 893029) (lf 133051511095326)) (node (lf 53330676293663) (lf 14430101703) (lf 1941713) (lf 15704342592)) (node (lf 58827831894059) (lf 53331750395921) (lf 1007727) (lf 1015928))) (node (node (lf 43432789811215) (lf 12148170901) (lf 120960977617050) (lf 86871619387416)) (node (lf 32437673631771) (lf 68723570860061) (lf 128108608643239) (lf 11677466670)) (node (lf 88521290481808) (lf 15638077641) (lf 549502933931802674) (lf 13825253454)) (node (lf 7315365933) (lf 133605092925651) (lf 3195173) (lf 7315365933))) (node (node (lf 114910844559501) (lf 828762948696850582) (lf 121510733389981) (lf 86871887822876)) (node (lf 3394471143134332141588) (lf 4228309023) (lf 1049465172316979368) (lf 113261912113206)) (node (lf 30239724216359) (lf 6241755211) (lf 112434676543674628493180980) (lf 14630518874)) (node (lf 4058562945784431820814) (lf 14295916693) (lf 3195205) (lf 4058562945784431820814))) (node (node (lf 116560313385109) (lf 66524816023605) (lf 53332555800609) (lf 10469965852)) (node (lf 87421577519247) (lf 1745097) (lf 68726792478765) (lf 12483035194)) (node (lf 3288670247) (lf 61028331806791) (lf 8255332411) (lf 15705350250)) (node (lf 35737416572945) (lf 972895731106496662) (lf 3309933) (lf 35737416572945))))) (node (node (node (node (lf 1237129) (lf 97318524493969) (lf 1777753) (lf 3309941)) (node (lf 47832447000599) (lf 101717107875993) (lf 436900846807679008) (lf 102265185058846)) (node (lf 87421510402190) (lf 125358554317000) (lf 15906480301) (lf 133053390143546)) (node (lf 7046897705) (lf 4058707078566841466894) (lf 68727732084829) (lf 1015909))) (node (node (lf 2885787659) (lf 133603213631667) (lf 119311240331416) (lf 117657408552976)) (node (lf 119307817394327) (lf 103366643826858) (lf 2007269) (lf 524323)) (node (lf 53330676293661) (lf 5436416071) (lf 15638077617) (lf 14362001475)) (node (lf 129205167055019) (lf 114912858284177) (lf 778303) (lf 129205167055019))) (node (node (lf 13892722831) (lf 16443220149) (lf 53332555817037) (lf 10201096216)) (node (lf 50029859659787) (lf 103916399665309) (lf 1044962122311188646) (lf 11677728814)) (node (lf 811043) (lf 99740291179273090748661770) (lf 134156727894226) (lf 13825409102)) (node (lf 12685025453) (lf 133055538430163) (lf 3162407) (lf 12685025453))) (node (node (lf 7674638247921714299016) (lf 1515577) (lf 6510338139) (lf 10469507100)) (node (lf 103914386186381) (lf 292768064666533936) (lf 4501501009324950700106) (lf 15369420854)) (node (lf 100617059377319) (lf 6241755149) (lf 66527500640313) (lf 133055537627226)) (node (lf 792729753094504590) (lf 16443416725) (lf 3162443) (lf 792729753094504590)))) (node (node (node (lf 1368207) (lf 11879653521) (lf 53332287348761) (lf 3187075)) (node (lf 100615985504407) (lf 101716906541208) (lf 106994141370980030466244642) (lf 117658348077086)) (node (lf 35736342749213) (lf 118211393167559) (lf 7449960495) (lf 13825065024)) (node (lf 12416589993) (lf 114363102478478) (lf 68727329366077) (lf 15436021862))) (node (node (lf 42333143965709) (lf 1482805) (lf 4501428942933745877066) (lf 15369109520)) (node (lf 6789122479188201341064) (lf 1548349) (lf 61029942616103) (lf 786467)) (node (lf 53330676293649) (lf 7047159881) (lf 67627817787475) (lf 15704342595)) (node (lf 3288703019) (lf 941365585509941392) (lf 3285391) (lf 3288703019))) (node (node (lf 11745353871) (lf 279253966913945622) (lf 68725987057749) (lf 10201333784)) (node (lf 120409073885339) (lf 4362592311) (lf 66527500755017) (lf 128654538260526)) (node (lf 1482921) (lf 129207314784459) (lf 133605831098546) (lf 14362124374)) (node (lf 15906218125) (lf 7852466261) (lf 3211569) (lf 15906218125))) (node (node (lf 3422740499) (lf 35737953558569) (lf 6376087639) (lf 119857237147676)) (node (lf 8117414155484147122316) (lf 292766964886405152) (lf 130307900137643) (lf 12214796342)) (node (lf 127005875314855) (lf 13758980237) (lf 66527433523256) (lf 15435874400)) (node (lf 96768768655502) (lf 423386749323591702) (lf 3318163) (lf 96768768655502)))) (node (node (node (lf 1630375) (lf 63225610018867) (lf 53332287332377) (lf 86871082516496)) (node (lf 118209782161559) (lf 4501284810151336230954) (lf 133056612303075) (lf 15369224222)) (node (lf 53328528793625) (lf 14430052551) (lf 13503516619794991923246) (lf 827456)) (node (lf 8560118009301034123400) (lf 53331750412365) (lf 563017031415988284) (lf 15704490090))) (node (node (lf 112161730035853) (lf 7852236853) (lf 121510733439179) (lf 9664659472)) (node (lf 7969822190145161576584) (lf 68723839311931) (lf 495453140528185382) (lf 1015843)) (node (lf 88521223381137) (lf 14564270279) (lf 63228563054643) (lf 117661569302606)) (node (lf 3288702989) (lf 102157552558725185994768402) (lf 3277077) (lf 3288702989))) (node (node (lf 1187857) (lf 101717107957911) (lf 68725987057693) (lf 133051108442136)) (node (lf 119859250954395) (lf 4228341807) (lf 15638257865) (lf 102266795671606)) (node (lf 1876149) (lf 128657491853515) (lf 68727597867093) (lf 133055269191766)) (node (lf 61026184060967) (lf 14564368595) (lf 3309875) (lf 61026184060967))) (node (node (lf 10182981059645553156114) (lf 66524279136297) (lf 6376054815) (lf 126454307012636)) (node (lf 88521357615255) (lf 811075) (lf 129758144315562) (lf 113262180548666)) (node (lf 15503581351) (lf 15906480269) (lf 8389615675) (lf 1015904)) (node (lf 35737416622121) (lf 119311441748119) (lf 3309929) (lf 35737416622121)))) (node (node (node (lf 92919001391241) (lf 92487031319405306755432466) (lf 119311441764505) (lf 102264245534736)) (node (lf 14429905047) (lf 103916399648939) (lf 958565) (lf 10604183582)) (node (lf 35736342732825) (lf 15503843527) (lf 1941681) (lf 16241279040)) (node (lf 90068884478223274941366282) (lf 53331750363153) (lf 1007711) (lf 90068884478223274941366282))) (node (node (lf 43433863553039) (lf 16443154611) (lf 120960977551514) (lf 95667712540696)) (node (lf 50031738724379) (lf 35738221977629) (lf 128108608413863) (lf 11677491246)) (node (lf 88521156264080) (lf 15638143177) (lf 549502383035138098) (lf 15369617486)) (node (lf 11879686315) (lf 133605361361107) (lf 3227941) (lf 11879686315))) (node (node (lf 97317584773257) (lf 101167352135846) (lf 121510666338508) (lf 10469269532)) (node (lf 3394471143134332141580) (lf 4228243487) (lf 1925227) (lf 117659958689846)) (node (lf 56628540153895) (lf 6241787981) (lf 134706483601589) (lf 14630559834)) (node (lf 4058562945234340462606) (lf 14832836821) (lf 3227973) (lf 4058562945234340462606))) (node (node (lf 116560313417877) (lf 35737953443865) (lf 53332287299617) (lf 10469998620)) (node (lf 720663361889681550) (lf 1876169) (lf 13429720636300764741676) (lf 12483076154)) (node (lf 3825541159) (lf 61028197556295) (lf 8255266907) (lf 16241279077)) (node (lf 11215841098488869093392) (lf 118761685926038) (lf 3211631) (lf 11215841098488869093392))))) (node (node (node (node (lf 1368201) (lf 11879702697) (lf 53332287348821) (lf 3342709)) (node (lf 30238650327059) (lf 101717040857256) (lf 1859683) (lf 10603724830)) (node (lf 1318945) (lf 1630279) (lf 1067481769849749676) (lf 12483231802)) (node (lf 11879653543) (lf 4058707078016750108686) (lf 68727732084797) (lf 1876092))) (node (node (lf 5033287691) (lf 102266796671155) (lf 1794139) (lf 119856431841296)) (node (lf 101715631349897) (lf 103366643826842) (lf 1892455) (lf 13825064995)) (node (lf 35736342700049) (lf 5973286983) (lf 1712305) (lf 14630469699)) (node (lf 102266259734699) (lf 14027448465) (lf 67077592039486) (lf 102266259734699))) (node (node (lf 96217938927759) (lf 9002857885867424759956) (lf 68725987057755) (lf 113259898847256)) (node (lf 50031738740763) (lf 103916399599773) (lf 127558852591782) (lf 11677769774)) (node (lf 434217) (lf 99740291233316286277107722) (lf 134156727894194) (lf 13825441870)) (node (lf 15906250925) (lf 133055538446547) (lf 3211559) (lf 15906250925))) (node (node (lf 7674638256168252850312) (lf 35737953558581) (lf 6510338135) (lf 10469531676)) (node (lf 121508719763613) (lf 292768064666533920) (lf 4501501008774590709802) (lf 126456051843126)) (node (lf 11745435815) (lf 14027432139) (lf 66528238960728) (lf 14630715482)) (node (lf 96768768688294) (lf 9003002018649834406036) (lf 3342667) (lf 96768768688294)))) (node (node (node (lf 1630351) (lf 797232803100295312) (lf 66526426882121) (lf 3219847)) (node (lf 118208171548823) (lf 1531963) (lf 133606435250403) (lf 119857371365406)) (node (lf 53328528793629) (lf 127007486189767) (lf 7449927759) (lf 14362001472)) (node (lf 15637815465) (lf 114363102445710) (lf 68727329235005) (lf 15436054630))) (node (node (lf 95118293082253) (lf 4094074931) (lf 4501428942933745877018) (lf 126453501706256)) (node (lf 7969714099905612644488) (lf 35738222026805) (lf 57731273252903) (lf 15435874339)) (node (lf 88521357631641) (lf 5973286921) (lf 67627817787443) (lf 16241279043)) (node (lf 4094009387) (lf 1728595) (lf 3293443) (lf 4094009387))) (node (node (lf 13892837519) (lf 279253966913847318) (lf 53332555767837) (lf 15369175064)) (node (lf 120409073901723) (lf 4362592303) (lf 66527500754985) (lf 133052584837166)) (node (lf 1876137) (lf 129207314800843) (lf 2007157) (lf 15369683030)) (node (lf 8707709976289488486540) (lf 5973385237) (lf 3244337) (lf 8707709976289488486540))) (node (node (lf 5570224147) (lf 35737953558553) (lf 6376087631) (lf 10469769244)) (node (lf 8117414157133615890572) (lf 581699) (lf 129207851638955) (lf 12214829110)) (node (lf 15503532199) (lf 14832771277) (lf 8389615731) (lf 15704342624)) (node (lf 96218677297294) (lf 423386749323493398) (lf 3162467) (lf 96218677297294)))) (node (node (node (lf 891803995751956616) (lf 63225878454323) (lf 66526963769417) (lf 9663963152)) (node (lf 12282224791) (lf 4501284810151336230938) (lf 827491) (lf 126454441230366)) (node (lf 35736342749201) (lf 15503794375) (lf 1941737) (lf 1876032)) (node (lf 1400875) (lf 53331750412361) (lf 563017030879117372) (lf 16241328242))) (node (node (lf 1171471) (lf 12416622771) (lf 120410684874907) (lf 9664692240)) (node (lf 7969822190145161560200) (lf 68723570860085) (lf 495452590436827174) (lf 100067235512366)) (node (lf 88521290514584) (lf 15638012103) (lf 549502933931933778) (lf 119860592590926)) (node (lf 7315267629) (lf 102158438020455122562727954) (lf 3293461) (lf 7315267629))) (node (node (lf 2951695242168969052172) (lf 101717107859607) (lf 68725718491165) (lf 10201530392)) (node (lf 119859250970779) (lf 4228341791) (lf 15638257833) (lf 12214337590)) (node (lf 125356406571176) (lf 1679437) (lf 68727597867061) (lf 14362280022)) (node (lf 4058562945784431853606) (lf 14832804051) (lf 3350935) (lf 4058562945784431853606))) (node (node (lf 99516339658901) (lf 66524279136281) (lf 6375989279) (lf 128653330300956)) (node (lf 88521357615247) (lf 11953940565911115726914) (lf 129207784521898) (lf 117660227125306)) (node (lf 15503646887) (lf 1695823) (lf 8255332459) (lf 15435874405)) (node (lf 35737416622097) (lf 118211661586583) (lf 3342697) (lf 35737416622097)))) (node (node (node (lf 110511187435657) (lf 102816619602099) (lf 119311441666201) (lf 9664200720)) (node (lf 1253401) (lf 103916399648923) (lf 1876195) (lf 10604216350)) (node (lf 53328528777241) (lf 15503909063) (lf 15906513073) (lf 983104)) (node (lf 102816082665643) (lf 14027448525) (lf 1007679) (lf 102816082665643))) (node (node (lf 43433863667727) (lf 12685090997) (lf 120410617757850) (lf 100065759117336)) (node (lf 32437673615379) (lf 68723839311925) (lf 127008828350631) (lf 113261375242286)) (node (lf 319523) (lf 8560262142083443769480) (lf 134706483716307) (lf 126457662455886)) (node (lf 12684992683) (lf 133605361377491) (lf 3260709) (lf 12684992683))) (node (node (lf 114910844690577) (lf 101167352135830) (lf 121510666338460) (lf 95667980976156)) (node (lf 103914654638235) (lf 35738222010417) (lf 61030211084387) (lf 119858981978166)) (node (lf 56628540203047) (lf 7315529805) (lf 134705476960436) (lf 15369715802)) (node (lf 97318524510375) (lf 16443449557) (lf 3260741) (lf 97318524510375))) (node (node (lf 1237015) (lf 66524816023593) (lf 436900847076180048) (lf 10603487262)) (node (lf 87971601793174) (lf 1745101) (lf 15906726093) (lf 15369453626)) (node (lf 3825606697) (lf 52232104501263) (lf 8255266875) (lf 16242221170)) (node (lf 11215908654132547092496) (lf 972895731106496662) (lf 3285391) (lf 11215908654132547092496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc123cec3bf07f1 0x24c200479f8672 0x1e8e01c81d88f43 0x12da3d2c1f705d5) (w 0x106c32847a782be 0xa9a3d4c78d0eda 0x9c42b447ab8172 0x1ebe19c84248f5b)) (q (w 0x10023d8c48f0981 0x1ed61c787b38016 0xb2c36281a50df5 0x107c18247b7859e) (w 0xb3c16686b6883f 0x1eee14082ea8f73 0x46c3dec46b0909 0x1f062c085a68f7f))) (q (q (w 0x92a3e1c00d071d 0xe423e2c2cd04e2 0xd3c21c47c78016 0x1f2e132825e8f93) (w 0x1e7a3e6c00b071d 0x1f461c787cf86ce 0xc123e9c12d0909 0xe321d0c3a1074a)) (q (w 0x4c08147d5801e 0x1f660d281ee8faf 0x5c413047db82e2 0x12123efc0910fbb) (w 0x102c2b547e18726 0x12dc0ac82628fc7 0x1f9e26585668fcb 0x1a1a3f4c2d50d75)))) (q (q (q (w 0x1be23f5c6d705b6 0x1b523f6c57d0afe 0x1d223f7c2cb059a 0x1d6a3f8c46508ce) (w 0x1fce3f8874b08da 0x1a3a3e8c7d10721 0x1a423fac46508d6 0x1fd63fa875b08e2)) (q (w 0x1fde08d81170c51 0x1fe616782cb0d71 0x19aa3fdc40b0909 0x1d243248449025e) (w 0x1214241840b0836 0x5d426347fd820e 0x174630685d08fff 0x136a400c09b0209))) (q (q (w 0xb92401c337097a 0x90c2af4805856a 0xccc19c8400900f 0x202e1cf83049013) (w 0x89a3d5c2ad0f55 0xad4173480d846e 0xf543e7480f8236 0x204e0b984c29023)) (q (w 0x40240ac2d105d1 0x14c36d481780a6 0xa1405648198d6e 0x207616582e89037) (w 0x1a1240fc46b0905 0x15cc384482185a6 0x16c42f148238df2 0xe22412c5c305ee))))) (q (q (q (q (w 0x107420f48278632 0x11a4239874a883f 0x1c4c233870e9053 0x1b0423386c49057) (w 0x1a2c23a8734905b 0x11dc239868c905f 0x11943af482f905e 0x84414b48318ed6)) (q (w 0xb2c16b86869067 0x1b741388756906b 0x5cc13148378e1e 0x1b7420586ec9073) (w 0x9c43b9483b8dc2 0x20fe370883d8e26 0x1652420c05303d5 0x16b42e948438ade))) (q (q (w 0x55a2d6c5bf043a 0x176417b48458e9e 0x21263c38156908f 0x16c60a485b10b85) (w 0x8ce17b82330bc6 0x1a422e1c2cd0d05 0x151a425c47508ce 0x213e24f884d894a)) (q (w 0x1bda428c0cf0209 0x79a429c6fb08ce 0xb6435d4855834a 0x1c3436b805310af) (w 0xb3c166881890b3 0x69427a485990b2 0x1c4c16686e090b7 0x217e029810490bb)))) (q (q (q (w 0x120a430c48f09e5 0xecc217486388ce 0x5a426b84c690cb 0x1c0c2c0876290cf) (w 0xb5c35c47ed8fda 0xb5434248698d02 0x131a434c86905ba 0x5cc0f7486b82e6)) (q (w 0x1a5c287868a90db 0x1a2c285869890df 0x1a6c112868490e3 0x21ce34f856f0aea) (w 0x21d615a82b30cf9 0x1b4a43bc56f0b4d 0x1e5243cc65f0586 0x1c3243dc6770586))) (q (q (w 0x21fe35d887d8a26 0x220634382cf0d01 0x220416882dd0d75 0x220e16882ea9103) (w 0x221639a850f0ea1 0x212c3a5846b0d19 0x1db423586969097 0x1a6c2448698910f)) (q (w 0x222e244876e9113 0x2236444846b0ee2 0x223e34a846b0ed5 0x224624f84a50a89) (w 0x14a2449c2dd03b5 0x1b42282c39f0a0a 0x1dba44ac6c10816 0x226636288978a1a)))))) (q (q (q (q (q (w 0x19bc3ba844b0eb5 0x227626a833e9137 0x227e0df81cb09e9 0x93a450c5510ad5) (w 0xc741c748a3810a 0x229e16182e6914b 0x22a615d819b0531 0xa26145814d0511)) (q (w 0xa2e1a083af087d 0xa5a455c4110ad5 0x4bc07f48ad8436 0xa1a458c08f115f) (w 0x83a459c14b02a2 0xc6c00b420f831a 0x1b7c0af8760916b 0x22e620d856a916f))) (q (q (w 0xe3a45dc193067d 0x128c28348bd8726 0x8dc11f82a68a0f 0x16840cd81dc917f) (w 0x11bc3ad48c18b4a 0x154434e48c38e72 0x231e040824e918b 0x23263c982710e35)) (q (w 0x2462c8c50d3d 0x9422d4c5ab0b52 0x9dc45c45ab8422 0x232e009838e9173) (w 0x93a466c5510a75 0x6f40d548cf84de 0x234e1eb846291a3 0xb9a46ac2110499)))) (q (q (q (w 0x236615388d7855a 0xbaa46dc159049d 0x9c432b48dd83e2 0x122427348df84de) (w 0x1adc13886ba91c3 0x1dc4234874291c7 0x1b8423486da91cb 0x1dcc234874491cf)) (q (w 0x1d1c234877491d3 0x23b6067843a91d7 0x230c23284690e6d 0x23be13b856a9187) (w 0xa6a478c3a30609 0x23ce2d2859d0436 0x13c247ac15f03b9 0x127c24948f7869e))) (q (q (w 0x23e602781028927 0x1cd247dc34f0721 0xd3c47ec73908ce 0xbaa47fc8290fe6) (w 0x11ac345490184e2 0x11dc348490388d2 0xd3c481c9030e72 0x540f649058fea)) (q (w 0x242615982e6920f 0x6940f5490b8b4a 0x243e10d824a921b 0x1932488c19711e5) (w 0x1a1a489c63b08d6 0x11ac341491584e2 0x20a447e49178dc2 0x16942d088f49053))))) (q (q (q (q (w 0x24660af81da91fb 0x9dc48dc0810499 0x1b142358680923b 0x1dbc2358698923f) (w 0x6fc0e281ea9243 0x24960c381ea9247 0x762493c3a3071d 0x239a494c5a50b42)) (q (w 0x11a437d492b809e 0x13c461492d8dea 0x1db4234873e925f 0x9c4234870c9263) (w 0x17a2499c8e9107a 0x24d62ec85e98c1a 0x179249bc54f0ad5 0x21412645e58c1a))) (q (q (w 0x24ee2a887469273 0x15b249ec34f087d 0x10442b6493f8996 0x250e2a785689283) (w 0x4124a2c2770e3d 0x10024a3c04f0022 0x10dc0824949861a 0x1c3423487129297)) (q (w 0x253e1df843e929b 0x19924a8c3190721 0x5420149538576 0xc124abc01112ab) (w 0x14c1c6495987ba 0x2576186838892b7 0x10024afc04f0e19 0xcd41fe4961802a)))) (q (q (q (w 0x2046408840092c7 0x100a4b2c4030e1d 0x119438949678636 0x259c41549698e22) (w 0xff24b4c969086e 0x25a44a6496b886e 0x25b6264871892d3 0x1c4c23581050d0d)) (q (w 0x154429b496992d2 0x25c6470871892df 0x1c4c235895f0d0d 0xa324b4c96906ee) (w 0x25a44a649738296 0x25a64508720929b 0xe424bac3690875 0x11ac386868712be))) (q (q (w 0x25364a6871308d2 0x1c324bbc3d70609 0x253438984690636 0x264343494d9056) (w 0x25364a6871308d6 0x20aa4bcc2110555 0x14c1c8482b929a 0x25ee122855e929b)) (q (w 0x98a4bec4870a8d 0x894155497f844a 0x209641281489303 0x260e35f84730d81) (w 0x26163a480bd0cd5 0x1b0a4c3c5a505d5 0x19424c4c6c108da 0x127c248498b82be))))))) (q (q (q (q (q (q (w 0x53c01083048923 0x1d04234876e8043 0x1afc23486c4931b 0x117c17f8460931f) (w 0x26461df83fc88bf 0x15124c9c41f0f41 0xef421d899587c6 0x2666159881c932f)) (q (w 0xe224cdc59f05cd 0x1034240499d869e 0x258c201499f8b3a 0x1b44471824c92c7) (w 0x16b40a449a18d6e 0x268e118852f0b5b 0x12024d2c59d07d9 0x25d421f49a78882))) (q (q (w 0x26a6112854c92eb 0xa5a25fc4bf0925 0x169a4d5c2d7056a 0xccc26349ad88ca) (w 0x33c153433b8676 0x26c63dc85a6935f 0x33c21f84ef0555 0x26d606384309367)) (q (w 0xb8624082e10ad5 0xa924dbc34309cd 0x12124dcc23d048a 0x10341f749bb8732) (w 0xee41a849bd8106 0xc6420149bf860a 0x15cc22384309383 0x249649281ee9387)))) (q (q (q (w 0x169a3eac7d50711 0x4cc08149c58a26 0x27260458049138f 0x4124e5c2250a8d) (w 0x32408049cd812e 0x4024e7c0490262 0x14040ab49d18196 0xfba4eac55d13a7)) (q (w 0x276631e89d7810a 0x15224edc07f07dd 0xe4c1c049dd91aa 0x278615682a893bf) (w 0x12024f1c08907dd 0x278c34049e58892 0x27a62b986d293cf 0x135c26149eb8b4e))) (q (q (w 0x27be1cb848493db 0x18624f8c4470901 0x45431e49f38732 0x27de18583ee93eb) (w 0x12024fcc4470b21 0x1a0408789fb88aa 0x143c2d349fd8cbe 0x1b4a500c6cb13ff)) (q (w 0x27e43694a03888e 0xa141304a058a9e 0x27a45024a0782d6 0x178e2f182f6940b) (w 0x1b4c504c5750b4d 0x283600c80ac9417 0x1ada507c2db0d6d 0x5bc4f64a1193c6))))) (q (q (q (q (w 0x54261416f82ae 0x52c4ea49ed8982 0x123c2a2855d02de 0x284e08d89f093ab) (w 0x15cc2a784f913f1 0xb6c48d4a158da6 0x285e09582e69237 0x169a50cc3930905)) (q (w 0x111c23f4a1b8ae6 0x287e08c8480943b 0x26c635d846f1361 0x143c35d87b913d5) (w 0x41c24049eb88de 0x4344cd4a2181fe 0x45408186809337 0x18f42238481020e))) (q (q (w 0xff4007841d0d8a 0xff2511c09d0806 0x1afa512c3f90026 0x1a0404c89671362) (w 0x288c35b82771236 0x1b4420e863d0ae6 0x28941ef85490422 0x2894362840508ca)) (q (w 0xc1c1c983889363 0x285650a86c49447 0x274a513c12b0901 0x1aea4e9c091140e) (w 0x1b244e9863d144e 0x1b0c4c486c5088e 0x26c450a85490442 0x31c4d549d38d86)))) (q (q (q (w 0x28561c9847e9357 0x27ac35f4a298faa 0x274c36284471452 0x1b2c36189b11312) (w 0x1b144d888949313 0x1f1a4c4c6c31312 0x28723e3c9670636 0xe4c36287c7112a)) (q (w 0x168428786bf0faa 0x1b4c36186cb1312 0x151450286c49313 0x13e4361898909d2) (w 0x26c609284809313 0x1b14233865f0d76 0x1b1451286c1112a 0x10e4220845907ba))) (q (q (w 0x282435c49d39312 0x287608d82e693d7 0x33c066868110f2 0x1aec47187b9044e) (w 0x1ae43fc8a0a9453 0x1b4435d8a29044a 0x1b142ae86cb0a1e 0x1afc1ef8a251306)) (q (w 0xd3c2a2854d132e 0x26264c489d309d2 0x11044ec808b1441 0x278c34080cf0876) (w 0x27544c449d38d6e 0x12434049898d92 0x4c13049d58c32 0xc12505c01513b3)))))) (q (q (q (q (q (w 0x1b244c48a2189fe 0x28ae20284809313 0x974516c01104bd 0x28c604183ee945f) (w 0x15142a6823d0abd 0x10ba51ac48f1467 0x46c3404a37818e 0x111c2328a149473)) (q (w 0x1afc18583ea9477 0x1b0444a8a3b0faa 0x13fc36983050776 0x1b2c4c483af0d92) (w 0x10b251ec6c508ca 0x111c2164a3f88ca 0x28f41a086d30ae6 0x1b144c483af08ca))) (q (q (w 0x1b0c1de8a20947b 0x28864c486c9147a 0xbdc2f7860d0bb1 0x17842f686048bb3) (w 0x98251ec2f70ab6 0x22542404a41831a 0x291600982629487 0x130a523c1a709ed)) (q (w 0x177417b4a4982da 0x292e26589ec8bbb 0x1322526c31d0991 0x293e247831d0f86) (w 0x55c1118351148d 0x291e24789ed09ae 0x293c36288951475 0x1b0c2a38a470da6)))) (q (q (q (w 0xc141de83bb07b2 0x2624364850109fe 0x28fa4c4ca21091e 0x10ba510c573088e) (w 0x111c2414a3b8172 0x27d64fa8680947f 0x1862523c4651435 0x18a527c6bb025a)) (q (w 0x2542124a518032 0xbda529c3f90806 0xd3421c4a558bc2 0x15cc23885a694af) (w 0x15244038a2e94b3 0x4b44ea4a5b844a 0xe7c3ea49d58236 0x297636483050696))) (q (q (w 0x26452fc0410205 0x4b4340861914c3 0x26b2531c1070236 0x296c3fc49ad8a1e) (w 0x1afc35d89ad0f72 0x1b2c2b986c514ba 0x26ea52dc6d30d92 0xec1c24a5d8232)) (q (w 0x11045158a2494cb 0x1b1422d865f024a 0x1b0c1a686bb0872 0x263c364830514b6) (w 0x1b24182834d0f8e 0xbda515ca5b0d86 0x260c5214935926a 0x1aec0928a2b0faa))))) (q (q (q (q (w 0x116c1b7865f0d8a 0x1b0c1a684390882 0x260e364830514b6 0x27aa515c11b0d75) (w 0x27ae27a843f0546 0x10c24dac5811369 0x3b252dc581017a 0x8943dc4a678066)) (q (w 0x1aec4d68a698ff2 0x26b62b986cb0d8a 0x29ae07f800b0201 0x25c0814a6d8192) (w 0xa52538c04f14df 0x23e2539c4f5032e 0x29de0978a758116 0x3840824a798c7a))) (q (q (w 0x29ee04b804f0206 0x1adc471893914f1 0x844360846114f6 0x118635d8a690d7e) (w 0x1aec32f812513e1 0x29e609589f09273 0xf9c49c80790c7a 0x1aec509868108c2)) (q (w 0xbfc4d686c5112a 0x152421386d11306 0xd4427843e78da6 0x13f40dd859488c3) (w 0xbdc2f085ed0bf6 0x1afc23f8397072a 0x15cc26e86c70d7a 0x4bc06a45e1888e)))) (q (q (q (w 0x13c04b80b1020a 0xa044d486810c7a 0x99435d88e31426 0x153c21385410ad6) (w 0x23450986808a83 0x238c140825f0c7a 0x15042b582650d76 0x1b1444a8a050bc2)) (q (w 0xf9c2a783e50da6 0xf9636889830792 0x272430c812d13e1 0x108c35d8a130d02) (w 0x10144d686bf0d8a 0xf941ef85490da6 0x26c3dc43e59306 0x29e435d43e79102))) (q (q (w 0x2894202841f0c7a 0x1b144c182ff0d92 0x283c34043e587ca 0x15061ef8a248847) (w 0x274a1f2c3e50da5 0x169c2ba86b9044a 0x1786361850f0616 0x166c1518a730d71)) (q (w 0x13d44f5843f10f2 0x1afc3e4834f08b2 0x1b4c35d8a690bc2 0x152410886c5112a) (w 0x1b0c36589831312 0x1fe249cc6c107ca 0x14a24d6c881019e 0x71408d84db0fc2)))))))) (q (q (q (q (q (q (q (w 0x33416486810296 0x13bc35c82a51366 0x17842d3854d0aea 0x143c36989890d92) (w 0x1b0c35d89ad0d96 0x1afc362889507ca 0xf8c21c843b0f92 0x1b0c4c189390aba)) (q (w 0x1f1a2f0c6c107ca 0x8945144939869e 0x169c2ba86b90446 0x289428783dd0876) (w 0x29a436986cb0d7e 0xf7451249b38d76 0x15244d987c913a7 0x1b0c2f086c50da2))) (q (q (w 0x17842a0898307ca 0x24e436143e59306 0x263c41686c508ca 0x22543f343e587ca) (w 0x153c51286d113da 0x1506362854507be 0x15022f0c31907f1 0x1b2451983e5091e)) (q (w 0xb9a1f2c3e5091e 0x5413145418502 0x26ce18383849307 0x200a4f5c26f05d5) (w 0x129440348038942 0x157e252855e900f 0x1fd226dc4a109b5 0xf8c4bd492f925e)))) (q (q (q (w 0x6760a0819c92f7 0x156a268c49909a1 0xbc41a3455b893a 0xd161788344868f) (w 0x1562269c49909a5 0x50c10e4559893a 0x13f624d84fc843b 0xed21dbc2f3076d)) (q (w 0x4fc0b143b585e6 0x58609f816082c7 0x1232245c1450915 0x24ac48b4145828a) (w 0x24ae0488a06891b 0x20124e1c4651385 0x15d445448058596 0x268e24e89a29153))) (q (q (w 0x203a3f8c7f10ff9 0xb6c48e47fd85a2 0x281616d824c901f 0x1212503c46707dd) (w 0x11dc4dd4a0f88d2 0x28a623289f09427 0x10ba4dec46b1379 0x11dc5324a7388ca)) (q (w 0x275e20689d694cb 0x522000c5af0001 0x16ec0a445af8b72 0x16ee2de81488b73) (w 0x5222dec5bf0291 0x176c17b41498b82 0xbde2ef82f68b7f 0x14522e0c5fd0a29))))) (q (q (q (q (w 0x182c2c145158c02 0x176e30685ee8b07 0x160a2e2c60d0b89 0x183c2dc45838c1a) (w 0x16fe30785be8b73 0x17722ddc6090b75 0x17fc2de45dd8c12 0xbde2ff82f68b7b)) (q (w 0x17aa2dbc5ed0b6d 0x17b400045df8bda 0x17ae2f68a548003 0x122a2e5c5d70b95) (w 0xbd40a2448b85ea 0x122e24b848a828b 0x12520a2c4970289 0x62c4014495893e))) (q (q (w 0x17b6252897a8baf 0x268a2f7c2d51151 0x11c44da45fd8286 0x180608c8a128bff) (w 0x5ba304c47513c5 0x5dc113416f8946 0x183618f83c08c17 0x169a307c00d04c5)) (q (w 0x15f42d348038a12 0x133426788249153 0xa9c0df81a892f7 0x1eac21749a38556) (w 0xad440e47ab8b2a 0x278e1a18432936b 0xfb2000c0010ba9 0x2141f64a138112)))) (q (q (q (w 0x29e61a487d494ab 0x265253dc3af0a95 0xf642a6499587ae 0x2245024a7d8a8e) (w 0x22a628588a894ff 0xe22540c50b0b4d 0x15c42d34a8386aa 0x2a1e16085b0950b)) (q (w 0x982544ca810d99 0xb0c1744a8b82ee 0x2a3e15a82e8951b 0x25f2548c3af0a91) (w 0x8443e5497d8422 0x20c4d285a68f97 0x2a5618f84029527 0xfb254bc4870a6d))) (q (q (w 0x40254cc4110106 0x15e42d34a9b809e 0x2a7e2f585f4953b 0x17ee27e85eb0bf5) (w 0x17cc2684aa18376 0x10f2552c5b91547 0xebc1f54aa7869e 0x2aae21b87d49553)) (q (w 0xff2556c0990205 0x3c2014aaf875e 0x2ace36481569563 0x11fa55ac4910a89) (w 0x2ade2d3842d06f2 0x2ada55cc18509a1 0x23c1fe4abb8766 0x2afe243853c957b)))))) (q (q (q (q (q (w 0xfe2560c3af0859 0x6ec27e4ac3878a 0x13f2562c5911086 0x135426044fd8bf2) (w 0xb844214ac78626 0xb8635d86d30aa2 0x2b12564c4870a71 0xe542eec5dd0bf2)) (q (w 0x120c28586bd0d8e 0x1aec3698a630aa2 0x1b4444a84170826 0x298c24045f9953a) (w 0x2aec3608ac58d76 0x2b1a2fcca030bf2 0x23c2004abb891e 0x2b36141825e9597))) (q (q (w 0x1b2c3d0c31f0f41 0x106c31e85a70a1e 0x1b4444a8acf880a 0x298e53186ba95a3) (w 0x262417d8a351401 0xebc2fc86cf0d92 0x2b4e5448ad1156e 0x11844ff848f0d95)) (q (w 0x109c1bb83e505f2 0x2a2455b83af0d9e 0x17e656885f915a6 0x100255bc48f09e1) (w 0x280c2fc4ad1812a 0xd741ad83808bf3 0xfbc03783b69407 0x13543d8406f87d6)))) (q (q (q (w 0xdac1a94ad39312 0xc1c5548a3295ab 0x1b244c48ad305f6 0x1b3424788950d82) (w 0x24d40374ad78a16 0xf9249ac37b072e 0x2b663648305077a 0x2b6426a83170f61)) (q (w 0x1b3456b8ab7069a 0x32c21d4ad78a16 0x159c55c856a95b7 0x2b762df85f31573) (w 0x2a2a56fc8950909 0x2b72570c3ef00fe 0x9944718ae10612 0x1b2c35e86c70ad6))) (q (q (w 0x154422888950d82 0x2b5c36986d10d9e 0x27fc36585a70d86 0x2b6c34048e38bf2) (w 0x238c22686d295af 0x14dc03983b491c7 0x154456e43b58a72 0xefc55d83e495b7)) (q (w 0x13fc1a684f09577 0xc7c4ab84c695c3 0x18641d4852895c7 0x1a040d38601037a) (w 0x13d421e80cb019a 0xee418284ff069a 0xc8c2b384cb15c6 0x11442a8865f15b6))))) (q (q (q (q (w 0x1af436386c908aa 0x1b3455d86cf0882 0x1b0c28786cb0a16 0x17e436886d3089a) (w 0x9c1a3432391c6 0x18a013c3850702 0x24c4fa434786da 0xc8c2d343818132)) (q (w 0x27d604e8a948647 0x238c3688acf0645 0x238e1df8a248647 0xe5456d83b107d5) (w 0x11fc287837b072e 0x1b4435e86c70da6 0xec619186c10b4e 0xe541cb850f15b9))) (q (q (w 0xf245548a349577 0x24d255dc37b1576 0x1b241ca8abb0aaa 0x1b0436886bd0d8e) (w 0x1b3c28586cd0da6 0x17e428786cb0762 0x2adc1a68ad88763 0x15563d88ad309aa)) (q (w 0x169c19183b108fd 0xec41918ac48763 0x24d62028a248763 0xd5c1828a97158d) (w 0x24d41d783b90bba 0x1af436386c909ba 0x15443618413082e 0x238c50086cf1512)))) (q (q (q (w 0x1b0c44a84050646 0x1b4c36883b10bf2 0x1b3c2b786d28647 0x740ca43b18646) (w 0x2adc18b89888bbb 0xd3418b8ad88bf3 0x15561d885550bf2 0x131a2fcc3170991)) (q (w 0x9941734935927e 0x1b342b886d29313 0x1b4a2aac3230aaa 0x2a2635c8a018aea) (w 0x26e41f282fb0abd 0x26a42a4849109de 0x33c3408a11044a 0x1b2c185843b0872))) (q (q (w 0x22541d885551512 0x28ba508c3230d82 0x3341534a89900e 0xbec2a484630bda) (w 0x1ae41f2822505f2 0x1b4c2b885750d9a 0x276e4ed80fe952f 0x41c09889f3141d)) (q (w 0x1adc18589e713b6 0x22542aa86cb152e 0xbec23180cd0d82 0x15c436683e505f2) (w 0x15d435c8a110762 0x157a4edc3230da6 0x33c4fe49e7848a 0x2aa44ed49f3819a))))))) (q (q (q (q (q (q (w 0x1b042aa86cb0616 0x27a43614555912a 0x1556191855513b7 0x123c55b836908c1) (w 0x27a618f840088c3 0xaac15482390451 0x10144f986d293fb 0x1ae41df843b11c6)) (q (w 0x155419183b11402 0x2846297824c93e7 0x100c03f89791341 0x3344a784ef062a) (w 0xbe417d8a3308c6 0x2a5c2b886cd07ca 0xec41df86c90da6 0xc8c4f98a010d72))) (q (q (w 0x88c2a343b18aaa 0xc8c1d889da88c7 0x152405c88328647 0x158c2ca43b18876) (w 0xc8e19186c48aab 0x10f24bcc09d0801 0x89412e49a186a6 0x27ce1a1838293b7)) (q (w 0xc12500c4550905 0x3fa54bc45b08b2 0x32c5354aa98016 0x16ec2e4819c9577) (w 0x2b1604c89e88b93 0x1392567c3150801 0xebc1a085370b16 0x197c065843b087a)))) (q (q (q (w 0x8dc115458b88aa 0x5dc569c26304c2 0x10142424ad9812e 0x100401b89b295b7) (w 0x13fc27849b3820a 0x2b9620287be95c7 0x1e7a573c09d13d1 0x10e23cfc3dd06de)) (q (w 0x7405a4ae98786 0x2bae24789ec803b 0x2bb61b9836b0871 0xc12545c0911515) (w 0x8941534aef86de 0x2bce2ec814495e3 0x151257ac02f00c1 0x8945174af78782))) (q (q (w 0x2bee08382ea95f3 0x2bf60a285db0b5d 0x12457fc1310201 0x2c0e18c84c09603) (w 0x186402483810205 0x41c08a81290d02 0x2c1e1d983ea960b 0x1202584c3d50f91)) (q (w 0x69a582c63d160a 0x16e42e64b0b8386 0xc6c3da41fd83fa 0x211c2f283448b9b) (w 0xf8c1ec87c88bcb 0x1ed62068a5487b3 0x229252aca190b99 0x2a5c21e4b0d93aa))))) (q (q (q (q (w 0x2c4640186ca961f 0x2c22582c41f1609 0x24c31e4b0987ba 0x2c4e202841b0802) (w 0x2952571c34b15c5 0x1afc5318481080a 0x1f5252ac6c50646 0x2c3435d4a63869e)) (q (w 0x1f24555843c961b 0xb843674b15869e 0x1b443628a55112a 0x29562a8884285c3) (w 0xe0458bc3af0805 0xe061c48341085a 0xf9258cc3410719 0x1141c74b1b861a))) (q (q (w 0x1aea58fc31d163b 0x13c0824a399472 0x17ac30285589643 0x2c9618d84009647) (w 0x2c8a593c36912b1 0x165c2c88235079a 0x2c6e58d83f89653 0xe22595c4810d89)) (q (w 0x2cb61a583e507e6 0xe221f2c3d507c9 0xe7c4784b2f8696 0xc141cf85cc91e3) (w 0x2c6e58d83bb0d92 0x209a4aec3a312b9 0x2b044e04b3186aa 0xd041a480930d86)))) (q (q (q (w 0xe043614ac1904e 0x28cc24083f3077e 0x1b342b88ac10922 0xbe417f8b2d084a) (w 0x1afc17086c50d92 0x2c1436984050646 0xc8c35f86c50d92 0x10143628a15080a)) (q (w 0xbe417f84208703 0x2c162028b2a9583 0x1082595cb0d0d89 0x275435d43e587ca) (w 0x2cb619a838f13ab 0xf941ef83d51569 0x2c145958b2d0842 0xb8436283230d7e))) (q (q (w 0x1b142028a150702 0x17341dd88f08703 0x17321f2c6c90bc2 0x200a50acb1b0746) (w 0x2854401c6cd0ae2 0xc8c35f83e50d96 0x272434043e58da6 0x4b408d863d0c32)) (q (w 0x1afc24086bb0256 0xe041f288950646 0x25da170c2e10d8a 0x84429e438186d2) (w 0x25de108854687cb 0x22f24e4c3191625 0x12143624a15860e 0xb842208b150726)))))) (q (q (q (q (q (w 0x225455ac3230d7e 0xe7c1d183050772 0x11043648b150f92 0x1b1417084470d86) (w 0x159a582c3230d7e 0x132c3688b138aa2 0x1b4c2b78b111606 0xc8c35f86c10d9a)) (q (w 0x2c444e486d0962b 0x1afc36286c1162a 0x1b34369856f0646 0x159c1958adc9393) (w 0x129c2a88add890a 0x1b14170844d08a2 0x1b4c36886c70d7a 0x1b342b78b110d9e))) (q (q (w 0x225436786d3160a 0x2c1424a89c907d2 0x272636986cf0d8a 0x15bc24485090b15) (w 0x32c21e834f0d9a 0x1b0c22084550cbe 0x1afc36282e1088e 0x22f43de458b8646)) (q (w 0x1a0418d89670016 0xefc202843b0196 0x115432f844111c6 0x1b0c4e483230d7e) (w 0x1b1417086d3088e 0x2c160bb8a4c917b 0x2c460bb831d098d 0xe8c26a87c3098d)))) (q (q (q (w 0xd241de8305063a 0x2c56364843d0876 0x2b742a7858f0761 0x1af43638aab0da2) (w 0x1ae43668571094e 0x114455a8b15019a 0x115432f89c9089a 0x1b1436984470d86)) (q (w 0xc8c35f82e10882 0x200a1d8c6c50fc2 0x1b0c1d886cb156a 0xb8436286d3088e) (w 0xec636288bd112a 0x1002363c3d50789 0x274434047e18022 0x2c341d848038232))) (q (q (w 0x225619186bf0d8a 0x2254365858b1471 0x162e36786c50762 0x1afc2c583a7149d) (w 0x1b1436983b10646 0x200e08388028b17 0xc141de8a2b15ad 0xe341c783490622)) (q (w 0x200c30c86c9074e 0x1afc220858b13aa 0x1b0c22a865f0646 0xec417086d3088e) (w 0xecc1f642e18d8a 0xec620f8aca8647 0x10c22c5c0830645 0x112421848038682))))) (q (q (q (q (w 0x22f622a8594912b 0x1b024e4c08d0205 0x5d424849d5881a 0x412515c1a503da) (w 0x119c2404a398132 0x198422a86ee949f 0x2aae1cc861b0262 0x1ba255ac4470ddd)) (q (w 0x269c21e4acb8afa 0x1ba428586da934f 0x2c364f886ee95af 0x6d41b083cf0465) (w 0x36e06e80db02fe 0x1040dac08b0205 0x4ac30d86830c7e 0x8ce083812d0236))) (q (q (w 0x15cc36a80cf0dbd 0x7dc36b43618aea 0x111c21e86de879f 0xe0c24183410882) (w 0x1b8428980ff020e 0xd8423985a6962b 0x2c562898473162a 0x1bba58dc2cf0dad)) (q (w 0x1b841cc8b1b162a 0x10436d86b70c36 0xdc005804f009a 0x19844cc86d4962b) (w 0x4c44fd86609637 0xe6411984849657 0x2cce14086ec965b 0x186c2028b2d0dad)))) (q (q (q (w 0x10400784010db6 0x1b84246800b009e 0xff2246cb150dba 0xaaa56dc46915b6) (w 0x28043704b15834a 0x19842468103020e 0x106c5144b2d8dde 0x18fc37786ed166b)) (q (w 0x32c09786e10dbe 0x12340818107165a 0x2cde00881ec965b 0x2ce60f883cf0d6e) (w 0x198259dc48f09ed 0x1b7c240845513a2 0x4ac2068b0d0dde 0x3d424686e108ce))) (q (q (w 0x22c31f80990dba 0x2cfe10481ec967b 0x1bb259ecb3d0dad 0x41c099863f0a82) (w 0x198436a82b30fde 0x2cf408186d70262 0x2d06067861b091a 0x259c18d84370721)) (q (w 0x10041ea87d09687 0x2caa5a2c9670636 0x41c37786ed0836 0x1b8423281330c7e) (w 0x123459e81030dbe 0x1b72595cb410c36 0x1b944738467168a 0x2d1441d4b3d891a))))))))) (q (q (q (q (q (q (q (q (w 0x2cb437283990db6 0x3d459e8b2b091a 0x2ad407a8b3d0902 0x1bbc1b08298965b) (w 0xf3c35b81eb032e 0x198415982e903e2 0x33c06586d50fde 0x2e42468b2d0dbe)) (q (w 0x103452743619656 0x18fc04c86dd079f 0x12341b081030116 0x33c58d4a4f956a) (w 0x2ce452786df13a2 0x2cac24683610206 0x15221b0c6e10dae 0x49c36b4a4f8546))) (q (q (w 0x2ad4045863e956b 0x2cac1b081070206 0x119c2424361891a 0x2aac2404ab5881a) (w 0x41c1c9838f0db6 0x22c31f840d0026 0x41404c86dd08ce 0x121424683610202)) (q (w 0x41c045863f081a 0x26436e84670202 0x1b842468361020a 0x2aae2ba86d4891b) (w 0x2c6e13d82bf05cd 0x2cae0f981f50b5d 0xe4c20285cd1075 0x26c2596c4830902)))) (q (q (q (w 0x7d40a449b18892 0x4341744b3983e6 0xaa411c82aa967b 0x2d1e28f838e9683) (w 0x144c37387ff0d6d 0x2d2619a833d0a1e 0x2d2e28680510d6d 0x1f441c4834f0dd2)) (q (w 0xbec37284470dbe 0x2d2436d8339066a 0x342634b4d8dde 0x1b6c19c838f0dce) (w 0x2d3e19a833d1692 0x12c3418a1f0c35 0x101437287d11032 0x1b6c19a82fb0b42))) (q (q (w 0x144435b8b4d1692 0xe3a40cc6e1169e 0x1ba428586db1696 0x2d26028838e943f) (w 0x1b6a5a5c44914e5 0xf542a24b4d8a1e 0x2b841828b4f87be 0x8cc5964b51891e)) (q (w 0x1bbc36b86e1088e 0x287c2d0899d0dbe 0x8cc2d08b0c965b 0x1202586c6e10dae) (w 0x1bac2a88add08a2 0x1b9458686df16a2 0x168420286e30db2 0x1b9c1e48a1f1032))))) (q (q (q (q (w 0x8cc37786ed0a1e 0x2cb436d86d70dc2 0x2cb658686de95bb 0x1a0c2d0840514b9) (w 0xc1459786db091a 0x2b7440c8a1f0dca 0x2d4602181ec94bb 0x14a436f8ae10976)) (q (w 0x297430d8209161a 0x1adc28786e7080a 0x2cbc36d84ff0a26 0x1b9440c8add060a) (w 0x1a0a50fc6e1143e 0x1efc36b4a5d8c02 0x101424686830dc2 0x7aa50fca1f0726))) (q (q (w 0x6941544add8412 0x2d560fb89b496a7 0x7aa5abc48f169d 0xf541e04b598406) (w 0x2d7600a81ee96b7 0x1b5c22382330901 0x8ce2d084050dde 0x10825afc31d0dcd)) (q (w 0x8cc36f8b090636 0x8ce3708a1f1032 0x23460f688d103dd 0x8cc374850916bd) (w 0xe643e94233943e 0x1f4e10486d70c36 0x1b7c21c84e913d9 0x10143e98529161a)))) (q (q (q (w 0x1b9c28586e90b42 0x1b6c28986b70a1e 0xc141ea83dd0466 0x2b9240cc6e51032) (w 0x206640c86d70726 0x1a0a572c1690985 0x206640c8b0d891a 0x12f45afc00f03d9)) (q (w 0x168420288190fa6 0x1adc28786e7143e 0x206611986db0a26 0x14a425c8ae11659) (w 0x1ba427f850f0dce 0x1adc2d087d30a16 0x123452e47d38a26 0x20643e983a90c36))) (q (q (w 0x8cc36d8a1f080a 0x14c1c742338dc2 0x20661b383548fa7 0xd4250fc037070d) (w 0x13dc52ec4f306d6 0x2d863728156965b 0xc125b1c2d10b4d 0x123c5ab89ed067a)) (q (w 0x2d96007840096af 0x5a40f34b678206 0x7ac00681e696d3 0x3ac0e4803296d7) (w 0xd0c21840e981d2 0x8742ba855a81d7 0x175611885d50c0a 0x15bc37d82250ee1)))))) (q (q (q (q (q (w 0xc6c42546058aea 0x231445c4b6d9206 0xd2420f89130d3a 0x223c42587f51206) (w 0x153c45c4b6f88d6 0x12445b7869b0a8a 0x1a7421b8905094e 0x240c1a4841f1226)) (q (w 0x11ac447884b0fea 0xc644ab893496df 0x244c13b8b6f0d2e 0xd2421b841f0d3a) (w 0x1fd4481884b111e 0x202a5b7c40508d6 0x259c1dc87d51012 0x223c42589030fea))) (q (q (w 0x2dce091865a96e3 0xe2e18d80450715 0x10ea58ec31b1639 0x212a5bac30507ba) (w 0x2dbc48b8b77813a 0x2dbe42583f90806 0x240c42587cd0805 0x240c3e3884a8f9b)) (q (w 0x2de45b7843a96f3 0x1a443fa87cd0f3e 0xc6c447884b07f2 0x14da3e6c9031096) (w 0xe8c1c44b7b918a 0xebc2ce8b7a96fb 0x1f341df888d0d36 0x2dc23e6c84b0fea)))) (q (q (q (w 0x25741824b718016 0x13c45b6899d06e2 0x223c1df83b90926 0x24143fa89031096) (w 0x26743cf83f886e3 0xdc43e34b6d8f92 0x240c42587cd120a 0x65c2734371894e)) (q (w 0x2dee00587d08f9b 0xc645b8cb710721 0x2dfe48183710d2e 0x101434e88c50acd) (w 0x130426484cb0fc2 0x1a5c18c869b092a 0x240c482884b06e2 0xcf446d84c69703))) (q (q (w 0xf7448b830504ee 0x1fc5bb869d1226 0x27045b7841f0876 0xd245c083bf0f3a) (w 0x1a443fa888f0b4a 0x240c1b886970632 0xdc64258b7f1096 0x125246dc8db0991)) (q (w 0x1dcc13b88db13ba 0x169420e83df1226 0x2ddc48b807f16da 0xdc423583190bc2) (w 0x212c4e0888f0fea 0xc642f08b7b1206 0x240c42589c1111e 0xe3c29381ec87bf))))) (q (q (q (q (w 0x57c48f800b13bb 0xf7c44385a5049e 0x245c3b9827700fe 0x107c489840316ee) (w 0x1fd44818b790692 0xfe41b8846b111e 0x169412781591096 0x245c3b9827700fe)) (q (w 0x107c489840316ee 0x11ac1fc8b790692 0x212c48187f506e2 0x212c481831b111e) (w 0x223c02887d087bf 0xfcc3fa83b91206 0x83a5b6c3df1096 0x1bec1548261038a))) (q (q (w 0x13e40cb819b0a52 0x16742d084e509ce 0x57c13b88c6841f 0x221c446820f122e) (w 0x2b1c19e8773001a 0x107c1828b1d1226 0x10dc3e78921092a 0x16941a089050692)) (q (w 0x2db448f83f5077e 0x223c3fa83b90fa2 0xfcc1b8846b1206 0x202a107c3df1096) (w 0xfcc107838912ba 0xf7c1dc8903111e 0x240a107c7f51096 0x212c481831b16e2)))) (q (q (q (w 0xebc2ce853c87e7 0xcec443888d0ee2 0xd24182830d0fc2 0x83c481888f0772) (w 0xf7c1df837108d6 0xfcc482884b0fea 0x1bec3e682aa8f9f 0x22343e782110436)) (q (w 0x16742d0833b110e 0x10dc1a083bf0ee2 0x245c3f089051242 0xc14186840116ee) (w 0x223c1ef83b90692 0x83c425837108d6 0x173448187f507e6 0x83e4258903041e))) (q (q (w 0xe4219dc3e504c5 0x134107437180a2 0xfce1b383ac87bf 0x7b40f889b50e25) (w 0x33c37d895711d6 0x230c04c8103020e 0x1f361ef820f1052 0x1f3e0f889991055)) (q (w 0x1f3a3fac10703da 0x24440f547cf820e 0x5c4473880b8f9e 0x1f341df88e50fea) (w 0x1bec33780990206 0x20a405c80cf0196 0x1f3610783df1186 0x1694425c26f05cd))))))) (q (q (q (q (q (q (w 0x20a43e68a38910f 0xb223e6c20f07be 0xacc443488d8472 0x231e137824c911f) (w 0x193408388871055 0x1bec06781050116 0x1232481c20f07be 0x33c0828903012e)) (q (w 0x240e10786fb07be 0x23c37088870c99 0x2d14083820f0136 0xf7c3b589030fe6) (w 0x2d12443c82b0f9a 0x1f341ef80990ed6 0x231c2464903841e 0x22c108864d012e))) (q (q (w 0x33c08282a700fe 0x221c15689030fe6 0x1bec1ef820f0b4a 0x1b1c20048879056) (w 0x33c04c87f2918f 0x1bec10781030202 0x241604c820e9207 0x221e1ef88871205)) (q (w 0x10fc21e83d715dd 0x2342488c3331207 0x4c008894d11fe 0xf7c47fc20f0132) (w 0x244e443828f0f9a 0x15342a2823d044d 0x12444058771122f 0x1b844a6834f086e)))) (q (q (q (w 0x1fd40ba8171002a 0x40c05c80cb0cde 0xf7c1078913020a 0x244e443828f0f9a) (w 0xe3a3e7c7cf03d5 0x247e4a688199032 0x2534408c811071d 0x83c490c31b12ce)) (q (w 0x1fcc3e683df0ed6 0x221c14788ff1226 0x83a1efc3df0f9a 0x1343e6c829155a) (w 0xefc2a64887841e 0x151411e854c9227 0x89c2a64aef877e 0x20aa5b6c3bf15de))) (q (q (w 0x202c472490b9216 0x221c3fa8957077e 0x19a406786f50172 0x1cd404c81050196) (w 0x83c461804d08ce 0x2dd2405c3df08d2 0x5c43fa4b6f92ea 0x32c07b86f50cd2)) (q (w 0xf7c234820f019e 0x202c47388871186 0x221c0268800910f 0x1cd4107880b11ce) (w 0x202e1ef846708d2 0x2772443c17304c1 0x14c08280130022 0x1d524eec80b041e))))) (q (q (q (q (w 0x544113854d11e6 0x1f3c36e81970356 0x25341a784370922 0x1fd40b8801502ea) (w 0xf7c23388530cd6 0x23fc08180cb0172 0x202c02989dd019e 0x10dc4a647cf841e)) (q (w 0x23fc3e7831b12ce 0x202c02989dd019e 0x26449047cf841e 0x1d7c3a487f580a6) (w 0x119c232880b0f9e 0x40a1efc20f07be 0x1fcc1078099125e 0x202e08e888e8f9f))) (q (q (w 0x223e0fb81211331 0xc6c4b383d50801 0x2c61ed80b091e7 0x9bc0fb8127130d) (w 0x7dc1d3862891ff 0x24be54d820e9243 0x19324c3ca71041d 0x40c107808b1016)) (q (w 0x32c37d866f009e 0x1b843e7820f019e 0x239a405c92f130e 0x24be108821b04c6) (w 0x19bc020888f0c51 0x83c06780cb0df6 0x3fa447c3df0d8a 0x20a43e6888f0132)))) (q (q (q (w 0x1f363e7820f1016 0x202e27b8b0b09e1 0x13da3e6c7cd0e25 0x65c0cd898d157e) (w 0x11a41ef86bf0b3a 0x7dc415488f91ca 0x2394497888f1252 0x100c1d78437077e)) (q (w 0x104006800f0c46 0x83c06780fb0dea 0x119c39a80370f9e 0x1f3423483df0d7e) (w 0x3ec07f820e81f7 0xc6426440fb8016 0x83c02780fa911f 0x24a618384b681f7))) (q (q (w 0x24be07d8103041d 0x1694067890910a5 0x17bc4294987841e 0x4043ac80b9019e) (w 0x83c1c8834f0ea6 0x1b0441480fb0f9e 0x26663e6846707be 0x4c4cc89d10cd5)) (q (w 0x119c07d87cf041e 0x24441c640fb8f9a 0x3ec49747cd8722 0x1f3e189830481f7) (w 0x83c497809901f5 0x24461a784f681f7 0x2d12497c487096d 0x3ec10780f51062)))))) (q (q (q (q (q (w 0x3ec10780f51686 0x23fe47f86289063 0x20c410789050209 0x128458187789063) (w 0x20444e04905893e 0x12d2408c31912a2 0x11a43b544b582be 0xcdc20049518e7a)) (q (w 0x24cc4854999867a 0x1bec4eec0fb020e 0x414065866f019e 0x2a6e10788311186) (w 0xa0431481330c99 0xdfc25b4abf83ee 0xefc47288c10912 0x230c2d0815912ae))) (q (q (w 0x242a1bfc3df131e 0x3ec083826104ca 0x124c1ef880a8b43 0x16840bb8957077e) (w 0x2632460c8c30df6 0x24c421b88c106fe 0x239c2d0817712ae 0x1bec39c866f1536)) (q (w 0x83c08280cb019e 0x1d1a1bfc8311186 0xf7c4c7898d0bde 0x124c1ef880b08d2) (w 0x16840bb8957077e 0x10dc46184690dea 0x1bd405c85a112ae 0xdfc2348669019e)))) (q (q (q (w 0x20c446181050196 0x277447345a1841e 0x168423486690dea 0x41446180cf0196) (w 0x264418837f041e 0x23f4473437f841e 0x139c145853c8b43 0x3413185a08517)) (q (w 0xdc10882ab032e 0x24c41ef898f01ee 0xdfc07d820f01f2 0xebc2ce88cc8b43) (w 0xefc2d088eb11ca 0xdfc46180f91562 0x1676474820f01f6 0x57c10d89330495))) (q (q (w 0x16861ef898f0b4a 0x239a2f7c00d15a5 0x167449685ef0b42 0x2ac41df88e51262) (w 0xdfc07d820f01f2 0x3c264459d9186 0x2dba2f7c00d0b43 0xc4e20183fd0626)) (q (w 0x131c3f3c4050fcd 0x1544006800f13d2 0x3dc18983bf11ca 0x1674475895101f2) (w 0x3ec1bf88c311d2 0x7dc54740f9841e 0xdfc02780f88627 0xf7c41640f9841e))))) (q (q (q (q (w 0x4c264437f81f2 0x16761c98b1887bf 0xf0a416c09704c1 0x57c3b6483187ae) (w 0x20ac47f837e9183 0x229c33748c38c9a 0x41c2d288c30262 0x20ac107877501f6)) (q (w 0x230e233883f0dc2 0x230a472c08b041d 0x83c08288e5012e 0x3e4414820f009e) (w 0x261c55f89b49053 0x214c1bf80fb020e 0x1fcc065866f019e 0x1dcc414820f01f2))) (q (q (w 0x1fce41584670eea 0x41c09985410c91 0xb0c33548298eae 0x20a63ac81311052) (w 0x19ac09787bb0c91 0x1d5c3ac81070586 0x3ec414862503ee 0x20ac3f985a5041e)) (q (w 0x7dc174837f01f2 0x20ac3f988290c4a 0x3ec083820f0b4a 0x249a07cc0f906fe) (w 0x13c45240fb8622 0xdfe0fb82e8841f 0x98a3f9c5510ed1 0x20ae0f788298546)))) (q (q (q (w 0x13da429c4890a71 0x18521b5c4f306d6 0x188a461c03d007e 0x230e461868b0072) (w 0x1ee63dc88570dad 0x215e16e82d90d05 0x1b82472ca290e21 0xb0c33748c19182)) (q (w 0x1a1c08c861e91cf 0x140427948e98e26 0x1c3401f868691d7 0x16942cf889491fb) (w 0x23fe3bf8156912b 0x40a485c6ff02ad 0x24b60458927809a 0x10c2410c8210d05))) (q (q (w 0x29ca498c5a50b3e 0xb5c36a49338766 0xd0c44a42d785b6 0x108e42b842292a3) (w 0x2daa16bc2d71041 0x1a540ab8821833e 0x1fac16885c290af 0xa0c42b88808b87)) (q (w 0x170c41a8685050a 0x215e1d9853a8fd7 0x1fae44082030fd5 0x1fac4c3c69502ad) (w 0x1fae2e182850506 0x1c5c4c6c19f02ad 0x277638b8156931f 0x1bc44c7820316d5)))))))) (q (q (q (q (q (q (q (w 0xa144ee8881106a 0x1fac16885c30506 0x5c404882628fd7 0x151c53e8806951f) (w 0x2daa54dc71d100f 0x1340f64abf838a 0x263c10181e69617 0xb4c37887b913ba)) (q (w 0x2c2c3f5498f8dae 0x1faa58cc18d0f72 0x29ec38e4b43836a 0x1c3c2058b0714e6) (w 0xc1c4a8870d116a 0x2d0c0538713002e 0x32438886650896 0x16942cf80b9019e))) (q (q (w 0x22c12184dd0922 0x2c644c782370e3e 0x1b5c16986f10fd6 0x1343f5808b020a) (w 0x214a053c7eb0f72 0x14da45ac71d0aa2 0x234131498f8766 0x2c661018b0a94f7)) (q (w 0x1fc25a1c04d0209 0xe642414b6f8732 0x1bc44bf88b496e3 0x167c5a186bb05aa) (w 0x14ec38e48b5811a 0x10ba5bac59f12fe 0x2b4c1df8711088e 0x1c3c55e83af16ea)))) (q (q (q (w 0x16942cf84050816 0x22d42b580b9011a 0xb5458c86ba916b 0x154438e897f0de2) (w 0x40a45ac08d116a 0x2de655e8b778156 0x1c441d783b30e1e 0x25fc0678b750e3a)) (q (w 0x1c4a5bdc7eb011a 0x1c7c53d8211116a 0x29c141828513ba 0x29e38c87eb04ca) (w 0x154438e8253100d 0xa1c11b8806916b 0x12442a8871d116a 0x22d6053818909ba))) (q (q (w 0x1c4448f89510e19 0x2e406786650e26 0x13744968105025e 0x54378808b009a) (w 0x1fac3dc86d705a6 0xc2c25b4a7b814e 0x167c29b44b78b46 0x2dfc1d7895696ff)) (q (w 0x1c6424484b70e1e 0x29ec1298a9b02b2 0x137424888b5014e 0x2af43f1870e896f) (w 0x1fac13280ab0e26 0x3451d81049537 0x2a6c33283af0896 0x12dc38688f9025e))))) (q (q (q (q (w 0x1fac04685a50b3e 0x12de45a80a714f6 0x1bc416a81710d75 0x340468105019e) (w 0x1fac53d84b70e22 0xa1a053c71f014e 0x12de0c4823704a6 0x22d60bb81750f71)) (q (w 0x16942d1839913e5 0x29ee45a80a693e7 0x5a54dc7e90de1 0x28641074abd863a) (w 0x2dc422a85a50e1a 0x199430f871308aa 0x1694083812f0266 0x168250cc0a70fd6))) (q (q (w 0x29ec26e897f092a 0x1343dc40a7814e 0x1fac37880a70b43 0xb5402686ba814f) (w 0x1682053c7eb014e 0x6d43f580a7011a 0x2dea053c7eb1432 0x154408282630422)) (q (w 0xb54378897f0e3a 0x1fac3dc871f0d76 0x167c401889e836b 0x1c44332844b0b4a) (w 0xa9405c80cf0192 0x1fac0da82530556 0xa1414189dd0346 0x1ee435d82d50de2)))) (q (q (q (w 0x25920dac0a70e36 0x1c4400783af0766 0x25fc38e80cf16ea 0x1c4a401c2630422) (w 0x1994156859f117a 0x154440182a9058e 0x3438f897f0e3a 0x1c6c0d187eb036a)) (q (w 0xa1414189dd014e 0x1aec16a86f10f72 0xb5624784c8836b 0x200e38c830b0e1d) (w 0x1b5a44fc48f0985 0x1bc44ee82d30506 0x6940d0818d12cb 0x277250cc1ef03da))) (q (q (w 0x6d40c482830406 0x8fc15286f094f7 0x29ec36b828705a6 0x12dc0c481b503be) (w 0x6940d0896494f7 0x259453d81ea92cb 0x29c38d8a190312 0x1fac0da804d036a)) (q (w 0xa92053c7eb0116 0x6240f341b5847e 0x4cc52f4965831a 0x24ce2cf89329433) (w 0x1c8253dc3d70781 0x8dc11440a7814e 0x6844684b75854e 0x248c1544b7b83de)))))) (q (q (q (q (q (w 0x2d0c3f54b7f833e 0x26cc2d28ade9703 0xe6408385a50b46 0x186402786bf0d8a) (w 0x3fc05580ff0266 0x2e0405382cf0fd6 0x1fac04587eb020a 0x6d611b81b49367)) (q (w 0x1faa56fc3af14e5 0x29c16689b306c2 0x6340c481e486c3 0x111c224867c9703) (w 0x2e160b881ee9707 0x13345794b8786c2 0x1fac0268b86899b 0x1b0456f8ab095e7))) (q (q (w 0x1b3c36284491266 0x2e42cf800d12fe 0x26b43618361011a 0x1fac3fc80c90cbe) (w 0x2bcc05382cf1366 0x2de60468b78970f 0x11242d283af1486 0x1b1409289ad0d86)) (q (w 0x1fe4064865f06c2 0x29c16789b30fd6 0x290e362844914e6 0x1b0c064865f170e) (w 0x167c57989ad0ff2 0x26cc05c80a7059e 0x112449949ad8fd6 0x1dac3af877f1267)))) (q (q (q (w 0x5c40ab897f0ce6 0x3241678ab3011a 0xb2c422890b019e 0x167c5214af38172) (w 0x197c06786c30172 0x2bcc0cf82cf0192 0xd841418285135a 0x290e3f580a71366)) (q (w 0x13c35f89510d89 0x1b0c32f86cd1486 0x33c06481a3033e 0x26b457980b9059e) (w 0x26cc1b08283050a 0x2c2a366c7eb014e 0x1b343fc895182e2 0xa0c1428af3037a))) (q (q (w 0x1fac05389b306c2 0x2ddc3f046cd935a 0xa8c1318015001a 0xefc06a4a43811a) (w 0x134115812f16f2 0x1fe41418a8f125a 0xd844d686cd1486 0x29e3f580a71366)) (q (w 0x1b0c32f859f1695 0x19ec20d86388457 0x1d9c20d864a86c3 0x1fae3fc8a9a8d9b) (w 0x26ea4d6c99909b5 0x8dc13149b38b4a 0x29c3f5828d02e2 0x62458587ea9487))))) (q (q (q (q (w 0x2a6e04d8a43031a 0x1fbc37882d30dad 0x2dde224842e95e7 0x2bca5c3c0471559) (w 0x1345564a9b9536 0x255c00a88c6955b 0xa26053828895e7 0xa245c4c1711055)) (q (w 0x2a6c0268099020a 0x2e2e2d289e48513 0x2e3621f897506a5 0x33c5c7c0991685) (w 0x1c6c16686e89723 0x2e560b882629727 0x249a5cbc0c9171d 0x111c5394b998136))) (q (q (w 0x27741678ab29737 0x1c4c5a586649567 0x6d41464b4b8e22 0x2e760538a9b0312) (w 0x257a5b2c3d516c9 0x169430f87131376 0x1afc4dd86c4973f 0x10145cf82cf0c32)) (q (w 0x1694027800f0802 0x41402080ff020e 0x2a6c04d8263053e 0x2ac214fc2890f72) (w 0x1992463c00f118e 0x26ee388871313ca 0x1b0c32f89e50d89 0xb3c4dd4b9f8b4a)))) (q (q (q (w 0x16941fe8405173e 0x1c4c5bb86649377 0x2e7e2d2859f0e22 0x1b0c32f8b770d89) (w 0x26ec1d78b9f059e 0x41c05c80cf0192 0x16942cf81031002 0xa243dc809b1536)) (q (w 0x2d9604d8b649377 0xf125bbc0cf0551 0x26ec5bb8ab116ca 0x2a6c5ce897f053e) (w 0x26ee14487b90136 0x2004151895704c5 0x2d9604d8403001e 0x1c4a5cec0a70519))) (q (q (w 0x1eda5cfc5a50902 0x3b42208b9f0902 0x169421282f90066 0x4f40d48405020e) (w 0x8dc03d8b9d0296 0x341ea8263053e 0x414020800f0802 0x26ec5b2809b01fe)) (q (w 0x29c54d82890f72 0xb3c11587b68067 0xa340a881a91696 0x98c0c480a70b3e) (w 0x2e406780c90546 0x26ec5b283af0066 0xa2454d87b90136 0x26400781048067))))))) (q (q (q (q (q (q (w 0x19b422a876880f7 0x24ec3a140ed9706 0xa2618586da8457 0x40214fc4890dcd) (w 0x3243dbc7b9009a 0x2a6e0d28b2c9377 0x2cb64ee82cd16c1 0x2d2e33082cd0cc9)) (q (w 0x24c61a180b91261 0x24c6498844b0e41 0x40c009891f0e1a 0xb34067871109ba) (w 0x40a5b2c7b9091a 0x2e7e3ec8b838022 0x1345a58b651726 0x1ede3db89bb0f72))) (q (q (w 0x2e7a4ddc1a509ed 0x153c5484b65809a 0x2e4e4b281569523 0x2e7e36f82cd0e21) (w 0x2e8630d82cd0c3d 0x226a5d1c5490e39 0x23142b540ed81da 0x1ede3db85c29137)) (q (w 0x17bc5d2c17503d9 0x2ea60b38b50974f 0x261a59bc00b166d 0x23aa5d5c2070406) (w 0x6ac4b24bad8342 0x8344c34baf8296 0x11bc54e4bb18416 0x289e07c8a269767)))) (q (q (q (w 0xc125dac3b30a79 0x33421d4bb78756 0x2eee223868e9773 0x1a2c5dec39f165d) (w 0x64c1304bbf8a26 0xbfc3068a329783 0xc7434a860d86a2 0x21a44e24bc3891e)) (q (w 0x2f044c381a10d02 0x15142ae822710e6 0x2f0c1a68305077a 0x5400989ed105e) (w 0x123c34a831f062e 0xc12417c31d0d16 0x123c34a834d132e 0x20bc15183170c1a))) (q (q (w 0x183618e848f0d2a 0xc5c182834d0781 0x18342a68a7d063e 0x5ba306c48f0d2a) (w 0xef42a2855d11d6 0xdac18b830509e6 0xd4424786950c1a 0xc74247860d06d6)) (q (w 0x123c1e08a3286a3 0x88c0f681a686d7 0x2adc0e1816f0a32 0x123c53e85ef09ee) (w 0xc7c4f684bd06d6 0xdae1a8848f0d2a 0xef42a2855d02dd 0x5bc570830482df))))) (q (q (q (q (w 0x13dc55b81c30d2a 0x5be1b5848f06a2 0x75c46181f100c9 0xc5c0b741d783ba) (w 0x13fc26a830482df 0x88c0ba81a686a3 0x15741a8436b8a8e 0x1a540e1898706d6)) (q (w 0x1ec424784c90316 0x17442d7435182de 0xdb45df81d6897b 0x13541828ae306ce) (w 0x108c2f780070d2a 0x65c0ac87b10d02 0x4412f8351156e 0xdac11e82430aba))) (q (q (w 0x123c0b784c902a2 0x5bc24784c902ea 0x151c53e855e83af 0x261c0d1860b047b) (w 0x123c264818b03ae 0x1ec20ebc16f0f62 0x75c279816f0a2e 0xd3c1c6416f891e)) (q (w 0x1a142ba869e83af 0x1c1c208864086a3 0xa3c24682d686d7 0x5c400b42d385a6) (w 0x193216bc04d012e 0x1dca211c40b0822 0x108e2118657081a 0x1d5c3a5841b0c91)))) (q (q (q (w 0x3413045178846 0x182e04685198206 0x1c3a306c16f0d35 0x3b2340c6dd059a) (w 0x179a417c4410876 0x4b434845cb8b96 0x26e23fbc7f70c2a 0x43c4f24869834a)) (q (w 0xaec05d829690e7 0x26e603b80b69187 0x10924f2c50d0b4d 0x2d6a1f0c3e100ee) (w 0x21642e14b5b87ea 0x23a63fb88e890b3 0x284a2eac52f0ba9 0x11b41914a1388ea))) (q (q (w 0x28660458a188647 0x2e525acc1a116b1 0x11ac5b14bbf813a 0x22464488a3296c7) (w 0x2c8a4ebc46713ad 0xbc42f24a33893a 0x2c8e09289fa8bcb 0x2a625e0c00b1561)) (q (w 0x11b42194a9988ea 0x2f16236842c9787 0x162a5e3c4650905 0xb344f5447188e2) (w 0x27ae1658a088b17 0x28c24bdc49912f5 0x142c5d94a3188ea 0x2f2623983ea9767)))))) (q (q (q (q (q (w 0x2a4a5e5c47313ed 0x1194240447588ea 0x16862d085c29527 0x2c1a3dac4670f69) (w 0x11944d8446d88da 0x22a623788a89363 0x247a583c12b0a81 0x5c4569491f80a6)) (q (w 0x2f3e220843a979b 0x18da5e8c34f0f99 0x19a25e9c7470732 0x29525eac6130732) (w 0x5c40f642bb8576 0x20d44a887ea97af 0x2f224a8c2d3051e 0xc2c3c74bc98616))) (q (q (w 0xd045e14bd98e8e 0x47c3324bdb871a 0x2f7e005826097bb 0x124a4fbc5a513ed) (w 0x23407f4be18a86 0x2f9602780fa97c7 0x20b2165c2cb0fd1 0x25c52147e982e2)) (q (w 0x290e41a82d3051e 0x232a5e1c3b31785 0x25c12d4be780a2 0x1e0c0ab4be982e2) (w 0x1d542a8875897d7 0xb4c521882c97db 0x25464a882cb040e 0x2542521c03304bd)))) (q (q (q (w 0x20d416582d302e2 0xb4e00581ec8597 0xd241ac1a103cd 0x175c1c7437586ea) (w 0x25412f45d783da 0x2fbe112880692a3 0x1e0c3bf85510f0d 0x55a5f9c15717e3)) (q (w 0x87c0ab4bf5893e 0x2fe602881ec97ef 0x1bb25fdc30b07e1 0x16941f84bfd8aa2) (w 0x2ffe0d28b6a8b4b 0x10f2600c3bf0a89 0x25841304c03819a 0xb1c5fb4c05812a))) (q (q (w 0x7ba603c2ab0552 0x8941524c098086 0x28b651689da9817 0x440b58bf704bd) (w 0x303e00784c6981b 0x2202608c05103dd 0x2cdc4bf4bab9756 0xb2c34288810b86)) (q (w 0x3c58b853c9827 0x5c45df81ed0422 0x170c440859f166e 0x1a74132889a962f) (w 0x12441218546982b 0x304c0b28173130e 0x67c0d285c3044a 0x304e16586851102))))) (q (q (q (w 0x305420289290801 0x5cc12b86971112 0x1a140d285a302b2 0x170c29588810596) (w 0x1a5c4448b169253 0x24a424a81ed0bde 0x22041658685034a 0x104460a48898a56)) (q (w 0x1a34053863b0d3a 0xcd44ac48899112 0x1a32494c3fd0806 0xab415248ab9156) (w 0x67c55f49598422 0xb2c342823f130e 0x5441464abf9102 0x2efc4554b17814e))) (q (q (w 0x12445f7869b118a 0x1a74053863b04ca 0x22041658685034a 0x21ac208893e9157) (w 0x98c5df80130d1a 0x1a1415288ab02e6 0x29c31d82650596 0x2c5c5fb869d1102)) (w 0xb2c3428695157e 0x10d7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1382641371768307722),(14,65288783422205408773849233),(16,954875282531164297),(19,6693467548053696636604553487810630),(25,118209916428351),(55,836881924411169340971496931398),(61,118210855952538),(83,12416393279),(88,65289853522526062886723734),(109,9135411188751258165245873797788206449078548275226),(116,66498447071048940483936400),(117,36876185524866912287842330),(118,14631010397),(124,95),(125,13893181582),(162,194621209395299),(164,14905419600110310195234),(176,1324114368627277863),(177,1324114369164148775),(183,1094503917570736158),(206,10994736874783114616842),(218,102816753819818),(235,1058466322915647630),(254,247603725700719154157431570448),(263,127007553347743),(270,11289920815357093109778),(277,1089984367642452046),(281,119309226336310),(286,133605830852786),(324,7600878270131204579382),(325,4442229025608296464807049447227434),(335,8486321992267675230262),(349,4612231017210392829981),(357,516155),(361,96768768655511),(362,1094503917571063974),(363,891813343278653576),(368,95663820357678),(379,14794739153262386675778),(393,37781330218942359595646993),(401,517963990832963606),(413,55314481242008778347135058),(418,12175328513094859710474),(419,62871706699349633019265160),(424,102265185591326),(432,702645111263797276),(437,837753099548024890),(440,113813011087535),(442,130303671894157),(447,2398355985747641892881),(448,1026942225236975816),(453,968388282987135121),(464,1026937277300465809),(472,8412683683694915084441),(474,836884343074577904961510359124),(475,12470512453668838203410),(487,436899747228549145),(492,1103511116020621519),(495,127008760971415),(496,977391082450165909),(498,806211411226935378),(499,968369587530244159),(505,941365585442832528),(527,1026940026482163865),(529,10201276503),(559,14832844956),(560,73450951463264434129682638),(561,1099011914909311157),(566,517963990832963654),(568,4243161012903637934105),(570,33248707058217526904479769),(581,194620672491619),(582,12215115830),(584,15705358563),(585,16242229475),(586,16242262243),(602,4058752127206894788655),(603,12416606375),(606,11326751249810657181730),(607,133056142303399),(614,20106885893416695299843607646205214786),(616,1621353597059530792),(617,1621361843598065704),(621,128108541313192),(638,1783485382936592428),(642,1044948926762188973),(643,130307833036972),(650,15053043121986594258990),(651,14362542169),(652,828762947488833686),(672,4464404833902377828377),(682,37783433413497285260050489),(684,13724918087124272185396),(685,13724936101522781667380),(687,16443408564),(705,117572611304058400652607546),(709,292764215570333721),(718,113808983597131),(720,12214984767),(722,391858252256108566),(724,1751936541212688394),(725,806178421851078678),(726,2312442300355490579888528234397714),(727,14315123789751604543522),(728,15089887040847405711394),(731,3318037),(732,14499591230488700059682),(733,14647165183078376472610),(734,14794739135668052885538),(735,14499591248083033849922),(736,14462747311627888607278),(737,12215107647),(738,3186983),(740,2150183021712667094620374800023562),(741,2711851),(742,118761685909711),(744,3186995),(746,14905523218638552064018),(747,8597119600882410184846),(748,13097638698481107927106),(749,3187043),(750,70124486732194071539032209),(751,3318099),(752,1040450275608510671),(753,15052993570294320398402),(754,262473514573395310948597170186),(756,3187027),(757,14942313105852063088706),(758,16443482301),(759,15503999119),(764,127008761258150),(765,269902968788159846498022473772),(766,37178785752499914044407826),(767,414381198463688735),(768,436897547668414481),(770,824257146489102432),(772,396364600662482975),(773,828762947488833689),(774,1058472916629209118),(775,100617260548239),(832,117659958689855),(867,133055538471123),(870,981868288160776281),(974,1094495120471548102),(975,125359158403281),(976,127008090284185),(977,33247747651866065744683025),(978,2398355983548618637329),(979,4058747620858488348719),(980,126454038577241),(981,3793251340320281355636386915115090),(982,544999333566095415),(983,119311240405144),(984,1094503917638443206),(985,118761685827727),(986,436896998114123801),(987,102816552321087),(988,12215238719),(989,4464404833901572522009),(990,436897547735531551),(991,436897547735801887),(992,495447642164674619),(993,114363102445735),(994,544971292731129894),(995,118211594543306),(996,1058466873409683663),(997,100615380738099),(998,8412701699742960402574),(999,8523422700980582056135),(1000,8412692695292820635790),(1001,936862535235526815),(1002,13960339658),(1003,109412145684622),(1004,1058448728514674830),(1005,1058448729051619470),(1006,101167352111254),(1007,101167352111257),(1008,118761685827751),(1009,544999333096513592),(1010,55314923963859949501300806),(1011,128107668250740),(1012,101167352111263),(1013,12483674175),(1014,128657491705979),(1015,102266795728959),(1016,65894353100627797011603536),(1017,981851247072927834),(1018,1026938926433427615),(1019,86871082803233),(1020,102266258858047),(1021,4464548966684452061216),(1022,4612122903329330626591),(1023,127558852591791),(1024,968374535870169230),(1025,1035945567341568064),(1026,562985691509096496),(1027,133605830893746),(1028,118211527385238),(1029,1058470170803519662),(1030,102266998014131),(1031,544965794837291033),(1032,8523422700980246069390),(1033,1044962122311065775),(1034,292766964349403167),(1035,932341340871843994),(1036,8634058125027915120782),(1037,55314591967526261657600136),(1038,292766965087731744),(1039,436899746758787103),(1040,102816149790893),(1041,119859250683962),(1042,2028448957264014187371642338213922),(1043,1040449725382910154),(1044,6899906536318566621334),(1045,56524034363536096271450254),(1046,101167352037535),(1047,115459191160925),(1048,133055739773139),(1049,6604483851631446155290),(1050,1058442681200779430),(1051,117659958689849),(1052,1040432131183337622),(1053,117659958714422),(1054,6442917943),(1055,12214599737),(1056,932341891634380959),(1057,563013732813996092),(1058,963869287847886934),(1059,14315123807345938333762),(1060,98967590600828),(1061,2398355985748178763801),(1062,133606032556210),(1063,16309330098),(1064,986391133402873998),(1065,4501528034771005661234),(1066,1058448728581857446),(1067,4501528034769931788338),(1068,100065155334207),(1069,1062978718233223343),(1070,12214599743),(1071,932341340804694166),(1072,1094504467595583658),(1073,436899747228942368),(1074,36876480672772091640733722),(1075,127006881996969),(1076,1103511113872875695),(1077,6826119558373923348510),(1078,1040432130981970062),(1079,1035941174596984862),(1080,1053955573106466846),(1081,3579091738698310737949),(1082,85766269542459),(1083,563013182722654270),(1084,783712101432008750),(1085,1053928081825734717),(1086,113257147269167),(1087,113261375512640),(1088,11678236735),(1089,292764765326147615),(1090,1035945575864721494),(1091,1040432681274695830),(1092,55919313181292950509314078),(1093,1053905541636317280),(1094,103915862720668),(1095,1040455773166624934),(1096,133605831114962),(1097,4058499894839288782862),(1098,3579078218551902052378),(1099,128650310320175),(1100,128654538301536),(1101,5829716126074954776606),(1102,8523368653936024666248),(1103,1094503917638443174),(1104,563016481593032760),(1105,3210012722792375828505),(1106,127007553347726),(1107,4611978786491785805853),(1108,58829979639870),(1110,36876480528639309231087642),(1111,716158662750707862),(1112,968361341596418201),(1113,12416630957),(1114,15503515711),(1115,8486484158686758821927),(1116,544999333096251417),(1117,65289669010057027776749704),(1118,4612235521360111566877),(1119,102816753819802),(1120,1035927976296177703),(1121,37783433147766762685849629),(1122,86869271273502),(1123,1089990971020722319),(1124,128649974456375),(1125,114363102060686),(1126,4612235524110098776114),(1127,2398355982998258786326),(1128,1053944579131490446),(1129,121510196510876),(1130,806178421918326806),(1131,851216067862134816),(1132,56523849801464235422056480),(1133,69823804902812966394978326),(1134,797172872333688864),(1135,83567246254135),(1136,36876480744837932821069866),(1137,133605361385687),(1138,8043343419423005868064),(1139,702630267789516861),(1140,10604380193),(1141,129207784284330),(1142,990912328639144095),(1143,544999332492271641),(1144,125358554357967),(1145,118211795869846),(1146,33249260347934903093248014),(1147,1062978719844098255),(1148,113810192195734),(1149,1058466322848465038),(1150,927828388952268815),(1151,1089970077414260850),(1152,4464404833902042415136),(1153,8412701700842472407194),(1154,125908511481958),(1155,109413219557518),(1156,2398355985198490058781),(1157,837768498281513018),(1158,1058448728581857422),(1159,4243030392569445408806),(1160,1058470171944542378),(1161,1094498968963571890),(1162,711635265403674654),(1163,1094498968359354550),(1164,33249260347934903160397838),(1165,252231819058208793),(1166,4464391319254533922841),(1167,8634058125027579388063),(1168,7711671320714378879023),(1169,103915594293390),(1170,96218677321870),(1171,96218006151318),(1172,8412710711340798935190),(1173,12282306713),(1174,96218006151321),(1175,1022377595465416742),(1176,46849823523169655459405853),(1177,34760196392146287500435482),(1178,8523287566047618203704),(1179,134698295296056),(1180,1058466323385434319),(1181,927808051544481870),(1182,1058466323049865370),(1183,128101225529400),(1184,544992735355404313),(1185,134698295427128),(1186,35188197744665),(1187,113810661957786),(1188,972895730905194646),(1189,8080624275417260540046),(1190,932356186829086879),(1191,1094495120404332698),(1192,968375087236792473),(1193,702630265642000443),(1194,118211594215574),(1195,14430126247),(1196,102815746203699),(1197,936862535503962271),(1198,118211393175753),(1199,87420771614784),(1200,118761685573782),(1201,118211594494102),(1202,101716571013289),(1203,118211594543254),(1204,544998782736531512),(1205,8080646800015419990166),(1206,1017922378577788992),(1207,4612235524110098907218),(1208,569489294552019764384471973930),(1209,101716906582168),(1210,120410617782426),(1211,134156727894067),(1212,118761685827767),(1213,2454431560583041301546289728946210),(1214,134156726853683),(1215,1094477526070509718),(1216,1094477526070542490),(1217,109413689344150),(1218,8043744272225300602907),(1219,810742502202261534),(1220,833201669352685600),(1221,8486186851289478258712),(1222,8412557569709665771688),(1223,4501528034770401583191),(1224,1094495120471548054),(1225,1026938926232289433),(1226,133605831188693),(1227,1094498968963555482),(1228,128107534688406),(1229,4538191809097435963421),(1230,1058466322915647686),(1231,4538335941879778246681),(1232,8634067138824441004186),(1233,1053945129088696474),(1234,553991138517336086),(1235,66196141802114401211973664),(1236,1094498968359362743),(1237,37783433278374451018612767),(1238,1049465171444301974),(1239,986391685037965471),(1240,436899197540114461),(1241,3579064710501799034897),(1242,562985691509030944),(1243,36876296263881448235851818),(1244,65288783476248604570755208),(1245,1058470170803527855),(1246,436896997308620825),(1247,68916704768358342830153928),(1248,1040449725517127830),(1249,563003285842771994),(1250,549490836887814191),(1251,716156463458951310),(1252,824246703410585742),(1253,1099011914909311159),(1254,100615985512590),(1255,932347937874485393),(1256,986376289995956366),(1257,121510465020114),(1258,7895990143215137570841),(1259,436896997308817433),(1260,109413756493990),(1261,1094477526137757862),(1262,98967590600768),(1263,7711234470451952042054),(1264,102815746965565),(1265,36876185524866361928048666),(1266,549497984720027695),(1267,16443408573),(1268,127008090284182),(1269,563010432869605435),(1270,15571149026),(1271,3579091737048439660576),(1272,4612122919274396975136),(1273,32342344752912631104413710),(1274,127008023134391),(1275,3800425643785434161174),(1276,4612235521360850067547),(1277,4612122919274195189789),(1278,1089973926376063130),(1279,549495785696911422),(1280,4612122919273658318877),(1281,4058707085713667104838),(1282,252231819058208790),(1283,436897548205604886),(1284,563010432869580859),(1285,13356171447),(1286,6789122479188201341073),(1287,436897547735916576),(1288,37178786009211140923908118),(1289,396364601467789343),(1290,113808983597127),(1291,3578961118364319547417),(1292,10671562897),(1293,563010432869818430),(1294,3578961118364319547423),(1295,5276264252722291228742),(1296,563003285842837578),(1297,113813010128967),(1298,14497276114),(1299,436899747295928345),(1300,563003285842886688),(1301,8375664079363223412878),(1302,1094477526137757874),(1303,12349530290),(1304,396364600662286361),(1305,297140974714950986839901093940),(1306,8966176092744169717970),(1307,36875705900513246224801823),(1308,118208171557006),(1309,5719040153687721467986),(1310,2515308503280075497729613917339700),(1311,4612122919274396909600),(1312,824256049930616982),(1313,7932924208294122405951),(1314,109413689344166),(1315,563010433071145022),(1316,1044962122311065769),(1317,15503999081),(1318,127008761307302),(1319,9003105598140983894171),(1320,7674566194725924225164),(1321,7933054830278254051511),(1322,563016481593065532),(1323,1058466873409683661),(1324,563010432668254239),(1325,3468402267055859392541),(1326,8670987648019868508330),(1327,87971601760401),(1328,118208238706833),(1329,129207314809039),(1330,4058644027621698166801),(1331,544755279439118144216222564496),(1332,1094473127419191359),(1333,10738720922),(1334,102815075917981),(1335,100616052662414),(1336,113811735707807),(1337,4501442453732627988506),(1338,113810192195737),(1339,113810125070489),(1340,120410483581133),(1341,121510666354899),(1342,133605831123122),(1343,391843957598208031),(1344,549497984720166974),(1345,8634058125577939419334),(1346,563010433742258238),(1347,1012672734756945604285477224482),(1348,134704402981042),(1349,127005942538393),(1350,4611978786491248934941),(1351,100617260753049),(1352,133602609111123),(1353,436899747497443360),(1354,127008023134358),(1355,1026942225773822109),(1356,544983389170819097),(1357,8670987648019868377263),(1358,517974436596113470),(1359,13318999627365622546498),(1360,269902968788159846498022473789),(1361,1765468785135386664),(1362,259998239548003133278107533346),(1363,1058466873409659034),(1364,87971601793167),(1365,837769594638655542),(1366,118209245347999),(1367,118761685434451),(1368,118211594076303),(1369,810743601982406719),(1370,436896997979717657),(1371,1094504467595583690),(1372,13282200732404309229640),(1373,120407261962397),(1374,8523328098446211137672),(1376,14564376781),(1377,8929206035155875692742),(1378,127008090284191),(1379,127008761372873),(1380,1022384193407967282),(1381,1053942376617959478),(1382,824258249557745814),(1383,118761685852310),(1384,972895730301067417),(1385,1089973376687325334),(1386,130307833053387),(1387,1053955574717079606),(1388,1089998115900416159),(1389,64987511112390551941013536),(1390,96218677125262),(1391,7785075491592458690586),(1392,129207784661197),(1393,129207784562893),(1394,1044962122311000233),(1395,127008090284215),(1396,8929215044004330766538),(1397,133606435258599),(1398,130306826453197),(1399,1094498968963571893),(1400,1094478076094898330),(1401,1089990971020861590),(1402,53199119357155448965939336),(1403,9003105606939157643476),(1404,133603213639863),(1405,725115278295760944),(1406,282282369181081190045405478946),(1407,716158662750642318),(1408,932332544577454225),(1409,1044962122311327951),(1410,127008761307319),(1411,4464548950739855573017),(1412,1058466323519676623),(1413,96768768655519),(1414,12214255646),(1415,8412701696994047139994),(1416,127558852665527),(1417,563016481593163864),(1418,1058448728716075162),(1420,96218878623903),(1421,4612230989720588820512),(1422,118211460325521),(1423,127007553347729),(1424,113810125045910),(1425,4612122919274195460125),(1426,118761685901462),(1427,1026942225639629000),(1428,170161456621576387110593497139729249402946),(1429,117269494144196338226946082),(1430,819754099772031039),(1431,1058460275534569670),(1432,70730683825120790760251596),(1433,819690870134980633),(1434,4612231007314720849945),(1435,11812593815),(1436,122105197422654854925770786),(1437,1094503917571096746),(1438,2398355985747708993565),(1439,96218408689806),(1440,102816485294234),(1441,96217939001494),(1442,1026938926433222798),(1443,1067466924429287566),(1444,114363102445743),(1445,100066027626524),(1446,927841586246377526),(1447,133605831155925),(1448,96768768655505),(1449,1058449279075868826),(1450,4611978784841914384401),(1451,8966176092744169758924),(1452,129204361732238),(1453,119861331779735),(1454,109413152407694),(1455,109413219557542),(1456,819754099772031030),(1457,549499634188820511),(1458,1058448728514625695),(1459,972895727750733974),(1460,1040428282691272873),(1461,11812593834),(1462,8966135553749580988598),(1463,539806540600342913119056158737),(1464,3579091739247462580241),(1465,5829873742162616893457),(1466,8929070911222122463386),(1467,986391685037899935),(1468,64987511270063823201181838),(1469,837765749569536142),(1470,113813011112134),(1471,842269349196808334),(1472,833262149740863630),(1473,91819959640206),(1474,100617059385486),(1475,968370137890807953),(1476,6899906538516851638414),(1477,3579078226248483471389),(1478,1053962723422486682),(1479,118209245339802),(1480,986406528444915871),(1481,8412548562510411038890),(1482,100617260753046),(1483,968376735967207581),(1484,968374536943960223),(1485,4612235510914348630042),(1486,101716906541119),(1487,119858981978175),(1488,100065222320144),(1489,1098993769745629248),(1490,127005405601934),(1491,127008761053359),(1492,96768768680081),(1493,810745250309464094),(1494,129207784300717),(1495,1053944579802652841),(1496,810745250310135838),(1497,517972787127246910),(1498,4501523521824455581746),(1499,1026937277300441233),(1500,990912328639144093),(1501,8043492053604476100638),(1502,129206509478086),(1503,118209782366383),(1504,14430126223),(1505,4501523517975896342554),(1506,4501419935184466886730),(1507,436899747497377824),(1508,463919145969926223),(1509,463919145969901590),(1510,1089973376687399062),(1511,120410617364573),(1512,8670996655768945770638),(1513,927820696397815889),(1514,7600761199081552486428),(1515,100617126535310),(1516,1035941172315086919),(1517,515045623493308057539496787994),(1518,702614872478982169),(1519,101167352037519),(1520,126459072635059),(1521,824246703410593945),(1522,13893181599),(1523,114363102257303),(1524,828762948696924319),(1525,98967590600824),(1526,1089988765688963158),(1527,1094498966815842487),(1528,16242221173),(1529,1089970077414260853),(1530,124806650757288),(1531,8412557571359201657000),(1532,113811266068646),(1533,3800452665383399841814),(1534,819723859510845494),(1535,129205167063215),(1536,1099011914909573335),(1537,990912328102273181),(1538,972895729361543321),(1539,68915671624569631903293594),(1540,96218677297297),(1541,1094478076094898346),(1542,8412557571909225906343),(1543,127558852329615),(1544,113811198918822),(1545,73449069629623548162596894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79c60988890d35 0x21ac440818d0312 0x345ef486b8b86 0x7b410f8baa9113) (w 0x21ac0b8888904ba 0xb2c34288810b86 0x22ae20888a090d7 0x2f3a55fc17304b9)) (q (w 0x5b45fb4b17875e 0x16525d5c25f04c2 0x1a2a548c42f1522 0x15cc2ca4bcf8616) (w 0x1a6c0b7869897bf 0x30562b785711827 0x221a451c2771145 0x25945fa4c178136))) (q (q (w 0x1edc3204965836a 0xb0c1bf4c198596 0x2e0e5c181ec9837 0xb2c21e80b90535) (w 0x60e0c18824983b 0x55a412c77b02ad 0x57c36d4c1f8e7a 0xb2c14c4c218e7e)) (q (w 0x144428687889847 0xb8416586b8984b 0x30a601c8892984f 0x22b2269ca9f09a5) (w 0xc2c4de48ad8af6 0x2a7e1a185fe937b 0x30ae2bd85770e05 0x30b604480810c91)))) (q (q (q (w 0x1842617c21b0499 0x243a618c123023e 0x20c36e490f8596 0x18a2616cc2d0c7e) (w 0x762088c111022a 0x1dac0ab4c338596 0x30de01e8382986b 0x11c261cc77902ad)) (q (w 0xe461944718822 0x1bb40af878c8073 0x14340cd80389867 0x25d4494843a8073) (w 0xcf43ce419b877e 0xce43ce4337866e 0x2c9c47143338666 0xefc21d894f066e))) (q (q (w 0x30ee23b8386866f 0x1444185803f070d 0x30fe044824e987b 0x1dd214bc2cb052d) (w 0x61c61a4c418aea 0x8e40f581ef16fe 0x25f211cc2ab0552 0x15a43e284b30a9e)) (q (w 0xc2c28b8a308967 0x1a4432688fb0e72 0x24400580130e96 0x15c43b7809d012e) (w 0x25f63ba85730eb6 0x11d2621c1a31815 0xebc1df874b0a2e 0x33c32685490d22))))) (q (q (q (q (w 0x311645f82830486 0x1d2c01f830b1875 0xd3406789930d22 0x68c27a82ab0682) (w 0x31141468c350a02 0x5ac2cd859f0ed6 0x23ec39c81710d8a 0x25f41318015001a)) (q (w 0x18142b9875b15f2 0x15bc3b885710ede 0x181662086fb0eea 0x19bc348810d114d) (w 0x228a4bec0cd019e 0x2f4439c4c4582be 0x24841c64c47807e 0x7dc314834f008a))) (q (q (w 0x312e0f888149893 0xab40f386910fee 0xaa40068043009a 0xb0c59e42398472) (w 0x2dac337869103e2 0x8e611c80cd019e 0xefc5e089570fb1 0x8e60d28238967b)) (q (w 0x220c27481f10a51 0x193434888910226 0x24c04c879f07ba 0x253c0cd83370876) (w 0xefc471883f12fa 0x31363ba87130ed6 0x1fc04588cf0c99 0x313c50f8104989f)))) (q (q (q (w 0x1ce41858c3d0d22 0x3e421f8341069e 0x8e4362815f0b36 0x31343a586e10e26) (w 0x1dc42b8876f0c0a 0x1dd42b9875b0ade 0x287e2cf8c410df6 0x25f6389883f12f9)) (q (w 0x311e3b58037188d 0x224c6248bfb0e71 0xebc0af859b01f2 0x25f46238089143e) (w 0x8e43628c4d0e96 0x1dc430286e10e26 0x167c62086fb0ade 0x15cc3ad85710ede))) (q (q (w 0x19ba50fc6910eea 0x29ac083812f151a 0x2a342c5864c951b 0x4122c5ca6b020e) (w 0x7dc3148041189e 0x57c4be8a1f0b16 0x167c38982390d8a 0x15cc3ad8c410df6)) (q (w 0x1b843ba85710ede 0xd3427a42398c0a 0x18161d385288b17 0x9bc4bec11305cd) (w 0x2a3628e84f2943f 0x1ce25fdcc0d04c1 0xfc4494c41807e 0x7dc44148938a26)))))) (q (q (q (q (q (w 0x3126168886a988f 0x1d02626c0bb052d 0x1522627c5130a1a 0x143c1c24c51844a) (w 0x5444b94c538616 0x31562c0843092e7 0x28ba62bc16703d9 0x13c43a94c59900e)) (q (w 0xd0424384f909c6 0x16c42ab856889c7 0x316e29581450be2 0x1d3462d8bed0ad1) (w 0x316e3ac87570d52 0x5142f88b1b0b61 0x1cd262ec5910ade 0x138c302852913be))) (q (q (w 0x1a3408d8c5d09f2 0x3e4354874d1432 0x138e38787590e96 0x114423d8b1b12f5) (w 0x158428b84e30826 0x1d2c3ab86a90e4a 0x12ac265870f0eb2 0x16c42ab856a88f7)) (q (w 0x11ec43b81450be2 0x1aa43a6883718b6 0x14443ac80f90eae 0x316223dc70f059e) (w 0x1d5437b84ab844a 0x138e3ac856f0aea 0x46c2b0ca190d19 0x169a4efc70f0e96)))) (q (q (q (w 0x15440a24c5989c6 0x16bc4bd85db0ace 0x189462c847a98b7 0xb3c0fa81f303ee) (w 0x1c3c07c84870a22 0x13b4302447b83e2 0x12c0f5838d0bae 0x3e42d345d7874e)) (q (w 0x1bdc43484628c0b 0x18142b785750eaa 0x55c31285d7110a 0x129c3a7817903f6) (w 0x2eb40f8870f0eb2 0x15442ab8afc88c7 0x21a65ff86f68aaf 0x2bf63878759056a))) (q (q (w 0x165422885fb0b25 0x175c31281f90aae 0x1d34392859b110a 0x2bf438787590d52) (w 0x105c209875303e2 0x155a2fdc7570e96 0x31662ca8597036e 0x21a63ac857510d1)) (q (w 0x129c23185fb0b4d 0x11ec360886901f2 0x118e243875303e2 0x1a042fdc0a70fd1) (w 0x1c3c28b84631892 0x15b2231c47b0d82 0x1c3c3ab84cf04fe 0x317e22685ea98bb))))) (q (q (q (q (w 0x18940fc85570acd 0x1d3444284a90bae 0x1d643ab84a70d52 0x1b0462e81f10e1e) (w 0x13322abc75308f6 0x1762266c56d10ee 0x154439a8145072e 0x6dc31285930bae)) (q (w 0xb8c62d848503f2 0x114422684cd04f6 0x1c9462e855718b2 0x3e43ab86a90e9a) (w 0x2bf438787590e96 0x7c423d86c110d2 0x6d45c944cd8ea6 0x1a0437b81a50fd2))) (q (q (w 0x118c26682cb1892 0x1d3c23d86c1175a 0x118e3878753090e 0x175c312812d05d1) (w 0x1d4c57e870f0e96 0x11ec44285a688f7 0x118c07c84a710d2 0x4b44da447b8ea6)) (q (w 0x8240d286250dee 0x1d4c243847b151a 0x118c38787590e96 0xb942c3856888f7) (w 0x1d5c267827f0c0a 0x1444231870f0eb2 0x2a1a266c47b0d82 0x17c41728557857e)))) (q (q (q (w 0x15bc2718145106e 0x1d6424386a90e9a 0x51626684630e1e 0x4b432489df0c49) (w 0x1d5c1748b0708c7 0x169a266c70f0e96 0x11ec3608511028a 0x6d45ce414581f2)) (q (w 0x2a340f387e902ca 0x1a0437b86c1034a 0x51416582cf1892 0x5163a984870e1e) (w 0x11ee0d28a8d16d5 0x41c08d892d0d19 0x118a271c12b0c92 0x241c1c744638256))) (q (q (w 0x1a34536866a8baf 0x1766083811b024a 0x2be441b486985d6 0x21a437b49df84ca) (w 0xad42664805900a 0x1d62266c70f0eb2 0x51428480f9150a 0xa9c06783c0950f)) (q (w 0x2e4c122823c9727 0x272c11289a914fa 0xb2c37b8c490d02 0x1d54543870f1353) (w 0x51624381450912 0x178a231c4631369 0x276a543c451089a 0x153c4bb4b938022))))))) (q (q (q (q (q (q (w 0x27be20b89ee92ef 0x1d2a5cec45118bd 0x1922231c6f708c6 0x9b413e86dd1516) (w 0xba415f82c10b62 0x1aa43a6880504ca 0x1d443a584630bb2 0x9f60a2848b0be2)) (q (w 0x118e0b983df110d 0x138c1738265106e 0x1d4424386c10e96 0x19222f8c145056a) (w 0x1d2c583811b0ac2 0x7dc59586251636 0x1d3415a87570be2 0x51424585db0d52))) (q (q (w 0x5cc41b456184fa 0x69457e81e705ce 0x176458d8b2b0d82 0x158437b874b0eae) (w 0x1d4c3a886a90e9a 0x7c40a2848b0bb6 0x2d7c264427d84fa 0x17c60ba8a4c8ac3)) (q (w 0x118a324cb37110d 0x118e0a28751090e 0x118c526c9e50d81 0x1d2c4028265106e) (w 0x118e13e857101f2 0x2e9a572c4d715c9 0x29340a28751090e 0x15c423181f101f2)))) (q (q (q (w 0x132213ec75904fa 0x9f4387446393b2 0x1b042f8873484fb 0x5cc291856093b3) (w 0xb3c36085619026 0x1d4413e870f0d02 0x2a9a0a2c487028a 0x1d24335827d819a)) (q (w 0x2936220844708aa 0xb92553c04b03ad 0xc9c01342e5855a 0x11445268a870e6a) (w 0x1c942428483088e 0x9e2f387530e9a 0x21a22f3c2651515 0x5cc4ed486993be))) (q (q (w 0x2d424edc265106e 0x5cc5a84b5f82ea 0x31c580868c96a3 0x1d2462a80b9130a) (w 0x133443486f6930b 0x28ba434c70f0e96 0x201429c82650422 0x2fb40a289010dba)) (q (w 0x21a43aa856f0eae 0x133437b85d90eb2 0x2342266c74b0e1e 0x23c43ea46dd80a2) (w 0x1d241a787c9077a 0x1d2c3a78441088e 0x1445eb474f8eb2 0x21a64448bd6900b))))) (q (q (q (q (w 0x7c41738265106e 0x1d6437b82b5099a 0x138e387874b09c6 0x1d3c1a0834f1309) (w 0x1d4439a848f1016 0x143428885130ea6 0x7dc31286f701f2 0x12023a7c70f0d82)) (q (w 0x16c454388378aaa 0x261658d82e713de 0x15d407c874f0b4d 0x133427187590dee) (w 0x85c2f48b2a8e9f 0x111c2268539076a 0x1d3c3aa8bed14aa 0x15d415a84e30d82))) (q (q (w 0x514354874d0dee 0x1d5c38787590e96 0x2ffc3a94217899a 0xed610b84cd03e2) (w 0x14243a889db05cd 0x1c3c10b85d9076a 0xe9c58f43b58e96 0x18943a8873509c7)) (q (w 0x1b040fb85110a26 0x28aa4edc70f0e9f 0x1d4439a85f100a2 0x2dac3a985090a16) (w 0x7c44ed83b515fa 0xb9a1dac217099a 0x1c3c10b85d913be 0x4d403349db8e96)))) (q (q (q (w 0x12041c785170012 0x176407c8a4d008a 0x1d64161866b0e96 0x1b040fb8625042e) (w 0x13344ed81f115fa 0x104c24046258e1e 0x27bc1ca8b9d0bd6 0x9c1c986250e6a)) (q (w 0x17643ab80f90e4a 0x2ce41da874b042e 0x2bf436081f50b62 0x1d3426681f10ea6) (w 0x276c15f86a90582 0xed4542870f0eb2 0x19aa013c75901f2 0x11541d787491772))) (q (q (w 0x14dc1dac441088e 0x3e40a282e7106e 0x1d2c38782170bb2 0x1d542b7875717da) (w 0x1d3a10bc759004e 0x1d4c0f8821715fa 0x3e42d3870f099a 0x1d6401387550ade)) (q (w 0x14dc1da8a54842f 0x14344ec8750876b 0x12542d385090a16 0x1d542b7821709ba) (w 0x9e3ac80f9004e 0x25c10bc17112fd 0x1a0462482cb0dee 0x133601382cf0d82)))))) (q (q (q (q (q (w 0x1a04624804d10d9 0x1b0416586f7034a 0x11ea2ecc027059e 0x13342ec847b8926) (w 0xb3c36082cb0dee 0x25c4bf44cd804e 0x26a424881730bb3 0x1a0462482cb0dee)) (q (w 0x189601382cf0d82 0x18943aa8bed0769 0x13342cf81450eae 0x51601382cb0dee) (w 0x1d2a1dac00d12fd 0x27320a2c70f028a 0x1a0401344cd809a 0x19ac06484cc8c4b))) (q (q (w 0xb2c37b8c490586 0x18943ac8145004e 0xb3c38741458e1e 0x9e01381450d82) (w 0x2822061c0c30b51 0xb2c17341458596 0x13f2340c2b50c4b 0xb2c2d344fd8b76)) (q (w 0x13fc1a584f48d53 0x162e27f858a8e97 0x1d3e2a68a7d0781 0x230a41bc2710d01) (w 0x28fa461c5750596 0xb2c3e0446b88d6 0x17162e285ae8f83 0x22b24d4c5090ea1)))) (q (q (q (w 0x15fc35448ad8596 0xad4165898893b3 0x277e0ea890e93b7 0x30a14ac2cb0529) (w 0x21c2d440bf817e 0x30e16589e4810f 0x1a324f2c03f03b9 0xa443e24a09985a)) (q (w 0x111c0638a90945f 0xb2c06388330aea 0x68427a48338aea 0x6f40e384f4947f) (w 0x2a161d48bb6949b 0x156a524c1931491 0xf362b4856d079a 0x19f22adc2831371))) (q (q (w 0xb9a4dcc6790aa2 0x142c3a14afd84e2 0x15cc3b14bb78f22 0x23943904bed8ae2) (w 0x3166138866091cb 0x102c3a2839910c5 0x15bc3b248638902 0x6000821c98b7)) (q (w 0x31763cd84470ecd 0x1d9a62fc0070165 0x7dc4804c619452 0xaac0df82c898c7) (w 0x15bc2ac4c65854e 0x181c1af85970b32 0x99c59c85b10bd6 0x2a422acc1f304da))))) (q (q (q (q (w 0xbcc1f84a918ae6 0x1c40004c6785de 0x7dc40a40018286 0x31a60288ba480e3) (w 0x2692635cc490b4d 0x2f7a214c4810852 0x140c27a49a5888e 0x2f7e1338b388a07)) (q (w 0x1e4262dc57318b5 0x19a2636c5710ade 0xc2c3d34c6f8586 0x1e3c24787948f4f) (w 0x21ba638c50f0a16 0x30220b7c87102de 0x10245034c09834a 0x68c28143098612))) (q (q (w 0x31ce20586348a07 0x1fea431c8630902 0x1fea63ac67b17aa 0x31d422a879b17a6) (w 0x15e43cc47fb90c6 0x1cfa431cc5b0ed2 0x31d62898c5b8a22 0x223263bc5710edd)) (q (w 0x2d8a0e5c2a90396 0x15c43774c798a16 0x169c4e28c5a98f7 0x111c1cc873698b7) (w 0x7aa63ec481090a 0x18fa63fc19f0402 0x190a599c8df1666 0x18ea4a2c8df128a)))) (q (q (q (w 0x32061f48c2d010a 0x320e32182cf0c79 0x2462642c0890645 0x8340ab49198a22) (w 0x11245494c878416 0x3226183846c9527 0x772645c57d0edd 0x15f43a04c8d806e)) (q (w 0x9c430d4c8f8e6e 0xba417381f70c6a 0x13b62768ad49923 0x1b1638982cf0d89) (w 0x2f1a56ac8a90d31 0x111c3134bc7888e 0x111c3884c938c6e 0x2eee5dd869e992b))) (q (q (w 0x325e229844f0bc5 0x32663418afd0d39 0x166c14c81d31039 0xc2c25a4299818e) (w 0x17f603985fc896b 0x1a5a42bc59b10ad 0x26d434f4c139826 0x32762ba87689937)) (q (w 0x16042d382b50531 0x327e13282608533 0x16442ca835f1541 0x328608d88829543) (w 0x93a651c58905cd 0x5dc55e4ca583aa 0x2af600c8091008a 0x2a1a653c40b1451)))))))) (q (q (q (q (q (q (q (w 0xab40e74ca98aae 0x32b603b80ac9957 0x7264ec5811939 0x2f7c173401d850a) (w 0xa0c110895097bf 0xa661688298995f 0xbc0d18501039d 0x4940968612839f)) (q (w 0x32ce0bb84909963 0x2fb43b4857d0f29 0x9c4205856c97db 0x3f602080fc996b) (w 0xb144c34cb78116 0x316433d4cb9858e 0x1b6c138874498b3 0x2d841388bea9977))) (q (q (w 0x32f616782e896c3 0x1d8a5dac21b1769 0x1c4265fc795088e 0x43c3324cc18646) (w 0x33162bd86f09987 0x1e52663c1bd02ad 0xc2c3044cc98aee 0x102c5034ccb8816)) (q (w 0x15fc3c94ccd8616 0x4643094ccf8e0e 0x15f43b3410f821e 0x440574cd18f26) (w 0x1e242be876099a7 0x335e2ba870299ab 0x33662bf85710e11 0x1ba266dc3d50841)))) (q (q (q (w 0x169a66ec6d50afe 0x15c434f4cdf97da 0x2dcc30a4ce18d32 0xfc342410f821e) (w 0x32744114b738dea 0x1a142c0868e9047 0x242c2ba8848993b 0x15ec2ba87989217)) (q (w 0x1c242b7870499c7 0x15cc3134ce399c6 0x339e2b9876099cb 0x19ba672cce50c6d) (w 0x4644f8410b8216 0x46c08a864293e3 0x46c095863a99d3 0x192c2c0864099d7))) (q (q (w 0x169c206842899db 0x106c3a244298106 0x15f40754cef8c8e 0x33c63af815681d7) (w 0x1842679c41b0e0d 0x33bc1cc86350836 0x184a67ac4810906 0x30c661886390252)) (q (w 0x1e6a499c9330e39 0x190267bc6590836 0x115433d4cf399e6 0x12042238bd299f3) (w 0x111c67b4cfb890a 0x10343ac4cfd99ea 0x33e43cd4cff8cb2 0x33f667e8cfa99f3))))) (q (q (q (q (w 0x340608c81290c75 0x340430a81150c21 0x335e66c8cd69a03 0x28c2681c34f1015) (w 0x2c4bf4d058616 0x31b466487989a0f 0x2c7e1c98b1e98db 0x1d84664ca290f1d)) (q (w 0x336466b87949a13 0x25564aa826099af 0x31f25a7cb4f1121 0x33f464987690d9a) (w 0x31c3b44c7d99ea 0xbfc2124cd98e12 0x2740bb897e99eb 0x1d0c1cc863299fb))) (q (q (w 0x343618c84009a17 0xff420183350849 0x1f4618c87d09a1f 0x310c688c49117dd) (w 0x5b40c784c29a27 0x345e2b788489a2b 0x2f5268cc56f0eb1 0x1bda68dcbd308aa)) (q (w 0x146268ec641081a 0x5dc41645198136 0x297e04b8a5e9a3f 0x3486020809b0205) (w 0xdd2691c3bf1781 0x26c52141cd839a 0xcde250833686eb 0xa6a521c2491901)))) (q (q (q (w 0x11cc629429b8596 0x11ce2398c3c98a7 0x27ba50fc2cd143d 0xb3c3d2446988d2) (w 0x73e10581ce8f4b 0x30a3d3c50f0f4d 0x126c27e40c38afe 0x13f623289f08937)) (q (w 0x318a439c46510e5 0xb6448c49ef859e 0x1c608b80709233 0x12d24f8c117188d) (w 0x15e45da44b58a1e 0x240616689008af3 0x27125dac2d903b9 0xb64128447788ee))) (q (q (w 0x119e23387fa987b 0x23823fdc57b1839 0x21ac64c48e18a12 0x11962328832983b) (w 0x15122acc2710ab1 0xb6c61f4545891e 0x30be1658c2e9067 0x3aa0e7c2c7039d)) (q (w 0xb4450e40eb88de 0x11be16e847685a3 0x268223bc57711c1 0x2e341e183d705fe) (w 0x238644488008787 0x268604d80cf15e5 0x184a470c26111c2 0x55a50ec6270892)))))) (q (q (q (q (q (w 0x2f6451841c38386 0x8e43b64af38cb2 0x2f3e5e78696987f 0x318e380830b0de9) (w 0x320631b85710c61 0x326630e85810c4d 0x1bda692c3af08e9 0x112c331436b86d6)) (q (w 0x42433e4d278df2 0x10443294d298d3e 0x59442a4d2b8ea6 0x1bdc20586fa90ab) (w 0x1e44284878a8def 0x1e54284878e9a5b 0x26a64d487529a5f 0x34c63b6850f0e71))) (q (q (w 0x1a42699c50f0e8d 0x42e08786290216 0x43e3ba840b0eb1 0x34d638185090e01) (w 0x34de33a85090ced 0x34e63b085090ec5 0x19ba69dc56f0f35 0xefc21c4d3d86c2)) (q (w 0x2abe2028aae9a7f 0x58e2dc85c702c5 0x1e3a2e3c50b0e7d 0x102c61a473f9a66) (w 0x1f22699c84517d6 0x1c1a6a0c3af0882 0x1bdc3834d438af6 0x1bec2bf876e9a8b)))) (q (q (q (w 0x146601985189a8f 0x35266748ceb0d0d 0x26926a5c1290c3d 0x4ac3204d4d856a) (w 0xad45834d4f8de2 0x271e02389c69aa3 0x285a6a9c095004d 0x352c3214d55855a)) (q (w 0x102c1fe80269a97 0x330c3434d57880a 0x3566108829a9987 0x1c726adc2810f49) (w 0x1c422bbc71b0aee 0x196a6aec6f10b02 0x330c6afc1250236 0x1c3408d868a9987))) (q (q (w 0x1c6408d86969ac3 0x1c444f1870c9ac7 0x46c6ae49e38e36 0x2f8e0978be29acb) (w 0x359e38c85090e35 0x1c226b4c40b0ea9 0x5940f34d6b9452 0x2e742ca4d6d840e)) (q (w 0x2c6c1738b390ac6 0x105c16582b5136a 0x29c0c4828c9adf 0x143c37a4d71917e) (w 0x200c3864d738e02 0x171e2e387889aeb 0x8626c8021067d 0x318a19fc8f10711))))) (q (q (q (q (w 0x1bc226ccbd90aea 0x19923c4c2cb1892 0x22f2631c72108aa 0x143c3a04d778586) (w 0x169a2e3c5c70a12 0x110421c4d798f12 0x15d43a34d7b875e 0xd445b9803f1afb)) (q (w 0x4b409586109aff 0x32766b28c9c9b03 0x187a6b2c99508b9 0x32c665886650246) (w 0x1c5a6c1c04b15b9 0x1aa26c2c6950236 0xad42324d879046 0x36261a08c3a88cb))) (q (q (w 0x1f2e17387cb052d 0x124a6c5c23f04b5 0xd3c47d880b063a 0x363e0b886dc9b1b) (w 0x7b40f7818d1319 0x23cc1e289669b23 0x36563d286269b27 0x23ca6cbc3db015d)) (q (w 0x290c5044d99966e 0x271e04789c69413 0x1e72521cb3305d5 0xd541c847cf8f9e) (w 0x367604c8b669b37 0x367e13b8085185d 0x23ea6d0c0991641 0x128c2784da3863a)))) (q (q (q (w 0x90403e4da5893e 0x198a03ec0af016a 0x1b5a6d3c641023a 0x3ac3b44da9928a) (w 0x1c1a6d5c7950e8e 0x3c3d94dad9202 0x1d1c54f87688f67 0x184a54fc69f0f2a)) (q (w 0x169a6d7c117021a 0x2b543454db18b8e 0x3e451b4ad58d1e 0x36ce01d8636946f) (w 0x28da6dac26f1105 0x35443294db7875e 0xb2c3b7871b0f26 0x36ee3d988009b73))) (q (q (w 0x340432681110d21 0x340613887fc8223 0x1c6a6b0cd610e71 0x1c426dec76f0236) (w 0x35443254dbf8236 0xb2c3ad87670e22 0x1c3409686229aa3 0x4b43884dc18e72)) (q (w 0x4b43184dc38c4e 0x371e07c84829b8b 0x1a626dfcdbf0d1d 0x24043cd4dc99b7a) (w 0x1a1a6e5c9b50dde 0x373633286430212 0x296a6e7c1130c71 0x3e43544a5b81f2))))))) (q (q (q (q (q (q (w 0x374650c86308d53 0x374e38d812b0ca5 0x18726eac0f90901 0x1bc46a7812d1432) (w 0x376613b88da9baf 0x376e07c82cb1435 0x11726eecb330d01 0x2d9a6efc2f905f6)) (q (w 0x378e0978de1811e 0xad43a28b070c8e 0x117c16587390e1a 0x37166e2876e9bcb) (w 0x1c4a5b8c0f916e1 0x3845c74de7948e 0x24b45cc8ddc9bd3 0x24b25ccc45f1bd2))) (q (q (w 0x37ae22f8de9825e 0x18ac31089850c69 0xad416586290c2e 0x23c599461781f2) (w 0x315405c868101fe 0x36e2315c0f90686 0x4c4690862b1432 0x7dc0fa81f30c2e)) (q (w 0x11045cc8c27136a 0x379422f828f1046 0x35bc613461781f2 0x1d9c6a88deb0902) (w 0x1d6c393875d0d56 0xa3c41184410c2e 0x49c314461781f2 0x2e1c315cd810c9a)))) (q (q (q (w 0x18aa4c2c1071bd6 0x29aa5ccc1071bc2 0x28646a84d21820e 0x309c6278b991bb6) (w 0x3e41478617130a 0x142c1658de68c2f 0x379430b871b0e22 0x13c42a189828c2f)) (q (w 0xf5c22e837306d2 0x260e04d83fd0802 0x260c22f8de31bb9 0x41c6ce49838c2e) (w 0x27fc38c49839306 0xf5c22e837308c2 0x185c4c1870d144a 0x3e414788230596))) (q (q (w 0x260e45487468c2f 0xdcc2788c710b4d 0x28941eb838108ba 0x208c16589830f2a) (w 0x1d1c3c38ddf051e 0xe0607c86170ed2 0x1d1c5e98c370c6d 0x142c38d461781f2)) (q (w 0x142c39b49838e1a 0x119439c49858ec6 0x142c232876e93ff 0x27fe0b7898313fe) (w 0x3e4240855505a1 0x15566df875a85a3 0x118424783731ac9 0x2e666db8a2488c3))))) (q (q (q (q (w 0x30de386850f0e31 0x31c639b850f0ec1 0x11046ed8b9902dd 0x5be1c0828f1046) (w 0x36fc3b382b505a1 0x5bc3ad868f0e22 0xe0414788230882 0x3e41478d8682df)) (q (w 0x2a7e2208a9e85a3 0x11843c7850f05a1 0x5bc1c08747153e 0xa5c4bb859482df) (w 0x26c0708b6685a3 0x57412743819b76 0x13457f497784ea 0x29463d98a50953f))) (q (q (w 0x309a57fc10d1b9d 0x14344ffc9ff1bd2 0x3e414787411bb6 0x376c28989fe96cf) (w 0x118422f828f16ce 0x5bc6ef83dd084a 0x142c35449ff81f2 0x208c4ff87370ec6)) (q (w 0x3fa4ffc461051e 0x28ee09780f91476 0x28ec1658a3715a9 0x3f251dc28f1046) (w 0x36fc6e182d10172 0x1d6c15a8481020e 0xebc5ad8a3b0e22 0xa3c41184911122)))) (q (q (q (w 0x3f607c8425080a 0x69c05682631165 0x150c0268003001a 0x3fc08180e31562) (w 0x23c09784f109ea 0xf74212828f01c7 0x34c4232886e85a3 0xdcc1688ddb186e)) (q (w 0x36fc24042d186d2 0x3f4168875b01c6 0x10141478441084a 0xda41b98ddf08be) (w 0x27fc0b783dd08ba 0x38408140fd81f2 0x2f02168c09b1002 0x2e46d549ff875e))) (q (q (w 0x1a7c097808f01fe 0x1d1c3ca83430bfe 0x38c34f4a3b8ed2 0x109451d84810236) (w 0x117c202828f0882 0x1e1c6ef8b270eea 0x5bc1ee845d06e6 0x38e07c80fd0e42)) (q (w 0x264a07ec0f9085d 0x12844f6416f862a 0x374c3b7442f893e 0x19bc08686909477) (w 0x1dba593ccc30e26 0x1f025adc7390a16 0xacc31247c181f2 0x2b3e04e8ace8c4b)))))) (q (q (q (q (q (w 0x2d9e3158d4b0e25 0x2a225ccca270c8d 0x36c2544c9cb044a 0x47432d4d4b81f2) (w 0x2bfe6e68aff0c76 0x25fa637cc6f0e8d 0xed4081496192c2 0x35965b886fa9aa3)) (q (w 0x35be6ef83dd0849 0x360622f812f158a 0x1c0c342850b14b1 0x88c4c64d878dea) (w 0x36763d0813a931b 0x8246d5cb3713d1 0x55a6cecd811b3a 0x67c111831f10ce))) (q (q (w 0x18126d8c2a9054e 0x22041708c4f17da 0x367607c8d9d1b02 0x39c0718db11b0d) (w 0x221c2e1830101c2 0x11746b780a50156 0x36046ce845f07ba 0x294240875a814b)) (q (w 0x367420281070882 0x313c30240a581f2 0x3e46c3c2e11adf 0x36045f680a51102) (w 0x88c4338848814b 0xaa4153831f033e 0x367423786d29b3b 0x2943a387090d3e)))) (q (q (q (w 0x38c07380e11b02 0x1872052cbed08be 0x2d42070cb71170e 0x31e43424b518412) (w 0x1bc45f6844101c2 0x1872070c7030df6 0x46c0968685138e 0x1bc437d80e11a9e)) (q (w 0x38607180a50dea 0x31f263cc5c30c09 0x26341534c7d81f2 0x1e8463e498d8552) (w 0x1e842028cfa8f43 0x29b45f68c7916b6 0x3e422f80a501c2 0x1e841128bbe8f43))) (q (q (w 0x8245af47a181c2 0x23a23d0c7a118f3 0x38453687a118f2 0x337a070c45f014a) (w 0x3e439b87630a16 0x1be43888a6d1892 0x29422f80e301c2 0x1e865b8861e81c3)) (q (w 0x3e453688811b0d 0x1bd4454870299bf 0x38c0708cfb8fd6 0x36040528cde9b03) (w 0x2965f6845f01c2 0x337e07c82cf0b4d 0x1c4436187630a16 0x3845f680a50e6e))))) (q (q (q (q (w 0x46c6eb8684814b 0xe02070c6f10df6 0x12043f78789080a 0x1c0c37886fb1152) (w 0xe0607c84410dea 0x2634026820718ad 0x39e0648a6d01ce 0x170c0528bed1a95)) (q (w 0x117c1c080e70956 0x2654071845d0602 0x36f21c0c0a50922 0x35842e18ad51152) (w 0xe0407080e70956 0x117c071845d0602 0x3860528491132a 0x171c54487b90c09))) (q (q (w 0x38467d8bed0922 0x294248899501c6 0xe063d2862881c3 0x1b5a216c0f90859) (w 0x120647e87191232 0x1c443af80e718d5 0x6ec25e40e781f2 0x16442ca821d099e)) (q (w 0x8f42a7822d0ad2 0x93c108806d0a8e 0x1b7c138815f0f8a 0x39c3618a89059e) (w 0x265429584410ece 0x1be43b486ab0eba 0x22c2036c7610e22 0x38403640e78192)))) (q (q (q (w 0x38c05285c70922 0x1ffa036cbed08be 0x5d426440a5863e 0x65c5b540e1863e) (w 0x133e0648a38897b 0x169a168c04d05a1 0x35cc37888230fde 0x3e4071806d08c2)) (q (w 0x169c1688d788b4f 0x1b422f84611ae6 0xb4607c80e31046 0x1bd43f589c5184d) (w 0xb44071882301f2 0x169e0f88b6a85a3 0x1aae1b9836910b5 0x11743b1c3d713a5))) (q (q (w 0x1e26168806d0d56 0x316a259c2710965 0x279434f485b81f2 0x31d43d984cf1163) (w 0x39c45849958e8e 0x1bbc0af8995084a 0x216c2b987470f1e 0xdcc1b484f5032e)) (q (w 0xb4422f876308ba 0x1ee41708c751bbe 0x3e403684610f12 0x5ac6578bf48f13) (w 0x2744b0897f084a 0x117454483690a06 0x22c60368ddf0ec6 0x1eaa168c2d10f12))))))))) (q (q (q (q (q (q (q (q (w 0x10943d9478981f2 0x10963b180e7099e 0x57c21289e50d1d 0x1aac27a86c3032e) (w 0x143c22e837306d2 0x377c23087610ec6 0x1cdc036845f173e 0xb4436f80e30df2)) (q (w 0xb4407186f91162 0x38e08c8b7080db 0x185208cc7a50c69 0xbaa168c65b0242) (w 0x46c34e43698b4e 0x46c34144258ee6 0x15f4325445d8dc2 0x2b2c36f445f8ca6))) (q (q (w 0x1c34441868a88c3 0xb466d782d0899f 0x1e4a115c22b0e89 0x1e522bec7450a16) (w 0x120a2d3c7470a16 0x3e421880f906f2 0xfae07c83ea86f3 0x10c2241c0f90909)) (q (w 0x3e423f443181f2 0xfbe07c83ee88ff 0xfb21f8c0f907e1 0x3e421943ed81f2) (w 0xe0e07c83828867 0xe1a1c2c0f90709 0x3e443b438781f2 0x1be07c806e890b)))) (q (q (q (w 0x280a355c0f91539 0x3e450047ab81f2 0xb8607c82e090ef 0x2c8a458c0f913d5) (w 0x3e44ec496181f2 0x271607c8c54932b 0x30a4e9c0f91435 0x3e454840c381f2)) (q (w 0x51607c814493b3 0x2a024f5c0f918cd 0x3e414c4a0181f2 0x10a607c84288533) (w 0x27ea432c0f910c9 0x3e44f149fb81f2 0x3e607c89a693c7 0x96612c800b03dd))) (q (q (w 0x23fa4d3c00b1709 0x28243414a03831a 0x2141f74a09985a 0x28e61d783ec9437) (w 0xfc2540c3410705 0x207a544c30b0766 0xd244134a918726 0x231e00588c6953b)) (q (w 0x19e2565c3990709 0x11046e3487790ee 0x105420c85e295ab 0x10663408704882b) (w 0x2d7a591c44716e1 0x26d43cc4b858402 0x49e09387a4973f 0x63452488550929))))) (q (q (q (q (w 0x221c131897317ee 0x274592485582e6 0xe1601f8384984f 0x1baa616c3931b8d) (w 0x3346034c558fba 0x316e09682ea980f 0x120a501c1bd1405 0xa043cb4c678726)) (q (w 0x32be13f879698d7 0x177267dc4470f31 0x17760b684d7050a 0x18ca6a5cd0d0ea9) (w 0x4b434d86551432 0x35e638e811b0256 0x3ba6c0c5130c09 0x35e43b8405b80b6))) (q (q (w 0x361e14188fe9af3 0x18126cec03f1875 0x160c4234daf9a5a 0xce419a899c9b63) (w 0xce62028c66866b 0xbac173817b0aad 0x2f162cf8bc49b6f 0xddc2cf80f313c5)) (q (w 0xc2c2d240f387e2 0x41405c89e28b4b 0x1a1c03f84270b3e 0x278c01b838693c7) (w 0x109c07983770b46 0x169418584dd0686 0x1696208871e81e7 0x103432180a71111)))) (q (q (q (w 0x257c020861f1366 0x29c1e786429367 0x24ca1e7c44904be 0x2e404b83cf044a) (w 0x33c38880c90cca 0x48c52f861e879f 0x2be44d04123820e 0x1c3c499c033105a)) (q (w 0x3243328123079e 0x1c4c2068b8a8247 0x1bc408380cf0e22 0x90c6c843cf8596) (w 0xf3c09b49a198a2 0x170a06cc0d9013e 0x190c053813315f2 0x36616586f101b2))) (q (q (w 0xfbc1838527071d 0x1c640f68bcb0e1a 0x29c32180831102 0x29c32185a50d0e) (w 0x278e4f9861e879f 0xe424f9c41107dd 0x1fc1f848199032 0x36e615183c29797)) (q (w 0x3ca4ecc44b13b1 0x5c444040f38766 0x3cc4b64dbb8b86 0x4c3ec871b092a) (w 0x220416586f10016 0x36ec04e870f0e3a 0x170c16586f115f2 0x25b66dd826081e7)))))) (q (q (q (q (q (w 0x170a079c5c301e6 0x36e44d3496d92da 0xddc0b8800b0fb2 0xb2c37888810b86) (w 0x27ce4f9871e9b73 0x2740b88db904b9 0x3cc388896d15f2 0x170c44082cb0de2)) (q (w 0x13241a0897081e7 0x14400981970722 0x168c2cf81711822 0x1c6c38e80f30e1a) (w 0x22042e18af9092a 0x269a079c2cb0de2 0xb2c37880f3034a 0x22043ee85c31102))) (q (q (w 0x2e5444040f38b86 0x20c4f9496d8b86 0x1a1c07980a70c86 0x22041e780511aea) (w 0xfa42e180f304a6 0x29c4b6822510aa 0x1bc444085c301e6 0x1c8242ac7170596)) (q (w 0x9944b449718aa2 0x36424b4c71f01e6 0x3cc4b6821f04a6 0xb2c37888810b86) (w 0x10144b449f38e2e 0x215438789f30f66 0x1bc44b682250e3a 0x2c42ac5c30596)))) (q (q (q (w 0x4c29184c692d3 0x1c3c4b481ed079e 0x95412b8881177e 0x3ce07985c310aa) (w 0x10b212ac4470e25 0x1c6c1a1859f0766 0xd0e1a18bc4879f 0x121c0f78197136d)) (q (w 0x4438d85a30b3e 0x2cdc1038b2c8b87 0x1edc07a87b916fe 0x88c07982cb0de2) (w 0x9541a183af0a9a 0x170c2d082cb0de2 0x168412a83cf0e3a 0x247c38687110e36))) (q (q (w 0x1c843dc80f30026 0xe4c55a87128687 0x1edc08387b917ce 0x22c32182cb0de2) (w 0x1ed436b43cf81e6 0x1c4c079808b0c86 0xd0c07a8b8d075e 0xb2c37887b7079e)) (q (w 0x443ec434381e6 0x1bc43dc85a10686 0xd0e07980970596 0x5b60b68193181d) (w 0x1c4a1e7c1a311d5 0x41407f81071366 0xb2c37880cf0686 0x33c08285a101e6))))) (q (q (q (q (w 0x3cc16586f10e22 0x8443c445c38686 0x1c8412a8551119a 0x1bc42e183b30b3e) (w 0x5cc26442558596 0xc743ec891e8f13 0x2ad23dac05302ea 0x215630f86430732)) (q (w 0x1c7a0e5c1cb09e9 0xed43dc425584aa 0x1e821dac2cb0de2 0x324332844901b2) (w 0x170c07982cb0de2 0x85c3db8105020e 0xb2c37880f30686 0x1bc46a887b681b3))) (q (q (w 0x36210bc0f30596 0x35c206cc7b90b42 0x8944bf825f0246 0x36416586f101e6) (w 0x278a06cc7130686 0x1c723d0c037008e 0x1d3a06cc25501b2 0x124400a8c110546)) (q (w 0x85c07b83e91032 0x1ee43da82550e3a 0x170c21380d90e1a 0xb2c37880f30686) (w 0xd0444a87128f6b 0x1ed43ec8015129a 0x3dc05c85c30f72 0x1c7406c870d042e)))) (q (q (q (w 0x324332834304aa 0x85e07982cb0de2 0x1bc410b81230e25 0x412091c0f30596) (w 0x1c34091885f076a 0x3cc12a871d01b2 0x14643db40d98686 0x85e2d081048247)) (q (w 0x364387809901e5 0xd0e56f895684ab 0xcc112825511c1 0x36438782cb0de2) (w 0x95410b43b581e6 0x199210bc3b501e6 0x33c38880c91262 0xb2c37880f3042e))) (q (q (w 0x22d45f089568b43 0x168438d8a9b0fb2 0x33c1da87b906ee 0x1c3c091821701ee) (w 0x3cc16586f101b2 0x25341a088948b43 0x1684386831b0b87 0x32406786650e22)) (q (w 0xed43dc82170172 0x1bc407980d90e1e 0x1c4210bc7130596 0x33c18d86650b86) (w 0xb2c37880b90192 0x85c1ba87b90e26 0xed607980d90e1e 0xed412ac2550209))))))) (q (q (q (q (q (q (w 0x85c1ba870d10b2 0xed607980d90e1e 0x1c6c1da87a10e25 0x1ee45c88711162a) (w 0x364387821706ea 0x95416586f101e6 0x3ac1da425581e6 0x32433284490172)) (q (w 0x3cc12a80cf0e22 0x3ae38982cb0de2 0x3ac38d83430fb1 0x3dc33287110892) (w 0x95405c80c9019e 0x1c4c10b83750f72 0x3cc06c870f0246 0x366165859f0de2))) (q (q (w 0x28c2075c21b14fd 0x2d640ab40f3860e 0x1dbc01c86908247 0x3ac37040398c52) (w 0x190c04286d6842f 0xd0e5998da884ab 0x30ba1dac21b0535 0x31c21945a184de)) (q (w 0x1e8661286048b87 0x19ba3dacc4901b1 0x216638986fb1212 0xb82440c5090edd) (w 0x80c41048958f72 0x22d6673878e9043 0x20ca466c1a506d1 0x32ec38648e184e2)))) (q (q (q (w 0xd142e5819c91d7 0x1e9446682e0833b 0x10c00c8066868b 0x24c62208dd48b97) (w 0x6e00d80911035 0x206e01883a900d1 0x18124b4cbdf1029 0x8bc2d6496d8ae2)) (q (w 0x26ce0ba8c108b5b 0x9f24dbc1811549 0x1434302427d952e 0x126024838e93c7) (w 0x10c24f9c1a90549 0x1812270c59709c2 0x10242f14a318a22 0x27ec3774aa5880e))) (q (q (w 0x2b7e15a8c22956b 0x24225acc50f0c09 0x24260788c49021a 0x2cda5c8c5ef10d9) (w 0x9c437848dd91ba 0x33a43894bc58e0e 0xd8e1b1849a97bf 0x2da25f0ca7f0d21)) (q (w 0x104450d4b69840e 0x303e2058dd49437 0xfc2624c7a50c65 0x166c0ec4ce78112) (w 0x33a4149881c99d3 0xd9c1a34293807e 0x33a600c80ae868f 0x6940f581870fb1))))) (q (q (q (q (w 0x35c6137891a9aa3 0x33c26d4c3931149 0x40a678c2850506 0x17c02d4db9820e) (w 0xa0c10f825e80b7 0x10f4469843e9b77 0x36fe629874691a7 0x79c6e1c20302ad)) (q (w 0x19426e6c21f1ada 0x373e34b876d022a 0x1934348811317bd 0x2bcc3ac4bdf9a92) (w 0xddc3ba869f19fe 0x222e445876c8eb3 0x1d443b684290ca1 0xfb2579c7610d2e))) (q (q (w 0x195258bcdd5162e 0x18126e9c6590ade 0x33043874dd790c6 0x376e4178dd49983) (w 0x27546efc2cf01b1 0x18124eacc830d8a 0x378e4318de19bbe 0x1daa473c8e70e25)) (q (w 0x1c43174d859b0a 0x37826f2c7190d2e 0x27546ea4de9989e 0x37b60d284f29bd7) (w 0x37be38085750f1d 0x1d3a6f8c5810eb5 0x22fc0ab4df3844a 0x28a437d4df58312)))) (q (q (q (w 0x347668e8dd49bef 0x3626fccc67071d 0x13c4e64dfb859a 0x1b144ea8b8a939b) (w 0x89457c8375014e 0x1b024eac103020e 0x112c2cf8d9310ca 0x197c4ea86cf0da6)) (q (w 0x1b0c04b804f0192 0x1ae435b80b9019e 0x1ada35cc86b0596 0x1afc35c8b21012e) (w 0x123235bcdfb10d6 0x377c35b46b99bf6 0x37ec246886a8d6f 0x1afc04b886a8d7f))) (q (q (w 0x63411b815693ab 0x5c40f68b7b04c6 0xb2c37f80530fd2 0x29c1518be896f7) (w 0x32409e81711822 0x275442f810316f6 0x1adc43580530d7e 0x6ac1a780d493ab)) (q (w 0x6ac1518b948357 0x14c42f817103de 0x4c4100805f12b6 0x2f5c04b80530206) (w 0x1adc435805313aa 0x2e2437a405f8d7e 0x17c35b86bf0596 0x21ac026886b020a)))))) (q (q (q (q (q (w 0x21ac35f80970d6e 0x17c07887b480bf 0xe3a0d5c60500bf 0x1f0a35bc39106ce) (w 0x14c44d246bf802a 0x111c0638297146e 0x19a41638d128f87 0x98c4b08bf502ee)) (q (w 0x24ac57c80910506 0x1d1c38682250956 0x1ce439a840b134b 0x13bc07c49d58e8a) (w 0x10a439b80cd1302 0x131c3458c750922 0x2cdc009809705c2 0x5ac0c6819312fe))) (q (q (w 0x2be4386812b00be 0x1cdc2b98b9a81f3 0x314405c80cd075e 0x3e41468243117e) (w 0x25843348af90956 0x1cd420589d50c8e 0x1d143a3870d0e72 0x26942238b9881f3)) (q (w 0x1f841df84050e6e 0x274131801512ae 0x1d1c3868739044a 0x4a424140f981f2) (w 0x1c7c1328d54934b 0xd1431a49d595f2 0x302c27787d5074e 0x2be413284ab13aa)))) (q (q (q (w 0x274c3b343458e3e 0x183c288801511f6 0x2a3c04882e104c6 0x1e3424883450cae) (w 0xd163cd84ab044a 0x131c00585211149 0x27560bb831d12fe 0x4b42128a5f0c69)) (q (w 0xd1638f8345020e 0x13bc4958cb91815 0x297c3ea8ceb1abe 0x28de08d8107074e) (w 0x28dc3088a7511d1 0x1846083812d0256 0x28de0838a7111d1 0x24ac14181cf13b9))) (q (q (w 0x28dc52f8d491986 0x184657c81070c22 0x2a3e00a801312fd 0x27400585171bf1) (w 0x120a5bdca8f0122 0x2e560138b8b8816 0x3435f8b450726 0xd143088b7b04c6)) (q (w 0x27542488225109e 0xb9460543458956 0xb841c8892109de 0x9940b8800d0d7e) (w 0xb96547849115f2 0x44c1d3838105c1 0x1934348838f0fb2 0x25fc04880970016))))) (q (q (q (q (w 0x2a3c1a2871305ca 0x12ac13289d50922 0x3e602f80f915f2 0x2132172c00d1a0d) (w 0x6fc6fa834597ea 0x8fc0c482251302 0x89412f826315e2 0x1c742bb88528c23)) (q (w 0x2daa2bbc71b0e32 0xee44b346bf8542 0x33c266484d813a 0x5ac142825a899b) (w 0x11d434c48538122 0x20e40138d2b012e 0x314424883af19fa 0x90c3c986531396))) (q (q (w 0x167c4f98a2d0506 0x11d60a88c6d0b36 0x31b423a823f15f1 0x275615089a288eb) (w 0x2be4132899b0e35 0x33406786770d32 0x31b44ea8981055a 0x2be4636499b97da)) (q (w 0x7940e2882493ab 0x275417281711702 0x266c23a8c6d0542 0x1c6c4be865283cb) (w 0x25c13282850d32 0x26040cf8b93104a 0xab44cd81e50c22 0x79623a8c6d0b3e)))) (q (q (q (w 0x1a641728d251341 0x194c04b87531a56 0xa144bf8bbf0f26 0x67c516882502ca) (w 0x11d43bd859b0b3e 0x11d663681e51816 0x2fb406688a70ced 0x167c38d81130f2a)) (q (w 0x1a64048865304ca 0x1d4e6368af1012e 0x3e24bec0cd17d9 0x5640cb859b13ca) (w 0xb84605875312fe 0x31b40f2859f08ea 0x1a640678bec88eb 0x31b40f28af108ea))) (q (q (w 0x27920f2cc6d15f2 0x1c8223ac59b0b3e 0x19f432c810905ce 0x7942b8859f19c2) (w 0x25f415689d504ca 0x302c4c08091012e 0x315c424410998da 0x1823a9c2e50352)) (q (w 0xb844f88637026e 0x7c43a981c1033e 0x9942cf872105d6 0x34a46708c6d05ca) (w 0x7b40d447538cb2 0x1d4c175815103e2 0x19640668d290e42 0x7942b8859f17da)))))))) (q (q (q (q (q (q (q (w 0x4244ea825704ca 0x140488c6d05ca 0xd146c841e5812e 0x70a1a2c1ed031a) (w 0x6fc1a241c38946 0x79457888bf1346 0x275412b8c6d05ca 0x5dc68841098212)) (q (w 0x31b4084897f13aa 0x15fc38d410999ae 0x101449b41e58de2 0x322c3ad42578a92) (w 0x196450c8636868b 0x43408e81210d3e 0x24de55489d08ea7 0x33844bec11b0ee9))) (q (q (w 0x1d4c33e80cd126e 0x2fb466b81070e42 0x24dc6de8ce09337 0x2fb466b8107019a) (w 0x194a49bc99b0ae2 0x4740908ce11ba2 0x1c6c49b8677021a 0x1c8249bc99b0ae2)) (q (w 0x266e6de857112fa 0x17721c2c5130709 0x144c6ce45dd841a 0x5be17c816e9343) (w 0x17a2c0c5810b85 0xb740ec49d193ee 0x275616e81dc83b3 0x23d24f9c57b052d)))) (q (q (q (w 0xb6c12748f58a22 0xb7616e87a293ef 0x26da2e4c1410b91 0xb2c14947a38932) (w 0x96615182588527 0x82214c1150851 0xb3c648402185f6 0x1f0e2bd87c2936f)) (q (w 0x2bca516c13f1b6d 0xb2c3e54aa99b9e 0x156616f85588f97 0x23d20b7c2fd02dd) (w 0xeac01042d985b2 0x23d606c86048043 0x2bce17382710f25 0x1e5433b86e90586))) (q (q (w 0x24dc084859f0e36 0x2dee5f68cd7019a 0x95e1df825711c5 0xfc420784af0f45) (w 0x8741e680731426 0x5ec2de85d30c06 0x9c044883314fe 0xb9c0d982bd04ae)) (q (w 0x1e143cd827105d6 0x1c8433e86ef0d6a 0x4242cf8b7b0ae2 0xa3c49b8c6d0a56) (w 0x6ce5f68cd7019a 0x95e1f685fd0ad5 0x10ea257cc7b0dd1 0x31b42a482a70bda))))) (q (q (q (q (w 0x284a2decbed19ae 0x16f41d783e9021e 0x42425781b30f36 0xb760fb82dc8b7b) (w 0xab438d859f15e5 0x12bc66b81b3054e 0x15c42e9c9370212 0xc2c67345bd8b7a)) (q (w 0x17f60288c568bdb 0x107c3cd89450ad5 0x10ec1f187cf080a 0x213c25781b312ea) (w 0x15242a789130922 0x16f40138bed077e 0x174c2b88c6d0212 0x196442587208367))) (q (q (w 0x16f60458b4287c7 0x174e66b8bed019e 0x1c6a301cc770ee9 0x25141f1857105ce) (w 0x15c43cd43e38b3e 0x33c4d147cf8f26 0x335c5f681b319c2 0x212c2e983e29097)) (q (w 0x6cc67089af055a 0x42466b8bed095e 0x32c45741b3926e 0x174e2f6874487c7) (w 0x1e8a425c9150d05 0x245613d88af83e6 0x2a5249bc8e3004d 0x2e46114945877e)))) (q (q (q (w 0x2a562ba860492eb 0x7fe2dd85cf03fd 0x42608482250fd9 0x1a7a2ddc8230c09) (w 0x15d437d45cf9b66 0x28a438947ed8eea 0x3752579c7210e22 0x1c4a5bdc4831a36)) (q (w 0x111c3254b818906 0x120c6e3840d19fe 0x353c37d440d87d2 0x2e6659a869c9727) (w 0x1b7c5ebc5730ddd 0x1a445cc869e97d3 0x1b7a5ccc63b0d1e 0x1bd262bc64b0102))) (q (q (w 0x31de3458737018e 0x31ee38885730e41 0x27da520c1871481 0x32460af8c8b8102) (w 0x1a72212c4250e3d 0x2f1436a4cb99096 0x330e6ae8604978b 0x33fe37c8cf31451)) (q (w 0x341e3908a590e21 0x1a42688c8d70549 0x15cc3ba4c419882 0xb0c3844d138eb6) (w 0x22da43ac8750cc6 0x22de45a815f17ae 0x2f5e34785730d3d 0x370a68dc17511a1)))))) (q (q (q (q (q (w 0x143c3c64d25840e 0xc6c40c4d298e8a 0x35260988a5e9a57 0x20c621e8831087d) (w 0x126a1acc3590bc9 0x70c27b41bb8376 0x371c38941c389e2 0x26442f45e58882)) (q (w 0x1c7a6a7c0d905c2 0x357e2418d558816 0xe4c6a78d9d8e1e 0x2f9c4a54d4f820e) (w 0x353a1c6c053071a 0x252e1c6871303a2 0x205c5f38d4f0e25 0x371a6a7c1d110be))) (q (q (w 0xe4c3898db398c6 0x14c4688015071e 0x353c08380cb019e 0x1f241c985e49b6f) (w 0x14c0838db703ae 0x4c47d88d08bcb 0x179447c8db78022 0x17960298d4f019e)) (q (w 0xef4249494b9296 0x234428f88f109e2 0xe4418e801503da 0x33c2f28437071a) (w 0xe364a580530e2e 0x40408180cf1b6d 0x1d3a1c6c053071a 0x2f0c38e829b0422)))) (q (q (q (w 0x65c27786f11aba 0x2640f787d90e1e 0x1c444a683410022 0x40c08080b9071a) (w 0x14c081801300a6 0x252e28686a88bcb 0x20e24a6c4470e41 0x121c249853d0422)) (q (w 0x543ec4bc38a56 0xad410d87989a9f 0x1a5a6dbcc230536 0x1baa6dec6e70112) (w 0x1bba6e1c6d50af6 0x15d43904aab9556 0x1c4c09086289b9f 0x1902090ccb10cde))) (q (q (w 0x1bf2658c6590aea 0x1bd26e8c7850aea 0x54c4854d7d9afa 0x18da485c155029e) (w 0x19f26fcc61d0aea 0x2e4a6fec6630aea 0x3574676812b1be2 0x284c1448dbc9727)) (q (w 0xfac5e783ed07d6 0x120c1cb8a868513 0x6b42e44bcf9baa 0xa614b82950052) (w 0xa5631d82810d39 0x99412f89510136 0x36e19480da92a3 0xca6202840b126d))))) (q (q (q (q (w 0x181249bc86b0c09 0x5d40f74ced98da 0x24de67089369b7b 0x37fe021801915e9) (w 0x13da700c5111bc1 0x30941704e03832e 0x381e28786469c0b 0x2ba704c0330f69)) (q (w 0x2a62120c0b50482 0x8440d94a99875e 0xdf41f84e0b94fe 0x9bc388437d8866) (w 0x45c30d44338c96 0x142c4124e0d8dae 0x383e1408664904b 0xb2c7048af90cc5))) (q (q (w 0x7240e08c0a9c23 0xfbc1bd87be8383 0x371c06d8dd48393 0xacc165881d05ce) (w 0x1dcc096863481b7 0x383e70786388f7f 0x384e63682230365 0xff270acdfd0c09)) (q (w 0x190a70bc3bb083a 0x386631c864d024a 0x1ba208ec11d0cdd 0x2f84370429f853e) (w 0x386e00a881897c3 0xc1270ec05303de 0x22e219acb09066a 0x1b5c38f864312e2)))) (q (q (q (w 0x388629588c69c3f 0x388e39080d90909 0x66a712c40b07d9 0xe1a713c7170132) (w 0x2242401c5ef1006 0x1b5a21ac435132e 0x202c0cb82e505b2 0x134170803709ee)) (q (w 0x3c264871901b2 0x200a21ac435001a 0x10f41a0804d10fe 0x257c1bb8037086a) (w 0xb943d386d6886b 0x36402682e10e32 0x373c302480392be 0x123c40186f11017))) (q (q (w 0x21fc06c8435090e 0x10d6387804f009a 0x1341bb887f11e9 0x373c378480392be) (w 0x10d6691843492bf 0x200c21a80cf12bd 0x1c4406c8de6886b 0x13443f88038e42)) (q (w 0x1c8221ac04f086a 0x1441704de793a6 0x1c6406c8511186e 0x38a46f387109c53) (w 0x364006800f05aa 0x38ae19c899c9bcf 0xe4c715879d1b39 0x379c007899d0e26))))))) (q (q (q (q (q (q (w 0x10143ce870e9b3b 0x1c7a3cec48318a6 0x10e42208e2b981e 0xebc6aa8bc89c5b) (w 0xb8423983411c5a 0x1e741cc861f0086 0x10d434380d9006e 0x348c38687190e1e)) (q (w 0x3400782d51bce 0x202a3cec7131b3a 0x3556378880b81b2 0x11f46294d9d92fe) (w 0x367436b808907de 0x23a4022870d1aea 0x348c387879d0e26 0x10d43438e291bce))) (q (q (w 0x3400782d50e32 0x23d221ac0370016 0x1e76253847d986e 0x28a2497c511125d) (w 0x28c438c4c5397be 0x379e70686829b3b 0x215a706cbd10e21 0x10e242bc5510436)) (q (w 0xefc1d683f306de 0x293c27a43f38666 0xef41a783d9127a 0x1f1c1ea87b2949f) (w 0x1c5c478831b0722 0x1c44527871c8f8f 0x15d42b9856f0de2 0xe4c4748d5e949f)))) (q (q (q (w 0xe4c6af4e2d8e26 0x24b43214e2f8e26 0x187c38981070252 0x38b67168e2f1c63) (w 0x11c71781071705 0x2e8a5c1ce2d0a4e 0x12dc12183d5090a 0x2b400b80af02ae)) (q (w 0x10c6ff8c370642 0x2d7c00c8ba9166e 0x2f7c03c80d90e2e 0x1c842938107164e) (w 0x2a141d583a707d2 0x357c5c187171c5a 0x2e02056c3930e26 0x241c4c943218726))) (q (q (w 0x106c32183ab8086 0x149c38b83a90642 0x2b4387871f0e26 0x23d40528c368643) (w 0x1c441f9871c896f 0x12dc1f9c5730ade 0x1c3c39085210642 0x106c2414321815a)) (q (w 0x1c5c6cc88f0896f 0x149c056870f0642 0x241e6b386048643 0x2f7a5c0ce3111d1) (w 0x2e041d48b870756 0x2b43878321020e 0x33a2056c5270e2e 0xc8603c841d0126))))) (q (q (q (q (w 0x10e41ea801919a5 0xc1c6ba8341098e 0x1c4422c83850706 0x2f7c03c832113a6) (w 0x36434388fd164e 0xc8638681070726 0x29ac06589d30e21 0x2864321438581b2)) (q (w 0xc841c28665023e 0x1c5c1d38a8510fe 0xb8439087130a42 0x47e08380d9015a) (w 0x29ac1f180c90b75 0x190c53a887f0116 0x187c47481210252 0x1c4c06c8107023e))) (q (q (w 0x32c2dd411f815a 0x190a094c0d90192 0x29ac0978321896e 0x1c4c1c9887f0252) (w 0x47c71741298e3e 0x1c3c04c88f2870b 0x1c5c09488f1070a 0x1c6a094c11f015a)) (q (w 0x1c3a1d4c571149e 0xfcc23743ab9716 0xe4c3868b8b0e1e 0x47c390871f0e26) (w 0xfce06c80ad05c2 0x1f1c6e3834f1929 0x1c3c302850d0e36 0xfcc47883850752)))) (q (q (q (w 0x1c4c28d83930e2e 0x36405682e10e42 0x4a46d94385823e 0x1c4c1c983850d0e) (w 0x33c7134129823e 0x15bc37887110e3a 0xeac47a85750ae6 0xc821c2c7210e3e)) (q (w 0x1c441dc8adb0126 0xeac38f80d914b2 0x1c3443f83850d0e 0x47c09483a7150a) (w 0x1c4c38f8721015a 0x55a056c3930e2e 0x243463f8e131752 0x4a61cc89a4823f))) (q (q (w 0xc8602283a7071d 0x1c642888b3f05c1 0x17c0eb8dd6870b 0xddc02f8ced06ee) (w 0x17c0228385074e 0xc8418e801506ee 0x41c5388bde8643 0x1c6c0f2894a8753)) (q (w 0x23444a582e08757 0x12de54b87c887e7 0xe1407c8a631985 0x541bb805f114a) (w 0xc8402283a7071e 0x1c6c0f283f2870b 0x3e4378805f070a 0xe9c1c7801506ee)))))) (q (q (q (q (w 0x1bc2190c0450642 0x12dc06843858756 0xeae17d8bd1077a 0x17c1c28d8f05c1) (w 0x273434343f386ee 0x349225bc0b9018e 0x356437847c78442 0x23d60b88c11032e)) (q (w 0x1c4c51b894d1c55 0x23d4131490d8e22 0x5c448688fb0026 0x383247ac3f300a2) (w 0x12de38b80b9096e 0x14425b8dcf11e9 0x1f5225bc3f30de2 0xb8247ac34f015a))) (q (q (w 0x24361bb805f1b3a 0x24344a5c0ad1149 0x10d4569490d9aba 0x23d4486800b001a) (w 0x18121f9c3f3096e 0x12de1bb805f1c52 0x17bc131848707c9 0xecc005800d096e)) (q (w 0xddc1f980f90e3a 0xf944a58d9c87cb 0x17c17080f910c6 0x1c3c19083f306ee) (w 0x1443ed43e58e22 0x12dc47a83e4896f 0xf96387832107e6 0x3e23edcb05120d)))) (q (q (q (w 0x31b43ed48f586ee 0xfcc1f280f9092a 0xddc02f870f0642 0x33416882ea8643) (w 0x7c41328d91117e 0x1eec3c643e583da 0x1eec32943f38ca2 0x1fdc1f984770f26)) (q (w 0x24400983910682 0x65c02f821f04b6 0x1440f681f11822 0x3e425b8495160a) (w 0x96a1f9c17106ee 0x20c41c882a30026 0x3044028837701f2 0x81c0ab47bb82e2))) (q (q (w 0x7b4608819f07e6 0xf946d7817100a2 0x1440b884cd00be 0x12dc24a8b0518da) (w 0x1eea1f2c37701f2 0x45c1a082eb04ca 0x1de43bd869508ee 0x133402f862d0efe)) (w 0x7b40f88c11032e 0x1254582805102e2 0xf941bb80f9096e 0x22f))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,34456821090472030252523530),(13,824251651280019604),(14,65288746528717261354746001),(16,7969912284680717410449),(19,1753174),(20,20272877118744098060168285864786772008),(25,118209916428351),(28,70727990267154225797922863),(36,936862535235395729),(45,66498631664601462463430801),(47,639039),(54,1094496220117393614),(55,102158438020457321854566470),(56,292766964282286097),(61,118210855952538),(62,65289816399338940839149704),(67,117570471175457090184601610),(82,127558852731055),(83,12416393279),(86,1712192),(88,65289853522526062886723734),(95,14351864159359312584731),(97,7181131823),(108,524351),(109,16617317568843919526204783753802522650),(112,127008761372847),(113,436899746691670033),(115,968376734893449369),(116,66498447071048940483936400),(117,4243142982560129671199),(118,14631010397),(121,896264710197075993),(124,133603213631566),(125,13893181582),(126,549489738181656602),(132,1094503366942711931),(133,86871888756769),(135,117656066662489),(136,86871620321313),(139,542282422376140263329795014721),(140,5313202760921521709088),(142,702614322790277145),(143,68915671593047181747142779),(144,10470162465),(145,8670996634326321660046),(147,292764765258981393),(148,436897547668365329),(162,8389509179),(164,14905419600110310195234),(176,1324114368627277863),(177,252569993152190513141984321570),(182,1040433231030460559),(183,14430052505),(193,16617053857906804222971016431100248073),(205,8966144560948835467414),(206,262466865186225998015146319882),(213,8188182606),(217,15704932475),(218,102816753819818),(221,32947139636549381710479394),(224,1094477526070567053),(225,1058470170803470504),(228,274852008419498889360626147350),(229,71031845229236790691594394),(230,15906078861),(231,1058448728380383377),(235,1058466322915647630),(236,4058499894839557218318),(242,128655343706176),(254,247603725700719154157431570448),(255,247607352588871973286095110160),(263,127007553347743),(267,55010367975995977589260319),(270,11289920815357093109778),(277,133054732345422),(281,119309226336310),(284,8255234144),(286,133605830852786),(288,7969808679346279465096),(298,819738700904136727),(299,20439334824658866588895419905951989782),(300,6899906540717217112215),(318,71032804604059206840443037),(324,69520835506141545387188306),(325,4442229025608296464807049447227434),(329,304557128347483404903075020831),(330,711652308370792478),(331,549472143847866394),(332,37782289463144991374442527),(333,549471593488007194),(335,8634112154473641828406),(349,4612231017210392829981),(357,516155),(360,711654512695713825),(361,96768768655511),(362,1094503917571063974),(363,891813343278653576),(364,463901001343385614),(366,4058576456033222516753),(368,11677450286),(370,133603213631631),(379,14794739153262386675778),(388,436896997912944662),(393,37781330218942359595646993),(400,117661637206080),(401,517963990832963606),(404,1094495114095239257),(409,1094495120404390089),(410,8670996655769617293516),(411,1094502817254269082),(412,119311038160928),(413,55314481242008778347135058),(415,1026937277166207174),(417,12215058489),(418,128657491189856),(419,7564079388915934544008),(424,102265185591326),(428,262473514573408822846990909450),(432,702645111263797276),(433,32947139713105627036581922),(436,6457126073473285160992),(437,963872585039945786),(440,113813011087535),(442,968374537145278527),(444,302090920856209824533436432410),(446,302090920634826372702982586390),(447,2398355985747641892881),(448,5313094674530464817184),(449,495439944778072078),(450,128655343222831),(451,495439394686681102),(453,968388282987135121),(454,986402129592967232),(464,1026937277300465809),(468,113811735642145),(469,4929207434422672393067064959680654),(472,8412683683694915084441),(474,4501523500381562552346),(475,12470512453668838203410),(481,8929278094399113904282),(486,112434676561689027270869044),(487,129207784399021),(492,1103511116020621519),(495,127008760971415),(496,977391082450165909),(497,986375740105891990),(499,968369587530244159),(501,48384350765126),(502,48384350765078),(503,48384350666774),(504,47834259308566),(518,8043465016612877893664),(522,123314123386405014953541657),(524,73146874838493114969554976),(527,1026940026482163865),(529,10201276503),(530,10604183585),(532,33249039117628000964960281),(534,549489738181656650),(535,1892581),(536,549489738181591066),(537,981868287690743863),(538,133606434529344),(558,819741997962543137),(559,1053962169773678616),(560,1053962171786944566),(561,1040455771086053542),(562,73446855664506345747865631),(563,7600761199081552535584),(564,544988886527975456),(565,4612122917624390877215),(566,517963990832963654),(567,67075511279647),(568,4464630029828476887065),(569,3800421135787424604191),(570,4538254852344454103071),(571,517972787932512298),(573,1090000317876494511),(574,126457662619712),(575,53332488683600),(576,69520835506141543776256047),(577,53332220182560),(578,68727195156542),(581,194620672491619),(582,12215115830),(584,15705358563),(585,16242229475),(586,16242262243),(589,32947139636544433371283490),(597,133605830910135),(599,128655075270710),(601,601675433157490283340068479014),(602,3837386685927263756335),(603,1058459724436398255),(606,11812593707),(607,133056142303399),(614,986391135013691551),(615,7600770169994171777056),(616,1621353597059530792),(617,297137347420983308888509530152),(620,8486430117692468551751),(621,128108541313192),(624,309521886154502435021900972058),(625,15503843473),(630,130305953980587),(638,4612122917624927739921),(641,1058458625931436205),(642,1044948926762188973),(643,130307833036972),(650,15053043121986594258990),(651,14362542169),(652,968374535937318975),(672,4464404833902377828377),(674,1099011915513651410),(682,119857371365409),(683,123617277192009961460531234),(684,11419096704145475143537921923813695223855988465698),(685,65288746582760457151651976),(687,16443408564),(688,127008761110703),(699,8929278100439850025010),(700,4243192539750297198647),(702,128656685858927),(704,409872651033993247),(705,117572611304058400652607546),(709,129207314784426),(718,113808983597131),(720,4243043903368260165654),(722,48934106431513),(723,128656685891695),(724,1751936541212688394),(725,806178421851078678),(726,2312442301262406305528384630046738),(727,14315123789751604543522),(728,15089887040847405711394),(731,3318037),(732,14499591230488700059682),(733,119859250577470),(734,96217939001497),(735,14499591248083033849922),(736,14462747311627888607278),(737,4501415426636164587551),(738,10884029392041627942946),(739,128658297176175),(740,262473513392659557448776220682),(741,7674638264415596781713),(742,118761685909711),(743,711647914283884559),(744,3186995),(745,62264107392649688668102687),(746,14905523218638552064018),(747,936862533759131790),(748,1094477526070509727),(749,3187043),(750,1040432130579177617),(751,3318099),(752,1040450275608510671),(753,15052993570294320398402),(754,8670902055984361103424),(755,127005875183673),(756,3187027),(757,14942313105852063088706),(758,3800421137437027655711),(759,15503999119),(760,127008761307311),(764,127008761258150),(765,824254949747793983),(766,113811266068649),(767,414381198463688735),(768,436897547668414481),(769,15704481888),(770,8188182590),(772,396364600662482975),(773,828762947488833689),(774,1058472916629209118),(775,100617260548239),(776,1094477526070411414),(779,62264992930953464291868719),(786,292766415130460189),(789,83572547919905),(804,1040432681274704047),(832,562985691509096480),(852,8188182587),(853,63229301317694),(859,113813212414094),(860,12215115839),(863,851283145722814619),(866,11677728831),(867,133055538471123),(870,981868288160776281),(878,1053956124741853350),(891,963872582959571002),(927,126457662636143),(933,129206509478058),(935,1094498968896454834),(937,68174083268637),(940,8486466131098271187023),(945,14832820437),(964,1040455772025577647),(974,113257885786176),(975,125359158403281),(976,1053968764829679663),(977,31738066224962816346259490),(978,292764765259038737),(979,3800470679781707800623),(980,126454038577241),(981,495447091603677254),(982,544999333566095415),(983,119311240405144),(984,1094503917638443206),(985,14497276047),(986,1294399),(987,102816552321087),(988,12215238719),(990,436897547735531551),(991,79172890796065),(992,7382720571),(993,37783175050993310567456799),(994,544971292731129894),(995,8966144541155210436783),(996,1058466873409683663),(997,453131393597983050157349142554),(998,8412701699742960402574),(999,15704481912),(1000,69823878775441777262977166),(1001,936862535235526815),(1002,13960339658),(1003,109412145684622),(1004,1058448728514674830),(1006,101167352111254),(1007,101167352111257),(1008,118761685827751),(1009,544999333096513592),(1010,55314923963859949501300806),(1011,128107668250740),(1012,101167352111263),(1013,12483674175),(1014,12483256416),(1015,102266795728959),(1016,65894353100627797011603536),(1017,981851247072927834),(1018,1026938926433427615),(1019,86871082803233),(1020,102266258858047),(1021,66499000662499239999717418),(1022,4612122903329330626591),(1023,127558852591791),(1024,968374535870169230),(1025,14630633536),(1026,113811735838895),(1027,133605830893746),(1028,118211527385238),(1029,7382499387),(1030,102266998014131),(1031,544965794837291033),(1032,8523422700980246069390),(1033,1044962122311065775),(1034,292766964349403167),(1035,932341340871843994),(1036,1053962173465280654),(1037,7563957791726800871560),(1038,292766965087731744),(1039,436899746758787103),(1040,12550791341),(1041,14631256187),(1042,8633886968998272032847),(1043,1040449725382910154),(1044,6899906536318566621334),(1045,56524034363536096271450254),(1046,101167352037535),(1047,115459191160925),(1048,1089991520709853338),(1049,391843957598109727),(1050,1058442681200779430),(1051,4612230989720387510304),(1052,1040432131183337622),(1053,117659958714422),(1054,6442917943),(1055,12214599737),(1056,932341891634380959),(1057,563013732813996092),(1058,963869287847886934),(1059,14315123807345938333762),(1060,98967590600828),(1061,819742001720664094),(1062,986406530190008503),(1063,16309330098),(1064,986391133402873998),(1065,100617260703897),(1066,45944494244546134902571040),(1067,309521584070639497802768932919),(1068,6862891409742542340128),(1069,1035941172180664367),(1070,12214599743),(1071,932341340804694166),(1072,1094504467595583658),(1073,16242131067),(1074,4501523518525920698394),(1075,127006881996969),(1076,101167352119471),(1077,10603716638),(1078,1040432130981970062),(1079,1035941174596984862),(1080,1053955573106466846),(1081,436899197539835933),(1082,102265050898493),(1083,73145768033848694544138272),(1084,783712101432008750),(1085,1053928081825734717),(1086,113257147269167),(1087,113261375512640),(1088,128650310377568),(1089,292764765326147615),(1090,1035945575864721494),(1091,1040432681274695830),(1092,12349530255),(1093,1053968764360220768),(1094,103915862720668),(1095,1040455773166624934),(1096,133605831114962),(1097,355810761995763743),(1098,12215238702),(1099,128650310320175),(1100,128654538301536),(1101,5829716126074954776606),(1102,8523368653936024666248),(1103,1094503917638443174),(1104,563016481593032760),(1105,4464503913093844484121),(1106,127007553347726),(1107,4611978786491785805853),(1108,58829979639870),(1109,4612231017210057261081),(1110,517946946456313882),(1111,259998238514953939953316651042),(1112,68726859243579),(1113,12416630957),(1114,126458467934310),(1115,8486484158688973414439),(1116,544999333096251417),(1117,65289669010057027776749704),(1118,4612235521360111566877),(1119,102816753819802),(1120,1035927976296177703),(1121,562982392370028573),(1122,86869271273502),(1123,133055538454671),(1124,128649974456375),(1125,114363102060686),(1126,71031291772808704465240096),(1127,2398355982998258786326),(1128,1053944579131490446),(1129,986400482137440410),(1130,806178421918326806),(1131,851216067862134816),(1132,56523849801464235422056480),(1133,69823804902812966394978326),(1134,6457040505080365121568),(1135,83567246254135),(1136,4464503914743111925791),(1137,133605361385687),(1138,981838050986819616),(1139,85770296361021),(1140,10604380193),(1141,113261912113209),(1142,990912328639144095),(1143,544999332492271641),(1144,125358554357967),(1145,118211795869846),(1146,133604555841719),(1147,1062978719844098255),(1148,113810192195734),(1149,1058466322848465038),(1150,927828388952268815),(1151,1089970077414260850),(1152,544971292731113504),(1153,8412701700842472407194),(1154,125908511481958),(1156,292766415130451997),(1157,15369453691),(1159,517946396499173414),(1160,1058470171944542378),(1161,1094498968963571890),(1162,2454431560280367075240319501328418),(1163,1094498968359354550),(1164,463901001410535438),(1165,252231819058208793),(1166,4464391319254533922841),(1167,8634058125027579388063),(1168,7711671320714378879023),(1169,103915594293390),(1170,96218677321870),(1171,96218006151318),(1172,8412710711340798935190),(1173,12282306713),(1174,96218006151321),(1175,1022373744959938598),(1176,121502545149984),(1177,7932942225441410998335),(1178,8523287566047618203704),(1179,128653464551454),(1180,1058466323385434319),(1181,927808051544481870),(1182,1058466323049865370),(1183,128101225529400),(1184,544992735355404313),(1185,134698295427128),(1186,1094501717742641302),(1187,113810661957786),(1188,972895730905194646),(1191,1094495120404332698),(1192,7932924208287813410846),(1193,702630265642000443),(1194,968389380955103382),(1195,14430126247),(1196,102815746203699),(1197,936862535503962271),(1198,118211393175753),(1199,12483256384),(1200,563003285641371677),(1201,118211594494102),(1202,8375664084311025746090),(1203,118211594543254),(1204,67128042189049562419845126423836885023),(1205,8080646800015419990166),(1206,68726859587646),(1207,4612235524110098907218),(1208,66528306159680),(1209,12416557208),(1210,698125016478736426),(1211,4464575970687882436630),(1212,118761685827767),(1213,2454431560583041301546289728946210),(1214,68174083268639),(1215,1094477526070509718),(1216,1094477526070542490),(1217,128656685785152),(1218,1053962173397459034),(1219,810742502202261534),(1220,833201669352685600),(1221,8486186851289478258712),(1222,73450656103665879947215002),(1223,4501528034770401583191),(1224,1094495120471548054),(1225,1026938926232289433),(1226,7382851643),(1227,1094498968963555482),(1228,128107534688406),(1229,128651115110431),(1230,1058466322915647686),(1231,4538335941879778246681),(1232,355825057190502431),(1233,1053945129088696474),(1235,100617059385495),(1236,1053968771004096598),(1237,37783433278374451018612767),(1238,1049465171444301974),(1239,986391685037965471),(1240,436899197540114461),(1241,127007485976746),(1242,562985691509030944),(1243,6715263396914772959264),(1244,1089956879851757596),(1245,1058470170803527855),(1246,3800466176182080233497),(1247,68916704768358342830153928),(1248,1040449725517127830),(1249,563003285842771994),(1250,414381198463688730),(1251,968370137823649937),(1252,824246703410585742),(1253,1099011914909311159),(1254,113811735699610),(1255,932347937874485393),(1256,463919145969770518),(1257,68726859456574),(1258,4058495388490882342926),(1259,436896997308817433),(1260,73448811145478948190920730),(1261,833234654902837280),(1262,98967590600768),(1263,34760712756848120325087279),(1264,102815746965565),(1265,67077390450735),(1266,33248374904214966652682271),(1267,16443408573),(1268,127008090284182),(1269,5839020054),(1270,15571149026),(1271,4464404830053214715921),(1272,292764765259030545),(1273,517946946456272922),(1274,127008023134391),(1275,252231818252902422),(1276,4612235521360850067547),(1277,563003285641101341),(1278,1089973926376063130),(1279,14429577299),(1280,67077390590014),(1281,8929057396574412693618),(1282,252231819058208790),(1283,436897548205604886),(1284,963870386419859479),(1285,13356171447),(1286,6789122479188201341073),(1287,436897547735916576),(1288,37178786009211140923908118),(1289,396364601467789343),(1290,113808983597127),(1291,3578961118364319547417),(1292,10671562897),(1293,544983388365709337),(1294,8043483056850581823504),(1295,292766964819157017),(1296,563003285842837578),(1297,113813010128967),(1298,14497276114),(1299,436899747295928345),(1300,563003285842886688),(1301,8375664079363223412878),(1302,1012672734756945604835501465632),(1303,37178933357983199677308966),(1304,67077122015279),(1305,297140974714950986839901093940),(1306,8966176092744169717970),(1307,113811735576609),(1308,116004383023126),(1309,128653061865505),(1310,2515308503280075497729613917339700),(1311,1062978718233125037),(1312,100617193595030),(1313,6715299425711926149152),(1314,109413689344166),(1315,563010433071145022),(1316,1040455771153162409),(1317,15503999081),(1318,129206173704365),(1320,65289927295978364233457804),(1321,7933054830278254051511),(1322,563016481593065532),(1323,1058466873409683661),(1325,414381198463688733),(1326,8670987648019868508330),(1327,100616052662417),(1328,118208238706833),(1329,129207314809039),(1330,4058644027621698166801),(1331,544755279439118144216222564496),(1332,1094473127419191359),(1333,10738720922),(1334,102815075917981),(1335,100616052662414),(1336,113811735707807),(1337,4501442453732627988506),(1338,113810192195737),(1339,113810125070489),(1340,120410483581133),(1341,121510666354899),(1342,133605831123122),(1343,391843957598208031),(1344,914291202865094670),(1345,8634058125577939419334),(1346,125358554357905),(1347,123315045737123898500644930),(1348,4243215057748434214934),(1349,127005942538393),(1350,129207784317098),(1351,133604018970807),(1352,941305654608658463),(1353,436899197539844125),(1354,68726859219003),(1355,1026942225773822109),(1356,950326047667380249),(1357,8670987648019868377263),(1358,8523382168583667310797),(1359,788217356501598353),(1360,20771662175345085356104910423816994882),(1361,1765468785135386664),(1362,123314123386405015691821122),(1363,8670956117324985655441),(1364,569518312424362039602697781310),(1365,102266796204086),(1366,118209245347999),(1367,118207567044691),(1368,118211594076303),(1369,810743601982406719),(1370,6715051740376267489309),(1371,1094504467595583690),(1372,13282200732404309229640),(1373,120407261962397),(1374,1040445325658235025),(1375,1040432681274720431),(1376,14564376781),(1377,8929206035155875692742),(1378,127008090284191),(1379,127008761372873),(1380,1022384193407967282),(1381,4058720588815363350542),(1382,824258249557745814),(1383,118761685852343),(1384,972895730301067417),(1385,1089973376687325334),(1386,121502545084448),(1387,1053955574717079606),(1388,1089998115900416159),(1390,96218677125262),(1391,4612235493320014774298),(1392,129207784661197),(1393,129207784562893),(1394,127008761045161),(1395,127008090284215),(1396,8929215044004330766538),(1397,133606435258599),(1398,130306826453197),(1399,1094498968963571893),(1400,1094478076094898330),(1401,119852673531936),(1402,53199119357155448965939336),(1403,9003105606939157643476),(1404,133603213639863),(1405,725115278295760944),(1406,4464404833902378016800),(1407,86871888822305),(1408,932332544577454225),(1409,1044962122311327951),(1410,127008761307319),(1411,4464548950739855573017),(1412,1058466323519676623),(1413,96768768655519),(1414,12214255646),(1415,8412701696994047139994),(1416,127558852665527),(1417,563016481593163864),(1418,1058448728716075162),(1419,66194370657973198062354454),(1420,96218878623903),(1421,4612230989720588820512),(1422,118211460325521),(1423,127007485730897),(1424,113810125045910),(1425,4612122917624323768337),(1426,118761685901462),(1427,10604478497),(1428,170161456621576387110593497139729249402946),(1429,117269494144196338226946082),(1430,819754099772031039),(1431,1058460275534569670),(1432,70730683825120790760251596),(1433,100065759207481),(1434,4612231007314720849945),(1435,11812593815),(1436,122105197422654854925770786),(1437,1094503917571096746),(1438,8966176086146227331247),(1439,96218408689806),(1440,102816485294234),(1441,96217939001494),(1442,1026938926433222798),(1443,1067466924429287566),(1444,114363102445743),(1445,100066027626524),(1446,927841586246377526),(1447,133605831155922),(1448,127005875363985),(1449,1058449279075868826),(1450,4611978784841914384401),(1451,8966176092744169758924),(1452,67077122154558),(1453,128656685785184),(1454,109413152407694),(1455,127005405601937),(1456,6715425585332478287929),(1457,549499634188820511),(1458,1058448728514625695),(1459,10201727009),(1460,127005338452137),(1461,11812593834),(1462,8966135553749580988598),(1463,539806540600342913119056158737),(1464,436899746691678225),(1465,7600896314764337471503),(1466,8929070911222122463386),(1467,986391685037899935),(1468,64987511270063823201181838),(1469,7600761199081552543776),(1470,113813011112134),(1471,842269349196808334),(1474,127005338476689),(1476,6899906538516851638414),(1477,544988887064903712),(1478,1053962723422486682),(1479,118209245339802),(1480,1040455771018879146),(1481,981886983549706273),(1482,963836847220981792),(1483,968376735967207581),(1484,981871590386171934),(1485,4612235510914348630042),(1486,122408351372412926619615298),(1487,8928737577771030937632),(1488,100065222320144),(1490,127005405601934),(1491,127008761053359),(1492,96768768680081),(1493,69823878640316744065187990),(1494,129207784300717),(1495,1053944579802652841),(1496,810745250310135838),(1497,517972787127246910),(1498,4058531420036948869134),(1499,1089999766509469807),(1500,990912328639144093),(1501,981871586695684126),(1502,129206509478086),(1503,118209782366383),(1504,14430126223),(1505,68613292559673589710610514),(1506,102266795671609),(1507,563003285842821152),(1508,463919145969926223),(1509,83018967040070),(1510,1089973376687399062),(1511,1010196854678518973768973959200),(1512,8670996655768945770638),(1513,927820696397815889),(1514,7600761199081552486428),(1515,119857371635742),(1516,1035941172315086919),(1517,515045623493308057539496787994),(1518,702614872478982169),(1519,10604445729),(1520,6715326464353798389810),(1521,824246153520562329),(1522,13893181599),(1523,114363102257303),(1524,119858982248502),(1525,98967590600824),(1526,15705260155),(1527,1094498966815842487),(1528,16242221173),(1529,1089970077414260853),(1530,124806650757288),(1531,8412557571359201657000),(1532,113811266068646),(1533,8412557571909225906326),(1534,819723859510845494),(1535,129205167063215),(1536,1099011914909573335),(1537,990912328102273181),(1538,972895729361543321),(1539,68916852234211894783967389),(1540,1058448728514674833),(1541,1094478076094898346),(1542,8412557571909225906343),(1543,544988887400505376),(1544,113811198918822),(1545,711631420401696798),(1546,1040418383730794526),(1547,8523364137141049614495),(1548,819743103312715800),(1549,37781330218935761519222801),(1550,6715326447309556023326),(1551,927840490828922958),(1552,8486430115490425069607),(1553,549472143847800858),(1554,128658296397871),(1555,118761685901495),(1556,4058499894839288782865),(1557,128655343706227),(1558,114905475416096),(1559,517946396499173398),(1560,702645114417979425),(1561,1035927977906790439),(1562,98967590600800),(1563,126457662529600),(1564,1035926881885814886),(1565,4058639521273291726862),(1566,247725470450499606),(1567,15436046432),(1568,927828391099752463),(1569,8966176069101918019757),(1570,36573806464468972835561497),(1571,2398328957002045448209),(1572,73145325262424388827209760),(1573,797172872199274527),(1574,4501275802401721540637),(1575,128656685785135),(1576,1099011913835569335),(1577,5829855743161565667416),(1578,8929052890224193847350),(1579,8043600154838469697559),(1580,819740898450939932),(1581,3578961118364051046417),(1582,119854821285981),(1583,7969822193993452273812),(1584,8043343432067993763872),(1585,85768417288256),(1586,842272098311438490),(1587,114905475383328),(1588,127007485984943),(1589,1089933786348986393),(1590,16242262139),(1591,927827290380312637),(1592,1035947774887977050),(1593,648571678628700176),(1594,126457662529583),(1595,8043708259925788049435),(1596,15503581329),(1597,14630740032),(1598,8043708241233151008800),(1600,128652525133840),(1601,95667712679960),(1602,4243161012903638130719),(1603,125356406612113),(1604,896279553872953431),(1605,252231818252902425),(1606,5276264235127957438502),(1607,1053962173397557326),(1608,3800281511003024515097),(1609,981863890114289680),(1611,123314123386407213708361757),(1612,981886983012835344),(1613,5829463893706811899934),(1614,8043618172537729196065),(1615,100616455241785),(1616,436884901741330463),(1617,37783470180869797893832736),(1618,33549979142802918573727766),(1619,4612231007314721300512),(1620,20771215915288153484462613428554760226),(1621,8707655931444491026493),(1622,55617266144289887205113992),(1623,1089933786348986409),(1624,102264782938136),(1625,128658095661223),(1626,4464580493531110973495),(1627,720663361889706129),(1628,100066161795102),(1629,927841584031473721),(1630,292766964349526048),(1631,1053962166686457949),(1632,8043744249685446492182),(1634,102262836715584),(1635,1026919682966642856),(1636,8485961694400807108640),(1637,36573806509518714615291935),(1638,4464575989931483717654),(1639,128655343706232),(1640,128657491189880),(1642,1053968771272630374),(1643,15704998011),(1644,981886981669904411),(1645,119311374639304),(1646,1053944579600900150),(1647,67077591801903),(1648,128653464657950),(1649,16241868923),(1650,119856432111632),(1651,391858252256043039),(1653,711652310518341665),(1654,133056611336254),(1655,927825092632322126),(1656,8043613682685285965914),(1657,837753100084912186),(1658,119310770569368),(1659,83571206004825),(1660,85769960824925),(1661,1089933788496765019),(1662,1094501717473976503),(1663,65893320042408579321774112),(1664,37783396411907901363773471),(1665,8670987648569691291822),(1666,3800425643785433899033),(1667,981845196201771039),(1668,8486484114706763808800),(1669,8929151952371149709393),(1670,1040450275608486038),(1671,968390482211307670),(1672,56523849873521829459984416),(1673,14630740064),(1674,1040455771018895529),(1675,810742502201974899),(1676,117655999504470),(1677,1053969318881386638),(1678,64684394222778556648734752),(1679,127005942538399),(1680,10671570977),(1681,133605361377423),(1682,125356406612143),(1683,8043618171438351753274),(1684,126457662603375),(1685,1053962174002225294),(1686,1089999768120082543),(1687,128658296504431),(1688,126457662529632),(1689,963869287847886937),(1690,1053968769125048378),(1691,1053968767111782428),(1692,1053968771272532058),(1693,8255373427),(1694,85772108242972),(1695,1094495670428688586),(1696,1058466322847604819),(1697,102262836756595),(1698,117660227149882),(1699,128655343706208),(1700,100615985537169),(1701,73148535455338447915335766),(1702,4612208489316584267835),(1703,1058455326389821582),(1704,1058448728514699406),(1705,100615582834774),(1706,12483149888),(1707,945838393240854617),(1709,4464404825654161514513),(1710,119859250683968),(1712,113260301500449),(1713,1035914782559707169),(1714,6862603170020273160209),(1715,128658296397888),(1716,8929187968523784953945),(1717,6862625694617493258272),(1718,100617059385513),(1719,1053955570690146351),(1720,292764215704543257),(1721,1035941176476033082),(1722,1035945575864393792),(1723,4612235521360111607837),(1724,16241279009),(1725,120410079993939),(1726,113262180917326),(1727,7600896314768699547663),(1728,67075511402543),(1729,113811198918801),(1730,15369224225),(1731,73146838206245638688153714),(1732,7489873533320495882254),(1733,6973693518111768363158),(1734,73148683042801838890270862),(1735,1053956124741918895),(1736,68915671633582329186009230),(1737,1089990971021189270),(1738,65891770236650222722080800),(1739,65289853522512868277403784),(1741,8634058125027982229646),(1743,4464630027627574779929),(1744,118211392823450),(1745,1058472920723611790),(1746,15772459210),(1747,6862891440529069260833),(1748,127007485706321),(1749,1040450275608232111),(1750,6862481561285260869664),(1752,168800493185677839290464912911126164422714),(1754,2398324453952173891609),(1755,73144513385005465263751194),(1756,87421241901089),(1757,842273747780182166),(1758,127005338452110),(1759,7600617061352817164302),(1760,113259361976353),(1761,1089973376619864118),(1762,1053921484755968033),(1763,53332488618016),(1764,128653464518689),(1765,819690870269149216),(1766,68915671624574580175487142),(1768,12483256421),(1769,133051108515864),(1770,53332488683552),(1771,133055537594430),(1772,571996609764109536384212213782),(1773,7748335157168787095584),(1774,6715299458697476399136),(1775,516143),(1776,8188182575),(1777,133055537594415),(1778,8486213921819201077295),(1779,819742003264143393),(1780,128656685875247),(1781,64683951500920787619536928),(1782,1062978719843836079),(1783,126456320450662),(1784,119855022604347),(1785,8966135553199758074039),(1786,8412557572458243481754),(1787,6862751795407059632160),(1788,102264246067216),(1789,516151),(1790,102265051373596),(1792,8188125231),(1793,129207784521771),(1794,1053968768319742014),(1795,927825093571960856),(1796,14429921343),(1797,8633630217082751082527),(1799,702645112874147868),(1800,8966085994358510182428),(1801,128655411290235),(1802,837755299980361756),(1803,1094492921246458006),(1804,85772107784216),(1805,1053962173465026702),(1806,8634058125026035843231),(1807,819738702783455296),(1808,119861197004915),(1809,7718420544),(1810,544988887064920086),(1812,126453434671168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e821f2c0cf1399 0x3e424a8c6d160a 0x17c190811705c2 0x378417043f386ee) (w 0x18da3d0c37700be 0x65c16e86330ade 0xb76170849309ee 0xd3c3ea85211621)) (q (w 0x17c16e87a08f77 0x1e3a16ec34f06ee 0x18bc33a837f0586 0x17c17082dd0a22) (w 0x20c406682d106ee 0x121434f42d1869e 0xb4434d86970a22 0x45c17083f30f76))) (q (q (w 0xddc07c832100be 0x20a427b411787ca 0x20c424980150026 0x3e41a787bb11f6) (w 0x2ba168c04506ee 0x31b40d542dd87aa 0x38121f2c37701f2 0xe3c00a83e5167e)) (q (w 0x1254582804500be 0xe9c1bb80f905a2 0xecc3f94117822e 0x464431853d0a72) (w 0x99410887f71892 0x83c005888904c6 0xb840138521114a 0x2c142438495096e)))) (q (q (q (w 0xc8402f81771622 0x46608b837701f2 0x183c54183cf17ed 0xbe407d83110016) (w 0x3e424984db0a42 0x45c0c984a106ee 0x263c3a642d18232 0x127424b875d0efa)) (q (w 0x102c1f543e590c6 0x282c290838e87d7 0x2fda168c2d11112 0x3034002825d032a) (w 0x1444523419597f6 0x1d7c3b5878707e7 0x149c1e781950ef2 0xe441aa84b705c2))) (q (q (w 0x222450586b7071e 0x464249811700be 0x466168837701f2 0x1dac3c18bf10fc5) (w 0x206410f8a44832b 0x1440b884b71b22 0x28a43d28c7285a3 0x125e3d2863686ab)) (q (w 0xe0424b83551b29 0x65416882e1146e 0x9941bb80f900be 0x45c19080270232) (w 0x1e345c5876c8233 0x42443141958ea2 0x98c0c98bf68213 0x25cc168c4a104c2))))) (q (q (q (q (w 0xe9c08c435584c2 0x11b4183838e8703 0x1274518878a893b 0x1d8224ec37700be) (w 0x9a25bc8631462 0x17c28b84b7093a 0x218c08c804506ee 0x17c1708381022e)) (q (w 0x2d8a24ec8f506ee 0x1e343b9869d0a22 0x358c664453d90c6 0x378c288876d0816) (w 0x45c08c8a190a7a 0x17c08b84b70642 0x17c170802706ee 0x45e24e88f506ee))) (q (q (w 0x11408b83811149 0xa0c12d41178232 0x12760b88b3e8703 0x45e08c8045022e) (w 0x69c27980c30ef5 0x12de00588ca8233 0x14f634b82990ec1 0xbac17381f11955)) (q (w 0x1ade36384028c1f 0x264c1d083470715 0x361400c80450636 0x244479810714be) (w 0x1d361418cac8717 0x1e405783dd00b5 0xbc0e280630742 0xc44210405b95ea)))) (q (q (q (w 0x6c00e801700f2 0x1d3402d815702d6 0xe2c5388b271b0a 0x41c51b80450032) (w 0xf6c16e401b8122 0x31b407c8cd6803b 0x2b543e4405b86ee 0x45c3f68ce3077a)) (q (w 0x28dc6d288f1109a 0xd3c3ea8393074e 0x218c07c882285bb 0x16e02d837705ba) (w 0x31b40d9822519ad 0xc4604e896685bb 0xea21c5cdf10df5 0x15cc32c401b8036))) (q (q (w 0xdcc29443a18c96 0x144c6f0437386de 0x10860b882e08753 0x38623aec30713ad) (w 0x2c9c09581211432 0x2c544468b528f43 0x1f6e3d0866e8f77 0x21d23f9c50109e9)) (q (w 0x9a3fbc2ad0552 0x148c2614829944a 0x5d42f781ed109b 0x12ac62c87e2911b) (w 0x232e33d866f0cca 0x5c417085111161 0x24454582610cea 0x9947078c5911e7)))))) (q (q (q (q (q (w 0x198c43a82cb05ce 0x19943d0867d1196 0x383a465c67b0cde 0x19f433d826511e6) (w 0x23ce33182cb0cca 0x19f4331868118b2 0x23d6332866f0f42 0x3164173858f1ba9)) (q (w 0x232c47a84ab1696 0x1e8433e867b0816 0x12ca2c7c6650cde 0x143c4bd85e3145a) (w 0xc14334867506ae 0x5bc70b8b4513d2 0x105c20987b30126 0x19c433984051a7a))) (q (q (w 0x19bc33d86670cba 0x19765a78a2486af 0x2d2c62c83571ba9 0x21d416084ab0cc2) (w 0x199433787a1057e 0x9c32e83bf01da 0x2d2a1abc67d0b1e 0x1e841ab82e71c22)) (q (w 0x19bc332858f004e 0x316425588f286af 0xf7a1abc66506ae 0x28a433643df8022) (w 0x10042018405077e 0x19f400480050f42 0x31622c7c66f0cca 0x197a3d9c26504c2)))) (q (q (q (w 0x48c16586050a22 0x8dc0c886631bfa 0x19cc130897f04c6 0x124400380050006) (w 0x2dea091c357094e 0x2cfc0f68527071e 0x232e33d866b0816 0x19b447d87a70cd1)) (q (w 0x1984465865f1452 0x2425384910246 0x19ec335840b0006 0x19bc33287a10cfa) (w 0x1c1ab84870b1e 0xc49a86748007 0x19bc20586650f66 0x19ec0048007000a))) (q (q (w 0xb5a001c58f0cd6 0x377c3da865f151e 0x1616586631696 0x142c32f86dd0cd1) (w 0x15c433186050186 0x123c0bb867712fe 0xc002867d06ae 0x197c6928bf88187)) (q (w 0x181428785110cd2 0x98c4bf82211bfa 0x19d400180050ce6 0x2e441741238186) (w 0x37f443a8dd5052e 0x150c1128d570cc6 0x1e841ab867b0422 0x197a14bc6650cde))))) (q (q (q (q (w 0x19d409181711c02 0x65c68842d78186 0x19b4067865b08ea 0x3e430882d70ae6) (w 0xa5c12f82651c2a 0x5640b8865f0a22 0x19f406186750246 0x19bc3d08003000a)) (q (w 0x341433a40c38cca 0x15c407c8677091e 0x12da091c67d1bfa 0x184c3348297874e) (w 0xb5e33289f108de 0x48c16b88dd0cbd 0x383c31c8d3d0cb6 0x27404880970cd6))) (q (q (w 0xd5c33d87a10186 0xc00286650cde 0x48e3ed86648187 0x30c62c856b0cf5) (w 0xb5e2a4854f0cca 0x11d6202840b1051 0x163e337867b05ae 0x19f4309c6810cc5)) (q (w 0x1b7633280c318b2 0x19b4076857314e5 0x19aa3d0c67d0cde 0x33c1df865b1426) (w 0x2e406186610f42 0x15cc5ac466b875e 0x19d418d866d0cd2 0x9c4f48401077e)))) (q (q (q (w 0x1b7433584050816 0x19f4337867b0b1e 0x163e0918003000a 0x3164001800511b1) (w 0x19f430986650186 0x48c33280c318b2 0x48c6ed458f8b1e 0xd5c2c785431aae)) (q (w 0x184a36ec67b0cde 0x196c6ea80ed019e 0x198433e86dd14fe 0x48c33280c318b2) (w 0x163c2a18d570422 0x184e33d866f06ae 0x2f5409b8c8700cd 0x107c11180cf0726))) (q (q (w 0x143c1a68e15141e 0xc7c33486750922 0x20bc21c8bc112ce 0x14339844101da) (w 0x19bc6ab81230006 0x9c20183fd0cf6 0xd5c2c785430c26 0x163c2a18d571baa)) (q (w 0x19bc1ab867b0246 0xc00288d4826f 0x19940618c590cc2 0xb5a1abc13700fe) (w 0xab443a82a70cd6 0x1417383570cca 0x19940618c590006 0xd8404980268007))))))) (q (q (q (q (q (q (w 0x4dc09180030816 0x3012001c67b0cde 0x15bc3028b4b014e 0x19d4334850f0cfa) (w 0x24c20089e90636 0x19e42058361004e 0x19bc202867b0006 0x5c44158104800b)) (q (w 0x48e04b80c3809a 0x222209bc9b90ad5 0xc09b42d784ca 0x2f321abc0050cf6) (w 0x1f7c62c43618122 0x19ec1ab82651c1e 0x380433a43578cca 0xd5c707865f1516))) (q (q (w 0x199433d8c5904ca 0x19e42b7867c86af 0xc09b83570006 0x9a001c0050cf6) (w 0x445a240058132 0xd5e447800d026f 0x163e24f804f0fa1 0x2b62309c13114c1)) (q (w 0x19ae3c480130186 0xb3436ec48d0f69 0x25c3da47a181b2 0x2ebc110828c8f67) (w 0x221c41c897f014e 0x1f460b984950f66 0x123c382804d0fb1 0x1ed416581730fa2)))) (q (q (q (w 0x17643da47d18f42 0x1f4436781770fd6 0x37ca2ecc7a11bbe 0x1fac367822506ea) (w 0x382460b43759bbe 0x1f6e11b8cc68fa3 0x1e842ec856106e9 0xd521bac7b5084e)) (q (w 0x1fac26484c30026 0xdd43da852b0cd6 0x118a1aac177014e 0x10021aac35502ee) (w 0x26c13084bf0d6e 0x5dc19d44639c12 0x1b041d984870ae6 0x1ed4295835508c6))) (q (q (w 0x25c1ba8ddf084e 0xecc5e1433b8f6a 0x1ed404b8573004e 0x1ed41aa833b0fa2) (w 0xb343da848d06ea 0x2c8c5d0433b81b2 0x1edc083813110ba 0x41c6f586c486ab)) (q (w 0x1fac0648be301fe 0x98c52087da86eb 0x2c8c37d44638fd2 0x3524081861d020e) (w 0xb2c04b804d00be 0x12fe06c87ef0f6a 0x1ed425f80c91685 0x17a2b0c7b5012e))))) (q (q (q (q (w 0x15843da84bf06aa 0x12fe1858bca86ab 0x1ed43d9804d1711 0x15863da804d020a) (w 0xb343da848d0f66 0x11c24e45d981b2 0x77e0ef84628d6f 0x17c35b8d650c39)) (q (w 0x349c06c87ef0f6a 0x1764083842706aa 0x349c68e44638596 0x1ed42318519084e) (w 0xd5406c8da70fde 0x176437d82cb0bb2 0x17ec3f743558596 0x3643da85d906aa))) (q (q (w 0x225430587b486ab 0x118e1aa8ddf014e 0x4cc3628b710c31 0x1ed402f8463020e) (w 0xd546ef865f0896 0xf9c54486c088c7 0x364365805f00fe 0xf9e19d83551bbe)) (q (w 0x41407f80410279 0xf9e23187b507ce 0x225436780970c21 0xf9c231c7eb1bbe) (w 0x27621f3c3550f6a 0x21e432f86cf14d2 0xd541f380b901b2 0x24cc36045199bbe)))) (q (q (q (w 0xf9c05c851910ca 0x1ed42b9865f0896 0xd543f58ddf112a 0x1b04463880087cf) (w 0x118c2958ddf112a 0xd5422386c48897 0x377c25f86ca8a33 0x118c22583b300be)) (q (w 0xd543f583e70192 0xdd421387b50676 0x32422583e90a32 0xd5444a87eb07ce) (w 0xcee3da84271bbe 0x1c721aac2771915 0x48c375437585d2 0x1ed46ef82cd0d9e))) (q (q (w 0xb3616587050e3a 0x278c3c843e78c0a 0x112e1668c6d07d3 0xfa2231ca6318d9) (w 0xb341d3846314c6 0x161c3cc43e98d9e 0xf9c2b58b0708c7 0x106c1f487430a26)) (q (w 0x195436782cd0502 0x289c38e43e98e3a 0x14660af89f6897f 0x1b3a2ecca630e85) (w 0xfa43cb444b8896 0x1d9467d84be87d3 0x12fc20d8796897f 0x1c721f4c3e90caa)))))) (q (q (q (q (q (w 0x195409587a518d6 0x1b3c1f486330e3a 0x12fe0958d5a87d3 0x23fa1f4c3e90ee1) (w 0xc14007802f0042 0x6440d806700d2 0x1d92010c1350efe 0x102c6bc8a2914c6)) (q (w 0x1d0a2fdc7550ee2 0x1444289878b09c6 0x298c431460b8d9e 0x186630583e718da) (w 0x2d41208a030041 0x20c41eb8135083e 0x1dfc21f88d3087a 0x3752010c3e90032))) (q (q (w 0xb0c2cc82e70ac6 0x84066867908aa 0xb3427b84f109f2 0x2b8438e8d790ee2) (w 0x1e644318c6d0926 0x8630583e719c6 0x16661f4877f1325 0x166418a89bf1449)) (q (w 0x1d541f4877f083e 0x1d0c010834108e6 0x2b843c586cf0c32 0xf9c4318c6d0926) (w 0x24c3aa40218c16 0x1e2c010807f199a 0x18643a1877107d2 0x16663d185688043)))) (q (q (q (w 0xbac231822f03e6 0x1ac41388a0505ce 0x129c30583e7059a 0x1dc436784690042) (w 0x1c746bc86190e86 0x8bc04886ea845f 0x229a231c3e900fe 0x14a433c84bb193e)) (q (w 0x140410581cf079e 0x1e646718dbb11fe 0xb3411786eb0bba 0x31b41f4871d1af2) (w 0x118c010860b07ce 0x25844c98d68845f 0x14a433c858b0972 0x82c0e783cf0346))) (q (q (w 0x338c6dd88ff0a02 0x1c743bf85dd0f32 0x31b443183e90ee2 0x9c46518dd48973) (w 0x197e20289e88c33 0x1dc416687990c32 0x2243aa871d1af2 0xf9c23184b90dd6)) (q (w 0x86010822f0c16 0x1dc41dc8b8b0ea9 0x182c1f388631af2 0x843bf8a850726) (w 0x118e540843e845f 0x8bc23180cd10ed 0x1d0c01f879919c6 0x1b3c0108393074e))))) (q (q (q (q (w 0xf9c4318d790ee2 0x2b5421c40218c16 0x36c2117c3830682 0x1df43978455089e) (w 0x218c2138c6d09ba 0x86010879688c7 0x7dc6e385891979 0x9f460d86788973)) (q (w 0x181428987430746 0xb343bf87990972 0x1c746bc87710d9e 0x182e1c980210c66) (w 0x182c38283130f31 0x18cc38e8d79059a 0xc4e22586cf0042 0xb3430284b90f31))) (q (q (w 0x1dc46bc80210c66 0x342a25cc6cf0e3a 0x843b884b914c6 0x1762010c3130896) (w 0x1b3c18980210a26 0x1f543a140218896 0x8443186050a26 0x1e5a189c6cf059a)) (q (w 0x1d0c22587990bf6 0x8443186050a26 0x173225cc6cf059a 0xc4c1a584b9083e) (w 0x1d0c22583e90efe 0x8443186050a26 0x1e62189c6cf059a 0x1d941898393178e)))) (q (q (q (w 0x866bc87710042 0x8434d8a1907d1 0x112e0458b208627 0x1c1433c812f14d9) (w 0xfa438e82b50586 0x18ca010c0210d36 0x1b3c166831306fe 0x1e64010871d1af2)) (q (w 0xcb42b284d28043 0x2d940104185830a 0x12dc29284c48627 0x4c24a8bb71a5a) (w 0x18140108b370022 0x1f621f4cc6d059a 0xfa425cc0110016 0xa0434043e98042))) (q (q (w 0xb344c48648898b 0x23fa269c0210926 0x8424a8ae50406 0x176620589608acb) (w 0x6721bac1f106e9 0x10c40d88025005a 0x82012c0dd1846 0x302409c402d88f6)) (q (w 0xb401080df02ea 0x37b45a38a9a805b 0x7ac00a81750926 0xb407b80cf03de) (w 0x1c72016c021034a 0xdd206ec57515be 0x3743cc40f7859a 0x221c1428d8681bb)))))))) (q (q (q (q (q (q (q (w 0x20c04486550dd6 0x1e5a09cc02100fe 0x81447f419d8816 0x20e20d8c0210402) (w 0x233420c41eb846e 0x8066bc8021059a 0x99413888690dd5 0xdd6010871d0402)) (q (w 0x994010826d18a9 0x2ffc010441987d2 0x11ee1f38c6d19c6 0x342a2fdcc690041) (w 0x182e1bb80210412 0x11ec1568d7901ed 0x11ec3bf8d248c33 0xd6c23146b78042))) (q (q (w 0x342c1c180e30612 0x304401b86330e86 0x9440ac87d91812 0x1adc10f86eb0112) (w 0xa94108828f059a 0x19e40d28b770d36 0x31b430c8b53019a 0xd6e1f388630042)) (q (w 0x1804229832708c5 0x1a6c14780e314ca 0x33433c81a516ee 0x84636861916a6) (w 0x11ec30583e710c6 0x5643e2879688c7 0x84319871d1812 0xc6c1b8460b98da)))) (q (q (q (w 0x182c3754371869e 0x118c31981b1043e 0xd6c3aa83710e86 0x69430c82a50422) (w 0xf9c4318c6d0042 0x6c61f38ce308f6 0x7c438e8d79173d 0xb140648b52843f)) (q (w 0x1f642028c5e86b7 0x1e64026813d12c2 0xfa415283130476 0x19e40d281b50e3a) (w 0x249a189c02106b6 0xd6c18987bb005a 0x81c101820911fe 0x2062016c3e90042))) (q (q (w 0x14c42f80cf063a 0xfa40168bb71a5a 0x1c12016c1b10042 0x1baa016c02d043e) (w 0xb3403f8097119e 0x14c0f681590caa 0x37210fc021005a 0x69438281970172)) (q (w 0x1c72189c0211082 0x84189885f043e 0x31a4696421f805a 0xb40d88021043e) (w 0x9bc1008798843f 0x87c5db86550e3a 0x292447f42018362 0x20e415a823709a6))))) (q (q (q (q (w 0x79c0d080970f32 0x840b986490e3a 0x1e2c5db802d1af2 0x6860d887430a1e) (w 0x87c0d082010dd5 0x6845ff87048343 0x6c4010821f176e 0x68601085bd005a)) (q (w 0x7b400a8819176d 0x33c5b5804d034a 0xb40d880210342 0x2e425e80dc8403) (w 0x804382802d0042 0xdd43cb402d8342 0x6c469680dd8f32 0x3745db41a18bf6))) (q (q (w 0x60a06ec1b10342 0xf2c1b281b9065e 0x120c02b80591b8e 0x32a420c870480af) (w 0x1cbc3588799136a 0xb3438e82eb0efa 0xe746bc80f703e2 0x37401082090c66)) (q (w 0x1c7465782ea80b3 0x3740f882cd1af2 0x2ca42b185908307 0x6c42cd877d0e5e) (w 0x37540c181bb0f32 0x15c1ce839b00b2 0x1cbc35880f705d6 0x7c46bc82cd0efa)))) (q (q (q (w 0x824319871d09ba 0x80c10388ff045a 0x2d1a02bc0dd0042 0x129c24984f3002a) (w 0x1c1428a81a50fb2 0x3dc3cc89b50aae 0x35e40e8877d0d62 0x1c7426e81f10362)) (q (w 0xdc3a180dd0042 0xb434d80570076 0x37401082090c66 0xc3c5be403b8306) (w 0x10140ce8d4a80af 0x6c401d8d2d176e 0x20440f1888e80b3 0x840288bb681ef))) (q (q (w 0x120a0c1c1b10076 0x60c0cec3ef142a 0x16407b87550272 0x35e4010877f07d2) (w 0x2edc24a802d0d36 0x374696856502a2 0x1e62010c1b10076 0x1a6c6bc8815056a)) (q (w 0x37438e81f1005a 0x131a010c0210e0a 0x1dc2016c18f030e 0x6d44ee40218042) (w 0x37345b48203157e 0x6940b981e70e2e 0x132c4a0871e8077 0x2efc26386430e1e)))))) (q (q (q (q (q (w 0x2afc13280130122 0x1c8202cc1731072 0x131c26580dd9626 0x840b98ad30026) (w 0x1c3c2d2871f0076 0x3dc1b0864281ef 0x218207bc6bb0076 0x63c66389dd038e)) (q (w 0x227c2478221174e 0x16602c81730e2e 0xec0b9809d15a5 0x1aec02c80f700b2) (w 0xec24a85ee8077 0x1aec01d817311a2 0xb4468a8b3680b3 0x1c5c02c819f17ee))) (q (q (w 0xec24a881302e6 0x4c41c40598d76 0xec24a878900b2 0x12545c840598d76) (w 0x16635d80590076 0x1aa207bc0510d75 0x25fc09cc6f103ca 0x3dc01d89830016)) (q (w 0x3de35d817300b2 0x60e55f87c70c91 0x31443438a990e1d 0x190c4688097177e) (w 0x90c14188390e3e 0x60c10389dd0442 0x3dc43681ed037a 0xec35d81730e2e)))) (q (q (q (w 0x7440d4403b80b2 0xcec1d0860481ef 0x2afa0c3c64b0cb2 0x26c061418f8422) (w 0x123c5708b568187 0x22b4215853a8343 0x15d42a8821b14aa 0x194427186468353)) (q (w 0x6c631e85110a26 0x11c0818209166d 0xb5401041b18362 0x6ee22389c48373) (w 0x33ac0838a6d1725 0x18120dece190c9a 0x33ac0838a5f1832 0x33ac21381bd0362))) (q (q (w 0x6c6083862b0c9a 0x41c0d88abb0c95 0x6f63268ceb1c32 0x238a0f1c9130041) (w 0x381c328420196ae 0x8b61918766843f 0x56c419817f03b5 0xb3653f802682b7)) (q (w 0x8216ac54d0041 0x14d416a43138912 0x30ea197c3af090e 0xc4c273435b860e) (w 0x20640d985091226 0x69415187930922 0xe441a0878d032e 0x3042189c31b00a2))))) (q (q (q (q (w 0x1443c18313026e 0x23ec3fa80d6826f 0xc4e18d80510f06 0x139429c858d0f35) (w 0x8410d8489115a 0x363c2848b6d0dda 0x1e4c2488819199e 0xe441a080b90f1a)) (q (w 0xc4c383831b00a2 0x31743b94137826e 0xe441a084310627 0x2e40288c11002a) (w 0x16ac0d943658ece 0x33c34e80890c0a 0x17c3c988190a12 0x15cc3cd437586ee))) (q (q (w 0x23ec3b383650797 0x56408b86ed06ea 0x1443c681370eae 0x4de4d98c11002a) (w 0x248a1b2c0511249 0x2d041548beb00a2 0x1bd209bc13706ca 0x36043a387370532)) (q (w 0x15c432c43659046 0x15c43a043758ca6 0x6f432143e78e8e 0x106615a88ac87d3) (w 0x50e0a1813f1879 0x1512215c2c517e9 0xa2218ca350aba 0xa60bf821b04ce)))) (q (q (q (w 0x10862d185130841 0x652231c2031069 0xb84104862f0732 0xddc69885a30a26) (w 0x1804317447b8a1e 0x102c23d81ed0086 0x144c17088850f1a 0x143c1bb8d310b46)) (q (w 0xad43e144218842 0x12262b9874688f7 0x8225ec22b0ad5 0x88401043bf877e) (w 0x88e11180208443 0x82269c55d0041 0x152401044e58a8e 0x14d62a580208a2b))) (q (q (w 0x1252247c48f0041 0x150c01044958a56 0x14fe29f80208a77 0xf12114c52b0451) (w 0xeec01043c58a56 0xef61de80208777 0x821e3c52b078d 0x253c0104225844a)) (q (w 0x124e29584928a87 0x822a2c9970041 0x25fc01045479122 0x152e51a80208a93) (w 0x822a6c52b1585 0x29f4010455d8f62 0x159655b80208ac7 0x2ba22c6c52b15b1))))))) (q (q (q (q (q (q (w 0x2bdc01045918a56 0x16ae57c80208b4b 0x822fdcb6d0041 0x14ac569460b95de) (w 0x18ce5ab80208c33 0x8231ec52b16e9 0x2fbc0104655900e 0x8f611e80208cf3)) (q (w 0x8234dcaeb0041 0x300401046b191c6 0x1aee2958bf28d6f 0x82360c9cb0041) (w 0x314401046c59816 0x1b3e48b80208d97 0x82375cb3d0041 0x264401047059886))) (q (q (w 0xcde19b80208e2f 0x82199c3330041 0x1d3c010419b8336 0x1cbe59d80208e3b) (w 0x364a3a0c52b19c5 0x14ac6c647438a56 0x12ae25580208e9f 0x82036c06d0041)) (q (w 0x34fc010475599fa 0x1d964c680208eaf 0x8aa259c4b30041 0x2604010422b8a56) (w 0xf0e29583c28ee3 0x823bec89f0041 0x3e4010477f95e2 0x15de295857681f3)))) (q (q (q (w 0x27f2308c6110041 0x14ac363478b8a56 0x1e4629588628d8f 0x374a3cbc52b18d9) (w 0xb9401047998a56 0x1e86427802085cb 0x20c23d8ca8f0041 0x14ac6e147b78a56)) (q (w 0x1f1e2958db68f87 0x375a194c3290041 0x70401047d18a56 0x119623280208383) (w 0x823edc9450041 0x14ac1f24435886a 0x1f7e2958bcc87cb 0xd82335c52b0cd5))) (q (q (w 0x385c01043618a56 0x197632e80208fd7 0x823f7cdf30041 0x348c01043ab8756) (w 0x1662958058900f 0x33b20c1c1830041 0x68401048298a56 0x80610080208343)) (q (w 0x12f2010c4310041 0x14c40844318a56 0x1dac3fa8d30897b 0x18146ea8c3e8a57) (w 0x375429548119bf6 0x30c24681071022 0x264081840502ea 0x3b400a87e1009a))))) (q (q (q (q (w 0x14ae5c780cf172e 0x2923f0c31b123d 0x1f8430285c70a46 0x14ac0f687d917da) (w 0x2e3c067848d1bf6 0x1812061c0c3009a 0x33dc3ba452b9bf6 0x142c19d86048fc3)) (q (w 0x20ae1df8b8c9023 0x346a417c2710ad9 0x1740114831809a 0x131c19e802d0152) (w 0x2b1408181ed002e 0x2640268175063e 0x1bd42858702802f 0x1d6c20587668047))) (q (q (w 0x17615a8592805b 0x2a62d1850d05c1 0x1b4c170833b0d85 0x6c609581b0867b) (w 0x1b822d1c4850ddd 0x27ec37046c39baa 0x1b7411985a2906b 0x1b543e186a88b47)) (q (w 0x1f0e17c8cf48dbb 0x1bba22ac4550575 0x6dc2d8484f8ade 0x454586485d8b26) (w 0x218e1c98ad490c3 0x117636b8a1908b9 0xa1a434caab0c09 0x12346f3423f847e)))) (q (q (q (w 0x2184370428788ba 0x300a143c2870c7e 0xe9c2eb445d869a 0x2f143f145d78096) (w 0x1c7a430c7070df6 0x4b464c47bf8f7e 0x15f2436cd5d0716 0x1d9a43bc6050ada)) (q (w 0x92a05ec67b017a 0xbc034416182c2 0x6405b420b8416 0xb840548de0816f) (w 0x476095811c8497 0xfa408e8bdd0e25 0xa8c27584e4823b 0x2ee455a866089d7))) (q (q (w 0x1b8420283bf050e 0x8cc43446618d62 0x198436a82cb0d62 0x101414386c28cc3) (w 0x198635886610882 0x1b0e42385e900dd 0xd74361844d0ddd 0x1b8c60784690906)) (q (w 0x9c21382870db2 0x1984376883b0cc2 0xef4367435d8dc2 0x157457084d5060a) (w 0xc1c18586e7091e 0x198401386e506ba 0x1b0e2fa8ab886bb 0x1ce43a38ca70e89)))))) (q (q (q (q (q (w 0x102c45048698e6e 0x22160d2849490f3 0x22460ab81751631 0x15f23ecc7d90929) (w 0x36f244fcb5b0816 0x232e0d288c7809a 0x20961038825183d 0x22164d988850be1)) (q (w 0x1e5c3c880cf0f75 0x233e46589828f77 0x233a46ac2a1118d 0x7c43dd860505d2) (w 0x41c15682c5174a 0x221435c88d50202 0x55c2a0864e8f77 0x1812467c9dd17d6))) (q (q (w 0x5a43cb81ed104a 0xb2409788cf1aa2 0x235408081070f76 0x1eee35c8885055a) (w 0x2612412c6b91051 0x14dc10883b3135e 0x154426f87970a72 0x1e5c2c9857d0b4e)) (q (w 0x137e2be85a70aa2 0x15f42a8889f0ad5 0x169c26f86e91192 0x232c0138885104a) (w 0x232c41244df8f76 0x1eee04583428a6f 0x209643d850b18dd 0x41408087bb15f5)))) (q (q (q (w 0x14dc4c188250192 0x1ae40ba81ed03e2 0x13444284df1196 0x5cc3ec866a89bf) (w 0x2aca26fc04d09be 0x2eac08288bf02da 0x225436482e1012e 0x5b626f833d019e)) (q (w 0x137e43a89530e41 0xcee3af833b0f0d 0x2acc16584cd0dfd 0x54c0aa814f165a) (w 0xb8219dc33b0f6a 0x1424288877b1bda 0x1212266c4a3093e 0x127c47b45378676))) (q (q (w 0x1f143c1466b8946 0x55468b46b982be 0xb82364c153029e 0x1dec3728ded0d72) (w 0x212448585710d82 0x30e436487a10422 0x128c252849f085e 0x54c0aa814f13ba)) (q (w 0x28c461c442f8676 0x128424f82e113da 0xcec0a98155029e 0xf8c32746b9885e) (w 0x29fc03f80850d2a 0x34cc4b08673049a 0x1dac19d89dd16c2 0x1adc42287a10422))))) (q (q (q (q (w 0x1b940a7815502a6 0x1ade24f84a50d82 0x1cf2360c5110909 0x2a4289877b0cd6) (w 0xcec335c2e10a6e 0x54c0a788490d6e 0x133424246c982aa 0x127c36488131872)) (q (w 0x212435b833b0942 0x1b260aa8153029e 0x15aa29bc5370d6d 0x1de439e8b031a66) (w 0x1dec29b84cd0a16 0x128c250849f1bda 0x1adc35d87830676 0x5544ee8b611092))) (q (q (w 0x19ac0a986c9029e 0x53c42486b70676 0x18b229bc15502a6 0x27740f8820918b6) (w 0xcec0a98155029e 0x2414699462d8ed6 0xeb4302856b099a 0x5540a7830105fa)) (q (w 0x1e0c217833b02a6 0xe9c5d9873c85fb 0x18b429486bb05fa 0x14dc3af833b0942) (w 0x1dec0aa8153029e 0x2d84251849f1bda 0x5540a789dd0492 0x13344e942fd82a6)))) (q (q (q (w 0xbf437288131872 0x212419d84a1093e 0x1d7c0aa8153029e 0xcec35542fd8a6e) (w 0x2114699846c8603 0xc04289873d120a 0x5543bc84c1060e 0x12840a9814f093e)) (q (w 0x1d7c360833b05c2 0x54c0a788490a6e 0xcec17e82e102aa 0x2414266860485fb) (w 0x37b43bd88a90e7a 0x1d7c17e85a50d72 0xc0c252849f0a6e 0xbf6217833b0946))) (q (q (w 0x193c34a812f102d 0x2c1c05c80c70ce6 0x1d7c22381bb14b6 0x1cf40e18341069e) (w 0x127c284850f0ef6 0x277415a876b0676 0x6ee0a98155029e 0x5540a788b113b9)) (q (w 0xbf437f81bb02a6 0x5540a9814f1092 0x46417041bb8f06 0xcec251849f0376) (w 0x4660a982fd0dfe 0x243c0aa82270f41 0x1ae440986e516c2 0x4643bc84c302b2))))))))) (q (q (q (q (q (q (q (q (w 0xbf437f84a1093e 0x5540a9814f13ba 0x53e04e87de8233 0x309a0a9c09d0e85) (w 0x22043b6415587ea 0xddc02f8a308377 0x145c1f641c380b6 0x5541d7807f004e)) (q (w 0x170c37d41558122 0x43c3cd42278eb6 0x12dc1de88f085fb 0x149c59b43018232) (w 0x137c43a86f08607 0xc0e18184b68677 0x17c18087970496 0x2c00988fb06ee))) (q (q (w 0x1e4c712876e8497 0x9c1d7807f0496 0x92e005801311f6 0x42a180cd470c09) (w 0x1e3a217c10701d2 0x1d843c6876d194e 0xb844748a3108db 0x9c1bb805f0606)) (q (w 0x92c1e380110372 0x7dc68343038026 0x12e417088b71852 0xc0c2cd882319ca) (w 0x441bb805f0372 0x92c1e381550026 0x2c0098d9a8607 0x17c1f982e0893f)))) (q (q (q (w 0x30b425b43f386ee 0x12e406b842f0943 0x2eec347869f07e6 0x6e418186970d22) (w 0x29ec0098011093e 0xf041ed82ff078e 0x1282125c2970496 0x23c42e64297888e)) (q (w 0x46412583f50776 0x89e40f82268607 0x1a0c31d85a10d09 0x3a407682270d0e) (w 0x1fc25c80d70276 0xd040888791075e 0x1a445dd84a081d3 0x1c442198c468277))) (q (q (w 0x36d2113c6df0c4e 0x18dc39083bb83ee 0x1c4a1e3c6590dde 0x1b84314864d0776) (w 0x4ec11383c7052e 0xe441c980e905c2 0x17c088800b0b9a 0xf6c17f815506ee)) (q (w 0xfdc181854d07ae 0x92c049824b07ea 0x3a61d38b1c80bf 0x23ea02fc24b00be) (w 0x92c1fb805f0016 0xee447884b680bf 0x2062088c1190496 0x17c08883f70016))))) (q (q (q (q (w 0xe9c5b3400b8496 0x1fc21183ec80bf 0x22c0058005075e 0x2e1fc80058016) (w 0x1812036c3c500d9 0x154417e41118e82 0x1b209dc5690ada 0x1e42036c2ff08b6)) (q (w 0x335a0aac79715c2 0x46418242279c26 0xa5e08c841e8497 0x26fa181c1191325) (w 0x4642a543058232 0x55e08c81568777 0x2a5a1e2c1190f3d 0x4645a243d78232))) (q (q (w 0xec608c83b087b7 0x240a1f9c1190fe9 0x4643e643f58232 0x107e08c863287f3) (w 0x2fda211c11911e1 0x464606442f8232 0x127e08c89288867 0x66a250c11917f5)) (q (w 0x464587419b8232 0xcfe08c833e8947 0x321a252c1190ec9 0x46454244c18232) (w 0x137e08c8c06899b 0x331a13ec11904f9 0x4646e645378232 0x153608c8df48a97)))) (q (q (q (w 0x2f422d0c1191a49 0x4641ab45a58232 0x77e08c81de86af 0xcd21d5c1190755) (w 0x46408f43358232 0x80608c8200823f 0x60a010c1190041 0x4640d041838232)) (q (w 0x12f608c84bc8343 0x195208cc1191121 0xb2c18045c3846e 0x144460943018df6) (w 0x18b643582e10152 0xbd617982f512dd 0x18ce39883eb0e51 0x3432327c08913d5))) (q (q (w 0x1cca2f0c5e1000a 0x142c29546558ae2 0x14aa335c6550e46 0x2292295c0a90caa) (w 0x19560288c690a4e 0x1bca295c66b0a56 0xbd2335c8cd0d02 0x9c433542f58ade)) (q (w 0x1cb438587310e66 0x1c2a16dc2db0a56 0xb6e39482db0236 0x19ce2478ae3083d) (w 0x80234acb09067d 0x2682100c48f15c2 0x1a52355c2f105de 0x1a561a785e10632)))))) (q (q (q (q (q (w 0x1c8c34a8ce70e49 0x1cb417982ef0d56 0x1ade16d86bd0a56 0xa5c3998c530e51) (w 0xc642f08bbd080a 0x14ac396864f0e4a 0x193e35b872701e2 0x1af432786ab0e45)) (q (w 0xbbc31942db85b6 0x1782319c72505e6 0x144c391864f8ce6 0x1c9c3998729148e) (w 0x30c10087b90d7a 0xb6c34482490c66 0x1cca16dc52b0e5a 0xbcc17887291442))) (q (q (w 0x123c2fd82f18e4e 0xb6c124852b0e5a 0xbd439942db8c66 0xb6e16d852b8e62) (w 0x143c35e83f30e45 0x1c5c3938a470a22 0x19142028733011e 0x19ce39887290836)) (q (w 0x1c2c288866b0d79 0x1ac4393466b8e66 0x1a2408d866b148e 0x1ca438584050ce6) (w 0xe64310466b8e66 0x2d04294847f0982 0x151c27784e90e46 0xcdc2a1893d0666)))) (q (q (q (w 0x33422083d708b2 0x1bca199c3bf1772 0x291c3938333152a 0xcce39989610cce) (w 0xd3c3e4895d07ad 0x271c3104337877e 0x46c09681b10d12 0xcdc39384471baa)) (q (w 0x144428786bd0e46 0x19ac4b086670666 0x6c639987290e16 0x1c9c199c3bf0cb9) (w 0x1cb42488509148e 0x1ccc394872b0362 0x11fe284896c88b3 0xbd422c83eb0e49))) (q (q (w 0x1cc4394873304e2 0xbcc177870b1bf6 0x132c4a142db85b6 0xbce02883da85df) (w 0x24e217ac48f0be1 0xa040d843eb877e 0x1cac14b87310c8a 0x1ed410086b1069a)) (q (w 0x1920d8c7570e16 0xd9c1b686210982 0xd4c30586010012 0x124420284030e46) (w 0x27d4358809d0622 0x1ca416d86d9100e 0x6c41df87570d12 0x127c22d80d08363))))) (q (q (q (q (w 0x255c04e819b0a92 0x6c41df82db0db2 0x199c4b087328363 0x66c38b80cb080a) (w 0x1b6438581b10136 0x18420d8c72905b6 0x6c431942db819e 0xd4e2808a3e8363)) (q (w 0xbc21b3c20703d9 0x259433c41b18362 0xdb62b98de085e3 0x6ae1bb805b0355) (w 0x6c222cc2b31899 0xf041dd41b18a56 0xd2c12543bb85f6 0x5a41b343c1861e))) (q (q (w 0xd9e21584a482d3 0x10143d889790a2d 0x281c03f87e48857 0x2aa411c80270616) (w 0x1ed43f78487091e 0x3e408482250b36 0x7c40ec42398f22 0x13ac5eb8529007e)) (q (w 0x55c4d687af0486 0x1004201816b07aa 0x8e404e875504c6 0x8942cd80f90856) (w 0x1e443d885ab032e 0x4240d282e10346 0xa0c0ab42398f6a 0x16ac11c892b07ab)))) (q (q (q (w 0x8e63c881090346 0xb8467289f118f5 0x6340c8806104ca 0x55c17285ab1aa2) (w 0x39416282c717ae 0x42411c86c501be 0x3243da80cd0f22 0x1845188de48473)) (q (w 0x6340c882e1091e 0x16ac0ab82f10cf2 0x1b1415687b505ca 0x12445888d6e80c3) (w 0xbc433c819305c2 0xb1c2d5815700c2 0x1b1406f80e5058a 0x18611c80c90f6a))) (q (q (w 0x984174825913c1 0x7c4175826504ba 0x74401d81a503ce 0x362c15240df82e6) (w 0x152c6b684b91092 0x79c6f681c70ade 0x1d043cb8171034a 0x25430c40e58926)) (q (w 0x39406f87408323 0x154c3d140df8f2e 0x140a072c56d0ad6 0x282c18184a1069a) (w 0xa043778659013a 0x131a0c9c26504e2 0x27a4008830509aa 0x15a20e3ca25063e))))))) (q (q (q (q (q (q (w 0x9dc12cc59f1422 0x131c3cc84cb1a76 0x44377807f0126 0x101418f8ae713d2) (w 0x65c646425d8ade 0xfea182c78b020a 0xd6e1a0843706b6 0x1e640af83551a75)) (q (w 0x167c25c809305c2 0x1a7c12e878f0f2e 0x15bc3c88741019e 0x65c1ad84f686ab) (w 0xd6e0af803f03ba 0xcfa1fdc96b1375 0xc6c1a783ff0772 0xfec170835b0e8e))) (q (q (w 0x167c067869f06aa 0x1e3c20287410b36 0x1e443cb856f0dde 0x27921aac25d0926) (w 0x166c2cf878b032e 0xd5459287470e82 0x9743c7815f080a 0x1a7a1adc56f0dde)) (q (w 0x167c0af835b060a 0x9743c787410b36 0xc161aa856f0dde 0xd6e3cb81a50f15) (w 0x1a7c390826f13ed 0x1fc04980990f32 0xd6c170815f060a 0x1e3c3a0859f06aa)))) (q (q (q (w 0xc1612e856f0dde 0x28941dc81550495 0x9742498305159e 0x16c212ec791080a) (w 0x154c0f9830583ea 0x64c2cf856b05d6 0x34ec2348dd5192e 0x43406f82e10eea)) (q (w 0x8e4067867d0d3e 0x1ad43cb87910b3e 0x1c843a0825d0f0a 0x6c42b7805b0e8e) (w 0x4360d1843281bf 0x1c843c881931a75 0x64e3a087970ade 0xaa20b5c16b09bd))) (q (q (w 0x290429484ed11ae 0x5bc4048999051a 0x274390834d0496 0x1e5c2cf819300b6) (w 0x1d0445f856f0f22 0x37543ba42a981be 0xd562b7825d0882 0x5ae130810d02d5)) (q (w 0xd6e1dc87630875 0xd6c15483550879 0x1e5c3c8809d02d6 0x1e5a0b5c0df0e82) (w 0x234a0e5c7410396 0x55c1688a4106e6 0x319412981cb0346 0x10f43a08797117e))))) (q (q (q (q (w 0x4340e542538f22 0x1e5c129825f04c2 0x20241d6410d8e82 0x2904294835b099a) (w 0x22fc2a6815705a2 0x1d040d184ed0942 0x5ac04e810d069a 0x1e5c3c880df00b6)) (q (w 0x4343fb82e6821b 0x64c06f87210b3e 0x1c844be856f02d6 0x125c390410d8ade) (w 0x64c020816b820e 0x1a7c04d880101fe 0x43606f856f021a 0x69458a81710a95))) (q (q (w 0x167c06f810d05c2 0x23ba06fc7410f2e 0x25646b8410d8a5e 0x26434f8721143e) (w 0xc540b784010f32 0x1bbc51283b90496 0x1e443a0856f01be 0x1a7c086891c8327)) (q (w 0x15bc3c8859f019e 0x34ec3c581cb8e82 0x9740c982970f32 0x1d042b780df0dde) (w 0x1e442c587968327 0x12fc39041938326 0x1043ba8d3b0c6e 0x2641d881050f32)))) (q (q (q (w 0x69417080cf00f6 0x1d042b787910b3e 0x281203dc1930f2e 0x20412e8277021a) (w 0xee4125816f0f32 0x37c3778791087e 0x34ec2b7807b0d3e 0x4361dc824a80f7)) (q (w 0x196414b816f144a 0x97403d8d3b0396 0x15bc3c880df0dde 0x41401b8bb480f7) (w 0x65c2cd80cf0132 0x1e442cf81a505c2 0x1bbc0c987970e82 0x7720e5c56f01be))) (q (q (w 0x1a7a129c59b0b3e 0x65c129803f0396 0x1d040c981a505c2 0x72e2b7859f0f2e) (w 0x264129c0410209 0x1e3c18f89348553 0x9740e5815902be 0x1d042cf81a505c2)) (q (w 0x1c8413881930f2e 0x34ec2b780df0dde 0x1d1c18d833e8397 0x15bc03d82ff0396) (w 0x57c264878e80f7 0xe1c18389d502b2 0x65c06f86ef0b36 0xb8401f84ef0682)))))) (q (q (q (q (q (w 0x167c3a08193034a 0x1e4403d834f0e8e 0x2f4a06fc56f0f2e 0xd042cd83830082) (w 0x1e5c03d834f0e8e 0x1e443a080cf020a 0x1dd42b780df0d3e 0x26408280370ade)) (q (w 0x1d0406f869f019e 0x55a03dc56f0f22 0x6946a88b7f1682 0x64e0b7824a81bf) (w 0x150a0e5c04f07b5 0xf74687425d869e 0x43424f433f87fa 0xd5651486e0821b))) (q (q (w 0xd6e389840b11c9 0x6c422284431479 0x1df417784e486e7 0x8440ac81b3091e) (w 0x2fb2177c24d049e 0x15b43b943ad8fb6 0x20bc39043b1907e 0x375422383130dde)) (q (w 0x1c4441786de87bb 0xec61d883dd0ece 0x41c1a3810311d1 0x132c27f85650762) (w 0x5dc00383bf0aba 0x101420f81b90806 0x123c4f4831f0bde 0x1c4c5cd8710868f)))) (q (q (q (w 0xf7665288828763 0x1fbc2a4848f1965 0xf7466f43fb8122 0x2742167c089059e) (w 0xa321b5c02706d6 0xf7613180a7046e 0x1b5406c81710ff1 0x9821ffc2cb1bf6)) (q (w 0x1ed41ff809707ba 0xf766fd82cb0daa 0x1b540b28baf1059 0x3643fc87b51bf6) (w 0x123a1ffc2cb07ba 0xffc4168a490b1a 0x1fe41ee81650f6a 0x37ec16586d501b2))) (q (q (w 0x23404d836a87ff 0x5943da826100fe 0x1fe46fd86d507ba 0xb2c38082cb01b2) (w 0x59458587b486d7 0x37ec16586d507ba 0xdac0c680d90ff2 0x1ed206cc3dd07fe)) (q (w 0x222419e80d910a2 0x1f746ef87b5012e 0x362165c7b5012e 0xcf41b5c7b30ac2) (w 0x1ed406c80cf1bbe 0xb2c0198026867b 0x22ac36940338f6a 0x29c64182650da2))))) (q (q (q (q (w 0xcf406c86110596 0x1ed404b80331bbe 0x1ed46fd848d06d6 0x22a2053cb590067) (w 0xcc30240d98066 0x274a19ec3450597 0x102c3de43458066 0xf7601987d086d7)) (q (w 0x9321ffc03312d9 0x101449f424d8066 0x4418f81b88857 0x8d43d14433868e) (w 0x134221ec1f3046b 0xdec1f7443f8bee 0x125e044848306f7 0x3112093c26f024d))) (q (q (w 0xcc57e449f8066 0x12fe20286088943 0x3754514823106e5 0x1ef453f83250ad6) (w 0xcac1b944c98c12 0x15b46ea8a290462 0xcae3de824d0ad6 0x7720edc03303b5)) (q (w 0xcc17541dd8066 0xba601982e885d7 0xb9a127c033049d 0xcc12842e78066) (w 0x1216019848484a3 0xbda274c033114d 0x6c42f542f78362 0x13b60d8884689d7)))) (q (q (q (w 0x16fa277c1b10bc5 0x6c42d445038362 0x14be0d88a328a57 0xb822a1c033160d) (w 0xcc58d42e18066 0x15360d8897a8a8f 0x285a2a9c03311b5 0xcc45145618066)) (q (w 0x167e0d88b9c8acb 0x21a2d4c1b1150d 0x6c405f40878362 0x15660d88558817f) (w 0x22dfc1b11541 0xcc50040018362 0x10a601984288bc7 0xda22f5c0331485))) (q (q (w 0xcc6ec43698066 0x181601989768bef 0x216220ac1b10829 0xcc4b4460b8066) (w 0x18ce0d88aa48c43 0xdfa322c0331199 0x6c45e7437f8066 0x36e0d880da8cbb)) (q (w 0x183a0c2c1b10309 0xcc2a0460f8066 0x199e0198ca28a83 0x278a1b2c03306c9) (w 0xcc2dd466b8066 0x6c60d88ca88b77 0x20a20adc03302b5 0xcc42d46738066)))))))) (q (q (q (q (q (q (q (w 0x44601981108d13 0x21da0b0c03302c1 0xcc23f46ab8066 0xce01982ee88ff) (w 0xb9a030c0610ee1 0x84412642ef855a 0x1ae601982ca8d6f 0x18620c2c4990309)) (q (w 0x3094165449982ee 0x141626d85048d77 0x1af6389837f0c51 0x1e4a360c37f0c5d) (w 0x1ba438d8703106e 0x309433946c58f2a 0xb846818c248d93 0x1b4e39f82ca8da3))) (q (q (w 0x14ee248853b13e9 0x141236cc3af0b01 0x209c0d3814b149a 0xd2c17c839f0e96) (w 0xaf42c18b2a834f 0x19f406982e7084e 0x1ad43c283a90472 0xaf639080f10e12)) (q (w 0x184404e80910eb1 0x129c24884dd057a 0xaf638480f901e2 0x1e3c24781b308dd) (w 0x99433c82eb057a 0x1c2407c8721044a 0xfea15ec7090b56 0x12443bf80cd0eaa)))) (q (q (q (w 0x8f442481a3037e 0x1842d58283050a 0x3c40898b270cb2 0xb82089c721044a) (w 0x1c240da81a5057a 0x21241778704837f 0x6241328721037e 0x40a0dfc7090a92)) (q (w 0x9944b98a1902d6 0x15240b882e105ca 0x196467b8a2682d7 0x3b40b588490506) (w 0x6fc34f82db0192 0x18442a481890e42 0x2a4165416b8e12 0xb2c08b85a6837f))) (q (q (w 0x6fc11281b3177e 0x1c2411287950366 0xbc40e286be847b 0xb840d282a5162a) (w 0x8f43848225057a 0x25c0b58774857b 0x5ae11e82bd0d3e 0x16aa11ec26505cd)) (q (w 0x18420b5c28f02d6 0x5ac089869f012e 0x3243a9867c857b 0x5ac089869f057a) (w 0x24b417041138e42 0xe6417e848282d7 0x15ac298824c857b 0x4b424142db84e2))))) (q (q (q (q (w 0x2cfa177c05517a6 0xb2a178c1730096 0x7c40ed434b9ae6 0xfee0218b3e83b7) (w 0xb2a282c6810c6d 0x2741ed4583998a 0x11142988a728dcb 0xbdc2ea821d018a)) (q (w 0x16d42db85d10a56 0x1ac1e980750b66 0x45405180a10662 0x246c45c856d0462) (w 0x2d9a035c41b0102 0x2d7c61b4075813e 0x82403a812b06ee 0x4ac5ee40a180ea))) (q (q (w 0x273c4188d668147 0x284051870d0bca 0x2f7c095810700ea 0x27c5ef4075813e) (w 0x1c641d3820e8143 0xb84288812b10fe 0x27c5b380750142 0x23a4083892c80eb)) (q (w 0x23a40838a74813f 0x27c17085130c46 0x21fa04fc07507d2 0x29d44748107125a) (w 0x27c09688e9020e 0xfa204fc07507d2 0x28604f80751432 0x27a051c48f0d9d)))) (q (q (q (w 0x31e4170411589c6 0x4546b08513043b 0x1a1208ac0a1013e 0x1c82118c6f10236) (w 0xd1217bc69f0236 0x7ac44343318a26 0xf4e10d880e83d7 0x1c1c67988ef0c81)) (q (w 0x14c62cc82ea8a57 0xb822ccc2eb0e19 0x16ce0f88b390c92 0x16d638880c70de1) (w 0x9022dbcb5b0595 0x93a2e8c0930032 0xa3c08845d582be 0x90c11b85148de7))) (q (q (w 0x90e7108432846f 0x1c2237fc3a905c1 0x171c165470b890a 0x1c960d982ca8e47) (w 0x6e2393c07b0595 0x2fb416543f787ee 0x1cae0498a0c8e53 0x1f603e8d9707f9)) (q (w 0x1c5a1fecc3f0595 0x2bb414b472d852e 0x3782398c717077e 0x144c1f180e710da) (w 0xb8404c8dc10242 0x13c0208107125a 0x1004363840281cf 0xeb61a383ac8803)))))) (q (q (q (q (q (w 0x26408380e70205 0x36e40208b6681cf 0xb82073c09901ce 0xc5445d46c791a2) (w 0xc4017824b02ae 0x23a40838a50805f 0xc560738bdf01ce 0xba399c0e717bd)) (q (w 0x174405a80af00f2 0x1ccc04988e90032 0xbe0738107062a 0x42c049801900f9) (w 0x39c083802f15fe 0x1f66b1876c805f 0x1d34395823f01dd 0x82c106815700ee))) (q (q (w 0x41c00c80690126 0x23a459382970062 0x1bea034c0e7005e 0x1b403440ef8462) (w 0x6403180451782 0x2c9c14b8031020e 0x2f7c073802f11d2 0x39c474402f81ce)) (q (w 0xc400c8bde8063 0x63429b403181ce 0x1332031c1ed03de 0xbc08380af00f2) (w 0x24c4748b270062 0x1332018c0e717be 0x2f7c01888e9083a 0xe2a017c02f01ce)))) (q (q (q (w 0xbdc3ba4031993a 0x1b6458869e80d3 0xb8203ccd8305c1 0x28646e240af8412) (w 0x39e38d8dc91476 0x120a085c0930759 0x16a431983ef064a 0x335c165418d88a2)) (q (w 0x8fe35b81b28463 0x8fa17bc1590ac9 0x25843ad423f84ee 0x9de33687110ed2) (w 0xb82101c20305c1 0x2dfc170419f833e 0x944108832e862b 0xb2a192c15f0f4e))) (q (q (w 0x387c389432f97ae 0xeb634087688717 0xa042a185870fc5 0x1d742fb45378596) (w 0x12c42b245a9891e 0xda61b482e08963 0xb822e8c64505c1 0xb1c25240df81be)) (q (w 0x191434242c786ce 0x1c642b980a686cf 0x17de388870d0e42 0xfb2322c4850d3d) (w 0x199c6ea42db85b6 0xb841b2887e8ccf 0x19b60ac824e86cb 0x13b2395c9db0b4d))))) (q (q (q (q (w 0x11341cb806f0bd2 0x1be6ea84830f56 0x1bc2014c2df0051 0x2246a286f50392) (w 0xdee1bd8b8a889b 0x8b2276c08905b5 0x1b9a116ccc105b6 0x34c416545e9969a)) (q (w 0x1be46a28d6a8e67 0x1d2e0dd82ca8e7b 0x1d4e3c685090f25 0x1a023aac5090dd1) (w 0x7723acc9b50052 0xd9a09fc141027e 0x18c4434141906e 0xd9e39e86fa83bb))) (q (q (w 0x132239ec3450e11 0x143c37344c984e2 0xbac46486e88ebb 0x351c2db44e789ce) (w 0x2b5c41b80228b6f 0x30723afc9830afa 0x1d963438763856a 0xd76044835d0db5)) (q (w 0x2e2a3b5c40b0c11 0xc1c2a947798732 0x17140b0455387de 0x1226244873682c3) (w 0x7760b981eb03b9 0x1b840f5c8370ee9 0x1dee247888c8b8b 0x1e6a018c0310595)))) (q (q (q (w 0x1df638f86ed0832 0x111c63c80e30c39 0xde2071c6fb0e12 0x1e0e2cd87730626) (w 0x31f43008191021d 0x1e0c1bb87750c6e 0x9940c74787818e 0x43a0c7c6811356)) (q (w 0xac410880e5177e 0x65c17382eb0536 0x82432481e704ca 0x1dd435a878708d2) (w 0x1642cd84a7031e 0x38c063878302e6 0xde2071c51305c2 0x14c2072cb5b197e))) (q (q (w 0x15ac15f82c1082e 0x1c242a884470b2a 0x1a8c3788707178a 0x14c62cd84a70df6) (w 0xbac487817b02c1 0x9c445682b1055e 0x1ad43c286ef0436 0x144c2cd8379088e)) (q (w 0x10643704161818e 0x58606381610eea 0x1c841bcc44706f1 0x1e0c0b087878e26) (w 0x129c0718531018e 0xf52071c5bb0b36 0x8242ee8649170a 0xa1c044837c82c3))))))) (q (q (q (w 0x3bc1d980c702c2 0xbc01388e917be 0xb842cd80f101c6 0x1df2071c5bb0a26) (w 0x63c2d3437d818e 0x166c01d877b0046 0x113401343d585c2 0x1c0c36a84330df6)) (q (w 0x144c07183d50a16 0x1bba226c3770b76 0xde62cd86e106f2 0x5641a383f70d9d) (w 0x123c19589f7021e 0x9a195c7850eea 0xd1e03f8089068e 0x9c41a386810655))) (q (q (w 0x166c1bb80e48657 0xcac3c340e58a16 0x31c3c1837901ca 0x38c1ea859b089a) (w 0x3961bb85bb0a26 0x1dc2e18cdb016d 0x1a6c26b81570042 0x37242478bad0776)) (w 0x2c9c017810717be 0x3c407180e511d2 0x16ec28982e10a16 0x16f))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4206118886174890352650),(1,1277980),(2,14161666199),(5,972895730905170071),(11,127008022847647),(13,13893034017),(14,7859263322892843270280),(16,1058472920119418994),(17,1053955574985515066),(18,1360489752121910333479434318603987711279972369),(19,1753174),(20,20273059675297900876215268911184486446),(22,119852807954519),(23,1761313),(24,981886983952252961),(25,69820004526785198222139414),(28,70727990267154225797922863),(29,127005874454574),(36,936862535235395729),(43,127007486197961),(44,1040432126954569774),(45,13893034107),(46,4612235521360849805371),(47,114912857882657),(48,842273747042017394),(49,833264898855452814),(52,10604216353),(53,164713282907300581937537245383196120678425),(54,711629218626625566),(55,170160127190721840512188941608297039446048),(56,292766964282286097),(58,61029405171737),(60,113810863169582),(61,14429413491),(62,126454441230369),(67,14351814606019314769930),(79,79172287078433),(80,87418624286753),(81,8671010161618616500338),(82,127558852731055),(83,8188125263),(84,11677851755),(86,1712192),(87,11879456814),(88,65289853522526062886723734),(91,8523377649033268551711),(94,981870488727281691),(95,1751932692922097691),(97,118210050777247),(108,7181393999),(109,2028481148540480599765180678905882),(110,544998783810469952),(111,1058448727105191982),(112,127008761372847),(115,15704342561),(116,14430101649),(117,4243142982560129671199),(118,14631010397),(119,102265185058849),(121,896264710197075993),(123,128654404575279),(124,102816619053134),(125,13893181582),(126,549489738181656602),(132,128657491681403),(133,1040449721691234418),(134,8154447287109207785622),(135,117656066662489),(136,12483190894),(137,102816619135090),(138,127001042886689),(139,117661637238967),(140,1040430481714512031),(142,10470228001),(143,6899875013318788890747),(144,10470162465),(145,102816619552927),(147,292764215503167505),(148,436897547668365329),(155,932347938948333688),(156,128655343599680),(157,963836848429137976),(159,60476293931022),(160,39049622189089378619321477798050398238),(161,30239724167190),(162,8389509179),(164,14905419600110310195234),(167,968376186748395635),(169,981902930159788147),(170,124258572263539),(171,12081004712),(173,33248670020594948546748430),(176,1040432130981830801),(177,252569993152190513141984321570),(180,127005338443918),(181,87971601784878),(182,69823362131476081516896302),(183,14430052505),(193,1040432681274695794),(194,472926894779105337),(195,119856968876056),(198,1010196854678518976518289621014),(199,38385170492563711268946481878292234271),(200,7932937721842253373555),(201,118211728736409),(202,1035945568885145632),(205,986406526230118514),(206,62567150477271541508997142),(207,102815948431406),(208,1058472920723693682),(211,8670938102376586231982),(212,37783396492986988374745143),(213,13893034094),(216,2535548817784198423395765091368994),(217,15704932475),(218,102816753819818),(220,1058472919313989746),(221,128658296397920),(222,83567246057496),(223,11677941867),(224,842273747243212914),(225,113811735240751),(227,8523368657784650957003),(228,274852008419498889360626147350),(229,118211392823446),(230,15906078861),(231,1058448728380383377),(235,1058466322915647630),(236,4058499894839557218318),(237,797197610338533390),(238,1040432130981806222),(239,6752305564330484818070),(241,1017933926738837618),(242,128655343706176),(245,4464544447140026834976),(254,247603725700719154157431570448),(255,247607352588871973286095110160),(256,1058472920723677298),(257,11879686190),(261,7674624745370176069768),(263,127007553347743),(267,55010367975995977589260319),(270,15503335470),(271,1035941174194331672),(272,100617462112370),(273,102816485367922),(274,102816619585650),(275,15704957051),(276,100067639189619),(277,113257550340174),(278,65894352893423179207729174),(279,542281209871246917803211751438),(280,15704997998),(281,119309226336310),(282,289709707259003952090543652898),(283,115461137539186),(284,842273746169585787),(286,101709188136992),(287,8633630235774381400086),(288,7969808679346279465096),(289,1058472920656568463),(293,14228750536),(294,30790016974870),(295,30790016876566),(296,30239925518358),(297,87421510402193),(298,819738700904136727),(299,20439334824658866588895419905951989782),(300,37178933583186820344504342),(302,8670956121173276180594),(315,119857237147736),(318,8670956116774760177821),(323,12214255649),(324,69520835506141545387188306),(325,4442229025608296464807049447227434),(329,304557128347483404903075020831),(330,711652308370792478),(331,119311441690777),(332,37782289463144991374442527),(333,549471593488007194),(335,8634112154473641828406),(340,118208171557009),(349,4612231017210392829981),(350,7895764963233097842705),(355,68613440133636077340803186),(357,999534),(358,963801110274261023),(359,302083666120538366661034770463),(360,8597025012095827361942),(361,96768768655511),(362,124258908258418),(363,12282093625),(364,463901001343385614),(365,36574249190844086058672150),(366,15704973435),(368,1425454),(370,102816619290738),(371,35738154893344),(372,35738154827808),(373,35737886392352),(375,7600617058054349266961),(376,1040445325658415249),(377,118211392954518),(378,1058472919918043250),(379,752167664063275033),(382,14362312793),(384,128655343599712),(385,118211191816345),(386,1012665177679242374300905603106),(388,436896997912944662),(392,118211594543287),(393,14630715485),(394,842268248410013742),(400,117661637206080),(401,517963990832963606),(402,31133049962387730183086102),(404,986354846498824281),(405,2620652012642625766433792954725353269301084191),(407,119857371529246),(408,68725584289839),(409,124259512541298),(410,1058466323519627468),(411,8670956121173276205170),(412,119311038160928),(413,12483526717),(414,128657491083360),(415,995413729242972310),(417,12215058489),(418,8389509211),(421,1035941176476123194),(424,102265185591326),(425,129206173687981),(426,6715177842817383186464),(427,127008761372879),(428,262473514573408822846990909450),(429,981851245059244064),(430,4766908536861892264854642502131735),(432,837770147750158451),(433,32947139713105627036581922),(434,65894058065320854008627231),(435,981902378993664032),(436,765647674539360288),(437,4464548962835691208735),(438,68726859456559),(440,1058466323385409711),(441,2515308503280075556285756197109812),(442,128653062004760),(445,299615040777621047386105446422),(446,6715155338013587234847),(447,292766964282294289),(448,6752323580377926148246),(449,495439944778072078),(450,128655343222831),(451,495439394686681102),(453,100065759617088),(454,986402129592967232),(464,119856968982552),(468,8187928623),(469,581898015011997952938223976562),(470,8043185775841915633696),(472,8043343433166498562074),(474,4501523500381562552346),(475,12470512453668838203410),(478,120410819158130),(479,120410953375858),(480,8671010162719537586375),(481,8634062632476034154611),(482,14832836817),(483,55011733251250554369474591),(485,8255373403),(486,112434676561689027270869044),(487,129207784399021),(489,4464630012234143359001),(491,121510733349021),(492,1103511116020621519),(493,118211392749710),(494,14630674542),(495,15503999127),(496,977391082450165909),(497,986375740105891990),(498,119861129666661),(499,128656685883470),(500,10200817688),(501,1058466323385409650),(502,48384350765078),(503,48384350666774),(504,47834259308566),(505,118211392954527),(506,986403230916870298),(508,986402131404865678),(509,11745411217),(510,15435939936),(511,8389509227),(512,981902929555538035),(518,8043465016612877893664),(522,15052993577442018426905),(524,4612203968122623287322),(527,1058472920589369458),(528,69521130658524485239701535),(529,14228791503),(530,10604183585),(532,4058720595413574082585),(533,128107668250680),(534,549489738181656650),(535,842273747646120104),(536,7600603557151071911992),(537,129208120172658),(538,129202213765184),(542,2373301921865760393546729519439906),(543,1837526379173314600),(549,113810125045913),(554,4612231017210728374301),(556,4501298320399858393117),(558,8670960626971792859293),(559,1053962169773678616),(560,1053962171786944566),(561,129204361732262),(562,37783138157505163483897887),(563,7600761199081552535584),(564,544988886527975456),(565,4612122917624390877215),(566,1035947767908458528),(567,67075511279647),(568,4464630029828476887065),(569,3800421135787424604191),(570,115456841883737),(571,517972787932512298),(573,37783175050993310903001119),(574,126457662619712),(575,8389484647),(576,69520835506141543776256047),(577,53332220182560),(578,8389550190),(580,119860592861262),(581,194620672491619),(582,12215115830),(583,129208120270962),(584,15705358563),(585,15436898419),(586,15705333875),(587,274852008419498889359955066911),(588,1040433780786118771),(589,32947139636544433371283490),(590,100617059180686),(591,4464575984431777832985),(592,544971293066715168),(593,986399382491603098),(594,6936818041063652671602),(597,124257364795506),(599,128655075270710),(600,36574101684445491195469849),(601,299615947951673170663626432550),(602,3837386685927263756335),(603,13960339607),(604,129205167054999),(606,8523364149784896331926),(607,977328952593276959),(608,12081045649),(610,4612230989720387321881),(612,164715609117155299606560010454332373991455),(614,14228791441),(615,7600770169994171777056),(616,1621353597059530792),(617,134704470073458),(620,8486430117692468551751),(621,128108541313192),(623,8080516178031825715357),(624,309521886154502435021900972058),(625,15503843473),(626,134155586650226),(627,38883610577347272548020844847471869984),(628,562985691307573277),(629,1824012830304206920),(630,36574249190844086058672159),(631,1837523629186318408),(638,4612122917624927739921),(641,1769969634775760968),(642,5312955059643481325584),(643,130307833036972),(650,134154512908402),(651,14362542169),(652,3800281511003024515094),(661,6862873406341497962551),(663,36272091640008665385730100),(666,1099002567986659442),(667,37783396470472290584764441),(669,8634098661821265633394),(670,4665493998454194643506903682244640),(671,134705409843314),(672,544971293066526745),(673,544988885588344857),(674,1017933926604423282),(675,563016478237302816),(676,842273746773524594),(677,6899906540717217235110),(678,299613227610234533879222730786),(681,69823804407430751279570966),(682,119857371365409),(683,123617277192009961460531234),(684,1393932703142758196232656447911020923403493410),(685,65288746582760457151651976),(686,1058473471284658290),(687,16443408564),(688,436884902009831449),(689,124259109585010),(690,544983387358937113),(699,8634112118189757825074),(700,4243192539750297198647),(702,128656685858927),(704,409872651033993247),(705,102262299803712),(709,129207314784426),(710,1040433780786192499),(711,69823841881953629843873951),(712,8117553798412569755763),(716,927784407950295072),(718,113808983597131),(719,14942425704640249831496),(720,12081045679),(721,119309226369078),(722,1058466322848104590),(723,128656685891695),(724,4766938221730504733202942062174230),(725,102816686727282),(726,2312442301262406305528384630046738),(727,14315123789751604543522),(728,15089887040847405711394),(729,8194665463790764357961313002332194),(730,981886977643372571),(731,128656686399584),(732,14499591230488700059682),(733,14631256174),(734,96217939001497),(735,2535603292888804364758900198219848),(736,14462747311627888607278),(738,6715159831166109311008),(739,128658297176175),(740,262473513392659557448776220682),(741,7674638264415596781713),(742,118761685909711),(743,711647914283884559),(744,8670811923511693918240),(745,62264107392649688668102687),(746,463901551636111382),(747,113811266068625),(748,4612231007314452684829),(749,3187043),(750,1040432130579177617),(751,3318099),(752,127008090284239),(753,8188158031),(754,8670902055984361103424),(755,127005875183673),(756,1035941176207597622),(757,819738699427610656),(758,3800421137437027655711),(759,15503999119),(760,127008761307311),(763,126458468614208),(764,127008761258150),(765,8338914727845095194738),(766,113811266068649),(767,414381198463688735),(768,436897547668414481),(769,15704481888),(770,544992183451983894),(772,396364600662482975),(773,837755299040788512),(774,1058472916629209118),(775,71333006696401531641987104),(776,842273745968218226),(777,118208171581585),(779,62264992930953464291868719),(780,837770147146154099),(784,8194341087530390353080058890158111),(786,292766415130460189),(789,83572547919905),(790,783713204232380446),(793,15052993577442018517068),(798,6936818046562150334579),(802,86869137014814),(804,1040432681274704047),(807,1058472920455176306),(810,15503843503),(814,123315045737123898165157920),(815,127008022642777),(816,986406528108871734),(819,37783470198896840988360736),(821,8188157999),(822,91812979466262),(825,15704416366),(828,1017916332539568242),(832,562985691509096480),(836,126457662619695),(842,1058472920723677391),(845,129208187412594),(852,8188182587),(853,8634004035096497815608),(856,120411020517490),(859,98410049232918),(860,69819930708281506969083926),(861,128658296487983),(862,648571126926401568),(863,851283145722814619),(864,69518547749537306043080736),(865,14905514210890749771848),(866,1053944579600760864),(867,1053944578527313966),(868,128658296430639),(869,1098993770350174322),(870,981868288160776281),(872,69521573542564624594223215),(873,126457662636154),(876,950309554120777759),(878,837769593967460406),(882,118211393020046),(885,8670956121171934175346),(889,7718420539),(891,963872582959571002),(895,11677941839),(898,8670816494190054449266),(901,102262299803706),(907,986407080079573106),(910,1017933376915914866),(913,128658297176186),(914,15704932462),(915,14429347950),(916,15705260142),(917,70729761339241133377019936),(918,8080642290365123182706),(919,1058472919582457970),(920,8744743097464490475634),(921,126457662619744),(926,102261964103738),(927,126457662636143),(928,12483256435),(929,981902930159517811),(933,128658296488032),(934,55315034689386229911437448),(935,71032472508611137922777203),(937,128658296471663),(938,1053942375812751414),(939,990912328974811250),(940,20771662172869205277412538938439352352),(942,1035927977303072822),(943,70729761343783769694134304),(945,55011954526578611176341534),(946,6715326480294837747742),(949,4464548962835020308511),(952,842273747041992818),(956,4464548962835624099857),(957,129208119844978),(958,819721110597099546),(959,846779546565034098),(964,1040455772025577647),(965,842273197286178931),(968,14630740083),(971,15704481907),(972,83571139043352),(974,113257885786176),(978,292764765259038737),(979,3800470679781707800623),(980,126454038577241),(982,544999333566095415),(984,109413957820530),(987,986405979695562867),(990,436897547735531551),(991,9664659489),(992,7382720571),(993,14564303000),(994,544971292731129894),(995,36876480542149558088843290),(996,1058466873409683663),(997,453131393597983050157349142554),(999,15704481912),(1001,936862535235526815),(1002,13960339658),(1003,109412145684622),(1005,1040451924875460722),(1006,101167352111254),(1008,10201563225),(1009,544999333096513592),(1011,128107668250740),(1012,101167352111263),(1013,968391028141899890),(1014,12483256416),(1016,65894353100627797011603536),(1017,129206173671594),(1021,66499000662499239999717418),(1022,4612122903329330626591),(1023,127558852591791),(1024,968374535870169230),(1025,14630633536),(1026,113811735838895),(1027,120410952818802),(1029,7382499387),(1030,102266998014131),(1032,563017030812000335),(1033,1044962122311065775),(1034,292766964349403167),(1035,932341340871843994),(1037,7563957791726800871560),(1038,292766965087731744),(1040,12550791341),(1041,14631256187),(1043,1040449725382910154),(1045,8634062633025789968498),(1049,391843957598109727),(1050,6715177841165833863197),(1051,4612230989720387510304),(1052,1040432131183337622),(1053,117659958714422),(1054,6442917943),(1055,12214599737),(1056,932341891634380959),(1057,563013732813996092),(1060,98967590600828),(1061,819742001720664094),(1062,127008761061542),(1063,100063813460022),(1064,986391133402873998),(1065,100617260703897),(1066,45944494244546134902571040),(1067,309521584070639497802768932919),(1070,67959316887796712585030799994839695394),(1071,932341340804694166),(1072,837769594034380858),(1073,121510061416480),(1074,4501523518525920698394),(1075,127006881996969),(1076,981897974303539232),(1079,1035941174596984862),(1080,1053955573106466846),(1081,436899197539835933),(1084,4612231017210728603704),(1086,113257147269167),(1089,292764765326147615),(1091,1040432681274695830),(1093,1053968764360220768),(1094,15503999151),(1095,1040455773166624934),(1097,355810761995763743),(1099,128650310320175),(1100,128654538301536),(1101,5829716126074954776606),(1102,8523368653936024666248),(1103,1053955569952170071),(1104,563016481593032760),(1106,127007553347726),(1110,517946946456313882),(1111,259998238514953939953316651042),(1113,12416630957),(1114,126458467934310),(1115,8486484158688973414439),(1118,4612235521360111566877),(1120,1035927976296177703),(1121,562982392370028573),(1122,86869271273502),(1123,127005338452127),(1124,128649974456375),(1135,83567246254135),(1136,4464503914743111925791),(1138,981838050986819616),(1139,85770296361021),(1140,10604380193),(1141,113261912113209),(1142,990912328639144095),(1148,113810192195734),(1149,1058466322848465038),(1150,927828388952268815),(1152,544971292731113504),(1156,292766415130451997),(1159,517946396499173414),(1160,1058470171944542378),(1162,2454431560280367075240319501328418),(1164,463901001410535438),(1167,8634058125027579388063),(1168,7711671320714378879023),(1170,96218677321870),(1173,12282306713),(1175,1022373744959938598),(1176,121502545149984),(1179,128653464551454),(1181,927808051544481870),(1182,1058466323049865370),(1187,113810661957786),(1188,972895730905194646),(1192,7932924208287813410846),(1194,968389380955103382),(1197,936862535503962271),(1198,118211393175753),(1199,12483256384),(1200,563003285641371677),(1201,118211594494102),(1202,8375664084311025746090),(1203,118211594543254),(1208,66528306159680),(1209,12416557208),(1210,698125016478736426),(1217,128656685785152),(1218,1053962173397459034),(1219,810742502202261534),(1221,8486186851289478258712),(1226,7382851643),(1229,128651115110431),(1230,1058466322915647686),(1231,4538335941879778246681),(1232,355825057190502431),(1233,1053945129088696474),(1235,100617059385495),(1236,1053968771004096598),(1238,1049465171444301974),(1239,986391685037965471),(1240,436899197540114461),(1242,562985691509030944),(1243,6715263396914772959264),(1246,3800466176182080233497),(1248,1040449725517127830),(1249,563003285842771994),(1252,824246703410585742),(1254,113811735699610),(1258,4058495388490882342926),(1259,436896997308817433),(1261,833234654902837280),(1263,34760712756848120325087279),(1267,16443408573),(1270,15571149026),(1271,4464404830053214715921),(1272,292764765259030545),(1273,517946946456272922),(1274,127008023134391),(1275,252231818252902422),(1276,4612235521360850067547),(1279,14429577299),(1282,252231819058208790),(1284,963870386419859479),(1287,436897547735916576),(1292,10671562897),(1293,544983388365709337),(1294,8043483056850581823504),(1297,113813010128967),(1298,14497276114),(1300,563003285842886688),(1301,8375664079363223412878),(1303,37178933357983199677308966),(1308,116004383023126),(1312,100617193595030),(1317,15503999081),(1321,7933054830278254051511),(1322,563016481593065532),(1323,1058466873409683661),(1326,8670987648019868508330),(1327,100616052662417),(1329,129207314809039),(1331,544755279439118144216222564496),(1333,10738720922),(1334,102815075917981),(1335,100616052662414),(1336,113811735707807),(1337,4501442453732627988506),(1338,113810192195737),(1339,113810125070489),(1340,120410483581133),(1343,391843957598208031),(1349,127005942538393),(1350,129207784317098),(1352,941305654608658463),(1353,436899197539844125),(1357,8670987648019868377263),(1358,8523382168583667310797),(1359,788217356501598353),(1361,1765468785135386664),(1363,8670956117324985655441),(1365,102266796204086),(1366,118209245347999),(1367,118207567044691),(1368,118211594076303),(1372,13282200732404309229640),(1373,120407261962397),(1374,1040445325658235025),(1375,1040432681274720431),(1376,14564376781),(1379,127008761372873),(1380,1022384193407967282),(1381,4058720588815363350542),(1382,824258249557745814),(1384,972895730301067417),(1387,1053955574717079606),(1390,96218677125262),(1392,129207784661197),(1393,129207784562893),(1401,119852673531936),(1402,53199119357155448965939336),(1408,932332544577454225),(1409,1044962122311327951),(1410,127008761307319),(1416,127558852665527),(1419,66194370657973198062354454),(1423,127007485730897),(1424,113810125045910),(1427,10604478497),(1429,117269494144196338226946082),(1431,1058460275534569670),(1432,70730683825120790760251596),(1433,100065759207481),(1434,4612231007314720849945),(1435,11812593815),(1439,96218408689806),(1440,102816485294234),(1444,114363102445743),(1448,127005875363985),(1450,4611978784841914384401),(1453,128656685785184),(1454,109413152407694),(1457,549499634188820511),(1459,10201727009),(1461,11812593834),(1463,539806540600342913119056158737),(1465,7600896314764337471503),(1468,64987511270063823201181838),(1477,544988887064903712),(1478,1053962723422486682),(1479,118209245339802),(1482,963836847220981792),(1484,981871590386171934),(1492,96768768680081),(1496,810745250310135838),(1501,981871586695684126),(1502,129206509478086),(1503,118209782366383),(1504,14430126223),(1506,102266795671609),(1508,463919145969926223),(1513,927820696397815889),(1515,119857371635742),(1516,1035941172315086919),(1517,515045623493308057539496787994),(1519,10604445729),(1520,6715326464353798389810),(1521,824246153520562329),(1522,13893181599),(1523,114363102257303),(1524,119858982248502),(1526,15705260155),(1530,124806650757288),(1532,113811266068646),(1534,819723859510845494),(1543,544988887400505376),(1544,113811198918822),(1546,1040418383730794526),(1552,8486430115490425069607),(1553,549472143847800858),(1554,128658296397871),(1555,118761685901495),(1557,128655343706227),(1559,517946396499173398),(1560,702645114417979425),(1561,1035927977906790439),(1562,98967590600800),(1563,126457662529600),(1564,1035926881885814886),(1565,4058639521273291726862),(1567,15436046432),(1568,927828391099752463),(1573,797172872199274527),(1575,128656685785135),(1579,8043600154838469697559),(1580,819740898450939932),(1582,119854821285981),(1584,8043343432067993763872),(1585,85768417288256),(1587,114905475383328),(1592,1035947774887977050),(1594,126457662529583),(1595,8043708259925788049435),(1597,14630740032),(1598,8043708241233151008800),(1600,128652525133840),(1602,4243161012903638130719),(1604,896279553872953431),(1605,252231818252902425),(1607,1053962173397557326),(1608,3800281511003024515097),(1609,981863890114289680),(1613,5829463893706811899934),(1616,436884901741330463),(1619,4612231007314721300512),(1624,102264782938136),(1626,4464580493531110973495),(1627,720663361889706129),(1628,100066161795102),(1629,927841584031473721),(1631,1053962166686457949),(1634,102262836715584),(1637,36573806509518714615291935),(1638,4464575989931483717654),(1639,128655343706232),(1640,128657491189880),(1642,1053968771272630374),(1643,15704998011),(1644,981886981669904411),(1646,1053944579600900150),(1647,67077591801903),(1648,128653464657950),(1650,119856432111632),(1651,391858252256043039),(1655,927825092632322126),(1656,8043613682685285965914),(1657,837753100084912186),(1660,85769960824925),(1663,65893320042408579321774112),(1664,37783396411907901363773471),(1665,8670987648569691291822),(1668,8486484114706763808800),(1673,14630740064),(1676,117655999504470),(1679,127005942538399),(1680,10671570977),(1684,126457662603375),(1685,1053962174002225294),(1687,128658296504431),(1688,126457662529632),(1690,1053968769125048378),(1691,1053968767111782428),(1692,1053968771272532058),(1693,8255373427),(1696,1058466322847604819),(1697,102262836756595),(1698,117660227149882),(1700,100615985537169),(1702,4612208489316584267835),(1703,1058455326389821582),(1705,100615582834774),(1706,12483149888),(1707,945838393240854617),(1712,113260301500449),(1713,1035914782559707169),(1715,128658296397888),(1718,100617059385513),(1720,292764215704543257),(1721,1035941176476033082),(1722,1035945575864393792),(1723,4612235521360111607837),(1725,120410079993939),(1726,113262180917326),(1727,7600896314768699547663),(1732,7489873533320495882254),(1735,1053956124741918895),(1743,4464630027627574779929),(1744,118211392823450),(1745,1058472920723611790),(1748,127007485706321),(1749,1040450275608232111),(1750,6862481561285260869664),(1757,842273747780182166),(1759,7600617061352817164302),(1760,113259361976353),(1763,53332488618016),(1764,128653464518689),(1765,819690870269149216),(1768,12483256421),(1770,53332488683552),(1774,6715299458697476399136),(1776,8188182575),(1780,128656685875247),(1782,1062978719843836079),(1783,126456320450662),(1787,6862751795407059632160),(1788,102264246067216),(1790,102265051373596),(1792,8188125231),(1793,129207784521771),(1797,8633630217082751082527),(1805,1053962173465026702),(1806,8634058125026035843231),(1809,7718420544),(1812,126453434671168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38e3b385410c95 0x3966788c4b0c91 0xad407284c50c95 0x1be40b984630ed2) (w 0x20dc3b440e58ece 0x1d9c37c80e50dbe 0xd1e078855481cb 0xde615a84a10dbd)) (q (w 0x1c444c2834701c9 0x16ec28982e1016e 0x1f0439e40b786ee 0x1b6c41b874681cb) (w 0xd1e38686f50e8a 0xe220c8c19119dd 0x120c1a083931912 0x102c1ddc3b30b02))) (q (q (w 0x86c1388be087ab 0x1b821fbc83b0816 0x3c41fb8c850776 0x63c45686da87ef) (w 0x31dc3a38365056a 0x1e44078870d0dea 0x11362028df686cb 0x351451445318bc2)) (q (w 0x14c42e1c6fb0a83 0x2dc07283650e12 0xa640c782e08c97 0x1cf638f879b0d9f) (w 0xc646338243071d 0x1dd2121c5e1080a 0x90e12187838d9e 0xebc3c3c09d1381)))) (q (q (q (w 0x1e4412187210762 0x1e0c3894243818e 0x1e44121802707aa 0x1c6c36787948487) (w 0xbf41dd80268763 0x5cc0c7888f0eea 0xec428680a900b2 0x192c39e8243092a)) (q (w 0x2dc07283650f22 0xa5c2118b2e8487 0xf5632c83bb883a 0xf5420c83bb0c85) (w 0x178418c823307a6 0x1b5c42b87208777 0x3721e9c02707ee 0x2c0c0ac84cb0f8a))) (q (q (w 0x8cc24a821b111e 0xf4c2f083bb080a 0x90c32580c706fa 0x37605b80e506ca) (w 0x1e4c374876b0edd 0x1c34367874681cb 0x208c05b86f5068e 0x90e26a855c8467)) (q (w 0x1c221b2c48f1609 0x1c221bec2330a62 0xdf61be83bb8b86 0xbfc1a086d914a5) (w 0xc64598882705f2 0x1ef4490803885f3 0x3c417c8393074e 0x1c4a01cc5e1080a))))) (q (q (q (q (w 0xe9c390861f09fa 0x363c17082f90072 0x8cc1b285e1080a 0x2a8a01cc37d01ba) (w 0xe741b98503028e 0x37545c58443088a 0xbf43ba856b0ada 0x63c31b87850f36)) (q (w 0xbc40c1803b04ca 0x51e01384a703a2 0x51c1d880a90f81 0xd94411837d0072) (w 0x1c2201cc0dd0466 0xc645a44147889a 0x1ef43408774831f 0xe4c1cf82970686))) (q (q (w 0xbc62f08405031e 0x1c4c0c784471521 0x17840a382f10e42 0x1bba0c7c0390466) (w 0x1bba178c79b0656 0x1e1417e87750992 0x1a044e1883e85f3 0xd042ff831305f2)) (q (w 0x1e6a17fc0c70712 0x13843e042f985f2 0xd52063c0c70626 0xad406388371076) (w 0xbfc18380e505f2 0x1c7c6538712818f 0x31c17fc72101cb 0xe40138823018f)))) (q (q (q (w 0x8cc0c782f50776 0x11ac41f42f581ba 0x1c4a195c2f90d02 0xe4c195871f06d6) (w 0x9c1dd82f50657 0x63e01c80dd031e 0xe3c1a089ff0b01 0x1c4a17ac319104e)) (q (w 0xd0c1e3868108d6 0xe4c1d3839f052e 0x51c2f082e105ea 0xe40c782330bc2) (w 0xbfc14c82f0828f 0xa6419580c68533 0xb840a380270776 0x8cc41180dd031e))) (q (q (w 0x8f432440398072 0xad42f382e6818f 0x1da437c82b501c6 0x2c0a06ec0390e22) (w 0x1be20a3c5e10856 0x37436f8271075a 0xe601c87110ece 0x23a206ec0f11ac1)) (q (w 0x374078818f89c6 0x1c6a01cc039016e 0x8242eb40b78cd6 0xa660b986188467) (w 0xbc620285e11a89 0x101420585e1004d 0xbfe1e483c085eb 0x3aa195c36105c1)))))) (q (q (q (q (q (w 0xb821aac287107e 0x16c431941dd83ba 0xdae50d864286cb 0xdce1ca84511b8d) (w 0x16c41bec4150cb9 0x120a13cc37304f2 0xa641cc809119e6 0x5cc1fd86f50c3a)) (q (w 0x1bd437d851305c2 0x31a1d6c7410596 0x1e6c15a881503e2 0x2543f08482818f) (w 0x18dc5e98779004e 0xb4a1d8c7470eea 0x31c1d882b51896 0x1d1a063c1730532))) (q (q (w 0x144c169c62316aa 0x1d0416580c705c2 0xd8a063cb51075a 0xd8e2c988430a8e) (w 0xad44da81f503e6 0x1a9c3a2822b0e8e 0xeb406382e10a26 0x31e26e87410596)) (q (w 0x15ac20b81b11b8d 0x13442cf85f48363 0x7ec0d887ad0b2a 0x15442b584171106) (w 0x1bf425387410e12 0x2f1436a87070d46 0x187437d86f50732 0x15ec014422b818e)))) (q (q (q (w 0x1e04376879b0ffa 0x1fc32f8600875b 0x9c453f8a05004e 0xec637786370436) (w 0x186c0fc81fb06c5 0x15ec06384dd0d42 0x34042a8822b056a 0x8ac6e583ad0762)) (q (w 0x1d1a1d6c4dd018e 0xeb439d86db0eb2 0x8ac2bd80c709ba 0xec62e28772875b) (w 0xb4c1ddc57b0751 0x31c11583b1075a 0x7f40c085688457 0xafc35186fd00aa))) (q (q (w 0xb9c28987090582 0x1c242a88dad0e16 0x1bd438386d5178a 0x1d620c0c22b018e) (w 0x1e6c3c0857b09ba 0x15ec3a2846f0dda 0x7f40db8592857f 0x151c4da868102fe)) (q (w 0x1a8437782b50aa2 0x243a0dbc57b0dc6 0xac415781fd02f6 0x1e1435a827100aa) (w 0x9c43fe89010942 0x60415f83bb036e 0xd1c063822b00aa 0x31c0c083b1018e))))) (q (q (q (q (w 0xa041b08646818f 0x102c0c8802682f7 0x167c36141818e8a 0xea42348c0f0b0a) (w 0x1bf4253877b05c2 0x9c6a287090e0e 0x1bec06380390402 0xb842ba83a88323)) (q (w 0x303a0dbc77b0f36 0xe542758ab907a2 0x16e42f98483072e 0x129c132827b0b66) (w 0x7f60f981f50816 0x15ac2b6823505cd 0x7cc0fe8483072e 0x37442ba82930d6a))) (q (q (w 0x1dec170840b0752 0x9c0c884a7036e 0x6de06380390402 0x99c319852f10b9) (w 0x101c173837302fe 0xad44da81450392 0x1acc376879b0aea 0xca0fec3090f02)) (q (w 0x7241658aab04e2 0x6dc1ae81fd0816 0x31c01c8201004e 0x1dec17041918322) (w 0x31c3f6846f036f 0x2fc61141918322 0x9ec40a81d31656 0x1d143a38b63056a)))) (q (q (q (w 0x1a040db873b0d4e 0x1ce437a8d7d0e8e 0x18d205fc0c70322 0x195a063c2e106fe) (w 0x2af41c4851701e6 0xd3c32a80c7074e 0x1e6c15a8695004e 0x319c53140c78e0e)) (q (w 0x9c0c8c40b01e7 0x1af20e9c6950393 0x19541708a63074e 0x74c3ba86fb056a) (w 0x31e05f8039018e 0xd3c2f08339104d 0x128c05c877c83fb 0x1bb410d84590cf6))) (q (q (w 0x15c0638d430e0e 0x8ae05f8039069e 0x8ac05f81d30071 0x1a54075802683a7) (w 0x74c37d86e1107e 0x31e0638039017e 0x340a075cc0f004d 0x2fc063848f0be2)) (q (w 0xea438640bf8072 0x2b1a0e9ccc5018f 0x230c33283d71592 0x86c66287210aa2) (w 0x64a115c6f10dae 0xee43fd81970b16 0x1c7c01c822b0872 0x8ae37886d70436))))))) (q (q (q (q (q (q (w 0x9c20584970595 0x1b5c1c5822b046b 0x1c4c38f81d300b2 0x74e05f8cc50e1a) (w 0xb2a0e3c297038d 0x8d2115c08906f6 0x16436b838b038e 0x33140e9834d018e)) (q (w 0x1c34389871f0072 0x15d40634059817e 0xec11586d6818f 0x9c2ba840b018e) (w 0xe402c82010e42 0x1c34389871f0de2 0x7f41904059817e 0x2fc01c80590e26))) (q (q (w 0x1ef45118608818f 0x1b5c0fe80270816 0x2fc389871f018e 0x16601c8059069e) (w 0x28a05fc33b0941 0x58437f40c7877a 0x35843a088e917be 0x9c1aa805901e2)) (q (w 0x3c408d802f01de 0xe9c531416180b2 0xc3c1d28388838f 0x1400c801c83a7) (w 0x74c1eb87c90b22 0x41c01c8161069e 0x23a45938bdf005e 0x2bd200ec0f100b2)))) (q (q (q (w 0x17742ad8c350982 0x58624785ef0032 0x13340e9c3171139 0x2b840b080c70496) (w 0xe400c848f0342 0x23a45938bdf020e 0x7402c811b01e2 0x1c4c08a880a803b)) (q (w 0x7602c801d0de2 0x19ca02cc78905c1 0x354c3294115803a 0x994140840b110e) (w 0x132c28585690ace 0x5862a884951026 0x15440b081810acd 0x204c0b984cb0b4e))) (q (q (w 0x313c170857d092a 0x9c43fe85a682c3 0x2d6c011816115ae 0x58600e81150afa) (w 0x11a427784130cb9 0x260c165418186e6 0x743cb81610343 0x7f624a8b0482c3)) (q (w 0x17842d18271028d 0xd7c27d8364828f 0x18d2100cdc70b2e 0x8ae0f881f90bae) (w 0x16c40c682011ba9 0x1e4c35987810456 0x9b43cd82b50112 0x8ae17486ed04ce))))) (q (q (q (q (w 0x30bc3cd82b50f2e 0x2a407080270112 0x1c1c3b987930dda 0x58408a81fd092a) (w 0x22843844235803a 0x7f41788bc50527 0xafe11a801d02c2 0x1ba4169c5f10151)) (q (w 0x8d408a81fd04e2 0xc5e00e849502c2 0x102c34084ed0ddd 0x9c18b82170643) (w 0x125411a82bf028e 0x51e00e816103fa 0x4440fec2330151 0x3c46e488e902c2))) (q (q (w 0x4520a3c147003a 0x1c6c0b0849505a6 0xb2a08ac147003a 0x51e00e857d199e) (w 0xb2a0b0c3bf13e9 0xefc3c342178afa 0x333c6c781be846b 0x6fe0a3801d0f26)) (q (w 0x1ef41c98be70151 0xefc20289c10596 0x743c98ccf0bc2 0xedc1f642bf8072) (w 0x5242d885df0c66 0x9b40cc8453089e 0x308c10c821301b6 0x2ec15984591212)))) (q (q (q (w 0x8ac41940bb8112 0xc3c26a84c702b2 0x6663cd82b50dda 0x10ec109c19712e9) (w 0x108c29283bd03d2 0x5d418e88a5098e 0x2a40cc83d700a2 0x19ec3cd82b50596)) (q (w 0x109c15f80270176 0x333c38386b30f02 0xe4376801d0f26 0x1ef44038da88177) (w 0x51a0ccc5e1080a 0x10943b981bf0176 0x8c205dc11501e2 0x1d5a0a3c01d0046))) (q (q (w 0x335c5b141bf9262 0x1cac0c141e9803a 0x740f48c4f05c2 0x742db8147022a) (w 0x46c2858300828f 0x3c40a38dc91ac2 0x741184147803a 0x60c3af85a68307)) (q (w 0x3ba0a3c147003a 0x178a0f4c0f1132a 0x3bc6e48d610afe 0x51e00e80f1028e) (w 0x1c0c0d58d8f0151 0x2e2c58f86308433 0xad405482e100e2 0x6ac6c780a90f2a)))))) (q (q (q (q (q (w 0x8d4013801d0432 0x6ac0a340718072 0x8646c788988433 0x2ec08a801d00e2) (w 0x1c60a3801b028e 0x2a40288c671149 0x86633086e91076 0x22420580510339)) (q (w 0x67416782e0833b 0x8641388199004e 0x51c00e81830b36 0xe408a80bb00e2) (w 0x8642e286fa8433 0x7a2038c0bb00e2 0x372447482331132 0x51c038811b01e2))) (q (q (w 0x741c24071803a 0x68201dc0710076 0x2ee038801d03ca 0xe408a87130332) (w 0x674013403980e2 0x1c7c16580a90072 0x1c4c00e871b03ca 0x2ec038803b0dae)) (q (w 0x23a40fe81828073 0x1c438d80bb0072 0x19ca01cc01d01e2 0x1d54373403b9a6a) (w 0x2ee1b8802680e3 0x18da08ac14f05c1 0x5ec1734147857a 0x31d4170814f0842)))) (q (q (q (w 0x5ee6b9873f056a 0xad428784a10dcd 0x1cfc694817b068e 0x5ee01c81111ae6) (w 0x60e4da81f11009 0x26d40c180290dd9 0x1e6c28882e10d02 0xe43c0878d0e0e)) (q (w 0x371a014c4dd0e82 0x15ac20b84130b7e 0x15040a78bc5088e 0x144417085510dfa) (w 0x147c402419d8e02 0x218401341a194c6 0xd3c27881a106e2 0x1444170819d0df2))) (q (q (w 0x124c38487010aa2 0xa426e87410072 0x299a0cec17b0222 0x1dc220839f055a) (w 0x2f6c32c867d103a 0x11c44d8815714e6 0x118c0f882070766 0x14401382fd07f6)) (q (w 0x53c0b880d7100a 0x33643b4874101e2 0x13dc0cb87c680ef 0x18da06bc5ff0682) (w 0x13ac0a481fb01d2 0x110c2a6856d082e 0xac448080d7088a 0x1bbc13888ad055e))))) (q (q (q (q (w 0x1444170807707a6 0x1e3c66c87850d6a 0x1d0401c84930ed2 0x6740bd81110052) (w 0x38c288832a80ef 0x54c0138ca70ec2 0x11ec1bc40d7856a 0xa401c807701ae)) (q (w 0x1de0ce817b0222 0x2ee13883210175 0x2ec3778bfd00b9 0xd3c27884f90342) (w 0xa40ce80770da2 0x5ec3a080390926 0x60c41f40298222 0x1dd428882e10d02))) (q (q (w 0x44401486fb0eda 0x19ca014c03902f6 0x17601c80291a5e 0xe401487530ce5) (w 0x30946c782e080ef 0x35e16580bb8b8e 0xb2c071c83700e1 0x1d0402e807701ae)) (q (w 0xa601c80290076 0xa4390403b8b06 0x16d471485a480bb 0xec6b38c370172) (w 0x172203bc0290072 0x270c2b4802b04ea 0xae429c84a90536 0x1b5c10d89f3056e)))) (q (q (q (w 0x1c546538027029e 0x14242a88cc50de2 0xae38c851105c2 0x65c0d083b50dad) (w 0x1c441a784f709e2 0x1bc424980770056 0x30dc38f805d198a 0xec28882e11ace)) (q (w 0x1c4c01c80290e32 0x5743e240298052 0xee04e819a8057 0xa043ee80910c8d) (w 0x181c1e6405d84ca 0x88403140778b62 0x2740b88bbf04c2 0x18a0a4c2e101af))) (q (q (w 0x98a0a7c7dd02e2 0x53e0b8814f0442 0xb820aec2211599 0x1f043b4417b85e6) (w 0xa44126419d8e12 0xefc18841a185ce 0x35e40380d683cb 0xf5c1838d890ead)) (q (w 0x27406889630806 0xee1df80f10076 0x2f22068c05b1afa 0x7a61948c0f1af6) (w 0xc2c61d83410eea 0x35f43c780d1004e 0x127417040d180b6 0x34401b85cf1afe)))))))) (q (q (q (q (q (q (q (w 0x1e6c02d8d7d01e2 0xb2c0ce80290072 0x7ee20286b081a3 0x17ec10882710599) (w 0x124466781b319ba 0x1dd41a681be83fb 0x196438b8405052e 0x1fc0448081004e)) (q (w 0x1e6c37782710342 0xb2c06881fd0e12 0x3460148039033a 0xb82021c04305c1) (w 0x16b4126419d900a 0xac2d741a18c0a 0x3040d080870002 0x2dcc0a44001818a))) (q (q (w 0x7a2015c03703ca 0xea043c3870682 0x16c37a80f10056 0xae01485bb0596) (w 0xdc6bf814f05c1 0x35141f7807f010e 0x1c0438380f10fda 0x16c01384d90dea)) (q (w 0xa401c82cb0056 0xae06881450b76 0xee2b585870941 0x21e3838d450596) (w 0xb9c2c381fb0ad5 0x2f1438380d10596 0x21c2dd802b0052 0xac06886d5178a)))) (q (q (q (w 0x53a015c0d1028a 0x2014028852717ce 0x151c1608000810f 0x1a8c37e86f905ce) (w 0x144417080870daa 0x63838d730e02 0x4060c0510b49 0xb8469a8d730172)) (q (w 0x682000c7010a22 0x93407e82c100e6 0x2abc514407385ce 0x1fc068c44701fa) (w 0x1a8c37e844700e6 0x166c2e186fb0e0e 0x21c5e280010daa 0x35cc380851105c2))) (q (q (w 0xe4014802b0e12 0x1bec1b881c88003 0x144417080010df2 0x1c1c3808d731a6a) (w 0x23aa000c02b0072 0x1da039c2710eba 0x1de4fb8605095a 0x1e1403b807f05e5)) (q (w 0xb8439f82710d6a 0xac4157878f0a22 0x21c377827105ce 0x1cfc3c7851105c2) (w 0x1dc17c802680ef 0x144417080870ed2 0x43cd873f0f1e 0x1de01c80290056))))) (q (q (q (q (w 0x2e422080db0ee9 0xcdc12e87570cfa 0x21e1a786b50f0a 0x21c01381910ee9) (w 0x1e6c03b873f1a5e 0x401580290072 0x31c4014846480ef 0xac03b80390002)) (q (w 0x5162878668810f 0x34c2039c0730d01 0x21e0158039010e 0xa43b984650ecd) (w 0x14f20a4c00100ee 0x144372414f8a22 0x9c423286de8343 0xa5c4a4824a837f))) (q (q (w 0x6fe0df868083cb 0x6fc0f4c83f0d01 0x53c17081490306 0xe4015800100ee) (w 0x21e014808701e2 0x1f2a05dc0bb01c5 0x2e46118197134e 0x8840b2815681c7)) (q (w 0x3020a4c25f04c2 0x33e406d414f81c6 0x1acc3c083370cf6 0x16c40c640db8172) (w 0x26d427c81ad0b2e 0x9b4133819709ea 0x9c04482e71846 0x2e40a786ed01b6)))) (q (q (q (w 0x14441a782e10182 0x1e343a98d290ee6 0xad42cd87810d66 0x108402e82e68183) (w 0x30403982b501ae 0xac0008077010e 0x24f202ec0390052 0x522039c00501c6)) (q (w 0xd4c15a807313b6 0x64441f4073869e 0x1cc1b880270d02 0x21c060859b00ba) (w 0xa4015800100ee 0xe9c360405d8072 0xb8463a851114c6 0x1dc04382b500ba))) (q (q (w 0x2ec01c802b0002 0x1dc01580390182 0x601480870002 0x1c82015cc370f81) (w 0x16742ff405d8002 0xac21a844708d6 0x17438987110de2 0xae01480010072)) (q (w 0x1c440158d670f81 0xae01c80010de2 0xeaa02ec0011aa9 0x3c40eb8423086a) (w 0x30dc02e4073886a 0xe4000802900e6 0x359c09c40298056 0x601c80010052)))))) (q (q (q (q (q (w 0xb8410483a70b95 0xc2014c5111a62 0x23a4014800101e2 0xe4078807d17be) (w 0xa6000811b020e 0xe4000811b07f9 0x1c1c2ba879a8057 0xe9c55382e08063)) (q (w 0x23a40dd8d310a22 0x46c014802b00fa 0xa6000803901e2 0x3552015cccd0e31) (w 0x1c033405d8052 0xb840258209167e 0x30dc28888e9074e 0x41c014871900ba))) (q (q (w 0x607880390002 0x3752014c4790b7d 0x1d9a01cc3ed1a82 0x12e29c87690aa2) (w 0x28a02ecac1083d 0x2a40734073800a 0x31c570824a80ef 0x2d741c84087891e)) (q (w 0x2ee25889d68153 0x792060c0a70db5 0x92c18682970016 0x31e2c5872c8017) (w 0x1d5a060c0c10dcd 0x35e54e834906de 0x1bba06dc1910d39 0x5c17040e3868a)))) (q (q (q (w 0x1e442bc804a802f 0x28a4037404b8436 0x10142f087a880df 0x5264ad82e08273) (w 0x1e6a0a2c1450ce9 0x8fa0a7c6591b3e 0x33cc0944165810a 0x4a6320861d0dea)) (q (w 0xb2a09cc1390a2d 0x694170418390de 0x5c60b882e0831b 0xb82028c05105c1) (w 0x59c170417582ea 0x6963ff82e082cf 0xb82026c04d05c1 0x7b417041bf83ce))) (q (q (w 0x79610382e083af 0xb820f3c1ef05c1 0x11c170417382e6 0x14e02982e0808f) (w 0xb820f0c1e105c1 0x249417041ed840a 0x7ee43382e083df 0xb820feca2b05c1)) (q (w 0x247c170420587e6 0x8265b582e0840f 0xb8210cca9b05c1 0x1fa4170422b90be) (w 0x8fe56e82e0846b 0xb8212ecb3705c1 0x2f9c17042758fa6 0xa6e37582e08523))))) (q (q (q (q (w 0xb82157c96505c1 0x74468142b19822 0xade6b682e08567 0xb8215cc1d10e9d) (w 0x7444d142bf894a 0x38607082e0859b 0xb82167cdab05c1 0x210417040a5814a)) (q (w 0xbce2e582e085a7 0xb82180c81705c1 0x37b4170430d9072 0xc4635f82e0861f) (w 0xb8218bcabf05c1 0x16f417043218a96 0xcae2fe82e08653 0xb8219bc38d05c1))) (q (q (w 0x168417043398bca 0xd365d482e0868f 0xb821a9cd4f05c1 0x77c17043559c3a) (w 0xd7659f82e083bf 0xb82091c12305c1 0x47c170435f911a 0xd865fc82e0823f)) (q (w 0xb821b2c4b905c1 0x4dc170436f971e 0xdc625e82e0826f 0xb821bcc82105c1) (w 0x231c17041198232 0x30e06182e086f7 0xb821bfc1d10c59 0x5a417043858caa)))) (q (q (q (w 0xb1e16382e082d3 0x69a1c3ca9f05c1 0x50417041a783a2 0x18e03182e08283) (w 0xb821c4c3fb05c1 0x74403b438d955a 0x74614c82e080ef 0xb82054c0a905c1)) (q (w 0x8cc17041a18342 0xa6601780268467 0xb86083816b1861 0x1a3a1c8c1071575) (w 0x6a634f82b50352 0xb2c28880af05e5 0x1d9408388e9074e 0x1a7434885430c76))) (q (q (w 0x1a7c15a83510d2e 0x60c00086870d0a 0xbce000824906a2 0x41c095816b0379) (w 0xe7e0658cb6872f 0x3aa005c7eb0015 0xcdc3888447040a 0x1c641798d550a22)) (q (w 0x15d423e87210e26 0x19f21d2c6f10e42 0x16921d5c2710c4a 0x19621d6c0530196) (w 0x9c1d58a770176 0xe94384878f040a 0x33fa05dc2cb05e6 0x25843318a77075a))))))) (q (q (q (q (q (q (w 0xbcc1d282050dee 0xe9405d88370176 0xeae700878e8177 0xeac41b8e010e01) (w 0x2fa05dc3a50176 0x1bdc01d43ab875a 0x25740868756875b 0x7241a78099034e)) (q (w 0x2ec3a088230756 0x1b4c05dc3a505e6 0xe9405d834b106e 0x355c4b08dfc821b) (w 0xefc1b780f50196 0x1c244118741071a 0x69e13883ac81eb 0x151c0c082c10609))) (q (q (w 0x69c07a84a105d6 0x9c417986a30e12 0x2ec6be8dd1074a 0xbbc6fc40f5821a) (w 0x100c6ab80150712 0x208c3a08099077e 0x4c40e685288303 0x15b403380650996)) (q (w 0x2bc023835d000e 0xaf42418df90726 0x15d46be818105fa 0x57c51784a0800f) (w 0x4346f780f5000e 0xe9413882f30176 0x169410980a8800f 0x7ac37d4067869e)))) (q (q (q (w 0x1e72003c3a5000e 0x380438c81070672 0x1bc438c87210aea 0x31d205dc00705e6) (w 0x6f408382cb14ea 0x1c05d83970256 0xe7c6fc40f585e6 0x6f407a88231bfa)) (q (w 0x2ec092812d0256 0x2ee003810705e6 0x12207ac10702d5 0x1ce40eb83a7002a) (w 0x18ac05380af008e 0x38043b6871301ea 0x1c05d876d0fda 0x1a043cd400785e6))) (q (q (w 0x1d9c05e8024802b 0x5ac099863500ce 0x14c53b867b19f2 0x13741658d290a1e) (w 0x1e6c15a878d0ee6 0xbcc1cb801511be 0x1c7c38380310ee6 0xc43c68e01000e)) (q (w 0x35d41b54007800e 0x19e69482ca804b 0x5aa053c04d0201 0x3141ac40bb825e) (w 0x316099816a817b 0x1412086c4070309 0xcdc34341258f4a 0x606097838c825b))))) (q (q (q (q (w 0x1a7a0c2c1a90d39 0x1a7442581a78d02 0x1a1c34281a98492 0x1a1a0dec007003a) (w 0x102c44d41a98352 0x212c34881a90532 0x7434282490d3a 0x2ec29541a9800e)) (q (w 0x22f433141c98df6 0x15440e487410676 0x72637d87070e12 0x5c3908879004d) (w 0x5c05d8342802f 0x1c8200bc71f0492 0x1c4c00b866508aa 0x6a40e480070e3e))) (q (q (w 0x736065836e802f 0x73463e809906e1 0x60630981eb0302 0x9c434080bb029d) (w 0x1c05f8181004e 0x53e00b81a90392 0x5600a80bb11bd 0x52413a82ff0a05)) (q (w 0xe641ce87450b82 0x18d46e383930736 0x33e434088df018a 0x1e043b980150f36) (w 0x72400b86f3029e 0x6a400384a709ba 0x3d410e8b66802b 0x560d48007002a)))) (q (q (q (w 0x15ec17589df0d51 0x1eda00bc01504e2 0xaca07ac0cb069e 0x1a544724149890e) (w 0x32c02b84a2829f 0x11543888665069e 0x53c0138721194e 0x1c4c2c1887d05ea)) (q (w 0x1a1c38f86f1002a 0xa4a0a7c007003a 0x1c1c5e286f505e2 0x1261d380488303) (w 0x178434a840518c1 0xae20d4c5130e8a 0x2cac4da41c9809e 0x15646e341cd8bb6))) (q (q (w 0x734245804a8427 0x9c0e4868104ce 0x1dcc3a2879b0352 0x6f400b86b30f02) (w 0x129c26e82490302 0x444289814f000e 0x2840884017802a 0x1c4a025c0ef0df6)) (q (w 0x3582077c6870142 0x4464748185038e 0x215c29c81490eb5 0x28439c87750aa2) (w 0x15ec10d82990222 0x12c37980ef0a26 0x1c00e8017002a 0x1a740508772802b)))))) (q (q (q (q (q (w 0x7402586f3002a 0x1cba00ac017000e 0x1fc58b401794ba 0x21c26a89ec8097) (w 0x108c1074087891e 0x10cc1ad802681df 0x10cc1b34111810e 0x292c65a4149810e)) (q (w 0x1c2478433004e 0x4440a481eb002a 0x4461248007002a 0x28a20a4c21305d1) (w 0xf2434081490812 0xd14289874501de 0x1e043b9879b056a 0xc4c383871f0d66))) (q (q (w 0x9c04381110ece 0x7430681b70866 0x4461248007002a 0x22cc0a7c18902ad) (w 0xb2a05ac0b50482 0x203405840a18142 0x28e24785630146 0x1cc051805f041d)) (q (w 0xb2c289873901de 0x18340db81070142 0x444017805d003a 0x1c00a80871046) (w 0x446240078492 0x762c785e0802b 0x17e03f866d0d8d 0x1c7c09682f511c9)))) (q (q (q (w 0x17c08140738e26 0x17e0838007009a 0x1b1a043c0070461 0x25c42bb40a180a6) (w 0x20dc3a940a38e3e 0x1c69a8d671a5e 0x31432840b1810e 0x1424095809f1ac6)) (q (w 0x21c03b81bb1ace 0x2c600380b101ce 0x1efa037c30b00dd 0x17c13888df018a) (w 0x3be2ab843e80bf 0x1d404f80c50c85 0x21c203ac6870e26 0x17c03b88e90466))) (q (q (w 0x260a02fc07700ea 0x21c058800700e6 0x81401140738002 0x1b1a03ac087000e) (w 0x190403a802705ee 0x14c4b0866314ee 0x1c1c37d868505e2 0x2c400380230e12)) (q (w 0x8e0398001010e 0x28203ac0bb017d 0x1d432c856502b2 0x1e6c34f8205004e) (w 0x404380070b4e 0x9243b1407580e6 0x1cc01180750002 0x28641b857c813f))))) (q (q (q (q (w 0xad410040b1840a 0x1e043598cf912c2 0x99c13688c918b2 0x92453b868104e2) (w 0x1d405880271bba 0x335c04380730046 0x7a404f8249000e 0x924039802300ea)) (q (w 0x1cc01180750142 0x1b12011c087000e 0x1c12480230a1a 0x21c003805f010e) (w 0x77c15840078002 0x8e04b8171033a 0x29ba02fc0070919 0x43414073809a))) (q (q (w 0x1d6003848d000e 0x1d40ce81f11935 0x8c00086850d0e 0x6c143402380ea) (w 0x352011c0070046 0x21e04b82531a92 0x1c34181c30d2d 0x1b9a04fc0010046)) (q (w 0x8c00380a19c02 0x2c40038aaa8163 0x72a05fc1ab0163 0xe4c0ca40c5812e) (w 0x8c05f8511018a 0x342206ac09f0162 0x1db420580d514c6 0x8c05f85110f1a)))) (q (q (q (w 0x27c05880c5004e 0x2c402d80230d76 0x41c538809e8163 0x27e00380b1050e) (w 0xad452a80f31775 0x183434882f50d3e 0x1a1c342869d013e 0x6ac34140b18002)) (q (w 0x8c05886990a1a 0x3532058c001000e 0x71c347869f002a 0x1a1c34288e90d22) (w 0x404f860d0162 0x543358698802b 0x1c341805b0046 0x1c24680158002))) (q (q (w 0x2c44290820e8047 0x2c644b82ca80b7 0x5404f805b0045 0x13c04c83da802b) (w 0x16e08a80268047 0x18a04fc04d03b9 0x13411a82630442 0x1a12031c171012e)) (q (w 0x4036c68700da 0x3160b88388817f 0xd4400a80010305 0xc0c5ca40d58002) (w 0x2bd4105800f0726 0x1d345d889871036 0x3542ee80910032 0x1c341869d0d22))))))))) (q (q (q (q (q (q (q (q (w 0x69c34240f38002 0x43438111852a 0x452079c0f3022b 0x382079c0f3026a) (w 0xc340e8860d0a76 0x2e540038683012a 0x1a7434880958732 0x3cc30a80150d16)) (q (w 0x1a1c08880d50002 0x144c03640e18002 0x384036c0150d16 0x25430a40e18002) (w 0x54345869d043a 0x4348800101aa 0x25414a8624812b 0x38432d86870d0a))) (q (q (w 0x144c05f40958002 0x54000868b012a 0x1a0c06288e8812b 0x1b404a80070002) (w 0x1c2f440018002 0xdcc1be406d802a 0x75c0b8805e812b 0x2fe0578001008e)) (q (w 0x1b6003806d0db9 0x9fc0fc849b0b25 0xaec22b85510a8e 0x1dd43058629103a) (w 0x1ab438987730cde 0x1d0400a84670df6 0x1b405d805b0676 0x1fc026810480b7)))) (q (q (q (w 0x2ee065806d962e 0x3163ba84c50c99 0x35637d87130ee6 0x34a439f84c5043d) (w 0xb2c00a8c371ae6 0x16e26e805b0e82 0x35600a8c7d01a9 0x16e00080bf00b5)) (q (w 0x16c61580150e45 0x31d43a08de080b7 0x16e02d8015017f 0x402f858d0001) (w 0xf4565405b80b6 0x1c0398286807b 0x16c02fc1070002 0x3861c8800080e7))) (q (q (w 0x3ce0838a5f16cd 0x1c02d8499050d 0x54079808d017e 0x16c14380730002) (w 0x2154389405b800e 0x1b7a039c0150e1a 0x26c0cd40bf81c6 0x1dcc06286fa8223)) (q (w 0xe1c05d8073018b 0x1ca05dc0cb17c6 0xb5c09240739a92 0x3fc08281310252) (w 0x9c5f18b1700fe 0x5402d80cb0222 0x2ec03980c50002 0x16c0888517004e))))) (q (q (q (q (w 0x403a80cb17c6 0x2ee63a806280e7 0xb2c6be8a0f0fd9 0x290401a80650726) (w 0xa3409e87c312e6 0x8dc004810316f2 0x10144aa84031562 0x2ec04d8717077e)) (q (w 0x16c00a800100ea 0x2ec16540c580e6 0x54000805b00ea 0x28642a18cb08197) (w 0x1fb4031803d1bf2 0x257c6be84d90062 0x31401380cb0676 0x402d80750176))) (q (q (w 0x2018c073002a 0x208c065403d810e 0x318c60740318062 0x21e38f80638e26) (w 0x21c19d823d1a3d 0x16c0b0802700e6 0x16e00080750062 0x352039c517162d)) (q (w 0xc4000809f011a 0x27e03a805b007a 0x2ee00a887d1005 0x9943d281250c39) (w 0xf404f80bb1a3e 0x1d4018800100b6 0x47202dc0e10063 0x16c03ac1211432)))) (q (q (q (w 0x3702000c0310002 0x208c00a803d0752 0x17c00382870002 0x1e14780018062) (w 0x2a200ac167037d 0x40c6834f00a2 0xf63c580008063 0x202dc2230001)) (q (w 0x68c000405f858a 0x2a60c68000813f 0x205dc0cd0001 0xa8c00040c5819e) (w 0x32606480008197 0x2066c2a50001 0xaac00040cf854e 0x386112800081ab))) (q (q (w 0x2088c19f0001 0xa840004115853a 0x4a62a48000824b 0x2096c5ab0001) (w 0x18f4000413183fa 0x56610c8000826b 0x20b0c3150001 0x10bc0004167836a)) (q (w 0x60e36580008303 0x20c2c29b0001 0x19e400041898e0a 0x6761578000831b) (w 0x20cfc1cf0001 0xafc00041a38956 0x6a65368000834f 0x20dac2cd0001)))))) (q (q (q (q (q (w 0x23b400041bd8ee2 0x71e26f80008387 0x20e4c27d0001 0x1dfc00041cb861e) (w 0x73e2e88000839b 0x20e8c00704ad 0xc4400040f981f2 0x776190800083af)) (q (w 0x20efc6110001 0x36ec00041e9879e 0x7e64d7800083d7 0x20fec2e50001) (w 0x70400042018f62 0x8161a980008383 0x2105c2d10001 0x45c00041238246))) (q (q (w 0x47e08f8000822f 0x2109c3650001 0x4dc00042199682 0x86e1bc8000826f) (w 0x2061c0c30001 0x1174000416d82da 0x87e1638000843b 0x2110c2390001)) (q (w 0x2144000406180c2 0x37e06f80008447 0x1aa000c1130001 0x7bc0ab4007800e) (w 0x9c4390406b82c2 0x32c41541138ae2 0x174c3c6416183c6 0x7b60f6834c83df)))) (q (q (q (w 0x1c920d0c1a1022d 0x12843a942258152 0x2a411280711ace 0x10ea112c0cf055a) (w 0xc6c1dc838f10c6 0x7960f2832a8463 0x20ec20581ef0d39 0x35da0f7c0270512)) (q (w 0x34bc69b8d670aa2 0x1dd211ac2cb0ea6 0x8d43a542378586 0x89405482358176) (w 0x92a112c0a90366 0x14421180fb14f2 0xef43a581ef0473 0x78c0d982d5075e))) (q (q (w 0x78e0548491044a 0x55c1de84d30a69 0x92a112c1e50472 0x8c61fc83490462) (w 0x65411cc4770f25 0x12fc14f41959716 0xbac27380b31972 0x7c418380090bd6)) (q (w 0xe4c1488529071e 0x2a43cb8197032a 0x21e2004c02700a2 0x1c43a98d2f04e2) (w 0x4d411880270012 0xd040a684db0476 0x3ec28382110146 0xd240548229022a))))) (q (q (q (q (w 0x78c065805107f2 0x6ec14540098436 0x1c63cb876f1116 0x242e380a90ce5) (w 0x844054819700e2 0x1ce2004c1e30196 0x1b84348876d0bda 0x5841d7802703de)) (q (w 0x240d381e5171a 0x12440f180cb022a 0x147410440098152 0x1c600484930396) (w 0x28e41f81cf0e25 0x2bc0c2802708ce 0x33406a80bb03ae 0xd1c00a81568167))) (q (q (w 0xc403880b300b6 0xf200ac0090436 0x540048797046a 0xb2c11285c68063) (w 0x1c6248821b0366 0x1c402d83470411 0x2600480150062 0x564748043047d)) (q (w 0x10c08f40318152 0x1f405785090596 0x2401880e711d2 0x1dd40a387468013) (w 0x84c0b8825a8063 0x60406682c902ce 0xadc0e382090406 0xb7416540438152)))) (q (q (q (w 0x2402181a10b8e 0x14470d83608013 0x864028806a8087 0x1ae1a2875a80a3) (w 0x73a038c09302f5 0x2ce38880af84e2 0x2bc39040cd8dbe 0x39e2a889f881ab)) (q (w 0x39c07dc0d50ddd 0x124c27984f9019a 0x342073c0a9026e 0x4dc06a80d18426) (w 0x47e05480510172 0x102c51482f90e41 0x39c066811f004e 0x39e00480a9026e))) (q (q (w 0x2a402880b901a1 0x39c377844701d6 0x2a409b8009019a 0x3342b980fa80a3) (w 0x2a409b800900a2 0x32e40a0868680a3 0x4dc02886830d3e 0x23a2028c0a30152)) (q (w 0x146054805100f2 0x11f203cc49302b1 0x1440608067015e 0x1bbc06a879a80a3) (w 0x1b7c059876680cf 0x2402880670ae6 0x4e200ac0a9002a 0xda2028c6530a12))))))) (q (q (q (q (q (q (w 0x784695406784e2 0x1f8c4d480670086 0x34bc2a88d6704e2 0x5439440678ea6) (w 0x1c402840a38012 0x1d4c205841b1352 0x1445148d3880a3 0x5400480a31a5e)) (q (w 0x540048bed0e96 0x1c62028c23311d2 0x1c7c36b870d1996 0x28e2e3872880e3) (w 0x1442e380090e51 0x1460d08015802a 0x2be004849302b2 0x2ce0de806101a5))) (q (q (w 0x5400480a9015e 0x4240288722815f 0x2600a8009015e 0xf200ac5c707b9) (w 0x1e32028c0c50152 0xf40cb8c0f0472 0x141a0843b0882 0x9c029822b07f2)) (q (w 0x240618051018a 0x30c02880c50786 0x1443cb874b0012 0xc041e140af8012) (w 0x31402880af020e 0xb4a028c0090186 0x124c0548079151a 0x1234033872880f3)))) (q (q (q (w 0x19e004805100f2 0x19c3b989010e25 0x1e402181f1091a 0x28a021c00900a2) (w 0x24028804300f2 0x14c3eb82068087 0x1e4083801500cf 0x5600480510086)) (q (w 0x145a021c04d01bd 0x1b406280c30652 0x2406280c3004e 0x24021874a809b) (w 0x314021804d0c06 0x41c053404d8012 0x13600480c5009a 0x4dc02680c30fe1))) (q (q (w 0xe4c054821311f2 0x24029820504ea 0x239c176871280a3 0x1234028883d0eea) (w 0x10c10481f10192 0x512028c0a90012 0xb2c61b8d290bb2 0xf2c3b3406d8da6)) (q (w 0x1b60368c0f00f3 0x1b4389883f05d5 0x8240f8805101da 0x9c05480430192) (w 0x14602680090186 0x8ac24880cb0e39 0xd5410380c30026 0x2400a804d00a2))))) (q (q (q (q (w 0x1b60288723002b 0x5ac6078b6f1439 0x117c19480c91432 0x3354668830b1436) (w 0x9c0368461191e 0x14400a804d0186 0x171c026833d0012 0x28a00ac051002a)) (q (w 0x41c02680430602 0x19a021c009002a 0x84c05140518426 0xb84023810300a2) (w 0x41c02680430192 0x40a021c009002a 0x15cc399805300a2 0x41c021875b0eea))) (q (q (w 0x56004804d002a 0x2600a81230011 0x5608a89e709c9 0x2322021c5710e41) (w 0x7b40ab40478226 0x9438f404d8222 0x1c444088720804b 0x1bba028c71b0e1a)) (q (w 0x1b7c37486db1022 0x19e0ba81be80a7 0x9da031c4a100c5 0x12541af406d805a) (w 0xf4051c0a90012 0x2be1c28008814f 0x18c377883b1069 0x33c156821f0006)))) (q (q (q (w 0x3c0fd4063804e 0x18c10b40c182d2 0x20ac1de80150182 0x6cc0578009171a) (w 0x5605380cf0152 0x85a031c0c102ad 0x5402880530942 0x2a40d980cf055a)) (q (w 0x3040d34015815e 0x132028c009022a 0x5459388e900be 0x560538051019e) (w 0x5410c834700cd 0x3b460740158012 0x2942918130809b 0x2582028c35f100e))) (q (q (w 0x260c2d38b5b113e 0x14401380538596 0x32c0d980bb0006 0x28c05780a9002a) (w 0x99435540518012 0xf845e0853f048e 0x148c1678131080a 0x2940ab84cb09aa)) (q (w 0x494088835f0182 0x2a400a80cb0366 0x34c00480a3015e 0x28a2033c051002a) (w 0x26142d38b5b113e 0x5406581b30596 0x9c02880af0152 0xe24474401580ce)))))) (q (q (q (q (q (w 0x56004801502ea 0xb2a028c4850ee9 0x692033c69f182a 0x79c00780a38a46) (w 0x2192007c20902ea 0x1b63c8806d01da 0x3e00a800f0011 0x130c02c80130415)) (q (w 0x5cc0548111092a 0x213200ac009001e 0x7741018317033a 0x3c0b98015037e) (w 0x28c12e40158012 0x5cc00a81290402 0x8aa007c009001e 0x52c08c4015800a))) (q (q (w 0x30c004816d02a2 0x4440314059801e 0x24007837b0012 0x145400a805280c7) (w 0x17c001805b048a 0x30c013814d034e 0x1640db8063044e 0x14a00ac00f0012)) (q (w 0x540648003070a 0x1640db8063044e 0x3c0618009004e 0x3ba007c6bb0013) (w 0x12842b4856b065a 0x15440bc801584e2 0x1e343c787191872 0xb2c28886af0eee)))) (q (q (q (w 0x14e24981e90012 0x28202cce010d2d 0x52029c00900a6 0x14c35d405f83ea) (w 0x380400440538012 0x6b438a81fe80c7 0x246416c82e302fe 0x296031807c8147)) (q (w 0x24446df405380a6 0x29e0af89d5032e 0x346439088e11a75 0x240af856f00f6) (w 0x2be42780528153 0x1a7c2b780a90f1d 0x14e029856f015e 0x862054c56f00d1))) (q (q (w 0x24043c640af832e 0x1e3c2a8805f0e32 0x1c643bb86af0012 0x2840048e010f1a) (w 0x2bc4ea405f8012 0x1d1a050c59b0012 0x28401b803f0b4a 0x15bc3cb87910012)) (q (w 0x17c2b7878f02be 0x15bc34f800900a6 0x17c2b786ef00be 0x14c05480a500a7) (w 0x2860ea824e80a7 0xfc200ac5510029 0xdc05340a5864a 0x2f644ce88fb0726))))) (q (q (q (q (w 0x94429983f1060e 0x1a7c377808902be 0x15bc03d8d190f1e 0x2402f859b0f22) (w 0x644376405f8926 0x2402f86c8814f 0x286050888280bf 0x5f413d81af02c5)) (q (w 0x224c441881503b2 0x21f471140af8a26 0x85445740c18012 0x29fc4418259081e) (w 0x50c69d827109da 0x1c9c01380890596 0x52061c4a70012 0x1a9c39d84cf03ea))) (q (q (w 0x144c3a38cbb0e8a 0x129c00480c10186 0x19c02f401580be 0x2400a868b0a26) (w 0x3066f48008802b 0x3f421680bd1b8d 0x34ea05ec447080e 0x1ec01387750322)) (q (w 0xb2c061c56f0f22 0x9bc4398006819b 0x1c843b487750f36 0x101435a878507aa) (w 0x2044508656800f 0xa5c1c588df0142 0x17842028007177a 0x33400486950632)))) (q (q (q (w 0x1e6a003c05f002a 0x33e39082fd05b6 0xb0c20484070291 0x1acc3c0803919f2) (w 0x284138883f18b2 0x15c0e480cf010e 0x9c0448009069e 0x20fc0504039819a)) (q (w 0x339c19380bd0e26 0xf94067802d0766 0xb60138089045a 0xb202bc2710141) (w 0x2406680070072 0x5406184dd06ee 0x394388400780be 0x1c6c46480a0805b))) (q (q (w 0x22401cc2cb0a1a 0x2243cb8038817b 0x1c24a8357004e 0x1e004805f002a) (w 0x1a5434680db0d21 0xe6003805f002a 0x231434e8cb90ad5 0x5402f85e1080a)) (q (w 0x329c34e4015800e 0x54346869f0d22 0x5600380390d1e 0x1a6402f850d00cd) (w 0x1e0048007002a 0x1b6c377856f0751 0x9a00ac0070012 0x1b842d185e1014e)))))))) (q (q (q (q (q (q (w 0x1b7c65386ec8073 0x9c37786e10072 0x1ba201cc5a30bc2 0x5401c80678cd6) (w 0x17c00386ef0ade 0x2a2c32340078012 0x5638682650502 0xb9a01cc56f0d3d)) (q (w 0x7cc0fa82790aae 0x144c711405f812a 0x30e2898726814f 0x14b42b389150ad5) (w 0x4ea066c30907da 0x132c25d826104ca 0xd041c183930a52 0x27c0f485010fe6))) (q (q (w 0x1e642ee81eb1092 0x18dc066807f0106 0x144c25381f103ee 0x1ad401380a7007e) (w 0x30c2b7810f0eea 0x1e140578d3b0012 0x9242b78d3b0d6a 0x24053803f094e)) (q (w 0x19cc00485130596 0x20e0048513000e 0x6c420b84130051 0x15bc1b182df0ad6) (w 0x133a014c1f303ea 0x542cc40a7802a 0xa405340af8e8a 0x1c34353873b0012)))) (q (q (q (w 0x20c3a387451276 0x19ca014c00709ba 0x1ce40048029189e 0xd0423940298106) (w 0x55c00683808107 0xd4429839300ca 0x13dc11080cb0906 0x6404887910f6e)) (q (w 0x762006c1f10106 0x344d083411c06 0xc418589bd0f32 0x1e3c03d8d19021e) (w 0x124c0f48c7502aa 0x11bc3cd8009007e 0x1c3a387750012 0x2463a86730052))) (q (q (w 0xa463a84850052 0xb2c01c800d8012 0x34004868b0a26 0xa600381ab001b) (w 0xc6613833502a5 0x34003869502a5 0x124c5718030806b 0xc60068007006a)) (q (w 0x2c0c2f085510fcd 0x125461287930f2a 0xa4286800d0062 0xb439040298012) (w 0x340148116805b 0x2a41654007800e 0x2400380dd0a26 0xa6003818f001b))))) (q (q (q (q (w 0x2c9c02980bb07b9 0x1c014807d0a22 0x1c006801b0012 0x191200dc039001b) (w 0x24271868b0a26 0x16400388e9001a 0x1e00d8009001a 0x31418f80990801)) (q (w 0x6e06283dc801b 0xf4114815101ed 0x2643a14029836a 0x286403f80728063) (w 0x185a01ac02704a6 0x1edc1a08035090a 0xf7400380090e4e 0xd14313403580a2))) (q (q (w 0x16941ee40398c6e 0xa401a8007009e 0x1c01a89cd0012 0xf618580a4806b) (w 0x6e003801b0069 0xaa401ac7a50c45 0x7dc05740519976 0x14440080410c46)) (q (w 0x1c00680070012 0x1d1465d84308083 0x54129803480a3 0x1cd42058051012e) (w 0x1c3a2887d0082 0x6c289873918ea 0x2a4c33440158012 0x5406280c90e6e)))) (q (q (q (w 0x1d1402087350816 0x1c43e8c750e72 0x56004801b0a26 0xd6013808b0819) (w 0x4e401a83230eb5 0xe4c6d0802700fe 0x3d4590808b096e 0x4c024813d0052)) (q (w 0x368408b81010116 0x1444003804f1642 0xa600a80090036 0x2e4006806d004d) (w 0x1c01480c9018a 0x1c0628030801b 0xc443287508063 0x1d843b686750892))) (q (q (w 0x32406280b9001a 0x166c00485110052 0x3600380150036 0x3469080c900e9) (w 0x324438c4007800e 0x3632186870dae 0x56323826f0db5 0x6e0ab84d70d35)) (q (w 0x8624781e90042 0x9c28b80299472 0xc600384331412 0xd631d826f0d05) (w 0x27540d685b10129 0x9cc134815f0902 0x1c8447e8719001a 0x1c4c36b870d0c86)))))) (q (q (q (q (q (w 0x31d434386a50e2a 0x17c3c7400d97be 0x23040af86510eee 0x1bba020c88313ee) (w 0x1b8c370863f00be 0xfc441813f0082 0x2ec4b086388083 0xe8438b819b080a)) (q (w 0x20432686590596 0x315a028c07f000e 0x1443778661068a 0x31d40048041000e) (w 0x308464540518012 0x2402886470db6 0x1a4c33f805e80a3 0x1a4417580090d3e))) (q (q (w 0x2ccc028863b0d16 0x24018800d17be 0xb9c2c4899e80a3 0x1ce4323874719be) (w 0x1060048c750082 0x10434185d50d2d 0xf432840418012 0x1b9a01ec00904de)) (q (w 0xf4370863f137a 0x28240208015006a 0x2f7c0068051004e 0x1b7a006c0310012) (w 0x68a00ac6ef0662 0x100a018c007091e 0xd61df809d0402 0x378438785730e22)))) (q (q (q (w 0x1c07c8513137a 0x1c4c32187190012 0xc400380010d0e 0x19c402f403d801a) (w 0x734110866f0c72 0x13a417382eb055a 0x3e4289803f027e 0x4b2020c009000e)) (q (w 0x1041654051800e 0x144c000805104ca 0x106004800701f2 0xd600380351731) (w 0x3e428985370d39 0x1a32029c009000e 0x1c0008053006a 0xf402086910c76))) (q (q (w 0x1c82006c00d17be 0x1c6c627803587fe 0x35c201ec009001a 0x12bc0d983750422) (w 0xf9c66f404188de 0x340048c4f0082 0x12bc165403d807a 0xd601a871a8083)) (q (w 0x34627803d126d 0xb74060403d8012 0x10ca006c00d007a 0x2640cd403d800e) (w 0x1c4728053818a 0x1c7c20d8059805e 0x17e3898643001a 0x474032c0c91a41))))) (q (q (q (q (w 0x942d4803480db 0x17c01382550e3e 0x2443e80070e26 0x77a012c6d70c86) (w 0xd600380c5012e 0x77c064811d11c9 0x940068035012e 0x1c4c38f841b000e)) (q (w 0x4ac1f440258c86 0x1c74065801680bf 0x17bc1ef8223020a 0x20aa00bc007091e) (w 0x184c0764073818a 0xbc3f08dd518fa 0x150c2c3856a80eb 0x1d42b987670d9a))) (q (q (w 0x1c02982cb0742 0x1d42198c7480eb 0x1d6a03ac0070012 0x1d439c87750662) (w 0x1d6003800900a6 0x313c165807317d9 0x34003800900ea 0x1a6a039c343004a)) (q (w 0x1514570824b09aa 0x1d6003848f018a 0x1c7400dc05b0035 0x1c24781e900ea) (w 0xab435b81f880eb 0x195a03dc0850ac2 0xee03d86590076 0x19343b9849f0ed9)))) (q (q (w 0x17c01d407b8012 0x9c1a1802500f6 0x3403980750a2e 0x1bb429b86ee8077) (w 0x9401d863f0dc2 0x1cc03a8c75004e 0x93a01dc009001a 0x2445b83a1010a)) (w 0x1cc03a80270686 0x34246803b001a 0x1cc03a8c750596 0x1dc009001a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12281938034),(1,1277980),(2,14161666199),(3,115),(4,46),(5,7933032308978427805810),(6,13825720472),(7,15705358458),(10,981884779626938415),(11,1058472920388059295),(13,1058472918038970482),(14,8523418197380954710175),(16,129208120131698),(17,14430101663),(18,13825671232),(19,1753174),(20,8671010108835480920086),(21,69517699176804013169967126),(22,119852606423072),(23,1761313),(24,15772475575),(25,69820004526785198222139414),(26,14698340511),(28,119856432005136),(29,129206442180760),(30,15772475607),(32,128655075164214),(33,8255266880),(35,1053909940890443831),(36,113812742332561),(37,66194370901172525810245664),(38,8043483044206198054944),(40,1507511),(41,120410952949874),(43,299615039596880785887604236310),(44,968361337569345600),(45,12148170866),(46,1058472920589451378),(48,100616723734642),(49,999527),(50,10671595553),(51,1053942376550547503),(52,10604216353),(53,119855156936800),(54,10671554593),(55,20771499901212068976974764772699004960),(56,69520835506108010215243807),(57,118211325903000),(59,128650309918753),(60,14630740088),(62,126454441230369),(67,85767745962016),(79,15772000427),(80,274842335832206218827340701718),(81,2089229330965249279790598727008270),(86,1712192),(88,128651048517679),(89,981885335490510962),(90,65288709626221914680901768),(91,128651048255535),(93,14698127515),(94,70726661844853199156281375),(95,119858982142006),(96,15705161850),(98,14698143899),(99,71032472544631137439498354),(100,10671595675),(101,12013887643),(107,8523382168583600185458),(108,7181393999),(112,12282388594),(113,100062940848182),(116,14430101649),(121,100615985496097),(124,12281856078),(133,1040449721691234418),(134,3874253153576967307321),(144,10470162465),(147,292764215503167505),(148,100616455241842),(150,12349530226),(156,113809654857817),(161,30239724167190),(167,101716906573991),(171,12081004712),(173,33248670020594948546748430),(174,824258247879999602),(178,8633630235776529129497),(183,14430052505),(193,134154512949362),(195,119856968876056),(196,1058449278807416946),(198,124257230577778),(200,71032472508575398627041312),(201,118211728736409),(204,571994494771501847447356047391),(205,986406526230118514),(207,129204227383441),(209,15168102514),(212,10738720925),(217,15704932475),(220,1058472919313989746),(224,100616924930162),(225,120960977617055),(232,2495035989338240541392324434133014),(233,1040450275138674824),(236,4058499894839557218318),(237,797197610338533390),(239,100615649935474),(244,15772434605),(247,69521130762146314634141778),(254,12282093682),(256,13356163186),(263,127007553347743),(270,1058466873409642653),(279,542281209871246917803211751438),(283,52780920709149),(289,1058472919515578482),(293,14228750536),(294,30790016974870),(295,30790016876566),(323,12214255649),(324,69520835506141545387188306),(331,119311441690777),(332,704545),(357,999534),(366,15704973435),(388,436896997912944662),(407,119857371529246),(409,124259512541298),(415,995413729242972310),(417,12215058489),(418,8389509211),(427,127008761372879),(438,68726859456559),(442,128653062004760),(447,711631420736790558),(464,119856968982552),(478,120410819158130),(479,120410953375858),(482,14832836817),(491,121510733349021),(492,1103511116020621519),(497,986375740105891990),(501,1058466323385409650),(503,48384350666774),(504,47834259308566),(506,986403230916870298),(529,14228791503),(530,10604183585),(532,4058720595413574082585),(538,129202213765184),(542,2373301921865760393546729519439906),(549,113810125045913),(563,7600761199081552535584),(566,1035947767908458528),(567,67075511279647),(570,115456841883737),(575,8389484647),(580,119860592861262),(582,12215115830),(583,129208120270962),(584,15705358563),(591,4464575984431777832985),(592,544971293066715168),(599,128655075270710),(601,299615947951673170663626432550),(602,3837386685927263756335),(614,14228791441),(621,128108541313192),(625,15503843473),(628,562985691307573277),(629,1824012830304206920),(650,134154512908402),(651,14362542169),(652,3800281511003024515094),(666,1099002567986659442),(674,1017933926604423282),(681,69823804407430751279570966),(682,119857371365409),(683,123617277192009961460531234),(686,1058473471284658290),(687,16443408564),(719,14942425704640249831496),(722,1058466322848104590),(724,4766938221730504733202942062174230),(742,118761685909711),(752,127008090284239),(759,15503999119),(763,126458468614208),(764,127008761258150),(772,396364600662482975),(774,1058472916629209118),(775,71333006696401531641987104),(784,8194341087530390353080058890158111),(793,15052993577442018517068),(807,1058472920455176306),(819,37783470198896840988360736),(821,8188157999),(836,126457662619695),(859,98410049232918),(860,69819930708281506969083926),(861,128658296487983),(910,1017933376915914866),(916,15705260142),(920,8744743097464490475634),(979,3800470679781707800623),(994,544971292731129894),(996,1058466873409683663),(999,15704481912),(1002,13960339658),(1005,1040451924875460722),(1013,968391028141899890),(1025,14630633536),(1049,391843957598109727),(1053,117659958714422),(1055,12214599737),(1076,981897974303539232),(1086,113257147269167),(1089,292764765326147615),(1099,128650310320175),(1114,126458467934310),(1115,8486484158688973414439),(1120,1035927976296177703),(1136,4464503914743111925791),(1140,10604380193),(1141,113261912113209),(1149,1058466322848465038),(1150,927828388952268815),(1173,12282306713),(1175,1022373744959938598),(1179,128653464551454),(1187,113810661957786),(1192,7932924208287813410846),(1200,563003285641371677),(1203,118211594543254),(1221,8486186851289478258712),(1229,128651115110431),(1238,1049465171444301974),(1243,6715263396914772959264),(1252,824246703410585742),(1267,16443408573),(1271,4464404830053214715921),(1272,292764765259030545),(1275,252231818252902422),(1284,963870386419859479),(1292,10671562897),(1298,14497276114),(1323,1058466873409683661),(1333,10738720922),(1339,113810125070489),(1343,391843957598208031),(1384,972895730301067417),(1392,129207784661197),(1393,129207784562893),(1401,119852673531936),(1408,932332544577454225),(1424,113810125045910),(1427,10604478497),(1434,4612231007314720849945),(1477,544988887064903712),(1502,129206509478086),(1515,119857371635742),(1519,10604445729),(1522,13893181599),(1524,119858982248502),(1526,15705260155),(1530,124806650757288),(1543,544988887400505376),(1554,128658296397871),(1561,1035927977906790439),(1567,15436046432),(1568,927828391099752463),(1575,128656685785135),(1579,8043600154838469697559),(1582,119854821285981),(1594,126457662529583),(1597,14630740032),(1600,128652525133840),(1609,981863890114289680),(1616,436884901741330463),(1626,4464580493531110973495),(1628,100066161795102),(1631,1053962166686457949),(1638,4464575989931483717654),(1647,67077591801903),(1648,128653464657950),(1650,119856432111632),(1673,14630740064),(1712,113260301500449),(1745,1058472920723611790),(1770,53332488683552),(1776,8188182575),(1780,128656685875247),(1792,8188125231),(1797,8633630217082751082527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xdd202fc6890011 0x9c16587cf02ca 0x1cc01d8009189e 0xa01dc00d091a) (w 0x25440ef80c909d2 0x407080f10136 0x25840354073800e 0x25c0ef80c90006)) (q (w 0x144c01a80730a2e 0x1c000800901f2 0x3cc01d8025001a 0x2fb2006c03b001a) (w 0x1a1c38982cb0332 0x1c006871b0a1a 0x3a431440258012 0x1c00489f10332))) (q (q (w 0x143405086e8806b 0x1ae04081868077 0x1bbc039c5110689 0x9203ac6e70dbe) (w 0x9600680070c9e 0xddc07c80330dad 0x16a4389407b800e 0x1ec165850d0e36)) (q (w 0xd0c0048025004e 0x3e436b80810e3e 0x190c003800d06ee 0x10d42d240258d0e) (w 0x9428c871880f7 0x1a1c32186d70102 0xddc07c83430012 0xd2012c007001a)))) (q (q (q (w 0x341bb80f90686 0x368a01ac025000e 0x20e003848f0bde 0x2466f80330f9d) (w 0x12bc6f04033800e 0xd450480830066 0xddc07c83430012 0xce0128007001a)) (q (w 0xd6003864f0e51 0x6e402d818b02ad 0x16e18e871d0aba 0x34247808583d2) (w 0xcc01a8729000e 0x2040504033801a 0x193c32986e9006b 0x1434003837701f2))) (q (q (w 0x20c04240818012 0x204504803b091e 0x3e41a180090066 0x1c012800d06ee) (w 0xdfc30689368067 0xce00380090066 0xee006800707d5 0x3e400488b7049d)) (q (w 0x206165800706ee 0xcc1a1803b017e 0x1c006837701f2 0xefc19f87c88077) (w 0x1ac071408380fe 0x3e401d808318ae 0xee003800d06ee 0xec24883330e51))))) (q (q (q (q (w 0x74201dc0070066 0x56c61981f30822 0x1ae53f88331106 0x23ec183851707dd) (w 0x1ac4c54083804e 0x337c04180371066 0x3e401383430012 0x1ae003800d06ee)) (q (w 0x1ac37681910dc1 0x341bb80f9004e 0x22dc4fb406b800e 0x1c1bb80f919be) (w 0x10a437040838012 0x1ac041863f0dbe 0xec50480270066 0x341bb80f90686))) (q (q (w 0x337a035c025000e 0x1ac02080091c16 0x941a1803b004e 0x1c006837701f2) (w 0x1b9c01a86508077 0xd0c004803b0a22 0xddc07c8033004a 0x259a012c007001a)) (q (w 0xdfc1654035877e 0x2f5a01dc0070012 0x1fc504803b006a 0x1a0c34b815f049e) (w 0x241a18033004a 0x1c006837701f2 0x34011802597be 0xc74290855c8067)))) (q (q (q (w 0x131a01ac007041e 0x83c18e89470a42 0x9401a8bed018a 0x18c2020c2cb001a) (w 0x19dc0648b01024e 0x1e5409c889712c2 0x104286871b0ca6 0x24253848d006a)) (q (w 0x1c006837701f2 0x31403d4041804a 0x13c2d2406b800e 0x2fb4007407b818a) (w 0xe8424f8078801f 0xcc013807b116a 0x3402080250012 0x24700878c8107))) (q (q (w 0x1e3c59a8760810b 0x9c004849f0eda 0x214012803300f6 0xce00680410106) (w 0x20c0198e010ca1 0x9424680410012 0x1c006837701f2 0x2f941eb813c8067)) (q (w 0x1400981c30092 0x3140278b210202 0xcc006802517da 0x1401986ba800b) (w 0x9403680090082 0x3600a86da800b 0x872009c9610e8d 0x20fc419401588b6)))))) (q (q (q (q (q (w 0x1c34015871e804b 0x328421e856a8057 0x9c420584a1196a 0x2240a183090f1a) (w 0x27dc08683ee8067 0xcc0af830b096a 0x7bc1d7822f072a 0x2240048c75007e)) (q (w 0x18cc6ea4033804e 0xa2020c5890aae 0x1c389871f0816 0xc1c1214049804e) (w 0xebc1de83f10496 0x2b84004803f045e 0x199a027c007091e 0x101c6ea406d8816))) (q (q (w 0x104310859f09d6 0x11bc184839502b6 0x1acc3a2879b007e 0x154a020c0890f02) (w 0x20e04482710816 0x1d142898041009d 0x1c24780090106 0x28435c40418112)) (q (w 0x124020883f0ee6 0x1c30680090112 0xa2020c03d004e 0x92a014c027000e) (w 0x8400c83bd03a6 0x2e2c1c983990c36 0x10437086ed0db6 0xf402e8ae1004e)))) (q (q (q (w 0x660028007091e 0x23f4620803f0025 0x136c29481f103b2 0x14541e2855f029a) (w 0x65c0658a570006 0x31c20282970176 0x5bc0cd87eb0e62 0x1c1df8093144a)) (q (w 0x4e0048c75000a 0x1d1c475806d0e89 0x17c61f802b0066 0x1bba010c0270112) (w 0x1b6c373883b00de 0x9c01086e30dc2 0x2463a80070026 0x2ec32d40138032))) (q (q (w 0x24c23a819b12c2 0xec0368027077e 0x32e4348869d0d3e 0x1400380130d0e) (w 0x13d406585148027 0x146c1fa83bd07b2 0xd3c3ea83a30846 0x2b2009c0070026)) (q (w 0xbec26d85290c1e 0x71421b818313ce 0x27c280818909ea 0xa0c0ef8bf50382) (w 0x24449581a304ca 0x1c0098031025a 0x15cc0314013800a 0x6638c87210e22))))) (q (q (q (q (w 0x863c6807900c5 0xa2015cc751005 0x4c68980790816 0x11bc4344029804e) (w 0xf401380890052 0x2400680130012 0xd5c02d400d8026 0x1c24781e9001a)) (q (w 0x1fac0c9400d8026 0x12ca014c007000a 0xa427f85290996 0x133445a820d000e) (w 0x144fb807f0fd6 0x9c44f88ce5000e 0x14a2018c009116e 0xa400484ff03b6))) (q (q (w 0x1fac2668031135a 0xfc4fb8ce500fe 0x1c45b848913e2 0x31d40108271000a) (w 0x2463a8de10012 0x1b7c1b686ee8043 0x22d466684888053 0x22402f8d1300f2)) (q (w 0xac0148021004e 0x34009800918ea 0x2ef4183892e8043 0x20403f800b15c6) (w 0x1c002800904e2 0x2fa445a80790b36 0x1e32014c009116e 0xae004851100ae)))) (q (q (q (w 0x1fc005831b1779 0x1c00282cb0056 0x2400c802900ea 0x2e010800d0026) (w 0x22dc03c88e117d1 0x18c23640218012 0x2c01380190042 0xea005c013001a)) (q (w 0x2e009800b17ae 0x6345fa809f0165 0x1402882850506 0x2e00580070026) (w 0x17e400f80110169 0x2ec00a85450496 0x23a45938107000a 0x2c017805d091e))) (q (q (w 0x21f41a2400d800e 0x24006855509c6 0x46005806911d2 0x4e00580710531) (w 0xe3c13580370145 0xe9c30483071066 0x57c212840b0026 0x1a94389801100fa)) (q (w 0xa1c47480550012 0x1c72008c00b0532 0x3400d8007091e 0x1c593802f033e) (w 0x1692006c00b11d2 0x23a459380bb008a 0x230401240138016 0x24008811b001a))))))) (q (q (q (q (q (w 0x360058299050e 0x153c1d784870a69 0x242b582890f4e 0x35843e28211000e) (w 0x1a5c0af86870026 0x2414380070c1a 0xa64212840b1972 0xcbc00686910016)) (q (w 0x1c004800d06fe 0x460488004801b 0x4a412f815d029d 0x384030809f0022) (w 0x2c9c0068005000e 0x1c085400b8016 0x2f4013400d800a 0x4e02387ce8023))) (q (q (w 0x844006802714fe 0x2c6f4400d8366 0x56005800d0012 0x542f080d7052d) (w 0x2200ac005000e 0x540084019816e 0x360058009001a 0x3437484af0cd5)) (q (w 0x302006c00b0012 0x56005800d17da 0x375462e89ef1925 0x10140748af30162) (w 0x2fb400480150bc2 0x24008800b001a 0x19c005800d17da 0x2c004800d17da)))) (q (q (q (w 0x1c842b88018801b 0x4c35b40118e36 0x4466f80890366 0x1b9a008c009184a) (w 0x4437486ef08fe 0x12440038333004e 0x3a008c00d0016 0x36008800d0016)) (q (w 0x340058ce10075 0x2c16e8de0801b 0x1c00680f90a26 0x2c4cd400d8012) (w 0x2403b8de1001a 0x1dc49b800d0016 0x2e006800b0012 0x112a006c0430e35))) (q (q (w 0xf400b400f818a 0x1f6a008c00b006a 0x560028007011e 0x3fc09989ef1901) (w 0x4c062824d00fe 0x12bc5f6800d0f9e 0x2400881b30422 0x12006c00b000a)) (q (w 0x4bc0d440139432 0x6600e8356802f 0x10142e680d90e19 0x1c4c00a80590e22) (w 0x2c008871b015a 0x31402583e2802b 0x9c01680870816 0x14389871f002a))))) (q (q (q (q (w 0x6406040158016 0x14003808f0fd6 0xc23382368033 0x2400989b7002e) (w 0x12001c027000a 0x32fc607400f801e 0xb2c28688970f26 0x640138003001e)) (q (w 0x240068011002a 0x286409040038016 0x1400181070352 0x4c00540038016) (w 0x4653b8004801b 0xb2c009c9ef00f1 0x14c24685f70072 0x2c003800918ea))) (q (q (w 0x30fa00ac003001a 0x2463a82cb08ce 0x340018015004e 0x140628a6b025e) (w 0x4c67240158016 0x5424682cb18f6 0x2463a800d0016 0x1cc38840138006)) (q (w 0x2438c806b0e42 0x56001800b0026 0x1e468980110099 0x4c011807b004e) (w 0x18ba008c2cb0016 0x1444373878d13de 0xc00480150022 0x3c3944011801a)))) (q (q (w 0x240098011184a 0x482001c0030016 0x2c006800300ca 0x1d9c03687488007) (w 0x17dc1a282cb0eb6 0x4840558ad10002 0x80450c81771392 0x314064826503fa)) (q (w 0x77c12f83770a26 0x38404680f90252 0x1c004800b0006 0xa) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h67 h95 h120 h126 h128 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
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
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1211,(R (R Z2221 u111 111) u123 123),Z3825⟩,⟨Z518,Z1413,(R (R Z2458 u64 64) u176 176),Z3963⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1740 98),(R u120 Z2783 120),Z4059⟩,⟨(R u18 Z983 18),(R Z1979 u167 167),(R u63 Z3140 63),(R Z4149 u124 124)⟩⟩,⟨⟨Z186,Z1265,(R (R Z2270 u112 112) u124 124),Z3904⟩,⟨(R Z588 u140 140),Z1481,(R u98 (R u82 Z2583 82) 98),Z3983⟩,⟨Z791,(R Z1793 u97 97),(R u128 (R u120 Z2902 120) 128),(R (R Z4078 u96 96) u126 126)⟩,⟨Z1053,Z2041,(R u63 Z3244 63),Z1053⟩⟩,⟨⟨(R u67 Z331 67),(R u82 Z1328 82),Z2329,Z3924⟩,⟨Z631,Z1515,(R (R Z2641 u119 119) u123 123),Z4023⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,Z2947,Z4109⟩,⟨(R u82 Z1108 82),(R (R Z2112 u73 73) u97 97),Z3495,(R u82 Z1108 82)⟩⟩,⟨⟨Z400,(R (R Z1392 u95 95) u123 123),(R (R Z2379 u112 112) u126 126),Z3944⟩,⟨Z701,Z1618,Z2703,(R Z4041 u112 112)⟩,⟨(R Z940 u3 3),(R u34 Z1918 34),Z3085,Z4127⟩,⟨Z1158,(R u98 Z2158 98),Z3639,Z1158⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u120 Z1218 120),Z2228,Z3854⟩,⟨Z531,(R (R Z1443 u96 96) u124 124),Z2499,Z3967⟩,⟨Z778,Z1751,(R u63 Z2817 63),(R Z4064 u126 126)⟩,⟨(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),Z3187,Z4153⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1285 u73 73) u81 81),Z2282,(R Z3909 u112 112)⟩,⟨Z609,(R (R Z1497 u95 95) u125 125),Z2595,Z3995⟩,⟨Z795,(R u34 Z1810 34),(R u120 (R Z2908 u119 119) 120),(R Z4085 u112 112)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u120 Z2053 120),Z3317,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z335,Z1341,Z2333,Z3929⟩,⟨Z647,(R (R Z1552 u96 96) u126 126),(R (R Z2646 u119 119) u123 123),Z4027⟩,⟨(R u18 (R Z900 u2 2) 18),Z1880,(R (R Z2961 u123 123) u125 125),Z4114⟩,⟨(R u82 Z1119 82),Z2117,Z3521,(R u82 Z1119 82)⟩⟩,⟨⟨Z405,Z1397,(R u63 Z2390 63),Z3949⟩,⟨Z719,(R (R Z1630 u64 64) u160 160),Z2732,Z4045⟩,⟨Z950,(R u98 Z1936 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4132 u126 126)⟩,⟨(R Z1178 u119 119),Z2170,Z3697,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1235,Z2233,Z3895⟩,⟨(R u67 Z546 67),Z1454,(R (R Z2537 u81 81) u97 97),(R Z3972 u112 112)⟩,⟨Z782,(R u67 Z1779 67),(R u63 Z2824 63),(R Z4069 u96 96)⟩,⟨(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),(R (R Z3198 u64 64) u190 190),Z4159⟩⟩,⟨⟨Z288,(R u18 Z1297 18),(R Z2300 u173 173),Z3913⟩,⟨Z614,Z1502,Z2613,Z4011⟩,⟨Z805,(R u34 Z1815 34),Z2922,(R Z4099 u124 124)⟩,⟨(R u18 Z1082 18),Z2067,Z3328,(R u18 Z1082 18)⟩⟩,⟨⟨(R u67 Z345 67),(R (R Z1367 u59 59) u155 155),Z2343,Z3934⟩,⟨(R (R Z665 u69 69) u73 73),(R u63 Z1563 63),(R Z2670 u56 56),(R Z4032 u124 124)⟩,⟨(R u82 Z910 82),(R (R Z1900 u69 69) u97 97),Z2966,Z4118⟩,⟨Z1129,(R u34 Z2134 34),Z3553,Z1129⟩⟩,⟨⟨(R u1 Z423 1),Z1401,(R u63 Z2398 63),Z3953⟩,⟨Z724,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),(R Z4050 u96 96)⟩,⟨(R u67 Z960 67),(R u98 Z1943 98),(R u63 Z3126 63),(R Z4138 u112 112)⟩,⟨Z1182,(R (R Z2196 u59 59) u171 171),Z3774,Z1182⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z1247,Z2241,Z3900⟩,⟨(R u67 Z556 67),(R Z1471 u157 157),(R u34 (R u18 Z2557 18) 34),Z3976⟩,⟨Z786,Z1789,(R u120 Z2898 120),(R Z4073 u96 96)⟩,⟨Z1032,Z2020,(R (R Z3203 u64 64) u190 190),(R Z4166 u126 126)⟩⟩,⟨⟨Z308,(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3918⟩,⟨Z618,Z1509,Z2623,Z4018⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1836 98),(R (R Z2934 u59 59) u185 185),(R Z4105 u112 112)⟩,⟨(R u18 Z1093 18),Z2091,Z3488,(R u18 Z1093 18)⟩⟩,⟨⟨(R Z378 u136 136),Z1381,Z2362,(R Z3939 u126 126)⟩,⟨Z671,(R u63 Z1571 63),(R u120 Z2692 120),Z4036⟩,⟨Z917,(R u34 Z1906 34),Z2989,(R Z4123 u126 126)⟩,⟨(R Z1153 u151 151),(R u98 Z2151 98),Z3632,(R Z1153 u151 151)⟩⟩,⟨⟨Z498,Z1406,Z2446,Z3958⟩,⟨Z755,(R u98 Z1735 98),Z2753,Z4055⟩,⟨Z970,Z1961,(R u63 Z3136 63),Z4142⟩,⟨Z1196,(R (R Z2217 u111 111) u123 123),Z3813,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u120 Z1212 120),(R (R Z2222 u111 111) u123 123),Z3847⟩,⟨Z519,Z1423,(R (R Z2459 u64 64) u176 176),Z3964⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1742 98),Z2789,Z4060⟩,⟨(R u18 Z984 18),(R Z1982 u167 167),Z3149,(R Z4150 u124 124)⟩⟩,⟨⟨(R Z193 u66 66),Z1268,(R (R Z2274 u112 112) u124 124),Z3906⟩,⟨(R Z590 u140 140),Z1490,(R u98 (R u82 Z2586 82) 98),Z3985⟩,⟨Z792,Z1799,(R u128 (R u120 Z2903 120) 128),Z4079⟩,⟨Z1058,(R u120 Z2043 120),(R u63 Z3245 63),Z1058⟩⟩,⟨⟨(R u67 Z332 67),(R u82 Z1329 82),Z2330,(R Z3925 u96 96)⟩,⟨Z632,Z1516,(R (R Z2642 u119 119) u123 123),Z4024⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,Z2958,Z4111⟩,⟨(R u82 Z1109 82),(R (R Z2114 u73 73) u97 97),Z3496,(R u82 Z1109 82)⟩⟩,⟨⟨Z401,(R (R Z1393 u95 95) u123 123),(R (R Z2381 u112 112) u126 126),Z3945⟩,⟨Z704,Z1623,Z2706,Z4042⟩,⟨(R Z941 u3 3),(R u34 Z1922 34),Z3087,Z4128⟩,⟨Z1161,(R u98 Z2160 98),Z3641,Z1161⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u120 Z1224 120),Z2229,Z3865⟩,⟨(R u67 Z543 67),(R (R Z1445 u96 96) u124 124),Z2511,Z3969⟩,⟨Z779,Z1763,(R u63 Z2820 63),(R Z4065 u96 96)⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),Z3194,Z4155⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1286 u73 73) u81 81),Z2283,Z3910⟩,⟨Z610,(R (R Z1499 u95 95) u125 125),Z2597,Z3997⟩,⟨Z796,(R u34 Z1811 34),Z2912,Z4091⟩,⟨(R (R Z1074 u69 69) u81 81),(R u120 Z2056 120),Z3318,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z336,(R (R Z1363 u59 59) u155 155),Z2339,Z3930⟩,⟨Z648,(R u63 Z1557 63),Z2647,Z4028⟩,⟨(R u82 Z906 82),Z1881,(R Z2963 u125 125),(R Z4115 u112 112)⟩,⟨(R u82 Z1120 82),(R u34 Z2128 34),Z3525,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z414 1),Z1398,(R u63 Z2392 63),Z3950⟩,⟨Z720,(R (R Z1631 u64 64) u160 160),Z2733,Z4047⟩,⟨(R u67 Z951 67),(R u98 Z1937 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4134 u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2191 u59 59) u171 171),Z3704,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1236,Z2235,Z3896⟩,⟨(R u67 Z547 67),Z1456,(R (R Z2538 u81 81) u97 97),Z3973⟩,⟨Z783,Z1780,(R u63 Z2826 63),(R (R Z4070 u96 96) u112 112)⟩,⟨(R u82 Z1011 82),Z2011,(R (R Z3199 u64 64) u190 190),(R Z4160 u124 124)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1302 18),(R Z2302 u173 173),Z3915⟩,⟨Z615,Z1503,(R (R Z2616 u59 59) u179 179),(R Z4013 u124 124)⟩,⟨Z808,(R u98 Z1826 98),Z2931,(R Z4101 u126 126)⟩,⟨(R u18 Z1087 18),Z2076,Z3412,(R u18 Z1087 18)⟩⟩,⟨⟨Z346,Z1369,Z2344,Z3935⟩,⟨(R (R Z666 u69 69) u73 73),(R u63 Z1566 63),(R Z2673 u56 56),(R Z4033 u126 126)⟩,⟨(R u82 Z912 82),(R (R Z1901 u69 69) u97 97),Z2969,Z4119⟩,⟨Z1133,(R u34 Z2137 34),Z3559,Z1133⟩⟩,⟨⟨(R u1 Z426 1),Z1402,(R u63 Z2399 63),Z3954⟩,⟨Z736,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z4051⟩,⟨Z961,(R u98 Z1948 98),(R u63 Z3127 63),(R (R Z4139 u112 112) u124 124)⟩,⟨Z1184,Z2198,Z3794,Z1184⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z1248,Z2242,Z3901⟩,⟨Z557,(R Z1473 u157 157),(R u34 (R u18 Z2560 18) 34),Z3978⟩,⟨Z787,(R u67 Z1790 67),(R u128 (R u120 Z2899 120) 128),(R Z4074 u96 96)⟩,⟨Z1038,Z2026,(R u63 Z3238 63),(R (R Z4167 u124 124) u126 126)⟩⟩,⟨⟨Z309,(R u82 Z1322 82),(R (R Z2325 u111 111) u125 125),Z3919⟩,⟨Z621,Z1510,Z2624,(R Z4019 u96 96)⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1837 98),(R (R Z2935 u59 59) u185 185),Z4106⟩,⟨(R u18 Z1094 18),Z2093,Z3489,(R u18 Z1094 18)⟩⟩,⟨⟨Z395,(R Z1388 u95 95),Z2364,Z3940⟩,⟨(R Z694 u142 142),(R u63 Z1572 63),(R Z2697 u124 124),Z4038⟩,⟨Z922,(R u34 Z1910 34),Z2990,(R Z4124 u112 112)⟩,⟨(R Z1154 u151 151),(R u98 Z2152 98),Z3633,(R Z1154 u151 151)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1407,Z2448,(R Z3959 u124 124)⟩,⟨Z761,(R u98 Z1736 98),Z2762,(R Z4056 u112 112)⟩,⟨(R u18 Z971 18),Z1964,(R u63 Z3137 63),Z4144⟩,⟨Z1199,(R Z2218 u111 111),Z3816,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1214,Z2223,Z3848⟩,⟨Z522,Z1428,(R (R Z2460 u64 64) u176 176),Z3965⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u120 Z2795 120),Z4062⟩,⟨(R u18 Z985 18),(R Z1983 u167 167),Z3183,(R Z4151 u126 126)⟩⟩,⟨⟨(R u1 Z200 1),Z1274,(R (R Z2275 u112 112) u124 124),Z3907⟩,⟨Z598,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),(R Z3987 u96 96)⟩,⟨Z793,(R u34 Z1800 34),(R u120 Z2904 120),Z4081⟩,⟨Z1064,Z2044,(R u63 Z3246 63),Z1064⟩⟩,⟨⟨(R u67 Z333 67),(R u82 Z1332 82),Z2331,Z3926⟩,⟨Z633,Z1532,(R Z2643 u119 119),(R Z4025 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,(R (R Z2959 u123 123) u125 125),(R Z4112 u124 124)⟩,⟨(R u82 Z1113 82),(R (R Z2115 u73 73) u97 97),Z3498,(R u82 Z1113 82)⟩⟩,⟨⟨Z402,Z1394,(R u63 Z2385 63),(R Z3946 u96 96)⟩,⟨Z705,(R (R Z1628 u64 64) u160 160),(R Z2721 u181 181),Z4043⟩,⟨Z948,(R u34 Z1923 34),Z3091,Z4130⟩,⟨(R Z1176 u95 95),(R u98 Z2163 98),Z3661,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u120 Z1227 120),Z2230,Z3866⟩,⟨Z544,(R (R Z1446 u96 96) u124 124),Z2513,Z3970⟩,⟨Z780,Z1777,(R u63 Z2821 63),(R Z4067 u96 96)⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),Z3195,(R Z4156 u124 124)⟩⟩,⟨⟨Z262,Z1288,(R Z2297 u173 173),Z3911⟩,⟨Z612,Z1500,Z2601,(R Z3999 u112 112)⟩,⟨Z797,(R u34 Z1813 34),Z2918,Z4093⟩,⟨(R u18 Z1077 18),(R Z2059 u112 112),Z3324,(R u18 Z1077 18)⟩⟩,⟨⟨(R u67 Z343 67),(R (R Z1364 u59 59) u155 155),Z2341,(R Z3931 u112 112)⟩,⟨Z654,(R u63 Z1560 63),Z2655,Z4029⟩,⟨(R u82 Z907 82),Z1886,(R (R Z2964 u123 123) u125 125),Z4116⟩,⟨(R u82 Z1121 82),(R u34 Z2131 34),Z3546,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1399,(R u63 Z2394 63),Z3951⟩,⟨Z722,(R (R Z1632 u64 64) u160 160),Z2736,(R Z4048 u124 124)⟩,⟨Z952,(R u98 Z1938 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4135 u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2193 u59 59) u171 171),Z3756,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1239,Z2236,Z3897⟩,⟨Z548,(R Z1469 u157 157),(R (R Z2539 u81 81) u97 97),Z3974⟩,⟨Z784,(R u67 Z1781 67),(R Z2829 u56 56),(R Z4071 u96 96)⟩,⟨Z1021,Z2013,(R (R Z3200 u64 64) u190 190),(R Z4161 u126 126)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u18 Z1306 18),Z2307,(R Z3916 u124 124)⟩,⟨Z616,Z1504,(R (R Z2619 u59 59) u179 179),(R Z4015 u126 126)⟩,⟨Z814,(R u98 Z1827 98),Z2932,Z4103⟩,⟨(R u18 Z1088 18),Z2086,Z3417,(R u18 Z1088 18)⟩⟩,⟨⟨Z353,Z1370,Z2345,Z3937⟩,⟨(R (R Z669 u69 69) u73 73),(R u63 Z1568 63),(R u120 Z2679 120),Z4034⟩,⟨(R u82 Z914 82),(R (R Z1903 u69 69) u97 97),Z2977,Z4121⟩,⟨Z1136,(R u98 Z2145 98),Z3560,Z1136⟩⟩,⟨⟨(R Z484 u2 2),Z1403,(R u63 Z2401 63),Z3955⟩,⟨Z751,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z4053⟩,⟨(R u67 Z962 67),(R u98 Z1950 98),(R u63 Z3128 63),(R (R Z4140 u112 112) u126 126)⟩,⟨Z1187,Z2200,Z3799,Z1187⟩⟩⟩,⟨⟨⟨Z184,Z1260,Z2253,Z3902⟩,⟨(R u67 Z558 67),Z1478,(R u34 (R u18 Z2561 18) 34),(R Z3979 u124 124)⟩,⟨Z789,(R u67 Z1791 67),(R u128 (R u120 Z2900 120) 128),(R Z4076 u96 96)⟩,⟨Z1046,Z2029,(R u63 Z3239 63),Z1046⟩⟩,⟨⟨Z310,(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3922⟩,⟨Z628,Z1512,Z2630,Z4020⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1839 98),(R (R Z2938 u59 59) u185 185),Z4107⟩,⟨(R u82 Z1103 82),Z2096,Z3491,(R u82 Z1103 82)⟩⟩,⟨⟨Z396,(R (R Z1389 u95 95) u123 123),(R (R Z2376 u112 112) u126 126),Z3941⟩,⟨(R Z695 u142 142),(R u63 Z1573 63),Z2700,Z4039⟩,⟨Z926,(R u34 Z1916 34),Z3001,Z4125⟩,⟨(R Z1155 u151 151),(R u98 Z2154 98),Z3635,(R Z1155 u151 151)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1411,Z2453,(R Z3960 u126 126)⟩,⟨(R Z771 u95 95),(R u98 Z1737 98),(R Z2776 u56 56),Z4057⟩,⟨(R u18 Z972 18),Z1970,(R u63 Z3138 63),Z4147⟩,⟨(R Z1205 u56 56),(R (R Z2219 u111 111) u123 123),Z3820,(R Z1205 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R u120 Z1215 120),Z2224,Z3849⟩,⟨Z524,(R (R Z1442 u96 96) u124 124),Z2488,(R Z3966 u96 96)⟩,⟨Z777,Z1746,(R Z2804 u126 126),(R Z4063 u124 124)⟩,⟨(R u82 Z997 82),(R Z1984 u167 167),Z3184,(R Z4152 u126 126)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1282 u73 73) u81 81),Z2276,Z3908⟩,⟨Z608,(R (R Z1496 u95 95) u125 125),Z2594,Z3993⟩,⟨Z794,(R u34 Z1801 34),(R u128 (R u120 Z2905 120) 128),Z4083⟩,⟨(R (R Z1070 u69 69) u81 81),(R u120 Z2047 120),(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z334,Z1337,Z2332,Z3928⟩,⟨Z634,Z1534,(R (R Z2645 u119 119) u123 123),Z4026⟩,⟨(R u18 Z891 18),Z1877,(R (R Z2960 u123 123) u125 125),(R Z4113 u126 126)⟩,⟨(R u82 Z1115 82),(R (R Z2116 u73 73) u97 97),Z3500,(R u82 Z1115 82)⟩⟩,⟨⟨Z404,Z1395,(R u63 Z2388 63),Z3947⟩,⟨Z713,(R (R Z1629 u64 64) u160 160),(R Z2726 u181 181),Z4044⟩,⟨(R u67 Z949 67),(R u98 Z1932 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4131 u124 124)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2166,Z3670,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z1229 u96 96),Z2231,Z3868⟩,⟨Z545,Z1447,Z2525,Z3971⟩,⟨Z781,Z1778,(R u63 Z2823 63),(R Z4068 u96 96)⟩,⟨(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),Z3196,(R Z4157 u126 126)⟩⟩,⟨⟨Z287,(R u18 Z1293 18),(R Z2299 u173 173),Z3912⟩,⟨Z613,Z1501,Z2604,Z4005⟩,⟨Z804,(R u34 Z1814 34),Z2919,Z4097⟩,⟨(R u18 Z1081 18),Z2064,Z3325,(R u18 Z1081 18)⟩⟩,⟨⟨(R u67 Z344 67),(R (R Z1366 u59 59) u155 155),Z2342,Z3933⟩,⟨Z660,(R u63 Z1562 63),Z2656,Z4031⟩,⟨(R u82 Z909 82),Z1892,Z2965,Z4117⟩,⟨Z1126,(R u34 Z2132 34),Z3547,Z1126⟩⟩,⟨⟨(R u1 Z421 1),Z1400,(R u63 Z2396 63),(R Z3952 u112 112)⟩,⟨Z723,(R u34 (R u1 Z1663 1) 34),Z2745,(R Z4049 u126 126)⟩,⟨(R u67 Z953 67),(R u98 Z1942 98),(R u63 Z3125 63),(R Z4136 u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2195 u59 59) u171 171),Z3765,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1242,Z2240,Z3898⟩,⟨(R u67 Z555 67),(R Z1470 u157 157),(R u34 (R u18 Z2551 18) 34),Z3975⟩,⟨Z785,(R u67 Z1782 67),(R u128 (R u120 Z2896 120) 128),(R Z4072 u96 96)⟩,⟨Z1023,Z2016,(R (R Z3201 u64 64) u190 190),(R Z4165 u124 124)⟩⟩,⟨⟨Z300,(R u82 Z1316 82),Z2320,(R Z3917 u126 126)⟩,⟨Z617,Z1507,(R (R Z2620 u59 59) u179 179),Z4017⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1828 98),(R (R Z2933 u59 59) u185 185),Z4104⟩,⟨(R u18 Z1089 18),Z2089,Z3418,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z377 u136 136),Z1375,Z2349,(R Z3938 u124 124)⟩,⟨(R (R Z670 u69 69) u73 73),(R u63 Z1569 63),(R u120 Z2680 120),(R Z4035 u96 96)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1905,Z2978,(R Z4122 u124 124)⟩,⟨(R Z1151 u151 151),(R u98 Z2148 98),Z3613,(R Z1151 u151 151)⟩⟩,⟨⟨Z497,Z1404,(R u63 Z2402 63),Z3956⟩,⟨Z752,(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z4054⟩,⟨(R u67 Z963 67),Z1958,(R u63 Z3135 63),Z4141⟩,⟨Z1190,Z2211,Z3800,Z1190⟩⟩⟩,⟨⟨⟨Z185,Z1262,Z2258,(R Z3903 u96 96)⟩,⟨Z565,Z1479,(R u98 (R u82 Z2577 82) 98),(R Z3980 u126 126)⟩,⟨Z790,(R u67 Z1792 67),(R u120 Z2901 120),(R (R Z4077 u96 96) u124 124)⟩,⟨Z1051,(R u120 Z2040 120),(R u63 Z3240 63),Z1051⟩⟩,⟨⟨Z320,(R u82 Z1325 82),(R (R Z2328 u111 111) u125 125),Z3923⟩,⟨Z630,Z1513,Z2636,Z4022⟩,⟨(R u18 (R u1 Z833 1) 18),Z1850,Z2946,Z4108⟩,⟨(R u82 Z1107 82),Z2102,Z3493,(R u82 Z1107 82)⟩⟩,⟨⟨Z399,(R (R Z1390 u95 95) u123 123),(R (R Z2378 u112 112) u126 126),Z3943⟩,⟨Z700,Z1617,Z2701,Z4040⟩,⟨Z935,(R u34 Z1917 34),(R (R Z3017 u124 124) u126 126),Z4126⟩,⟨Z1156,(R u98 Z2157 98),Z3637,Z1156⟩⟩,⟨⟨Z512,Z1412,(R (R Z2456 u64 64) u176 176),Z3961⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1739 98),(R u120 Z2782 120),Z4058⟩,⟨(R u18 Z981 18),Z1976,(R u63 Z3139 63),Z4148⟩,⟨(R Z1208 u56 56),(R Z2220 u123 123),Z3823,(R Z1208 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
