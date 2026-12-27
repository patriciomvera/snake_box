import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (node (lf 56628003282983) (lf 16107044965) (lf 56628003282983) (lf 56628003282983)) (lf 1859779) (lf 123709890961617)) (node (node (lf 95117487743115) (lf 102264782405656) (lf 95117487743115) (lf 95117487743115)) (lf 12685025453) (lf 5436448781) (lf 130307900154029)) (node (node (lf 47830836387863) (lf 14631067738) (lf 47830836387863) (lf 47830836387863)) (lf 133603213615283) (lf 1728595) (lf 942183)) (node (node (lf 12684861581) (lf 13825065027) (lf 12684861581) (lf 12684861581)) (lf 1414163272303001626) (lf 122610245066955) (lf 3440927))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (node (lf 3825606697) (lf 138554169589866) (lf 3825606697) (lf 3825606697)) (lf 56630687948871) (lf 1941733)) (node (node (lf 113809185431687) (lf 86871887822876) (lf 113809185431687) (lf 113809185431687)) (lf 131403384971431) (lf 1504246261309063238) (lf 1974385)) (node (node (lf 10268893321) (lf 16912769148) (lf 10268893321) (lf 10268893321)) (lf 12416622771) (lf 5973385237) (lf 136905574121656)) (node (node (lf 122606218043535) (lf 16241279043) (lf 122606218043535) (lf 122606218043535)) (lf 68723839311931) (lf 68725718605853) (lf 3457327))) (node (node (node (lf 92918464454791) (lf 3375485) (lf 92918464454791) (lf 92918464454791)) (lf 32438747488267) (lf 14564270279) (lf 1080992018976014504)) (node (node (lf 10035389073414974177288) (lf 138548935098396) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 62126769446953) (lf 1712209) (lf 1085497268139327664)) (node (node (lf 50029859659787) (lf 15369420854) (lf 50029859659787) (lf 50029859659787)) (lf 100617260679318) (lf 12617969311018801217558) (lf 139104060407996)) (node (node (lf 15101075613) (lf 138552290541646) (lf 15101075613) (lf 15101075613)) (lf 139100906021037) (lf 139103053766813) (lf 3473729))) (node (node (node (lf 9597722763) (lf 9664380944) (lf 9597722763) (lf 9597722763)) (lf 8633859947400709554314) (lf 129206509478091) (lf 129207851638955)) (node (node (lf 10403111059) (lf 131951999451166) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 132505178595529) (lf 112434528969722038816768052)) (node (node (lf 6862900449933387776138) (lf 131953878499386) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 101717107875993) (lf 136904298930377) (lf 3326217)) (node (node (lf 1400995) (lf 131956025983066) (lf 1400995) (lf 1400995)) (lf 1441187618913452080) (lf 14967070879) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 16643981413) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1679555) (lf 1013431976714764496)) (node (node (lf 25839664226315) (lf 113259898847256) (lf 25839664226315) (lf 25839664226315)) (lf 15906218125) (lf 14832738507) (lf 139104127393965)) (node (node (lf 100615582834835) (lf 1876131) (lf 100615582834835) (lf 100615582834835)) (lf 133603213598867) (lf 102158438002440724053245970) (lf 843831)) (node (node (lf 1302559) (lf 14630469699) (lf 1302559) (lf 1302559)) (lf 103916399648923) (lf 999920078253867210) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 12416524455) (lf 136355683172466) (lf 12416524455) (lf 12416524455)) (lf 98531217821732469624815622) (lf 7047274535)) (node (node (lf 113811198697611) (lf 105563585773596) (lf 113811198697611) (lf 113811198697611)) (lf 1071953480082833550) (lf 122609573945547) (lf 1657386792527724592)) (node (node (lf 12416393353) (lf 11677646894) (lf 12416393353) (lf 12416393353)) (lf 12685090997) (lf 14832804051) (lf 2072701)) (node (node (lf 12953313437) (lf 16912449603) (lf 12953313437) (lf 12953313437)) (lf 68723839311925) (lf 53332555702301) (lf 3162419))) (node (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 15638143177) (lf 1630362445917470794)) (node (node (lf 14026940557) (lf 100066161770526) (lf 14026940557) (lf 14026940557)) (lf 106114751783085) (lf 62128917192783) (lf 7718199347)) (node (node (lf 102815008792731) (lf 136351656640566) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 66526963769431) (lf 1949918)) (node (node (lf 15101075601) (lf 1876054) (lf 15101075601) (lf 15101075601)) (lf 106115557073053) (lf 139103322218653) (lf 3178821))) (node (node (node (lf 10403045515) (lf 15369109520) (lf 10403045515) (lf 10403045515)) (lf 3288703019) (lf 120410416439435) (lf 1062978719843958954)) (node (node (lf 14161240211) (lf 11678277678) (lf 14161240211) (lf 14161240211)) (lf 7084346957107568115856) (lf 132505178595473) (lf 139104664576213)) (node (node (lf 8043618171440365453450) (lf 13087801408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 136902151184565) (lf 1794139) (lf 3293453)) (node (node (lf 10773348927599370633250) (lf 15033213024) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 106115557171377) (lf 53332555800657) (lf 3162451)))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 15704342630) (lf 100617059360903) (lf 100617059360903)) (lf 1876169) (lf 1053967672365564066)) (node (node (lf 43433863553039) (lf 10201374744) (lf 43433863553039) (lf 43433863553039)) (lf 11142049619144025096206) (lf 15906513101) (lf 9298240007367613317292)) (node (node (lf 100615985488007) (lf 15704809578) (lf 100615985488007) (lf 100615985488007)) (lf 1482805) (lf 981901281160872082) (lf 8121131097)) (node (node (lf 157232243326990) (lf 1597541) (lf 157232243326990) (lf 157232243326990)) (lf 103366643826858) (lf 990912328639266970) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3309941) (lf 13355835527) (lf 13355835527)) (lf 15637815465) (lf 1646665) (lf 66528037642343)) (node (node (lf 113811198828687) (lf 119857237147676) (lf 113811198828687) (lf 113811198828687)) (lf 26941189365777) (lf 122609439694991) (lf 132507192074417)) (node (node (lf 17044376608787) (lf 136351119769646) (lf 17044376608787) (lf 17044376608787)) (lf 1499191) (lf 16443449557) (lf 1711436585126035516)) (node (node (lf 12953313425) (lf 123159127523406) (lf 12953313425) (lf 12953313425)) (lf 95509714816837451367415836) (lf 123709890978005) (lf 3391803))) (node (node (node (lf 1006739467) (lf 86871082516496) (lf 1006739467) (lf 1006739467)) (lf 129205167038635) (lf 1663051) (lf 131407546245347)) (node (node (lf 1543675923) (lf 113260301500446) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 53331750395921) (lf 133605898215603)) (node (node (lf 120407060603019) (lf 113262180548666) (lf 120407060603019) (lf 120407060603019)) (lf 66524816023577) (lf 66526963769429) (lf 3293443)) (node (node (lf 1008911880251736208) (lf 16241279062) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 139100905906333) (lf 9298167940976811344028) (lf 3293509))) (node (node (node (lf 13624369291) (lf 133050571571216) (lf 13624369291) (lf 13624369291)) (lf 3288702989) (lf 8634004080183119200394) (lf 68726792478765)) (node (node (lf 15944596496403) (lf 12886237248) (lf 15944596496403) (lf 15944596496403)) (lf 1466419) (lf 132505178546321) (lf 9298276040563618513076)) (node (node (lf 51131384569883) (lf 123158187999296) (lf 51131384569883) (lf 51131384569883)) (lf 136902151184537) (lf 1558296054712582170) (lf 3522841)) (node (node (lf 1417385) (lf 131956428636256) (lf 1417385) (lf 1417385)) (lf 1597507) (lf 193520556802128) (lf 3211609)))) (node (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 16912449638) (lf 3288670247) (lf 3288670247)) (lf 1026937276964864194) (lf 893029)) (node (node (lf 43432789794823) (lf 131951596797976) (lf 43432789794823) (lf 43432789794823)) (lf 1360112928808026126) (lf 15906480269) (lf 16040943823)) (node (node (lf 48929945346057) (lf 16241680498) (lf 48929945346057) (lf 48929945346057)) (lf 7852171315) (lf 5973385299) (lf 136905641238713)) (node (node (lf 10671546511) (lf 15704342595) (lf 10671546511) (lf 10671546511)) (lf 1548349) (lf 68725987057755) (lf 3326247))) (node (node (node (lf 1122313) (lf 3342711) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 7047094345) (lf 136905372803241)) (node (node (lf 7600842271574581174410) (lf 128653330300956) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 62126769446959) (lf 8781587041621250719886) (lf 1085498367919587536)) (node (node (lf 50029725442067) (lf 113261912113206) (lf 50029725442067) (lf 50029725442067)) (lf 100617327796375) (lf 5973401671) (lf 139104127525053)) (node (node (lf 12953297049) (lf 128656685744206) (lf 12953297049) (lf 12953297049)) (lf 139101174472891) (lf 139103053766869) (lf 3277117))) (node (node (node (lf 5033287691) (lf 102264245534736) (lf 5033287691) (lf 5033287691)) (lf 129204361715851) (lf 99739700883462732043010058) (lf 130307900334251)) (node (node (lf 3422740499) (lf 10604027934) (lf 3422740499) (lf 3422740499)) (lf 132503030849681) (lf 123709085573325) (lf 1099011914909499570)) (node (node (lf 120407194820747) (lf 12483076154) (lf 120407194820747) (lf 120407194820747)) (lf 136901614297269) (lf 66526963769369) (lf 3482023)) (node (node (lf 352291) (lf 14630559834) (lf 352291) (lf 352291)) (lf 9298023808194401632412) (lf 15101321435) (lf 3162443))) (node (node (node (lf 15944059559947) (lf 86871619387416) (lf 15944059559947) (lf 15944059559947)) (lf 11879686315) (lf 7315497035) (lf 132507057873101)) (node (node (lf 954862087519248530) (lf 13825761358) (lf 954862087519248530) (lf 954862087519248530)) (lf 92487031301390908245950482) (lf 8855378520966094717072) (lf 991347)) (node (node (lf 10537361557) (lf 131954281152576) (lf 10537361557) (lf 10537361557)) (lf 9150449853405299277976) (lf 122610379350171) (lf 3490077)) (node (node (lf 1876141) (lf 835685) (lf 1876141) (lf 1876141)) (lf 811075) (lf 15101321437) (lf 3539291))))) (node (node (node (node (node (lf 548871) (lf 3473761) (lf 548871) (lf 548871)) (node (lf 30239724199943) (lf 16108003440) (lf 30239724199943) (lf 30239724199943)) (lf 630857) (lf 15101305049)) (node (node (lf 918820095555379338) (lf 105563317338136) (lf 918820095555379338) (lf 918820095555379338)) (lf 15906250925) (lf 6241755149) (lf 139104396091597)) (node (node (lf 47830836371475) (lf 15033172003) (lf 47830836371475) (lf 47830836371475)) (lf 102816619585683) (lf 50033618231379) (lf 942167)) (node (node (lf 14832345229) (lf 13826023502) (lf 14832345229) (lf 14832345229)) (lf 1414163272302936090) (lf 122610245066907) (lf 3473695))) (node (node (node (lf 2617434119) (lf 3375473) (lf 2617434119) (lf 2617434119)) (node (lf 3825541129) (lf 133057014022256) (lf 3825541129) (lf 3825541129)) (lf 47834057990151) (lf 2007269)) (node (node (lf 96217938927759) (lf 10940022812) (lf 96217938927759) (lf 96217938927759)) (lf 792729753094504590) (lf 1504246261309063182) (lf 62129722499121)) (node (node (lf 12416393367) (lf 105564793733166) (lf 12416393367) (lf 12416393367)) (lf 12685058227) (lf 7852499029) (lf 136905573990584)) (node (node (lf 999886538786652302) (lf 16241942642) (lf 999886538786652302) (lf 999886538786652302)) (lf 33539064504349) (lf 68725987057749) (lf 3506479))) (node (node (node (lf 110511187370119) (lf 3391869) (lf 110511187370119) (lf 110511187370119)) (lf 58827831894059) (lf 15638012103) (lf 1117020815994978472)) (node (node (lf 10035389090457605750796) (lf 10603487262) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 62125695639569) (lf 53331750412365) (lf 1990771)) (node (node (lf 50031738740763) (lf 12214648886) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 1777753) (lf 1139544861982818492)) (node (node (lf 12953264273) (lf 14630469718) (lf 12953264273) (lf 12953264273)) (lf 139100906021021) (lf 139103322218709) (lf 3506497))) (node (node (node (lf 10403029131) (lf 119856431841296) (lf 10403029131) (lf 10403029131)) (lf 8633913990596238000266) (lf 129207314784459) (lf 1071986469458690250)) (node (node (lf 12013723795) (lf 133051511095326) (lf 12013723795) (lf 12013723795)) (lf 132504104607913) (lf 114912858284177) (lf 139104933028083)) (node (node (lf 8043492070650799079562) (lf 133053390143546) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 136901614297257) (lf 136904298930329) (lf 3457291)) (node (node (lf 1466531) (lf 133055537627226) (lf 1466531) (lf 1466531)) (lf 175926223011896) (lf 14966972575) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 16644874360) (lf 100617059377319) (lf 100617059377319)) (lf 1745091) (lf 1859683)) (node (node (lf 43431850270727) (lf 10201251864) (lf 43431850270727) (lf 43431850270727)) (lf 8707709976289488486540) (lf 15906480331) (lf 9298240007368016167116)) (node (node (lf 100615985504407) (lf 835619) (lf 100615985504407) (lf 100615985504407)) (lf 6863008549520194945170) (lf 133605361361107) (lf 712759)) (node (node (lf 17044242358287) (lf 14631329882) (lf 17044242358287) (lf 17044242358287)) (lf 103916399583387) (lf 8191345281055680184474) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (node (lf 11342766217) (lf 138554706460786) (lf 11342766217) (lf 11342766217)) (lf 113812943986823) (lf 6913024039)) (node (node (lf 96217938911367) (lf 13087506460) (lf 96217938911367) (lf 96217938911367)) (lf 1071952929991475342) (lf 131405666967755) (lf 1657386792259289136)) (node (node (lf 14563877001) (lf 123156980039726) (lf 14563877001) (lf 14563877001)) (lf 16443187381) (lf 16443416787) (lf 68726792364093)) (node (node (lf 15100797085) (lf 16913031292) (lf 15100797085) (lf 15100797085)) (lf 35738221912093) (lf 68725987057693) (lf 3326259))) (node (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (lf 96218878664843) (lf 14564270217) (lf 1630362445917470762)) (node (node (lf 14027202705) (lf 102265185058846) (lf 14027202705) (lf 14027202705)) (lf 97318524526737) (lf 53331750412305) (lf 134706483716307)) (node (node (lf 120407194837147) (lf 105565599039546) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542169) (lf 53332287348761) (lf 3162371)) (node (node (lf 864778000343957648) (lf 835670) (lf 864778000343957648) (lf 864778000343957648)) (lf 139101174472877) (lf 139103053717661) (lf 3195205))) (node (node (node (lf 11476787339) (lf 9664512016) (lf 11476787339) (lf 11476787339)) (lf 4094009387) (lf 129206509461643) (lf 1071985919098699946)) (node (node (lf 14161436819) (lf 12215148598) (lf 14161436819) (lf 14161436819)) (lf 8855234388183685070992) (lf 132506252353741) (lf 139104664576181)) (node (node (lf 8043618172539877081226) (lf 113262583201856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 136901614280857) (lf 51133398212635) (lf 3457297)) (node (node (lf 1384611) (lf 15369764960) (lf 1384611) (lf 1384611)) (lf 12953559225) (lf 1585320401323098192) (lf 3359063)))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 783718705347707014) (lf 16107044966) (lf 783718705347707014) (lf 783718705347707014)) (lf 1745101) (lf 1089996469384528034)) (node (node (lf 25840603750411) (lf 15369175064) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899417126) (lf 14027432077) (lf 16175194347)) (node (node (lf 711652314142883974) (lf 16107044899) (lf 711652314142883974) (lf 711652314142883974)) (lf 3825639475) (lf 1089987672217763986) (lf 8121131065)) (node (node (lf 1288046537603203086) (lf 1876163) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 103366643826842) (lf 999919527894007962) (lf 3326245))) (node (node (node (lf 11208417415) (lf 3342709) (lf 11208417415) (lf 11208417415)) (lf 15637881001) (lf 5973286983) (lf 62129454243913)) (node (node (lf 6420178585566483398790) (lf 123155772080156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 35737416622121) (lf 131405532684431) (lf 132507057856721)) (node (node (lf 17044376608779) (lf 102266795671606) (lf 17044376608779) (lf 17044376608779)) (lf 101717107957927) (lf 16443482325) (lf 14020088509751603462204)) (node (node (lf 15100797073) (lf 13825253454) (lf 15100797073) (lf 15100797073)) (lf 106115557187765) (lf 123709890977997) (lf 3473723))) (node (node (node (lf 2885787659) (lf 10939924496) (lf 2885787659) (lf 2885787659)) (lf 129204227498123) (lf 50033081294923) (lf 131407546245323)) (node (node (lf 1812111379) (lf 10603905054) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 62128917192777) (lf 134156727894226)) (node (node (lf 120409073885339) (lf 12482953274) (lf 120409073885339) (lf 120409073885339)) (lf 94300641405253634983526424) (lf 53332287332377) (lf 3326211)) (node (node (lf 1008911880251703440) (lf 16643981398) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 3342661))) (node (node (node (lf 13624500363) (lf 136349106503696) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 8634058123378647646346) (lf 68727060930637)) (node (node (lf 29139004497941) (lf 1335363) (lf 29139004497941) (lf 29139004497941)) (lf 32439284441139) (lf 132506252353681) (lf 9150688575524852891828)) (node (node (lf 10478020865789331144716) (lf 15369502784) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 136901614182553) (lf 1558295504352788506) (lf 3244315)) (node (node (lf 1482921) (lf 133055940280416) (lf 1482921) (lf 1482921)) (lf 581699) (lf 193520556769360) (lf 3359067)))) (node (node (node (node (lf 873787397950750854) (lf 3539307) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 3825541159) (lf 131957099724906) (lf 3825541159) (lf 3825541159)) (lf 1630279) (lf 958565)) (node (node (lf 43433863667727) (lf 133051108442136) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510375) (lf 8707854109071898132620) (lf 16040943791)) (node (node (lf 48932092846103) (lf 16643981347) (lf 48932092846103) (lf 48932092846103)) (lf 4094107701) (lf 7852433491) (lf 136905641107641)) (node (node (lf 14966579351) (lf 15705071722) (lf 14966579351) (lf 14966579351)) (lf 35738222026805) (lf 53332555816989) (lf 3244331))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (lf 32438747504683) (lf 7047159881) (lf 132506789159081)) (node (node (lf 7600842271574581174406) (lf 131951865233436) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 62125695688721) (lf 8781650092566125297806) (lf 1085498367919587504)) (node (node (lf 50031738724379) (lf 12214517814) (lf 50031738724379) (lf 50031738724379)) (lf 101167352135846) (lf 5973401623) (lf 139104597410012)) (node (node (lf 15100780697) (lf 131955220676686) (lf 15100780697) (lf 15100780697)) (lf 103916399665309) (lf 121510733455517) (lf 3350935))) (node (node (node (lf 2885902347) (lf 105562780467216) (lf 2885902347) (lf 2885902347)) (lf 129205167022219) (lf 99740291179273090748661770) (lf 130307900137643)) (node (node (lf 3422773267) (lf 15369224222) (lf 3422773267) (lf 3422773267)) (lf 106114751766673) (lf 132505178595533) (lf 133605831098546)) (node (node (lf 120409073901723) (lf 15369453626) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719529) (lf 103972048106303450790821912) (lf 3514795)) (node (node (lf 417827) (lf 15369715802) (lf 417827) (lf 417827)) (lf 9298010295745849426076) (lf 15101321423) (lf 3244363))) (node (node (node (lf 24740957921293) (lf 10200834072) (lf 24740957921293) (lf 24740957921293)) (lf 12684992683) (lf 5167996941) (lf 132507057873069)) (node (node (lf 1237015) (lf 704547) (lf 1237015) (lf 1237015)) (lf 102816619602099) (lf 8855446076609906966672) (lf 991335)) (node (node (lf 12684861595) (lf 133053792796736) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 121510733439179) (lf 3522845)) (node (node (lf 1876149) (lf 1876070) (lf 1876149) (lf 1876149)) (lf 1630403) (lf 123710025179345) (lf 3244381))))) (node (node (node (node (node (lf 155659) (lf 3490145) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 16241279077) (lf 56628540203047) (lf 56628540203047)) (lf 11953940565911115726914) (lf 15101305041)) (node (node (lf 918828892453707914) (lf 10201096216) (lf 918828892453707914) (lf 918828892453707914)) (lf 12684992653) (lf 7315496973) (lf 139104396091565)) (node (node (lf 47830836371463) (lf 15033720928) (lf 47830836371463) (lf 47830836371463)) (lf 133603213631667) (lf 63228026216531) (lf 942135)) (node (node (lf 14832607389) (lf 704579) (lf 14832607389) (lf 14832607389)) (lf 1414162721943142426) (lf 122610245001371) (lf 3490079))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (node (lf 7046897705) (lf 136355548954736) (lf 7046897705) (lf 7046897705)) (lf 56630151012359) (lf 7047274595)) (node (node (lf 96217938911371) (lf 100066027552796) (lf 96217938911371) (lf 96217938911371)) (lf 1071953480082866342) (lf 1504246261309030414) (lf 1657386792527921232)) (node (node (lf 14563877015) (lf 13087653934) (lf 14563877015) (lf 14563877015)) (lf 12148170901) (lf 7852433429) (lf 1121530463204868280)) (node (node (lf 10671595673) (lf 16643981379) (lf 10671595673) (lf 10671595673)) (lf 68723570860061) (lf 53332555767837) (lf 3522863))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (lf 90068884478223274941366282) (lf 14564335817) (lf 1925227)) (node (node (lf 10035389090457605750792) (lf 10940039198) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 62126769446929) (lf 62127843434573) (lf 7852679219)) (node (node (lf 85232590957988797898440714) (lf 128655075131446) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35737953558553) (lf 53332287348821) (lf 1139544861982818492)) (node (node (lf 15100747921) (lf 15033172054) (lf 15100747921) (lf 15100747921)) (lf 106115557138589) (lf 139103322218701) (lf 3522881))) (node (node (node (lf 11476770955) (lf 123154966773776) (lf 11476770955) (lf 11476770955)) (lf 8633913991695749628042) (lf 120410282221707) (lf 1071986469458690218)) (node (node (lf 14161207443) (lf 136350046027806) (lf 14161207443) (lf 14161207443)) (lf 132503030800529) (lf 132506252353743) (lf 136905641320661)) (node (node (lf 8043618172539944263826) (lf 136351925076026) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 136901614297241) (lf 136903761928345) (lf 3178765)) (node (node (lf 1859747) (lf 136354072559706) (lf 1859747) (lf 1859747)) (lf 175926223011888) (lf 1008928926708908190) (lf 3490127)))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 16912449637) (lf 96218610196615) (lf 96218610196615)) (lf 1679561) (lf 63229100089443)) (node (node (lf 25840603766799) (lf 119856968712216) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 13758980237) (lf 8855504637150434525356)) (node (node (lf 100615582834823) (lf 1335398) (lf 100615582834823) (lf 100615582834823)) (lf 8929043885775664726162) (lf 133605361344659) (lf 13798705061769037660214)) (node (node (lf 157232243359766) (lf 15033172035) (lf 157232243359766) (lf 157232243359766)) (lf 102816351084699) (lf 999920078253867162) (lf 3227941))) (node (node (node (lf 10134610055) (lf 3539313) (lf 10134610055) (lf 10134610055)) (node (lf 15637749927) (lf 138555109113976) (lf 15637749927) (lf 15637749927)) (lf 109964519030918) (lf 6912794663)) (node (node (lf 113810124955783) (lf 113260167282716) (lf 113810124955783) (lf 113810124955783)) (lf 1450033) (lf 114912858267791) (lf 132507192107241)) (node (node (lf 7969822186296669536392) (lf 11677777966) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443220149) (lf 14295916693) (lf 1711436585663037500)) (node (node (lf 10671562897) (lf 13825130574) (lf 10671562897) (lf 10671562897)) (lf 68723839311917) (lf 68725718556701) (lf 3211577))) (node (node (node (lf 900812294652502150) (lf 83572547584016) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361732267) (lf 15638012041) (lf 1630362445917274154)) (node (node (lf 7674638247921714299016) (lf 105563719991326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849709) (lf 62127843434513) (lf 134706483716275)) (node (node (lf 102814874558611) (lf 12482797626) (lf 102814874558611) (lf 102814874558611)) (lf 35737953443865) (lf 48934106505241) (lf 3187075)) (node (node (lf 1008893188419813520) (lf 15704342614) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 139101174472861) (lf 139103053652125) (lf 3227973))) (node (node (node (lf 13624270987) (lf 128652524994576) (lf 13624270987) (lf 13624270987)) (lf 3020251149) (lf 129207314768011) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 12482723875) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855301943827497320592) (lf 132505178579089) (lf 139104933028053)) (node (node (lf 1286173) (lf 12885606464) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 1558296054712647754) (lf 3490065)) (node (node (lf 1417379) (lf 15033221216) (lf 1417379) (lf 1417379)) (lf 12953559217) (lf 1585320401323098192) (lf 3424599)))) (node (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 819747502366670982) (lf 16241279078) (lf 819747502366670982) (lf 819747502366670982)) (lf 1876173) (lf 827491)) (node (node (lf 43432789794827) (lf 10201382936) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417102) (lf 15906611405) (lf 16175194319)) (node (node (lf 1253401) (lf 16107462768) (lf 1253401) (lf 1253401)) (lf 4094074931) (lf 1089990970752647314) (lf 8120901689)) (node (node (lf 10671579287) (lf 835651) (lf 10671579287) (lf 10671579287)) (lf 103366643761306) (lf 1810525) (lf 3162407))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (lf 15637749897) (lf 7047028807) (lf 108807751456828358694338600)) (node (node (lf 7600770206283894702214) (lf 15369207836) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 26941189333009) (lf 8781650092566125297862) (lf 132507057856689)) (node (node (lf 32437673631771) (lf 105565330604086) (lf 32437673631771) (lf 32437673631771)) (lf 101717107957911) (lf 16443416725) (lf 139104664527037)) (node (node (lf 15101075615) (lf 15369617486) (lf 15101075615) (lf 15101075615)) (lf 106115557187757) (lf 139103322218715) (lf 3506491))) (node (node (node (lf 1812062219) (lf 95667175669776) (lf 1812062219) (lf 1812062219)) (lf 102816082649227) (lf 58829979639883) (lf 131407546245291)) (node (node (lf 3422724115) (lf 119857371365406) (lf 3422724115) (lf 3422724115)) (lf 106114751783057) (lf 53331750363153) (lf 134156727894194)) (node (node (lf 102815008776339) (lf 119859250413626) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719541) (lf 66526963769417) (lf 3350935)) (node (node (lf 1008911880117485712) (lf 16912449622) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 9298023808194401697964) (lf 9298154428528259072156) (lf 3211591))) (node (node (node (lf 7453250302387237781643) (lf 138548129792016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094009357) (lf 5436448843) (lf 110016382146554406048989228)) (node (node (lf 117108525703317) (lf 1597603) (lf 117108525703317) (lf 117108525703317)) (lf 32439150206995) (lf 8855446076609906966728) (lf 9298262528114529304756)) (node (node (lf 10478164998020038606868) (lf 12885737536) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 7084382990303170461848) (lf 122610379350227) (lf 3375389)) (node (node (lf 1876137) (lf 136354475212896) (lf 1876137) (lf 1876137)) (lf 614467) (lf 1585320401323098192) (lf 3391835)))) (node (node (node (node (lf 1105927) (lf 3178861) (lf 1105927) (lf 1105927)) (node (lf 2751782921) (lf 133056611369066) (lf 2751782921) (lf 2751782921)) (lf 47834058006599) (lf 1876195)) (node (node (lf 96216999387275) (lf 136349643374616) (lf 96216999387275) (lf 96216999387275)) (lf 131403519221927) (lf 1695823) (lf 16040714415)) (node (node (lf 10330573028832560988180) (lf 16644333688) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 3825639445) (lf 6241853525) (lf 136904835801273)) (node (node (lf 14966579343) (lf 16107044931) (lf 14966579343) (lf 14966579343)) (lf 35738222026797) (lf 68725718605909) (lf 3359023))) (node (node (node (lf 9740205152083657170950) (lf 3187075) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 58827026571307) (lf 5973286921) (lf 136904835670185)) (node (node (lf 1187857) (lf 133051376877596) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 8781650092566125265038) (lf 1085498367919390896)) (node (node (lf 32437673615379) (lf 119858981978166) (lf 32437673615379) (lf 32437673615379)) (lf 101167352135830) (lf 5839151127) (lf 139104597409980)) (node (node (lf 12953297041) (lf 133054732320846) (lf 12953297041) (lf 12953297041)) (lf 139100906021045) (lf 139103053766861) (lf 3375425))) (node (node (node (lf 5033517067) (lf 13087408144) (lf 5033517067) (lf 5033517067)) (lf 6862972516324592599178) (lf 99740291233316286277107722) (lf 131407411962059)) (node (node (lf 5570453523) (lf 10604036126) (lf 5570453523) (lf 5570453523)) (lf 132504104607917) (lf 114912858316945) (lf 2007157)) (node (node (lf 120409073868947) (lf 12483084346) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 136904298930389) (lf 3547567)) (node (node (lf 811043) (lf 14630568026) (lf 811043) (lf 811043)) (lf 9298023808193998979228) (lf 15101321375) (lf 3342667))) (node (node (node (lf 9887797121270329483274) (lf 10939990040) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 11611234445) (lf 6241787981) (lf 139104127639757)) (node (node (lf 17044108140563) (lf 1335382) (lf 17044108140563) (lf 17044108140563)) (lf 100617462112403) (lf 8855446076609906933904) (lf 991319)) (node (node (lf 14832345243) (lf 136352327729216) (lf 14832345243) (lf 14832345243)) (lf 11584825526706189451290) (lf 121510733439131) (lf 3359007)) (node (node (lf 1026919682631073954) (lf 15704342629) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 1663171) (lf 15101321433) (lf 3318163))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3514795) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 56628003266567) (lf 16242221170) (lf 56628003266567) (lf 56628003266567)) (lf 1646787) (lf 15101272273)) (node (node (lf 1171471) (lf 13087473688) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 14027432139) (lf 132507057627309)) (node (node (lf 47832447049751) (lf 1335397) (lf 47832447049751) (lf 47832447049751)) (lf 133602945163411) (lf 50033618214931) (lf 843863)) (node (node (lf 8117414155484147122316) (lf 1597526) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399648939) (lf 120410684874907) (lf 3522847))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 11879653543) (lf 138554572243056) (lf 11879653543) (lf 11879653543)) (lf 98531217785703672605851654) (lf 7047274567)) (node (node (lf 113810124955787) (lf 102265050841116) (lf 113810124955787) (lf 113810124955787)) (lf 1071953480082866318) (lf 1504245711217672206) (lf 1657386792527921200)) (node (node (lf 14563877013) (lf 113261375242286) (lf 14563877013) (lf 14563877013)) (lf 16443154611) (lf 14564368595) (lf 136904768684216)) (node (node (lf 10671595665) (lf 16644595832) (lf 10671595665) (lf 10671595665)) (lf 35738221977629) (lf 68725987057741) (lf 3244337))) (node (node (node (lf 92919001391241) (lf 3506557) (lf 92919001391241) (lf 92919001391241)) (lf 90068884532266470469812234) (lf 15638077641) (lf 59930564976683)) (node (node (lf 11879456911) (lf 95668115193886) (lf 11879456911) (lf 11879456911)) (lf 91882494582086001678942224) (lf 53331750412361) (lf 64329148424243)) (node (node (lf 87421711769747) (lf 133053121708086) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023607) (lf 53332287348809) (lf 1958111)) (node (node (lf 15101075609) (lf 827478) (lf 15101075609) (lf 15101075609)) (lf 139101174472885) (lf 123709890863261) (lf 3547567))) (node (node (node (lf 13624254603) (lf 9664503824) (lf 13624254603) (lf 13624254603)) (lf 1417261) (lf 129207314800843) (lf 1071986469458493610)) (node (node (lf 12013756563) (lf 138549069316126) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 123709085573265) (lf 136905641320629)) (node (node (lf 8043618172539944263818) (lf 138550948364346) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 106115288703129) (lf 1008925627771322520) (lf 3244301)) (node (node (lf 434221) (lf 138553095848026) (lf 434221) (lf 434221)) (lf 175926222979120) (lf 1843297) (lf 3539279)))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 16913309820) (lf 100616656707719) (lf 100616656707719)) (lf 1745097) (lf 106994141352965631956762658)) (node (node (lf 43432789811215) (lf 123155503644696) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349391) (lf 14832771277) (lf 9298226494919463764140)) (node (node (lf 100615985488019) (lf 15704342563) (lf 100615985488019) (lf 100615985488019)) (lf 8929061900174174208146) (lf 1089990970819895490) (lf 2039929)) (node (node (lf 157232243359758) (lf 15033983072) (lf 157232243359758) (lf 157232243359758)) (lf 846779546229620890) (lf 999920078253801626) (lf 3260709))) (node (node (node (lf 11208351879) (lf 3178869) (lf 11208351879) (lf 11208351879)) (lf 12416589993) (lf 113263053914246) (lf 1908841)) (node (node (lf 113811198697607) (lf 10469687324) (lf 113811198697607) (lf 113811198697607)) (lf 35737416622125) (lf 122609573945487) (lf 132507192074449)) (node (node (lf 1269787) (lf 131953073193006) (lf 1269787) (lf 1269787)) (lf 9002857885867424759956) (lf 14832836821) (lf 1711436585662906428)) (node (node (lf 12953313433) (lf 119860592590926) (lf 12953313433) (lf 12953313433)) (lf 68723839311901) (lf 105180088500219139439820828) (lf 3359035))) (node (node (node (lf 1138699) (lf 85771570872336) (lf 1138699) (lf 1138699)) (lf 102815948431499) (lf 8560262142083443769480) (lf 1630361895557480490)) (node (node (lf 1204243) (lf 13087522846) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 62128917192781) (lf 134706483585203)) (node (node (lf 102814874558603) (lf 13087752250) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023593) (lf 66526426882073) (lf 3227907)) (node (node (lf 1008911880251736216) (lf 16107044950) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 139100905971869) (lf 8265136760400524181660) (lf 3260741))) (node (node (node (lf 11476885643) (lf 131951059927056) (lf 11476885643) (lf 11476885643)) (lf 4094042157) (lf 8043708269824413548682) (lf 68727060930667)) (node (node (lf 1220629) (lf 12483584058) (lf 1220629) (lf 1220629)) (lf 8855301943827497287824) (lf 132506252353737) (lf 139104933028021)) (node (node (lf 33537051025421) (lf 119859653066816) (lf 33537051025421) (lf 33537051025421)) (lf 136902151184553) (lf 1558296054712647706) (lf 3522833)) (node (node (lf 1482915) (lf 128657893703776) (lf 1482915) (lf 1482915)) (lf 106115490054320) (lf 193520556802136) (lf 3539287)))) (node (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 16643981414) (lf 1384489) (lf 1384489)) (lf 1876181) (lf 860261)) (node (node (lf 25840603750407) (lf 128653061865496) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899384334) (lf 14832738445) (lf 16175194287)) (node (node (lf 48929945346069) (lf 16241279011) (lf 48929945346069) (lf 48929945346069)) (lf 3557187605) (lf 1744981) (lf 136905641238745)) (node (node (lf 14966579355) (lf 1597542) (lf 14966579355) (lf 14966579355)) (lf 102816283967642) (lf 53332555817045) (lf 3211559))) (node (node (node (lf 13356032135) (lf 3277175) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123400) (lf 5973352521) (lf 136905372803273)) (node (node (lf 7600842263877932630150) (lf 10469818396) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 35737416622097) (lf 8191291231262545068174) (lf 132506789224625)) (node (node (lf 50029859676187) (lf 13087719478) (lf 50029859676187) (lf 50029859676187)) (lf 101717107859607) (lf 5973401683) (lf 139104664395965)) (node (node (lf 10537345169) (lf 13825261646) (lf 10537345169) (lf 10537345169)) (lf 106115557187741) (lf 123709890977949) (lf 3522875))) (node (node (node (lf 2885804043) (lf 100065222246416) (lf 2885804043) (lf 2885804043)) (lf 129205167055019) (lf 58829174300683) (lf 130307900334283)) (node (node (lf 1812127763) (lf 123155906297886) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 62128917192721) (lf 134156727763122)) (node (node (lf 102815008776331) (lf 123157785346106) (lf 102815008776331) (lf 102815008776331)) (lf 101717107974297) (lf 53332287234073) (lf 3416479)) (node (node (lf 319523) (lf 123159932829786) (lf 319523) (lf 319523)) (lf 9298023808194401697948) (lf 9298167940976408625308) (lf 3342663))) (node (node (node (lf 1155085) (lf 85772107743256) (lf 1155085) (lf 1155085)) (lf 7315234829) (lf 6241755211) (lf 139104396091627)) (node (node (lf 954862087250813074) (lf 13825064995) (lf 954862087250813074) (lf 954862087250813074)) (lf 32439284424723) (lf 8265082710607389065360) (lf 9298276040562678857908)) (node (node (lf 10478164998020038606860) (lf 128655746220096) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 9150418326558640242840) (lf 122610379350219) (lf 3391773)) (node (node (lf 1482925) (lf 138553498501216) (lf 1482925) (lf 1482925)) (lf 680003) (lf 123710025212121) (lf 3490139)))) (node (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (node (lf 7046766631) (lf 136355146301546) (lf 7046766631) (lf 7046766631)) (lf 56630151028807) (lf 1908965)) (node (node (lf 113809185431691) (lf 138548666662936) (lf 113809185431691) (lf 113809185431691)) (lf 96218744414351) (lf 44535523139599) (lf 1080995317913600174)) (node (node (lf 10268893333) (lf 16912449571) (lf 10268893333) (lf 10268893333)) (lf 7852204085) (lf 7852466261) (lf 136905574121688)) (node (node (lf 122606218076311) (lf 16107724912) (lf 122606218076311) (lf 122606218076311)) (lf 35738222026781) (lf 68725718605901) (lf 3408175))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 84122371432583) (lf 84122371432583)) (lf 58827831877675) (lf 14027399367) (lf 1117024664621449416)) (node (node (lf 26939175854093) (lf 136349911810076) (lf 26939175854093) (lf 26939175854093)) (lf 62125695672337) (lf 8781650092016033906830) (lf 1085498367650955440)) (node (node (lf 32437673615371) (lf 123157516910646) (lf 32437673615371) (lf 32437673615371)) (lf 101167352037526) (lf 5839052823) (lf 139104597278908)) (node (node (lf 15100780689) (lf 136353267253326) (lf 15100780689) (lf 15100780689)) (lf 103916399599773) (lf 121510733389981) (lf 3408193))) (node (node (node (lf 80396297311661228071944203) (lf 113259361976336) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 8633913991695816810658) (lf 120410416455883) (lf 131407411962027)) (node (node (lf 12013707411) (lf 128653464518686) (lf 12013707411) (lf 12013707411)) (lf 132503030833297) (lf 123709085573321) (lf 68727597867123)) (node (node (lf 120409073868939) (lf 128655343566906) (lf 120409073868939) (lf 120409073868939)) (lf 136902151184567) (lf 136903762026649) (lf 3383707)) (node (node (lf 1368227) (lf 128657491050586) (lf 1368227) (lf 1368227)) (lf 1581121) (lf 14967070927) (lf 3359055))) (node (node (node (lf 9887797121271134789642) (lf 100065759117336) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 15906218155) (lf 7315529805) (lf 139104127639725)) (node (node (lf 17044108140551) (lf 14630469667) (lf 17044108140551) (lf 17044108140551)) (lf 133602945179827) (lf 8855446076609772716176) (lf 991287)) (node (node (lf 14832345237) (lf 138551351017536) (lf 14832345237) (lf 14832345237)) (lf 1414163272303001642) (lf 121510733373595) (lf 3408159)) (node (node (lf 1368103) (lf 15705350250) (lf 1368103) (lf 1368103)) (lf 1728707) (lf 15101321425) (lf 3375457))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28be43282bb1255 0x28c615d82c51245 0x28c442a82b910b5 0x28c6222841890ab) (w 0x28ce25f843f0975 0x252251ac70713a5 0x28e650b8a378e12 0x1df251dc08d0529)) (q (w 0x28fe3de8a3d9096 0xf92520c84b0f79 0x156444c4a43947e 0x632522ca2513e2) (w 0x1bec44a4a478286 0x27b437d89f49493 0x293607083929497 0x1f0a3e2c75d0f89))) (q (q (w 0x293e3c283e70eb6 0x1e72528c12f0725 0x28f43ff4a539096 0x17cc52bc19114ab) (w 0x28de37d8a3694b3 0x28dc50b86ff1285 0x296e52a85f2946f 0x21aa3d7c84b0f5d)) (q (w 0x1e4252eca1309ae 0x297e0f487d10ffa 0x8a419e4a61880a 0x632532c34114c7) (w 0x1bec4e54a6794b6 0x29043ce4a6993a6 0x29ae23385889483 0x29b61fe84010cc5)))) (q (q (q (w 0x28c2537c3430679 0x212c4114a71890e 0x1374271841894e7 0x29d637e8a1e89bb) (w 0x1e1a51cc6fd1471 0x201c3b64a778eba 0x29e612b82aa8edb 0xa5409782390729)) (q (w 0x1d7c3be879d031e 0x29ee3838a168efb 0x29f60868211067d 0xf9a53fca531045) (w 0x166c45d4a818572 0x20a43c14a8393c2 0x1bec4b24a858f42 0x1bf453d4a8792ba))) (q (q (w 0x2a2637e8a2494f7 0xd02545c0fb0679 0x1c1c4ae4a8d83fe 0x2a4626b85f2951f) (w 0x2a4e4be86fb12e9 0x2a5637d86fd1395 0x28d654a8a35142d 0xa5254bc143031d)) (q (w 0x231c4658a998486 0x166c0d288ae9537 0x15242ac89c31116 0x6a54ec5f30be2) (w 0x1ea254fc1e30612 0xbe43c487a9907a 0xcac37b4aa183d2 0x2a96015804c9547))))) (q (q (q (q (w 0x199a553c0370425 0x19ec554c2a700da 0x63a555c24d059a 0xe645284aad950a) (w 0x1ef43c183e3031e 0x1e743d0875f0eb2 0x2abe190830a8f3b 0x2ac613d827f0e79)) (q (w 0xdfc559c7af0f79 0x2ade1d08ab587c6 0xa5a55cc6770d71 0x1e0c55dc7590f42) (w 0x20d43e64abd8322 0x16be2d784050ff6 0x6423fdc6e30dad 0x2b061f28abf947e))) (q (q (w 0x2b0e4bf83b712cd 0x252a562c36703f9 0x2b0e56183cd0786 0x2b1e42188451001) (w 0x18dc38f4ac98be2 0x261c47e801a9597 0x2b3e4038804959b 0x2b4e2f88ad18f86)) (q (w 0x20a43f14ad587ca 0x1f9640387e48fc7 0xa5c2528ad78f46 0x2b6e52a85f095b3) (w 0x2b7642188450f7d 0x20143ad87c307c9 0x1fce42587f295bf 0x1d6c3da4ae18ffe)))) (q (q (q (w 0x2b9642287b095c7 0x2b8c3fb4ae78efe 0x262c480801a95c7 0x2ba63f988409203) (w 0x2bae49089ab0035 0x23c64b488f10035 0x2416482898f0035 0x23be4a788ef0035)) (q (w 0x2bb62e285c30831 0x163a562c36d1589 0x1d643d04aef88be 0x2aee55d87c08f43) (w 0x5960b3801102c9 0x59e4b5869d1245 0x582491c4d90831 0x6a578c0150032))) (q (q (w 0x1622484c4191212 0xe02579c3fd07fe 0x188c39d4af585e2 0x20ec3f64af78c42) (w 0x1fae42587ea8fdb 0x20ee4ea86fd1459 0x234a57cc70b1269 0x6a464c8c90e16)) (q (w 0x1e92475c93711d6 0x92c15347a58eba 0x2bf62de841895f7 0x210a57fc7eb0ffd) (w 0x1d6c3c24b01908a 0x1e1611681fc8eb7 0x7a43d6883f0f15 0x2c0e1b2833c8f5b)))))) (q (q (q (q (q (w 0xee450789211589 0x2c41534b05876a 0x272447e81fc960f 0x2c263e4840491fb) (w 0x2c2e0f081e30721 0x2c3631086230e79 0x7f2562cb0b158a 0x2b14490ca0f1242)) (q (w 0x23921b3c36706da 0x1e4a1b6c8d30dfa 0x297a3aac1e90eaa 0x1c8a3c9c405063a) (w 0x9e41c84a5f8dc6 0x1e12562c3b507de 0x1c8c39386230dce 0x188c36a478583be))) (q (q (w 0xe4c03783909617 0x2c4652987fe961f 0x2c562f88b13852e 0x24ae49582551209) (w 0x129258bc2570549 0x199a3afc75f0fbe 0x1d7c3ff4b1984ae 0x25f437c897a9637)) (q (w 0x25b4381897a963b 0x2c8638189f2963f 0x1c2c49f4b23938a 0x1d22593c9c5164b) (w 0xb5c1f74b298d3a 0x17d656385f49657 0x2262596c6e30da9 0x2aec1f24b2f8d56)))) (q (q (q (w 0x2cce2ed87489663 0x1ffc59ac84b0fbd 0x2ce642287f4966f 0x2bb420c84eb0c11) (w 0x1c8c39386ed0c6e 0x2cf6371871e9677 0x129459fc7e30f05 0x2d0e34186bc9683)) (q (w 0x2ca5a2cb410321 0x2ce25e84b500da 0x27225a3c3fb0859 0x12f25a4ca0b0dfa) (w 0x2d2e054869d085a 0x2d361d0839f1181 0x2d3e4ae839f116d 0x2d4645e839f12c5))) (q (q (w 0xd4a5a9ca4f0321 0x6a1a9ca090f5a 0x12923d6c8e9124a 0x23e400d48e98fc6) (w 0xc9407c48f99306 0x22cc09b89d6864b 0x187431186d2924b 0x2d5e0ef821296ab)) (q (w 0x1af435d84470c85 0x82c16782a896b3 0x1c1c38089d096b7 0x237409a88b696bb) (w 0xbec1c84b5f92ba 0x188c3904b618766 0xc0c19e4b638c3e 0x112435f4b658212))))) (q (q (q (q (w 0x1d644134b67888a 0x27dc2d089d696d3 0xa1c3334b6b9166 0x104c27f4b6d84f6) (w 0x212c40a4b6f881e 0xe941218382902b 0x7c40fb83769097 0x2dce15b83e696e3)) (q (w 0xf8a174c22f05d1 0x18843474b7595ba 0xc8419483928d1f 0x2de6559838096ef) (w 0x1e245bdc83d0e95 0xf925bec1e9000e 0xe845bfc2951482 0x1d2c0034b81856e))) (q (q (w 0x10fc5a3474b8e9a 0x2e0e58088248e9b 0x12ea5c2c6dd0e59 0x98a3a6c4bf0e9a) (w 0x21143cf4b8784f2 0x14a42eb4b898f62 0x2e361cc83e29717 0xd1e1a283471139)) (q (w 0xfba559cab30705 0x2e461718b8f87b6 0x24c25c9c1f103e6 0x1062498c9650486) (w 0x1d743db4b9589c2 0x79430e86128ebb 0x1ede3d788408c27 0x119c25f4b978702)))) (q (q (q (w 0x1af422384f69733 0x1b43354b9b8d76 0x29cc3ef4b9d80d6 0x1d643e047df8d56) (w 0x29ce29985ce8eb3 0x1cea3acc759104d 0x16e457e4b9f8cee 0xe525d0c58915fb)) (q (w 0x20a440c4ba38afa 0x9ec14082a69033 0x2e9e11382a6974b 0x205a5d4c2430c99) (w 0x14ac2894817908a 0x2eb61ad83ee9757 0x1d5c1cc87b10705 0x2ebe33687408eaf))) (q (q (w 0xa525d8c75d06fd 0x14cc3a04a7f94fe 0xff41ff85929767 0x1f2441e87e8976b) (w 0x1f6641e87d88fd3 0x116620284590f92 0x1cfa5dbc4e50c11 0x1afc4bc4bb98772)) (q (w 0x24bc15b886e9777 0x2ef614682b9125f 0x1cc2497c855125d 0xd244be4bbf8cde) (w 0x2f0633786a88693 0x1062531ca6316ad 0xe944544bc38b66 0x2f1e2978418978b))))))) (q (q (q (q (q (q (w 0x2f26058869d0975 0x2f2e0178037096d 0xde25e6c5610831 0xcac37a4bcf83e2) (w 0xf4a5e8c71f0e4e 0x16c45e14bd38646 0xbbc0f882ec9787 0x1ec442287e085db)) (q (w 0x1ec6317872685df 0x19023f0c32106e9 0x2f5638f87230466 0x12fa491c4df1245) (w 0x2d5a5ebc69d0162 0x298c1a04bd98452 0x221c43e801a97b7 0x1c5bd87c890fb))) (q (q (w 0x1a6c30847c9880a 0xbcc17b8b7c96f7 0x1cdc19686f685e7 0x7ae0f5801a97bb) (w 0xd02277c4ef0831 0xc141cb4bdf860a 0xd54109833a97c3 0xed41ca421383e6)) (q (w 0x2f96298873a97c7 0x2f9e4e1813b115d 0x2fa639b832d07b9 0x1062308c61d0c21) (w 0x17ba025c1f50096 0x104c2e94adf95be 0x201c41545d18ba2 0x2fae29986d28ba7)))) (q (q (q (w 0x17ba5f6c50b0b1a 0x16d439f4bef8a96 0x1c7c119872297e3 0x123c24b80cc97e7) (w 0x2fd652a85ee892f 0x12242c64bf7831a 0xe240b04bf98b26 0x4040c64bfb81ce)) (q (w 0x2ffe18286da97fb 0x1dfa600c2fd0679 0x2b9c0c74c03908a 0x301e1d08381180b) (w 0x4d45fe8ae70705 0x302e143873a9813 0x16342c4807108e1 0x303e1d783e2981b))) (q (q (w 0x304619386cf0de5 0x1aea609c15b0725 0x2cdc2f54c1585c6 0x19bc3244c178946) (w 0x1fd660187f48c93 0x300e0a18571148e 0x13ba5e6c55d1799 0x1a1c20c44eb89d6)) (q (w 0xc9c196839089df 0x306e52d818e9833 0x63260ec08f0996 0x2e9c1554c1f826a) (w 0x2ca610c69d174f 0x12ea059c4bd005e 0x17ba611c07100d2 0x2012612c56f15c2))))) (q (q (q (q (w 0xc1436a45d38ba6 0x309e26486a4900b 0x17ca614c25b17c1 0x1c1c4964c2b898e) (w 0x89c5ab492d9252 0x211440085ee985b 0xd8419f48439086 0x1f4c2024c2f841e)) (q (w 0x30c656e87308fa7 0x17c2619c3a107c6 0x1acc38f4c358982 0x30e652a818c986f) (w 0x30ee40487c5181d 0xc625d80310969 0xe0261dcc3b0bdd 0x13940184c3d874a))) (q (q (w 0x18bc2a18726987f 0x310e26485f09883 0xc625a80310859 0x10b601b8035067d) (w 0x2d5a622c4c90d51 0xcec19e8c478066 0xcf40f98c469893 0x2b243984c478676)) (q (w 0x20a440185f29593 0xcfa413c6a5104e 0xd6c19d4c4b845e 0x313e072833c989b) (w 0x314637382ff0da9 0x12f23e6c7cd0809 0x14ac38f4c53805e 0x315e371873a98ab)))) (q (q (q (w 0x316611c84510ccd 0xe1262dc6990e91 0x11840184c5d8286 0x317e20c86991246) (w 0x1b5a630c22d0c81 0x642631c6e705fe 0x50c2b84c6581f6 0x1f463e8840498cf)) (q (w 0x1b4c36d83270ded 0x31ae3ac83e498d3 0x642636c6930e91 0x1e1e3e380fb0f0e) (w 0x31be2518b370be1 0x1012638c5fd0e45 0x2c6c2f947e98fd2 0x1c8a639c08f1637))) (q (q (w 0x201c3fb4c758abe 0x31de2ca85f08fef 0x1ba463cc5c30e75 0x31f6178837e98f7) (w 0x2eda63fcaed0e75 0x1edc3974bb78bb6 0x320e047818e9903 0x321619e80330675)) (q (w 0x2d060478b41031d 0x1c8a546c0fb1519 0x10043094c8786be 0x2a961158aa48c27) (w 0x184206fc0df0649 0x78c187432583ca 0x14461ff8510861f 0x1bd2308c6230de5)))))) (q (q (q (q (q (w 0xfec21746f38c46 0xc360f1830c885f 0x97a12ec1e104b9 0x784131425f83c2) (w 0x9860f0826084c7 0x143a237c3fd08dd 0xffc289450f87fe 0x14561ff85148a27)) (q (w 0x1bc210ac1df0429 0x78c18546f18c46 0x1bd63118aa28617 0x99237bc6230ded) (w 0xff4239426583c2 0x1a36310868c88e7 0x29c2238c3fd08e1 0x187c31f4a7187fa))) (q (q (w 0x190630f86408c7f 0x1a2a348c6210d21 0x187c321468b8c42 0x2a8e0f18aae8c87) (w 0x24ba557c5e31791 0xffc5d5492f87be 0x2e1e0f08b869757 0x2dea5e4c5e317ad)) (q (w 0x188c6084b7b83ca 0x2f762998bdc97af 0x2a9a122c1d90489 0xfcc2144aa783be) (w 0x11761fa845c8853 0x91a22dc3f508b5 0x185c31a424783b2 0x1b8630d86e08c6b)))) (q (q (q (w 0x19d217cc1db05f1 0xfdc28446758c32 0x8260eb82088a13 0x183a213c3f3084d) (w 0x176c61f41dd83ba 0x30460868c2e8c1f 0x2aaa535c5df14d5 0x2c141b34aab8d2e)) (q (w 0x2a860ed8aa086cf 0x84a1a9c91b06a5 0x545a5421383de 0x2cee5b18b3a960b) (w 0x1a3a8c751000d 0x1d3c00347538ea6 0x17e3b1805e800f 0x7a23a7c78903d1))) (q (q (w 0x1e340f447638f16 0x1e2e3c781e88f13 0x10120f4c79103d1 0x1f3c202478d8f96) (w 0x1e3e41b870c880b 0x1dda386c8390e19 0x20a43b54777908a 0x17e414805e8ed7)) (q (w 0x1dba3bcc8070ef1 0x1f1c3b8476f8f8e 0x1dee3e3877a8ee3 0x202a3c8c83d0f29) (w 0x20fc3b14795907e 0x1e3641f878c8ec7 0x1e22003c835000d 0x20d43e64789906a))))) (q (q (q (q (w 0x1e2e410878a8f8f 0x1da2202c8210809 0x1ff43a847698ffa 0x1f2e3fe87d08ea3) (w 0x1e623b0c7bb0ec1 0x1eec3d547998f76 0x1d4e3dd87528f57 0x6a0efc1df0035)) (q (w 0x79400d41ef83de 0x7860f0801a83cb 0x6a0f1c1e30035 0x23cc00d41ed83da) (w 0x1f36483801a8f77 0x6a3e7c8c50035 0x246400d47d1921a 0x201e48a801a8ffb))) (q (q (w 0x6a405c8a30035 0x244400d4821923a 0x6e429801a9053 0x7f2006c00d03f9) (w 0x5c0fe40138026 0x7f647a81fc802f 0x77630a83f903b9 0x2dea192c4010649)) (q (w 0x14ac5eb43f98c3a 0x20de3118bdc906b 0x1eea0f2c40103c9 0x26443e643f187e2) (w 0x7f64c981fc8f77 0x1f3a307c6950c1d 0x265c3e847cd919e 0x1f464d187fc8f9f)))) (q (q (q (w 0x202a3fec99f100d 0x269c41048079156 0x20864cd88289017 0x2c1200dc85d0035) (w 0x2b941c048298012 0x20f609d8c3c9073 0x20fe1c087b70e59 0x78a422c02f0681)) (q (w 0xf8a429c013001a 0x125435e485d873e 0x231603782609147 0x23ce00580e517b5) (w 0x23d61c9827b04c1 0x440748907872e 0xf943ac86a8921b 0x2456232858e9223))) (q (q (w 0x1dfa48cc45f0061 0x14a45f5491d9072 0x1b5429586da9323 0x267e59f818e9327) (w 0xa0c34749a3894e 0x15ca582c6b90d7e 0xa1c3464b4b8fea 0x2f5e63c8b7b8e7e)) (q (w 0x15c21d6c3ad0ea9 0x168409d873115d2 0x10743e44bdd874a 0x43c0f24beb8846) (w 0xe846354c2f8222 0x30fe0728510987b 0x982635c0eb0a21 0x2e0c3964c8980d6)))))))) (q (q (q (q (q (q (q (w 0x322e1108aa09707 0x1b5a602cc050705 0x323e1788c8d8a02 0x5a24cfc99f0945) (w 0x13344cf4c918016 0x4dc5fe4c93811e 0xc1c087833c992b 0x29ba64cc35f192f)) (q (w 0xee43a04a6f85e2 0x3276113833a9937 0x23d618288f517c1 0x129264fcb010e5d) (w 0xf8a045c08b084a 0x327c3bf4ca18f8a 0x328e3fa856e993f 0x1cbc41e86c70add))) (q (q (w 0x63451f83e28d8f 0x329e13f8690994b 0x2a2a654c02f03bd 0x1f2c40f4cab85e2) (w 0x4d4641481f8cea 0x32be15686aa995b 0x316a658c66f0d49 0x2dec39d4cb38bb6)) (q (w 0x1cea65ac6ed16f7 0x4ec3634cb78dda 0x16842b746c78b42 0x3ac4794cb9826e) (w 0x32ee196874091e7 0x1cec3a0832d0c21 0x32fe56785f2997b 0x1062284c7e90a11)))) (q (q (q (w 0x2f923f4c5cb0b9a 0x111c35d4be58a5e 0x2b3c2f74cc18d7a 0x331617f833c9987) (w 0x331e17f86eb0da9 0x198a664c48b08e1 0x1172665c67908c6 0x16625284a100b2)) (q (w 0x2ae2250c4c90be5 0x1d544094ab98d26 0x3336421872e9027 0xf8c667cad10bdd) (w 0x3286650880899a3 0x21c669c4510945 0x335e36e86d499ab 0x33661cb83c104c1))) (q (q (w 0x2b7a66dc3b90729 0x16ac2f74cdd873e 0x338656d818c99bf 0x338e22284491571) (w 0x339612d814f0729 0x339e2c780e90a25 0x1a42486c0eb1219 0x33a6335866304a2)) (q (w 0xed4675c2510729 0x131433986a499db 0x33be59c8cb8898b 0x4407484710b1d) (w 0xcea289cc0d0a26 0x182c66b4cf1860a 0x328e651818c8c17 0x17c266bc7551065))))) (q (q (q (q (w 0x16ec20c4cf38b56 0x125465345bf8b7e 0x1c82653c6630cd6 0x1e6c1224cf58dba) (w 0x1f645844cf78f12 0xd7c1f74b0980b2 0x16ac1d28ac899f3 0xcfc190830e9593)) (q (w 0x150c3914cfb8682 0x33fe31b841899fb 0x17ae2d185450bd5 0x34062b2855f0831) (w 0x28c2681c7dd08b9 0x1ae2518c52f091e 0x339c2c44d058cf2 0x341e1b8872699cf))) (q (q (w 0x46606281190321 0xf92684c3a107c5 0xd643904d0b8742 0xf043a04d0d8dde) (w 0xef439f4d0f8cfe 0x39c1864d118dde 0x1c8a186c391072a 0xbec1c94d1386b2)) (q (w 0xcb43794d158776 0x19fc1e887409a2f 0x346e376871e9a33 0x1aaa68ec3630e4d) (w 0x7cc3794c3d987a 0x13ac55c4d1f8c82 0x348634487409573 0x3412691c3a115bd)))) (q (q (q (w 0x130435e4d0589d6 0x344e3738d129a4b 0xe425bacb750e5d 0x1b6a693c30504a2) (w 0x2bf462b4d298a1a 0x1a1c16f86c09a57 0x34be34f87489a5b 0x1622528c30514a1)) (q (w 0x1062698c4950916 0x152c2f94d33891e 0x34de18283929a6b 0x1b5a658c4c91961) (w 0x1cf269cc6e70602 0x1a0c62b4d3b8d0a 0x34f62858afd0832 0x31ae3698c6b0da9))) (q (q (w 0x312269fc3b507dd 0xe943634d41860a 0x350e11886408d8f 0xc26a2c6790831) (w 0x29aa018c4b50882 0x9fc12e4d478a4e 0x103c3768bd49a93 0x353629584189a97)) (q (w 0x1cf26a7c63916ad 0x32d420c4d518cfe 0x2bf465b8418996b 0x354e2e986a8996f) (w 0x12ea6aac5bf0b1d 0x14bc6a34d5780d6 0x356636f872e9a8f 0x356e15e82c10ea9)))))) (q (q (q (q (q (w 0x2a82083c1070321 0xab43534d5d8626 0x357e39083ef0c5e 0x20c63e588310dc1) (w 0x1b825e3c489178d 0x57c6144cd799ae 0x358e23584ba9ac3 0x2f7a6b2c6e50da5)) (q (w 0x1d22531c30514c6 0x136c5ca4d678d2a 0x138431b8b04972b 0x10626b4c6950832) (w 0x35ae33b8ce317ca 0xe5a6b6c22f0d7d 0x15242f943098612 0x104c3418cbc9adf))) (q (q (w 0x35c6209868c997b 0x1aaa6b9c5df0e91 0x135c5488d758ba6 0x35e621584bc9aef) (w 0xe0a6bdc6310d55 0x4040c84ae395c6 0x35fe178833a9afb 0x1c8a6c0c6e318d5)) (q (w 0x19f439d4d838dde 0x1cec38b86b89b0b 0xa0c39e4d878d06 0x362e15683ee9b13) (w 0x1c846c6c5310de5 0x135c6a98a909b1f 0x36462d58ccc9aa7 0x17ca6c9c0e10225)))) (q (q (q (w 0x4ec2b74d759aea 0x365e31786aa9b2b 0x366601980e503bd 0x2b7a691c5991a45) (w 0x14843c94d9b8b32 0x5d411082710902 0x8e414a427182ee 0x129429c85f28a43)) (q (w 0x30ee2d58c3a8f27 0x36761d785ab15bd 0x25226cfc7071285 0x1c044a1494986a2) (w 0x95c1cb4da1928e 0x36961cf83e49b47 0x369e2cc8ad31a15 0xa9a6d4c3a50e61))) (q (q (w 0x30c46854dab8472 0x36b612d83969863 0x1d4a6d7c7591781 0x1cba6d8c13d027e) (w 0x36ce1d483e3063e 0x36d61d08ab31a15 0xf8a6dbc59b19b9 0x2d0a6dcc39b0696)) (q (w 0x4c4754b4389da 0xe526ddc941002e 0x346dd4dbd82a6 0x14c429386d29b77) (w 0x370612c80749b7f 0xa9a6e1c2b71b4d 0x2a425f4dc5859a 0x372629385109b8f))))) (q (q (q (q (w 0x372e61082150555 0x2a826e6c3230e7d 0x2e1c1554dcf81ba 0x3a42c44b878552) (w 0x34145e64dd18b1e 0x2b1c3964d058aba 0x11442534dd38be6 0x375e2938c3e9bab)) (q (w 0x11ba6ecc3010721 0x376e33586650916 0x36ea6eecb370945 0x2a7c69449419282) (w 0x1b52475c93711d6 0xe4249bc3010dce 0x1af26ddc39501ce 0x4dc0c74ddf8502))) (q (q (w 0x1cc41788b969bc3 0x212c3db8bbe972f 0x2bf42c647b7874a 0x37960ff82969bc7) (w 0x17d626b85f5177d 0x2f465e88d1f17a9 0x1aa268fc7a51bc9 0x1e9414a4de78cda)) (q (w 0x90c53f4de98472 0x121c27b4a7f9782 0x37b607181e29bd7 0x164c2c785291a65) (w 0x9ae1358b7c9a67 0x36be1628daf1a15 0xaaa6f7c697054d 0x2f226f8c1e103be)))) (q (q (q (w 0x1aea5e4c3fb07fa 0x2e241c14df384fe 0x37de62d89ee9beb 0x198a6fccb8906fd) (w 0x34ca6a4c66b1a92 0x10fe25f84bb087e 0x7cc114830f0679 0x2df26fdccfb16ae)) (q (w 0x173a100c2070402 0x1cfc39e8dfd892a 0x38062d587b69bff 0x1a9a701c2bb10b1) (w 0x1c8c31786dd1706 0x2d8c5054b838e4e 0x1b742a1871e9c0b 0x38263d282929c0f))) (q (q (w 0xa4a705c3270e79 0x1d9c03e4a419482 0x1a4c6a4407d800e 0x345e39b8d168ecf) (w 0x383613f828900e9 0x342a6fccdf90531 0x37a44044e0f856e 0x52c2e0858e9bd3)) (q (w 0x336666c83928297 0xdfc6bfc1ff1afd 0x38463d2875d0526 0xcfc19d81111bd9) (w 0x385636b89f29c27 0x378e20c850b1bc5 0x138458284430979 0x89c5c74e178d2a))))))) (q (q (q (q (q (q (w 0x4445ab81f303e2 0x351270cc33d0676 0x31e46354d4596ce 0x110c5a34c798dc6) (w 0x386e337872c8887 0x2df270ec441168d 0x5d203cc07900f6 0x201203dc13901e2)) (q (w 0x18dc35c41398dc6 0xc2a710c6951c3f 0x12241918669070e 0x388e33e873b0e7a) (w 0x1cf42bd83870cd1 0x1ce45d1457b8e76 0x19ac3a3858e9747 0x194c2c087489c4b))) (q (q (w 0x1cfc1c48e249c4f 0x15d439f4ba39746 0x2e8c32a83870e92 0x1c84551857b1c4e) (w 0xffc20c844918d6 0x1b5436980eb1c46 0x31aa5d1cdbf0dc6 0x7ec310830b0af6)) (q (w 0x1b4c0758dbf1746 0x1cf22bdc6e30daa 0x187c429867f0782 0x2fcc38f8aa30642) (w 0xffc075857b0e46 0x15ee37186d50da6 0x2a8e332848b0cd5 0x25b45d1c70712e9)))) (q (q (q (w 0x38963838a129c47 0x26c4284e27939e 0x23442f4e298122 0x26da715ce2911a2) (w 0x1292716c9390e12 0x13343554e2f8842 0x209e26488269c63 0x37762648ddd0be5)) (q (w 0x27ea719c3af1165 0x1c2449d4e358e12 0x1c2c4a14e378e0e 0x1a9a71bce371396) (w 0x4d44564e3996d2 0x22ea71dc95111a2 0x38f64b088e1026a 0x38fe349867b0cc9))) (q (q (w 0x26da720c4c90945 0x39164d68e438e0e 0x1c92723ce411359 0x2332724c445088e) (w 0x1f42725c96b0136 0x39365038013001a 0x393e16782c90019 0x23ba728c27b04c5)) (q (w 0x394e4ad8013001a 0xa9272ac15b072d 0x4c00681e103be 0x1a46544e5783fa) (w 0x3092654c2a7054a 0x5c7294e598a0a 0x396e0fe81e09ca7 0x32a272ec1570729))))) (q (q (q (q (w 0x5c72b4e5f9b76 0x397e72f83949caf 0x4c3e64e618492 0x236c00b88db001a) (w 0x1cf429986109cc7 0x4c00b88f09ccb 0xd02733c973001a 0x1bd2734c211021a)) (q (w 0xa92735c6d51326 0x12443474e6d8d2e 0xe4a737c6bb0d7e 0xe42738c39704f6) (w 0x8a41524e738652 0x39946874e75845e 0xc32732c3c10cfe 0x14a4288430d8782))) (q (q (w 0x2ece5d986109cef 0x2e1e155824d170d 0x39e61248ba50729 0x39ca73dcb3519a5) (w 0x2ecc3784e738642 0x132c26b89ba8de3 0x16642cd88c09767 0x39fe1fc86d49cfb)) (q (w 0x1aea740c4eb0d7d 0x29400d4e838cee 0x11c2742c0ab0146 0x17ca743c59317f2) (w 0x3a2e2a18e898996 0xc9205bc0b70345 0x16ac4f34e8d8cbe 0xc92747ce7d1162)))) (q (q (q (w 0x1b8c39e4e918d26 0x8243c8880e9d27 0x3a5e24a868c9d2b 0x7f274cc3bd0721) (w 0x1a6c53c4e9b859e 0x3a7612b866a94f3 0x1752646c6dd1919 0x2daa74fc40d081e)) (q (w 0x19bc46f4b6b9d1e 0x1cf474b873e9d43 0xb401982a89d2f 0xcfc19d8ded0e8e) (w 0x2bb457e85ce9d47 0x3a9629987e9091e 0x5c309824d1c7d 0x318217ec30705fa))) (q (q (w 0x3a9e39087230892 0x14c42078c610e4d 0x13f2754cea70de6 0x13da27dc4fb081a) (w 0x1bc1c944fd8826 0x3aae193832d1832 0x3ab6154806b04c5 0x8bc11481f11cea)) (q (w 0x3ac636686129d5f 0xfba6dec3c31b79 0x1c0c4714eb38772 0x10f400f803c9d6b) (w 0x132c06285f3094a 0x19dc65d8b9e803f 0x32ee24785ce807b 0x3a9639e8ea50e81)))))) (q (q (q (q (q (w 0x1cf275bc07102c1 0x3aca75cc6ef077a 0x13ac3044ebb86de 0x3afe38388d29d7b) (w 0x11542b84ec191ba 0x3b1627884189d87 0xe0a763c70711b9 0x294c3d7829500aa)) (q (w 0x90c32540558486 0x3b2656b82968c97 0x1d02765c2ad0199 0x119c25d4ecd8b2a) (w 0x12dc3a384b89d9f 0x12e634a86be896f 0xf5e1eb81f707b1 0x1d121ecc35f1a7d))) (q (q (w 0x19023a2c7e907a2 0xd7c3934ed18d2a 0x27ac2a48e049da7 0x15242a7888e9dab) (w 0x22742a589f48a9f 0x1564445454f8a9e 0x3ac1874ed7938a 0x37ba76cc3270d9e)) (q (w 0x37be22386410d6e 0x13e6207841309f1 0x153e2a78ed713a5 0x3b5e444854b1359) (w 0xcf276dc3270675 0x11340664edd9db2 0xb241e583ee9dbf 0x1ae03582a49dc3)))) (q (q (q (w 0xcfc19d80e3061d 0x3b9634d87489dc7 0x214445084d719e5 0x2aa2773c1c30372) (w 0x1ac1544aa984b2 0x128c62c88de80d7 0x38ac2658a9b052a 0x231e463885111a2)) (q (w 0x316617182dd1cc5 0x39bc39085311a89 0x8b41544d458e4e 0x103470b4ee98462) (w 0x39be31c8e6e9c2f 0x3bae2a187270a9d 0x1c7a776c59518ad 0x188c20b861f0ace))) (q (q (w 0x16345b54eef8822 0xc1044ef18b2a 0x203c40887910f1a 0xe30b821f0c6a) (w 0x1e4617182dd1281 0x3bc17886dd065d 0x2c040ba83810e5e 0x3be1d2877715ca)) (q (w 0x203e04d84c91835 0x159a408c39f15a9 0xfe2779c40d0826 0xffc6cc43f98802) (w 0x345e2998d169b33 0x332a630c61f18c1 0x1a6c58c4ccb8d26 0x52e2f0814a9633))))) (q (q (q (q (w 0x34b25e3c3fd178d 0x5c4294d2d89da 0x3bd62ef8c5a90a7 0x3a0a710c4e11c41) (w 0x7dc7324e838d26 0x2aa634d8aa89ccb 0x31a2606caf31819 0xfdc2844b5596aa)) (q (w 0x142620b8d4a87ef 0x34f230dc61b1061 0x1a4c682483187fe 0x341634e8dca98d3) (w 0x3a9a699cbb51a65 0x7e43a24d3d96c6 0x352e0f88e6e8e8b 0x246262fc5db18bd))) (q (q (w 0x177c21f4919881a 0x8060eb8200887f 0x2ea289caf30a25 0x11ba05cc0b90012) (w 0x2ee331866500e6 0x2462429c1fd10a5 0x6bc77349198bbe 0x39be13f868c9b97)) (q (w 0x108426580910949 0x394e4ad8e529d4f 0x1bde4c986f70da9 0x586004800b02c1) (w 0x2dd2773ca8f12a5 0x39441514ef7875e 0x32460048c909ca3 0xfba77cc467087d)))) (q (q (q (w 0x132c43a4b7196e2 0x132c4564efb9382 0x9fc1314efd909e 0xfba77fc2a500d6) (w 0x3c0e72b8f0186aa 0x2f72782cbcd190d 0x43c6004f0788aa 0x3c2e243846e9e13)) (q (w 0x22bc4e28ac913a9 0x3c3e073830e9e1b 0x3c46187800b16ad 0x3c4e30f86210d75) (w 0x2efa78ac02d067d 0xcfa78bc8011602 0xc9c7874f198336 0x1d32787c1a3067a))) (q (q (w 0x7f40ef4f1b80e6 0x3b8c6df85669e3b 0xfe469e864103e6 0xcfa78fc7210892) (w 0x1bc6544f219a7a 0x235c0e488509e47 0x3c2678480169e4b 0x2452793c5e10e91)) (q (w 0x245600a8de315fa 0x1994331807304b9 0x204e40986349bc7 0x77a794c2271dc5) (w 0x37c2795ce130422 0x3caa796c10f0222 0xcb43904f099e12 0x219426689b09e5f))))))))) (q (q (q (q (q (q (q (q (w 0x3cce2e4873e9e63 0xcea79ac2ff0675 0x3cde17f86e71a7a 0x2a8e3328aa30d21) (w 0x4c79cc0171be1 0xb2416781fd1c9e 0x4c00b880a9e77 0x1d3279eca0b001a)) (q (w 0x354a79fc00908d6 0x3840b14f418cde 0x3d161268e6c9e87 0x2ba665c8ae90e5d) (w 0x163a7a3c44d0099 0x13940e64f498bb2 0xecc72b4f4b89d2 0xb741ec4f4d876a))) (q (q (w 0x231646283929e9f 0x3d461d981f716c2 0x32ea5d6c2e31759 0x58a65dc6bd0dd2) (w 0xe4c1c8890d049e 0x39ae1828e6a921b 0x1b5a7a9c6070d81 0x1d02486c305121a)) (q (w 0xc9437b4f558d0a 0x34ea7acc3051eaf 0xe427adc6850de2 0x89c6784f5d84fe) (w 0x1b7c5074f5f9a82 0x79236fca0b140e 0x18740068013002e 0x3d8e17d88529ec3)))) (q (q (q (w 0x4c7b2c01703bd 0xb2469f4f6783fa 0x2d8414d83ee9ed3 0x1e2c3dc4b618766) (w 0x1ee616783ee8f17 0x36ec1ca807102c5 0xc41fd84b49ed7 0xfee34e8b328063)) (q (w 0x12d612b869b1cbd 0x10041fe840919d1 0x3c407980789667 0x1d4a674c17702ea) (w 0x310a098c1330262 0xb641534f179e2e 0x2f027b7c6971edb 0xefc7b14f7196d2))) (q (q (w 0x19a27b9c397072a 0xb847b14f758c26 0x6f44284f7785b6 0x3dee18283909ef3) (w 0xcf27becf631891 0x3dfe1828cf10066 0xcc1078f630679 0x3e0e19586d49f03)) (q (w 0x39927c2c6f10e79 0x39961da82511ef6 0x14427c3c3990721 0x35c43084f898afa) (w 0x3daa6b8ce971f0a 0x543e64f8b8afe 0x14bc3914f8d801e 0xbc78a4f8f8dda))))) (q (q (q (q (w 0x111c22287269e2b 0x10ae21584b69f23 0x1bca7c9c5630225 0x2e927cac30505f6) (w 0x3e5e1c8839700d2 0x1a9a7ccc0e10679 0xa0c7c24f9b8cda 0xa0c3324f9d9ae2)) (q (w 0xaec4284f9f9546 0x3e8e4118bc09f43 0x3b4c19f81250225 0x33e47b18231044e) (w 0x440894fa58726 0x15bc646872e9f4f 0x17bc5638d58991b 0x363e6c78ed2958f))) (q (q (w 0x36343934fa98c72 0x39d47b04fab8e42 0xd8c7b04e759ce6 0x2aec1f04fad86b2) (w 0x4c00b887c9577 0x21f6449800d1126 0x1cfa7d7c53f0321 0x15145304c0b9816)) (q (w 0x120c13a8223087a 0xf941f385f30be2 0x1ef43ff80c3018a 0x88e3c18a3d0ed6) (w 0x5c009800d1041 0x82c19f427593fe 0x189c718443d86c2 0x50c3c18b4116d2)))) (q (q (q (w 0x120e04784cd152e 0x7824ffc2491b75 0x1bda6ddc017001a 0x3ec61af835b1ec2) (w 0x5c009800d11f1 0x8341524fb3936a 0x3012106c2e30d2e 0x25444688e3b011a)) (q (w 0x1afc34184f69f6b 0x81449c4fb78d76 0x3c0ff8e13136e 0x3cc0788b7c840b) (w 0xa6404480bf02e6 0x1ecc3da87a10ef2 0x1b02044c2b10706 0x3a0c2388683090e))) (q (q (w 0x1cdc72486c0817f 0x17842c7873915fa 0x224097813b135e 0x3ed40d78889040a) (w 0x26cc47b89b510be 0xf3445683991302 0x3c05f836f042e 0x8344938243003a)) (q (w 0x18e474189b904c6 0xf2c1e38fb305c6 0x38b2044c3b912a2 0x4bc6fa40bf841e) (w 0x1d1c10281a30526 0xf340448fb71f6a 0x217c02280270052 0x90c05f82370082)))))) (q (q (q (q (q (w 0x98c106892712a2 0xe641dc8e831372 0x23e431c836f05c6 0x9e1e583c71f66) (w 0xf3401381b51f69 0x2fc11b804110be 0x83449389510486 0xee474189b904c6)) (q (w 0x18e41b782e30732 0xf2c1e38fb311f2 0x1c8439a86ba804f 0x10617183ee8053) (w 0xa2c0c180c90105 0x1a1413286bd0e82 0xff420481fd1a92 0x3a9435e4045802a))) (q (q (w 0x184c02284190d06 0x11637186ef0dda 0x20e39e86b50e41 0x2260488455182d) (w 0x2fe3e887010f9d 0x384c19f810d0399 0x3c609a88b08193 0x2572079c18f152e)) (q (w 0xfba0b9c9630e02 0xcec3c840838106 0xb740fe81df0e0a 0x5c009800d1c9a) (w 0x188c37186ef10a6 0xfbc16e80410106 0x20e3178cf48083 0x214c59687051c99)))) (q (q (q (w 0x1c3c70280171ec2 0x60e02083c70796 0x77c0c1833b1281 0x4c4298017001a) (w 0xf2c0fe870f1c0a 0x272a0c1c041078e 0x22e2102c9d10e02 0xe04121820d826a)) (q (w 0x3cc3bf8ae506fe 0x143c07682f102e6 0x49c76081651c56 0x13b42b381af024a) (w 0x3e446e8892d0832 0x2e5453887470d2e 0x1bb460a86c109d6 0x1c9c39b87350dc6))) (q (q (w 0xee41cc80190e42 0x18e474181f5079a 0x3b60c182e30082 0x2732158c6e30e41) (w 0x21b450889ef1d4e 0x1e843f182990486 0x9c0b980f30f06 0xac4076816500ea)) (q (w 0xf2c12f8deb1d82 0x24b471580b91d06 0x13dc24983b90d2e 0x8dc0ff86c11f22) (w 0x1cd460a87270256 0x1041e681cd0e42 0x9e0c1863905c6 0x9c5d587471741))))) (q (q (q (q (w 0x3e446f584f70812 0x1c8439a8c150d82 0x18e415880ed03ea 0x9e020818305c6) (w 0x10401386950051 0x9e0c1863905c6 0x21644a8859b0111 0x257c453895712aa)) (q (w 0x278c30689dc8053 0x20541c1864f0276 0x22640487ff0eba 0x226044859b0bd9) (w 0x2842095c62d0949 0x1c9a0b2ca1d0e02 0x1bb43608f910ace 0x9c0d787210e6a))) (q (q (w 0x60c31c82e30082 0x3e442768418804f 0x10439a86ed0d82 0x60c31c82e303ea) (w 0x3a0c4cd872102e7 0x60c1718639004e 0x3c60a180f088e3 0x143e0c186390e41)) (q (w 0x11542a182430111 0x201c4828727125a 0x303447c890111de 0x1d1c34b86950982) (w 0x3c1ff80150812 0x1cd40b98c150d82 0x9c238850f0e6e 0x3a0c1e683b90732)))) (q (q (q (w 0xac407682e30082 0x3d4a013c1830c72 0x9c39087270e6a 0x1040c182e30c72) (w 0x1c7c300873a804f 0x188c37684ea8083 0x2502020c6c10082 0x343e8835f0e0a)) (q (w 0x214c5968013002e 0xda43428f610c42 0x1f3a044c02706de 0xdbc1af89410e12) (w 0x2502076c02706d2 0xdbc0b9c35f0e12 0x344fd802706d2 0x9c1b7836901da))) (q (q (w 0x3b471a801281db 0xda41b7835f1282 0x5cc4fd40ed804e 0xda41b780ed002e) (w 0x1a5c49640ed804e 0x1c0c3838a1482e7 0x1c143848a148307 0x9c1af836f9b42)) (q (w 0x22407683cb1d26 0x3b638489ca8113 0x4c00b800d1209 0x143e37c889a88e3) (w 0x17b609d81431141 0x254a300c137114d 0x1ce644088cb0202 0x1e4614a8a85152d))))))) (q (q (q (q (q (q (w 0xa52238c9eb08e1 0x343e747d19622 0x249e4fd8013002e 0x128a4a0c0171c99) (w 0x237a4cdc29515ae 0x2c46121886d011a 0xa23c8c08d0f21 0x21642f389510996)) (q (w 0x2df60468a968053 0x238c3c8c2430f21 0x12e260aca1d10e2 0x26c52b4c1789d2) (w 0xadc1f24cf59886 0x26c2534d4990ca 0xae41f244218842 0x37467c0833e9b43))) (q (q (w 0xdfc1c0805b0489 0x38b624c86909beb 0x18d6314821f0c69 0xab414d82931259) (w 0xcea71ac1ff0472 0x29340ef4e4986be 0xcf4019832d1d56 0x3d4e193832b0676)) (q (w 0x311e1958327188d 0x6427dac09b1579 0x1b9c4fa4fb98136 0x24fc38286ff13e6) (w 0x2345a946ff988e 0x1eac4194705856e 0x1eae18c82f90dc2 0x1cbc2f786dd19f9)))) (q (q (q (w 0x188c30f871e988f 0x2ef442a897899fb 0x2ef6337864a90ab 0xe44199c3330549) (w 0xffc2058b549f77 0x93c7bd4b558802 0x16845744fbd876a 0xc1436b4ae9875e)) (q (w 0x3f060358e129f7f 0x3f0e1fc865f04c1 0x2f3a7b6c0a31ed9 0x2b8c2b84bcf83ee) (w 0x1a642ef8ece95c7 0x275479988ae9d9f 0x63a799c3a1073e 0x2344694fc5811a))) (q (q (w 0xea61d483ac9f8f 0x20ca1d6c1bf115d 0x15c1234fc99ab6 0xb2c16888fc848f) (w 0x168c18f861a9f97 0x2efc39683e30b4e 0x168c3e94fcd8cde 0x147c30d4fcf8b4e)) (q (w 0xc7c7e486e09fa3 0x2c042f8872d0b46 0x1a944158825159e 0x20ae236866a904b) (w 0x91e1498247052d 0x23f22aac5551855 0x43419f4c2b85fe 0x3f4e0af8acc9f93))))) (q (q (q (q (w 0xb147eac1bf10c1 0x1a9421d85f29faf 0x26c46944d389a6 0x3f6e10588fc9fb3) (w 0x169c2d184c908b1 0x9547cb44598b32 0x3f76076893a9f2f 0x2efc5e084d308b1)) (q (w 0x1f0c5808b69159e 0x19bc1f287bf0f82 0x134e0a68acc88b3 0xa9a7efc50b0831) (w 0x313c36d4fe184b2 0x6f44574fe3860e 0x3f9e2cc85f09fcb 0x22ba7f4c0a9054d))) (q (q (w 0xedc5df8feb8b56 0x50c4694fed8732 0x63a7f8c9c31fdf 0x3fd64698ff38136) (w 0x330a7fbc2110551 0x1cbc5ba88470e2a 0x1c4c3888cd09987 0x11a425d47119986)) (q (w 0x119c3074713813e 0x334633c86bc9987 0x22ba7fcc5630e45 0xb3447e4ffb826a) (w 0x118c3334ffd85a6 0x1e6c6fa4fff8cf2 0x381c2f94df58f12 0x20cc3704e078c5e)))) (q (q (q (w 0x400e0d58be6a003 0x2182802c2c51c61 0x1b7470d50078366 0x1b6c4c98510a013) (w 0x1cc43238570a017 0x403e0d588aea01b 0x10dc30d50118b42 0x2ce464645198a32)) (q (w 0xf2447e4c8d9602 0x273c80489cca027 0x261c34b869b1cfe 0xe0c0438daaa013) (w 0x6f44304dab831e 0x405e26c8918a02b 0x406653b875d1b55 0x64a809c3c52025))) (q (q (w 0x1c8a80dc38315ce 0x3f9a80ec6e706d2 0x36bc4e64fe789ae 0x1a7434d89cf1766) (w 0x10dc3e4501f8d2e 0x14429280d10042 0x17bc2f8872f0902 0x5dc0ba818f031a)) (q (w 0x1de43ad8acf1082 0x16ac1c087b50f5e 0x3382010c3a5026a 0x2caa028c1430b32) (w 0x23f2068c3230642 0x36aa190c3cf07a2 0x3b323bcca3d0f5e 0x2b3c35485f10cda)))))) (q (q (q (q (q (w 0x1f263e087c316d2 0x1f4a766ce93146d 0x112432045518aa2 0x2bf2811c7232043) (w 0x19fc47e50259982 0x40a62ba86d6a04f 0x4bc0a1858f1385 0x40b64918608a057)) (q (w 0x23f2817c59b1b29 0x21c15350318dde 0x18e46808726a067 0x23f281ac3730d06) (w 0x4d41c050378d0a 0x2f4e1438bd2a073 0x1d22740c6371d01 0x204281dc6e31cfe))) (q (q (w 0x2f4c62b503d8b36 0x1b8c39f4bd3a076 0x1a5c7418eaea07f 0x30d435e4eaf8466) (w 0x3abe7579036a083 0x2e1281bc3cb11f9 0xadc80350438cda 0x2d9c24a8418a08b)) (q (w 0x182c39650478d7a 0xaec80a460b8c96 0x412e2cc872ea093 0x413631783430561) (w 0x40da827c6ed1729 0x119c7235037878e 0x264465a4e4788a2 0xc2a828c40f0826)))) (q (q (q (w 0x1ba439f430b81d6 0x19dc34986bca0a7 0x273c43084f320ab 0x415e15682b9056e) (w 0x3f5282cc1b311a5 0x14bc823505b856e 0x40fc2e488aea08f 0x403a82ec399073e)) (q (w 0x2a1414a500f873e 0x16640a18c8ca0bf 0x64404c8db0a0c3 0x11545715063831a) (w 0x419e37c89d2a0cb 0x2742834c1a51fd5 0x419c4e8506b8df2 0x50c57a9060a0cf))) (q (q (w 0x2c04806838295eb 0x1ef43df87af0fe6 0x1efc3d78af4a01b 0x11e428c4af58f7a) (w 0x17c439787311b66 0x2124633856f0bde 0xab480c87f91012 0x16640a18af51a16)) (q (w 0x1a7459485df1386 0x254c4ea83a1130a 0x27143618a350e1e 0x1cb47038c2688f3) (w 0x1f0c5808b69159e 0x146626487bf0f82 0x3f342a18cbf108d 0x209431786330e4e))))) (q (q (q (q (w 0x14641f18d0b0686 0x273c4e684c90cde 0x1d2434b869b1396 0xe8447d89c7130a) (w 0x28d4387895313aa 0x11e44d689c50d86 0x218416c86bc908f 0x273c26084cb0cda)) (q (w 0x2c0462185f10e62 0x2ca63e18acf0f7e 0xa9c33384c119a9 0xb3433d824d0d7a) (w 0xd641b188fc997f 0x21847458d1299ab 0x381e16982d911fa 0x1cb447e83110c35))) (q (q (w 0x1af435f866d0c72 0x1c3c4c284c1098e 0x1c9c31c88fc9d17 0x17cc2a18fcd9a26) (w 0x32fc66a8e071d16 0x2c043de8b350d86 0x169c3e18acf0f7e 0x2c22745cb290b46)) (q (w 0x391a319c6330c4e 0x41b61538667010e 0x93466a87851d45 0x1d1c4c38aa920da) (w 0x18cc202878ea0df 0x41bc15686ab0876 0x14642f9866d0a86 0x191474589cf0992)))) (q (q (q (w 0x1c3c19889c7130a 0x1ef459a85690d86 0x1f0c56787c116d2 0x1d1c59485a30b4e) (w 0x1e3e1668e06880b 0x36c407f81b71115 0x132c7e7886120c6 0x23ec4e38985098e)) (q (w 0x36c2703c5ab115e 0x155c7e7906301fe 0x23c632833c9d17 0x13b42c888611db2) (w 0x106433686bd090e 0x1b7437286370e5a 0x222c1b287230e4e 0x381c2f985431d16))) (q (q (w 0x26143c78dab025e 0x261c47d89c9138e 0x1ef43d78a3d1fba 0x1f0c56787bf1602) (w 0x1e3e4a98b290b2a 0x1e3c4e7866f0a31 0xf8c202c405139a 0x28d44a989d50742)) (q (w 0x11e44d689c51fba 0x3f723c7c8470e8e 0x318a202c747080a 0x18dc20c88fd0a16) (w 0x1afc33d86790c72 0x19e64c389c90d7a 0x118c6d5c24d0ccd 0x18e4359841911fa)))))))) (q (q (q (q (q (q (q (w 0x344c39187270dca 0x381e7c889871392 0x36cc1398aa11be9 0x37d668583a10e62) (w 0x107c02cc7d900b1 0x9cc33a881f103a 0x107c02c882e8ceb 0x1cb418f861b0dc2)) (q (w 0x37d42d385a30cea 0x406459a8b01027a 0x20243ff88010eba 0x130470385430be6) (w 0x271c4c286450cf2 0x1b0c387833111f6 0x15a43a38fdd051a 0xd0c35089cb0442))) (q (q (w 0x101468582ad0f1e 0xe8423c89ad108e 0x28d44a989c513aa 0x1e1437284ee80b3) (w 0x1a1c615431f8e46 0x36fc38b84190daa 0x1afc77f8637063e 0x3f744c389c90d7a)) (q (w 0x36c41898c06863f 0x129420f8fcf0eaa 0x164220fc08f0116 0x64409780fb1dba) (w 0x107c3f38a772032 0x121c2768861011e 0x23f437282670832 0x16542a18d130e46)))) (q (q (q (w 0x271c4c285f10be6 0x8844c388fb1392 0xc9418f8f910982 0xab402c8d4b1396) (w 0x11e44d684051a16 0x254c4e289d50742 0xd0c7ee88470e8e 0xb1a277ca350f1e)) (q (w 0x1e243a887a70116 0x1cc46d9867103d2 0x1b946df8722858f 0x218427684190ce3) (w 0x314447e8267083e 0x2c0409f813d058e 0x1ffc4009019166a 0x13047c884ef1012))) (q (q (w 0x27346a58325063e 0x261435089cb00b2 0x261c47d89c9138e 0xd0c3a38fdd051a) (w 0x10146858221055a 0x28d423c89ad108e 0x254c4e289d50742 0x1fc42ad40598f1e)) (q (w 0x40642188e8b0f1a 0x3a8c3f38c6114ee 0x20943368aa920de 0x168c2a187270c5e) (w 0x26142f885f30b4e 0x1c3c4c388fb138e 0xd0c3a38fdd0d86 0x101468582ad0f1e))))) (q (q (q (q (w 0x27541d08a35108e 0x1644e784c912a6 0xb1e23c89ad138a 0x41b4751824d1fb5) (w 0xc7e3a389871552 0x309c041c0830e59 0x2da4580831f0cda 0x1ffc4018801166a)) (q (w 0x101468582ad058e 0xe8423c89ad108e 0x273c4a989c513aa 0xd0c51a80591e6e) (w 0x374a163cfdd0f1e 0x1c9c39085430dba 0x273433788250c5e 0x1644e784c9058e))) (q (q (w 0x1e3c1a184051a16 0x11e44d688470bca 0x27541d088fb138e 0x1b0c51a870f12a6) (w 0xa4a02cc9c511a6 0x4f455082010566 0xdfc1c18313027e 0x90c1d08a530f5e)) (q (w 0x9e414186668403 0x15422c864c858f 0x1ef440a82430cde 0x1561d082b907ca) (w 0x273c02a8c5b1399 0x27544e389851ace 0x16449489c512a6 0x19b45cb8c48863f)))) (q (q (q (w 0x13a460b86bd0c72 0xab415c8861139e 0xf8c6858e0f0686 0x270c2cc814315ea) (w 0xe8418f87470bbe 0x3f7451a895313aa 0x16449489c511a6 0x146c06e87aa863f)) (q (w 0x2c041c0856f0e5e 0x2a5c3bf8ae51672 0x33fa202c5990286 0x107e35e86bf0d0e) (w 0x107c22cc4ed1d89 0x314447e867108f3 0x2a3414c44ef864a 0xbc451e8a530322))) (q (q (w 0xe841f18ab70f7a 0x1c8482186c08ab7 0x1c8c0db85668c9b 0x312420c8bf91db2) (w 0x272432686390c6e 0x22bc22c8fdd130e 0x2724097813517da 0x21046028953130e)) (q (w 0x272c2ad83430402 0xabc43087491d22 0x90c5bf8b81055a 0x271c4c28c6d139a) (w 0x26b404d84051386 0x234c02c8929063e 0xe8451a870f0d86 0x3f7419889c513aa)))))) (q (q (q (q (q (w 0x1654815420192a6 0x2b3c0c78e471886 0x1f0c4e68a3d166a 0x13241f28a7f0f7a) (w 0x270c10089cf0572 0xc7c4d6809b080a 0x1b0c46980591252 0x27541d08a350e1e)) (q (w 0x254c7ee8331138a 0xb1c3168dd48403 0xcfc6d88cd50e1a 0x63c14b81ff0046) (w 0x28f45298b35139a 0x2b043de824301f6 0x261415683e516fe 0xc7c4d6809b11f6))) (q (q (w 0x1b0c46980591252 0x27541d08a350e1e 0x1d1c4a98fdd0662 0x39ec33346718402) (w 0x156c33d87bd0472 0xe841a18cd507c6 0x3f7451a895313aa 0x379419f46758136)) (q (w 0x1ef407d8a530d0f 0x1d42386c3e51582 0x7a409f813d01fe 0x29dc6dc818f0322) (w 0x17cc44588090f8a 0x1b9439185430abe 0xabc43084ed0832 0x3e4438682b70566)))) (q (q (q (w 0x261433c84c10cea 0x261c47d89c9138e 0x26b404d84051386 0x234c02c8929063e) (w 0xe8451a870f0d86 0x3f7419889c513aa 0x19c4100874712a6 0x21841a184ee8ceb)) (q (w 0x352c1218b810ab6 0x261c4e48675139a 0x24a418f89ad0136 0x275451a88d300b2) (w 0x8043a389531fba 0x391c33344ef8ce2 0x8e44e68b350cda 0x2dfc53f87bd0a32))) (q (q (w 0x273c15c84c907ca 0x270c100874709de 0xc7c4d6809b080a 0xcc446980591252) (w 0x254c4ea83a1138a 0x1b0c7ee8a350e1e 0x3cac0528fe080b3 0x342c1a182ad192e)) (q (w 0x178c4d68b2907c6 0x254c1d0898718da 0x16479389c30b32 0x8064ea89c51fba) (w 0x2b3c18fc66d2081 0xf8c16687c31866 0x27147ee834319aa 0x28d44a989d50742))))) (q (q (q (q (w 0x23f42a18d12880b 0xab416682d31a46 0x1b62277cfdd12a6 0x1b9c66283391bae) (w 0xa9c12588fd0f0a 0x2942778fc11a96 0xc942028c971e56 0x270c2cc89870402)) (q (w 0x27147ee80591e4e 0xdfa100ca3513aa 0xc6440f84058486 0x11fc28f861b03ce) (w 0x1ebc58087310e5e 0x348c3de87bf086e 0x16641d083e51b4e 0x2b3c18f873083cf))) (q (q (w 0xc663df87c31602 0x23f418fc2ff1891 0x1af435f867b0c72 0x1cbc6d98cd688ff) (w 0x106440085171602 0x130427684f10be2 0x21241788bb089df 0x27343988c490486)) (q (w 0x1afc23f866d0c72 0xf8c27783430d7a 0xacc15788610632 0x24a40f382ad056e) (w 0x3c9c4e185990402 0x23ec4e489c7130a 0x27541d089c5130e 0x1b0c51a870f12a6)))) (q (q (q (w 0x79e3508fdd00b2 0x218417282df11f9 0x8061568b7f0122 0x193c2d5849f1021) (w 0xa4c0d3862b115e 0x244529881510c2 0x27141f28b7f0f7a 0x1b0218cc2430742)) (q (w 0x1c643368d2d1d8a 0xbc44c986d50c16 0x1ebc40a8b0106fe 0x33541f187bd0f7e) (w 0xe844c389c90686 0x127e4a982431fba 0x1934277c4450acd 0x264c08586391a3a))) (q (q (w 0xdfc178833d1892 0x1ef43df87af1602 0xdfc06d8d5c8a3f 0x130c7e840db8706) (w 0x17bc6d9872f098e 0x69c457455b8be2 0x2b3c420855b0b56 0xf8c06d87b50f5e)) (q (w 0xabc430849f0a3e 0x80418c82b70566 0x26b44e589cd0486 0x3a443498c511252) (w 0x26140f386970d2a 0xe844e28331138e 0x28d4387895313aa 0x79e7ee80590d86))))))) (q (q (q (q (q (q (w 0x26b4100c5e30e91 0x23f224fcb290633 0x3a1410582a70496 0x3cdc64b8fc11e56) (w 0x342c1a182ad058a 0xe844c3849f07c6 0x16640f389cf12a6 0x28d402c8f271386)) (q (w 0x127e4ea89c51fba 0xae46d384c90631 0x3c9c4e1849f1252 0x1644ea89c512a6) (w 0x3c3218cc1e7139e 0x2184264866f034e 0x1a6c80f89ad139a 0x254c4ea89c50d3a))) (q (q (w 0xc640f389cf00b2 0x19cc2d1863280b3 0x14646218da7187a 0x1a644d689cb0992) (w 0x1f0c4e68b35159e 0xae41f280550f7a 0x261418c80591252 0x27541d089c5138e)) (q (w 0x79c4e78a3512a6 0x2c46f54059840a 0xa9c35e8cc10cce 0x79e126867b1eda) (w 0x3aa202cc05912d9 0xe0218ccd3d064e 0x1ebc523849f9956 0x50c1f287bd147a)))) (q (q (q (w 0x15d42948c3e8a33 0xbfc37586d7067a 0x156e0358ea28a3f 0x3b8a305c8fd0416) (w 0x3304752461b9fb6 0x17c42ca8c0a8c67 0xe7c1f187c3159e 0x1c642608745115e)) (q (w 0x3abc35d86bd1982 0xd0c1ac8cd51ffa 0x19c67ee8953130e 0x1fa42a18cdd115d) (w 0xf431b87230b2a 0xab47fe8d0d0dde 0x3f744a989871392 0x184c6658cb68ceb))) (q (q (w 0x150c2cd8a5f1386 0xcf407d8a6719c2 0x2b3445782fd026a 0x3a8c75282110642) (w 0x2aa466084c10c72 0x19dc33a90551d06 0x254c4c389c918da 0x2d7217ec6711fba)) (q (w 0x3ff44e5832518a2 0x144233ccfdd139e 0x36fc1838b671062 0x1b8c36a8a5f0da6) (w 0xc945ae86d99392 0x19e633c8fdd1396 0xbf64e7867105fa 0x2aa40f386391e11))))) (q (q (q (q (w 0x272433b86750d76 0x19e47ee89c5130e 0x29a433882fd11a6 0x1644b689c5139e) (w 0xbf60848acc83cf 0x122455484b108dd 0x315c1408ba50aee 0x19fc12686671d26)) (q (w 0x93433286130ce3 0x3f743a48cd50cfe 0xac42248d428ceb 0x1a845ae867994be) (w 0x11243f447459396 0x1d4652f82b1207e 0x82c69e824d2061 0x19923c4c2a9054e))) (q (q (w 0x34f414f86ef204e 0x261c5ce8ea30416 0x156a14fc7890e92 0x184c37187899a7a) (w 0x1a844c38745053e 0xa7e33a8fdd0e92 0xa0433ace9316b9 0x2ac4199478f8506)) (q (w 0x1e3c5ae86e3165a 0x272c1928fdd19aa 0x343437790228667 0x1b8c3c487488f1f) (w 0x261c3a282050f13 0xa7c19986a11fba 0x16449481e7146a 0x4d40d688d283cf)))) (q (q (q (w 0x415214fc953115e 0x17c466a84c10502 0x1f0c2a18acf14be 0xe642ca83e515be) (w 0x19dc7ee8e9318ae 0x3282199c9cb16ba 0x166c39185f10686 0xe644e186ed115e)) (q (w 0x35ac65b84190642 0x130427686391d4a 0x41547418cc110c2 0x19dc19982ad056e) (w 0x2cb2199c9871392 0x1ef45ae87af18fa 0x34ec66a44ed87ca 0x261c4e486e30ea2))) (q (q (w 0xe641cf88af16ba 0x90c7ee84ed0e8b 0xd0c55a47a792a6 0x254c59686d905e2) (w 0x254c1218b5d1fba 0xc943a287a7055a 0x254c4e58333139a 0x3352199c9c51fba)) (q (w 0x315a36cc6790502 0x2b7c35385950cda 0x297c15885430c5e 0x119c28485ce8e8b) (w 0x310c2f789ad0a86 0x2db462b84890b2a 0xd8c66a83210cfe 0x272c38089d10e8a)))))) (q (q (q (q (q (w 0x1f045b489cf1fba 0xe641f287c3159e 0xccc4e782b9138a 0x1640f3896d146a) (w 0x2da43a289d08f4f 0x1f661f287c10e02 0x22bc3f8c75116b9 0x272466a87d9073e)) (q (w 0x3f744e28953130e 0x19fc33a48119396 0x273c15c89cb1022 0x16451a87a70666) (w 0x13b233ac1e712da 0xe64276c9cb064a 0x273412182b90f4f 0x1704635481192a6))) (q (q (w 0x20763719051207e 0x13b41cf88af16ba 0x261c4e489cb064a 0x273412189cf0572) (w 0x273c33a8811103f 0x254c0f38a350666 0x193a0f3c05912da 0x3bb46214333902e)) (q (w 0x1c04567867f13a2 0xf943ec87c319aa 0xd0c3f846759fba 0xe7c3e488af07ce) (w 0x132451a86750732 0x273c4d689cb0572 0x1a6c34986991252 0x19d64a989871392)))) (q (q (q (w 0xa1c62185950e75 0x2d7466a8acf0dc6 0xe641f287d90f86 0x1d4410247d99fba) (w 0xf9c1cf8343115e 0x27243ec87c907ca 0x13244e58953130e 0x209c3368d2a8f93)) (q (w 0x31ac2a1862f0892 0x1b8c8288a5f0562 0xf3c1b1820b1dc6 0x3f744c389c90642) (w 0x3c7c39147d9939e 0xf8c1c08343053e 0x310c40487c50eba 0x40ec5e982f10b2a))) (q (q (w 0xe643ec8b5d0dc6 0xfe44a98fdd130e 0x1f2416288611396 0x19d451a869d135a) (w 0x25b44e280590e8e 0xa7e0f38697139e 0x1f264c389c91039 0x309a3ecc62f0561)) (q (w 0x1f145b483e3209a 0x310c1cf88091006 0x1f243368595115e 0xa7c1028e93207e) (w 0xfe434e89cf135a 0x271433a89530d2e 0x25b402c81e7146a 0x18e41588b5c853f))))) (q (q (q (q (w 0xc867ee832106c6 0x17bc1a1854314bd 0x2b3c3de859507c6 0x1a143da87af18ae) (w 0x331c17883d306fe 0xc845ae8399165a 0xc9427682b9139e 0x90c51a8fdd1396)) (q (w 0x27344a9829f1252 0x271402c81e70cea 0xac2190c39912da 0x3a4c69d86ad19aa) (w 0x272c40f8b5d0dc6 0x24a419089531fba 0x271433a8a35053e 0x1660f3805912da))) (q (q (w 0x79e19183290675 0xa7e2ee85d91fe1 0x32fa190ca411a15 0x14643de8cd5166a) (w 0x3f744a983a11a16 0x2f342fd8cd089db 0x1f9c65f8cd51f9a 0x272427682ad2032)) (q (w 0x25b44ea83a1130e 0x32cc4d68953053e 0x270c2ee88d3146a 0x1647ee87490bb2) (w 0x21847e5877889db 0x146424187bd06b2 0x3f744a983a11a16 0x21c66986668907)))) (q (q (q (w 0x1cb4153866d0d46 0x34f447e86dd049a 0xd0c79b855b0416 0x1f9c42487bd07c6) (w 0x261c15690190ef2 0x3f743a489530742 0x120c4e54675939e 0x270c27689cf0cea)) (q (w 0x176414f89ad11a6 0x1643a48cb30bba 0x28d44b6895313aa 0x26c54b4483840a) (w 0xd0c279847e89db 0x383c1f182ad10c2 0x2a5c51e87bd1a16 0x270c4d68b5d0136))) (q (q (w 0x17742ec85db11a6 0x1647ee89cb0e92 0x25b44a989d50742 0x11fe2418929146a) (w 0x19d614f8ff51359 0x19d2351cb7d1fa9 0x28f43a485dd0bb6 0x273c15c8d0b0f7a)) (q (w 0x1644b6895308fe 0x11fe241892913aa 0xbc4241c5a11919 0x50c3518381115e) (w 0x1b242d08d948ceb 0x19d41c088af13a2 0x273a33ac1430d46 0xd643968ffd0cde)))))))))) (q (q (q (q (w 0xab406c85190f56 0x2c042ce8a470702 0x403451e87af0ef2 0xe8419887bd0f7e) (w 0x254c0a18fdd0e1e 0x8fc1898dce8d47 0x403211fc3830702 0x2a62356c3a12022)) (q (w 0x6fc430905b011a 0x1ebc1c18135115e 0x40ca364c24314a6 0x1d6c5668a970496) (w 0x8fc36d87b5060e 0x82c47e85730a02 0x156c62887f90422 0xd0c11083252032))) (q (q (w 0x1a8c68583e3055a 0xcc44c389c70d86 0x27344a983a11fba 0x26c602423f840a) (w 0x115411f89290486 0xa7c46989c3135a 0x1d242ee85d90bb6 0x254c4ea83a100b2)) (q (w 0x11fc4e68a3512da 0x1cbc29287aa847f 0x2c041c0807b02ea 0x1ef43df87af0eee) (w 0xc1c694447f8b42 0x403c80183828d47 0x335459d477991a6 0x27243418685179a)))) (q (q (q (w 0xc9463c47c9930e 0x204622a8ba88fe3 0x31ec3f886371571 0x261c4e486e318fe) (w 0x8fc412c205103b 0x28d402c87490bb2 0x1b6466a8788905f 0x8144c38e930ce2)) (q (w 0x17643f846719fba 0x8fc4178671040a 0x19c651a80590e92 0x1c8c39386ed19fd) (w 0x1a0c3428bcd19aa 0x182a36cc9871392 0x146439182ad0dde 0x19fc33e8cd5179a))) (w 0x25b47ee89871392 0x270c2ee88d3047e 0x254c02c87490bb2 0x28cc671146a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297137347494770285183347638311),(3,14647012050793696149510),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,479173073410974450647488144720672986374158),(16,2535548817783202240660741470543901),(19,1139547611097211064),(20,38884340952089902338810253204984905775),(24,8781650097513994772682),(30,1139543212648267957),(32,626472924403067050363595538608),(34,2821383229564073103069781393953735475392266408),(37,7822338328240803946633),(40,37782510941179011878084630),(42,2535581007247792759327058047754287),(44,123158188736598),(47,128451098641342737766514699),(53,1071953480082833547),(60,16616688715103144019930474951534026758),(61,85837127803408787347546131),(62,1541626551262151097847801211600902),(65,114857140170669537115316284),(68,139104932995265),(69,12322888955985366491143),(89,4827763193918320733557128795766928),(91,4503205015900996322278172613755014),(92,927837191354318991),(93,71939794188743398680805580),(95,133050705985670),(100,4543740127570556860798074595917959),(104,1085473625216540847),(109,52174511276858908223245567086349860904),(111,116560246309013),(118,704567),(119,8458230325794783856397525666996250),(120,981870484633411611),(121,10552519480646496935950),(131,1288077325875011598),(140,5801442612927300169785577878724622),(149,12322888955985366671374),(152,123615100178952994481725446),(156,9335174031210079281335),(165,1139531115805270173),(176,837756402579759239),(178,16242262122),(179,1076465869292830766),(185,16175194158),(193,1982551),(238,194621209362531),(239,873790146729820294),(240,873792345753075846),(241,873796743799586950),(242,124804368777350),(243,103916131229862),(244,14905419600110310195234),(245,873791246241448070),(246,873793445264703622),(247,873797843311214726),(254,107214464712872),(256,15973605535),(258,1982550),(260,10847144912192706764806),(262,8633778846316015902747),(265,7121267470701444841606),(266,100066833784966),(273,3200293065054567012813739536248985118822244366),(287,1135037960867496022),(290,10994736874783114616842),(291,747805852612901954708832616486),(302,837765199746654346),(303,1053944579064430763),(304,1053937981860438154),(305,1053944578930204810),(306,1053944579064422538),(309,16616688737389691836617105506075492358),(312,25942769225122153660684405521167855167062856146970),(314,1053941280395296874),(335,1013432517476704283),(344,1139547611231748280),(355,1071985917487882413),(372,7084382987553988771984),(374,1080969475564880016),(375,2744635),(377,16616688732438838669006218255830958086),(380,11289920813158069854226),(382,6752197464743073595478),(388,1094477525197996179),(389,950361788171845811),(390,76473487157030168680571050),(391,1089973376486105234),(396,623997044361407790157951033511),(399,8965946382771740328104),(400,37781330205425513399664678),(402,1917155),(409,1878059875062857770),(419,1116976274834137143),(420,9150449786876590481433),(425,614054529363309102598229131288),(435,7121285487298574753916),(438,16644292638),(439,1982646),(468,123617277192009961460531234),(470,123704789614620),(491,1135012671898730652),(492,9187347846252058771629),(504,80273610948675),(507,282280555275775397087943393298),(508,16040878255),(509,15101190319),(514,11585037196439035723823),(527,5050916750347700426100897631043757),(528,100949106358957323512569887),(531,12027736546106405347334),(532,12027736550504451858438),(533,7674777890850203615367),(534,109413756493959),(535,13826056326),(542,824254950418882710),(543,589328375552165305186285469838),(545,15637995654),(556,8892357580805304238225),(557,12175328513094859710474),(558,12175328519691929477130),(567,981897982156300426),(568,1008905284121591904),(569,1053962173263995018),(572,5050916750347700426093199841665169),(575,436943330748090556669920906767780064477209),(577,1032515441575152628214060523546),(587,8154384215269987958920),(591,94907466065759236446699543),(592,1585329197751664719),(602,8670843516337842946223),(603,936862535504150670),(604,1085495067505451184),(610,13577366650333038239821),(617,6899789433930282745942),(622,8412670175645416308881),(629,8892357587952331268290),(630,10551947481162623344671),(631,1008925627771396248),(636,1080981022584717456),(637,1080987069898670224),(638,8265100726655300206736),(644,1139547611030290645),(647,133051108499480),(648,119860996235410),(649,599233709365916789913710870732),(650,133055538421906),(652,71939757101578474165551164),(655,76473524212669343430271157),(656,1360181098931675150),(679,136354475475033),(680,1010195645752699359689353789506),(682,1585333595798102089),(685,589326863472449989976341733542),(701,9335174031210683580598),(727,2028478672963555933725056765018140),(735,8412710713539151020189),(744,1135030266232520860),(745,3023201),(757,12987070831177098764368),(758,711654509138894875),(762,309519165923789313520106438673),(768,6862891406993494630427),(775,1085491219147604103),(776,1117027414004367540),(777,1982691),(781,599219200853962210132515717206),(793,5132046388762602327760009782853808),(794,1621361843598065703),(799,136355549880520),(800,131957033337000),(801,136355079848104),(804,13356005721448725102666),(805,13355929156955920621615),(806,7707932216373539738358353635549244),(824,8781713134163405955158),(826,4650176376867453664659022927498389809789263903),(828,9335174031211018780849),(835,91280688606964826207805454),(837,1135039063399416012),(838,1080994218401956012),(839,1135037413930401964),(840,1135039063399170220),(849,1094498968963309715),(854,53339837266733286398737637628216565786),(867,940939013525403965817992208413),(868,8377192271667757113652892941017119),(876,76473745654671820082045014),(879,1135043461781430389),(880,13724918087124272185396),(888,9150688575525389566132),(889,1135041812513849524),(890,1135043461982617785),(891,9298276039463032750258),(895,1103505066156212320),(898,2398328957001978265617),(902,455617245211614282398937899022),(904,4612231007314788229180),(905,71939277607841844432085131),(924,837756402310529047),(930,61149619872303442622764128263282851888),(933,14351864145614343323654),(934,8781650092016033448070),(935,14315123789751604543522),(936,626472924476817976968210743453),(937,15089733908562725388294),(938,15089887040847405711394),(939,1878104952422088730),(940,3023169),(941,3514655),(942,3547451),(943,1860030631871299598),(944,3350793),(945,14499591230488700059682),(947,72846451619420630209118346),(948,3318029),(949,3481873),(950,3514641),(951,3547409),(952,3547417),(955,3416349),(956,777494354791739896971133272094),(957,3547421),(958,124828527693181698831540238),(962,9187573042176412975271),(963,238054401105934),(965,11695686131284848214050),(966,14499591248083033849922),(967,76473745650139080577949864),(968,32342123247851515010080785),(969,106397794988025603334725646),(970,3219811),(972,3350823),(974,91583030719768198914498574),(976,3481903),(978,3547439),(979,5132066194592570440696529311629354),(980,3186995),(981,36272091640008663909163026),(982,783706608773414958),(983,3383611),(984,136903694680169),(987,309519165923766777377276010522),(988,869298094524981417),(989,80273610948709),(994,3547457),(995,14647165200672710262850),(996,626472924403071550114730795094),(997,14942313105852063088706),(998,711649014735487006),(999,80273610948710),(1000,1589797059895312398),(1001,15052993570294320398402),(1004,1139547611231354985),(1007,1508768004556062768),(1008,7084382990303103352984),(1009,3481935),(1010,3514703),(1012,9335079443521531822237),(1013,3383639),(1014,3449175),(1017,3383643),(1018,2842911),(1019,3514715),(1021,1139547611231568050),(1022,1080944184179867760),(1026,1099011914909311159),(1027,702641815480746012),(1029,1116972981198831736),(1031,34155733468823774910734362),(1032,109411771653779054783848495),(1033,2434149150677748454006948261855266),(1034,3383659),(1035,3416427),(1036,3481963),(1038,626472924476876546855594049622),(1039,5132066196407619836463814199959599),(1040,1053922586415644778),(1042,76473745654671270326517846),(1043,4169450606599229603919),(1044,8191291231262410662027),(1045,8781708649257690808459),(1050,136355885244595),(1051,136355885326525),(1052,1878034033922162714),(1053,16913465468),(1054,11585118278274758623261),(1055,37783211994004011390222362),(1057,209463475404888),(1058,824256598411174023),(1061,94905289007684416478355482),(1065,1026919683100868776),(1066,8855301942176215605295),(1070,1441187618846343197),(1086,810742502202212376),(1105,8892402621749313249456),(1122,70729097265498520043225259),(1123,3724635548803174591655555377533704620600590366),(1124,12215107614),(1140,1914073827399745550),(1141,601707171482019217629267410998),(1143,837749804301860922),(1144,864771402066083904),(1145,116010759078035),(1146,73450877460088965743984778),(1148,927821796849270862),(1150,98967590600790),(1152,981864992377716826),(1154,1008886590141939808),(1155,8633918497494601515146),(1156,64080595611984007657504902),(1158,332155970161831553097925803421914123976860),(1160,4169450593402942357552),(1162,626471110534659224960098320523),(1164,8781636581767243210946),(1166,1292566082363998234),(1168,1135006073687965820),(1169,8412728724089973891266),(1170,8265123215508995563547),(1171,98967590600806),(1173,67706745750898610778406958),(1174,1425454),(1175,1080959577744744497),(1176,9150422825756194070571),(1179,1121529913046163637),(1184,8929251051358054056050),(1188,9150404751430072582169),(1224,133605831188693),(1225,133605831123122),(1229,24181431311148993462222862),(1231,2951834876848101343246),(1233,2914918868503522131982),(1279,846779546028318867),(1303,8264925050529462878257),(1304,1026942225639678146),(1305,8781650092016033931406),(1306,248),(1307,2031798),(1308,16644489303),(1309,11142049619144025038865),(1310,3383583),(1311,2629919),(1312,1445681871819456550),(1313,157784281153584),(1314,9150666047626010296409),(1315,1288079525166702614),(1316,10201538584),(1317,16644833376),(1318,846779546229465235),(1319,157784281120816),(1320,1094478076094898203),(1321,3383599),(1322,2892063),(1323,194065882857486),(1324,3579064711049407283214),(1325,157786428866640),(1326,1080943082252017745),(1327,1139547611231617208),(1328,2028448957264014187371642338213922),(1329,8965959893570152480902),(1330,100617260703894),(1331,3579064711049407315990),(1332,2031702),(1333,1058466873409683663),(1334,130857723322563),(1335,100615380738099),(1336,1026940026280878283),(1337,9039913523944877555868),(1338,136355146186839),(1339,3547423),(1340,1058448728514674830),(1341,2031703),(1342,828762948495417479),(1343,309519165923712734181814820878),(1344,1441214007528063023),(1345,8855419025868775497821),(1346,2482463),(1347,16644522042),(1348,136355548889175),(1349,101167352135703),(1351,12482961466),(1352,1585329197751664657),(1353,16644571200),(1354,121),(1355,1288079525166702606),(1356,11142315338119512449038),(1357,747772005199160331514836926478),(1358,12987489700029586481232),(1359,8965991420966902775942),(1360,282280554095039643588122443794),(1361,76171182144862937689718954),(1362,109962371203209),(1363,109413085282471),(1364,1062978716488294539),(1365,1085496714558021771),(1366,166578092195854),(1367,936862535503962271),(1368,139104596893867),(1369,1445688469694529562),(1373,19647258430254539801411598),(1374,1771099121151404851214),(1375,176473696813070),(1376,2398346971950243561486),(1377,851266649557827642),(1378,869297544769192109),(1379,37783396492990289057349692),(1380,4612172460518827057181),(1381,1121530463808848073),(1382,80273610948694),(1383,3514721),(1384,2892097),(1385,176478126571600),(1386,3579082725450198777904),(1387,2744623),(1388,24181431293134594952708110),(1389,157786428899408),(1390,3121473),(1391,3579082729848245289008),(1392,2892123),(1393,27808651491857247890653210),(1394,3416379),(1395,2580767),(1396,37783211917454912755327005),(1397,1134987379708313724),(1398,9335079445721964413122),(1399,8191345281055478882458),(1400,878304192523108507),(1401,122060556427459),(1403,16980418780),(1404,105565330792512),(1405,8781442908839042203787),(1406,9335079443522806939842),(1407,2892119),(1408,3416445),(1409,1121496924475826326),(1410,76171219038350535755956428),(1411,8781582520977380950175),(1412,454634856505781752285016908601761049657410),(1413,133606032556210),(1414,16980418748),(1415,103366643826827),(1416,70727990267133884027461647),(1417,1589797059895279630),(1418,29319845686878681667256334),(1419,8781708627814328426662),(1420,1062978718233223343),(1421,3579064711052628901902),(1422,136355683762240),(1423,16241918016),(1424,133055940132951),(1425,16242180192),(1426,123157516910679),(1427,15033876576),(1429,1085473625686343855),(1430,1139547611231699122),(1431,111230030526305587991805976),(1432,2398346971951317434382),(1433,9298240007917838819515),(1434,3383631),(1435,2892111),(1436,3416411),(1437,626472924403017505269532344504),(1438,1139547611231748312),(1439,2744607),(1440,2951834874649078087697),(1441,9335137999662871871633),(1442,2951834874649078054926),(1443,13423403142),(1444,2031845),(1445,1292583126337929242),(1446,1134992872366907451),(1447,837755299443515453),(1448,8929061886975671803965),(1449,2398328957551734079502),(1450,138555110088899),(1451,95668787273862),(1452,74962293218737005824180392),(1453,8781519474430888452238),(1454,1982567),(1455,837756402579324955),(1456,58337570707452373950128295),(1457,16711983288),(1458,842274297670213779),(1459,1085498366644265136),(1460,3481969),(1461,1135030266030686301),(1462,1071985917487980717),(1463,1080987070167130256),(1464,74960522106096258035064984),(1465,1441187618644942865),(1466,4612208486566060326968),(1467,102816753819802),(1468,1445688469694595098),(1469,9335151511563212128460),(1470,10551947470166701629457),(1471,2398346971951317467150),(1473,616559428347343398083389521968),(1474,1711502556964683836),(1475,71937949244090909535092874),(1476,2580783),(1477,9298167940976341516444),(1478,175934544551992),(1479,623980117333645621126086623388),(1480,5111763965556690314089785361506460),(1481,76171218835662161023672476),(1482,8892357580805304344770),(1484,71939757236704607076925582),(1485,596759038729692485308101558416),(1486,1071985919098216587),(1487,1139544862318485724),(1488,626466576841461225469628711106),(1489,12885614656),(1490,1071960626908471438),(1491,1071952929991499918),(1493,134706416476306),(1494,1085473625686335657),(1495,139102986403949),(1496,1950091627960090666),(1497,1080977166776803345),(1498,122060489121946),(1499,1085491220020134095),(1500,1139544860908855483),(1501,71939646493174924548374592),(1502,109412398870107956040917039),(1503,14020088508102268911676),(1504,13577366650333239574576),(1505,8412728729038447247554),(1506,7084252354570109820987),(1507,1026942225639629000),(1508,113812541137055),(1509,8191291231262544814215),(1510,9187505493132019597506),(1511,1116998273120706712),(1512,623997044361407790160098787528),(1513,344407132474533776094356135877186631884956),(1514,9187577558973133029576),(1515,626471413208890032881827225804),(1516,101716503879814),(1517,824256600021844102),(1518,4612172457219889520669),(1519,1094477526070509718),(1520,1094477526070542490),(1521,869297544030929050),(1522,139104060383445),(1523,981870486445580315),(1524,9039899997201130422428),(1525,16617114724944771795730637837180223498),(1526,8966135555399117086874),(1527,1585320401323089945),(1528,1139544861244612796),(1529,136905573990569),(1530,157786428899416),(1531,3579082729845963309078),(1533,6973675491067398676618),(1534,1288077324264357913),(1535,1094498968359362743),(1536,828762948898046099),(1537,3394610777814538117142),(1540,26296350451642499535708185),(1541,139104597278893),(1542,70730351792736862400528588),(1543,1441220604597829661),(1544,100616656593031),(1545,986391685037965471),(1546,4908922527779972851095357612228655),(1548,134702725243050),(1549,3579064711049407315982),(1550,3579064710499651502097),(1551,1288061931101593622),(1552,932341341543014542),(1553,8781650092566124912779),(1554,3579082731499056414746),(1555,13577312604388730871887),(1556,8966176068551893532811),(1558,97318457368710),(1559,1022417731398590602),(1560,37782916774043986845720624),(1562,193528073035868),(1563,9187577559523492823249),(1564,194065882890262),(1565,4612122915974116999197),(1566,37783101295536166142435376),(1568,136901546549337),(1569,1585329197751697487),(1570,13577312604388260962352),(1571,940940824516322376055488479292),(1572,828762948696916136),(1573,824256049930616982),(1574,869295345343209638),(1575,950360688727310483),(1576,1121529913046130869),(1577,71939277558301698171396231),(1578,1121523865061335251),(1579,1139547611231781084),(1580,8892199937224012447774),(1581,15772401871),(1582,11584965138294637936671),(1583,71032804631083553853604034),(1584,131957033336999),(1585,1121529911972389045),(1586,157240296464398),(1587,12765561280205473407007),(1588,616566986015765833424005963970),(1589,1099011914909565140),(1590,16175161566),(1591,3579082725451138416654),(1592,1121530462735163576),(1593,29319698112943135964520465),(1594,1121530461929537689),(1595,193528878342224),(1599,76473561164708137047490754),(1600,1418702609883824188),(1601,1288072926217846801),(1602,101167352135815),(1603,1121530462130938039),(1604,1053937981860438159),(1605,2312442300053332916468614301057042),(1606,1032515441575152628765896966170),(1607,134156726722611),(1608,981886983818403975),(1609,4169319985712931749905),(1610,10551947485558790660121),(1611,1094475876803010707),(1612,9187573029531962040467),(1613,1139540462862344379),(1614,828762948696940713),(1615,1292601820317450300),(1617,3394610782210705539094),(1618,2398346976348290105366),(1619,76171182144862937690120394),(1620,71938244396500788295458962),(1622,10551893426970099425297),(1623,1657421977235554384),(1624,111225787599529900205940815),(1625,15772426447),(1626,5132066196407620016681475903127746),(1627,626472924218563573681246240962),(1628,12765709898993713274909),(1629,344406467860582930799628387324907956338844),(1630,9335169527061703000269),(1632,1085498367919333552),(1633,8892389113150192607367),(1635,1139544311555612853),(1636,1067481768373346442),(1637,1085496717980950733),(1638,4612208489316651565116),(1639,176478126571608),(1641,1504313881341321230),(1642,1121498024323154006),(1643,2434178864865468816020628893401122),(1644,76473192009122789901680778),(1645,1139516821147566234),(1647,1585335794821431325),(1648,3579082725447916797974),(1649,1139543212648243401),(1650,1058449279075721355),(1651,8929224051753676865738),(1652,3166841946425577600608726120151796729356886022),(1653,1058449279075852442),(1654,1058452027854921882),(1655,15385147557460469604381),(1656,1094477526137757862),(1657,1585335794821365789),(1658,34155733486838173420216342),(1659,2150183021712667094620374800023562),(1660,1121502422705299632),(1661,8929061901822569136274),(1662,16711983320),(1664,9187505488733100589209),(1665,15053020595190619529226),(1666,7637771797866612899974),(1667,1121523865061171353),(1668,1441220604597854264),(1669,1441220604597854256),(1670,1139547610493149365),(1671,1139539913106481325),(1672,1139547609687875765),(1673,1121529912375042229),(1674,842273747780214938),(1675,134706416558269),(1676,1139539913106366621),(1677,1139547610493419733),(1678,1121523865061089449),(1679,1950150451093954574),(1680,1139531665762648237),(1681,37782510941183410327478320),(1682,1085498367919128657),(1683,8966176069101918019757),(1685,626472924476854024459007885506),(1687,1080992568329224366),(1688,1067475172176052429),(1689,68916963058805820916039834),(1690,1585320400987488281),(1691,1094478076094898330),(1692,1121529911972421813),(1693,1139544862318100653),(1694,1121530463741477031),(1695,869297544769175725),(1696,8965959894120512471208),(1698,343046002966324822253793276812472977064108),(1699,1058466323519676623),(1700,96722330359086483117670447),(1701,76171514199768713148104873),(1702,9039931532844889342146),(1703,9187564044322335940742),(1704,1139544861915447469),(1705,4169450602750334599185),(1706,564567761377705758646892470426),(1707,71939277558301698439864459),(1708,14020088512500852293692),(1709,123616834470152191827386402),(1711,911199133549191299056666550380),(1712,8966176086144348250251),(1713,71939757236698559762514059),(1714,1121529913046376658),(1715,16175055055),(1716,5111783787106199801156788100366530),(1717,76473450479740094625972418),(1718,8892402627796627038377),(1719,1585333595798167632),(1720,626472622208523650349258932396),(1721,15973703887),(1722,4169432588351825379376),(1723,4169432588351825117201),(1724,71939277558301698372518023),(1725,13577348635934461657136),(1726,1288077324264349710),(1727,101167351095335),(1728,9335174031210079535316),(1729,1139547609419415733),(1730,1139544861915709645),(1731,626472924403076050965243756749),(1732,1139544858761240749),(1733,106115490054193),(1734,1135041812513890484),(1735,623997044361371742119478616244),(1736,4612208489316382900253),(1737,711653963477475462),(1738,12765561280206010277917),(1739,1657452763560935472),(1740,116009685147786),(1741,37782510941183410327486512),(1742,4612122915974116933661),(1743,12214526006),(1744,1441214007528095791),(1745,1058448728716075162),(1746,1441187618846277661),(1747,37782510941179012280967216),(1748,14020088505352482938909),(1749,8781713157803979694253),(1750,1058448728715903115),(1751,37783101309046965024546833),(1752,123615100291544634567647238),(1753,14020966716625669070901),(1754,4611978784841981575194),(1755,29319808829428677921341469),(1756,1441187618846318617),(1757,68915929865476964667949194),(1758,1139531114798727325),(1759,133605831155925),(1760,71031845175179849388621963),(1761,309514329630138468605683425297),(1762,8892402596458196713614),(1763,71939277553795349765021835),(1764,119861331779730),(1765,106392593258419289309585438),(1766,1139544860908757171),(1768,68915671629080378624622727),(1771,119861331779735),(1772,1094478076094881962),(1773,71939757254718455763255434),(1774,4169401058206027431950),(1775,8892402629995650326701),(1776,1288079523287638030),(1777,71939794188743396533059756),(1779,1657454962584191024),(1780,1589864679927570446),(1781,8265082710607321956496),(1782,873796744135131270),(1783,8597124086889448800398),(1784,71938244391981243870298246),(1785,8892402627794479456427),(1787,1008928376214077536),(1788,18136064235225958058344462),(1789,73146875099734884410867846),(1790,8744765618765524795548),(1791,76473561110659443088392348),(1792,309519165923789295375412863002),(1793,6862837375892594237487),(1794,15369437304),(1796,1950085030084952102),(1797,1139540460714762419),(1798,8744666513181148037259),(1799,11806479192865622056977),(1800,1072111691360620170398830813226),(1801,7158165463547197513866),(1802,9003020029747459407968),(1803,76171219020329538498928782),(1804,5111645121197224941776800146776220),(1805,14020088509751939129404),(1806,14564253830),(1807,9187564047075276095689),(1808,1121528814205788361),(1809,1572928),(1810,16107044951),(1811,1966192),(1812,711647911263723535),(1813,927828394320977935),(1814,1135039063398908045),(1815,12322888959833724805134),(1816,13577312602188029493265),(1817,8264843975289668640829),(1818,166038135464103),(1819,182),(1820,1914091971288039472),(1821,7600896314770914394139),(1822,8855274911783164182555),(1823,1085496717980573866),(1824,12322934001327489499150),(1825,13825138766),(1826,1687630),(1828,1121502422369714342),(1829,7600923336362504347663),(1830,8929034874177625145458),(1831,8412584591307564245127),(1832,579413066993516285054074077322),(1833,837768498281513018),(1834,986391134678106271),(1835,71939498793112749145948328),(1836,34760196396652087829258266),(1837,54408008332827574003646598),(1838,846779545692659851),(1839,71938244450550581296488618),(1840,71938244450550581296488621),(1841,810742502202261534),(1842,76473708734137883092770989),(1843,864790096045736000),(1844,824256600088977543),(1845,76171477315281164759933111),(1846,1085464278964977830),(1847,1080994218401956011),(1848,102816283992218),(1849,102816753819818),(1850,71939461931154746920763562),(1851,121510666330258),(1852,8781492448434943377550),(1854,1134992874514653275),(1855,9003105614084372316335),(1856,5050916750347700484649892280025264),(1857,1139543212648366256),(1859,70730351788228314701971594),(1860,1585320401054588945),(1862,16040878251),(1863,1135026963334570077),(1864,16175194339),(1865,1139547611231781052),(1866,13319008618069786681350),(1867,9335151511563211866284),(1868,1139513522210095274),(1869,7195099482442733838508),(1870,8781708649256550097071),(1871,1135028616763613340),(1872,8633787863964255625246),(1874,76473265980763713637466300),(1875,100949106403997718168330257),(1876,623997044361407790157951041703),(1877,134702725243019),(1878,589330187723269991831885406374),(1880,16443531443),(1881,1139516821147680944),(1882,133051510874142),(1883,7490215850328657715346),(1884,1139547610761617589),(1885,9335174003719671251113),(1886,596756016009306079611686912194),(1887,10604044318),(1888,1294366),(1889,12765628834750780792858),(1891,10603913246),(1892,1508732266602610702),(1893,7674498634683864121393),(1894,1139544312226742454),(1895,1058466322915647630),(1896,1076488417939357864),(1897,1121523865061171383),(1898,1031447472318914647),(1899,927825092632322126),(1900,134704335896755),(1901,1103483076057931942),(1903,70427603743407104456769676),(1904,1139516820946280621),(1905,8929061902373466046630),(1906,15772401839),(1907,1523770),(1908,1071984816164249742),(1909,1044958271201542233),(1911,136904567423128),(1912,76170591776981236353024093),(1913,123159866613912),(1914,15772377295),(1915,4612208486566060294173),(1916,589330491504445070058420650126),(1917,9298086833846011830353),(1918,7600761199081552486428),(1920,869298094457921712),(1921,4827778044664619290737872855204008),(1922,616567892451844588970341572791),(1923,37782916841612276182507549),(1925,981899631557959818),(1926,76170591479687581155328059),(1927,4969789582975919384090414312243342),(1928,73146875086226835918618791),(1929,132507124932784),(1930,101167351849095),(1931,37783101309056312685486140),(1932,1004403884255658143),(1933,71939277553778303576400006),(1934,54408008319316225365721222),(1936,9187577558970179969174),(1937,71938244396500787288752267),(1938,869281595943796752),(1939,15973703839),(1940,73146875104243433854083241),(1941,58639691477383589835980938),(1942,589318098354388868700751118474),(1943,1121523863249158325),(1944,8265069165717538734161),(1945,73752776878049562263527483),(1946,1094475876803190950),(1948,39549157744366023161490262293113553030),(1949,71939498851661743459262606),(1950,1116991675178483832),(1951,8781708647057862017163),(1952,37783101309056312416796689),(1953,8043492070650799120522),(1954,8892389086209204658342),(1955,1049431082355728518),(1956,1013430877135913114),(1957,8892272009660182266008),(1958,589328374592853540312551121064),(1959,9187564022332975931565),(1960,70729281732942006387622062),(1961,1103488573884522677),(1962,1139543211641372845),(1963,9298276039463569621170),(1964,76171477315285562806427828),(1965,76473708765689468830515373),(1966,1067456478330634413),(1967,8965959894120512495790),(1968,124806650757288),(1969,8412557571359201657000),(1970,564559297457987292910505246854),(1971,8412526040113757872262),(1972,869297544769167533),(1973,65893947393870761792094364),(1975,1085463728873414798),(1976,15680295474736128458800),(1977,68915671624569631903293594),(1978,1090000867967975594),(1979,68915893003520062491336849),(1980,869281600037437456),(1981,1094478076094898346),(1982,68915671629080378759020712),(1983,1094477526137757831),(1984,68915671629080378624761991),(1985,1094498966681591986),(1986,9335169527061367193780),(1987,102816283967549),(1988,995412080042664082),(1989,547230857286301562250231775387),(1990,107212988104734),(1991,1139547609755197624),(1992,136903225057464),(1993,75263934283211826116313222),(1994,9298262511619103187123),(1995,8781492450084345192587),(1996,828762948696760467),(1997,1657454962584387632),(1998,626472622208523650349258932401),(1999,76171182144862937689759914),(2000,5829819707764255350814),(2001,15200680128819680116784),(2002,2776753146807133431361649503148278932275609734),(2003,711652314142826630),(2004,5111783787408689352836095596200105),(2005,9298280542513306992820),(2006,1121521114201645228),(2007,1288077326948753422),(2008,623995229164649726271867469996),(2009,927840490828922958),(2010,2914801762269296582678),(2011,5132046388762454735791372732072080),(2012,1288072927291629590),(2013,589316285113278448538756702378),(2014,8965986917367544127627),(2015,1099011913835569335),(2017,1076485117055426698),(2018,1288055334031802385),(2019,711616023278788623),(2020,828762947891437703),(2023,123315045737123898500644930),(2025,8080516162637052035158),(2027,8301741960438974259249),(2028,711616025426518031),(2030,1491030),(2031,73450656243290664481652930),(2032,8781708621766947094667),(2033,1094498966614499475),(2034,106112603570204),(2035,12987070839973862924305),(2036,8781582520977380950155),(2037,702630267856855126),(2038,7707793551371443539972945437532246),(2039,711618774675447835),(2041,1288072927291629594),(2043,8781474434586323828871),(2044,1121530462734844057),(2045,702608824829468699),(2047,8892402629446632841386),(2048,15053083660431359901748),(2050,13577312602188029632529),(2051,123705729138704),(2052,940907880918776001828192174140),(2053,1094498968896159890),(2057,869298643206905942),(2058,106113408876560),(2059,8781663609412321386690),(2061,18136064199188363872485390),(2062,1121529912375124149),(2064,131957033476264),(2066,5132046388762602327766608530391216),(2068,9003105605290091569330),(2070,564568668182832007651624870082),(2071,12765583798204147130397),(2074,626472924403071551762119073945),(2075,1139516821281767510),(2076,11584825526706189361181),(2078,29319808793399880902377501),(2079,1139547611231649980),(2080,106394364528717360876232796),(2082,8301750952793412608047),(2083,596759038434531075377449156784),(2084,7121150339721562824751),(2085,14020088509750865256508),(2087,626472924550663518751311913154),(2088,5132066197314535769347329586012354),(2089,1139544311153205436),(2090,1139543212648169648),(2091,76473229073697138310258735),(2092,123704789614622),(2094,626472924476804406787445334075),(2095,1292559484488859662),(2096,8458366497383650357368226083987487),(2098,264946977058585754074440089626),(2099,16644980822),(2100,5866753734908612157526),(2101,16241336406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x261c4e4905118d5 0xc945ae860b8dc6 0x19c436c85191396 0x1d242ec823f1fba) (w 0x3b8a28cca3500b2 0x335430d46718416 0x4174102461b9fba 0x8fc4b689530a32)) (q (w 0x209228cca3500b2 0x1bbc77147898bb2 0xe6482e8f3303fe 0x2a041f282970686) (w 0x3f743c489cf0572 0x1ef43c187a112da 0x26b404d818f147a 0xa7c2ee88d30bb6))) (q (q (w 0x8fc51a895300b2 0x1e263a485191252 0x1a9c1a18bcd0f61 0x273415c8a810cfa) (w 0x19b436c8811139e 0x205c5b487bd0f12 0x63c3bf8783147a 0x28d428c89290136)) (q (w 0xa7c46989c3135a 0x1d242ee85d90bb6 0x3f744a989871392 0x8fe11f805912da) (w 0x2dfc14fc091200d 0x3fbc6da45198742 0x2b9c54b46d98a32 0x234c0a1809b0706)))) (q (q (q (w 0x273412186d9208a 0x1a543498929135a 0x1a9a36cc3a10d2e 0x20545b486490c4a) (w 0x19bc68587bd0f82 0x2f744578fd70c4b 0x26b44e684550cde 0x273c34e869b1396)) (q (w 0x15ac35646498db2 0x272c4e68625177e 0x19d44698b010d32 0x28f43df83a10fe6) (w 0xae468587bd0f5e 0x1b644e786491252 0x22bc5f3847e8ad7 0x158c0d5847f9116))) (q (q (w 0x3f7419889530c12 0xa5a312c9c30e1e 0x130461e8629053e 0x1ef452983a10c4a) (w 0xae44e587011a16 0x270c51a86d9139e 0x25b402c874713aa 0x3a7a14fc23f12a6)) (q (w 0x11fa312cbd50356 0x27245e685630b8e 0x3f741988953130e 0x1b7431289c30e1e) (w 0x1c0414f85950e5e 0x234c2b589ad1396 0x1ebc3f98b010cea 0x342c3de87bf147a))))) (q (q (q (q (w 0x273c32489290572 0x1644e489c30db2 0x254c4ea83a1047e 0x2ef214fca3512da) (w 0xc843de862b102a 0x273415c82431a16 0x1a6449489cf1396 0x2dfa190c69d0d2a)) (q (w 0x11fe1d085191fb2 0xcfa28cc3a10d91 0x15ae0c881ff01f6 0x1ed43d0875b0532) (w 0xbc41bf85c78f66 0xd0c32686391892 0x14643de884107c6 0x234c430809b09e6))) (q (q (w 0x11fc1569045056e 0x1a4c49489cd0486 0xe8402c8fdd0d2e 0x275419089ad146a) (w 0x14664a9896d047e 0x1d4c2628d03094d 0x35c10386290c5a 0x26c560818f052e)) (q (w 0x18a414b42078572 0x131615c8091200a 0x2da410388d3200e 0x90451e8a53166a) (w 0x342c23f87bd0f82 0x1a6c49489cb0572 0xe8447d89850c8a 0x81e19089ad0ad2)))) (q (q (q (w 0xe0406c86c50f55 0x6cc4698135183e 0x10e426685af10c2 0x2f04353852308fa) (w 0x2c045b48bbf0e5a 0x1efc3e08a3d0f5e 0x271c4c28d0b0f7a 0xe842f38fdd0662)) (q (w 0xc844d685690e1e 0xa7c10389cd0cde 0x25b402c823f146a 0x14644e789d512a6) (w 0xe0409a83ac8483 0x2d74580900905e2 0x272c3de87bf0f5e 0x3643d482f88643))) (q (q (w 0x4d460f874f0702 0x6fc44588af1b72 0xcc447d89c7038a 0x254c1d080591fba) (w 0xbe63d78a3d12da 0x1cb46ad85232001 0xbe44208db9177e 0x23ec4e383210e02)) (q (w 0x2734337870f0742 0xb044ea8953040e 0xae449489cb057a 0x28d414f81c51116) (w 0x9041628861047e 0x16428c89cf12da 0x904162886120b2 0x1644b68519139e)))))) (q (q (q (q (q (w 0x1a6c3058204840f 0x1de2120c69707f2 0x1e943ae8a990136 0x2744306864f1036) (w 0x273440e84550486 0x1a4c3e489ad1396 0x1644b68fdd0d2a 0x270c103823f0e8e)) (q (w 0x13b482c429f92a6 0x294c5b484c510c2 0xf943de87c1147a 0xaf482e8b5c857b) (w 0xaf634c89ad1396 0x273412187a7103d 0xa7c4e782bd0583 0x254c51a82411252))) (q (q (w 0x81c11f805912da 0x1834199429f9386 0x115427689d10efe 0x90c4d689cb103a) (w 0x273446986950f92 0xae482b9045139e 0xa7c51a82411252 0x25b47ee89531386)) (q (w 0x81c11f874700b2 0x384440d864e8483 0x3af4673871b08a2 0xe644e886ed0c1a) (w 0x1d0462b873b0486 0x1f2449489cb139a 0x261c4e486970d26 0x16d43a38fdd12a6)))) (q (q (q (w 0x33543ec86a6853f 0x315c5b48c0b0cda 0xf945ae87c10dc6 0x1a2430d42bd9fba) (w 0x1d0437686ef0a26 0xaf41cc905d17e2 0x254c34e869b1396 0x273c2da874712da)) (q (w 0x81c1208a35053e 0x339a17cc059047e 0x2fc43a086ed0ca6 0x16d43a3839920ba) (w 0x25b44a989cb057a 0x28d414f89cf0b6a 0x16411f82070482 0xa7c17c89290582))) (q (q (w 0x8fc02c896d12a6 0xa7e51a8241040e 0x1cec35787170c11 0x1d1c4c387c90082) (w 0x2d745e9903e8083 0x218449481bf1396 0x1044e782c50572 0x16d451a829f055a)) (q (w 0x25b47ee89870482 0x81c11f874700b2 0x16645fa8b7c8083 0x81e6a286ba80b3) (w 0x1214029827700f9 0xe0c39880fd01fe 0x1d745808c1f02ee 0x20244008a770ef6))))) (q (q (q (q (w 0x3122029c135074a 0xa5203ec35f05ae 0x1c0c514423f8122 0xa7e18282418dfa) (w 0x7fc14842bd867a 0x3ec1ca833f0472 0x63c0c88399025e 0x1f143d28a7707ca)) (q (w 0x3c108855a8523 0xbe637e89e48583 0x1292190c6fd137d 0x1bf443943338a72) (w 0x4c0ef8340875b 0x3d8c0fe8017001a 0x3dcc13e818688ff 0x1bf479e4485877e))) (q (q (w 0x152426589be898b 0x24e2289c5ef0be2 0x9ec1ee45198bbe 0x2982291c393072e) (w 0x1dcc0a244818902 0xe341534145800e 0x63c07d8087067a 0xa621c6c12f031a)) (q (w 0x8e42d7c191150a 0xcf41cb81ff01f6 0x9fc1ca460b8676 0x2af230dc2870c1b) (w 0x7fc15b8625811a 0xcf419d892b01f6 0x11c41b08c1116ca 0xe5c1c983bb077e)))) (q (q (q (w 0x18b651f818e8c57 0x3564324cc8d13e5 0x57c5808b6b13ae 0x4340c689050efe) (w 0x4bc4fb833d01f6 0x132c28c464d96ca 0x311a28cc857127a 0x28f43ff877f1602)) (q (w 0x38ac2ef88628ca7 0x18e435f4675811a 0x17cc26a8fce8d5b 0x14f461c46c98bde) (w 0x328a36ccc250bde 0x1d3e36c85370a76 0x29dc59a8faf0949 0x2d123b9c8090ffe))) (q (q (w 0x1dcc2f9853b0a72 0x146449c808f0ef3 0x1c2c42b85690bbe 0x1e263858d9e8a33) (w 0x3d8a1d8c78b0761 0xe341058319059a 0x23407d892d067e 0x4bc5b1818f031a)) (q (w 0x1c0c50a438d860a 0x1e9e18281828f17 0x36640f28bff0305 0x1e9c19e833b021a) (w 0x1ea61b28b65029e 0x3d8a3d8c0a91841 0x49c19f822d090a 0x2d8c3918721024a))))))) (q (q (q (q (q (q (w 0x1214006412786ca 0x1940c347c99822 0x412a3f8c3950fb3 0x2b043df86751602) (w 0xa94496892f07ca 0x8c431c833f01f6 0xefc1c38f63045a 0x1f240f187f10732)) (q (w 0x363420580f50e4e 0xbec09386dd1f2a 0x2d8c0db81a5060a 0x396a408c36516ca) (w 0x434393822d0026 0xcec1dd83bf024a 0x20441cb8393067a 0xd945b28b630f52))) (q (q (w 0x60a3d4c78914f6 0x53c3e6881b9efe 0xc1475a481d96ca 0x1c9a412c1a5103f) (w 0x494731882f845a 0xcf419d83bb077e 0x1ea440e88250726 0x29ec3c48365034a)) (q (w 0x53c40d8aea8f53 0x2b0240ec36516ca 0x3ec4968825811a 0x18e419f82a5125e) (w 0xe1c7b1822d0462 0x2bac3f88399077e 0x363407a87270f92 0xc1417d81271f2a)))) (q (q (q (w 0x21d41b28b6516c6 0x3d60d288e7036e 0xefc092882f1241 0xe4c19e833b0776) (w 0xd943d4881d01ea 0x199a07aca7b0f12 0x18e410341278d02 0x1ea60748dc88d03)) (q (w 0x99c18e82210901 0x5d41f283e302ee 0x289a18ec39907ba 0x32a423c892d0572) (w 0xe641ee83e50502 0x2640a244818722 0x17844584145812a 0x1f2673e85ab1142))) (q (q (w 0x3dec3f8c7031179 0x278a40ec399075e 0xc14381853b0db2 0x194c0c680fb067a) (w 0x2dac0b1806f103a 0x201a36cc12f0bbe 0xcf240dcb651036 0x194c0c680fb0f4e)) (q (w 0xebc2d5812f06ca 0x1b642f2815f1036 0x65c763836516ca 0xcf40928d128db3) (w 0x206e1b283050a46 0xcf419681250e45 0x20761b285230726 0x1b6636c881b0305))))) (q (q (q (q (w 0x28aa3f8c5ab0fe1 0x20c6182882f8e06 0xe44086806f15d5 0xc72423cb65067a) (w 0x17c42f785170a8e 0x1ef43ff848116d6 0x306400a815f0eee 0x1c8c575877f147a)) (q (w 0x494086838b031a 0x2d8c19e884701f6 0x28344d4836516ca 0x74409788c1123e) (w 0x20c436c819711ce 0x206c417431d8db2 0x3d43c486d9063a 0xc7657c80f594f6))) (q (q (w 0x53c75584851ccd 0x1c9c39188f1045a 0xcec092811f021a 0xd945b28973067a) (w 0x12061828b1e823f 0xc7453d81d1023e 0x206c58f411f81ea 0x29ec08f81a5032e)) (q (w 0x194a08fc31d01ea 0x23c40c6806f1f0e 0x207407d810d025e 0xd945b28481067a) (w 0x22a42d581ad119a 0xc7408f897f036e 0x209207aca7b01ea 0x3d4592411f856e)))) (q (q (q (w 0x12161828b20863b 0xcf40a7810d1209 0x235c2428b650c56 0xd9407a8971034a) (w 0x2c8228bc31d14f6 0x145c0e881971036 0x3d4432831d14f6 0x2c045b5872e8a2f)) (q (w 0x24143bf86dd02be 0x434097818d0e46 0xcf440e80fb024a 0x235c1b28b65090a) (w 0x6dc45983af035a 0x3d428b89f712e2 0x33ba07ac31d14f6 0x21ca18ec77f0a6e))) (q (q (w 0x145e28985ef0a92 0x14de45f8efd1add 0x16ac5168efb1add 0x1a02315c5170a6e) (w 0x1324437468185c6 0x21aa36ccbb310be 0x3d8a412c9b70996 0x341c418cf4f0c72)) (q (w 0xc1438189e2908f 0x24f63818a229273 0x24f24b9c70310e1 0x17bc7f38543108e) (w 0x2856182835d16c6 0x135c1cc8caf19f1 0x20c436e893d0e5e 0x2d8c6838c870c5e)))))) (q (q (q (q (q (w 0x200c5b4830506ba 0x28a650a88011602 0x2a1669f827917c5 0xcfc390822d1ec6) (w 0xe3451481251b1a 0x25cc50a880914ee 0x70c18282fb1272 0x4a49cc35d16c6)) (q (w 0xecc0fe4a159d56 0x28540b181df0726 0x4346838c87045a 0xcf419d8ac5024a) (w 0x2d8c5b281af0372 0x24e44174a2986ba 0x6e45b58a29060a 0x150c42349398f12))) (q (q (w 0x211e2f885ef0db2 0x1c84092822d067d 0xe6439786dd190e 0x2a147b18c111f4a) (w 0xd745b18b65035e 0x38ac727892c951b 0x57c0c78cf90036 0x2a340978389071a)) (q (w 0x20244008a771602 0x2d940d781c3108e 0xbec2ef835d16c6 0x20bc18281b90fe2) (w 0x1e140c1401b860a 0xcf419d8ac5024a 0x1e241ae89390036 0x3cec72b401b81ea)))) (q (q (q (w 0x2344968f6916b6 0x4dc72c438d810e 0x213c43188710a92 0xc740c647f190e6) (w 0x152445f89e5026e 0x77c6148f58863b 0x1fc2417c33b16aa 0x1cbc41786df071a)) (q (w 0x4bc1c983990766 0x29dc5808191031a 0xc742f788091002 0xa7c5b5833d01f6) (w 0x2d8412a8f1c863b 0x4bc496839716b6 0x6440c680871c56 0xcec315880914ee))) (q (q (w 0x1b7e19e80fb158a 0x15243f8c13717ed 0xc744608a2d13ce 0x43436f85df16d6) (w 0x6c14f833d01f6 0x2d940d781c30372 0x3b0407a878906ba 0x289200dc0f5035e)) (q (w 0x6c592431d8a92 0x321c1168a14908f 0x182c49549399a0e 0x19341c683971257) (w 0x2c3c1d9839913d6 0x2d9419e810d120a 0x241449c89f506ba 0xcec5628125021a))))) (q (q (q (q (w 0xd745b28485067a 0x27ac43288d7108e 0x6e40e181af0036 0x177c4f2401b81ea) (w 0x3d62f785130a92 0xe360d285e10ba1 0x144e0c2817d0725 0x1e22326c5331f29)) (q (w 0x207453d47a78f4e 0x1e9c28985d10af2 0xcfa423c7890036 0x4942b2883118c2) (w 0xd74391872116c6 0x1e2400d864d053e 0x345c391464d908e 0x43476086df0f0a))) (q (q (w 0xcf419d8393024a 0x15e45b28a850c9a 0x1e242e8835d0bbe 0xe3442381b90386) (w 0x121449f464d8036 0x304449546df8e16 0xfac2388b2516ca 0xe5c1c983b3076a)) (q (w 0x15e44d8808f0dbe 0x70c2e888650bbe 0x193446b88470372 0x277200dc01b071a) (w 0x11242b3438d9d4e 0x1c8c390852f0ba3 0x18e417286be8c9b 0x3e4476f46df89d2)))) (q (q (q (w 0x26e46ee8a1a9063 0xd1c4a4887e908f 0xd1c1a4888290ff 0xd26089833e868f) (w 0xaa2495c1011f71 0x393249cc2d10416 0x4c6dd49498e06 0xdac3914a1583fa)) (q (w 0x37f4749436b8dde 0x8b40fe4a8da07e 0x1d040f0872704fe 0xe4458781251a22) (w 0xcf419d8c850a26 0x1d1c00d83c30f4e 0x1e9e3c4836516ca 0x94433f8f6b0ccd))) (q (q (w 0x2ad62f185df0e8e 0x1d3a55bc6850d79 0x2bd62cd8ab9826e 0x1c0c4f988bd13c6) (w 0x1e2418287a70bbe 0x1e242f183051d6a 0x2c3c1e0801295f3 0x336412881fc9643)) (q (w 0x2c840b181df072e 0x4941b58727045a 0x2be419e833b190a 0xd945b18b650f4e) (w 0x6c2f185df0f12 0xef423847a78e8e 0xc141024af98782 0x1d6435342059fba)))))))) (q (q (q (q (q (q (q (w 0x8163d38204964b 0xefc0c6812f1039 0x8b41cc88fd0ca6 0x1c8c3938b0f1ea6) (w 0x321407d8125159a 0xd945b2833d0676 0x27542cc80ed1276 0x234c2ef89c3130e)) (q (w 0x8143d389c50bc6 0x1c9c1168b2081db 0x32140928acd06d6 0xd945b2833d0676) (w 0x272410280ed1fba 0xb9442940ed8f4e 0x3b451c420585be 0x20761a18b728f4f))) (q (q (w 0x24ee15b87c50522 0x28e65128677143d 0x1e9a590cc110019 0x11fa3d3c0ed053e) (w 0x3d72594c36106ae 0xf0455a4b458782 0x3b42ef82f8956b 0x1964805824096ab)) (q (w 0x1d040a6827f04c2 0xf0c1c98391161e 0x2bd445f4b818a26 0xcf257ac5e311ca) (w 0x166c3f84b299652 0x2e0437e8af48fe3 0x3b42ef87a716aa 0x27c23d3c7470036)))) (q (q (q (w 0x1e9c5254af58572 0xc1483547a781da 0x1e74290839096ab 0x2d5438887150732) (w 0x23449d88090bde 0x14864ea8599056e 0x22bc38ac3af0e21 0x28dc2908861036e)) (q (w 0x274c4b689d50b32 0x2e060768a368a43 0x2b345a28f531641 0x2c3c3a0873f029a) (w 0x274418285130726 0x27240e883c30df2 0x234c29089d3130e 0x1e9c4e285df1386))) (q (q (w 0x2e042f1892d01da 0xf9403b8eca8a27 0x1ddc3de839902ee 0x28f42608b0f013e) (w 0x6346708acd0efe 0x3ec090810d0212 0x6dc45781370b36 0x178c46985df1386)) (q (w 0x21c3ce829880ef 0x8e413c85cf092e 0x7fc3a08f7b0dd2 0x2ad448683430252) (w 0xcf45ef83c1168a 0x274418280771652 0x2e0428981b70df2 0x270c46989d30a42))))) (q (q (q (q (w 0x1e9c4e489c512da 0x177c2f1892d01da 0xf941cc903e80ef 0x20b44c187c515fa) (w 0x150c2b286a7104e 0x18843908a5f0c5e 0xe52076c6e30cda 0xf0413f8c0b0af2)) (q (w 0x3b615c80ec8253 0x125e36984011a01 0xe4a289c8c50721 0x315a290c7410af2) (w 0x1aea353c6e32052 0x1e763a3863905ca 0x26ea3d3ca071281 0x33aa462cfb30f3a))) (q (q (w 0xf04306490d8782 0x8e43e885f08c1b 0x1f463a083950b2a 0x2dfa4a0ce091011) (w 0x107a4e8c2b70122 0x34ec13c86ed0c66 0x1d1c1e0860d072a 0x2e061e08f548c67)) (q (w 0x2e025cbd0350f39 0x2bf25d4c6330af2 0x2ece688836b0aca 0x145e28b859b0a6d) (w 0x1644039865b04c1 0xe4c3a088350c1a 0x17041e181530e7e 0xffc7ef45379b7a)))) (q (q (q (w 0x18ee31d83250da6 0x20d61f18595199d 0x1644039865b1991 0x1cfc81f87411756) (w 0x36f42e083c302a6 0x196e38189bc8787 0x144a5e9c36501da 0x2e5c5d486771ec6)) (q (w 0x2d8c4c18bd31376 0x31125e9c92d06ca 0x2c843fe4bdd8572 0x34443c18b6917ba) (w 0x4bc2bc815f031e 0x26c1b28b6516c6 0x2f74148882c9643 0x16425f8c09b0572))) (q (q (w 0x1a3474b85bd1756 0x2fc43fe825b00e6 0xc1417d88531822 0x2d8c59083950726) (w 0x2c86336836516ca 0x2eae13f8f7b0305 0x2c8447080ed11c5 0x3b61b287031756)) (q (w 0x30445cb8015017d 0x144c18282fb10a6 0x2f4c07686770d0a 0x24b41b28b6516c6) (w 0xcfc116847e817f 0x1cd43918721024a 0x2d8c05f83c1077a 0x93c6f640bf86ca)))))) (q (q (q (q (q (w 0x18f40968f63021a 0x340420c87270092 0x60a024c36516c6 0x11b433340ed9d26) (w 0x2da43a2865a9643 0x231415c83e50f82 0x17ca3a2ceb906ca 0x2da456786ab1882)) (q (w 0x13241f287c10f86 0x32143fe48c58572 0x2c825e9c15f0712 0xc1449e4b218e8e) (w 0x238404d8bd30c16 0xcea49ec36516ca 0x340098bd383be 0x1e747b181fd17eb))) (q (q (w 0xf043a288c5127a 0x2fc75c80ed0732 0x24b41b28b6516c6 0x2d8c0868dd0817f) (w 0x1204587474586ca 0x2d945d5874511e2 0x209c4bc479d86ca 0x1c845cb85430c5e)) (q (w 0xef439a8e670e46 0x2d8c336879d0782 0x182a3cec96906ca 0x1d14478815f0902) (w 0x392c3ce80ed0782 0x2d9405f88cd12d6 0x20c205fc92d06ca 0x32d448287271e2a)))) (q (q (q (w 0xa0c2bc815f1a02 0x19fc34282890d12 0xd945b28b630c1a 0x121458740ed931e) (w 0xd945b28745120a 0xe5407c80488903 0x14842bc85bd0a66 0x7dc07687410e7a)) (q (w 0x263c1b28b650902 0x27c415c870c8093 0x1241cc8af9172e 0x235c4b889b10136) (w 0x7445b180bf131e 0x1e241b28b650786 0x1d1c00d892d0bca 0x25042f9404980ee))) (q (q (w 0x15947db86d910aa 0x89c11687270a86 0x7fc1b2892d0e8e 0x21544a085f0817f) (w 0x173c20486330db2 0x2ac43a086ed0b2a 0x8e405f8f630c1a 0xd945b1892d072a)) (q (w 0x24442d40bf83fe 0xf9414b80ed92d6 0x17cc40487c50f4a 0x15947db86d910aa) (w 0x89c11687270a86 0x2fc1cc83c110a6 0xd945b1892d0e8e 0xcfc24281ff05f6))))) (q (q (q (q (w 0x65c0cd81ad067a 0xd9402481a50bc2 0x1e243a3801b00ee 0xc143068f848093) (w 0x2fe586839310a6 0x105420b85cf15ed 0x11fc1e080be8903 0xaf4242c36106ae)) (q (w 0x6940cb819b0902 0x1d1c00d80770bca 0x33215ec0490f12 0x13d40f1803f1e2a) (w 0x3dec308840f0816 0x2d1414486890506 0x2d940fb827f1702 0x7aa01fc7410e7e))) (q (q (w 0x214c7c086110816 0xcf419f830505f6 0x13d637e880a8513 0x1cfc01f8289021a) (w 0x2c345b2857902be 0xfc14f8392807f 0xe2464284f4807f 0x26c305428982be)) (q (w 0xc14190836d0713 0x24b401f82890482 0x2d943a3801b0bc2 0x12429b81d100ee) (w 0xaf42f087470036 0x3dec120403f8f12 0x11fc2bc874104fe 0x20d205fcb0d017e)))) (q (q (q (w 0x3cf47338af70a92 0xe641e08af908fe 0x48c1b08357017e 0x12415e803f0686) (w 0xfe3a3801b0f12 0x1261ca825b1ae1 0x310a05fc1530bc9 0x2782144cbdd0ba6)) (q (w 0x218a15eca270b32 0x3f7223fc8750b32 0x14d406f44f5807e 0x14ce3c3880881bf) (w 0x330435e848f09ed 0x22ec1d78a268ba7 0x215c384886a8c1b 0x18ce1d78ad48c23))) (q (q (w 0x23f23a2c77d0f79 0x261c5d98b971752 0x40945c0477d9392 0x1e1e3a3868505be) (w 0x15423a2c74507cd 0x17bc09885518986 0x2b3c0c785550be2 0x4c63de87c3147a)) (q (w 0x1e763a390250e81 0x16962d485a50fa5 0x15462f885510bdd 0x16a601f80771359) (w 0xe24408880918ed 0x179446981531276 0x27541b28747034a 0xe2604889c50996))))))) (q (q (q (q (q (q (w 0x74445790690c65 0x218426582b70712 0x1dc4e2896d13aa 0x16a449684f5007e) (w 0x6941e185e48713 0x18ce0ff8b148787 0x270c408c33f0b36 0x74445785e10336)) (q (w 0x132c04882b70786 0x2d944e2896d10c2 0x24b42d4838906ca 0xe2627a803f00ee) (w 0x2d7440d8f7f1fa5 0x6dc1b28b651396 0x1d042bc87d08787 0x2fc415c83990cda))) (q (q (w 0x1df44e784c9118a 0x1794469809b0786 0x1dc4e2896d135a 0x13d41b2803f125a) (w 0x27421c4c389035a 0xe541a782390752 0xf0e15b80910e8a 0x1f0410b876b003d)) (q (w 0xeec1df83e511fa 0x3f3c3b083c30732 0x1f9c40485550be2 0x179446981531276) (w 0x271c4c28115034a 0x2444e284cb11f6 0x1c5200fc2b7135a 0x7c0e888af20d2)))) (q (q (q (w 0x7e430896d138a 0xf0e0d285370bc9 0x12144048d1f067d 0x17840cb819b153a) (w 0x7c4ea83c303a2 0x21842658091056e 0x25b44e289c909ea 0x1dc4d6838913a6)) (q (w 0x1c4200fc03f125a 0x274c4ea83af0b56 0x20242aa85508787 0xd0c1a782910eaa) (w 0xe641d383ab0e8a 0x8c14b42918136 0x2b043de813114a6 0x4c604d829107ca))) (q (q (w 0xa4633b8b550a25 0xab44c389c90f3a 0x121649682b9139e 0x2b340af8b550c15) (w 0x23f41b08c1116ca 0x1e1c2428537877a 0x261409882b9139e 0x261c47d89c9138e)) (q (w 0x234c04d81b7115e 0x1692098c92d035a 0x28f43aa87ff0aaa 0x5c43a2818f069e) (w 0x26c1cc83a70756 0x8c3a985a482e3 0xa5c2aa80d70266 0x28f45298acf031e))))) (q (q (q (q (w 0xf9456087bd0f86 0x1d02099c09b02e2 0x1e1c29b89d30522 0x165409982b9139e) (w 0x234c04d83c30262 0x6dc0d688af0bca 0x25b44d689d3003e 0x272447d8987138a)) (q (w 0x13d403b8985138e 0x7e1c4803f125a 0x1be40c78a5112f5 0x279a01fc80914ee) (w 0x2ca203bc8b10e2a 0x50c3a741319ec6 0x7c3c480408267 0xa4628c85e482e3))) (q (q (w 0x25521c4ca8f0081 0x17840cd88a71022 0x7c1c443a7834a 0xeae23f81328713) (w 0xf0e0c4808d0cea 0x28621d5c3ab10c5 0x1c341d084858e0e 0xf0c1d582b709eb)) (q (w 0x14662ef8365125a 0x312402283d110a5 0x1c8c1b586370c72 0xd945b187470e4e) (w 0x14de383886a808b 0x31aa2a8c92d011a 0x1b8c3a8855f0802 0x288a2aacb6314be)))) (q (q (q (w 0x165426b87410cee 0x2a5c0998c150446 0x268450289e310e2 0xe6c3818555122e) (w 0x6241b2870d0732 0x169615b85368aab 0x74428c85510aaa 0x5c400f8041125a)) (q (w 0x14662ef81890712 0x15461788a8b183d 0x127c60f45558ca6 0xf943de8a3d0f5e) (w 0x1c1c4ee449f873e 0x22da305c5df0b53 0x4cc388c59b0e0e 0x10428c81b70c16))) (q (q (w 0x13d228cc389003e 0x16940c48e2b06ca 0x182e3298a1889eb 0x1c5645b85ab1431) (w 0x182e5a683650c16 0x63a3a2c7730be5 0x1c1c305876196be 0x6dc721809b0312)) (q (w 0x1d1227ac92d09ea 0x132c11181910a76 0x245c4d08a050c17 0xe6c81f89bd10e2) (w 0x38ac38687030732 0xf3c42947738312 0x18e438b873f1816 0x4942b2833d1f6e)))))) (q (q (q (q (q (w 0x1dcc156892f008a 0x2d8c3a381d10b82 0x24b40c485e506ca 0x5c41c4851909ea) (w 0x127a022c01f0082 0x6241b288ad1c76 0x15d42de8496893f 0x2d4481f8a5f0dc6)) (q (w 0x26c38687030732 0x125e1b28b63093e 0x3a0a24fc09b1c85 0x284419d8c851a9e) (w 0xe0c1c0824305e2 0x1dfc57288b7026a 0x1c1c5a7876106ca 0x127c0c4892d1c4a))) (q (q (w 0x6dc24b82ad0572 0x14642f284f5008a 0x7c020892d0312 0x3b1a022c38902e2) (w 0x18bc6bb44978bc6 0x127e52f82b10a86 0x1e8c3f28ea7169d 0x213c4568091052e)) (q (w 0x4ec45644f5873e 0x4ec4314519935e 0xe0428c8091109e 0x1ef452987af052e) (w 0xbc42d284f507ca 0x66c19f833d03fe 0x125c76081a50bc2 0x5c41c4804506ca)))) (q (q (q (w 0xe2600f892d0082 0x1141c481ad1d81 0xe2638389ec808b 0x11600f80450082) (w 0x125e14b8b890701 0x13d6022801f150d 0x17bc1a7859714c1 0x1ffc26a84d116e6)) (q (w 0x2a5c51e82230f7a 0x28b44f388750a92 0xe744d48a0d123e 0x1b221a7c3a10736) (w 0x26244f38db10a92 0x279443189d911fe 0x28f45678a97031e 0xf9408287bd0f86))) (q (q (w 0xf0c15b834f1582 0x1dc4f2434f8756 0xd3c0db8e8f0266 0xd3e2a48db680ef) (w 0x2345be84d70445 0x2694504891b10e6 0x2df2111c39b0dfa 0x1bf43de8873147a)) (q (w 0x1e4451c43c387ca 0x88c3a086fd10e6 0x4cc2ca83c30732 0xadc1d6422385f2) (w 0x22fa111c2230787 0x13562cd84d18dfa 0x88c0db82f90266 0x10449684f500ee))))) (q (q (q (q (w 0x292c2ef8045003e 0x36c43644077808a 0x41451e8acf031e 0x383c08f87bd0f86) (w 0xe8441d42238742 0x2824111887289eb 0x1bf441d853b134a 0x13d45bf8ac103b2)) (q (w 0x26fa111c1891c56 0x282448d88730c16 0x38ac37e839b134a 0x346453a439b8312) (w 0x2aec0ff834110a6 0x48c1b083570486 0xe6c3868b7f0686 0x38ac11185c115ee))) (q (q (w 0x1040e883c30312 0x1dc54381890bca 0x7c4968171008a 0xe6e1cf84d08447) (w 0x28f40c7813509a1 0xc821e1c3e50f7a 0xe6c1e184d18136 0x13d618983808787)) (q (w 0x2b943de83e306a6 0x4d40c7877f147a 0x41544dc4353917e 0x1bf41a945199376) (w 0xabc159839b09a2 0x2a1c11181b70786 0x7c020892d022a 0x1dc02281710662)))) (q (q (q (w 0xdb203bc0451496 0x1dc02282238bc6 0x217c15b8db686a7 0x17840d688ad135e) (w 0x23444a88549034a 0x1f1440e439b937e 0x132c0488809074e 0x255442c8517056e)) (q (w 0x232c0d285e1035a 0x6941b643a78736 0x213c1a788628787 0x40f445f434f90e6) (w 0xd3c26586fd13ca 0xe6c1e181d10bc2 0x11403b8353074e 0x7c496804102e2))) (q (q (w 0xd3e0d6836c82e3 0x5c6022807702e2 0x5c415b834f0759 0x11400f8041125a) (w 0x1160228a4b00ee 0x32140928d4f0e4d 0x1de1b2833d0676 0x1de20b8c59b0265)) (q (w 0x2e8c020434f8996 0x7e00f804506a7 0x199c82a8cc11bd5 0x792022c7470cee) (w 0xc147bf900b161e 0xe445a28a148737 0x17a46cb8726874f 0xc0428943c38a86))))))))) (q (q (q (q (q (q (q (q (w 0x297c2af8a8c89a3 0x165e0f2900a8a2f 0x22f22d2c3051efe 0xe52305c9e31572) (w 0x134a127c3c1049e 0x2c0b144d3829e 0x2a0430646c98012 0x57447c460d87c6)) (q (w 0x37ac35e470d82be 0x175c2c847619982 0xffc20583fd0812 0x1dce1cc828a8817) (w 0x34823bec6ed0e45 0x3b8a2e6c3d10b9a 0x1e1e3938a5f045a 0x2f4a3cec85317e9))) (q (q (w 0x166409947d183c6 0x206e4f28a2d1023 0x186e35e861b1ec5 0x207633f83d11d25) (w 0xfd61f983f51345 0x782418c7471685 0x20d61c88b0f190a 0x23161bf8d7f0531)) (q (w 0x235248dcf950e45 0x26ba48fc5df0bc6 0x24ee48f88d10bc2 0x3e1249ec7471bb5) (w 0x90483349419c16 0x25a608487cc8483 0x272a4d2c8231b2d 0x1d023c5cb5d0f16)))) (q (q (q (w 0x5c3fe49a98b82 0x34f2506c013001a 0x16644ef4a2d9d62 0x9ec6f14a399442) (w 0x1b52530c7470cca 0x1e2a185c6d30616 0xff43b34a759d26 0x1d02545c401002a)) (q (w 0x1d1c53086630912 0x22a2546c7470176 0xb7c42d4a9d9586 0x1d1c26084cb0d7a) (w 0x2b0e37387209573 0x198c53085770e81 0x90c62e4ad58e8e 0x2ca62cd88a8962b))) (q (q (w 0x13244bc86851571 0x2d0e18381e29573 0x2852546cad51519 0x38bc46e4b5584f2) (w 0x37a466d4b8991a2 0x2e5e2ca85790bde 0xe4c1cb83b51429 0x2eae09a818e9753)) (q (w 0x2ece22a81371925 0x159418581f30c81 0x22452f86e30562 0x5c805430b86e2) (w 0x2df442f4bd390a6 0x26c5d54bf191a2 0x257c4dc88df1172 0x235404d80f297eb))))) (q (q (q (q (w 0x21625fbc955135e 0x28da5fcc95d1d4e 0x7c1b783250616 0xf2c1e38f608617) (w 0x166c56d8de0980b 0x3f7414888c895b7 0x301e355886e8523 0x30561e583c71e79)) (q (w 0xb8c16e88530a25 0x134616e84d1182f 0xd9c34285d31701 0x1ca43a384d11d66) (w 0x28da1b3c3b9161a 0xdbc0e183670cf2 0xc2e185801f1d66 0xd9e58683a70a41))) (q (q (w 0x63c1d3cb8911a5 0x20243ff8a77166a 0x14867d088e089a3 0x1e9453b8297031e) (w 0x30861b88a368ba7 0x402a185c01f0616 0x17845e94c2590a6 0x30ce19686d49857)) (q (w 0x37845fb4c398646 0x254454c89b897ef 0x25841218a1a987b 0x21d453f886e987f) (w 0xa42620c85910da 0xa4600f81c3035e 0x105430f84f71609 0x3d8461544118822)))) (q (q (q (w 0x352c69f88fc960b 0x2f021b8c74706e2 0x115c02f4c2b905a 0xad4101807905e6) (w 0xa6413783a305ee 0x1e841c18385052a 0x63c3bf878315ca 0x219446b8e2b026a)) (q (w 0x6e40e181af1166 0x26c44c6890313d2 0x24b400f89570486 0x17e148893f13de) (w 0xc2c03cc01b1389 0x17e3a3829100be 0x3072101c10b067d 0x273445c8549026a))) (q (q (w 0x26e450f88df10da 0x5c3ce42b592be 0x22451a42f383fa 0x1cfa185c01f05ef) (w 0xe8e12086eb0a3e 0xe8e1d18b4905e5 0x2da43ff83c31885 0x4d43c18a3d183a)) (q (w 0x22e45fa82b50576 0x26e450d88df10da 0x11442c8445792be 0x4bc71d8e3d1c82) (w 0x2cd43718d171db2 0xcfc3ff8d3d09a2 0x4942f985e5067a 0x2d8c17987870a86)))))) (q (q (q (q (q (w 0x1b641e583c7146a 0x6bc0e18e2b0616 0x7c1ae81b9125a 0x90c5d8451f80be) (w 0x7dc175479d9012 0x1b8c794490383e6 0x24fe4818e9705d6 0x3a4c2ca86331dc5)) (q (w 0x24b449f82830e82 0x22ba319c903055a 0x6442f981350a76 0x1e8c3ad8acf031e) (w 0x24b4543836d1532 0xab40dc8457127f 0x1b6428f83ef0c66 0x70c0d78e2b0616))) (q (q (w 0x24b402f801f06ba 0x147e63b874088af 0x2fd415a85ab0ca5 0x3b0215aca211172) (w 0x171e121837f0b8e 0x25444a987791195 0x1af4260892d0b8e 0xbc419182f3050e)) (q (w 0x1d1c78980771a96 0xfbc1cc82b51c56 0xd740e181b9035e 0x115c496801f00be) (w 0x1d1c20845c7946a 0x22e41d282b48823 0x1e2a15ac95f1442 0x1de03b863385fe)))) (q (q (q (w 0x1e8c19e875b18c9 0x9041b68a9905fe 0x38ac15a8077150e 0xbcc0dc81af125a) (w 0xab416e82e30822 0x17c1ae81c30b8e 0x232a03bc457003e 0x239a2e3c9510136)) (q (w 0x13245e0498d9782 0x7a4f4ce3b1c7a 0x29fc4704a1b8386 0xcfa50fc8cb11ce) (w 0x90c4624b49844e 0x1e0c3d0877f15ca 0x25443bc8952918b 0x2ec607d8191118a))) (q (q (w 0x25825e0c2431bf1 0x7fc5e08c1d9c06 0x2ec419e833f05e2 0x311671586d90a42) (w 0x294c4b38fa312c1 0xbc40ff82971782 0x287c5d8833d067e 0x2ec671586d9188a)) (q (w 0x2a6461e8e3112c1 0x341c5b487a10c5e 0x4940c8893f0f06 0xab450f8c4101f6) (w 0x38ac5d8839907de 0xd740dc81af056a 0x286c36c801f00be 0x24fe496845700ee))))) (q (q (q (q (w 0x63c4f4816f1181 0x1db43ad88230186 0x7fc14b87a314a6 0x310450f893f067e) (w 0x2ec41cc83ef055a 0x6e40d78e2b056a 0x115c03b8a1b0db2 0x7c02f835d125a)) (q (w 0x305c17d851280ef 0xee47598b0d05ba 0xdc47ac824082df 0x1d1c1f7801b0766) (w 0x3d4417942b586ba 0xad416e82e31ec6 0xd740e1816f0822 0xad603b801f00be))) (q (q (w 0x37b40af824f1f49 0x20d40d78b0d021a 0x93e1ae8b650772 0x20d412783051f39) (w 0xd7475983b916ca 0x3e343bc8982849f 0x2d942f2824f130e 0x70c0d78e2b0db2)) (q (w 0x310c470437186ba 0x326c0c7859511a2 0xa0c3ad8acf025e 0xa5c7b187a3150a) (w 0xcf419f81ff044e 0x6bc4818e2b06e2 0x3acc58682ad0386 0x17c1ae892d0772)))) (q (q (q (w 0xdc615a8077003e 0x22bc4d685ab19e9 0x104607d89cf13aa 0x115e4e782bb10c1) (w 0x1db64dd82bb10bd 0x2c044e78fed13a9 0x59422b82970f3e 0xcf419f830503fe)) (q (w 0xfbc00d8ec10822 0x6e40e18e2b0e8e 0x1044469416586ba 0x63c3e488e68823) (w 0x1d6c567812f0be2 0xa5c17587a3150a 0x104419f81ff044e 0x38ac0b282ad0036))) (q (q (w 0xdc40d781c30db2 0x1d1c03b81b9056a 0x7c02f835d125a 0xe646c58a9880ef) (w 0x5963c188c50f42 0x6bc4598cad11ad 0x2440b282b58372 0xd741b8c1c310ca)) (q (w 0x5bc3a3807888af 0xd74496845712ae 0x255a0b7c9ef003e 0x27bc00f835d06e2) (w 0x1dc496805f1362 0x1d1c759807886e3 0x15e464d4079803e 0x89c2388a850506))))))) (q (q (q (q (q (q (w 0x271400d824f067e 0x21944818bb313ae 0x22cc46b80790386 0x27c41b881b9035e) (w 0x263c4d889ef02de 0x1d1c02f835d00ee 0x1884530405f803e 0x2a8c3108a1480ef)) (q (w 0x1e63a38f6114c2 0x16420b7c4c915b5 0x2e7c65e806f0d96 0x9ec57e84f704ba) (w 0x41541f78cc10cc2 0x2245458747008a 0x11633b8a8d0c3a 0x1cf47b086eb0c25))) (q (q (w 0x19ec3b08b6c849f 0xaec71843718e8e 0x15e65fb88a688af 0x1a02148c291164d) (w 0x310a330c747130e 0x2e5c5d746cb8b56 0x214446985491aa6 0xbca3b0c8e111ca)) (q (w 0xdc63a38f1306e2 0xa047b0807710a5 0x70c624832306e2 0x7c02f829106ba) (w 0x2b5431082f280ef 0xdc61e583c7180a 0xd74462c3231891 0x128c59b8dca927f)))) (q (q (q (w 0x1b6446888e711c2 0x4240ef49e98386 0x286e19e833b190a 0x32619f80c91bd9) (w 0xaec42c8135109d 0xe044a84a1f9c7a 0x1dfc3f38ae50946 0x2b56715818f0ba6)) (q (w 0x38ec50f8ec90945 0xbc406481ff15aa 0x11441fe89e91436 0xa1c13d8b6d1642) (w 0x1d1c36c893f00f2 0x38ac0dc80770732 0x17941b8892d0386 0x17c148835d035e))) (q (q (w 0xe244e24077803e 0x22b203bc07700f3 0x179249fc9c10042 0x2a3256ac01f035e) (w 0xfbc16e8677049e 0xa441ae8c48849f 0x321c1204a8d803e 0x2c9e731832705fe)) (q (w 0x1ad417f8ed30481 0x8e43358b211ec2 0xb741568747052a 0x6443c187a108da) (w 0xb740e18e2b164e 0x64409a891c8d6b 0x49435a4b27874a 0xd7419f80c901f6))))) (q (q (q (q (w 0xbfc75a46b58386 0x332a59bce6311a6 0x2e5e6438d010c26 0x2e5a5d8cffb12a5) (w 0x2d8c429832705fe 0x18ac5d84b9786ba 0x2ece3ad8acf031e 0x24fe4c089b3127d)) (q (w 0x2cdc5d987a3052d 0x7fc5cb8a4b1c56 0xb741278a8d0d6a 0xfbc15681b91516) (w 0x6bc1ae80770386 0x24b400f805f0522 0xf0c4dd424f95aa 0x17c42f984a31766))) (q (q (w 0x70c71586d913d2 0x219235acacf0fca 0x1ad44d88957056a 0x1e8c529875b1046) (w 0x3243a081ff052e 0x11441fe85771436 0x9e414182c71642 0x38ac56a824f05d6)) (q (w 0x6e41f781c3055a 0x1d1c49681af00ee 0x7c148835d00be 0x19941c38c4880ef) (w 0xed41798f610c42 0x1f32064c7470766 0x7fc38687ad1f6a 0x32141c98b0f01f6)))) (q (q (q (w 0x6a127c33d0676 0x1d1c7b188fd161a 0x1614163438785f6 0x1794127838719da) (w 0x6bc06483ef055a 0x17c3a3807716ca 0x1de00f829106ba 0x1cd433e8fdf0dad)) (q (w 0x19ac33384010c26 0x11b40f540c98e8e 0x6441d3438787fa 0xa643d1875b0fca) (w 0x113c1c380c90472 0x4840ff822d085e 0xcec07d8109024a 0x32660881f5067a))) (q (q (w 0x234c47285491aed 0xe9e29088e110a2 0x1f1c30c8c271401 0x128c23b845d0fb6) (w 0x287c3b6842f87ea 0x10ba2c2c6d91c56 0x161435589bb1c7a 0x1ffc2f885f30a3a)) (q (w 0x1e0c51e8b690fc6 0x37b402783a70322 0x18bc31f84070862 0x4940908787046e) (w 0x7cc322833f01f6 0x13e36c8e2b1822 0x234c14b8ad71711 0x1f1a090ce2b0a42)))))) (q (q (q (q (q (w 0x11742c287db0c2e 0x128c25284770866 0x287c36c8e2b07ea 0x1742f885f30a3a) (w 0x1e8414c876d0946 0x13443c187e7105a 0x191450f818f0ba6 0x8de36c81211c56)) (q (w 0x38ec5d88e2f16bd 0x1e8c3ad87e5031e 0x7fc0908237052e 0x38ac36c80c9009e) (w 0x7cc0f883db0ad2 0xbc441c404f89f6 0xad409a80c90efe 0x27c443288b31e62))) (q (q (w 0x13c4d8895711ae 0x38ac1ae804509f6 0x6e41ed83990386 0xa440d7892d15aa) (w 0x7cc0f8801f00be 0xac451a404580ee 0x11411882271dc6 0x7cc1ae81b907b6)) (q (w 0x7c148807703e2 0x4946838a34808b 0xfbc1188227067e 0xa4403b835d008a) (w 0x198451a4045803e 0x7d40f887470036 0x1d2027c3b906ba 0x57c12d8b211c5a)))) (q (q (q (w 0xee40278b3303d6 0x17941c381f10e8e 0x13e608835d16ca 0x1aa42f9831d139d) (w 0x1e0c51e8b690ffe 0x1b6471587610322 0x122064c5e5125a 0x19b4064890502be)) (q (w 0x2712024c5e51282 0x12400d892d0822 0xcfc07d81251a0e 0x8c4113824f19e2) (w 0x13c1f782ad05c6 0x1145b281b90bca 0x30440e181af0172 0xd7403b81f303e2))) (q (q (w 0x7c3a3805f0522 0x1cf42308a72808b 0xbac14182c70e82 0x177c3a383ef0386) (w 0x13e7f388608093 0x273c26b808d15b5 0x218445788d31386 0x1d1c0e1801b00bf)) (q (w 0x6e400d83da80ef 0xbca05cc74707de 0xe8a064c3cb078e 0x120406483ef05ba) (w 0xd7404485df0372 0x48600f80451c6e 0x145c75a87030c15 0x4cc300874e846f))))) (q (q (q (q (w 0x277c0b280f28523 0xdb414889550cea 0x70c11b86f11ef6 0x3243a0873d0b2a) (w 0x24b41ae81b90902 0x12413c89030bc6 0x4841f782eb0506 0x6e424080c90386)) (q (w 0x38dc1ae80450bbe 0x17c4944049803e 0x4840e1804900bf 0x177c00f81b90bc6) (w 0x178c7604049808a 0x8de38882908243 0x2a4415aca5501e5 0x27844318675063b))) (q (q (w 0x1e1c2a1823712aa 0x49419f423783e6 0x8c41138ed3074f 0x6e411b8eb3085f) (w 0xa4211bc1c306ba 0x152418e443389aa 0x27844f288630cea 0x178c2ef843312aa)) (q (w 0xee41cd8240863b 0x48411b831d16ca 0xd740dc81c30bbe 0x7c71b80490bc6) (w 0x17c49680450616 0x178c2ef81c30616 0x1e400f81b9008a 0x17e3a3801a8093)))) (q (q (q (w 0x194a11bc1210089 0x21844a98b7d074a 0x70c14888af13aa 0x194c079430b86ba) (w 0x22c44f38675074a 0x70c2ef830b12aa 0x28a2079c5e306ba 0x2d8c0798f4f1ec6)) (q (w 0x3ce2ef81b906ba 0x2df417890610efd 0x254c8338021074a 0x23ec4c289c710c2) (w 0xc2e14888af13aa 0x218c33a82b501e9 0x3d618589551386 0xc141cd83991919))) (q (q (w 0x4dc0c7877f20ce 0x270c04689d5115e 0x2d9402f8861056b 0xd740e180f301ea) (w 0x178c0dc8b6b046e 0x177c024801f1c6e 0xe942aa405f808a 0x22ec4b080f38042)) (q (w 0x289c4898a01133a 0x23fc4c480f28617 0x255445889e713b2 0x271c0798952863b) (w 0x22bc4ea88fb130a 0x8dc1ae831d0522 0x7c71b81b916d6 0x1dc02285df0092)))))))) (q (q (q (q (q (w 0x177c02485e30372 0x28d402f801f008a 0x88c21780b880bf 0x7c40f9835d11a6) (w 0xd7421740f38bc6 0xf6c3308076846f 0xd7411b8cf90172 0x1de0fa81f103e6)) (q (w 0x89c19d829f01e9 0x7c40f9835d0172 0x1dc07981c316d6 0xad205cc5df0bc6) (w 0x2e443080f516ca 0x6e45b580f300ee 0xd742ef805f0386 0x178c024801f1c6e))) (q (q (w 0xb741f7405f808a 0x6e00d895680ef 0x20f436382f10c91 0xe945728b391602) (w 0x70c5be88648173 0x1d1c00d80b90efe 0x22cc4928b6b138a 0x177c4eb89f70372)) (q (w 0x124496805f11ae 0x6e00f80450bc6 0x7e377864d0e7d 0x223444084ed10f1) (w 0x193481f40459112 0xf3c73340498dc6 0x1b8c62b873f050e 0x2a440468a5680bf)))) (q (q (q (w 0x152c3818a2310e2 0x6c024878a8173 0x226a079c5e7051a 0xd7c07940f58e06) (w 0x2eb479e40f3879a 0x1d0439f86850dd6 0x17bc5488595144a 0x2340c88a771012)) (q (w 0x40437e81bd10e6 0x2eb447e4237879a 0x1d0439f86850dd6 0x17bc5488595139e) (w 0x63c5288952853f 0xa7c4048a77152e 0x270c0de8861011a 0x153c1e68241046e))) (q (q (w 0x8de2f3828d0036 0xa7e00b8f611849 0x5c009800d1201 0xe6e37e889c856b) (w 0x3cc11b842f9116 0x177c2f3828d0036 0xd7c02488e281e7 0x3cc469836d0e06)) (q (w 0xf342f3828d0036 0x22dc0b889dc81e7 0x1c1c5af417192ba 0x3342608a671762) (w 0x104c004802d010a 0x73418380fb0226 0x8d4724833f0ace 0xac433c8d3d0892))))) (q (q (q (q (w 0x1e1c2a1878b0dc6 0x3241dc83cb078e 0x3261af80270bce 0xb8416d801f05e5) (w 0xd7c0648cf9039a 0x1bf481b401f8bce 0x7c51a40c9982a 0x179c240828d0036)) (q (w 0x2c3c7a1833c846f 0xfbc0e68f770726 0x177c07982368867 0xb9c0e640f39d82) (w 0x2c34179423787de 0x11865018a0c88bb 0x3022079c0f31c45 0x11de37e8a871262))) (q (q (w 0x135649584c914b5 0xc8223bc4771159 0x306a27dca8909aa 0x220404d84c9026a) (w 0x145e43b88991112 0x6c2a784fb89f6 0x203a28ec5e7051a 0x14744d689cf1762)) (q (w 0x179c146801b0a9e 0x24ac0b28a868a3b 0x6c1cd84770136 0x3b8a1cdc5e7051a) (w 0x415439a822d0c76 0xee43a386bd0d7e 0x11de17181f5078e 0x106430986e9173d)))) (q (w 0x19dc5458a6115fa 0x2ec47f9455583ea 0x2fd41cd89ad0b0b 0x17cc4048a770aaa) (w 0x20c423b84c109e2 0x179428e82e3039a 0x179c146801b0a9e 0x1cdc3b90732))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,297137347494770285183347638311),(3,14647012050793696149510),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,123160269013145),(15,42041886251248269083668257849545072671),(16,2535548817783202240660741470543901),(19,1139547611097211064),(20,38884340952089902338810253204984905775),(24,8781650097513994772682),(30,1139543212648267957),(31,7160166015890538674075336108662798),(32,12886425686),(34,708167596529302829302966247448),(36,76473745663671870028185752),(37,7822338328240803946633),(39,106390785351392678063595606),(40,37782510941179011878084630),(41,58654720843010786032086032033536745488),(42,2535581007247792759327058047754287),(44,309514329630174494103362068497),(47,626472924476781947070337753152),(53,1071953480082833547),(59,1085473625686343853),(60,1835104),(61,85837127803408787347546131),(62,75264524470949539472613544),(65,114857140170669537115316284),(68,139104932995265),(69,12322888955985366491143),(89,4827763193918320733557128795766928),(91,4503205015900996322278172613755014),(92,4908937378827469791443144518344726),(93,71939794188743398680805580),(95,67708074074120446423572635),(100,1139547058120138920),(104,1085473625216540847),(109,52174511276858908223245567086349860904),(111,134702188167317),(118,7600923328665922953231),(119,8458230325794783856397525666996250),(120,981870484633411611),(121,626465065130622226790938574895),(122,133051108220952),(131,1288077325875011598),(140,5801442612927300169785577878724622),(143,2398346971400487747601),(144,14966972446),(147,8781708637711677890730),(148,76473561169208987493032109),(149,12322888955985366671374),(152,68915671624570731414888598),(153,3579082731498989117471),(156,9335174031210079281335),(162,14955417426364607916704153666395979791),(165,1139531115805270173),(176,837756402579759239),(178,710635920009830720334532567054),(179,1076465869292830766),(183,34155733482334572719087630),(184,65893320060410333447774239),(185,16175194158),(193,1982551),(238,194621209362531),(239,873790146729820294),(240,873792345753075846),(241,873796743799586950),(242,124804368777350),(243,103916131229862),(244,14905419600110310195234),(245,873791246241448070),(246,873793445264703622),(247,873797843311214726),(254,107214464712872),(256,15973605535),(257,828762947891486873),(258,8892357563211104788625),(259,41875732783975197844542025782923755692),(260,10847144912192706764806),(262,8633778846316015902747),(265,7121267470701444841606),(266,100066833784966),(273,136354408816670),(283,596754805902741702082668232856),(287,11142189231282564972561),(288,2031858),(290,10994736874783114616842),(291,747805852612901954708832616486),(295,298121584857189606256190213407248206676016),(302,837765199746654346),(303,1053944579064430763),(304,1053937981860438154),(305,1053944578930204810),(306,1053944579064422538),(309,16616688737389691836617105506075492358),(312,25942769225122153660684405521167855167062856146970),(314,1053941280395296874),(324,34156139337732942140547119),(328,56220806433131001501376543),(335,8966144560396730990760),(344,1139547611231748280),(346,8412697181297912905818),(350,9298239996914467348573),(352,71939314343690258917744775),(355,1071985917487882413),(372,7084382987553988771984),(374,1080969475564880016),(375,2744635),(377,8412544060560386654376),(379,16980517057),(380,136354072313943),(382,6752197464743073595478),(388,1094477525197996179),(389,343046002945913650865980711722617129369631),(390,76473487157030168680571050),(391,1089973376486105234),(396,623997044361407790157951033511),(398,343046002499700639585643962387530928308255),(399,8965946382771740328104),(400,136353266982990),(402,1917155),(409,12322825909438941618190),(419,1116998270905163831),(420,55617339958288329496215686),(423,3579060206900024057870),(425,12886425664),(435,626465065573366618506594238632),(437,1139547609419391129),(438,16644292638),(439,1982646),(440,344404805919885524617875656590405951406248),(451,8670956114573656211590),(452,15033172055),(454,827009836278876743022810619921),(461,189339731855487983785631238524204596190704860511199263),(465,626472621507313160879546400936),(467,977382286491435161),(468,123617277192009961460531234),(469,623987671570099846064101384208),(470,136349106233360),(472,2515266397298923014271456770277404),(481,911199131335221672207444549680),(491,1135012671898730652),(492,9187347846252058771629),(504,80273610948675),(506,355821206282387470),(507,282280555275775397087943393298),(508,16040878255),(509,15101190319),(514,11585037196439035723823),(517,9298167939875755753626),(520,5111761493604587513291915127341103),(527,5050916750347700426100897631043757),(528,100949106358957323512569887),(531,12027736546106405347334),(532,12027736550504451858438),(533,7674777890850203615367),(534,109413756493959),(535,16644243480),(537,310374741437821051600680690716158238883992),(542,824254950418882710),(543,589328375552165305186285469838),(545,15637995654),(555,13577312602188029485073),(556,8892357580805304238225),(557,12175328513094859710474),(558,76471494895159958922690728),(560,1080962878159519856),(567,981897982156300426),(568,1008905284121591904),(569,1053962173263995018),(572,5050916750347700426093199841665169),(575,9298140877039728304144),(576,1139536614840287388),(577,1032515441575152628214060523546),(578,16912449623),(587,148570638214975554762364370958),(591,626472924476619774048277495825),(592,1585329197751664719),(602,8670843516337842946223),(603,936862535504150670),(604,1085495067505451184),(610,1116991675178483799),(616,13024329144428969279502),(617,842259452384034902),(618,279803768576640410459014684697),(622,8412670175645416308881),(629,8892357587952331268290),(630,10551947481162623344671),(631,1008925627771396248),(634,11584825526706659303450),(636,1080981022584717456),(637,337599989004081442432428205646012437880863),(638,8265100726655300206736),(644,1139547611030290645),(647,133051108499480),(648,119860996235410),(649,8633923006042299809964),(650,133055538421906),(651,39881018510486676760595073695687630872),(652,76472232863998246252265550),(655,12987647368352238411856),(656,8855148803289835233310),(657,76169411027718040785748122),(665,194073935994894),(667,9664389136),(679,136354475475033),(680,86444985328456281931112477),(685,589326863472449989976341733542),(693,10552366373101231136782),(700,47524322924691855586525997143945371662),(701,9335174031210683580598),(706,86445058993850232116469791),(715,8966099502407942750342),(722,73450287164279157398061194),(724,14630469719),(727,1734183115005848895502),(735,8412710713539151020189),(739,7600896314764337471503),(742,139101979648157),(744,1049461873043996824),(745,1072128615400135867292757213198),(757,12987070831177098764368),(758,711654509138894875),(762,309519165923789313520106438673),(768,6862891406993494630427),(774,96723363809133160428929071),(775,1085491219147604103),(776,12214992912),(781,40047821151069788725447993925121147034),(786,1771099121151404851217),(789,871585959134056323021737304151),(790,176473696845838),(793,12282405043),(794,1621361843598065703),(800,131957033337000),(801,136355079848104),(805,13355929156955920621615),(806,9187577550176569983128),(809,86749614864629408065093692),(813,133054732099662),(824,73146875104243433854066857),(826,67403444263210696227151887),(828,9335174031211018780849),(832,41875732783975197696814950256160899241),(835,91280688606964826207805454),(837,1135039063399416012),(838,1080994218401956012),(839,1135037413930401964),(840,1135039063399170220),(849,1094498968963309715),(851,76473745663678469447049394),(854,9187564047073396785321),(867,940939013525403965817992208413),(868,981871590655615111),(869,12987070839973862826013),(876,1080977169931051089),(879,9187564047073329619089),(880,13724918087124272185396),(889,1135041812513849524),(890,1135043461982617785),(891,9298276039463032750258),(895,1103505066156212320),(898,2398328957001978265617),(902,8080601748622762098766),(905,71939277607841844432085131),(906,1134992874850230365),(924,837756402310529047),(930,29319698144468883715907598),(933,14351864145614343323654),(934,8781650092016033448070),(936,626472924476817976968210743453),(937,15089733908562725388294),(938,15089887040847405711394),(939,1878104952422088730),(940,3023169),(941,3514655),(942,3547451),(943,1860030631871299598),(945,14499591230488700059682),(947,72846451619420630209118346),(948,3318029),(949,3481873),(950,8855364976073895190575),(951,3547409),(952,3547417),(953,8707655931444491026493),(955,3416349),(956,3579060207453001211918),(957,3547421),(958,1139547609419653304),(962,9187573042176412975271),(963,626472923480504640305651679401),(964,1491031),(965,242),(966,14499591248083033849922),(967,76473745650139080577949864),(968,32342123247851515010080785),(969,106397794988025603334725646),(970,3219811),(972,3350823),(974,13023883234188380749871),(976,3481903),(978,3547439),(979,1089970077414260850),(980,119861331779739),(981,36272091640008663909163026),(982,783706608773414958),(983,3383611),(984,932341341543014539),(987,309519165923766777377276010522),(988,869298094524981417),(989,80273610948709),(994,3547457),(996,76170554586208780323364894),(997,14942313105852063088706),(999,80273610948710),(1000,7158165463545855164550),(1001,15052993570294320398402),(1004,66497856824778177679360139),(1007,1508768004556062768),(1008,7084382990303103352984),(1009,3481935),(1012,9335079443521531822237),(1013,3383639),(1014,3449175),(1016,3579078226246335963158),(1017,3383643),(1018,2842911),(1019,3514715),(1021,1139547611231568050),(1022,1080944184179867760),(1026,1099011914909311159),(1027,702641815480746012),(1029,1116972981198831736),(1032,4612122917624860860447),(1033,2434149150677748454006948261855266),(1034,3383659),(1035,3416427),(1036,3481963),(1037,623996741243968666982792257567),(1038,9335174031210683146397),(1039,6899906540716075704350),(1040,1053922586415644778),(1042,927820694921420881),(1043,4169450606599229603919),(1044,8191291231262410662027),(1045,8781708649257690808459),(1047,343045836853263882442530288901804912689286),(1050,58639839069355527435075730),(1051,136355885326525),(1053,16913465468),(1054,11585118278274758623261),(1055,37783211994004011390222362),(1057,209463475404888),(1058,824256598411174023),(1059,594281948617965981019356610574),(1061,94905289007684416478355482),(1065,1026919683100868776),(1066,8855301942176215605295),(1070,1441187618846343197),(1086,810742502202212376),(1087,1116992773347090489),(1105,8892402621749313249456),(1122,6973698022811108753576),(1123,3724635548803174591655555377533704620600590366),(1124,12215107614),(1140,1914073827399745550),(1141,601707171482019217629267410998),(1143,837749804301860922),(1144,864771402066083904),(1145,116010759078035),(1146,73450877460088965743984778),(1148,927821796849270862),(1150,98967590600790),(1153,1080963428250927248),(1154,1008886590141939808),(1155,8633918497494601515146),(1156,64080595611984007657504902),(1158,1139539910891774106),(1160,4169450593402942357552),(1162,626471110534659224960098320523),(1164,8781636581767243210946),(1165,623997043402050974995499638963),(1166,1292566082363998234),(1167,122609438769182),(1168,1135006073687965820),(1169,8412728724089973891266),(1171,98967590600806),(1173,10551929466763308425241),(1174,1425454),(1175,1080959577744744497),(1179,1121529913046163637),(1180,8781474434036165386382),(1181,122601586933790),(1182,71032730835103358228185226),(1183,5111677298568092508142013113450527),(1188,8929034874177625145431),(1204,55314186107630342338822174),(1209,133050571350032),(1222,911200037070355696843114283038),(1224,133605831188693),(1225,133605831123122),(1229,24181431311148993462222862),(1231,2951834876848101343246),(1233,2914918868503522131982),(1234,1855611147165237296),(1236,1139540462795194525),(1256,2914878330610391531537),(1279,846779546028318867),(1290,1026919682631098536),(1293,7158165463548002771082),(1295,4868238866329340970683740094455835),(1302,9187559537424844873895),(1303,8264925050529462878257),(1304,1026942225639678146),(1305,8781650092016033931406),(1306,248),(1307,2031798),(1308,9298212975316300472413),(1309,11142049619144025038865),(1310,3383583),(1311,2629919),(1312,1445681871819456550),(1313,157784281153584),(1314,9150666047626010296409),(1315,1288079525166702614),(1316,10201538584),(1317,16644833376),(1318,846779546229465235),(1319,157784281120816),(1321,3383599),(1323,194065882857486),(1324,3579064711049407283214),(1326,1080943082252017745),(1327,1139547611231617208),(1328,71335294344913888814252206),(1329,8965959893570152480902),(1330,100617260703894),(1331,3579064711049407315990),(1332,2031702),(1333,1058466873409683663),(1334,130857723322563),(1335,100615380738099),(1336,1026940026280878283),(1338,139104932954300),(1339,3547423),(1340,1058448728514674830),(1341,2031703),(1342,828762948495417479),(1343,309519165923712734181814820878),(1344,1441214007528063023),(1345,8855419025868775497821),(1346,869297544769151130),(1347,16644522042),(1351,12482961466),(1352,1585329197751664657),(1353,16644571200),(1354,121),(1355,1288079525166702606),(1356,11142315338119512449038),(1357,747772005199160331514836926478),(1358,7084400972808057208860),(1359,8965991420966902775942),(1360,282280554095039643588122443794),(1361,76171182144862937689718954),(1362,109962371203209),(1363,109413085282471),(1364,1062978716488294539),(1365,1085496714558021771),(1366,166578092195854),(1367,936862535503962271),(1368,139104596893867),(1369,1445688469694529562),(1370,76473229064756467697295516),(1371,9335137999663073198253),(1372,626465064577174835047200055360),(1373,19647258430254539801411598),(1374,1771099121151404851214),(1375,176473696813070),(1376,2398346971950243561486),(1377,1121529913448792245),(1378,869297544769192109),(1379,37783396492990289057349692),(1380,4612172460518827057181),(1381,1121530463808848073),(1382,80273610948694),(1383,3514721),(1384,2892097),(1385,176478126571600),(1388,24181431293134594952708110),(1390,3121473),(1391,3579082729848245289008),(1392,2892123),(1393,27808651491857247890653210),(1394,3416379),(1395,2580767),(1396,37783211917454912755327005),(1397,1134987379708313724),(1398,9335079445721964413122),(1399,8191345281055478882458),(1400,878304192523108507),(1401,122060556427459),(1402,8855446014478036377647),(1403,16980418780),(1404,9335061411529963667552),(1405,8781442908839042203787),(1406,9335079443522806939842),(1407,2892119),(1408,3416445),(1409,1121496924475826326),(1410,73450656261288018413158559),(1411,8781582520977380950175),(1412,454634856505781752285016908601761049657410),(1413,133606032556210),(1414,16980418748),(1415,103366643826827),(1416,70727990267133884027461647),(1417,1589797059895279630),(1418,94904624852840169098043423),(1419,8781708627814328426662),(1420,1062978718233223343),(1421,3579064711052628901902),(1422,136355683762240),(1423,16241918016),(1425,16242180192),(1426,1445717610041507888),(1427,37781108803954885181751310),(1428,7084252339178893434944),(1429,1085473625686343855),(1430,1139547611231699122),(1431,111230030526305587991805976),(1432,2398346971951317434382),(1433,9298240007917838819515),(1434,3383631),(1436,3416411),(1437,626472924403017505269532344504),(1438,1139547611231748312),(1439,2744607),(1440,2951834874649078087697),(1441,8965991418767879520390),(1442,1139541010403442861),(1443,13423403142),(1444,828762948629766294),(1445,1292583126337929242),(1446,1134992872366907451),(1447,837755299443515453),(1448,8929061886975671803965),(1449,2398328957551734079502),(1450,1026919682966642856),(1451,95668787273862),(1452,74962293218737005824180392),(1453,8781519474430888452238),(1454,1982567),(1455,837756402579324955),(1456,58337570707452373950128295),(1457,16711983288),(1458,842274297670213779),(1459,1085498366644265136),(1460,3481969),(1461,1135030266030686301),(1462,1071985917487980717),(1463,1080987070167130256),(1464,74960522106096258035064984),(1465,1441187618644942865),(1466,4612208486566060326968),(1467,102816753819802),(1468,1445688469694595098),(1469,9335151511563212128460),(1470,10551947470166701629457),(1471,2398346971951317467150),(1472,1139543211641364653),(1473,616559428347343398083389521968),(1474,1711502556964683836),(1475,71937949244090909535092874),(1476,100952906707996479672533006),(1477,9298167940976341516444),(1478,175934544551992),(1479,623980117333645621126086623388),(1480,5111763965556690314089785361506460),(1481,76171218835662161023672476),(1482,8892357580805304344770),(1484,71939757236704607076925582),(1485,596759038729692485308101558416),(1486,1071985919098216587),(1487,1139544862318485724),(1488,626466576841461225469628711106),(1489,12885614656),(1490,1071960626908471438),(1491,1071952929991499918),(1492,68915893003518413156712602),(1493,1288061931101593614),(1494,1085473625686335657),(1495,139102986403949),(1496,837755298369495067),(1498,122060489121946),(1499,1085491220020134095),(1500,1139544860908855483),(1501,71939646493174924548374592),(1502,109412398870107956040917039),(1503,14020088508102268911676),(1504,32340979549720044529565710),(1505,8412728729038447247554),(1506,7084252354570109820987),(1507,1026942225639629000),(1508,113812541137055),(1509,8191291231262544814215),(1510,9187505493132019597506),(1511,1116998273120706712),(1512,623997044361407790160098787528),(1513,73450656274819708553101480),(1514,9187577558973133029576),(1515,626471413208890032881827225804),(1516,101716503879814),(1517,824256600021844102),(1518,111225344855148633803726895),(1519,1094477526070509718),(1520,1094477526070542490),(1521,869297544030929050),(1522,139104060383445),(1523,981870486445580315),(1524,9039899997201130422428),(1525,16617114724944771795730637837180223498),(1526,8966135555399117086874),(1527,1585320401323089945),(1528,708163967980767366316370124847),(1529,136905573990569),(1530,708172432232581287819933990959),(1532,827000166606345294115502506031),(1533,6973675491067398676618),(1534,1288077324264357913),(1535,1094498968359362743),(1536,828762948898046099),(1537,3394610777814538117142),(1538,1139535513248047272),(1539,111230030490276790972842000),(1540,26296350451642499535708185),(1541,139104597278893),(1542,70730351792736862400528588),(1543,1441220604597829661),(1544,100616656593031),(1545,986391685037965471),(1548,134702725243050),(1550,8855274904080005603375),(1551,1288061931101593622),(1552,106115288711321),(1553,8781650092566124912779),(1556,8966176068551893532811),(1557,15938549891768062181424),(1558,97318457368710),(1559,1022417731398590602),(1560,37782916774043986845720624),(1561,1094498966950027442),(1562,193528073035868),(1563,9187577559523492823249),(1564,133605830926517),(1565,4612122915974116999197),(1567,8855491099955487432747),(1569,1585329197751697487),(1572,828762948696916136),(1573,824256049930616982),(1574,869295345343209638),(1575,950360688727310483),(1576,1121529913046130869),(1577,71939277558301698171396231),(1578,1121523865061335251),(1579,1139547611231781084),(1580,8892199937224012447774),(1581,15772401871),(1583,71032804631083553853604034),(1584,131957033336999),(1585,1121529911972389045),(1587,12765561280205473407007),(1588,616566986015765833424005963970),(1589,1099011914909565140),(1590,16175161566),(1591,3579082725451138416654),(1592,1121530462735163576),(1593,29319698112943135964520465),(1594,1121530461929537689),(1595,193528878342224),(1599,76473561164708137047490754),(1600,1418702609883824188),(1601,1288072926217846801),(1602,101167352135815),(1603,1121530462130938039),(1604,1053937981860438159),(1605,2312442300053332916468614301057042),(1606,1032515441575152628765896966170),(1607,134156726722611),(1608,981886983818403975),(1609,4169319985712931749905),(1610,10551947485558790660121),(1611,1094475876803010707),(1612,9187573029531962040467),(1613,1139540462862344379),(1614,828762948696940713),(1615,1292601820317450300),(1618,2398346976348290105366),(1619,76171182144862937690120394),(1624,111225787599529900205940815),(1625,15772426447),(1626,5132066196407620016681475903127746),(1627,626472924218563573681246240962),(1628,12765709898993713274909),(1629,344406467860582930799628387324907956338844),(1632,1085498367919333552),(1633,8892389113150192607367),(1635,1139544311555612853),(1638,4612208489316651565116),(1641,1504313881341321230),(1642,1121498024323154006),(1643,2434178864865468816020628893401122),(1645,1139516821147566234),(1647,1585335794821431325),(1649,1139543212648243401),(1650,1058449279075721355),(1652,3166841946425577600608726120151796729356886022),(1656,1094477526137757862),(1657,1585335794821365789),(1658,34155733486838173420216342),(1659,2150183021712667094620374800023562),(1660,1121502422705299632),(1661,8929061901822569136274),(1662,16711983320),(1664,9187505488733100589209),(1666,7637771797866612899974),(1668,1441220604597854264),(1669,1441220604597854256),(1670,1139547610493149365),(1671,1139539913106481325),(1672,1139547609687875765),(1673,1121529912375042229),(1674,842273747780214938),(1677,1139547610493419733),(1678,1121523865061089449),(1680,1139531665762648237),(1681,37782510941183410327478320),(1682,1085498367919128657),(1683,8966176069101918019757),(1685,626472924476854024459007885506),(1687,1080992568329224366),(1688,1067475172176052429),(1689,68916963058805820916039834),(1690,1585320400987488281),(1691,1094478076094898330),(1692,1121529911972421813),(1693,1139544862318100653),(1694,1121530463741477031),(1696,8965959894120512471208),(1699,1058466323519676623),(1700,96722330359086483117670447),(1702,9039931532844889342146),(1703,9187564044322335940742),(1704,1139544861915447469),(1705,4169450602750334599185),(1706,564567761377705758646892470426),(1707,71939277558301698439864459),(1709,123616834470152191827386402),(1711,911199133549191299056666550380),(1712,8966176086144348250251),(1713,71939757236698559762514059),(1714,1121529913046376658),(1715,16175055055),(1716,5111783787106199801156788100366530),(1717,76473450479740094625972418),(1718,8892402627796627038377),(1721,15973703887),(1722,4169432588351825379376),(1723,4169432588351825117201),(1724,71939277558301698372518023),(1725,13577348635934461657136),(1726,1288077324264349710),(1728,9335174031210079535316),(1729,1139547609419415733),(1730,1139544861915709645),(1731,626472924403076050965243756749),(1732,1139544858761240749),(1735,623997044361371742119478616244),(1736,4612208489316382900253),(1737,711653963477475462),(1738,12765561280206010277917),(1740,116009685147786),(1741,37782510941183410327486512),(1742,4612122915974116933661),(1744,1441214007528095791),(1745,1058448728716075162),(1746,1441187618846277661),(1747,37782510941179012280967216),(1748,14020088505352482938909),(1749,8781713157803979694253),(1750,1058448728715903115),(1751,37783101309046965024546833),(1752,123615100291544634567647238),(1753,14020966716625669070901),(1756,1441187618846318617),(1759,133605831155925),(1760,71031845175179849388621963),(1761,309514329630138468605683425297),(1762,8892402596458196713614),(1763,71939277553795349765021835),(1764,119861331779730),(1766,1139544860908757171),(1771,119861331779735),(1772,1094478076094881962),(1774,4169401058206027431950),(1775,8892402629995650326701),(1776,1288079523287638030),(1777,71939794188743396533059756),(1779,1657454962584191024),(1781,8265082710607321956496),(1782,873796744135131270),(1783,8597124086889448800398),(1784,71938244391981243870298246),(1785,8892402627794479456427),(1787,1008928376214077536),(1789,73146875099734884410867846),(1791,76473561110659443088392348),(1792,309519165923789295375412863002),(1794,15369437304),(1798,8744666513181148037259),(1799,11806479192865622056977),(1800,1072111691360620170398830813226),(1801,7158165463547197513866),(1802,9003020029747459407968),(1803,76171219020329538498928782),(1804,5111645121197224941776800146776220),(1805,14020088509751939129404),(1806,14564253830),(1807,9187564047075276095689),(1808,1121528814205788361),(1809,1572928),(1811,1966192),(1812,711647911263723535),(1813,927828394320977935),(1815,12322888959833724805134),(1816,13577312602188029493265),(1817,8264843975289668640829),(1818,166038135464103),(1819,182),(1820,1914091971288039472),(1821,7600896314770914394139),(1822,8855274911783164182555),(1823,1085496717980573866),(1825,13825138766),(1826,1687630),(1828,1121502422369714342),(1829,7600923336362504347663),(1831,8412584591307564245127),(1832,579413066993516285054074077322),(1833,837768498281513018),(1834,986391134678106271),(1835,71939498793112749145948328),(1838,846779545692659851),(1839,71938244450550581296488618),(1840,71938244450550581296488621),(1841,810742502202261534),(1842,76473708734137883092770989),(1843,864790096045736000),(1844,824256600088977543),(1845,76171477315281164759933111),(1846,1085464278964977830),(1847,1080994218401956011),(1848,102816283992218),(1849,102816753819818),(1850,71939461931154746920763562),(1851,121510666330258),(1852,8781492448434943377550),(1854,1134992874514653275),(1855,9003105614084372316335),(1856,5050916750347700484649892280025264),(1859,70730351788228314701971594),(1860,1585320401054588945),(1862,16040878251),(1864,16175194339),(1865,1139547611231781052),(1866,13319008618069786681350),(1867,9335151511563211866284),(1868,1139513522210095274),(1869,7195099482442733838508),(1870,8781708649256550097071),(1872,8633787863964255625246),(1874,76473265980763713637466300),(1876,623997044361407790157951041703),(1878,589330187723269991831885406374),(1880,16443531443),(1881,1139516821147680944),(1883,7490215850328657715346),(1885,9335174003719671251113),(1886,596756016009306079611686912194),(1887,10604044318),(1888,1294366),(1889,12765628834750780792858),(1891,10603913246),(1894,1139544312226742454),(1895,1058466322915647630),(1896,1076488417939357864),(1897,1121523865061171383),(1898,1031447472318914647),(1899,927825092632322126),(1900,134704335896755),(1901,1103483076057931942),(1904,1139516820946280621),(1905,8929061902373466046630),(1906,15772401839),(1907,1523770),(1908,1071984816164249742),(1909,1044958271201542233),(1911,136904567423128),(1912,76170591776981236353024093),(1913,123159866613912),(1914,15772377295),(1915,4612208486566060294173),(1916,589330491504445070058420650126),(1920,869298094457921712),(1921,4827778044664619290737872855204008),(1922,616567892451844588970341572791),(1923,37782916841612276182507549),(1925,981899631557959818),(1926,76170591479687581155328059),(1927,4969789582975919384090414312243342),(1928,73146875086226835918618791),(1929,132507124932784),(1930,101167351849095),(1931,37783101309056312685486140),(1932,1004403884255658143),(1933,71939277553778303576400006),(1936,9187577558970179969174),(1937,71938244396500787288752267),(1938,869281595943796752),(1939,15973703839),(1941,58639691477383589835980938),(1942,589318098354388868700751118474),(1943,1121523863249158325),(1944,8265069165717538734161),(1946,1094475876803190950),(1948,39549157744366023161490262293113553030),(1949,71939498851661743459262606),(1950,1116991675178483832),(1951,8781708647057862017163),(1952,37783101309056312416796689),(1953,8043492070650799120522),(1954,8892389086209204658342),(1955,1049431082355728518),(1956,1013430877135913114),(1957,8892272009660182266008),(1958,589328374592853540312551121064),(1959,9187564022332975931565),(1960,70729281732942006387622062),(1963,9298276039463569621170),(1965,76473708765689468830515373),(1967,8965959894120512495790),(1968,124806650757288),(1969,8412557571359201657000),(1970,564559297457987292910505246854),(1971,8412526040113757872262),(1972,869297544769167533),(1975,1085463728873414798),(1976,15680295474736128458800),(1978,1090000867967975594),(1979,68915893003520062491336849),(1980,869281600037437456),(1981,1094478076094898346),(1982,68915671629080378759020712),(1983,1094477526137757831),(1984,68915671629080378624761991),(1985,1094498966681591986),(1988,995412080042664082),(1989,547230857286301562250231775387),(1991,1139547609755197624),(1992,136903225057464),(1993,75263934283211826116313222),(1995,8781492450084345192587),(1996,828762948696760467),(1997,1657454962584387632),(1999,76171182144862937689759914),(2003,711652314142826630),(2004,5111783787408689352836095596200105),(2005,9298280542513306992820),(2006,1121521114201645228),(2008,623995229164649726271867469996),(2009,927840490828922958),(2012,1288072927291629590),(2013,589316285113278448538756702378),(2014,8965986917367544127627),(2015,1099011913835569335),(2017,1076485117055426698),(2018,1288055334031802385),(2019,711616023278788623),(2020,828762947891437703),(2023,123315045737123898500644930),(2030,1491030),(2032,8781708621766947094667),(2033,1094498966614499475),(2034,106112603570204),(2035,12987070839973862924305),(2036,8781582520977380950155),(2037,702630267856855126),(2043,8781474434586323828871),(2044,1121530462734844057),(2047,8892402629446632841386),(2050,13577312602188029632529),(2053,1094498968896159890),(2057,869298643206905942),(2058,106113408876560),(2059,8781663609412321386690),(2061,18136064199188363872485390),(2062,1121529912375124149),(2064,131957033476264),(2070,564568668182832007651624870082),(2071,12765583798204147130397),(2075,1139516821281767510),(2076,11584825526706189361181),(2079,1139547611231649980),(2080,106394364528717360876232796),(2083,596759038434531075377449156784),(2084,7121150339721562824751),(2085,14020088509750865256508),(2087,626472924550663518751311913154),(2089,1139544311153205436),(2095,1292559484488859662),(2098,264946977058585754074440089626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d423bc1651255 0xdc4729887d0136 0xf1c1cd8fb3206e 0xa3400d83b90796) (w 0x93a1b8c5e70bca 0xab47bb833d149a 0xb841d1424f87de 0xdc41f781cd05b6)) (q (w 0xdc62f3828d0036 0x26c26484d10be5 0xdc4777801e8737 0x7e2f3828d0036) (w 0x179c146801b09f5 0x130416e8ab686e3 0x26c37e87791e7a 0xdc63a383710642))) (q (q (w 0xd9e1b383050481 0x6c2a785e506e2 0xd6c06485e7051a 0xdc600f835506be) (w 0x13243a08685139d 0x1ffc2f785f30b2a 0xd9c5d8818f147a 0xdc44d688fd0136)) (q (w 0xd7c1ad854f0192 0x6c2f2801f06aa 0x26fa00fc5e7051a 0x17ba064c8890ab2) (w 0x26c0b743679506 0x26fc37d89b682df 0x13c61af836c86e3 0x1aa200fc01f1d81)))) (q (q (q (w 0x2da44e788610576 0x1b642f988030dfa 0xf343a0866d037a 0x274c26a8a2489f7) (w 0x13ec2f3854f113a 0x179c146801b0a9e 0x1bf447e44fb86e2 0x13ec342851d9e7a)) (q (w 0x179c2f285c10e82 0x6f436c44fb879a 0x216427688628aab 0xad64ed82b48c17) (w 0x6f434282dd1735 0x13ea2e6c7470b9a 0x7c1aa835f06b6 0x2a140be874089f7))) (q (q (w 0xfbc58682f30506 0x15ac14b4613879a 0x147a2b5c7a514ee 0x173428fc2830db2) (w 0x11722e6c3cd0bce 0xc9c624445d879a 0x213231fc73f0c77 0x32426588730ab2)) (q (w 0x18fa064c5ef0be2 0x22422e80c90b2a 0x179c146801b05d6 0xfbc0de88090b9a) (w 0x379c52240c9879a 0x150c2ca87270e82 0x8c436c85f30be2 0x202441680c905c6))))) (q (q (q (q (w 0x6f41568e2b0ad6 0xa3400d84fb07de 0x32600f83cd0bce 0x2cd4463445d89e2) (w 0x173440487ff0f4a 0x1d1c17986130506 0xfbc15681bd11b6 0x2ebc6a944f1879a)) (q (w 0x8c42f28eeb0b82 0x6c62c88e109e2 0x21441f782ad0bce 0x7a2278c3cd037a) (w 0x87423d807f0ed2 0x30c251805d04da 0x2cd414b8295018a 0x20243ff87a50ede))) (q (q (w 0x22447285590be6 0x132c27883111206 0x6f41568e2b10a2 0xf340b6845d07de) (w 0xa3400d8879003e 0x234446c88c30bce 0x1dbc08c401f8192 0x24ac4b640c394ee)) (q (w 0x202408cca770193 0x165402f8b1e843b 0xde455c821d0be2 0xa3400d88831cce) (w 0x13245dd405f8bce 0x17ca188c7470982 0x25f42ac8311043a 0x220c1b1822f0466)))) (q (q (q (w 0x8ce2f3828d0036 0xfc53b8a971295 0x15642f7896f1012 0x1cfc4be85950b82) (w 0x17c194832b06b2 0x392c441896b0466 0x6c079801f119a 0x2c7a01fc5e7051a)) (q (w 0x156439f897d0dc6 0x8742f885f30b2a 0x220c4b58ab907a2 0x6c079801f119a) (w 0x2c7202fc5e7051a 0x165439f86ef0dd6 0x360c4be421d8bde 0x1ffc10e85430ab2))) (q (q (w 0x25ac1e780c9147a 0x3cc00f88cd1106 0xfc2f3828d0036 0xc4431c8a928193) (w 0x132c4bc885b05ca 0x8764b585f30992 0x2c7a119c70112f5 0x150c2ac897d14be)) (q (w 0x399c08c8809043a 0x25ac01f805f0192 0x3cc00f88cd1106 0x73c2f3828d0036) (w 0xa3400d80f3003e 0x32ec3a0401f8bce 0x1a1469d82dd1eb6 0x270a01fc3cb0e8e)))))) (q (q (q (q (q (w 0xd7c51a405f85f2 0x66c15686868193 0xf2c06480f387de 0x252208cc8090f4a) (w 0x73e47e8b05002e 0xeb41af804912e5 0x4640d8809110c2 0x6a424081cf0796)) (q (w 0x17842f3828d0036 0xfc36c85f28233 0x33e201fc5e70a9e 0xfc1af80270a3e) (w 0x17841e581b10352 0x2c14120403f8bc6 0x16542308af70112 0x152c2f985ef0992))) (q (q (w 0x46401f887d11fa 0xfe2f3828d0036 0xc841af80490cb5 0xfc7d989ad0796) (w 0x178c2f3828d0036 0x240c04483a2807f 0xd541e38f010362 0xfe146803f03ee)) (q (w 0xd6c1f7819b1691 0x4661c688628093 0x8764a98be70701 0x272c2cd808b19d1) (w 0x271c4a98be710c2 0x222c45788fb130a 0x21ac31784568117 0x1e2c38382b11426)))) (q (q (q (w 0x179c146801b0116 0x4644e1408b966a 0x2d72045cb350116 0x26ec3b689b7093e) (w 0x1dec5b4808b10be 0x17cc40487ff1006 0x178451a80270db2 0xee41cc81a9042e)) (q (w 0xfc1ad81b10092 0x1e1c2a7408b8bc6 0x1241dc808b0a86 0x6c01f81f306b6) (w 0x3c6201fc5e7051a 0xfc711408b845a 0xec060401f803e 0x1d943eb807f0852))) (q (q (w 0x114c3a5875310b2 0x50413381bd0df6 0x128c25280fd01fe 0x394c476894d12ca) (w 0x13b404d8191031e 0x1dbc53b816d06da 0xfe3ff8b351012 0x132c7bc81bd0c15)) (q (w 0x15a44048a77007e 0x132c0de847e807f 0x4662b485f30bde 0x202401f8a770089) (w 0xa3400d849d0232 0x218201fc5690bce 0x2fc4111804596fa 0x17bc2cc89d48233))))) (q (q (q (q (w 0x46451e87ff0283 0xfe01f8a87037a 0x85e37e881b150d 0xbe60c8808d10b1) (w 0xc462f282170445 0x153c2b485e7007e 0xd542f3828d0036 0x13b41b6403f86be)) (q (w 0x15e21c6c80914ee 0x17921d1c8cb0b8e 0x14a1d6c5690bce 0x23ec4c288af16fa) (w 0x88c4a9888b13aa 0x179c5b5828d0036 0xeb44048a770ad2 0x15a42f38b6b0bde))) (q (q (w 0xe3453b83a2875b 0x153a1c6c5691012 0x114e2f3828d0036 0xeb42f282910445) (w 0x15a401f8b6b08a6 0x30201fc35f0bce 0x10a4201803b00fe 0x1d2c25287d70eca)) (q (w 0x4fc07f84cb1b62 0x63c0c88861027a 0x26c13381bd0df6 0x23ec4c288fd13a6) (w 0xa3400d88d31116 0x1dbc53b816d0bce 0x2a1c3ff8b351012 0x26b480a84cb0be6)))) (q (q (q (w 0xdb4495889c8077 0x24ac473407f8dfa 0x29dc03f40c1913e 0x38ac0c8407f9012) (w 0x222407fc101037a 0x202453b807f1276 0x1bf40de88728807 0x100c2f984298996)) (q (w 0xd541af803f0076 0xc842f3828d0036 0xee1af83550076 0x88c201c2171385) (w 0xfc1af803b0bbe 0x11762f3854e8077 0x11ee4d6858511a5 0x270a240cfeb13a9))) (q (q (w 0x29dc23dc47b0bbe 0x127e24085ef1012 0x13c64448e3b17f9 0x22c427dc101183d) (w 0x13c42ef888d12aa 0x202453b807f1276 0xa3400d845d093e 0x24ac43b407f8bce)) (q (w 0x6c06085ab0f92 0x22fa28fc5e7051a 0x15e637e883b0b56 0x161645685ab1381) (w 0x1fc2e6c5790bdd 0xfc22e803b093e 0xd7c2f3828d0036 0x38a42b5836c8077))))))) (q (q (q (q (q (q (w 0x4644a9403f9012 0x5044048a77007e 0x2df45fe884c807f 0x2340c841198286) (w 0x46439c82f88283 0x179c188803e8233 0xa3400d854f0ad2 0x114469403f8bce)) (q (w 0x464763404592a6 0x202453b82f9808a 0xc462f3828d0036 0xb7403e832705e5) (w 0x273c03ecc8716c6 0x1647f3860b8a86 0x254c46989d510c2 0xb7418f89208c27))) (q (q (w 0x2a443818a271456 0xa342f7859908fe 0x3f9c426431f8ad2 0x152c03e8899113e) (w 0xc44309831f0a86 0x179c146801b007e 0x15ac469403f855a 0x270c33a8d7c8623)) (q (w 0x132c5c4431f911a 0xc442b5885111a2 0x247a309c2ad1c56 0x2cd430985df063e) (w 0x6c40487ff14ee 0x218218fc5e7051a 0xc82309c9ad0996 0x17cc0de86130852)))) (q (q (q (w 0x179c146801b08ba 0x17c41e1860a8643 0xc44309882d0be6 0x14da188ce2b055a) (w 0x7fc79a43c38996 0x4043818abd137a 0xb7417983c31112 0xab45b185f30db2)) (q (w 0xf0e2f3828d0036 0x1f431786d9165d 0xf0c2a1854b1dd6 0xa3400d856b105a) (w 0x3a221e1c2ad0bce 0x21e442888d10a96 0x38ac19083110786 0xc7c2f3828d0036))) (q (q (w 0xec1f781bd007e 0xc7e2d489c28623 0x6f401f83110bbe 0x22ea01fc03b07de) (w 0x1354188ca270b56 0xc862f785170b0a 0x150c2a58d1301e9 0x179c146801b0642)) (q (w 0x23843e48c4281eb 0x21f21e1c8e711a2 0xc842a7854b01ea 0x3d62f3828d0036) (w 0x258423080ef1175 0x310c3bf8a271c7a 0x3d4240847b135a 0x2fbc4e140f58786))))) (q (q (q (q (w 0x3d42ef888d16d6 0x3d62f3828d0036 0x29dc2b5809b09e1 0x179c146801b1d8e) (w 0x2dac18e4429855a 0x10a42ef891f063b 0x202403f8a7708f6 0x21e207ac5e701ea)) (q (w 0xbca214c2910a96 0x114c67e8c870c76 0x39f414685ef0a86 0x2ec407788fc88c3) (w 0xa444a989d5115e 0x17b407745a99cfa 0x239c46588a11cc6 0x39f423088010b52))) (q (q (w 0x8dc0e682db01ea 0x6c01d83ef007e 0x117201dc5e7051a 0xa3400d85431da6) (w 0x2a4415e403f8bce 0x17bc36c85df08fe 0x19b46a940ef8be6 0x15ac42888e1118e)) (q (w 0x1e943a3828d1c56 0x3e44239842a81eb 0x1b342b38f9f081a 0x28d43908ed30a62) (w 0x44c0048f1504ba 0x1ffc59a80f50bbe 0x38c01f80ef1012 0x8c419f833b1dc6)))) (q (q (q (w 0xab417082e3044e 0x7cc0f8835b07de 0xa3400d87470076 0x132c434403b8bce) (w 0x54c68a82f31f66 0x117201fc5e70bca 0xfc2f9854300fa 0x2fc542403f85ba)) (q (w 0x6c0e6803f05d6 0x280a01fc5e7051a 0x2dac2c2824f0992 0x6f42f385f30bde) (w 0x10ca05fc3ef05ce 0x117467e8237849e 0xfc0de80bf0a86 0xec2f3828d0036))) (q (q (w 0x53441a403f87de 0xad405fcf631a2a 0x152c0de80ef05ba 0x262c44689c30866) (w 0x93e1f785e713b6 0x283c4d580bf1241 0x150c03e854e817f 0xb7405f85990bde)) (q (w 0x275205fc3ef0bce 0x190212ec89f0a96 0xc1464386f3081e 0x2b142a18eeb0a9e) (w 0x2fc48182eb01de 0x177c12783ef039a 0xa3400d803b007e 0x3b544e440bf8bce)))))) (q (q (q (q (q (w 0x6f473e84330bde 0xfc2ef824f017e 0xec2f3828d0036 0x1d1c789861a807f) (w 0x2fc16e84c4817f 0x18ac2f281530726 0xd542f380ef0c26 0x2fe2f984c106be)) (q (w 0x2fc0de85790901 0xa3400d845d0bde 0xfc1af803b0bce 0x93e2cc883a817f) (w 0x177c2a785ef00be 0x6c01f835f017e 0xbca01fc5e7051a 0x236c0a98a851a2a))) (q (q (w 0x38ac0e6856b0bca 0x8da02fc28d0036 0x15aa05fc1bd0036 0x2fc46d89b50136) (w 0x2fe1f782ad051a 0x17a11bc5690bc9 0x17e1f782ad017e 0x4040de86750321)) (q (w 0x276c44689c30866 0x177c146801b123e 0xcf46428112817f 0xaf668a82fb029a) (w 0x21a40a0c1010281 0x23f41798c5910fa 0x234426442b85ba 0x13160c7846197fa)))) (q (q (q (w 0x15ae4308fc511a5 0x4bc2b584c5103d 0x10ac1758ac5150a 0xa3400d81cd057a) (w 0x32544e442bd8bce 0x10cc46d8893116a 0x177c05f82bd037a 0xa3400d83ef00be)) (q (w 0x23f202fca770bce 0x398c43e8fb31256 0x222408089ac817f 0xaf60c7818d0136) (w 0x349c215c3251cd5 0xd7c28e824106be 0xfc404805f06aa 0x363c120403f8076))) (q (q (w 0xfbc113823119e2 0xec01f81f306b6 0x3b5c2c285ee8077 0x17cc6928320807f) (w 0xa3400d8747093e 0x1b2c44c405f8bce 0x1204621443390ee 0x974219854b139e)) (q (w 0x129429c84808867 0x10cc35e84c10be2 0x6c3a3803f0136 0xc72262c5e7051a) (w 0x147c61a431d8bce 0x10cc53b86bd08f6 0x17c262803f0fce 0x179c146801b0e8e))))) (q (q (q (q (w 0xf0c3e4904080bf 0x17e3a3805f11ce 0x24ac43b81351101 0x11ec76382bd09e2) (w 0x6c02f880914ee 0xa041e485e7051a 0x1d4a02fc03b050e 0x1f4c049809701b2)) (q (w 0x154c54b8021183e 0x26044a888ad0ca6 0x27044d9888911ee 0xf0c1858c43099e) (w 0x17c426084370d7a 0xa3400d87470bde 0x2fd2049ce7d0bce 0x15c4121845116da))) (q (q (w 0x1fcc1d185ed0706 0x20243ff8a770eba 0x17c2b48e7d0126 0xbcc1e48281050e) (w 0xa343a38b63118a 0x127a02fc03b0732 0x6c049c45d0b9a 0x17ba06cc5e7051a)) (q (w 0x36606c8e7d08a6 0xe8c523838d11a1 0x202403f8a770ad2 0xc8c19e80fb01b2) (w 0x2fa06cc03b078a 0x26c530827502ca 0x3d847298fb30c42 0x2fe14682f31cc6)))) (q (q (q (w 0xa3400d807f0125 0xf24049c2370bce 0x6c02f80d9017e 0x17e01d85e7051a) (w 0x2fe2ef831d123d 0x36601d828d1189 0x2ec4523811702e9 0x10a44458953115e)) (q (w 0x45e2f3828d0036 0x9d643c854b11a5 0x1cbc424877b022e 0x97464386530dba) (w 0xa3400d85ef0a86 0x45e01d83990bce 0x22ba185cf4b0d79 0x23ec4c2895300a6))) (q (q (w 0x6c148888b13aa 0x1eaa18ec5e7051a 0x365441e807b0a36 0x232c450872f0d8e) (w 0x2c0418e88e710f2 0x20043bd875d0fe6 0x2f408b88090ffe 0xf245b580bf039a)) (q (w 0xcc43878b6305e6 0xe642f3828d0036 0x36402f85df0076 0x2dac03f85ee817f) (w 0x1fe2f382b50792 0xeb208bc2172025 0x1fc08b8b6b0522 0x2fc03fc2230a9e)))))))) (q (q (q (q (q (q (q (w 0x6c02f85df01b2 0x17e01d85e7051a 0x16ac2ac8ac7140d 0x188c45a8e05100a) (w 0xbcc490887d1ec2 0x17c1d983b7076a 0xe642f3828d0036 0xf2428e405f8076)) (q (w 0x1fa049c5e70126 0xa3400d80930bbe 0x1be43d3407f8bce 0x3d8479e8e6b0127) (w 0xd541af807f076a 0x1ab202fc03b00be 0x2fe3a3807f85c6 0x17cc07784c100fd))) (q (q (w 0x2f04423407f8e8e 0x159c228838716ce 0x1d1c2f385910e72 0x3b6418381850bca) (w 0x3b4c3908d8f0a62 0x8b4107822705e2 0x3ec19f833d03fe 0x6c15e8191025e)) (q (w 0x7cc1cc85e7051a 0x6f471583b706b6 0x1a0429080f481b3 0x29dc59a80d9119e) (w 0x1d1c03f88090ffe 0xedc1ad81f503e2 0x36602f81bd0076 0x3d62c88cd31dad)))) (q (q (q (w 0x26bc431845713c1 0x6c5b487e301ea 0x3d636c85e7051a 0x3d43c1819104e9) (w 0x6140bd80fb1db2 0x8b431c833f0676 0x150c6438ed30c5e 0x179c146801b01b2)) (q (w 0x38ac01d83b706b6 0x179c11b805f037a 0x295c07740d9946a 0x270c340854b0202) (w 0x247c33a898b111a 0x179c146801b0e8e 0x3be2ef81f503e2 0x194a022c1190089))) (q (q (w 0x1ffc03f825d0b32 0x6c07782f9147a 0x17ba03fc5e7051a 0x11451e87ff049e) (w 0x1fc111854f0806 0xedc0de80d90bbe 0xe642f3828d0036 0x11602f835b0076)) (q (w 0x132426080bf0621 0xfe01f85ef0be6 0x1fe240851f0b09 0x34f405fccf10f15) (w 0x275406089c081b3 0x1cbc36e80d88183 0x3be18c833e81b3 0x1a0403f80d90181))))) (q (q (q (q (w 0x2c0415e812f0816 0xfc404880114ee 0xe64146801b0e8e 0xf6c760835b03ea) (w 0x17c0f881f3008a 0xcfa01fc03b0bce 0x18e4219809b0a66 0xfc7758ed7045a)) (q (w 0x3b041ad828d0036 0xfe2f3805f008a 0xcfc19e83050631 0x1a044f08cf501f6) (w 0xfc4d78b6b1316 0x3b041ad81f50e8e 0x7c40f9804507b6 0xfe01d85e700be))) (q (q (w 0x10041ff8bff1b1d 0x7cc3a386810c72 0x1fe1ad81f503e2 0xfe2f38237007d) (w 0x17bc4008b0101b1 0x279c44689c30a96 0x179c5b5828d0036 0x3d611680be8183)) (q (w 0x45e1ad85e71dd6 0x227c4ea8c951181 0x200453b8b0101b2 0x30408b85ef1012) (w 0x1fc01f85df16d6 0xd6c1cc828d0036 0x7cc02283db1d82 0xec2f3805f03e2)))) (q (q (q (w 0x12144ea403b946a 0x1160d4803a807f 0xb7419e863305e5 0xd7c5b18cf90336) (w 0x1af40d884f680bf 0xc8c20983db0502 0x1c842248e190ace 0x1cc436e866d190e)) (q (w 0x3061cc835f0e5e 0x4ec1c082f11c31 0xe6406089671182 0x1d74580831f00be) (w 0x1d1c2f788091002 0x2dac2f1828d0036 0x17841af85e7008a 0x152c44a405f8076))) (q (q (w 0x87408bc70701b3 0x30417888490eba 0x1f467c8e190732 0x1d1c02f854304ba) (w 0x2dac2f1828d0036 0xec2f085e7008a 0x66c19e405f86be 0x2d8c02f8f4f1ec6)) (q (w 0x17e51a803b06be 0x1f64d7809110c5 0x90c510883d1171 0x28b47cf40c18052) (w 0xbc4149807d0182 0xcfc19e81ff1c6a 0x3cc0cd81b1055a 0x178c2f0874719f2)))))) (q (q (q (q (q (w 0x3724631421786be 0xa5a10ec5e11a26 0x2784431807d0576 0xa4060837e80fb) (w 0xa45168a608053 0xcf40ff82f100fa 0xa1c0cd81b1067e 0xa3464c821d05e6)) (q (w 0xd7c5b185e30bc2 0x1d7410b878b0732 0x2dac2f788090f4a 0x178402f85e7008a) (w 0x1b6460340298076 0x3cc0d882ad0122 0x2c04397839919f2 0x200c40087a516d2))) (q (q (w 0x18bc21986dd1012 0x3bac76b825d190e 0xa3400d80290a86 0x17842f3804516d6) (w 0xd7c01d85e300be 0xecc1da82f28053 0x6c454282ea80fb 0xa403e8cf9032e)) (q (w 0xec146835f16c6 0x3aa2014ca3500be 0x66c19f833d060a 0xd6c0fa81f300fe) (w 0x16940ab882e80bf 0x90464b83051efe 0xd6c02483db00be 0x11401481f303e2)))) (q (q (q (w 0x3b8a014c03b0bc2 0xa4711403b83ce 0x3144429401f803e 0xc82014ce911892) (w 0xa4022c8e10aaa 0x17cc1468b630e92 0x22dc1e48cf88053 0x28d4014804505ba)) (q (w 0x17cc38389b70992 0xa62d581150f16 0xa4022c35f14f5 0x234407f84f08053) (w 0x24ac763405f822a 0xa44048a7700be 0x17e70288528053 0xf241f782db14b9))) (q (q (w 0x1f662482ff00be 0x238c08081bd0171 0x1bf4381828d00fa 0x1c1c6b388b70e0e) (w 0x256203ec0290b56 0x77430c89fd0c96 0x109c3ea87950f1a 0x17c0fc84190862)) (q (w 0x150462483f305fe 0x119c22f85010a16 0xa34579858f0b1a 0x1c1c37e8703093a) (w 0x28740ee8bbc80ff 0x288c6d88ef5101a 0x1fc4b189a1122e 0x64409780971ace))))) (q (q (q (q (w 0x1c1c381810117fa 0x1fac40a870711ba 0x17cc40487ff14ee 0x169c2d1859500fa) (w 0x21aa014c0450052 0x2343838b5f037a 0x29dc0808bfd0322 0x3b1c01485ef1012)) (q (w 0x29dc4954029890a 0x4cc2f789511012 0xc7a022c31f0b32 0x6f4458407d8b32) (w 0x1fe0998c1f0756 0x255442c81bd0521 0x29dc0c8808d00fe 0x40403e85ef1012))) (q (q (w 0xa63838a190052 0x38ac4db834f10d5 0xb8c1f783db037a 0xd6c0f881f30e0e) (w 0x38ac36c8a5880fb 0xb840de8b8e80ff 0x7cc03e807f012f 0x3d0203ec35b03e2)) (q (w 0x21ac50880b98576 0x3bd4383854b1426 0xd6c0f881f3012e 0x40403e87291ace) (w 0x7c2a587290052 0x2e44f0407d87be 0x1ca42cc847f1472 0x46404688628183)))) (q (q (q (w 0x17bc4048a770322 0x152c08a8c5b0182 0x1146b380970202 0x7cc0f8835b00fa) (w 0xf7c00f87290052 0x214c59640458a96 0x302c1e38c0500fb 0x1b8c32686e3207e)) (q (w 0x28d43c589fb06be 0xa438381150bce 0xa61ef801f0a96 0xac452f84491da1) (w 0x284a060c749012f 0x152c01389b709aa 0x12141ad8a350e0e 0x159a013c0450052))) (q (q (w 0x297c6df80f38c7a 0x46619280ff8562 0x87677a82178f16 0x316c74b83cd02e1) (w 0x28d410e87070dc6 0x1214013878b1ace 0x11401481f106b6 0x4541ef801f0bce)) (q (w 0xa61af8d40804f 0x28d4013828d0f16 0x2ffc32f88f4808b 0x4447980e10612) (w 0x3dfc3a4833d0226 0xd6c3c58171860a 0x7c1468027008a 0x36fa013c11507be))))))) (q (q (q (q (q (q (w 0x112481f8567180a 0x1b8c1588a5f0c9a 0xa0c4d481cc808b 0x349a10ec3ef05b6) (w 0xb45ef4223876a 0x23cc0708592846f 0x313419e820f0226 0x1b44653424f86b6)) (q (w 0x44a13ac58f0b26 0xcf436d820f0a1a 0x22ba148c35b189a 0xb7401083ef0792) (w 0x23ec4c289c712a6 0xbfc15ac8fd13aa 0x32415ecc4905e2 0x1b44326858885f3))) (q (q (w 0x1f9a184c65d0d9a 0x11446ee84a30186 0xa0c18486690187 0xfbc43082ad04f2) (w 0x13244579013037a 0x28d44e780210136 0x26144e38953135a 0x179c47e89d511f6)) (q (w 0x312417f82f1022a 0x7c01382f90e92 0x34ba18ec28d07be 0xc861ef801f051a) (w 0x6440c6809b1c75 0xbe418e8320869f 0x3c3217cc28d004e 0x27343378a7f2092)))) (q (q (q (w 0xbe606482f8863b 0x132c1bf82ef0945 0xa44430824305e2 0x11444a989ad139a) (w 0x5ec0c28e2b0b1e 0xc941cc83db037a 0x7cc1718c6d07de 0x93a177c35b03e2)) (q (w 0x1c82127c2910cba 0x142c76c8c8701e6 0x13442f840f386b6 0x164c2c4812f0b2a) (w 0x218415d80f30186 0xf7c00f85e7037a 0x26b4264809b022a 0x844578a35004e))) (q (q (w 0x2754146824f05e2 0x254c4e3898511f6 0x45417c82ef139e 0xf7c00f80270e92) (w 0x273c04d84c9063a 0x179c4ea8953135a 0x45401382f905de 0x29fa061c3df003e)) (q (w 0x2184156808d09ae 0x22bc80981bd07de 0xa3462482f10042 0x3ce4e3898511f6) (w 0x23426b82bb14fd 0x844579015049f 0x324079829105e2 0x273c77a89cd064a))))) (q (q (q (q (w 0x23ec4c289c712a6 0xf7c00f8d6713aa 0xfbc17081cc81e7 0xa460f881f307b6) (w 0x9c08a80f30185 0x273463689ce8187 0x2ce43ff8ec31886 0x1664276877f147a)) (q (w 0x27544a989ad0286 0xa0c1f740f39386 0x94e1298669050e 0xbe676c8dd7190d) (w 0xa4218eced90e41 0x7c0794291837a 0x3ce061802707be 0x3742a9855707ed))) (q (q (w 0x1ffc58a856f0bde 0x28f423a8ae51672 0x291c60180510efe 0x13a028c1430b32) (w 0x1ed44e781bd159e 0x8458a82b5115e 0x3ec19e82f105fe 0x254c62d89cd00a2)) (q (w 0x275447d8985138e 0x1b0c1ef801f1386 0x3761468c48809f 0x3cc0618027009d) (w 0x254c02889cc809f 0x1464e189d5138e 0x17bc43080531fc9 0x254c2a7859900b2)))) (q (q (q (w 0x270c4ea88fb130a 0x30c01381150bce 0x2162027c04f06be 0x63404688630286) (w 0x3ec02840538322 0x316c06186c3004e 0x14607983df003e 0x254c4308eeb00b1)) (q (w 0x8b42f389c313aa 0x179c1488051067e 0xd6c0618027022a 0x7cc7ab404f809e) (w 0x1661aa8fb080a3 0x30e182822302e2 0xc1419e835f0855 0x3d440148f5681e7))) (q (q (w 0x5c2014c3050186 0xa34027802906b6 0xa608a83df003e 0x1e2a027c09b0b5d) (w 0x132c43840298052 0x1c0441240c3937a 0x1e8c56785f30186 0x150c0598e2b052e)) (q (w 0xab417386b70d62 0xc8c1938cf9190e 0x353c0058037061e 0x7fc1ef801f051a) (w 0x171c0ec893e8167 0x30e14b82930136 0xc864b382431441 0xd7c5b18f4f1ef9)))))) (q (q (q (q (q (w 0x26c2648a58870f 0xe8e4e789ad071b 0x31221d5c2fb1ea1 0x3be1af8b6301de) (w 0xeb61ad81f31f51 0x1b2203bc3cb00ed 0x3d920bec17d0afa 0xf0e00981fd001a)) (q (w 0x23f21f9c2f70051 0xe8a1fbd037043a 0x3fc51a43a381f6 0xfde1928cc707ee) (w 0x22bc51a83cd0ea1 0x27241fb89c30fe2 0x8721fbc5e7130e 0x362474b421d8796))) (q (q (w 0x297c6eb86d28807 0x316c1fb440b8dc6 0x3ec1ef801f0746 0xfcc01381150192) (w 0xf345d843a38052 0x89c2f983ef09a2 0x26b447e809b0992 0xcfc2f3821d139e)) (q (w 0xe6a10ec33d05fe 0x254c4d689c30286 0xf2c6a8439b939e 0x27940b788be87ef) (w 0xe6a0b7c9bf144a 0xfcc0138115043a 0x30210ec3a30052 0x316c1928a3501fe)))) (q (q (q (w 0xe6e3718d3c8183 0x4542f380c10439 0x30601483df003e 0x3041af802714d1) (w 0x179c52f854e804f 0x89c1f740c18a86 0x153a10ec33b1892 0x9c2f380c106be)) (q (w 0xc3a013c029022a 0x9c3c540c1864e 0xd6c7bf81e0804f 0x2ffc50a83ff11e6) (w 0x1a7c111865f198e 0xc141c9806f161a 0x1d2414683b91ef6 0x78208ac3df003e))) (q (q (w 0x23cc0becc9b02fa 0x9845ff827f07fe 0x1bc08a8c5b064a 0xa341828f7b0726) (w 0xee41f983df003e 0x3b043c58029004e 0xa62f68380804f 0xe1a08acc5b0231)) (q (w 0x3a40be4119875a 0x3dec5ff839304fe 0x5f61dc83051f7a 0x2c4a111c1bd10ed) (w 0x9860468a910576 0x22721d1c28305d5 0x42460043f38df2 0x1dfc3ab83ee884f))))) (q (q (q (q (w 0x90c3c88b7d055a 0x2b9442544298286 0xcb467c442b8efe 0x93c4a944319206) (w 0x93c426443393aa 0x220444f8899112e 0x218421989ce88a7 0x1c0444d4433939a)) (q (w 0x9843148d7688af 0x4ac14b445d8576 0x20b441187a5166a 0x119e15d8e310257) (w 0x18bc2338c5b1111 0x135c22e85431da6 0x22540468c6d1132 0x9c1ef801f109a))) (q (q (w 0x7fc50f80c288bb 0xcf419f818f05e2 0x202407d87a514ee 0x38ac0dc85f300fe) (w 0x3bc42f840c38db2 0x94c51e80710ffe 0x3ec0868ded069e 0x37c203844d025a)) (q (w 0x214c3208ed91d62 0x1b645b185e71892 0x3b4c0dc8d130e46 0x31b462d80c30a86) (w 0x117414683df003e 0x94e1ed8cf881bf 0x37c1a7c1f10462 0x150c7698d130372)))) (q (q (q (w 0x11746368c5b0186 0x3b8a061c3df003e 0x321a06fcb631d52 0x7cc21880ef024a) (w 0x117463680c301be 0x30e1ef801f051a 0x312417880210445 0x2214440889f0522)) (q (w 0x70c2f3889110f6 0x28d4013828d0186 0x21dc2a880208187 0x3be442887b1122) (w 0x88e6248f111dc5 0x225414687070579 0xa4601380c308a6 0x359c148870705dd))) (q (q (w 0x114c4268429111a 0x225c44083df003e 0x6f401388950186 0x3bc09a842a8523) (w 0xa4422b40ef90ee 0x227c44b889501de 0x3be06180271102 0x2864508824f10d5)) (q (w 0x3ba127ca1312ba 0x8445b42918372 0x2864485899513f2 0xad4219402192ba) (w 0x8417f80c30e0e 0xa441468c4905e2 0x93c38384328043 0x7c41ed83ef05c6))))))))) (q (q (q (q (q (q (q (q (w 0x30c010824f83e6 0x8607781c30522 0x49417580b3067d 0xc8c64387211e02) (w 0x3124111832703ee 0x3bc061828d049e 0x8412082910042 0x8676080ef0386)) (q (w 0xd74059c35f085d 0x10ba010c0270042 0x30e01080270112 0x221c4498751085d) (w 0x841e681b9004e 0x294c4d28ed281df 0x7fc13082970a86 0xfcc26b808d1dc6))) (q (q (w 0x213448180ef1136 0xa341f781bd055a 0x6e4061889910f2 0x2cc0138021079a) (w 0x1902077c0270372 0x150c2248517022a 0x7c2f382b114be 0x9c43c802107be)) (q (w 0x9c21780c301de 0x226c38088948187 0x9c05980270186 0x297c1cd83a68167) (w 0x2cc17b8a3506ba 0x291c45840218042 0x843c540b3983e 0x115c1af81708043)))) (q (q (q (w 0x7c146889d112a 0x30e010802707be 0x1a4c614815f02dd 0x3b4c028880b18b6) (w 0x2d9419e822d024a 0x33c47bf8d410e92 0xf7c00f828d060a 0x84061835d0372)) (q (w 0x9c52480c38f16 0x10442a4807e81df 0x3ec62d86930386 0x35043a4833d00a2) (w 0xf7c00f828d060a 0xd740dc80c30e1e 0x1c3c120802101de 0x2ab414a40518186))) (q (q (w 0x1e2c7af8eb280ff 0x30e0108051051a 0x143c443832502f9 0xd6c43e889d1cca) (w 0x30c1aa835d06be 0x3b04010802700a2 0x2732013c1a90043 0xc72028ca110e0e)) (q (w 0x175c20c8c0d0c6e 0x2ed40f6807508ca 0x4440cc819517da 0x2f02061cb63192e) (w 0x21ac4db80ef8122 0x3bc4d6411592ba 0x454383895310c2 0x22dc2a58d9081df))))) (q (q (q (q (w 0x45638388951432 0x26b45f3824320c9 0x1b4c36e811512a6 0x30c17c8b6b063e) (w 0x14407781ff067e 0xbc463683250bce 0xa141cc828d1c32 0x359c16e8cf904f6)) (q (w 0x386417f870f00be 0xa341ef801f0352 0x2e42061ca350042 0xbfc06180ef83e2) (w 0x8414681a91c32 0x1c8435887488187 0xfbc19383df003e 0x38645c982230646))) (q (q (w 0x904010828d0352 0x152c4e740c38186 0x135c45d41159132 0x1c1c457416f909e) (w 0x11b47094171916e 0xc245da86691a7a 0xc7c09782390dba 0xe041bf872f0cda)) (q (w 0x179c1d28ac9107a 0x2c04404875d05e2 0x25420bec5ab1002 0xfa127c95317f2) (w 0x93c2f9817102fa 0x1d24010828d1c32 0x1b642f987ff166a 0x30c1ef801f18b6)))) (q (q (q (w 0x5f4679424f804e 0x152c4a9417d82e2 0x9740be82619102 0x1b643a48e19049e) (w 0x840138c5b0186 0x28d414683df003e 0x1c1c2fa886082fb 0x16ac1d280511c4e)) (q (w 0x2b22127ca5d02de 0x389c0b882918cde 0x93e12782b580a2 0x21644af80b912c1) (w 0x14205cc03f049e 0x1cbc424875d080a 0x5be2f4816f074a 0x93e43b854b115d))) (q (q (w 0x1c8c36e816f0569 0x2e42a1825d04c2 0x9c70c82f10186 0x5be0be8021051a) (w 0x5bc2f3854f0171 0x2e60be80270186 0x3864481832307dd 0x2e4013824101be)) (q (w 0x6c4010828d0186 0x32401081af0042 0x3e4434786c0804f 0x18e43c28567081a) (w 0xe1c7a78e491ebe 0x1bdc4c9810b06be 0x31b41d58e9101e6 0x68a05cc3050e92)))))) (q (q (q (q (q (w 0x8d47a340c3814e 0x5be14688548193 0x2e620bec1bd0081 0x1a5436f42618bbe) (w 0xaf63a382c0856b 0x2932160c4091231 0x1a6479f42eb81c6 0xbe61fc8e7485df)) (q (w 0x156a184c409202d 0x2241d6431d8e8e 0xe1e7898b5886bb 0x204a1d3c5c317ad) (w 0x103c74043ad8c2e 0x10461b1878687e7 0x3552214ca1f0a41 0x7e420f442b976a))) (q (q (w 0x10be0fc8478883f 0xc2a219c35f1b1d 0x3e2c1ca430b8d2a 0x114e5b18ea8889b) (w 0x81a18ccb630631 0x1a6413042079e26 0xe9e37483a684c3 0x10421f9c40707e5)) (q (w 0xd545b0441183e6 0x1176789904688af 0x13f216fc2df085d 0x464120442f881e) (w 0x7c01080270172 0x2e614685e707be 0x30a403984b70d3d 0x101c2208f910fa2)))) (q (q (q (w 0x1e1469e86e50ace 0xed41cb8cf11efe 0x4663a483050726 0x1d2408c8e8d0ded) (w 0x6541c983970766 0x6bc19e8c970332 0x6540794119860a 0x1641f58d270726)) (q (w 0x2e43c583050232 0xf7c00f8021004e 0x782013c28d0bce 0x285202cc111021e) (w 0x240c78040b984fe 0x106c22740f3878e 0x65632883248233 0x11432680ff18ae))) (q (q (w 0x6bc51a835f0dc6 0x1e2c3a480210bce 0x1161ef801f004e 0x292a0d7c66f13dd) (w 0x16d463543eb808a 0x113e02280788883 0x21b2232c3ff0da5 0x11b61218c3f0576)) (q (w 0x11d60f982310865 0x1eda23cc4cd1c5d 0xa1c551447b8276 0x22dc09d89dc88ff) (w 0x105c2208af6893f 0x1a6c58b44178c46 0x2ccc72f44418416 0x36a2262c69b04ae))))) (q (q (q (q (w 0x2a417744cf9602 0x22dc27d88dc89a3 0x13564e5895d112a 0x21aa276c5990bdd) (w 0x365227bca130576 0x1ebc3f98381191e 0x143e0f9867089fb 0x145e1e482c907dd)) (q (w 0x11ea28dc3a52071 0x237c45088d50b42 0x23403f447b9196 0x11ee23d88e08a3f) (w 0x3be0f9835b01dd 0x2a843cb80010411 0x192a000c1db0ec6 0x86400086150c32))) (q (q (w 0xe0c14c826f062a 0x1e841218a99162a 0x1dfc3c18ae5102e 0xd6c28740018286) (w 0x86634b874883b7 0x3122137ca9b11bd 0xf1c7804315993a 0x152675682a48a67)) (q (w 0x166c6218ae11d85 0x307c45b45518276 0xa6c1c8455591ba 0x1aa14dcf630676) (w 0x2747f045598416 0x15ae0c080cc8ab7 0x412a2b8cacf0941 0x10aa2bcc5991086)))) (q (q (q (w 0x1cdc2c7442b82a2 0xc9403988052016 0x166e6148393072e 0x166a051c0a303a9) (w 0x1d0a2cdc011060a 0xc1480545a98cda 0x17d608589688b9b 0x20aa305ca4107c9)) (q (w 0x2ca44b7461384b2 0x189c3148ad88c2b 0x156a30dc4670c2f 0x1cc6ab455b8d36) (w 0x18ee04e8f6e8c57 0x12fa023c0470199 0xb4c2ac463f8d2a 0x19260758c4e8ab3))) (q (q (w 0xe0a325c3271b99 0x16ac454465b873e 0x1a43a6465d92fe 0x3a4288466180e2) (w 0x39c07486da8ce3 0x1a0629384188ceb 0x1a1e34a84e90e25 0x1ed41f18a6f0701)) (q (w 0x6ac0b4468f8f86 0x1aa622f8bcc82d3 0x1ab61218ab31b49 0x31fa358ce6b1efd) (w 0x30a33ec40d0cfa 0x9541cb40c382b2 0x3cec57d80128d6b 0x1b1e1e98e968d6f))))))) (q (q (q (q (q (q (w 0x1f441a0810b06f1 0x7bc0f581df03c6 0x187c31086b88d97 0x1aa61fe86a88c3f) (w 0x254236fc0a71ac5 0x1ba646888ad0a36 0x136626c83a71245 0x3032378c4cd1b5d)) (q (w 0x2dd2379c4130a16 0x1c9c38f83430dba 0x1c4630f8d688df7 0xf82389c2551a09) (w 0x24d239bcb4d16f2 0x19bc7834347868e 0x25bc4bb896b12fe 0x15ba3a1c9791152))) (q (q (w 0x291c3fa856f8286 0x1d3e3fb868e8e97 0x1d4609d83a515c5 0x5cc3a4475388aa) (w 0x1d861d089d08eaf 0x228a3b1c24313a1 0x18e468e4765891e 0x1dbe4978d0a8ed3)) (q (w 0x23823c3ccfd17a9 0x6bc4f8478d9d42 0x26bc26489e0835f 0x1e5e142873c8f2b) (w 0xe1216cc2d90551 0x6f4481438595ce 0xfdc19247b787de 0x1f2609d84fc8f8f)))) (q (q (q (w 0x1f364568cb911a1 0x7823eacadd1b41 0x3dec69b806f029a 0x53c0a681e48faf) (w 0x6be0d789f68fb7 0x1f960a7814d11f1 0x7823eac7d5177d 0x38ac14a47eb84aa)) (q (w 0x186e266861a8feb 0x19e2051c0a30345 0x3d8403e47f7845e 0x34dc0378f7a80fb) (w 0x204e51f8da0901f 0x119240ac3c11a4d 0x1a0c20c84658802 0x1a0e57b8c570dc6))) (q (q (w 0x1394018861f0d51 0x17a018c5d90d2a 0x1874275481785fe 0x16843a8481b8802) (w 0x2f4a3a8c4550486 0xa7a40fcc6b0dce 0x1c7c39386e7045e 0xfcc70f86370506)) (q (w 0x2cfc21043f399fa 0x1c8c3f086d68843 0xfca3f0c6e50a52 0x3a4440d8aed179a) (w 0x17142da8c6b0c3a 0xfce37184650b86 0x170e45b83a512b9 0x104c3578c551819))))) (q (q (q (q (w 0x1a5467e8ebd0c12 0x206e2ec8af30d26 0x852412caf11769 0x302445b4215805e) (w 0x20ae44a895d11ba 0x27044d785050f99 0x2b9c6f047cd935a 0x22bc4698953107a)) (q (w 0x1802417c9d51386 0x2182300c18d148e 0x23c0c848319f8e 0x20e61d7872e906b) (w 0x20ee04782c51581 0x154e2a985570fa5 0x155e22a82431335 0x210e1ac8edb0e45))) (q (q (w 0x3692281c5030f55 0x3532316c1350c5a 0x1eae39387230c6e 0x3712423c3271a79) (w 0x417c0c8484b8d2e 0x3e9a434c08d10ab 0x86c13548718012 0xa5406b805b0046)) (q (w 0x1e940c8818f052e 0x377a011c31b14ee 0x8941d6405b8d0a 0xf9c01183e481af) (w 0x34c0c640238f8a 0x212a069c0fd023a 0x55c6d640fd814a 0x8960088f22823b)))) (q (q (q (w 0x2c6a026c44b0099 0xe642d4426b8992 0x1f145b483e517ba 0xae42f988091006) (w 0xebc6d042958992 0x112e15d8a3a875b 0x163a226c44d1ee9 0x21145ed45a982b6)) (q (w 0x11e659f84788f4b 0x211618180e1072d 0x4a181c303067a 0x21ce12a8e79174e) (w 0x402c1ee81850b1d 0x34dc18283250b36 0x21ee1b1833c8b37 0x13fa00fc01f12e1))) (q (q (w 0x5742f244ff8196 0x141470a487d82aa 0xad40e945058a02 0x50c09b8a9c856b) (w 0x11be244846e9107 0x2216009800d1e71 0x221e1668df31095 0x21944f7879111ad)) (q (w 0x240548f1a911b 0x12e212fc25f04c6 0x1d2448c639045e 0x11a4611862b0152) (w 0xd1e43f8346912f 0x1bbc3d38701124d 0x1c9c38f86851122 0x21fe34a8b3d0d72)))))) (q (q (q (q (q (w 0x249c59687010f4d 0x1a143d3cf6110a6 0x21fc31c86950c3e 0x18e430f87a69123) (w 0x29d244dc69510fe 0x1a54448889b00b6 0x224657e873e80b7 0x226e391835906dd)) (q (w 0x37fa44ec05b0dde 0x40fc3f087e915da 0xca41ac8891113a 0x16c377836b0e46) (w 0x187c43f86370c72 0x1c1c4cb405b8d2a 0x16c3f0c98706d7 0x1ffc27e823280b7))) (q (q (w 0xf0444185f11296 0x25d44b788a912e2 0xe6439488cd1cce 0x1f2438089f28467) (w 0x275c4f688b312ae 0x1f0c56785f115f2 0xe6411983e30f7a 0x33f45ca8cb70dda)) (q (w 0x139426d84e10982 0x1c7a119c05b0fc2 0xf8a26dc6b30e6a 0xf44733847115a6) (w 0x136c1cc84c10466 0x2e52119c05b09ca 0xab478983d18efa 0xe6434a8e6707ca)))) (q (q (q (w 0x11c40fc83d088e3 0x13042f888090f8a 0x27ac1e844718fc2 0x1394119834308e2) (w 0x346a119c05b0fc2 0x2c347528b950d66 0x3a4a1e8c7e109c2 0xf42238cb3d0d66)) (q (w 0xdba119c05b0466 0x8cc31c8769167a 0xf4630089548467 0x13a427283cf03a1) (w 0x2ce05983d089b7 0x1bbc26d84711135 0x413a119c05b0466 0x30dc39d43d18c46))) (q (q (w 0x8cc2ca87e107a2 0x1a54100405b80b6 0xf4638c8c488467 0xc72238ce730e45) (w 0x13861b184db8416 0x31c20a6c14d2015 0x176c72244fd8dc6 0x17dc6c28bcc8c03)) (q (w 0x3e642d245f78e46 0x14f40c64701860a 0x1c660e083da8a7b 0xfba38fc35b0f71) (w 0xa6e7b4871f0536 0x2d6c105806b0169 0x7ec1d9829a8f73 0x1f260dc80408537))))) (q (q (q (q (w 0x2b0a3f4c3291e5d 0x6c2b3436986d2 0x3a42c1851090ff 0x30e41c986db1326) (w 0x85415248838602 0x340452f4215854e 0x32d46a387229123 0x16e4209840f0dda)) (q (w 0x135e26b85f08b73 0x3e2244dc66d104d 0x22761c986db0cea 0x14a6294857d0ce1) (w 0x19c61c882570649 0x1a4c7488c330a25 0x3072451c30103ee 0x22d614b829908da))) (q (q (w 0x22ee2a285470fa5 0x23062c48eb70b19 0x33c46cc832517fd 0x2582461c25504ae) (w 0xe1a462c9e10286 0xa4a463c1f10d0a 0x2b9c28d48cf8572 0x1d1c7a68f0291b3)) (q (w 0xa6e1aa829a91c7 0xb2412483b51f75 0x2f72479c7471ed2 0x111406647598eb2) (w 0x3682025c4190096 0x10c09644458eb2 0xa9c1138a788087 0xbf23acc2570d36)))) (q (q (q (w 0x96c72e42fd821a 0x163c5c5859291eb 0x3246f780cc91f3 0x1176518845c8193) (w 0x1e2a47dcff90225 0x112448d48ff860a 0xc147d58641081e 0x1a6c74e490185f6)) (q (w 0x1fd60b787f49227 0x2c8a233c4cd08cd 0x11d44804917808a 0x17141e08d2088eb) (w 0x240668081128b8b 0x32d208ac11513e1 0x1c5c43f864d0826 0x113612d844c9233))) (q (q (w 0x1df248dc01b0225 0x38cc4b8477d8aba 0x1b6479889f0923f 0x237408f886a924b) (w 0xd94777492992ea 0x82c179493196c6 0x38145ab829b8536 0x16ba49ac35f0e1e)) (q (w 0x21411c804b010e 0x734203840d0606 0x3b042b3811310e2 0x1c8410e86e5076e) (w 0x8b41138fab1a3a 0x66c496893503e6 0xcf407d81ff190a 0x3814562829b0036)))))))) (q (q (q (q (q (q (w 0xd7c47f8e490e1e 0x241402287ac8097 0xee4042cb0f05d6 0xcf4642829b0096) (w 0xd7c7248e05158a 0xcf2025c8ff0e1e 0x21647f8c85010a 0xee449680271495)) (q (w 0x2b14025829b010a 0x24a013c8ff0676 0x188c30e8085900a 0x2b1450581f503f6) (w 0x9e02588ff004e 0x188c0fc80851415 0xd6c1aa804b0c3a 0xfa41c84085804e))) (q (q (w 0xd5447988e3142a 0x84525409386b6 0xd6c1aa8ba9032e 0x12c01388ff010a) (w 0x9c0428093125a 0x15d4635402791fe 0xc72025c9910da6 0x216167820b06b6)) (q (w 0xa9418e8a6d04c5 0xb3c105835b00d6 0xfa417940938e8e 0xc720cbc7471cae) (w 0x82c1ad850f08ca 0x1cd41e38197059e 0x9aa0cbc6210796 0x22f2135c8270c4e)))) (q (q (q (w 0xa6e17882ff107a 0x1d1c1f7819d1749 0x194c01f419d8592 0xe6428b85df16d6) (w 0xb2467c835f1dc2 0x27042648a26863b 0x1c521dbc72f0be2 0x1b741db84810e0e)) (q (w 0xccc2c243b79a7a 0x13042f985f10902 0x21c14387470d7a 0x1f8c3bf8b01076e) (w 0x145c51e87ff0f06 0x2e941af8ee10732 0x1d1c67c827b054a 0xc7651a831d0592))) (q (q (w 0x21c0ce8bab1d81 0x2ec2199c747174a 0x2574465818f0e0e 0x1d1c5d280870666) (w 0x145c0b88517033a 0xb24013835f19f2 0x67603c8a35063a 0x20d44eb85df1361)) (q (w 0xbfc591431d948e 0xbfc79082408667 0xd5419e80d1064e 0xede09285d08483) (w 0x318c68983690a16 0xfa61208a350f16 0x1e2c6318dd71a25 0x90651a83e90482))))) (q (q (q (q (w 0x6741af893105e5 0x6e408943e98482 0xaf419f81a10032 0x24c042819707b6) (w 0x1c7c167820b16b6 0x90451a835f07d2 0x24e0138747033a 0x24b4010c02100f1)) (q (w 0x24c01383db0352 0x820cbc35f07de 0x24b40cb83ed0092 0x1c3c70282f30126) (w 0x1fdc771402186be 0x2b9c0144049844e 0x22cc46b89d709f6 0x1144ab888f138a))) (q (q (w 0x1b4462b86570b22 0x119431e891917f6 0xac443880ff0c9a 0x3b8c178819b0dc6) (w 0x6c4968e49067e 0xf341cc84110126 0xbcc044804907de 0xd7c013870f1c0a)) (q (w 0xe6c48b41978042 0x840448197033b 0x861af8093125a 0x291c0cbc1011389) (w 0x2194517823e8483 0x90c2f189b10362 0x8fc12088d6847f 0x22ca11fc01b111e)))) (q (q (q (w 0x112c6048865037a 0x275c2f088d7138a 0x1ed43d0875b047e 0x223c12184050f66) (w 0x1f8c669423f8036 0xc7467c8783058e 0x7344328f310792 0x26c4f889570e8e)) (q (w 0x9c49685df1362 0x178446b89c50202 0x736049801b111e 0x22cc1e58b2713ed) (w 0x73416d81bd07de 0x26c44e2809b0202 0x24b42f085df11ae 0x24c00d888f06be))) (q (q (w 0x902179c02712ae 0x50c1c087b50eb6 0x7fc24b431d911e 0x244459833f0276) (w 0x219451781a90336 0x235c2f189b10362 0x27bc17989d7063a 0x255c1af801b047e)) (q (w 0x9c049892d13e2 0x122437685ce847f 0x27dc16383f70e82 0x2442ab83a513de) (w 0x275c4d88f311166 0x1d1c2f085e30352 0x219414182ad0732 0x1cac6af42f385b6)))))) (q (q (q (q (w 0x392477189f70d9a 0xa5c2ca81ff0e82 0x2ce45b487a118ce 0x19943bf878308a2) (w 0x1d1c4468241058e 0xa0c156801b111e 0xbcc46b808d04f2 0x24b44ab89f106be)) (q (w 0xb6c43280270126 0x906010839919f2 0x26c44e2847713dd 0x9044eb85df039a) (w 0x219417988d7011a 0x24b41cc8cf905b6 0x9c4ab802106be 0x27c4049801b111e))) (q (q (w 0x24c0f88c48839b 0x840e6823f05e2 0x2f044f741cd86be 0xcfc0488b6d03fe) (w 0x66c4d88deb10ca 0x24b43a385e30362 0xe6401389570126 0x26c3ad8baa847f)) (q (w 0xc2c28d89b10f6a 0x3124178823f11ae 0xa1c4598cc10d7a 0x1dc1f789f70792) (w 0x1d1c4ab81cd05ba 0x24c00d8027125a 0x11401081f106be 0xfac010c093125a)))) (q (q (w 0x312203bc093125a 0x1dc1aa81f30666 0x24c49680450126 0x8fe7158abc839b) (w 0x28f409b853d1971 0x1ef446e82418fe6 0x149466b42c78e0e 0x20e46d9873104ee)) (q (w 0x1dd4420817702ea 0x23744fc81370482 0x303c1f282211216 0x1bf43838703075e) (w 0x1c1c16389750b42 0x483 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,297137347494770285183347638311),(3,14647012050793696149510),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,123160269013145),(15,8265145753304180457519),(16,9187487477632387702964),(17,8782530966338704686193726175043598),(19,1008928925031030967),(20,94906506713487256108621874),(24,9187564039927309738191),(29,8929075414271926919334),(30,1139543212648267957),(31,2064508),(32,12886425686),(33,65289410679054060817121415),(34,106115153797167),(35,62870636635067122243977356),(36,5132066196405848931071673605955753),(37,1099011914909606109),(38,977373488317800582),(39,2914797255920890142742),(40,1917034),(41,86446239720610822038478870),(42,2535581007247792759327058047754287),(44,7158160953350030549130),(45,76473745654660274002067614),(47,6789212565475876470904),(53,1071953480082833547),(59,1008928925030998196),(60,1835104),(61,85837127803408787347546131),(62,76473745663674068514472104),(63,1771099123350428139534),(65,114857140170669537115316284),(66,8228121661317324333225),(68,139104932995265),(69,8597187142232906735775),(73,1008928925030998191),(75,76473745663680117640462504),(81,4543809454630313301892351223070870),(89,10552519497145680912406),(91,4503205015900996322278172613755014),(92,1067478468093370536),(93,71939794188743398680805580),(95,102816686727334),(96,1103514962096447634),(97,8191340770855560069259),(100,38717335514656316788325348935403143302),(104,1085473625216540847),(105,86448526675474818955157523),(107,297137347494716231541116469282),(108,684603224963620951),(109,52174511276858908223245567086349860904),(110,828762948696866863),(111,623997044361407767068206882996),(118,7600923328665922953231),(119,76171218835662160956563612),(120,981870484633411611),(121,76473413397076021429518480),(122,1049441529864052905),(126,8892118868581959327883),(127,626472924476808986261361860760),(131,1288077325875011598),(138,1080987066072694873),(139,83569393999959),(140,8560262142083443261511),(142,1058448728715944075),(143,2398346971400487747601),(144,14966972446),(147,8781708637711677890730),(148,76473561169208987493032109),(149,111527207249060129654824974),(152,68915671624570731414888598),(153,3579082731498989117471),(156,9335174031210079281335),(160,10551929449170048589841),(162,14955417426364607916704153666395979791),(165,1139531115805270173),(166,73450582451797574131359899),(176,837756402579759239),(178,710635920009830720334532567054),(179,1076465869292830766),(180,68010120971495980710117514),(183,1080969473349263407),(184,1277980),(185,16175194158),(190,102265118662742),(193,1982551),(202,16040960227),(203,1008859095169703959),(206,5132066196407250924154222135271471),(215,9298240005718076661856),(230,123160269168823),(231,8412719699296049758367),(237,8929093428670369226921),(238,194621209362531),(239,873790146729820294),(240,873792345753075846),(241,873796743799586950),(242,124804368777350),(243,103916131229862),(244,14905419600110310195234),(245,873791246241448070),(246,873793445264703622),(247,873797843311214726),(254,107214464712872),(256,15973605535),(257,828762947891486873),(258,8892357563211104788625),(259,5111783787106347393113879137878188),(260,10847144912192706764806),(262,8633778846316015902747),(265,7121267470701444841606),(266,8781469930986696687784),(267,76473745623139473113292952),(268,16175055023),(270,7121289990349184712878),(273,73146875104243433854058664),(274,8781523974182225010827),(281,16174932127),(283,8965959893569615552647),(287,510079054068329942962378366998),(288,7084261361771176714269),(290,10994736874783114616842),(291,747805852612901954708832616486),(295,702645111263797276),(297,5111783772597318875670584388583580),(302,1134990677303369817),(303,71939720343209861178556587),(304,1058466322848465038),(305,1053944578930204810),(306,1053944579064422538),(309,34156139364757289287933966),(311,747786512751789650465547075598),(312,25942769225122153660684405521167855167062856146970),(314,41875611087041695966602178139214209178),(324,34156139337732942140547119),(328,37783101309056311880015901),(330,5132053810958133362695615984181295),(333,6369129756311500936870677155897403),(335,8966144560396730990760),(344,1139547611231748280),(346,616566985609824854016743686296),(350,8228076619823022727303),(352,1071977121797759181),(364,8892402596457726746766),(367,75264524673627466696597649),(372,7084382987553988771984),(373,103366643605651),(374,1080969475564880016),(375,1058467972115447947),(379,16980517057),(380,8375664084311025746090),(382,824242854582894678),(385,842274297670353043),(388,1071980421070840013),(390,76473487157030168680571050),(391,1089973376486105234),(392,9298239962829606887517),(394,828762948696940718),(396,76171514204273408931684519),(399,1785946),(400,9298212957725321977899),(402,1917155),(419,1116998272919207993),(420,55617339958288329496215686),(423,5111783784686835339746356487331996),(425,12886425664),(430,9187568552321285021865),(435,106394327545113236149641304),(436,1121529913448865973),(437,1597527),(438,16644292638),(439,1982646),(440,16644685902),(450,1292565532004139034),(451,9150670558927856730280),(452,15033172055),(454,34155733468823774910734358),(461,9335174031211018780839),(465,8855504605810728960144),(467,76473524289237686672859340),(468,123617277192009961460531234),(469,8633945524040772264110),(470,11806479219254303776797),(472,2515266397298923014271456770277404),(475,1049461873043996823),(481,1026919682631073959),(488,75264672225046114243821736),(491,1135012671898730652),(492,9187347846252058771629),(504,80273610948675),(505,9335174031211086225629),(506,355821206282387470),(508,16040878255),(509,15101190319),(513,9335151511563211866289),(514,11585037196439035723823),(517,76473745663672971553079447),(523,1139544311757291745),(527,616566986126356214876518875309),(528,86744227978485430709772319),(531,828762948898070675),(532,594267439737468380210417491995),(533,68916963058801972490772619),(534,109413756493959),(535,1008923428546789520),(536,616568195125877223662843969680),(537,76171514204269011489185972),(542,824254950418882710),(543,589328375552165305186285469838),(544,8670811988390934077609),(545,15637995654),(546,34156139337725794375401519),(550,4908927502814793152104575720980619),(551,123158255820847),(553,76171514204273408931692711),(555,7121285486199667286183),(556,8892357580805304238225),(557,12175328513094859710474),(558,72846562308902719162171568),(560,708147646965437005387473829903),(562,16376553667),(563,34155991790794801254899726),(566,594281947880267333963476230187),(567,995415378242396298),(568,9187577545776241746090),(569,1053962173263995018),(570,41875732786451680946991902815616917681),(572,86744596985428897320542222),(573,4868357726708106529163214493966366),(575,623994324130726197704858771626),(576,1134992874514653270),(577,1032515441575152628214060523546),(578,16912449623),(591,981870487519322139),(592,1585329197751664719),(602,8670843516337842946223),(603,936862535504150670),(604,1085495067505451184),(610,76171182131326297667141807),(615,15385147566806989758493),(616,1058467972115718283),(617,842259452384034902),(618,10552375366564443258982),(619,1585329197751697425),(620,5132051341127148592120926228308162),(621,67404772608979124358602921),(622,8412670175645416308881),(624,75263860392666485421891753),(629,8892357587952331268290),(630,1585335794821455960),(631,1008925627771396248),(632,5801279234161443803774831741747231),(634,11584825526706659303450),(635,1080943082251624495),(636,1080981022584717456),(637,10551929455767118389273),(638,9335174031210012467384),(639,8855446076609772716209),(641,2434178864865136788155144104992786),(642,73752739939530917873901651),(644,1139547611030290645),(648,119860996235410),(649,8633923006042299809964),(650,133055538421906),(651,869295894897729693),(652,76472232863998246252265550),(653,11585118260681968443421),(654,136351522848936),(655,1771099123350428139537),(656,8855148803289835233310),(657,76169411027718040785748122),(660,14832787611),(665,1139516820879220912),(667,9664389136),(676,71939720181063231424790694),(679,136354475475033),(680,34156102444244244965580829),(681,123314123386405014953541657),(682,10552249264671740616726),(684,8892402600856377434251),(685,1058442681200550027),(693,62871116281940435107168392),(695,12765561280206010277919),(696,1932106369059192911),(700,4612208489316584456252),(701,9335174031210683580598),(715,8966099502407942750342),(717,2709859082807083115295243719237698279701627019),(722,73450287164279157398061194),(724,8191345281055143190687),(727,1734183115005848895502),(732,5132066196407398615216346652754104),(735,8412710713539151020189),(737,837755300987322429),(738,1139534414541709485),(739,7600896314764337471503),(742,8966135553197946101906),(744,1049461873043996824),(745,1072128615400135867292757213198),(757,12987070831177098764368),(758,711654509138894875),(762,6752197464743073595422),(763,5132066197616582729787002551025848),(768,15101321294),(773,2398346971951317467174),(774,96723363809133160428929071),(775,1085491219147604103),(776,12214992912),(777,8781708649257690849419),(778,8043645193034236928064),(779,31738103154494604124217358),(781,34155954789203220348674062),(783,132507124932816),(786,1771099121151404851217),(789,8781650092566125043851),(790,2398342468350616248334),(793,12282405043),(794,1621361843598065703),(797,1085463728873414795),(799,8892330556458291216526),(800,131957033337000),(801,136355079848104),(804,116010826260627),(805,139102986346675),(806,9187577550176569983128),(813,11584848044703789326362),(814,9298023790046486437952),(816,8781650092012879306886),(824,1022420482056929455),(826,133605830647955),(828,9335174031211018780849),(830,76473561160204537420161218),(832,8412692694742863511746),(833,76473745663681218024734920),(835,8892330563055696093323),(837,1135039063399416012),(838,1080994218401956012),(839,129361814882671981649944602),(840,1135039063399170220),(849,1094498968963309715),(851,76473745663678469447049394),(852,75264044999738604926918859),(854,264938815665515144167096033306),(856,76171477315281164759916679),(858,842270998598467723),(859,589328374592813001318297878667),(867,5132053817007227000730447018033308),(868,981871590655615111),(869,614076899472173896322188918918),(876,1080977169931051089),(879,71939757236698559762653323),(880,13724918087124272185396),(884,777488611213829415970521333810),(888,37783101309046415268732945),(889,73450877617735296687448270),(890,1135043461982617785),(891,9298276039463032750258),(893,75264192533107112520720444),(895,1103505066156212320),(896,73450287164279157398134922),(898,2398328957001978265617),(902,8080601748622762098766),(904,41875732783975197918256952181849161922),(905,62568811067091976142807174),(908,76170628539853451719770284),(923,623968930305139101836910133274),(924,837756402310529047),(929,5111761502069282085085689812615227),(930,29319698144468883715907598),(933,3394610782212584628246),(934,8781650092016033448070),(935,104881067035475740862144538),(936,37782879876059936313434141),(937,309517351981630540618521722909),(938,15089887040847405711394),(939,16175054894),(940,1058448728514699406),(941,3514655),(942,3547451),(943,1860030631871299598),(944,37781846741287222345285649),(945,32341680553021941620269073),(946,1085498366912733360),(947,72846451619420630209118346),(948,1121528812863414441),(949,3481873),(950,8855364976073895190575),(951,96722920790031222950076475),(952,3547417),(953,8707655931444491026493),(955,3416349),(956,3579060207453001211918),(957,3547421),(958,1139547610023633080),(962,9187573042176412975271),(963,1121530463741739208),(964,1491031),(965,242),(966,8855491084563197567006),(967,76473745650139080577949864),(968,32342123247851515010080785),(969,106397794988025603334725646),(970,8855419053355559501905),(971,1139544861982433421),(972,3350823),(974,13023883234188380749871),(976,3481903),(978,824256600021844111),(979,9335174022960654942376),(980,119861331779739),(981,616566985757439349450776002744),(983,3383611),(984,932341341543014539),(987,72542670466868099532832925),(988,39548711528879769477441885372798861446),(989,80273610948709),(994,3547457),(995,1139544861378617517),(996,102265118728278),(997,14942313105852063088706),(998,856730677555827116400691798094),(999,80273610948710),(1000,7158165463545855164550),(1001,15052993570294320398402),(1002,37783101309053562094321711),(1003,73449401725068868234485894),(1004,66497856824778177679360139),(1005,1022419930287661190),(1007,1508768004556062768),(1008,195),(1009,3481935),(1010,7600900817820719300686),(1012,136904768463029),(1013,7158178969948368552070),(1014,3449175),(1016,3579078226246335963158),(1017,3383643),(1018,747788326878469900157426458666),(1019,9335174031211018723497),(1021,1139547611231568050),(1022,1080944184179867760),(1026,1099011914909311159),(1027,702641815480746012),(1029,1116972981198831736),(1031,1094478076094898315),(1032,4612122917624860860447),(1033,1292595219824869423),(1034,9335147005211651268781),(1035,73449032767664997121982584),(1036,3481963),(1037,75264524678138214894756056),(1038,9335174031210683146397),(1039,616567590220394196610464448680),(1040,1053922586415644778),(1042,8191340764260302307484),(1044,8191291231262410662027),(1045,460561452940104994336547504170),(1047,623987673119901105767936573454),(1048,711647911733485583),(1050,1288072926217814033),(1051,136355885326525),(1053,34155069282443883503075345),(1054,11585118278274758623261),(1055,37783211994004011390222362),(1057,1121515066753458342),(1058,842273747041968275),(1059,9187559513785143550119),(1061,1085463729074946190),(1065,1026919683100868776),(1066,1771099123350428106766),(1070,1441187618846343197),(1076,1771099123350428106769),(1080,86871620378763),(1081,589328374371452072432843735179),(1085,1121496924475957398),(1086,8265145761001031032979),(1087,8265145767050023076014),(1089,1094498969231777973),(1090,589328374629706489465985630350),(1091,8892402627794412347534),(1096,626472924476817982466171535513),(1099,589326562163440389589654667403),(1101,8744265654877335257167),(1102,73450582465322117580153010),(1105,8966203118737228734638),(1114,747788327911460538984306098190),(1117,123314123386405015691821122),(1120,549711876443407409131537268882),(1121,73449143452635238231269527),(1122,8855419042361449373723),(1123,9335169526511745499309),(1124,12215107614),(1127,11142342363015744405542),(1132,10588994080701652656157),(1140,1914073827399745550),(1141,601707171482019217629267410998),(1143,837749804301860922),(1144,864771402066083904),(1146,1058449279075737739),(1148,623989487837070846992120512666),(1149,616567892340979451651708567686),(1150,98967590600790),(1151,12550856883),(1152,5050884557558932928429125058838662),(1153,1080963428250927248),(1154,1008886590141939808),(1155,8633918497494601515146),(1156,64080595611984007657504902),(1158,1139539910891774106),(1160,4169450593402942357552),(1161,1058470170803527855),(1162,626471110534659224960098320523),(1165,67708073929989314959261830),(1166,1292566082363998234),(1167,8265006121920630620221),(1168,1135006073687965820),(1169,8412728724089973891266),(1170,1080987069696835665),(1171,98967590600806),(1172,58034269161203918065491990),(1173,10551929466763308425241),(1174,1425454),(1175,1080959577744744497),(1176,136904567423159),(1178,616552477134822319625900187782),(1179,1121529913046163637),(1180,8781474434036165386382),(1182,71032730835103358228185226),(1222,911200037070355696843114283038),(1224,133605831188693),(1225,133605831123122),(1231,2951834876848101343246),(1233,2914918868503522131982),(1256,2914878330610391531537),(1279,846779546028318867),(1290,1026919682631098536),(1293,7158165463548002771082),(1303,8264925050529462878257),(1304,1026942225639678146),(1305,8781650092016033931406),(1306,248),(1307,2031798),(1310,3383583),(1311,2629919),(1313,157784281153584),(1315,1288079525166702614),(1317,16644833376),(1319,157784281120816),(1321,3383599),(1326,1080943082252017745),(1327,1139547611231617208),(1329,8965959893570152480902),(1330,100617260703894),(1331,3579064711049407315990),(1333,1058466873409683663),(1334,130857723322563),(1336,1026940026280878283),(1338,139104932954300),(1339,3547423),(1340,1058448728514674830),(1342,828762948495417479),(1344,1441214007528063023),(1347,16644522042),(1351,12482961466),(1353,16644571200),(1354,121),(1356,11142315338119512449038),(1359,8965991420966902775942),(1360,282280554095039643588122443794),(1361,76171182144862937689718954),(1362,109962371203209),(1363,109413085282471),(1364,1062978716488294539),(1365,1085496714558021771),(1367,936862535503962271),(1368,139104596893867),(1370,76473229064756467697295516),(1373,19647258430254539801411598),(1374,1771099121151404851214),(1375,176473696813070),(1376,2398346971950243561486),(1378,869297544769192109),(1380,4612172460518827057181),(1381,1121530463808848073),(1382,80273610948694),(1383,3514721),(1384,2892097),(1391,3579082729848245289008),(1394,3416379),(1396,37783211917454912755327005),(1397,1134987379708313724),(1399,8191345281055478882458),(1401,122060556427459),(1402,8855446014478036377647),(1403,16980418780),(1405,8781442908839042203787),(1406,9335079443522806939842),(1407,2892119),(1408,3416445),(1409,1121496924475826326),(1411,8781582520977380950175),(1412,454634856505781752285016908601761049657410),(1413,133606032556210),(1414,16980418748),(1416,70727990267133884027461647),(1419,8781708627814328426662),(1420,1062978718233223343),(1425,16242180192),(1426,1445717610041507888),(1429,1085473625686343855),(1430,1139547611231699122),(1432,2398346971951317434382),(1434,3383631),(1436,3416411),(1437,626472924403017505269532344504),(1438,1139547611231748312),(1440,2951834874649078087697),(1441,8965991418767879520390),(1442,1139541010403442861),(1443,13423403142),(1445,1292583126337929242),(1446,1134992872366907451),(1447,837755299443515453),(1448,8929061886975671803965),(1449,2398328957551734079502),(1450,1026919682966642856),(1451,95668787273862),(1455,837756402579324955),(1457,16711983288),(1460,3481969),(1461,1135030266030686301),(1462,1071985917487980717),(1463,1080987070167130256),(1464,74960522106096258035064984),(1465,1441187618644942865),(1467,102816753819802),(1469,9335151511563212128460),(1471,2398346971951317467150),(1472,1139543211641364653),(1473,616559428347343398083389521968),(1474,1711502556964683836),(1475,71937949244090909535092874),(1478,175934544551992),(1482,8892357580805304344770),(1486,1071985919098216587),(1487,1139544862318485724),(1488,626466576841461225469628711106),(1489,12885614656),(1490,1071960626908471438),(1493,1288061931101593614),(1494,1085473625686335657),(1496,837755298369495067),(1498,122060489121946),(1499,1085491220020134095),(1500,1139544860908855483),(1504,32340979549720044529565710),(1505,8412728729038447247554),(1506,7084252354570109820987),(1507,1026942225639629000),(1508,113812541137055),(1509,8191291231262544814215),(1510,9187505493132019597506),(1511,1116998273120706712),(1512,623997044361407790160098787528),(1516,101716503879814),(1517,824256600021844102),(1519,1094477526070509718),(1520,1094477526070542490),(1521,869297544030929050),(1522,139104060383445),(1524,9039899997201130422428),(1525,16617114724944771795730637837180223498),(1529,136905573990569),(1534,1288077324264357913),(1535,1094498968359362743),(1540,26296350451642499535708185),(1541,139104597278893),(1543,1441220604597829661),(1544,100616656593031),(1545,986391685037965471),(1548,134702725243050),(1550,8855274904080005603375),(1551,1288061931101593622),(1552,106115288711321),(1553,8781650092566124912779),(1556,8966176068551893532811),(1557,15938549891768062181424),(1558,97318457368710),(1559,1022417731398590602),(1560,37782916774043986845720624),(1565,4612122915974116999197),(1567,8855491099955487432747),(1569,1585329197751697487),(1572,828762948696916136),(1573,824256049930616982),(1576,1121529913046130869),(1577,71939277558301698171396231),(1579,1139547611231781084),(1581,15772401871),(1583,71032804631083553853604034),(1584,131957033336999),(1585,1121529911972389045),(1588,616566986015765833424005963970),(1589,1099011914909565140),(1590,16175161566),(1591,3579082725451138416654),(1592,1121530462735163576),(1593,29319698112943135964520465),(1594,1121530461929537689),(1595,193528878342224),(1600,1418702609883824188),(1601,1288072926217846801),(1602,101167352135815),(1603,1121530462130938039),(1604,1053937981860438159),(1605,2312442300053332916468614301057042),(1606,1032515441575152628765896966170),(1608,981886983818403975),(1609,4169319985712931749905),(1611,1094475876803010707),(1613,1139540462862344379),(1615,1292601820317450300),(1618,2398346976348290105366),(1624,111225787599529900205940815),(1625,15772426447),(1626,5132066196407620016681475903127746),(1628,12765709898993713274909),(1632,1085498367919333552),(1633,8892389113150192607367),(1635,1139544311555612853),(1638,4612208489316651565116),(1642,1121498024323154006),(1645,1139516821147566234),(1647,1585335794821431325),(1649,1139543212648243401),(1650,1058449279075721355),(1656,1094477526137757862),(1659,2150183021712667094620374800023562),(1660,1121502422705299632),(1661,8929061901822569136274),(1662,16711983320),(1664,9187505488733100589209),(1668,1441220604597854264),(1669,1441220604597854256),(1670,1139547610493149365),(1671,1139539913106481325),(1672,1139547609687875765),(1673,1121529912375042229),(1678,1121523865061089449),(1681,37782510941183410327478320),(1683,8966176069101918019757),(1685,626472924476854024459007885506),(1688,1067475172176052429),(1689,68916963058805820916039834),(1690,1585320400987488281),(1691,1094478076094898330),(1692,1121529911972421813),(1693,1139544862318100653),(1694,1121530463741477031),(1696,8965959894120512471208),(1700,96722330359086483117670447),(1703,9187564044322335940742),(1709,123616834470152191827386402),(1711,911199133549191299056666550380),(1712,8966176086144348250251),(1714,1121529913046376658),(1715,16175055055),(1717,76473450479740094625972418),(1718,8892402627796627038377),(1721,15973703887),(1722,4169432588351825379376),(1724,71939277558301698372518023),(1725,13577348635934461657136),(1728,9335174031210079535316),(1731,626472924403076050965243756749),(1737,711653963477475462),(1740,116009685147786),(1741,37782510941183410327486512),(1742,4612122915974116933661),(1744,1441214007528095791),(1745,1058448728716075162),(1747,37782510941179012280967216),(1749,8781713157803979694253),(1751,37783101309046965024546833),(1752,123615100291544634567647238),(1753,14020966716625669070901),(1756,1441187618846318617),(1759,133605831155925),(1760,71031845175179849388621963),(1761,309514329630138468605683425297),(1763,71939277553795349765021835),(1764,119861331779730),(1771,119861331779735),(1772,1094478076094881962),(1776,1288079523287638030),(1777,71939794188743396533059756),(1781,8265082710607321956496),(1783,8597124086889448800398),(1784,71938244391981243870298246),(1787,1008928376214077536),(1789,73146875099734884410867846),(1791,76473561110659443088392348),(1792,309519165923789295375412863002),(1794,15369437304),(1798,8744666513181148037259),(1799,11806479192865622056977),(1800,1072111691360620170398830813226),(1801,7158165463547197513866),(1803,76171219020329538498928782),(1805,14020088509751939129404),(1806,14564253830),(1807,9187564047075276095689),(1808,1121528814205788361),(1809,1572928),(1811,1966192),(1812,711647911263723535),(1813,927828394320977935),(1815,12322888959833724805134),(1816,13577312602188029493265),(1819,182),(1820,1914091971288039472),(1821,7600896314770914394139),(1823,1085496717980573866),(1825,13825138766),(1826,1687630),(1828,1121502422369714342),(1831,8412584591307564245127),(1832,579413066993516285054074077322),(1834,986391134678106271),(1835,71939498793112749145948328),(1840,71938244450550581296488621),(1844,824256600088977543),(1845,76171477315281164759933111),(1846,1085464278964977830),(1847,1080994218401956011),(1848,102816283992218),(1849,102816753819818),(1851,121510666330258),(1855,9003105614084372316335),(1859,70730351788228314701971594),(1864,16175194339),(1865,1139547611231781052),(1866,13319008618069786681350),(1867,9335151511563211866284),(1868,1139513522210095274),(1869,7195099482442733838508),(1880,16443531443),(1881,1139516821147680944),(1885,9335174003719671251113),(1886,596756016009306079611686912194),(1887,10604044318),(1888,1294366),(1889,12765628834750780792858),(1891,10603913246),(1894,1139544312226742454),(1895,1058466322915647630),(1896,1076488417939357864),(1897,1121523865061171383),(1900,134704335896755),(1904,1139516820946280621),(1905,8929061902373466046630),(1906,15772401839),(1907,1523770),(1908,1071984816164249742),(1911,136904567423128),(1913,123159866613912),(1914,15772377295),(1915,4612208486566060294173),(1916,589330491504445070058420650126),(1920,869298094457921712),(1922,616567892451844588970341572791),(1925,981899631557959818),(1927,4969789582975919384090414312243342),(1929,132507124932784),(1930,101167351849095),(1931,37783101309056312685486140),(1936,9187577558970179969174),(1938,869281595943796752),(1939,15973703839),(1941,58639691477383589835980938),(1942,589318098354388868700751118474),(1952,37783101309056312416796689),(1953,8043492070650799120522),(1954,8892389086209204658342),(1956,1013430877135913114),(1959,9187564022332975931565),(1967,8965959894120512495790),(1968,124806650757288),(1969,8412557571359201657000),(1971,8412526040113757872262),(1972,869297544769167533),(1976,15680295474736128458800),(1978,1090000867967975594),(1981,1094478076094898346),(1983,1094477526137757831),(1984,68915671629080378624761991),(1985,1094498966681591986),(1991,1139547609755197624),(1992,136903225057464),(1993,75263934283211826116313222),(1995,8781492450084345192587),(1997,1657454962584387632),(1999,76171182144862937689759914),(2005,9298280542513306992820),(2006,1121521114201645228),(2009,927840490828922958),(2012,1288072927291629590),(2015,1099011913835569335),(2017,1076485117055426698),(2020,828762947891437703),(2023,123315045737123898500644930),(2030,1491030),(2033,1094498966614499475),(2036,8781582520977380950155),(2043,8781474434586323828871),(2044,1121530462734844057),(2047,8892402629446632841386),(2050,13577312602188029632529),(2053,1094498968896159890),(2061,18136064199188363872485390),(2062,1121529912375124149),(2064,131957033476264),(2070,564568668182832007651624870082),(2071,12765583798204147130397),(2076,11584825526706189361181),(2079,1139547611231649980),(2089,1139544311153205436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x349c69b83250299 0x60c1828171077e 0x12920a6c2410ad2 0x53471b4277899a) (w 0x1bd443d881e829b 0x264c31180e50c92 0xc144028bff2016 0x5c410887da858f)) (q (w 0xc141928a791b46 0x1b947df42f38306 0x15ac61484dd1b32 0x26dc11587d70fb6) (w 0x350419e8f5f10d6 0x23404d8cf11efe 0x28d40b888dd1f5a 0x10040c183050e0e))) (q (q (w 0x24b419280870c3a 0x5c2115c08705e6 0xbce0c18f7f0fb6 0x1c1c1798fad142d) (w 0x60c39482c70dfa 0xf8c55f88e485e7 0x2f7c1a18fad01f6 0x2ddc50a430b99e2)) (q (w 0x16bc46e431d8452 0xcf446180fb125a 0x8e418581ff063a 0xbcc69b8be10732) (w 0xc14163861d0456 0x1c1c0c1814d0f12 0x90439485690dfa 0x536383895d1746)))) (q (q (q (w 0x146c65c85030e5d 0x5c42e185a100f6 0x1c1c381870b06f6 0x2ce457287770dfa) (w 0x50c5fe877f1602 0x71c44a81c100f7 0x8ae383881113da 0x191c2a0841d08b5)) (q (w 0x1b843e9872d0a9a 0x15bc2b9859d0b3e 0x1f7441980050a0e 0x88413487551542) (w 0x1ef46848d0b1b72 0x28f459c8b010fda 0x4045fe877f0f02 0x50c37e87030e16))) (q (q (w 0x2b941c183810742 0x6ec44a8bfd0efe 0x25d412083a102e2 0x50c40889ed0456) (w 0x27e446e89951216 0x35e462f40058e0e 0x166a115c9230d32 0x134479642c780e6)) (q (w 0x1a7405885e31792 0xc2e34e866085e7 0x1a741fd80930e91 0x1b9c3c543339c8a) (w 0xc9c81087208793 0x82c2a443cd9086 0x386c4e643e99cae 0x1450c43eb93aa))))) (q (q (q (q (w 0x12f2002c707063e 0x1e2a1fbc4bf090e 0x7041ed84118736 0x87462481f100f2) (w 0x11451a835f0426 0x84e19c8033125a 0x27c45178abd11ad 0xe642028df6883b)) (q (w 0x205c591444b92ae 0x112c67c82e105b6 0x22cc60f877f15ca 0x7240de8f2512ae) (w 0xd7c38780bd0362 0x392417880fb008a 0x1b8c20142e1946a 0x21245c28d5e8807))) (q (q (w 0x6bc1d28e11105a 0x235c0d488b313ee 0x27c44f7824310d2 0x1141af895710ca) (w 0x2e0a0d7ccf9055a 0x228446083a50c06 0x112e470847b0f1a 0x21a222dc8d9183d)) (q (w 0x116c42788b90486 0x18a471c444b8896 0x2340c88abd0f06 0x257c42c88cb0cde) (w 0x112e225896112ba 0xc8443a886911cd 0x375c0b08aee88ef 0x321c47d8f050c06)))) (q (q (q (w 0x2d8c22583ff1db2 0xbc407d8a3506be 0x11dc0da81c101c6 0x100c0d781b50897) (w 0xab44818ee318b6 0x392407d835f19f2 0x24b410982e1146a 0x11b41c2818c835f)) (q (w 0x112c2908c1d0852 0x6d40e082f101f6 0x1aa40b0858e870b 0x297c20588fb0c06) (w 0x6d419283850dc6 0x28d41af8b630382 0xec03c8c5b01c6 0x3924022835f035e))) (q (q (w 0x24b410982e1146a 0x213427d88308077 0x1d6c14c808d109e 0xdfc3d987b50f42) (w 0x6be2908c1d08da 0x84e1498b111169 0x10141c0820d11bd 0x836109879f15ca)) (q (w 0x232c04687391579 0x6bc10682e190b2 0xe640e481c1036a 0x22ba0d7c2f103fe) (w 0x228442788770282 0x239c27d89d48283 0x50410683a5113e 0xb8410987a30eb6)))))) (q (q (q (q (q (w 0xab40e481c1036a 0x24b40d781c719f2 0xcf4178833f03fe 0xec51a81c706be) (w 0x218415d820c835f 0x118414c4213939e 0x1ecc3da87a10eb6 0x1484236842906fa)) (q (w 0x88a106c213041a 0xe6467c82270806 0x7fc49680f3041a 0xcfc0e3833d05e2) (w 0x6bc0e0835f0076 0x307417040f3946a 0x24b40e481b501e6 0x71c1af833f03fe))) (q (q (w 0x3ce62d803b146a 0xe6c1bf83a513ed 0xa4c3cf878b15ca 0x22cc6fb81ff0486) (w 0xbc419f8a2f0352 0x28d41af803b067a 0x11407989f112ae 0x17a0d7c1b1125a)) (q (w 0x116a106c22705b6 0x17c1e589f7032e 0x235c459833d05e2 0xac43c5421392ae) (w 0x7c411683db0527 0x1c3c10683ef0426 0x223c0de81af067e 0xd7c01d833d0386)))) (q (q (q (w 0x24b402280f3146a 0xec19e833f108e 0x223a106ca3506be 0x2eac45981b9032e) (w 0x2af414b87a30eb6 0x8344328a2f011a 0x255c4f881af11ae 0xec19f81ff01e6)) (q (w 0x24b40228a3506be 0x19e437489c08077 0x1e8414b81ff1dc6 0x2eac3bf878315ca) (w 0x6d445688d11c56 0x254451a835f0382 0xec3b680451362 0x3ce1788333125a))) (q (q (w 0x38ec715891d1755 0x6d41cc88ad11a2 0x25441af83ef0382 0x65c48180f2832f) (w 0x1144d88a3505e2 0x3ce199892d0076 0x65e0da823f11a1 0xcf472480fb03fe)) (q (w 0x28d41af876d01e6 0x24b4022803b1362 0xec4d881c90666 0xee199892d008a) (w 0x3ce1e582db19f1 0x65e4d8876d032d 0xfba0d7c1b51f25 0x7c40f982270e32))))) (q (q (q (q (w 0x3ec22d420d86b6 0xd7c724833f05e2 0x25e04b82228427 0xda4724844918c1) (w 0xea11fc2ff203a 0x2eac0a042bb9ace 0x2d5c5538c528283 0x6440a0873885b7)) (q (w 0xda609a851e85c3 0x312217bc2f70075 0x1dfc57286e905e2 0x3bc4688e2b1756) (w 0x7240e081b5115a 0xbdc4e08a3506be 0xaec4a8892d0076 0x3bc02289b081df))) (q (q (w 0xec10c892d0576 0x1dfc64689bc8077 0x16844df84f10df2 0x22b463881c70732) (w 0x3c04191832d1382 0x26b41aa85330382 0x25442ec89af0286 0xec2ed85dd11a2)) (q (w 0xec2ff81cc81df 0x13c4267877e8577 0xaec35e866d038e 0x23443a389c10b42) (w 0x17644d789510bba 0x176c0e088ad135a 0x231a15dc03b039a 0xec3a382bb0112)))) (q (q (q (w 0xf6c0b285188577 0x17fc0e084f11c56 0x2eb40e381c9125a 0xaec7d9808506b6) (w 0x177446886a101de 0x176c4d689511306 0xf2042c03b039a 0x323201ec1cd0bf2)) (q (w 0xe942d089bd0536 0x2ce401e89c10f9a 0x1e443bf89b915ca 0x38ac0e088ad1756) (w 0xb8c496885f1f66 0xab416b82dd05ce 0x25444d78143010a 0x17742ed85d911a2))) (q (q (w 0x141201ec03b039a 0x2dac22d874b05e2 0x27dc08089d71166 0xd541e287b6810b) (w 0x1cfc7c78a4a81df 0x3bc04283c71bfe 0x178c2ef88d7138a 0x255c4d8888f0dfe)) (q (w 0x24b400d804506aa 0xf4300809300ee 0xd5418a403b8076 0x11d201ec53305f6) (w 0xd7c67c821d1ebe 0x3be227892c810b 0x82c10884571ecd 0x5967b488ff0676))))))) (q (q (q (q (q (q (w 0x28d41af8b6301de 0x2d8c0b2421d8076 0xa6e51a816586be 0xea15dc8ff1c91) (w 0xee422942e791fe 0x65c62d83ab0a26 0xb9c562833d01f6 0xccc49686010bce)) (q (w 0x7fc10e81c906be 0xb9e01d8a350576 0x21c40708c5b120d 0x1e1407d81af032e) (w 0xc147bf8ac5067a 0x6d415d81ff05ce 0x28d41af81c70392 0x179c3008333125a))) (q (q (w 0x39120cbc03b043a 0xb9e0cb821d8d2a 0xb9c3a485fd004d 0x3d3c15d835f0f0a) (w 0x24d2173c03b032e 0x3d3c7c082e706ba 0xec1af8b630576 0x1d0201dca35032e)) (q (w 0x8743a44197913a 0xdc01a8bde843b 0x8de017823685cf 0xbde422827b05d5) (w 0x9ec18e8f611615 0xca4114830517c2 0x228424188e685f7 0x1efc51e818f11aa)))) (q (q (q (w 0x120c3bf431d8f7a 0x22a44b7897f031e 0x21c18e83e3119a 0x7941ff8bfe863b) (w 0x3dec175833383c2 0xbdc7e18bfe85d7 0xbde008884501ca 0xcf41a082fb1a6d)) (q (w 0xfe453142fb860a 0x2c17b82fb0cea 0x63408189ac85ef 0x1e6c0ad800711a2) (w 0x233c12389af00ae 0x22b451e8a530906 0xefc3de87bf1382 0x2aec1f08267102a))) (q (q (w 0x39cc15c83991ec2 0x23dc4dd896b1ef6 0x191462d865f1302 0x24b45ec8325003a) (w 0x8741bd803b07f2 0x8a41a181ff0e92 0x4bc1828341067a 0x152c6ce401d85f6)) (q (w 0x213443a884f00af 0x3b1a081c86510b6 0x5bc4188103011a 0x25dc615897e8207) (w 0x40c59885d312f2 0x130426e892302de 0x56c334869f096e 0x1ac41b2900b0b0e))))) (q (q (q (q (w 0xe2c1e083bf050e 0x4bc0ff82f70732 0x2ffc1ff899305f6 0x3411b82e7125a) (w 0x8a436a832b0c46 0x91e1828341067a 0x20b4470898d11bd 0x5bc08185d300fe)) (q (w 0x130426e892306ca 0x56c3a084b70d62 0x402c29481530b0e 0x2ffc1ff8993025e) (w 0xb9c18286d50c46 0x1a7c7bd8239046e 0x91c7bd8d270172 0xbec3a482f7001a))) (q (q (w 0x188c1a0822903fe 0xc1419e86d50656 0x2ba4468407f925a 0xec03f8a62848f) (w 0x270203fc01d043a 0xf040ab89af048e 0x3d9c3f2870d115a 0x1a740b38f7b03be)) (q (w 0x1fc14682a10422 0x140436e86230656 0x745ff86d507fe 0xd0419e82fb0452) (w 0x1d2417b83050076 0x1c341a18f7e803b 0x120c3de89af171a 0x23440c6877f147a)))) (q (q (q (w 0xe644b588ad1382 0xc141df8523025e 0x1fe01d81f70782 0x1e0c4bc8f7112ed) (w 0x234a0b3c18d16a6 0x228446b887900ae 0x239a02bc167119a 0x40c02b897f16a6)) (q (w 0x130426e892302de 0x8dc3648587096e 0x264c09780fb05ce 0xc945ff83ff060a) (w 0xd0c1b2811300af 0x24b41928c491cd6 0xbdc03f869d0d32 0x148c0fc81f101f6))) (q (q (w 0x7dc1e08305077e 0x4442cb407f8076 0x148c03f815702b6 0xec0fb83c1077e) (w 0x2d5a03fc2f7060a 0xcb40f384651cfe 0x474163410383e6 0x2f841998be1060a)) (q (w 0x55c0ad859682cf 0xec088810302ce 0x7403f82f7060a 0x1f420b3c21d0e92) (w 0x7945ff83ff0246 0x28d2114c2f70226 0x3d841b08cf10736 0x53c0af83dd2016)))))) (q (q (q (q (q (w 0xbdc01d81130452 0x59c10e801d00fe 0x53e18287490206 0xccc0398c290b35) (w 0xbdc01d814f17c2 0x40c10e801d00fe 0xdc2081c3050e92 0x28d20a7cfb306c6)) (q (w 0x1b54311800d06c6 0xc140a78699064a 0x1a74722414f9efe 0x3dfc194814e82cf) (w 0x1d2410e807f0206 0x59c3a4407f803a 0x19544c981968207 0xd8c2898fc30dee))) (q (q (w 0x203c18281f303e2 0x3f0c7c1414f9ef6 0x3eca0b3cbcf06f2 0x402a0cbc51318b6) (w 0xc1402b832502a6 0xd0c088810d05ee 0x293c5fe40579efe 0x234444489ad0572)) (q (w 0x3a4c02b89bb12d6 0x65c0fc8d2704fe 0x24b40a7816706b2 0x43408883430206) (w 0x3dec09782eb1efe 0x7403f8d37101e 0xec182821d0e92 0x3404021401d8f16)))) (q (q (q (w 0x18f41e8404386ca 0x1a340fb830c80af 0x1a5c35f407f9cde 0x53e05681a28207) (w 0x2fa081c6390205 0x246a0b3c20f06c6 0x65e7a4858f0bc2 0x17d205cc6210171)) (q (w 0x1a5c2ac41a3821a 0x8a634d8612843b 0x1b4a123c5df0d0d 0x17842d4427f8dc6) (w 0xb9e34e8b06858f 0xe9a186c6971145 0xd5c213432b8826 0xd6e34e8dc686ab))) (q (q (w 0x1b7a061c5df0185 0x54112435d8d32 0x3f612580fc844b 0xbaa1b8c6931ffd) (w 0x178c0a742eb901e 0xde630e8416829f 0x1d4a1bec4150cf9 0x1a7444b43858b42)) (q (w 0xe9e789845c8717 0x33da1d5c1fd1109 0xffc3d543c583b2 0x1fe03f868a878f) (w 0x10a1e8c15710e5 0x33f45e84043880e 0x100e34a871087c3 0x8aa205cce50899))))) (q (q (q (q (w 0x244233422b801e 0x105e01a8e1c882b 0xdf21aec5e306b9 0x177c1c5437d8812) (w 0xc2e004830a8717 0xf42204c3590f1d 0x43402143d1814a 0x109e16787b88087)) (q (w 0x8aa205c8f50815 0x290c0c7422b8bb6 0x21a2214c08d056e 0x14a436b444b856e) (w 0x11361dc83931772 0x3d8222ec5b50d91 0x1ad21dec3c1077a 0x5e407c446182be))) (q (q (w 0x5e61de873e81f3 0x119e5db84d90c11 0x7cc51a835f0091 0x17c1e1833a8093) (w 0x28d41af870f1c0a 0x98c151869e80bf 0x2478a874906fa 0x119447d8c711e0a)) (q (w 0xcfc77180e30dc6 0x381401d849d1c92 0x14cc0da835f0e1e 0xdf651a8cf90796) (w 0xac46df83b7067d 0x76c105832514be 0xd7c7708ee500be 0x193462b43b7946a)))) (q (q (q (w 0x1d2434f80ff0ca2 0xec24e8ee30dc6 0x3a4a236ca3506be 0x3cc77183ef0746) (w 0x7dc0f883cb1dc2 0x3ce51a82bb06be 0x17c52f812508d9 0x3cc1af833f1dc6)) (q (w 0x2372079ca350576 0x1c1c45b8a190426 0x1c8476c88c1105e 0xfbc17880e30462) (w 0x8341ed8e49067e 0x6d41af81f303e2 0x17f43018a350382 0x286422d88dc841b))) (q (q (w 0x20bc3838213916e 0xc9c06f83071182 0x312439082f11db2 0xa34715820d0c82) (w 0x6d41af803b093a 0x28d42b081c10392 0x234a106c5fd0c06 0x1c1c45789d508b6)) (q (w 0x3b941f543a38426 0xe9460f877f1602 0xe9645789d511a6 0x1ec228858b13b9) (w 0x2d7c44a88dd1926 0x1ee3838a1910d6 0x1ec69e86dd0749 0x21c40d78d9901c2)))))))) (q (q (q (q (q (q (q (w 0xbc419e833b0066 0xd7c106892d0746 0x7040e481b5038e 0x17f43018a350076) (w 0x234c047882e80f7 0x1c1c44a420d90c2 0x83476381010747 0x34f418386cf1182)) (q (w 0xcf419f82f10632 0x180c2fe807b01f6 0x6d451a81c706be 0x1ee01d81c10392) (w 0xf84320823f069d 0xec24e84f9088e 0x83651a835f0e4e 0x84a18cc34f1469))) (q (q (w 0x1352109c8950202 0xe643838a19193e 0xd3e0e081b5038e 0x38ac0a084210425) (w 0x105446e4141893a 0x19a422881411e4a 0x1a7c02b82f11d62 0x9e414182c9125a)) (q (w 0x17c3a4834f07de 0x179c11f83190c82 0xec24e81b5038e 0x1c9c3178c870dba) (w 0x18242ca8a3506be 0x1ec0e481c1041a 0x5042ec80048283 0x1a0a0c1b50306)))) (q (q (q (w 0x9141e2879b05ea 0xe0c1c081d900ba 0x18643378cf90732 0x1a9415682c3057e) (w 0x10945728b691c62 0xfd45a0877f0f06 0x133451a8c831926 0x1e01d8415011e)) (q (w 0x275202ec1c11761 0x1c9c317805d000e 0x272c4308a3506be 0x234c0e4807b0282) (w 0x20d2003c1b50282 0x23c39c895308f2 0x1c42c895d1196 0x7240da81c70076))) (q (q (w 0xecc02f40079c4e 0x17651a83d919f2 0x1c51a81650109 0x6bc17b874880f7) (w 0x8b468e833d0bfa 0x1747c088ff08a6 0x1ec1f683b50766 0x1c3c7028007017e)) (q (w 0xdf2003ca3506be 0x1c1af8eb30822 0x3b84111407b946a 0x19e4024840900be) (w 0x1d02024ca3506be 0xa0c66d8c2d08ba 0x1bbc02f8b551dc2 0xee469e8227036a))))) (q (q (q (q (w 0x381403d8049017e 0x1c0e0835f0e1e 0x6740794007946a 0x14cc0038021125a) (w 0x841db8a3506be 0x28d41af85331d66 0x126024807b800e 0x3dd4205857f08dd)) (q (w 0x3dec1418c9b0d3e 0xf45aa805f19b6 0x9c1138749053a 0x1ec02480bf0772) (w 0x1c3c702803b093a 0xf60038a3506be 0x3b92024c00701dd 0x1ee02480070126))) (q (q (w 0xd7c06f81db0799 0xaec7248049007a 0x394467c40ef946a 0x3c5403d8e4f01e7) (w 0xaec1af870f1c0a 0x28d402480ef047e 0x28d415d80f280f7 0x5061648e9a81e7)) (q (w 0x2b2405a81bd100d 0x19bc0a080f30332 0x23bc3fe88210992 0x3b943e8890515d6) (w 0x38c077823f00f6 0x127472482bb067e 0xf451a835f0076 0x1ee02480070126)))) (q (q (q (w 0x38e51a835f1fc5 0x23bc40384c90521 0x241457587fd1042 0x17c28b8f6901c6) (w 0x28d41af803b047e 0x1ec108820b007a 0x1e2c0248007064a 0x12400380931dca)) (q (w 0x24b477289cc8093 0x27144a980450aa2 0x284203dc0070076 0x1142a8892d1dca) (w 0x1ec38389ed12ba 0x28d411f80210076 0x5c2010ce27000e 0x1e2c18f80210352))) (q (q (w 0x144148803e8043 0x3b9c71381711dca 0xf402286d9125a 0x842f0803b093a) (w 0x860d4800700f2 0xd2203dc00700f1 0x8fc02f820b0372 0xa4445b85170f16)) (q (w 0x2451a835f1432 0x11449680490022 0x1e1422940e3807a 0x321c19e833f064e) (w 0x1f2428b85430226 0xa4433788af04d6 0xd7c071870713aa 0x1240088009146a)))))) (q (q (q (q (q (w 0x24b424e86d90042 0x23c01e807b008a 0x24b477280510076 0x1ee713807b008a) (w 0x38e435870710c1 0x3b9c0108ec100f6 0x8fc4388dfa80f7 0x1ec03b80930036)) (q (w 0x240038a350042 0x298a010c0490022 0x38ac229841d01f6 0x12744968431008a) (w 0x2401e80070076 0x2fc69e81ff0092 0x1de51a835f0042 0x3da4105845700bd))) (q (q (w 0xd7c01080bf00ee 0xfb402e4077946a 0x95447f820b071e 0x55c51a835f017e) (w 0x30a434f407b8092 0x1ec21884530e92 0x9c69e807702ae 0xec24e8021017e)) (q (w 0xf40038a3506be 0x120c4eb40218092 0x3ee4097815f0efe 0x298c34f80fb1852) (w 0x22cc22988ff0e92 0x7cc1cc89f71e4a 0x24b45ab8085008a 0x2401e803b093a)))) (q (q (q (w 0xd7c05f80bd0092 0x6c40de8007004e 0x172013c021146a 0x2fc013820b05aa) (w 0x9e0108a3506be 0x3b4c02684ef0199 0x1b9415080810192 0xcb406f86b700be)) (q (w 0x1c3c7028d3d0416 0x9c004803d000e 0x70c67c8049013a 0x8451a835f05aa) (w 0xa8c12583da809b 0x33e40de804d03ce 0xf451a82d5013a 0x13601380210092))) (q (q (w 0x6f4792845b1165 0xcfc0d882f101f6 0x2f451a835f1c92 0x6f4129407792ae) (w 0x2d5c61681f303e2 0x24b402289f700ee 0x28d40108027009a 0x124004803d000e)) (q (w 0x28d41af8314800f 0xb7417188168043 0x1c51a835f0e1e 0x7342278756804f) (w 0x1b94643403d800e 0xa1c35e860709d6 0x3814068830f00be 0x2cac34b803d0e1e))))) (q (q (q (q (w 0xd7c00382d70536 0x44c19e4045946a 0x2d400a8011008a 0x1a5c0e481b5084e) (w 0x71c003803b093a 0x28d41af8f15007a 0x1c16b8020808b 0x84013878a8043)) (q (w 0x1c022884a8043 0x28d40108cf904f6 0x13541708ebe804f 0x254c5d883808093) (w 0x1c1c109895c809b 0x1dfc5728ec1009a 0x24b424e8e2b0092 0x22401d83db004e))) (q (q (w 0x6d40e081c9038e 0xbc41cc8007007a 0x28d40108cf90646 0xbdc35f403b91fe) (w 0x10cc30381af07b6 0x1c0448ed30fd2 0x8467c803d0382 0xec19e833b0066)) (q (w 0x98a024ca3506be 0x31c447d801118da 0x1a5c022832d054e 0x18e46a7805d00be) (w 0xf40da80070092 0xcec019802119f2 0x28d41af803b067a 0x7c40138c48800f)))) (q (q (q (w 0x28d41af803b000e 0x1b943f084ea800f 0x1af40fc86070e46 0x26da010c2870502) (w 0x2574013c86b0ec6 0x2e5402080510e0e 0x38fc00f87e108b2 0x7e475886e50e92)) (q (w 0xa0435e827b0732 0x88c4968021050e 0x1c0f88c4903ee 0xf66df887e8077) (w 0x342c1bf828f0945 0x1ffc3e2875d166a 0x25744db85f31012 0x5f43838a1913da))) (q (q (w 0x199c22884a91bd6 0x130400f803d064a 0xf62a1892d000e 0x25dc4a5879d09d9) (w 0x1164bf896f12e2 0x2b3c3de85f31a91 0x277a024c7b50f5e 0x288443689ef1b86)) (q (w 0xadc6cd404d880a 0x255c4b3885912aa 0x2a3a024c049009a 0xf43a4404d800a) (w 0x1af4178827b0732 0x841eb82870502 0x7c462481f70446 0x18dc01d8723000e))))))) (q (q (q (q (q (q (w 0xee6a0878a8043 0x24a2010c02103e2 0x106201ec8950202 0x27742df849b0de6) (w 0x26dc4cb845108aa 0xacc211820880bb 0x1e8454c8bc1094e 0x17e20287b30fc6)) (q (w 0x237403bc1a710d5 0x1e6402f809b0122 0x17432781dd101a 0x101412187b31032) (w 0x1c1c4ba895d136e 0x1c198804100a2 0x350449683d70d86 0xa141cc81f9000e))) (q (q (w 0x7c462482f1050e 0x1a5434987470c6e 0x88a010c0210d5e 0x31240fb802111fe) (w 0x124022402183e2 0xe6451884590b12 0x7e453884c10a86 0x1b0417887e1000e)) (q (w 0x1a4c3a387270a62 0x24b414382810d76 0x350462487210d9e 0x7c40fb80211f56) (w 0x8439386c10c0e 0x31aa010c2870502 0x18dc1d38afd1d22 0xac462b846517ca)))) (q (q (q (w 0xf0411186e314be 0x7e40f881f70042 0x26da010c2870502 0x1c1c76089ed0e8a) (w 0x78c07e8041008b 0x199c19286d5060e 0x9ec0fc800714e2 0x1c5c23285430982)) (q (w 0x1af410c85fb0d76 0x17614382810d2e 0x10bc36b809d1685 0x17ec257805d0a4e) (w 0x21c35e821908ca 0xa0434b86bb0e2e 0x1c1c3e7405d850e 0x39b4108805c80bf))) (q (q (w 0xa04010827b1096 0x1af4257821880bb 0x116405a407b8d2e 0x261a042c019192e) (w 0x1b9404287d100be 0x26da042c2110e46 0x11429c878311d2 0x3ec76381910e0e)) (q (w 0x17942c88ed9067a 0x13ac3b280410432 0x3f4112806d0832 0x1b9403d8085002a) (w 0x7e4003805d0e46 0x212c0438e6d1982 0x1a5c35e84c104f6 0x11614082870042))))) (q (q (q (q (w 0x3e5c0f28d9917fd 0x1141828303067a 0x9ec73682110d2e 0x863c580210502) (w 0x3fa2022c7071251 0x3c2c333405d8d3a 0x93455582cd0d7a 0x1a4405d407b8cf6)) (q (w 0x2e747cf82a6810b 0x22041a889648127 0xf045a28740816b 0x21d46d388628177) (w 0x2542064c85910b6 0x34646889af0286 0x1d1c24c848d0cc5 0x1d1c049893c81bf))) (q (q (w 0x3be1138c4a8127 0x221a079c06902d5 0xa1c42941418e8e 0x55e596903f18ae) (w 0x59681f828718ad 0x32643286d90191 0x46e1f1811b0319 0x33c20b5c2cb0ab5)) (q (w 0x5f61058441045e 0x259a0cec0071191 0x6a65a688a7075e 0x18603080f3030d) (w 0x30c2079c09f03a1 0x2e433541af8742 0x11a421541b18cc6 0xd5453e87d0836b)))) (q (q (q (w 0x1c7ee41bd86ae 0x2db474940418082 0x13244b041c38cfe 0x40e1698102839b) (w 0x1d520edcc511c6d 0x3e402141dd8626 0x3a407387fa81f3 0x119434086d681cf)) (q (w 0x2422104c6eb0c96 0x3d8400b81fd1326 0x8240098853001a 0x17cc2638fce802f) (w 0x10dc13841fd8bde 0x83616984da8413 0x3fe2109cf7f14c5 0x1f7c717422386ca))) (q (q (w 0x35ec4be42258c62 0x25ac266897912ea 0x46211fc97910b6 0x31413b862f0072) (w 0x2da43b587e3200a 0x229a01cc2c5099a 0x3c44aa81370bda 0x3c63718bf2818b)) (q (w 0x2a8464280cf0fa1 0xa4134887105e2 0xe7c604868f07ca 0x28244d389e5117e) (w 0x2b943ad8347016a 0x2ff451e87bd0efe 0xd141a180c50082 0x2d61a8834d0696)))))) (q (q (q (q (q (w 0x33c3fd8a051541 0x321419d81131b32 0xa4134887105e2 0xe7c604868f07ca) (w 0x1ef43bf8ae50eb6 0xa60208bfd147a 0x15841168d870c81 0xf4c0f385fb179a)) (q (w 0x59481f8a5f0562 0x1d1c4a78963019f 0x22f208cc5f915ee 0x46401488ab019e) (w 0x3142fc8af70e8e 0x2d41a6834b068a 0xa61a185dd0bb2 0x318a067c4fd128d))) (q (q (w 0x297c34783d31bae 0x278c1cf8165207e 0x33c08c80291162 0x17e41a18345016a) (w 0x3140208bfd0eb6 0x2592014c5dd0bb2 0x40fc37e88bf10ba 0xa41f1839916a2)) (q (w 0x2ff451e87bd0bf2 0x17742ec80c50082 0x1045d180410e06 0xa41d180408053) (w 0x2d60c180408053 0x33e1e981651469 0x1bac1948ff91469 0x2d401485f9019e)))) (q (q (q (w 0x33e81f8a348053 0x3b0405a85f90052 0x177476040298bba 0x10400387888233) (w 0x6fc43140298052 0x176c0688143106a 0x2ff401485dd0bb2 0x34608c80410202)) (q (w 0x119463585f70649 0xd0c51a86e30efa 0x1ef4067839907c6 0x7045d180d1147a) (w 0x2bdc02080b50052 0x1c1c44a85d90bf2 0xa40dd8ee70082 0x1e2c078807c8053))) (q (q (w 0x17e40148d1115ee 0x229205aca350bfa 0x28da067cde1020e 0x2e042e2807f207e) (w 0x17e41e087411a1e 0x2ec47f8029016a 0xa62fc8029016a 0x3dea03fc8ff0721)) (q (w 0x17ba05ac28504fa 0xf941f185f10412 0x28f43bb87bd0ffe 0x322a05dc39f0efe) (w 0xf9413680d5062e 0x1f140bb817507c6 0x1c30840d18ef6 0x219c19880d081ab))))) (q (q (q (q (w 0x1cbc362861110b6 0x1fcc3ae8841107a 0xe1409d8ec30ff2 0x35442d83af0b42) (w 0x35634c8ef881a3 0x3c467e832900f9 0x414a03ed03f14be 0x4e41e941198b96)) (q (w 0x4de6638165207e 0xe0a09dc02908cd 0x2a7c6d141759902 0x1f60b2807c82ef) (w 0x3aea0e0c3b31bb1 0x11340e088530fee 0x2f3432641c18dc6 0x826371889114be))) (q (q (w 0x24446e81b310d5 0x316c50842458136 0x22dc50c83af0faa 0xba439342538bb2) (w 0x3b3c25c867b018e 0x284c20186371c42 0x248c1ef828d04a6 0x31e4fd8997179a)) (q (w 0x284470b87d51425 0x100a129ca191d9e 0x16c449185b51dea 0x165406342558b66) (w 0x265c2d98bc30b62 0x31e2db85b513f6 0x225446e892b1395 0xe443581c50366)))) (q (q (q (w 0xeb43de87c1147a 0x2f3412288b71432 0x16d430289fb132e 0x16cc06389b70b6e) (w 0xe64fd89971786 0xe450986370df5 0x286445b8bcd075e 0x16d42db85b31786)) (q (w 0xe62ca89fb132e 0x388a063c3651f91 0x16fc5354245800e 0x103c06a850b02c2) (w 0x53e088814e82c3 0x8e15b808d0045 0x22da131cbcb067d 0x98a134ca19075e))) (q (q (w 0x3fda135c4b7006a 0x177c00e426d8d3a 0x127400e4271893a 0x242c4fc802284fb) (w 0x2252142c86b132a 0xb4131428f8376 0x17343c5402d84d6 0x9ae138800b064a)) (q (w 0x2f7c5f083bf1e85 0x34128878b1a4e 0x59c00480bf06b2 0xf0c1df8d268537) (w 0x3dfc17d835902c6 0xcc0b3800b0012 0x28d4498829b0f16 0x9f42f185db04d6))))))))) (q (q (q (q (q (q (q (q (w 0x24c4006403384e2 0x8440048033170e 0x74a135c69d015e 0x9ac11789391e56) (w 0x24005800f000e 0x1a7405782110552 0xcec193872084d7 0x9c6108826b06b2)) (q (w 0x8440f990211085 0xa6c16c81d28537 0x2bc108869d000e 0x3c13583591e56) (w 0x31c13880090016 0x134020426b8422 0x175c0bf804284e3 0x27ea021c00f0832))) (q (q (w 0xa6e020817f8e0e 0x3e4439185350831 0xfdc14d8d01025a 0x434019800f05b6) (w 0xbc135801b06ca 0x31c0158037041e 0x150c1cc80488057 0x124439385890516)) (q (w 0x3b44176848f0926 0x12ac7c884dd0832 0x24b400780070982 0x1a641328b630d2a) (w 0x6941eb402f8012 0x1c176828b04e2 0xde019800904ca 0xcc01b81ad04e1)))) (q (q (q (w 0x1a64246848b08be 0x114c372802f005a 0xc9c04b8b630786 0xbc434a8d3d1db2) (w 0x83c015810d067a 0x6c1228033018e 0x163201bc36504d6 0x106423980f90086)) (q (w 0x1b94017802d006e 0xc9c04b83c308a6 0x2d8c69e82f11db2 0xac34c8695067a) (w 0xd9400d80c7041e 0x2c122800f021a 0xae13580330012 0x27b44ae80551431))) (q (q (w 0x144383899513f2 0x2262016c0411c4e 0xbe47088c517fa 0x18bc39d8b691f35) (w 0x1b8c15885950f06 0xc7c0028133148e 0x174201bc1890306 0x10e52f82b10b72)) (q (w 0x5841d084dd1251 0x10c0168a191d9e 0x1a8415c89fb006e 0x60c122800f000e) (w 0x24b401581890e0e 0x10408085e704d6 0x43419e40378066 0x12242ea404386ca))))) (q (q (q (q (w 0x248c13186090376 0x3b64060827f1aca 0x158c5b180431d62 0x2c08683651ff2) (w 0x9c2021c5db001e 0x360402640498dc6 0x1041158097864a 0x158462f80968183)) (q (w 0x13204bc00f0082 0x25c30481cb0b92 0x3c49180c10142 0x10402185db000e) (w 0x183c6598472809b 0x103c209855d0f0e 0x1260248009009a 0xd0c6848a3f148d))) (q (q (w 0xde44ed89210202 0x256c4498b6311b6 0x1240fd81f503f2 0x1e2c02082450086) (w 0x10c0b4814e8087 0x2572021c00b0012 0x55c17887070e6e 0xd641b18cfb0682)) (q (w 0x98c5e5892f0686 0x9142ed86a9155e 0x6cc08880410016 0xc940a7812f0356) (w 0xc430186071dea 0x1040bf80330086 0x9b449740498066 0x9545db404d855a)))) (q (q (q (w 0x24b4356895c812f 0x5c40288b4f07f6 0x33f404b804d0e0e 0x6ac77a812f0092) (w 0x3c056814f0366 0xcc0218041048a 0x40414781708093 0x136383844b06d2)) (q (w 0x7140df8b4f1055 0x90c15c804d10d6 0x1444ae83fb125a 0x1043838ec11c4e) (w 0x10c77a82450092 0x16c4201404d8066 0xc45db805b0612 0x13434a8cc309ca))) (q (q (w 0x3c01980430092 0x1a546b94031800e 0x10c11982708087 0x1a1474940498066) (w 0xbfc00680210092 0xad464286950c3e 0xc401580070f16 0xcc13840498466)) (q (w 0x1a1438e86b8809b 0xd8c006804d00b6 0x1a5430f800706b2 0x12602482330086) (w 0x20243e28b730a6d 0x104122804909d2 0xc4135892d0066 0x13408b85f2809b)))))) (q (q (q (q (q (w 0x10402484c10712 0x136018802b0066 0x1c8c02dc6e50f15 0x315c50c40978a86) (w 0x19343908e0f0d66 0x60c38386e510d6 0x17cc40487c5151e 0x1341a180970712)) (q (w 0xac777892d172a 0xcc122804104d6 0x3c02484c109d2 0x3c3c39040498062) (w 0x2b40888e130736 0xf9c46e83430bc6 0x18bc40487c5050a 0x3c0048d750be6))) (q (q (w 0x2974509828d125e 0xac06c404d8092 0x383a04bc0310082 0x1344048a190f8a) (w 0x21ac4ae80970be6 0x136019804914ba 0x13438380330081 0x13b4767831e809b)) (q (w 0x16540b28a19005a 0x2b3c2f985ef0982 0x1c1c3e18927012e 0xcc71380411502) (w 0x13405080490062 0xd0c3c5836306b2 0xf8c1568772812f 0x98464840ad87ce)))) (q (q (q (w 0x23740a781a7085a 0x1c1c44a895d006e 0xc40158e270082 0xde01980a10092) (w 0x55a050c09716c5 0x1b8c07f8cc70c9a 0xcc015878b005a 0x25c01b83250142)) (q (w 0xae0248031009a 0x1e2019c03104d5 0xcc49680310056 0x302c1e9402b848a) (w 0x39417d40318e7e 0xc145ff900b01d2 0x11ac31586668067 0x2a438940378d32))) (q (q (w 0x19b448840498012 0xe6440781a8809b 0x2a0456884a0812f 0x30623f86648143) (w 0x1c9a063cad11a11 0x3f7207cc6391ada 0x27b208bc3310e16 0x154478412d8b32)) (q (w 0x1ff43dd83f11042 0x344427414f95d6 0x3644f640d190c6 0x58617f900a81b3) (w 0x1a6c0608f9f0989 0x165463740c184ae 0x5a62c9858d08a2 0x11443ff8c770b11))))) (q (q (q (q (w 0x4bc0c7899f147a 0x95c60c416982d2 0x40a1819282ff 0x64e0038e368003) (w 0x8ae29486cf1771 0x91620083fd1225 0x2dc212ac00706dd 0x1c55882790dc6)) (q (w 0x1c61042618772 0x3acc1418ecc84c7 0xee4003826304cb 0x1c132426384aa) (w 0x1f1a132c3b904aa 0xddc115827f0dc6 0x9945f181f103ee 0x95413182610722))) (q (q (w 0x702115c0070772 0x3a4c74b857b0cb2 0xee458680070dc6 0x1e2a044c0890456) (w 0x1fec3c541c18db6 0x3f7419280328457 0x176401f82410082 0x5c42ec831f0052)) (q (w 0x235412088e684ab 0xa42ec88a111a6 0x7cc5bb8d408483 0x2f8418282570a46) (w 0x176409780c504c3 0x38dc12082550052 0xe6418e8ba48483 0x1d1c12b8f7b05f2)))) (q (q (q (w 0xc1412082550052 0xd0c71b85d90066 0x1c45b687848483 0x1c0407082eb1f26) (w 0x17643a38cf1067a 0x364c5314263860a 0x1b24131824106ca 0x38dc51a827104c2)) (q (w 0x90612a80290bb2 0x3984104801b06e9 0x5e439e82830d12 0x10043a38f61077a) (w 0x22601480890c3a 0x3f720bcc7431295 0x3d1212ac0410066 0x1a743a64261859a))) (q (q (w 0x11a404f85df0012 0x2bf465a8a1684c7 0x25741488a190dfa 0x1304273815f13da) (w 0x2d1c50884b71a66 0x103c20989cb05de 0x177c00489fb132e 0x91c5098469013e)) (q (w 0x28d459e818284cb 0x57c4ae41839396 0x22dc50c88f91c02 0x91c509818313da) (w 0x3b3c5088263125a 0x103470e84430bbe 0x137425b8009168e 0x265c4fd88b704ca))))))) (q (q (q (q (q (q (w 0x60e4db809f08d2 0x16542da826904a5 0x60c0e4902d12ea 0x24b40048b471c3a) (w 0x99426e84b704c6 0x11a44cb89fb116e 0x60e4db85df013e 0x1e2a0e4c3010f15)) (q (w 0x1b4c3c542478daa 0x99636b878a84c7 0x1e2a134c6e30f15 0x1b0c28a426b8a16) (w 0xa0e286878a84db 0x1e2a142c6cf0f15 0x1e143c5428f860e 0xa6e5ff878a8523))) (q (q (w 0x1e2a14ecc290f15 0x2f7c3c542a198ae 0xad6631878a8563 0x1e2a15dc32b0f15) (w 0x26443c542bf992e 0xb26635878a8587 0x1e2a16acd130f15 0x4e43c542d79b7e)) (q (w 0xb6649b878a8273 0x1e2a16dc8eb0f15 0x39ac3c542dd965a 0xb8e48a878a85c3) (w 0x1e2a174cf7f0f15 0x3efc3c542ed900a 0xbe669c878a85eb 0x1e2a17fcd2b0f15)))) (q (q (q (w 0x31443c543019a4e 0xc1e81f878a860b 0x1e2a184ca5f0f15 0x32343c5430fa016) (w 0xc562d2878a8627 0x1e2a18bc6a70f15 0x9d43c543198d86 0x3fe07f878a84eb)) (q (w 0x1e2a18eca630f15 0x19d43c543238d46 0xca6379878a864f 0x1e2a195c7d70f15) (w 0x20543c5432d903a 0xd163fb878a8683 0x1e2a1a3cbe10f15 0x36043c5429f853e))) (q (q (w 0x9fe13f878a8693 0x1e2a1a7c4650f15 0x1a0c3c5435187e6 0xd7e441878a86ab) (w 0x1e2a1b4c8c30f15 0xc343c5436f9a6e 0x12e025878a861b 0x1e2a09dc13b0f15)) (q (w 0xccc3c543758906 0xbee17d878a8667 0x1e2a175c2eb0f15 0x8dc3c542f785ee) (w 0xdde6b2878a846f 0x1e2a0b2c1650f15 0x70c3c540e781ce 0x76e0ed878a8387))))) (q (q (q (q (w 0x1e2a0abc1570f15 0x5c3c540f181e2 0x84e109878a802f 0x1e2a05ac0b50f15) (w 0x25c3c5417d82fa 0x46608c878a812f 0x1e2a104c2090f15 0x1f43c5416182c2)) (q (w 0x5de0bb878a80fb 0x1e2a1bccd610f15 0xcc3c54137826e 0x906120878a8067) (w 0x1e2a044c0890f15 0xb2c009425584aa 0x1bc3ec437d85a2 0xdfe192830480df))) (q (q (w 0xe164fa902f117d 0x98a1c7c1f30811 0x19b40d7439b8a02 0x92c02e43a5855a) (w 0x368415c8b2480bb 0xeb60e28856874f 0xbfc1348ce31595 0x19bc04142ff8cee)) (q (w 0x2c044018b691962 0x91425a40839002 0x6a45e2897e8767 0x249c38389c8876b) (w 0x7d60fc81f503f6 0x44a0fcc5951885 0xb720fdc00f0032 0x28d41928309066a)))) (q (q (q (w 0x27c26e84b6876f 0xf0e0a18b4a8773 0xf2e431885900a6 0x25bc4a583c3148d) (w 0x1c9c14280568787 0xac51a40578e46 0xbf2142c0e50226 0x394142810d00be)) (q (w 0xbf63c38a34850b 0xc940c0817b1b81 0x4c3198161065e 0x74410e86430282) (w 0x7d4207800716de 0xce4192830e8283 0x32c035855b02c3 0x12dc09187230282))) (q (q (w 0x1444295852d1b92 0x6c054874701ca 0x1ae14285db10e2 0x11ac03981610555) (w 0x176c00d80a900d6 0x39414288710e8e 0xcdc3928a3480d7 0x20a415587b11bde)) (q (w 0x14ac2078dc90d3a 0x1cc072806b0a22 0x196a036c28500da 0x277c4aa88b10486) (w 0x2b9459c857312de 0x31605980c50efe 0xe641e5811f0785 0x24b40628187036e)))))) (q (q (q (q (q (w 0x11ac033807100da 0x1c28080fb08a2 0x14b473b8ec110e2 0xa14035827d0a22) (w 0x1e1c543406781ca 0xec2036c09f0c7e 0xc6c10d823d029a 0xadc38286250896)) (q (w 0x257c0368859023e 0x25544ac88ed1296 0x1b61ad892d0082 0x112c383800112dd) (w 0x6496808d0486 0x383c1cc81191441 0x24b40008977023e 0x14dc51e87bd06b6))) (q (q (w 0x104003833100a6 0x1c036835b125a 0x620781b702da 0x12fc03083990089) (w 0x1c0db80010d32 0x61ad892d0082 0x1164ba8b4f1251 0x12fc04f80538e0e)) (q (w 0x1861ad892d0d32 0x4ec4f28385150d 0x1bf428083ff00fa 0x24b2036c1f50082) (w 0x9c2029c35b00a6 0x1dfc59c806100da 0x10403380010166 0x14b4295806b04fa)))) (q (q (q (w 0x372473b851104da 0xa14438800701f6 0xee2000c0e51d82 0x177c029406183ea) (w 0x15a029c46900c2 0x28d42b2836506b6 0x3ec1358053036a 0x104438800707fe)) (q (w 0x42ef846904fa 0x1dba000c1f5050a 0x28644ba895d078e 0xd9418481f50582) (w 0x1ef42a08543146a 0x1e0451e87070fda 0x12b405484b30322 0x1c2808087013e))) (q (q (w 0x15a029c0410836 0x2d1c70e8a3506ca 0xffc029843f0d3a 0x14e0fa857d08d2) (w 0x24b438381830089 0x163c097830b02a2 0x177c003849d00a6 0x177c13e804108d2)) (q (w 0xd40898ec101f6 0xf92022c00101ca 0x103c5a34053925e 0x39401a80450a22) (w 0x7ac28e40458002 0x1f4202bc1ef03da 0x1141ff805706ca 0x39400080350226))))) (q (q (q (q (w 0xed40d4894a8003 0x1160008e36806b 0x15e496870704a5 0xfec01a80411746) (w 0x39dc5e185b5003a 0x18240d581990b2a 0x178c07283ff093a 0x7d40228e37000e)) (q (w 0x11a435486ca80c3 0x12da033c1f5000e 0x372420b80670332 0x44407283ff00c2) (w 0x102030c0451c6e 0x19e02285e304fa 0xbf202ec05d04bd 0x1394293806b8a56))) (q (q (w 0xffc03084df1246 0x174173406183ea 0x10fa02ec69d0bc6 0x7d41ff851108d2) (w 0x104c27f882880db 0xc2c02e806d081e 0x2c46f882f304fa 0x178c07283ff0d3a)) (q (w 0x176022811100c2 0x25d2036c2010089 0x52c038c707005a 0x56469984e303aa) (w 0x1aa046c1f50bc6 0x2346eb8511081e 0x9f403686990956 0x1c03085e301ca)))) (q (q (q (w 0x24b403380450216 0x39402f406b80ba 0x1b603380450222 0x2bfc2a0406b80d6) (w 0x14ac3c3408d8be6 0x3946eb8511081e 0x105c1db80708163 0x28d40588469096e)) (q (w 0x24b4033800700c2 0xd742f1827d014e 0x1b402e804500d6 0x11671b80450466) (w 0x2bf202ec1f50831 0x7d4491406183ea 0x1ae0fa8bcc80cf 0x32009c1f50025))) (q (q (w 0x7d46b5400d83ea 0x1c60fa85be80db 0x31a2053c1f51a01 0x7d469940b383ea) (w 0x32e0fa843e818b 0x2e82072c1f510a5 0x7d475e411983ea 0x48e0fa8b94823f)) (q (w 0x3d8a09dc1f5178d 0x7d4171414183ea 0x5860fa8f808297 0x2852098c1f50261) (w 0x7d40e7416d83ea 0x61e0fa82048303 0x11620ccc1f51785 0x7d41d541a983ea)))))))) (q (q (q (q (q (q (w 0x73e0fa829e836f 0x2d520e8c1f507a1 0x7d41f441eb83ea 0x8060fa890083df) (w 0x55a102c1f50f4d 0x7d40da415783ea 0x3560fa80d4836b 0x82200bc1f5002d)) (q (w 0x7d41be420983ea 0x7d60fa82fe8437 0x2fa119c3a907c5 0x8f60fb835902c2) (w 0x41c4bb80071289 0x135c4048a770046 0x26642c789cd0b2a 0xdda011c9fd121e))) (q (q (w 0x1c1c4ca410784d6 0x19ec6d54253930a 0x9b63ed83dc84bf 0x5b213ec39f2071) (w 0x1020b6c23d02ce 0x59c00642858e0e 0x5ee0bd807e82cf 0x96c128816103c1)) (q (w 0x7862f789f682c3 0x3e212dc747162d 0x18e43a385ff0166 0x38dc10582028167) (w 0xb2207cc3730036 0x9a42af8203864a 0xcc71b429f81e2 0x23fc0f742b784e2)))) (q (q (q (w 0x7cc3a3820b0676 0xc9415b41ef83e2 0xa7e07c829f056f 0x3ba43ac829304e1) (w 0xa7c07c83730e8e 0x9b40bb42c18036 0x7cc12289130766 0x782164c27103e2)) (q (w 0x1ffc2a186dd0e66 0xa4469e866d1602 0x96c58c877f147a 0xe641ed8b6b019e) (w 0xfbc0ce8fdd0372 0x7c40f982c9000e 0x21c14f8373063e 0x40c25880a9015e))) (q (q (w 0x3e42f282c1095e 0x138471b40cf8036 0x6c0678269069e 0x5dc1368390819f) (w 0x30405780a91d62 0x9c4122875904ae 0xb3c11883450e42 0x179414f80cf05a6)) (q (w 0x7c40f9801b01f2 0x6ec12040af86e6 0x2be05785dd038e 0x3062ee8029056d) (w 0x33e002814d0909 0x3e618f85dd0052 0x3ec1cc82b91581 0x299417589cf0136))))) (q (q (q (q (w 0x23fc0b380b3125a 0x261c469896d02fa 0x3e402089ad1fba 0x177406081f103e6) (w 0xd22059c1930bb6 0x3e619280c185ae 0xd8c71b410381e2 0x7c1d38e2682ef)) (q (w 0x18bc152892d1c6e 0xe640bb82930822 0x2f94183866d0cb2 0x3040c987470a5e) (w 0x3bcc081806d068a 0x9a41a780af0166 0x5dc149406d81e2 0x3c403685670892))) (q (q (w 0xfc036c0b3015e 0xc5408e832481e3 0x9c2081c03311fe 0x5de71b806d11fe) (w 0x8e42bc8af50c15 0x9c41c983030732 0x81c07086dd003e 0x7ec1008721125a)) (q (w 0x7fc11682270416 0xac0bb833b14ca 0xc7c0f887470bca 0xd8c2a1806d0326) (w 0x2cc7798e3701e2 0xafc08140e1815e 0x5de0cd8a648207 0x27b20cec02d003d)))) (q (q (q (w 0x1c1c71380511e82 0x7bc15682d10192 0x1d1c042819d125a 0x3ac42f1854303e2) (w 0xd8c081804102ee 0x3c40578ef301c2 0x2cc0c9806d1c6e 0x81c0cd80ee810b)) (q (w 0x16c2b38407010a 0x2cc07087470e42 0x1b471b8363015e 0xd8c070808b03e2) (w 0x244471340859c6e 0x33401a816f124a 0x19b4248849500de 0x37c2f181a11c26))) (q (q (w 0x6741388de31546 0x24b400f833f0e8e 0x138402e804106d6 0x1041ea80f706d6) (w 0xcec05f828f1d62 0xa4431e82350462 0x7cc1b187690e4e 0x64c05980af03e2)) (q (w 0x2145f9805b00da 0x28dc036ce37003f 0x2c0d380b680df 0x2e08781470022) (w 0x49a042c1bf10dd 0x82419284490276 0x12c14983091562 0x22e3a3826902ca)))))) (q (w 0x1792057c23d02cd 0xefc0e740b7834a 0x127a064c32b0776 0x26dc4ae8ec3016e) (w 0x14406785e30206 0x179c2cc856906ca 0x1ffc3f98707000e 0x16f)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,950373333110866071),(1,297137347494770285183347638311),(2,1135026963468705851),(3,1581239),(5,67102983871424687523471507),(6,98967590600839),(9,98967590600843),(11,76472675635411010251489448),(13,123160269013145),(14,122058341539918),(15,1121518917392982185),(16,9187564020133751349421),(17,2609489395361622513586932338166469900305047566),(19,510074821463145434582719356975),(20,16980386015),(21,136903090692231),(22,76171182126842489181052975),(23,708174246064032567532456902743),(24,76473561092630749182853276),(25,124259445203127),(26,1135012671697158205),(27,8707921670763091452043),(28,75263934301259756441444399),(29,842274297670385832),(30,3894613878898029168628872134385695),(31,2064508),(32,1523798),(33,16175030479),(34,14161666199),(35,62870636635067122243977356),(36,932347939418136715),(37,134155587018973),(38,8744265641681048010800),(39,2914797255920890142742),(40,1917034),(41,11806997166751857778748),(42,2535581007247792759327058047754287),(43,2810196102148519947566618753884560569018097724),(44,7158160953350030549130),(45,16712114389),(46,116561924391106),(47,80273610948695),(48,1139532216458084546),(51,1013426478418354370),(53,1121520016837673154),(54,136904164720809),(55,122610177720489),(56,995415927595483293),(59,87421711335440),(60,1835104),(61,72846562340426266547970221),(62,139104932823256),(63,103366643867818),(65,7160307139843803676287237167374396),(66,1080987616164053008),(68,5132066197616287559342931588841640),(69,9335174020212815495341),(70,29319698144469983294963734),(73,5111761502371808764470017131929770),(75,9297983257652658446397),(80,34155733468823776118898735),(81,4543809454630313301892351223070870),(83,1121515617918664857),(86,96722773211589328304087096),(87,1121499123834781831),(88,1121528263242047639),(89,1121520017240441001),(90,102816619536525),(91,480520577825131749912299550113597066272855),(92,130304208887976),(93,47688082829932397457944366957449158682),(95,102816686727334),(96,1139547610090782937),(97,986402128519151755),(98,8191340771957957787802),(99,1589839392301080632),(100,65893615347971636235313286),(101,71939166873330907239104654),(104,539789010548616072404778049552),(105,86448526675474818955157523),(106,8670956116774357254286),(107,297137347494716231541116469282),(108,1008889886260535383),(109,52174511276858908223245567086349860904),(110,828762948696866863),(113,1179664),(114,98968060395688),(115,139104932290707),(118,7600923328665922953231),(121,67707483715243749881798795),(122,1049441529864052905),(124,1139547610627653849),(126,1085463729074856075),(127,76473745587110676094328984),(131,136904366055637),(138,1080987066072694873),(139,55),(140,76472749431397803013767362),(141,792368066622559034004939685913),(142,1058448728715944075),(143,72846082666534655126831298),(144,14966972446),(145,1085484072456282306),(148,76473561169208987493032109),(149,111527207249060129654824974),(150,1008875042853593179),(152,6899906536868456636566),(153,3579082731498989117471),(155,76473745587108477608059036),(156,1139547610090528951),(160,842273747646120104),(162,14955417426364607916704153666395979791),(165,9335052420824255643787),(166,7084261361771176714298),(167,41875550224943698609341980537870835759),(171,9335174021863827734696),(176,581890458266291085233161035922),(178,139104932823213),(180,549711573879402147110159900686),(181,1058442131310518411),(182,9187320822454533054599),(183,1080969473349263407),(184,1277980),(185,16175194158),(186,37783211921946417352228890),(188,5111761502069282085085691826634816),(189,842273747042017435),(190,1058448729051619497),(191,1103511113872875695),(192,1004401684494221471),(193,66194444661150313567862810),(195,1085466478256726161),(201,193),(202,16040960227),(203,544759813427459538689281114246),(204,1013431426891710658),(209,824242854582894622),(212,1085484072456175761),(215,4612172457769041354800),(216,8781708649256550039720),(218,8191340770858311590027),(219,8781460923237484789902),(222,7158160958848662446218),(224,15168323762),(225,9335174028461904314541),(228,12550840499),(230,8855274878243026100282),(231,119858848432296),(232,8781492451183856705675),(237,16711958709),(238,123616354661143794283773986),(239,873790146729820294),(241,873796743799586950),(242,124804368777350),(243,103916131229862),(244,14905419600110310195234),(245,98967926169768),(246,873793445264703622),(250,9335174030111171895490),(252,1585388572453380175),(254,1010265462141132823407404638274),(257,134156123848916),(258,1139547607003398312),(259,5111783787106347393113879137878188),(260,9335174019113975038136),(262,72846008753437777298055337),(265,842274297670385814),(266,8781469930986696687784),(267,76473745623139473113292952),(268,16175055023),(269,810745251450986635),(270,1085468127255666827),(273,1121530462734835865),(274,299615645461887276137289482254),(276,1058470171944280203),(277,139104932741298),(281,1012731670813146649329471389730),(283,102816619290759),(287,911198831170220991801190776880),(288,1013432524591055004),(291,16376414386),(295,702645111263797276),(297,67),(298,15168389206),(302,1134990677303369817),(303,8892402629445491744941),(304,1085496714558021798),(305,16376414418),(306,16376283314),(308,16980582645),(309,14698586323),(311,747786512751789650465547075598),(312,138553096355998),(314,5111761503278835166071265644929178),(315,12322933991431280402446),(318,11584848044704326213661),(319,139104932872402),(321,14698569875),(322,1523815),(324,34156139337732942140547119),(327,12282388627),(328,1121515066820493479),(329,139104932921528),(330,5132053810958133362695615984181295),(333,124258908332215),(334,1058448729051447435),(336,139104932954332),(344,102816619479190),(346,136903292018869),(349,1139542662825386197),(350,8228076619823022727303),(351,101167351980179),(353,15168413909),(355,990912328102273183),(362,136903694672053),(363,15168381141),(364,136904365793461),(365,68312389324404028293038134),(366,139104932872370),(367,75264524673627466696597649),(368,9298276030114566709431),(372,102816686727303),(373,846779546565009542),(374,134155586724023),(375,1058467972115447947),(378,134154512982199),(379,131404190376083),(380,136903292051637),(381,102816619380886),(384,1058449279075934381),(385,842274297670353043),(386,136904365760693),(387,139104932823228),(388,139104932790456),(389,999912928475046027),(390,132507191697589),(392,9298239962829606887517),(393,126037084298715869127082010),(395,9335174027361587519666),(396,115),(398,842273747310395526),(399,1785946),(400,9298212957725321977899),(401,124259512279187),(402,1917155),(403,15167873171),(404,8634076146574324048078),(406,1139547610694394013),(409,6899906536317224304774),(416,1139539910891856045),(418,1139547611029971113),(419,102816619511962),(420,1139547610090782932),(423,1999043),(424,1139547611097473245),(425,12886425664),(426,9335174030110165205192),(431,124259780747445),(435,106394327545113236149641304),(436,6899911046515867869335),(437,1597527),(438,16644292638),(439,103366643867802),(440,1085496717511073962),(442,126037084298715317290639386),(444,1058466321506164875),(447,136904902631605),(451,9150670558927856730280),(452,15033172055),(453,8080610766818475344011),(454,34155733468823774910734358),(455,1139547611030020277),(461,16376414291),(465,10201260056),(466,8744553896798023327803),(467,4169450606597081890863),(468,123617277192009961460531234),(470,1013409981984587792),(478,1139535512979595432),(482,262473513392659557448776220682),(484,16712114357),(508,16040878255),(527,616566986126356214876518875309),(532,2398346971400487780369),(542,824254950418882710),(546,34156139337725794375401519),(560,986391134678147211),(568,9187577545776241746090),(576,1134992874514653270),(591,981870487519322139),(592,1585329197751664719),(603,936862535504150670),(617,842259452384034902),(618,10552375366564443258982),(624,75263860392666485421891753),(630,1585335794821455960),(634,11584825526706659303450),(635,1080943082251624495),(644,1139547611030290645),(657,76169411027718040785748122),(660,14832787611),(667,9664389136),(679,136354475475033),(681,123314123386405014953541657),(682,10552249264671740616726),(696,1932106369059192911),(739,7600896314764337471503),(757,12987070831177098764368),(773,2398346971951317467174),(774,96723363809133160428929071),(778,8043645193034236928064),(779,31738103154494604124217358),(781,34155954789203220348674062),(790,2398342468350616248334),(793,12282405043),(794,1621361843598065703),(797,1085463728873414795),(800,131957033337000),(804,116010826260627),(806,9187577550176569983128),(814,9298023790046486437952),(824,1022420482056929455),(839,129361814882671981649944602),(854,264938815665515144167096033306),(867,5132053817007227000730447018033308),(869,614076899472173896322188918918),(888,37783101309046415268732945),(935,104881067035475740862144538),(936,37782879876059936313434141),(938,15089887040847405711394),(941,3514655),(942,3547451),(943,1860030631871299598),(944,37781846741287222345285649),(947,72846451619420630209118346),(952,3547417),(956,3579060207453001211918),(964,1491031),(969,106397794988025603334725646),(970,8855419053355559501905),(971,1139544861982433421),(976,3481903),(978,824256600021844111),(980,119861331779739),(983,3383611),(994,3547457),(997,14942313105852063088706),(999,80273610948710),(1000,7158165463545855164550),(1002,37783101309053562094321711),(1005,1022419930287661190),(1008,195),(1013,7158178969948368552070),(1016,3579078226246335963158),(1017,3383643),(1018,747788326878469900157426458666),(1029,1116972981198831736),(1032,4612122917624860860447),(1033,1292595219824869423),(1037,75264524678138214894756056),(1040,1053922586415644778),(1042,8191340764260302307484),(1044,8191291231262410662027),(1050,1288072926217814033),(1051,136355885326525),(1053,34155069282443883503075345),(1055,37783211994004011390222362),(1061,1085463729074946190),(1066,1771099123350428106766),(1070,1441187618846343197),(1080,86871620378763),(1085,1121496924475957398),(1086,8265145761001031032979),(1101,8744265654877335257167),(1117,123314123386405015691821122),(1120,549711876443407409131537268882),(1150,98967590600790),(1151,12550856883),(1154,1008886590141939808),(1155,8633918497494601515146),(1158,1139539910891774106),(1160,4169450593402942357552),(1167,8265006121920630620221),(1170,1080987069696835665),(1171,98967590600806),(1172,58034269161203918065491990),(1173,10551929466763308425241),(1174,1425454),(1175,1080959577744744497),(1180,8781474434036165386382),(1233,2914918868503522131982),(1256,2914878330610391531537),(1279,846779546028318867),(1293,7158165463548002771082),(1305,8781650092016033931406),(1306,248),(1307,2031798),(1310,3383583),(1321,3383599),(1331,3579064711049407315990),(1334,130857723322563),(1338,139104932954300),(1339,3547423),(1342,828762948495417479),(1344,1441214007528063023),(1351,12482961466),(1353,16644571200),(1354,121),(1362,109962371203209),(1364,1062978716488294539),(1365,1085496714558021771),(1368,139104596893867),(1370,76473229064756467697295516),(1376,2398346971950243561486),(1380,4612172460518827057181),(1382,80273610948694),(1383,3514721),(1391,3579082729848245289008),(1394,3416379),(1397,1134987379708313724),(1401,122060556427459),(1405,8781442908839042203787),(1408,3416445),(1409,1121496924475826326),(1412,454634856505781752285016908601761049657410),(1432,2398346971951317434382),(1434,3383631),(1437,626472924403017505269532344504),(1443,13423403142),(1447,837755299443515453),(1455,837756402579324955),(1460,3481969),(1461,1135030266030686301),(1462,1071985917487980717),(1465,1441187618644942865),(1467,102816753819802),(1469,9335151511563212128460),(1471,2398346971951317467150),(1487,1139544862318485724),(1489,12885614656),(1490,1071960626908471438),(1498,122060489121946),(1517,824256600021844102),(1524,9039899997201130422428),(1525,16617114724944771795730637837180223498),(1534,1288077324264357913),(1540,26296350451642499535708185),(1543,1441220604597829661),(1544,100616656593031),(1545,986391685037965471),(1553,8781650092566124912779),(1559,1022417731398590602),(1565,4612122915974116999197),(1567,8855491099955487432747),(1569,1585329197751697487),(1581,15772401871),(1590,16175161566),(1593,29319698112943135964520465),(1594,1121530461929537689),(1604,1053937981860438159),(1618,2398346976348290105366),(1625,15772426447),(1632,1085498367919333552),(1638,4612208489316651565116),(1642,1121498024323154006),(1647,1585335794821431325),(1668,1441220604597854264),(1669,1441220604597854256),(1670,1139547610493149365),(1678,1121523865061089449),(1681,37782510941183410327478320),(1688,1067475172176052429),(1690,1585320400987488281),(1693,1139544862318100653),(1709,123616834470152191827386402),(1715,16175055055),(1744,1441214007528095791),(1745,1058448728716075162),(1747,37782510941179012280967216),(1751,37783101309046965024546833),(1752,123615100291544634567647238),(1753,14020966716625669070901),(1756,1441187618846318617),(1764,119861331779730),(1798,8744666513181148037259),(1799,11806479192865622056977),(1807,9187564047075276095689),(1809,1572928),(1811,1966192),(1812,711647911263723535),(1813,927828394320977935),(1816,13577312602188029493265),(1819,182),(1825,13825138766),(1834,986391134678106271),(1844,824256600088977543),(1848,102816283992218),(1851,121510666330258),(1859,70730351788228314701971594),(1864,16175194339),(1866,13319008618069786681350),(1868,1139513522210095274),(1880,16443531443),(1888,1294366),(1889,12765628834750780792858),(1900,134704335896755),(1906,15772401839),(1907,1523770),(1913,123159866613912),(1915,4612208486566060294173),(1925,981899631557959818),(1931,37783101309056312685486140),(1936,9187577558970179969174),(1939,15973703839),(1941,58639691477383589835980938),(1968,124806650757288),(2006,1121521114201645228),(2012,1288072927291629590),(2030,1491030),(2061,18136064199188363872485390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576109 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x39c41cc812f0625 0x272a067c8ff0602 0x12c442540d981b2 0x9343a3807b04be) (w 0x17402d826481bf 0x77c1c38cc1051e 0x37c23185810422 0x2aac12f8261059a)) (q (w 0x1d1c33d8a6d03e2 0x3863f3879281bf 0x3be1b180f51a39 0x2b32078c25317d5) (w 0x1c2402082db0646 0x50474c40f58e0e 0xa345ed40f7801a 0xf8c11080da8207))) (q (q (w 0x36e3e2875d07ca 0x17ba093c3651e41 0xd9a09dc9f1022a 0x1d220a0c9f1022a) (w 0x94c3e5414785ee 0x5de1298b0882cf 0x1520cdc2531b61 0x94c0a2405584a6)) (q (w 0x6761298552828b 0x7f20d0c2531175 0x94c05d41b984a6 0x5ee0bd83468177) (w 0x1020f0c37b0081 0x177412041ef89a6 0x4de003813683f7 0x1b2a0fec0291675)))) (q (q (q (w 0x140f04201800e 0x1ee34b807a800b 0x56406180450b25 0x2842061c4690bbe) (w 0xbbc27b8b4f0d5a 0x25744ba88b70306 0x5440978007093a 0x177c185892d00d2)) (q (w 0x127400e80410e0e 0x12ea0c1c5df02b3 0x1a40c186950246 0x9ac23480150bbe) (w 0xe7c21485368247 0x1040b88a8f026a 0x60e0208ba31d82 0x741a941e1925a))) (q (q (w 0x8c600385df093a 0x35434e802d1259 0x8c402180150196 0x74234858f0b82) (w 0xb211ac5df093a 0xb6496849d003a 0xb434c82750f49 0x42e082350152)) (q (w 0x163c2c982310086 0xb606185df08d2 0x2ac4706879700e9 0x2f6c76c86330d8e) (w 0x2406580d50d3a 0x127400e8007002a 0x11a42ef85930002 0x175c07980430186))))) (q (q (q (q (w 0x164c135840d005a 0x30c2ef84690b1e 0x8c4f74001800e 0x294c3ea826f10da) (w 0x2dfc3de8c3f0642 0x21c04f892f00a6 0x177c234858f0b2a 0x2d1c25b4023925a)) (q (w 0xd424a80370046 0x3140da805d1052 0x5400480010296 0x8c4021849d003a) (w 0x11a42c7859304d6 0x600380c30bbe 0x1654065869d00ad 0x19c24e801d0082))) (q (q (w 0x540cc859304d6 0x16d411885b7012e 0x177c234858f0002 0x27c05481e08047) (w 0x163c00085b70046 0x127400e800708d2 0x562000c0c30bbe 0x177c2348a330d2a)) (q (w 0x257a011c00100d2 0x252c4b089670faa 0x25fc6d08a26805b 0x1ebc3de88410e5e) (w 0x1b74178802d0702 0x1a5449682630382 0xdc611838b064a 0x18c0978d31091e)))) (q (q (q (w 0x30c00888c10b2a 0x11a40118119006a 0x7400380150246 0x40a885df093a) (w 0xb0c1778324805b 0x8c034802d00ba 0x48c00881511182 0x30c24e801d0002)) (q (w 0x1552000c0150bbe 0x462f8880914ee 0x3722000c0011c6d 0xb5415a83590c92) (w 0x4ac30b86aa8047 0xba4175833c805b 0xc94019403791fe 0x14e0dd81fa8087))) (q (q (w 0x1764014c02904e1 0x2bc51a40578bba 0x10c0fd817b04a2 0x10e02b85d9000e) (w 0x6c2031c6dd0735 0x13240b440679ec2 0x1d614287ce80d3 0x25e57985c11049)) (q (w 0x128418d843b01ad 0x1ef43ff83e507ce 0x9e41408394813f 0x2b0413987308153) (w 0x1ef46d983a903d2 0x6443bf8b01147a 0xaac11781ea8187 0xa8c49640c58552)))))) (q (q (q (q (q (w 0x35638380d88197 0x2e403f40d79116 0x14a417c40b986b2 0x1cf405c808916ee) (w 0xc92044c04b077a 0x3ec34740b98386 0x466124892c81e7 0x10448681ef1569)) (q (w 0x5740af81ec8247 0x222095c8ff1ce2 0x5940a5c30904d2 0x10407782d511fa) (w 0x1dfc08d41519fba 0x93c1d783750f7e 0x1794469802b0192 0x4bc003896d130e))) (q (q (w 0x3bc16a88fd1ce2 0x9740208fdd11fe 0x270c2a1854f02a2 0x303a08dc0d70a96) (w 0xc941a180cf0f7e 0x67c0a4833d049e 0x270c01985990236 0x23f4738800712da)) (q (w 0x3f7447f80ef05aa 0x152c0a8825d0082 0x46e2a1854f01ae 0x12041a186dd1ded) (w 0x54c17482f5049e 0x97408d812b0b06 0x25b447e8e7102a2 0x1c16a88ff01de)))) (q (q (q (w 0x152c7ee8041130e 0x35e06b854f0a86 0x35606b80d51389 0x329206bc14b00f9) (w 0x4bc0a98343123e 0x4ac4b88e7105d2 0x235c4c7800711fe 0x11c2077c03f0bc2)) (q (w 0x7ea08dc25702fe 0x1c0a5c0430192 0x17647ee8041130e 0x15e02b80d482a3) (w 0x7ec0e787db1ce1 0x10c16a88ff0066 0x10e2ec80b3000e 0x1764059878902a1))) (q (q (w 0x150c51a80570086 0xe741f2404381aa 0x2ce06384ec80af 0x1ffc6dc87550371) (w 0x28f415782b30f7a 0x40404d892b1582 0x30ec45740c78742 0x7bc0acc34301ab)) (q (w 0x271447f8e71067a 0x28d402185db0056 0x5764ea80411fba 0x1fc401580c9115d) (w 0x7c0a889c50bca 0x62451a80431386 0x5a64c380411fba 0x4a417d80af0225))))) (q (q (q (q (w 0x8ac18b85830506 0x10447f8a3504d2 0x13c49641299fba 0x44c181823906d2) (w 0x2bc05f833d03fe 0x23fc0c48a3519aa 0x177c4d68fdd0082 0x54c0ac404f82d2)) (q (w 0x13c0958e7105d2 0x17644e28129007e 0x261c0c4804302d2 0x13e7ee804111fe) (w 0xac0ae81230649 0x5440c480330bca 0x3ec19e8cd510f6 0x28d402088ff009e))) (q (q (w 0x35401f41239fba 0x2714091812902a6 0x21ec19e81510686 0x23fc02780fb05f6) (w 0x10c7ee804112da 0x28d2027c189146a 0x2a0449640d58046 0x21c69d82a7005e)) (q (w 0xf9c0c88399055a 0x1d1c3e28a7707c6 0x27b2017cab10312 0xd0c01788090bde) (w 0x9a40b285950c9a 0x73c1388a350086 0x4040c48e2301aa 0x28d400f804f0e0e)))) (q (q (q (w 0x3722014c1890052 0xbe06b822b01ce 0x2dac0a685ef13ad 0x28f43ff802f007e) (w 0x324738812f17fa 0x179406a802b039e 0x7c02781890086 0x100447f837b146a)) (q (w 0x10040a580290066 0x28d400f80290066 0x15d42248016803f 0xb5415a8d0d1de6) (w 0x5e2ec8a35040a 0x18bc150889b1c4d 0x26dc149864d03ea 0x10c1b1821713da))) (q (q (w 0x9a41a785d90bbe 0x2e40254029946a 0xa400b81650aee 0x5e51a874704d2) (w 0x1c84135844900b9 0xf2415a83591de6 0x28d4493899705aa 0x20ec29b40298bb2)) (q (w 0x8342708e2705a2 0x242c1d080c7125a 0x25744db899713f2 0x28d4021836313da) (w 0x512017c7070202 0x644069895111da 0x1f1453b87711a12 0x40469a8a671012))))))) (q (q (q (q (q (q (w 0x92c31d40b99876 0x176415e87cf03a6 0x41c20f40c9859a 0x3241a180b90982) (w 0x37c16683250646 0x265c2b481890e8e 0x2574063892d146a 0x27e42ef89b71216)) (q (w 0x10c2ec89ed009e 0xd2c04183c48193 0x36c09f8343069a 0x13244048a670172) (w 0x31c0648e270942 0x26dc4fc890b0742 0xa413389ed12ba 0x40451a8043005e))) (q (q (w 0x388c2ef85690e16 0x1c1c00b803f0bb2 0xbe00f8319009e 0x24b4103838d1c4d) (w 0x2fc1058227045a 0xd8c4f689b7132e 0x28d402187470052 0x1c1c00b85d90bbe)) (q (w 0x1ffc66f81708053 0x4bc0a98bfd147a 0x23fc01480ef1ce2 0x176400b803f005e) (w 0x1c1c0808043003e 0x46a00bce37009e 0xb641928da30f52 0x1cba00fc1c905f2)))) (q (q (q (w 0x3b02014c56d00c6 0x21744ae402f802e 0x1c1c3e281711c46 0xc940208809065a) (w 0x12c04485ef0686 0x9a40b285950c9a 0x3c2a025ca350086 0x1af414586670102)) (q (w 0xab443580210472 0x348c707834301b6 0x27e44ae80b30742 0x1f1406780410e0e) (w 0x166427688091002 0xcc40218747007e 0x1ec496867b04ce 0x28d40368023039e))) (q (q (w 0x1fcc58080288043 0x1ffc40084550742 0x166427689b712ba 0xc94028803f0e0e) (w 0xa619282550066 0x3caa010c0430042 0xafc336892d1552 0xd0c3988da1055a)) (q (w 0x257405983a11a46 0x33c020836b0e0e 0x20243e285991c4e 0xfc27688011602) (w 0x73c02180290086 0x8451a806d0046 0x73c0258e23063e 0xc6451a806d0046))))) (q (q (q (q (w 0x177403c802f0bba 0x17847604021805e 0x38dc00b80210053 0x5e0c980170242) (w 0x5e00b83a31115 0x865b684b11749 0xbe0ec81d70531 0x9c2021c1c7002d)) (q (w 0x104099859502ca 0x3b9c011806d039e 0xc7c0208389146a 0x38da025cec11c6e) (w 0x38da011ca350046 0x8c0c0808b06ca 0x12c00b8269069e 0x17a027ca3500da))) (q (q (w 0x5c1b28a7d057e 0x3f471b805f8082 0x12c03680230302 0x18e51a80170036) (w 0xc7c01f80b70be1 0x24c15382cb124a 0x3c84052824b1d62 0xd94085805f1606)) (q (w 0x10400b801b0e8e 0x28d403680230302 0x2dac02585e300c6 0x5c0d28e37009e) (w 0x8e02083890096 0x1140b181310091 0x5fc6d1826501d2 0x7dc1af81c9064a)))) (q (q (q (w 0xc92022c01703e6 0x1d1c019807f0042 0x27fc0b140218492 0x12410a80a90502) (w 0x1d1c0e782490042 0x5f41924045808a 0x5540f240498066 0xcc47f8e69068e)) (q (w 0x1142f2404b802e 0x11601180170036 0x1140e8804b1c6d 0x1b400f81cf0492) (w 0x5c00d8747146a 0xeec338401f8046 0x38da022c35f0392 0x7c02281cf0042))) (q (q (w 0x179400b801b0046 0x84024806e8043 0x69400b801b0046 0x70200fc017003e) (w 0x3d8407280670b02 0x1ffc07040218e8e 0x20d40478a3d14ee 0x390c011c5370996)) (q (w 0x11600f80410bbe 0x96439083710c81 0x6f41e48565014e 0x7c00d81f305aa) (w 0x286a024c01706ca 0x29f40b581ed051e 0xb44270404b802e 0x6c024804b0042)))))) (q (q (q (q (q (w 0x12e00b8365003e 0x77c0938eb10451 0xcfc010828f01be 0x7c3f0843d1606) (w 0x5c00d836514fa 0xa402283888043 0x124025802101f6 0x7c3f08a350082)) (q (w 0x2bec0db40219c6e 0x1d1c04e821b1272 0x14fc2658c728053 0xa4011886b0a76) (w 0x10438389b70f9e 0xc9419183050bbe 0xd9453e801f0042 0x3b0400b801b146a))) (q (q (w 0x1041c4801f0bc2 0x160c1a340219c6e 0x8e0f283330536 0x8c084887d05f5) (w 0x6c47f84611cd2 0x38dc00f85df002e 0xabc06d401b8042 0x6c0298016803f)) (q (w 0x5c021801a802f 0x1aaa00dc219002f 0x17c2010c4c9013e 0x6e2011c4c30b4e) (w 0xd2c3aa8029833a 0x208c01040438046 0x6e2010c7bd00ae 0x59c06140458342)))) (q (q (q (w 0x14ec2a285e90342 0x12e00b8d668093 0x27b444a81c510d5 0x14e00b8068809f) (w 0x1d2202bc0bb031d 0x7344a8405f802e 0x1f45cf80f880c7 0x10454781330b2a)) (q (w 0x624138406784d2 0x5c636406780ce 0xc7c0338a3480d3 0x1b600b8ee480cf) (w 0x24b2037cacf01e5 0xae4016407980da 0x25844a881890b8e 0x25740318079005b))) (q (q (w 0x1ee408803e80c7 0x24b42a182951c4d 0x1ec134806d00fa 0x10472181330b2a) (w 0x18e0338a3500c6 0x1ec033c0c100f9 0x3b9c02081330b2a 0xc7c51a8063064a)) (q (w 0x1ee14289ec80c7 0x19dc150406380c6 0x22dc5af80568103 0x15e0c489f91216) (w 0x20e02b85ab116d 0x1164fc80451431 0x15e2ca85c100ad 0x2d3c5af806f0021))))) (q (q (q (q (w 0x13242ca85c11886 0x9fc03683248023 0x3bcc1a2804680df 0x2dec0ab84990922) (w 0x4439d832500fa 0x6c134838f00da 0x1b74097883e8023 0x704131858d05e2)) (q (w 0x6840464047802e 0x4f40c5819b01e2 0x13d2044c0950132 0x6843bf8d5b15ca) (w 0x22e533818d194a 0x3ec29d85710d1d 0x11c28080890116 0x24442ca85a30b4e))) (q (q (w 0xc94508866f1e2e 0x4401f83a100da 0x1de4043808f10d6 0x1c1c26489f91216) (w 0x62477380411c4e 0x4651a80630036 0x18dc0ab83630525 0xca409b8355079e)) (q (w 0x7d402b873f064a 0x249a023c01704d2 0x15e35f82df05ca 0x2dfc66682b30091) (w 0x284413182430dba 0x18dc02b86931d22 0x27e42ca85bb00e2 0xe8426087071216)))) (q (q (q (w 0xe040ee804480db 0x2b943ff823b0442 0x28f480d8ca51582 0x268c0c7853f0efe) (w 0x16242c68451025e 0x242c4fc82b500da 0x132c43584c70986 0xe84383809b0ef2)) (q (w 0xe9435f406d802e 0x165403886371c3e 0x15c32b81da80e3 0x118c02e86371c3e) (w 0x5c34980710b1e 0x108c082854080af 0x1fbc40480450336 0xacc157804901b6))) (q (q (w 0x15c508824316fe 0x130448589f9025e 0x132c43584c70986 0xe84383809b0ef2) (w 0x8ec15981dc8093 0xe0c1f283e3008a 0x2b943de87ff0702 0x1240c7877f147a)) (q (w 0x20c036850104d6 0x389c023803f0742 0x27e448584c90986 0x26c19887070ef2) (w 0x5d2022c0411dce 0x4bc2ca82430742 0x1d9c4108aeb0dba 0x2bcc04b80531c4e)))))))) (q (q (q (q (q (q (q (w 0xff44a7834f176a 0x3c1ff80150032 0x24b404d80450802 0xc6451a81890022) (w 0x26da008c01700c6 0x4603d8011050a 0x1162f984ed0f29 0x1822023c05b18e9)) (q (w 0x5c2c94049802e 0x15e00b8c5a80a7 0x3a1a02dc017023d 0x5c051405d802e) (w 0x7600b801c80c7 0x51a005c0170015 0x3b0c5084017802e 0x24b2036c9dd093e))) (q (q (w 0x2ac49640718422 0x21e146869e8107 0x24b2044c69d1259 0xa3401d408b87f2) (w 0x236795892c8077 0xc72049c28d1911 0x6c4964095851a 0x25e10e892c8037)) (q (w 0x241a031c0631259 0x3f44964099851a 0x27e230892c813b 0x84a051c28d032d) (w 0x1fac49640a5851a 0x2e146800a814f 0x24b2054c0c51259 0xd44040406f80de)))) (q (q (q (w 0x2b3c0fc82a08103 0x368422287c30cda 0x165433682888157 0x2ac1cc830714ea) (w 0x226044805e8157 0x2ce087828f0205 0x142200fc01f1011 0x3d43e740b785ae)) (q (w 0x38dc01580010646 0x2e602b8325146a 0xd2205dc19306a5 0xc9451a80b7816e) (w 0x2e413880570172 0x372473b807c8173 0xa3c141822a80fb 0x7940f182468183))) (q (q (w 0xd3c01580010182 0x53c48240c184d2 0x9a415d82028187 0x2da063c0c1018b) (w 0x12c05c40b78182 0x2de05b8a348173 0x1c1c1d0812d0fa9 0x389c028803f063e)) (q (w 0x3b9c06180010082 0x28d401580890326 0x15c1928e37016e 0x38dc01580b30176) (w 0x12c05c8a350112 0xa015ccb30003 0x22dc21c847d0b5a 0xe9c48881af0c16))))) (q (q (q (q (w 0xe8412181ab0572 0xfc4ae89750cde 0x1040288e270e0e 0x64c0158e37018e) (w 0x28d43878089022e 0x602580010172 0x40c9801106a5 0x4676080039c6e)) (q (w 0x55c2e0857d00c5 0x9a4790836506c6 0x85c32681568057 0x1f4015810b066a) (w 0x1bc192824701d6 0xae03c8269071e 0x1c404183590151 0x5c2025c7cf011a))) (q (q (w 0x13245648daf00ee 0xfc4ae89b70cde 0x2ec000870700a2 0x38dc51a802b0082) (w 0x4603c81930022 0x390a015c08700bd 0x14e40bb40578002 0x2b3c25085eb0a8e)) (q (w 0x2cd422287c30ce6 0x369c01083a11a16 0x257448589f900aa 0x13240558707007e) (w 0x1c3c05d82b900ae 0x389c0088041146a 0x71426a401180f6 0x16d409b4021837e)))) (q (q (q (w 0x44c038833a80ab 0x9f4347834305e2 0x2d3c57287bd10ba 0x28f43ad8b5f02e2) (w 0x840df81c50efe 0x45c4a1895d12ea 0x132010c19311ba 0x16dc18382a10732)) (q (w 0x18b46d788b71432 0x21ac162808f099a 0x22c50883230042 0x26dc51a805f00f2) (w 0x250c46e897512ba 0x408b8193050a 0xd22010ce270022 0x1e419280050576))) (q (q (w 0x84142895d146a 0x1bc443540218022 0x25d44ae89b70366 0x14402a8707007e) (w 0x40c981ab0082 0x389c02f808b00f2 0x840088a351c6e 0x15e37880d0809b)) (q (w 0x389a031c0790189 0xfc38389b700ae 0x5e40d9804100a2 0x40318ee70326) (w 0x28d403c80210356 0xb2010c011009a 0x25444ae8859099a 0x8400089611196)))))) (q (q (q (q (q (w 0xe64383803c805b 0x9a418382230082 0x28d40df85b70326 0x1ef429f875e807b) (w 0x1c1c1d08d0b1252 0x3b0401e8a18809b 0x26dc43584cd009a 0xb40208e270e0e)) (q (w 0x64c0df816f1c56 0x40108e370176 0x204c26a402d8022 0x1040b88707073e) (w 0x1340e28182809b 0x8405d81931c4e 0xb6773802d0022 0x26dc080809b1581))) (q (q (w 0x1c1c15c804f073e 0x6fc0208e2702e2 0x442f38001017a 0x13605d8ee70042) (w 0x21ac39f83990851 0x1c1c0a182690b92 0x28d4020831f000a 0x64c773804d0306)) (q (w 0x2ec01680210022 0x440d980059d82 0x440d58004805b 0x216c076861a800b) (w 0x44bc896b12ea 0x3a52008c19302de 0x10d40128635043e 0x2cd45b482771c62)))) (q (q (q (w 0x368459887bd0f82 0x1c3c08b8005169e 0x244008819302de 0xa144db802d10d6) (w 0x284c0108001146a 0xc1c01a4005850a 0x12008c1930732 0x10a41d640218036)) (q (w 0x24cc452839f026a 0x16a012c1bb022e 0x9c43838039008e 0x941b281fd0082) (w 0x8400185630176 0xfa012c005146a 0x6fc01e886b1c1e 0x28f43de895d1c6e))) (q (q (w 0x25d44db88951256 0x8400080030e0e 0xb60c98041004a 0x124508837100d5) (w 0x302427982390486 0xb40b880110396 0x25d40028a350072 0x1c1c44a895d0326)) (q (w 0x9402080210006 0xd4419280668023 0xc00882710102 0xe7608a35000a) (w 0x2b7a008c0230051 0x388a00fccdf003e 0xd8c07f40238326 0x9618285c102ae))))) (q (q (q (q (w 0x9401f876110d5 0x964db81a5034e 0xd8c36086850409 0x1840c382090c6e) (w 0xc1409b82dd0b7a 0x7a014c1070352 0xfc2d581ad01b2 0x2d3c4e8886b0052)) (q (w 0x27b4121802502e2 0x1c1c4ae89f9136e 0x6c748804100a2 0x1a400081171e4e) (w 0xc00283191c6e 0x9fa00dc023146a 0xb0c1a4401f80fa 0x9a402f80311d22))) (q (q (w 0x28d4034837f0326 0x7a012ce37000a 0x28d4002805f1d22 0x26dc4e88076803f) (w 0xfc38382430742 0x14034804100a2 0x2c00f8ee70046 0x38dc00180010042)) (q (w 0x25c009400b8036 0x43c3a74013813a 0x257424f804b00da 0x40208707136e) (w 0x9401a8b6b0046 0x4c0b981930016 0x28d4034801b06fe 0x4e00280031c6e)))) (q (q (q (w 0x1c1c4db875112b9 0xc7c028803f02e2 0x7e03480010082 0x6c0058025000a) (w 0x9c028400b8026 0xd477380bb050a 0x6cc7938e9100aa 0x2c0d580690326)) (q (w 0x28d40018e370042 0x82000c001000a 0x6ac0008025003e 0x600280030016) (w 0x3c00a801900e9 0xe1bd80018002 0x2002c2510001 0x54c000400b82be))) (q (q (w 0x4e0ad8000801f 0x200ac1490001 0xe5c00040198722 0x7e47f80008037) (w 0x2010c1190001 0xefc00040238782 0x9e14d8000804b 0x2014c29d0001)) (q (w 0xec000402d8562 0xd609c80008063 0x201cc2e10001 0x1fc000403b85da) (w 0x10605f8000807b 0x2023c3010001 0x148c0004049812a 0x13604c80008097))))))) (q (q (q (q (q (q (w 0x2027c3470001 0xb1c0004051823a 0x15e1b7800080ab 0x53202dc30d0001) (w 0x7400040038006 0x18604f8000803b 0x2031c2fb0001 0x304c000406785d6)) (q (w 0x1b617b800080d7 0x2037c2370001 0x2d40004075814a 0x1ee1bc800080ef) (w 0x2019c0330001 0x3954000407d8682 0x206174800080ff 0x2041c0a70001))) (q (q (w 0x2bc000408982da 0x2360bd80008117 0x2047c1610001 0x5c000409581ee) (w 0x601b8000802f 0x32a011c0230129 0x7b4140807100de 0x1be54a880a806f)) (q (w 0x20a038c3250065 0x12a010c0210112 0x5c01040838356 0x28d402780219c6e) (w 0x8451a40899c6e 0xde01b803c8043 0xf7401b80610065 0x76c16e808d064e)))) (q (q (q (w 0x1e41928007007a 0x8471b8a350112 0x1c00f8e36800f 0x62010c02b000f) (w 0x2b0442a83990472 0x8ca00cc0fb003e 0x4415782b30086 0x6a008c7bd0ffe)) (q (w 0x6e02e805300e6 0x310a015c3650081 0x25e44b589710c2a 0x22c0898048806f) (w 0x38dc003807d002e 0x3ec09780628087 0x740038fb9031e 0x12600e80070136))) (q (q (w 0x28d2029ca3d06da 0x8e404640438086 0x7c40ff83dd0532 0xc4020800103e6) (w 0x22c51a405d800e 0xa640ff802d00ce 0xe6401e80470472 0x1ef402e834307c6)) (q (w 0x1243c18a3d0f42 0x186003801d0136 0x152c050806911c1 0x21e44698007003a) (w 0x8e4305407991ae 0x23841ee82b9011a 0x7cc0f881ff0732 0xc4020800100d2))))) (q (q (q (q (w 0x388c03080790686 0xc60218e37000e 0x2a045b980850c19 0x1e843de805d0686) (w 0x26c0248783147a 0x388c760801d000e 0x38dc01880690086 0x10e19280348063)) (q (w 0xa5c1a181ff0081 0x10600382b91502 0xc4030c0431469 0x3c03140799c6e) (w 0x11400883110032 0x4544f88a010276 0x1ffc03c803f1132 0x1ef47118041005e))) (q (q (w 0x1243c187a1147a 0x1c71b801d0136 0xe6400780568023 0xd0c60783e302e2) (w 0x17c748805d0066 0x26c03c803f0022 0x1e0c3d0801d000e 0x38dc0248a3d0f7a)) (q (w 0x132008cec11c46 0x7c003806310e2 0x17438d881a8033 0xec01980350afa) (w 0x1e840108e91004e 0x4402f80490f06 0x1c04d80310032 0x3b0451a8e37003a)))) (q (q (q (w 0x3eb461780748023 0x144003807d006a 0x1640314019803e 0x8600f801300fe) (w 0x6145f483250075 0xa413d807300aa 0x4c010807f00d6 0x9e71b801f0022)) (q (w 0x38dc00880191469 0xa60138e3700e2 0x22cc4eb891f06e9 0x1f0c56781411886) (w 0xd0c5b5860d0f7e 0x18c19e812f002a 0xfc00e801f000e 0x388c71b80270052))) (q (q (w 0x14419240158022 0x440198015185e 0x560138e37003e 0x2403988370145) (w 0x8403f806b00c6 0xec01980350026 0x1a402f832500da 0x38dc00f8011000e)) (q (w 0x7fc156860a8013 0x123c0f38aa5019a 0x175c0ea804b081a 0xe641358055030a) (w 0x9ec039809300ca 0x1fc035801b0472 0x1c00f80130042 0x38dc00a800900d2)))))) (q (q (q (q (q (w 0x1a403880111c46 0x8a00ace37002a 0x197c016803d041e 0x8410080330222) (w 0x1b400f80510032 0x38dc008805f010e 0x2440714019800e 0x1ef40b78a53052e)) (q (w 0x7fc1a1860d0366 0x30bc01681ab067a 0x7c02880210066 0x79a00dc007003a) (w 0x5bc1ee860b03fe 0x8e413d83990356 0x7c03f806b0366 0x6400d8071000e))) (q (q (w 0x5471b8e230022 0xcc00980828033 0x2402f8e9100b6 0x5471b801f0022) (w 0x7471b40098032 0x260c98009093a 0x1ec00b810d0fa1 0x2400f8b0306ca)) (q (w 0x4e51b80119c6e 0x25c44bc865d1885 0x14c3de87ff07c6 0x3c03e80470732) (w 0xd0c1ab8063001a 0x1bc040810d1822 0x7403d801700d2 0x3600480110026)))) (q (q (q (w 0x2458180b10455 0x38dc0068a35003e 0x7c404683dc801f 0x19c06e808f03e6) (w 0xd940158109021a 0x7c00480071606 0x9405680368023 0x65432f8077008e)) (q (w 0xd841ab80391ec2 0x1ef43ff805d0686 0x26c3c18a3d0f42 0x127400480070092) (w 0xdb4008805f003a 0x3471b800f0022 0x2b0411f400d80d2 0xb4015839901f6))) (q (q (w 0xa5c11c81ff007a 0x1e0c5b487a10fea 0x38a424e80090092 0x3e003816f003a) (w 0x4e00482690445 0x4c472822511a5 0x23744708851099a 0x714714816f001e)) (q (w 0x7400680690012 0x2a4a006c0071c6e 0x140238287015a 0xd5c01c8f6100ee) (w 0x1ef402e834306c2 0x26c3c18a3d0f42 0x1c00e80090092 0x34008836d0022))))) (q (q (w 0x18471b40059c6e 0xd9402e400d800a 0x1e0c3d0809b0012 0x34003801d0092) (w 0xa42003ca351c6e 0x36004827b024a 0x13c005800311a9 0x4469803f001a)) (q (w 0xd9401580430346 0x1400f80091606 0x671b800706da 0x7c0858b031469) (w 0x64c00480011c6e 0xfc2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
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
  intro h59 h80 h95 h107 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z4145,Z924,Z924⟩,(R u98 (R u65 Z1695 65) 98),Z2472⟩,⟨⟨Z276,Z3924,Z276,Z276⟩,(R u82 Z1113 82),(R u34 Z1918 34),Z2789⟩,⟨⟨Z519,Z3998,Z519,Z519⟩,Z1268,Z2064,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨(R u80 Z711 80),Z4079,(R u80 Z711 80),(R u80 Z711 80)⟩,(R (R Z1470 u31 31) u61 61),Z2313,Z3463⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u18 Z981 18),Z4161,(R u18 Z981 18),(R u18 Z981 18)⟩,Z1763,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨Z333,Z3940,Z333,Z333⟩,Z1168,(R (R Z1979 u47 47) u55 55),Z2859⟩,⟨⟨(R u80 Z596 80),Z4016,(R u80 Z596 80),(R u80 Z596 80)⟩,(R u82 Z1316 82),(R u34 Z2132 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z768,Z4097,Z768,Z768⟩,Z1504,Z2339,Z3540⟩⟩,⟨⟨⟨Z173,Z3873,Z173,Z173⟩,Z1037,(R u98 Z1827 98),(R Z2696 u115 115)⟩,⟨⟨(R Z375 u16 16),Z3960,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1200,Z2011,(R Z2911 u128 128)⟩,⟨⟨Z633,Z4043,Z633,Z633⟩,(R (R Z1393 u95 95) u123 123),(R Z2192 u47 47),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u80 Z819 80),Z4113,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1535,Z2365,Z3617⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3907 u107 107),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1072,Z1881,Z2745⟩,⟨⟨(R u65 Z443 65),Z3977,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1225,Z2043,Z2989⟩,⟨⟨Z665,Z4061,Z665,Z665⟩,Z1428,Z2266,Z3359⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4129,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R (R Z1628 u31 31) u64 64),(R u127 Z2424 127),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,Z4149,Z941,Z941⟩,(R u98 Z1731 98),(R Z2482 u128 128)⟩,⟨⟨Z303,Z3928,Z303,Z303⟩,(R u82 Z1121 82),(R u98 Z1936 98),Z2799⟩,⟨⟨Z541,Z4004,Z541,Z541⟩,Z1280,Z2088,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z724,Z4083,Z724,Z724⟩,Z1479,(R Z2323 u125 125),Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z998 82),Z4165,(R u82 Z998 82),(R u82 Z998 82)⟩,Z1770,(R u59 Z2603 59)⟩,⟨⟨Z342,Z3946,Z342,Z342⟩,(R Z1180 u95 95),Z1986,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u80 Z608 80),(R Z4023 u107 107),(R u80 Z608 80),(R u80 Z608 80)⟩,(R u82 Z1325 82),(R u98 Z2148 98),Z3177⟩,⟨⟨(R u80 Z806 80),Z4101,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1513,Z2344,Z3553⟩⟩,⟨⟨⟨Z185,Z3879,Z185,Z185⟩,Z1051,(R u98 Z1839 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u80 Z394 80),Z3964,(R u80 Z394 80),(R u80 Z394 80)⟩,Z1210,Z2019,(R u59 Z2928 59)⟩,⟨⟨Z647,Z4048,Z647,Z647⟩,Z1404,Z2229,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u80 Z823 80),(R Z4117 u107 107),(R u80 Z823 80),(R u80 Z823 80)⟩,Z1540,Z2371,Z3632⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3911,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1077 18),Z1893,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z450 65),Z3982,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1229,Z2047,Z2997⟩,⟨⟨Z669,Z4066,Z669,Z669⟩,Z1433,Z2276,Z3378⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4133,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1643,Z2446,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R Z4153 u115 115),Z960,Z960⟩,(R u98 Z1737 98),(R Z2537 u115 115)⟩,⟨⟨Z310,Z3932,Z310,Z310⟩,(R Z1150 u31 31),(R u98 Z1943 98),Z2805⟩,⟨⟨Z555,Z4008,Z555,Z555⟩,Z1288,(R Z2112 u107 107),(R u59 Z3074 59)⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4089,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,(R (R Z1495 u95 95) u125 125),(R Z2327 u125 125),Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1009 82),Z1799,Z2652⟩,⟨⟨Z346,Z3951,Z346,Z346⟩,Z1185,Z1999,Z2892⟩,⟨⟨Z619,Z4032,Z619,Z619⟩,Z1341,(R u98 Z2157 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u80 Z811 80),Z4105,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1525,Z2356,Z3591⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3897,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1058,Z1852,Z2727⟩,⟨⟨(R u1 Z408 1),Z3969,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,Z2026,Z2958⟩,⟨⟨Z653,Z4053,Z653,Z653⟩,Z1413,Z2235,Z3325⟩,⟨⟨(R u80 Z827 80),(R Z4121 u107 107),(R u80 Z827 80),(R u80 Z827 80)⟩,Z1546,Z2378,Z3639⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3915,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1088 18),Z1901,Z2762⟩,⟨⟨Z460,Z3988,Z460,Z460⟩,Z1235,Z2056,Z3013⟩,⟨⟨Z681,Z4070,Z681,Z681⟩,Z1439,(R (R Z2300 u47 47) u61 61),Z3439⟩,⟨⟨(R u82 Z906 82),Z4137,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1659,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z971 18),(R Z4157 u115 115),(R u18 Z971 18),(R u18 Z971 18)⟩,(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z318,Z3936,Z318,Z318⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z1950 98),(R u127 Z2846 127)⟩,⟨⟨Z574,Z4012,Z574,Z574⟩,(R u18 Z1297 18),(R u34 Z2119 34),Z3112⟩,⟨⟨(R u80 Z755 80),Z4093,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1500,Z2332,Z3506⟩⟩,⟨⟨⟨Z141,Z3857,Z141,Z141⟩,Z1023,(R u34 Z1811 34),Z2691⟩,⟨⟨Z350,Z3956,Z350,Z350⟩,Z1191,Z2007,(R Z2906 u128 128)⟩,⟨⟨Z625,Z4038,Z625,Z625⟩,Z1381,(R u59 Z2178 59),Z3223⟩,⟨⟨(R u80 Z815 80),Z4109,(R u80 Z815 80),(R u80 Z815 80)⟩,Z1530,Z2361,Z3602⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3902,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1065,Z1874,Z2733⟩,⟨⟨(R u1 Z420 1),Z3973,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1218,Z2039,(R Z2962 u123 123)⟩,⟨⟨Z659,Z4057,Z659,Z659⟩,Z1424,Z2242,Z3335⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4125,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1550,(R u127 Z2411 127),Z3661⟩⟩,⟨⟨⟨Z249,Z3919,Z249,Z249⟩,(R u82 Z1103 82),(R u34 Z1911 34),Z2782⟩,⟨⟨(R Z510 u66 66),Z3994,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1259,Z2060,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u80 Z698 80),Z4075,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1446,Z2306,Z3456⟩,⟨⟨(R u82 Z912 82),(R Z4141 u115 115),(R u82 Z912 82),(R u82 Z912 82)⟩,(R u34 (R u1 Z1669 1) 34),(R u80 Z2465 80),Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3761,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z934,Z4146,Z934,Z934⟩,(R u34 Z1719 34),(R u80 Z2474 80)⟩,⟨⟨(R Z295 u66 66),Z3925,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1115 82),(R u34 Z1923 34),Z2793⟩,⟨⟨Z525,Z3999,Z525,Z525⟩,Z1273,Z2065,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u80 Z712 80),Z4080,(R u80 Z712 80),(R u80 Z712 80)⟩,(R (R Z1471 u31 31) u61 61),Z2315,Z3464⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3826,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u18 Z984 18),Z4162,(R u18 Z984 18),(R u18 Z984 18)⟩,Z1764,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z334,Z3942,Z334,Z334⟩,(R Z1176 u95 95),(R (R Z1982 u47 47) u55 55),Z2875⟩,⟨⟨(R u80 Z597 80),Z4019,(R u80 Z597 80),(R u80 Z597 80)⟩,(R u82 Z1319 82),(R u34 Z2134 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R Z776 u95 95),Z4098,(R Z776 u95 95),(R Z776 u95 95)⟩,Z1506,Z2341,Z3542⟩⟩,⟨⟨⟨Z176,Z3874,Z176,Z176⟩,Z1038,(R u98 Z1828 98),(R Z2697 u115 115)⟩,⟨⟨(R Z377 u16 16),Z3961,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1201,Z2013,Z2912⟩,⟨⟨Z634,(R Z4044 u115 115),Z634,Z634⟩,Z1394,Z2223,(R Z3228 u125 125)⟩,⟨⟨(R u80 Z820 80),(R Z4114 u107 107),(R u80 Z820 80),(R u80 Z820 80)⟩,Z1536,Z2367,Z3618⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3908,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1074,Z1886,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z446 65),Z3978,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1226,Z2044,Z2992⟩,⟨⟨Z666,Z4062,Z666,Z666⟩,Z1429,Z2268,Z3366⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4130,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u127 Z2428 127),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,Z4150,Z948,Z948⟩,(R u98 Z1732 98),Z2488⟩,⟨⟨Z307,(R Z3929 u107 107),Z307,Z307⟩,Z1126,(R u98 Z1937 98),Z2800⟩,⟨⟨Z544,(R Z4005 u115 115),Z544,Z544⟩,Z1282,Z2096,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z735,Z4084,Z735,Z735⟩,Z1481,Z2324,Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z999 82),Z4166,(R u82 Z999 82),(R u82 Z999 82)⟩,Z1779,(R u59 Z2609 59)⟩,⟨⟨Z343,Z3948,Z343,Z343⟩,(R Z1181 u95 95),Z1987,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u80 Z609 80),Z4025,(R u80 Z609 80),(R u80 Z609 80)⟩,(R u82 Z1329 82),(R u98 Z2151 98),Z3197⟩,⟨⟨(R u80 Z807 80),Z4102,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1514,Z2345,Z3561⟩⟩,⟨⟨⟨Z186,Z3881,Z186,Z186⟩,Z1052,(R u98 Z1840 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R u80 Z399 80),Z3965,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1211,Z2020,Z2946⟩,⟨⟨Z648,Z4050,Z648,Z648⟩,Z1406,Z2230,Z3317⟩,⟨⟨(R u80 Z824 80),(R (R Z4118 u107 107) u115 115),(R u80 Z824 80),(R u80 Z824 80)⟩,Z1541,Z2374,Z3633⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3912 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1081 18),Z1894,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z452 65),Z3984,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1231,Z2051,Z2998⟩,⟨⟨Z670,Z4067,Z670,Z670⟩,Z1436,Z2285,Z3395⟩,⟨⟨(R u82 Z901 82),Z4134,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u80 Z1644 80),(R (R Z2456 u47 47) u64 64),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u115 115),(R Z4154 u115 115),(R Z966 u115 115),(R Z966 u115 115)⟩,(R u98 Z1739 98),(R Z2538 u115 115)⟩,⟨⟨Z314,Z3933,Z314,Z314⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1944 98),(R u127 Z2834 127)⟩,⟨⟨(R Z560 u107 107),Z4009,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u18 Z1290 18),(R Z2114 u107 107),(R u59 Z3075 59)⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4090,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R (R Z1496 u95 95) u125 125),(R Z2328 u125 125),Z3496⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3849,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1011 82),(R u34 Z1801 34),Z2653⟩,⟨⟨Z347,Z3952,Z347,Z347⟩,Z1187,Z2003,Z2897⟩,⟨⟨Z620,Z4034,Z620,Z620⟩,Z1369,(R u98 Z2160 98),(R Z3203 u64 64)⟩,⟨⟨(R u80 Z812 80),Z4106,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1527,Z2357,Z3594⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3899,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1059,Z1854,Z2729⟩,⟨⟨(R u1 Z411 1),(R Z3970 u107 107),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1215,Z2028,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z654,(R Z4054 u107 107),Z654,Z654⟩,Z1418,Z2236,Z3327⟩,⟨⟨(R u80 Z828 80),(R Z4122 u107 107),(R u80 Z828 80),(R u80 Z828 80)⟩,Z1547,Z2379,Z3641⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3916,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),Z1903,Z2767⟩,⟨⟨Z471,Z3991,Z471,Z471⟩,Z1236,Z2057,Z3015⟩,⟨⟨(R Z692 u16 16),Z4072,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1440,(R (R Z2302 u47 47) u61 61),Z3445⟩,⟨⟨(R u82 Z907 82),Z4138,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3809,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u18 Z972 18),Z4158,(R u18 Z972 18),(R u18 Z972 18)⟩,Z1746,(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z320,Z3937,Z320,Z320⟩,Z1156,Z1955,(R u127 Z2847 127)⟩,⟨⟨Z575,Z4013,Z575,Z575⟩,(R u18 Z1299 18),(R u34 Z2125 34),Z3113⟩,⟨⟨(R u80 Z757 80),Z4094,(R u80 Z757 80),(R u80 Z757 80)⟩,Z1501,Z2333,Z3521⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,Z1025,(R u34 Z1813 34),Z2692⟩,⟨⟨Z351,Z3957,Z351,Z351⟩,Z1192,Z2008,(R Z2907 u128 128)⟩,⟨⟨Z628,(R Z4039 u107 107),Z628,Z628⟩,(R (R Z1389 u95 95) u123 123),(R u59 Z2180 59),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u80 Z816 80),Z4110,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1532,Z2362,Z3613⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3903,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1069,Z1875,Z2736⟩,⟨⟨(R u1 Z423 1),Z3974,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1222,Z2040,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z660,Z4058,Z660,Z660⟩,Z1425,Z2247,Z3337⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4126,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1551,(R u127 Z2416 127),Z3665⟩⟩,⟨⟨⟨Z261,Z3920,Z261,Z261⟩,(R u82 Z1107 82),(R u34 Z1912 34),Z2783⟩,⟨⟨Z512,(R Z3995 u107 107),Z512,Z512⟩,Z1262,Z2061,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u80 Z700 80),Z4076,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1447,Z2307,Z3458⟩,⟨⟨(R u82 Z914 82),(R Z4142 u115 115),(R u82 Z914 82),(R u82 Z914 82)⟩,(R u98 (R u65 Z1689 65) 98),Z2466,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,Z4147,Z935,Z935⟩,(R u34 (R Z1729 u2 2) 34),(R u80 Z2476 80)⟩,⟨⟨(R Z298 u66 66),Z3926,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1119 82),(R u34 Z1924 34),Z2794⟩,⟨⟨Z530,Z4000,Z530,Z530⟩,Z1274,Z2076,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u80 Z713 80),(R Z4081 u107 107),(R u80 Z713 80),(R u80 Z713 80)⟩,(R (R Z1473 u31 31) u61 61),Z2317,Z3465⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z985 18),Z4163,(R u18 Z985 18),(R u18 Z985 18)⟩,Z1765,(R u59 Z2596 59)⟩,⟨⟨Z340,Z3944,Z340,Z340⟩,(R Z1177 u95 95),(R (R Z1983 u47 47) u55 55),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u80 Z598 80),Z4021,(R u80 Z598 80),(R u80 Z598 80)⟩,(R u82 Z1322 82),(R u34 Z2137 34),(R Z3121 u123 123)⟩,⟨⟨(R u80 Z804 80),Z4099,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1510,Z2342,Z3543⟩⟩,⟨⟨⟨Z177,Z3875,Z177,Z177⟩,Z1046,(R u98 Z1836 98),Z2700⟩,⟨⟨(R Z378 u16 16),Z3962,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1202,Z2014,(R u59 Z2916 59)⟩,⟨⟨Z643,Z4045,Z643,Z643⟩,Z1400,Z2224,(R Z3229 u128 128)⟩,⟨⟨(R u80 Z821 80),(R Z4115 u107 107),(R u80 Z821 80),(R u80 Z821 80)⟩,Z1538,Z2369,Z3619⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3909,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1075,Z1887,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z447 65),Z3979,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1227,Z2045,Z2994⟩,⟨⟨Z667,Z4063,Z667,Z667⟩,Z1430,Z2269,Z3372⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4131,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2430 u107 107),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,Z4151,Z949,Z949⟩,(R u98 Z1735 98),Z2499⟩,⟨⟨Z308,Z3930,Z308,Z308⟩,Z1129,(R u98 Z1938 98),Z2802⟩,⟨⟨Z546,(R Z4006 u115 115),Z546,Z546⟩,Z1285,Z2109,(R u59 Z3042 59)⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4085,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,Z1490,(R Z2325 u125 125),Z3491⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3832,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u82 Z1000 82),Z4167,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R (R Z1796 u107 107) u115 115),(R u59 Z2614 59)⟩,⟨⟨Z344,Z3949,Z344,Z344⟩,Z1182,Z1991,Z2886⟩,⟨⟨Z615,(R Z4028 u115 115),Z615,Z615⟩,(R u82 Z1332 82),(R u98 Z2152 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u80 Z808 80),(R Z4103 u107 107),(R u80 Z808 80),(R u80 Z808 80)⟩,Z1515,Z2348,Z3582⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3895,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1053,(R u98 Z1841 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z402,Z3966,Z402,Z402⟩,Z1212,Z2021,Z2947⟩,⟨⟨Z650,Z4051,Z650,Z650⟩,Z1411,Z2232,Z3318⟩,⟨⟨(R u80 Z825 80),(R Z4119 u107 107),(R u80 Z825 80),(R u80 Z825 80)⟩,Z1542,Z2375,Z3635⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3913,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1082 18),Z1898,Z2753⟩,⟨⟨Z455,Z3985,Z455,Z455⟩,Z1232,Z2053,Z3003⟩,⟨⟨Z671,(R Z4068 u107 107),Z671,Z671⟩,Z1437,(R (R Z2297 u47 47) u61 61),Z3397⟩,⟨⟨(R u82 Z902 82),(R Z4135 u115 115),(R u82 Z902 82),(R u82 Z902 82)⟩,(R u80 Z1646 80),(R (R Z2457 u16 16) u47 47),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u115 115),(R Z4155 u115 115),(R Z967 u115 115),(R Z967 u115 115)⟩,(R u98 Z1740 98),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z315,(R Z3934 u115 115),Z315,Z315⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z1948 98),(R u127 Z2840 127)⟩,⟨⟨Z565,Z4010,Z565,Z565⟩,(R u18 Z1293 18),(R Z2116 u107 107),(R u59 Z3081 59)⟩,⟨⟨(R u80 Z751 80),(R Z4091 u115 115),(R u80 Z751 80),(R u80 Z751 80)⟩,(R (R Z1497 u95 95) u125 125),Z2329,Z3498⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1012 82),(R u34 Z1802 34),Z2671⟩,⟨⟨Z348,Z3954,Z348,Z348⟩,Z1188,Z2005,Z2898⟩,⟨⟨Z621,Z4035,Z621,Z621⟩,Z1370,(R u98 Z2163 98),Z3221⟩,⟨⟨(R u80 Z813 80),Z4107,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1528,Z2358,Z3595⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3900,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1063,Z1866,Z2730⟩,⟨⟨(R u1 Z414 1),Z3971,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1216,Z2029,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z656,Z4055,Z656,Z656⟩,Z1421,Z2240,Z3328⟩,⟨⟨(R u80 Z829 80),(R Z4123 u107 107),(R u80 Z829 80),(R u80 Z829 80)⟩,Z1548,Z2380,Z3644⟩⟩,⟨⟨⟨Z244,Z3917,Z244,Z244⟩,(R u18 Z1093 18),(R u34 Z1906 34),Z2776⟩,⟨⟨Z498,Z3992,Z498,Z498⟩,Z1241,Z2058,Z3016⟩,⟨⟨(R Z694 u16 16),(R Z4073 u115 115),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1441,Z2303,Z3451⟩,⟨⟨(R u82 Z909 82),Z4139,(R u82 Z909 82),(R u82 Z909 82)⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2461 u16 16) u64 64),Z3735⟩⟩⟩,⟨⟨⟨⟨Z88,Z3810,Z88,Z88⟩,⟨(R u18 Z973 18),Z4159,(R u18 Z973 18),(R u18 Z973 18)⟩,Z1751,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z329,Z3938,Z329,Z329⟩,Z1162,Z1958,(R u127 Z2852 127)⟩,⟨⟨(R Z588 u16 16),Z4014,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u18 Z1302 18),(R u34 Z2128 34),Z3117⟩,⟨⟨(R u80 Z759 80),Z4095,(R u80 Z759 80),(R u80 Z759 80)⟩,Z1502,Z2335,Z3536⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3866,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1027,(R u34 Z1814 34),Z2693⟩,⟨⟨Z353,Z3958,Z353,Z353⟩,Z1197,Z2009,(R Z2909 u128 128)⟩,⟨⟨Z630,Z4040,Z630,Z630⟩,(R (R Z1390 u95 95) u123 123),(R u59 Z2186 59),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u80 Z817 80),Z4111,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1533,Z2363,Z3614⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3905,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1070,Z1877,Z2738⟩,⟨⟨(R u1 Z426 1),(R Z3975 u115 115),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1223,Z2041,Z2965⟩,⟨⟨Z663,(R Z4059 u115 115),Z663,Z663⟩,Z1426,Z2261,Z3339⟩,⟨⟨(R u18 (R u1 Z840 1) 18),(R Z4127 u115 115),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1552,(R u127 Z2418 127),Z3670⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3921,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1108 82),(R u34 Z1916 34),Z2787⟩,⟨⟨Z513,(R Z3996 u107 107),Z513,Z513⟩,Z1264,Z2062,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u80 Z701 80),Z4077,(R u80 Z701 80),(R u80 Z701 80)⟩,(R Z1468 u31 31),Z2309,Z3460⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z4143,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R u98 (R u65 Z1692 65) 98),(R u80 Z2468 80),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3763,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z936,Z4148,Z936,Z936⟩,(R u98 Z1730 98),(R u80 Z2479 80)⟩,⟨⟨Z300,Z3927,Z300,Z300⟩,(R u82 Z1120 82),(R u98 Z1932 98),Z2795⟩,⟨⟨Z531,Z4003,Z531,Z531⟩,Z1277,Z2077,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z722,(R Z4082 u107 107),Z722,Z722⟩,Z1478,Z2320,Z3467⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z997 82),Z4164,(R u82 Z997 82),(R u82 Z997 82)⟩,Z1769,(R u59 Z2602 59)⟩,⟨⟨Z341,Z3945,Z341,Z341⟩,(R Z1179 u95 95),(R (R Z1984 u47 47) u55 55),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u80 Z604 80),Z4022,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u82 Z1323 82),(R u98 Z2145 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u80 Z805 80),Z4100,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1512,Z2343,Z3547⟩⟩,⟨⟨⟨Z184,Z3878,Z184,Z184⟩,Z1048,(R u98 Z1837 98),Z2710⟩,⟨⟨(R u80 Z387 80),Z3963,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1205,Z2016,Z2922⟩,⟨⟨Z645,Z4047,Z645,Z645⟩,Z1401,Z2228,(R u127 Z3260 127)⟩,⟨⟨(R u80 Z822 80),(R Z4116 u107 107),(R u80 Z822 80),(R u80 Z822 80)⟩,Z1539,Z2370,Z3620⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3910,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1076,Z1892,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z449 65),Z3980,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1228,Z2046,Z2995⟩,⟨⟨Z668,Z4064,Z668,Z668⟩,Z1432,(R Z2271 u107 107),Z3375⟩,⟨⟨(R u18 Z894 18),Z4132,(R u18 Z894 18),(R u18 Z894 18)⟩,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2435,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z4152,Z951,Z951⟩,(R u98 Z1736 98),Z2512⟩,⟨⟨Z309,Z3931,Z309,Z309⟩,Z1132,(R u98 Z1942 98),Z2804⟩,⟨⟨Z550,Z4007,Z550,Z550⟩,Z1286,(R Z2111 u107 107),Z3071⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4086,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,(R Z1494 u95 95),(R Z2326 u125 125),Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1007 82),(R (R Z1798 u107 107) u115 115),Z2647⟩,⟨⟨Z345,(R Z3950 u107 107),Z345,Z345⟩,Z1184,Z1993,Z2891⟩,⟨⟨Z618,Z4030,Z618,Z618⟩,Z1337,(R u98 Z2154 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u80 Z809 80),Z4104,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1516,Z2351,Z3589⟩⟩,⟨⟨⟨Z194,Z3896,Z194,Z194⟩,Z1057,Z1850,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z406,Z3968,Z406,Z406⟩,Z1213,Z2025,Z2948⟩,⟨⟨Z652,Z4052,Z652,Z652⟩,Z1412,Z2233,Z3321⟩,⟨⟨(R u80 Z826 80),(R Z4120 u107 107),(R u80 Z826 80),(R u80 Z826 80)⟩,Z1545,Z2377,Z3637⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3914,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1087 18),Z1900,Z2755⟩,⟨⟨Z459,Z3986,Z459,Z459⟩,Z1233,Z2054,Z3004⟩,⟨⟨Z679,Z4069,Z679,Z679⟩,Z1438,(R (R Z2299 u47 47) u61 61),Z3399⟩,⟨⟨(R u82 Z903 82),Z4136,(R u82 Z903 82),(R u82 Z903 82)⟩,(R (R Z1654 u95 95) u128 128),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R Z4156 u115 115),Z970,Z970⟩,(R u98 Z1742 98),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z317,Z3935,Z317,Z317⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z1949 98),(R u127 Z2841 127)⟩,⟨⟨Z569,Z4011,Z569,Z569⟩,(R u18 Z1296 18),Z2117,Z3111⟩,⟨⟨(R u80 Z754 80),(R Z4092 u115 115),(R u80 Z754 80),(R u80 Z754 80)⟩,(R (R Z1499 u95 95) u125 125),Z2330,Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3855,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1021,(R u34 Z1810 34),Z2690⟩,⟨⟨Z349,(R Z3955 u115 115),Z349,Z349⟩,Z1190,Z2006,Z2904⟩,⟨⟨Z622,Z4037,Z622,Z622⟩,Z1375,(R u59 Z2173 59),Z3222⟩,⟨⟨(R u80 Z814 80),(R Z4108 u115 115),(R u80 Z814 80),(R u80 Z814 80)⟩,Z1529,Z2359,Z3596⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3901,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1064,Z1868,Z2732⟩,⟨⟨(R u1 Z417 1),Z3972,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1217,Z2031,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z658,Z4056,Z658,Z658⟩,Z1423,Z2241,Z3331⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4124,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1549,Z2381,Z3651⟩⟩,⟨⟨⟨Z247,Z3918,Z247,Z247⟩,(R u18 Z1095 18),(R u34 Z1910 34),Z2781⟩,⟨⟨(R Z509 u66 66),Z3993,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1247,Z2059,Z3017⟩,⟨⟨(R Z695 u16 16),Z4074,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1444,Z2304,Z3452⟩,⟨⟨(R u82 Z910 82),Z4140,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u34 (R u1 Z1668 1) 34),Z2462,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z974 18),Z4160,(R u18 Z974 18),(R u18 Z974 18)⟩,Z1752,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z330,Z3939,Z330,Z330⟩,Z1167,Z1962,(R Z2855 u115 115)⟩,⟨⟨(R u80 Z592 80),Z4015,(R u80 Z592 80),(R u80 Z592 80)⟩,(R u18 Z1303 18),(R u34 Z2131 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z763,Z4096,Z763,Z763⟩,Z1503,Z2337,Z3538⟩⟩,⟨⟨⟨Z172,Z3868,Z172,Z172⟩,Z1032,(R u98 Z1826 98),(R Z2694 u115 115)⟩,⟨⟨Z356,Z3959,Z356,Z356⟩,Z1198,Z2010,(R Z2910 u128 128)⟩,⟨⟨Z632,Z4041,Z632,Z632⟩,(R (R Z1392 u95 95) u123 123),(R u59 Z2190 59),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u80 Z818 80),Z4112,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1534,Z2364,Z3615⟩⟩,⟨⟨⟨Z218,Z3906,Z218,Z218⟩,Z1071,Z1880,Z2739⟩,⟨⟨(R u65 Z440 65),Z3976,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1224,Z2042,Z2966⟩,⟨⟨Z664,Z4060,Z664,Z664⟩,Z1427,Z2265,Z3341⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4128,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1606,(R u127 Z2422 127),Z3680⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3923,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1109 82),(R u34 Z1917 34),Z2788⟩,⟨⟨Z517,Z3997,Z517,Z517⟩,Z1265,Z2063,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u80 Z710 80),Z4078,(R u80 Z710 80),(R u80 Z710 80)⟩,(R (R Z1469 u31 31) u61 61),Z2311,Z3462⟩,⟨⟨Z917,Z4144,Z917,Z917⟩,(R u98 (R u65 Z1694 65) 98),(R u80 Z2470 80),Z3758⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
