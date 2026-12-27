import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s1967033 : Store4 := (node (node (node (node (node (lf 90119) (lf 1360113478899417102) (lf 1777753) (lf 3293509)) (node (lf 43431850270727) (lf 101167352037526) (lf 16712081641) (lf 3342711)) (node (lf 48932092846101) (lf 581699) (lf 2007157) (lf 12482723870)) (node (lf 53330676293661) (lf 13758980237) (lf 3244301) (lf 12885729344))) (node (node (lf 4764917767) (lf 62126769446953) (lf 53332555817045) (lf 3277139)) (node (lf 82209907429036952849072140) (lf 136352328261814) (lf 129207784521898) (lf 95667175669776)) (node (lf 32437673615371) (lf 1745101) (lf 942135) (lf 639011)) (node (lf 827445) (lf 53331750412361) (lf 3440927) (lf 827470))) (node (node (lf 9740205152083120300038) (lf 32439284441139) (lf 53332555800657) (lf 3539297)) (node (lf 5570224147) (lf 102816283967642) (lf 16175177933) (lf 11677319192)) (node (lf 85837127663781805736280084) (lf 14027399367) (lf 136905574121656) (lf 128654538260526)) (node (lf 1400875) (lf 63228026200147) (lf 3359023) (lf 16241279072))) (node (node (lf 13624270987) (lf 7852204085) (lf 893029) (lf 3342701)) (node (lf 10182981059645553156114) (lf 139100906021021) (lf 1085497268139327664) (lf 100066027552796)) (node (lf 1288047087694561294) (lf 99739700883462732043010058) (lf 3187075) (lf 138550679928886)) (node (lf 1450155) (lf 14295916693) (lf 3473723) (lf 138554706460786)))) (node (node (node (lf 9518817198302440800262) (lf 97318524477583) (lf 16711885013) (lf 3342663)) (node (lf 25840603750411) (lf 31339772813337) (lf 136355549880520) (lf 3219847)) (node (lf 84628054252200188107210760) (lf 598083) (lf 112434528969722038816768052) (lf 737310)) (node (lf 53330676293649) (lf 15906611405) (lf 3522833) (lf 136352327729216))) (node (node (lf 11208302727) (lf 12953460911) (lf 68725718605909) (lf 3391835)) (node (lf 6493974569610265067656) (lf 33539064422427) (lf 68727060930637) (lf 9664225296)) (node (lf 50031738707979) (lf 1468213065706651654) (lf 8121131097) (lf 16107044899)) (node (lf 100617059360903) (lf 62127843434513) (lf 3178789) (lf 16643981390))) (node (node (lf 5033271307) (lf 102816619585683) (lf 12986944727638820388896) (lf 3342691)) (node (lf 82814444134824463330082835) (lf 68723839311931) (lf 62129722695729) (lf 639000)) (node (lf 121508719763613) (lf 14564335817) (lf 68726792364093) (lf 138550143057966)) (node (lf 10994736874783047434250) (lf 16309182611) (lf 3522863) (lf 16107044965))) (node (node (lf 7453250302387237781643) (lf 3825655859) (lf 15637995687) (lf 3457393)) (node (lf 17044108140551) (lf 16980091037) (lf 64329148424243) (lf 10469621788)) (node (lf 18144022470673) (lf 13691871370) (lf 3293443) (lf 12482986042)) (node (lf 1548465) (lf 16443482325) (lf 3350935) (lf 1548465)))) (node (node (node (lf 9799024774) (lf 96768768655502) (lf 51133398212635) (lf 3293515)) (node (lf 43433863667727) (lf 66524279136281) (lf 1630362445917470762) (lf 3473789)) (node (lf 17044376608779) (lf 696393) (lf 139104664576213) (lf 16107044894)) (node (lf 12886220944) (lf 43435743043599) (lf 3277079) (lf 786499))) (node (node (lf 13355835527) (lf 132504104607919) (lf 68725987057693) (lf 3244381)) (node (lf 7674638256168252850312) (lf 1414162721943142426) (lf 139104396091627) (lf 128652524994576)) (node (lf 102814874558603) (lf 5436416071) (lf 8120901689) (lf 100067235512366)) (node (lf 100067236438150) (lf 101553901283135817486237712) (lf 3309861) (lf 15704342618))) (node (node (lf 2885902347) (lf 102266796662930) (lf 12986944727638820388896) (lf 3342697)) (node (lf 10403111059) (lf 68723839311925) (lf 1657386792259289136) (lf 15704342552)) (node (lf 8117414157133615939724) (lf 15638012041) (lf 1711436585126035516) (lf 12214452278)) (node (lf 15772016811) (lf 7852433491) (lf 3309875) (lf 131957099724906))) (node (node (lf 10537246859) (lf 3691307031) (lf 15570878630) (lf 3391859)) (node (lf 12282159251) (lf 1441187618913452064) (lf 134706483716307) (lf 128653330300956)) (node (lf 35736342749209) (lf 6241755211) (lf 3482023) (lf 131953878499386)) (node (lf 1941693) (lf 14564352199) (lf 3473729) (lf 1941693)))) (node (node (node (lf 1543626759) (lf 62125695688745) (lf 1558296054712647706) (lf 3490127)) (node (lf 95667109314694) (lf 66524816023577) (lf 129758144512202) (lf 9663873040)) (node (lf 50029725442059) (lf 827477) (lf 138554908754132) (lf 11677319203)) (node (lf 811043) (lf 1504245711217672206) (lf 3490077) (lf 16643981379))) (node (node (lf 13745036271623) (lf 16174686353) (lf 138553297895628) (lf 3440993)) (node (lf 1812111379) (lf 846779546229620890) (lf 16980484331) (lf 138548129792016)) (node (lf 102264984453258) (lf 5973352521) (lf 136905641238713) (lf 11677581358)) (node (lf 3825606697) (lf 114912656949392) (lf 3162411) (lf 16912449626))) (node (node (lf 11476770955) (lf 4094074931) (lf 16309379299) (lf 3506539)) (node (lf 14161436819) (lf 106115557187741) (lf 132506990739664) (lf 16912449560)) (node (lf 17044242358287) (lf 58829979639883) (lf 139104597409980) (lf 128655075131446)) (node (lf 102816082649227) (lf 7852433429) (lf 3522871) (lf 133057014022256))) (node (node (lf 13758505101) (lf 101717107859607) (lf 66528037642281) (lf 3162487)) (node (lf 48929945346069) (lf 106115490054320) (lf 134156727894226) (lf 138548935098396)) (node (lf 53330676293663) (lf 7315628109) (lf 3178761) (lf 12885450816)) (node (lf 26941189349391) (lf 1728711) (lf 3178821) (lf 26941189349391))))) (node (node (node (node (lf 155655) (lf 1360113478899384334) (lf 53332287332377) (lf 3342661)) (node (lf 25840603766799) (lf 100617260679318) (lf 16175145161) (lf 3424633)) (node (lf 48932092846089) (lf 614467) (lf 68727597867123) (lf 12885426206)) (node (lf 35736342700049) (lf 14832771277) (lf 3326221) (lf 128655746220096))) (node (node (lf 4765048839) (lf 62126769446929) (lf 53332555817037) (lf 3293523)) (node (lf 82209907429036952849072136) (lf 16644513974) (lf 1941613) (lf 100065222246416)) (node (lf 50029859659787) (lf 14228750536) (lf 205616728391734) (lf 737315)) (node (lf 1315106070263562274) (lf 62127843434569) (lf 3473695) (lf 15704342606))) (node (node (lf 13422895238) (lf 63225878437907) (lf 53332555735073) (lf 3162467)) (node (lf 3422773267) (lf 1548349) (lf 16980484301) (lf 12214255640)) (node (lf 85837127663781805736280076) (lf 14564270279) (lf 136905573990584) (lf 131953073193006)) (node (lf 58827831894059) (lf 63228026183699) (lf 3408175) (lf 16643981408))) (node (node (lf 11476885643) (lf 4094074901) (lf 958565) (lf 3285391)) (node (lf 14228299922) (lf 12953559197) (lf 1990771) (lf 102265050841116)) (node (lf 1288046537603203086) (lf 99740291179273090748661770) (lf 3195139) (lf 105565599039546)) (node (lf 1548459) (lf 14832836821) (lf 3506491) (lf 138555109113976)))) (node (node (node (lf 1138823) (lf 96218744414351) (lf 16711885001) (lf 3424585)) (node (lf 43432789794827) (lf 35737953558553) (lf 1925227) (lf 3375485)) (node (lf 84628054252200188107194376) (lf 630851) (lf 112434676557187076642734132) (lf 786462)) (node (lf 106113677893777) (lf 14832738445) (lf 3424531) (lf 138551351017536))) (node (node (lf 13355786375) (lf 11879702673) (lf 68725718605853) (lf 3473755)) (node (lf 7674566190327676371080) (lf 1414163272303001642) (lf 13429734148749317144652) (lf 9664315408)) (node (lf 85231410240267290920763402) (lf 1646791) (lf 8121131065) (lf 16241279011)) (node (lf 12282355879) (lf 62128917192781) (lf 3195173) (lf 16912449614))) (node (node (lf 1812062219) (lf 133603213631667) (lf 1585320401323098144) (lf 3178857)) (node (lf 10134659219) (lf 68723570860085) (lf 1657386792527921232) (lf 737304)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 1711436585663037532) (lf 102266795671606)) (node (lf 10994736881380117200906) (lf 133055135768722) (lf 3244337) (lf 16241279077))) (node (node (lf 1207006482650996746) (lf 3825655847) (lf 15235342503) (lf 3482023)) (node (lf 30238650343447) (lf 1581121) (lf 7718330451) (lf 10469720092)) (node (lf 35736342749213) (lf 15705137290) (lf 3326211) (lf 12483035194)) (node (lf 1450125) (lf 14832803989) (lf 3375425) (lf 1450125)))) (node (node (node (lf 1105927) (lf 96218677297294) (lf 50033349713947) (lf 3359055)) (node (lf 96216999387275) (lf 35737953542169) (lf 1630362445917274154) (lf 3506557)) (node (lf 32437673631771) (lf 827465) (lf 139104933028053) (lf 16241279006)) (node (lf 319523) (lf 1504246261309063238) (lf 3424537) (lf 15704342595))) (node (node (lf 11208417415) (lf 132503030849681) (lf 105181121517887267174711324) (lf 3318163)) (node (lf 7674638256168252833928) (lf 103916399648939) (lf 132507057873101) (lf 131951059927056)) (node (lf 85772310036618) (lf 5973286983) (lf 66528306077785) (lf 102266258800686)) (node (lf 3288670247) (lf 132505178579089) (lf 3326245) (lf 16107044954))) (node (node (lf 5033385995) (lf 133053122240658) (lf 1859683) (lf 3359083)) (node (lf 12013723795) (lf 68723839311901) (lf 132507057856721) (lf 16107044888)) (node (lf 8117414155484147122316) (lf 1663051) (lf 139104664527069) (lf 12214550582)) (node (lf 12550758539) (lf 5704933397) (lf 3326259) (lf 133056611369066))) (node (node (lf 13758472331) (lf 11437233557518980268054) (lf 15168225446) (lf 3277173)) (node (lf 12282159239) (lf 1441187618913386528) (lf 134706483716275) (lf 131951865233436)) (node (lf 53328528793625) (lf 7315497035) (lf 3514795) (lf 133053390143546)) (node (lf 1941645) (lf 1777863) (lf 3506497) (lf 1941645)))) (node (node (node (lf 2617368583) (lf 35737416622097) (lf 1558296054712582170) (lf 3539279)) (node (lf 1187857) (lf 94300641405253634983526424) (lf 129758144512170) (lf 85771570872336)) (node (lf 50031738724379) (lf 11953940565911115726914) (lf 138555110105300) (lf 12214255651)) (node (lf 434211) (lf 1712209) (lf 3522845) (lf 16912449603))) (node (node (lf 22541666164743) (lf 132504104607889) (lf 121510263619740) (lf 3473761)) (node (lf 5570207763) (lf 103366643826858) (lf 15906726093) (lf 10469212184)) (node (lf 1286173) (lf 7047159881) (lf 136905641107641) (lf 11677679662)) (node (lf 7046832169) (lf 131955422757008) (lf 3244331) (lf 827488))) (node (node (lf 13624254603) (lf 7852171315) (lf 16242262243) (lf 3539307)) (node (lf 1220629) (lf 139101174472891) (lf 132506990739632) (lf 10469228572)) (node (lf 10551681742394114621454) (lf 50033081278475) (lf 139104597278908) (lf 131953610063926)) (node (lf 129205167055019) (lf 14564368595) (lf 3211577) (lf 136355548954736))) (node (node (lf 13758603405) (lf 100617327796375) (lf 62129453998121) (lf 3252619)) (node (lf 31337759301641) (lf 106115490054304) (lf 134156727894194) (lf 286750)) (node (lf 53328528777241) (lf 14027432139) (lf 3326217) (lf 12885540928)) (node (lf 26941189316623) (lf 1728663) (lf 3195205) (lf 26941189316623))))) (node (node (node (node (lf 286727) (lf 1360112928808026126) (lf 53332287234073) (lf 3162439)) (node (lf 43432789811215) (lf 1515577) (lf 16712016073) (lf 3449251)) (node (lf 84626873552489231146975240) (lf 680003) (lf 68727597867093) (lf 548894)) (node (lf 53328528744465) (lf 15906513101) (lf 3457297) (lf 131954281152576))) (node (node (lf 9597689991) (lf 11216124826914795094032) (lf 68725987057755) (lf 3342675)) (node (lf 88520417992845) (lf 16644571321) (lf 68727060930667) (lf 102264245534736)) (node (lf 50031738740763) (lf 1630279) (lf 2039929) (lf 786467)) (node (lf 1368103) (lf 62128917192783) (lf 3490079) (lf 16107044942))) (node (node (lf 1138699) (lf 92487031301390908245950482) (lf 53332287299617) (lf 3195235)) (node (lf 5570256915) (lf 35738222026805) (lf 1135039063399416012) (lf 12482723864)) (node (lf 121506840682651) (lf 15638012103) (lf 136904768684216) (lf 133052584837166)) (node (lf 58827831861259) (lf 12470512450370236071954) (lf 3457327) (lf 16912449632))) (node (node (lf 13624369291) (lf 7852236853) (lf 15638225095) (lf 3375473)) (node (lf 1237015) (lf 16980123837) (lf 7852679267) (lf 105563585773596)) (node (lf 1318945) (lf 99740291233316286277107722) (lf 3227907) (lf 12482797626)) (node (lf 1400973) (lf 16443449557) (lf 3522875) (lf 1400973)))) (node (node (node (lf 1204359) (lf 96768768688294) (lf 136354006204616) (lf 3162443)) (node (lf 25840603750407) (lf 66524816023607) (lf 59930564976683) (lf 3391869)) (node (lf 1269787) (lf 696387) (lf 139104933028083) (lf 827422)) (node (lf 10805805200) (lf 15906480269) (lf 3277077) (lf 639043))) (node (node (lf 10134610055) (lf 16174686383) (lf 68725987057749) (lf 3490139)) (node (lf 7674638247921714299016) (lf 1414163272303001626) (lf 13429788191944845590604) (lf 9664413712)) (node (lf 85232590957988797898440714) (lf 1630343) (lf 8121032793) (lf 16643981347)) (node (lf 11745419399) (lf 62128917192777) (lf 3227941) (lf 786522))) (node (node (lf 2885804043) (lf 133602945163411) (lf 1585320401323032608) (lf 3211625)) (node (lf 10403094675) (lf 68723570860061) (lf 1657386792527921200) (lf 786456)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 1711436585663037500) (lf 105565330604086)) (node (lf 12550791339) (lf 1744981) (lf 3326257) (lf 16643981413))) (node (node (lf 1207006483456303114) (lf 3825655831) (lf 15571108038) (lf 3506545)) (node (lf 30238247673863) (lf 35738222010417) (lf 7718199347) (lf 10469769244)) (node (lf 53328528793629) (lf 1679437) (lf 3350935) (lf 12483076154)) (node (lf 1941681) (lf 16443416725) (lf 3408193) (lf 1941681)))) (node (node (node (lf 2617319431) (lf 1450033) (lf 1558296054712647754) (lf 3408207)) (node (lf 96216999387271) (lf 66524816023605) (lf 1630361895557480490) (lf 3539325)) (node (lf 50029859676187) (lf 696397) (lf 138555110105330) (lf 16643981342)) (node (lf 352291) (lf 1504246261309063182) (lf 3522841) (lf 16107044931))) (node (node (lf 13355901063) (lf 12953460881) (lf 139103053717661) (lf 3375457)) (node (lf 1204243) (lf 103916399648923) (lf 16175177963) (lf 133050571571216)) (node (lf 102265051635858) (lf 7047028807) (lf 13872496542763149099064) (lf 105564793733166)) (node (lf 3825541159) (lf 132505178546321) (lf 3162407) (lf 16241279066))) (node (node (lf 9597722763) (lf 133053390676114) (lf 13060772240729089523746) (lf 3391851)) (node (lf 12013756563) (lf 11658900734477227950108) (lf 132507057660081) (lf 16241279000)) (node (lf 8117414157133615890572) (lf 50033081294923) (lf 139104664395965) (lf 12214599734)) (node (lf 15772115115) (lf 7852466261) (lf 3424567) (lf 136355146301546))) (node (node (lf 10537279629) (lf 101717107957927) (lf 1908841) (lf 3309941)) (node (lf 100065692762246) (lf 1441187618644951072) (lf 134706483585203) (lf 133051376877596)) (node (lf 35736342749201) (lf 7315529805) (lf 3547567) (lf 136351925076026)) (node (lf 1062952877965000844) (lf 1777815) (lf 3522881) (lf 1062952877965000844)))) (node (node (node (lf 4764852231) (lf 62126769446959) (lf 1558295504352788506) (lf 3211601)) (node (lf 26940249612303) (lf 136902151184567) (lf 1062978719843958954) (lf 9663922192)) (node (lf 32437673615379) (lf 1679561) (lf 991347) (lf 12482723875)) (node (lf 434217) (lf 53331750412365) (lf 3359007) (lf 737358))) (node (node (lf 40133852209159) (lf 1080969475564880016) (lf 138553297895580) (lf 3490145)) (node (lf 1812127763) (lf 103366643826842) (lf 139104396091597) (lf 245784)) (node (lf 33537051025429) (lf 7047028745) (lf 136904835801273) (lf 11677728814)) (node (lf 3825541129) (lf 131955422724240) (lf 3309867) (lf 15704342624))) (node (node (lf 10403045515) (lf 4094107701) (lf 827491) (lf 3244397)) (node (lf 29138736029715) (lf 12685107357) (lf 132506990543024) (lf 10469269532)) (node (lf 1288047087694594070) (lf 58829174300683) (lf 139104060407996) (lf 133053121708086)) (node (lf 129204361715851) (lf 14832804051) (lf 3359035) (lf 138554572243056))) (node (node (lf 1171471) (lf 101167352135846) (lf 13282160193960214593576) (lf 3277175)) (node (lf 48929945346057) (lf 106115489988768) (lf 134156727763122) (lf 11677319198)) (node (lf 35736342732817) (lf 14832738507) (lf 3178765) (lf 12885639232)) (node (lf 25841409253391) (lf 1630359) (lf 3227973) (lf 25841409253391))))) (node (node (node (node (lf 548871) (lf 97318524510351) (lf 66526963769369) (lf 3211591)) (node (lf 43433863553039) (lf 35737953558581) (lf 136905372803273) (lf 3187075)) (node (lf 84628054252200188107210772) (lf 811075) (lf 68727597867061) (lf 639006)) (node (lf 53330676293657) (lf 14027432077) (lf 3490065) (lf 133053792796736))) (node (node (lf 10134560903) (lf 11216124835161333628944) (lf 53332555816989) (lf 3359067)) (node (lf 114909770817679) (lf 1531963) (lf 68726792478797) (lf 105562780467216)) (node (lf 50031738707987) (lf 43435608825863) (lf 8121131113) (lf 15704342563)) (node (lf 10846928731713944436742) (lf 53331750412305) (lf 3522847) (lf 16241279054))) (node (node (lf 1006739467) (lf 92487031319405306755432466) (lf 1585320401323098192) (lf 3309923)) (node (lf 5570453523) (lf 35738222026781) (lf 1974385) (lf 12885426200)) (node (lf 103914654638221) (lf 13490512009) (lf 2072701) (lf 136351119769646)) (node (lf 10994520702000933650442) (lf 16309199059) (lf 3506479) (lf 15704342629))) (node (node (lf 13624500363) (lf 1499191) (lf 15638225063) (lf 3408241)) (node (lf 17044108140563) (lf 139101174472861) (lf 7852679251) (lf 10469531676)) (node (lf 18144022470681) (lf 129206375243915) (lf 3260675) (lf 12482887738)) (node (lf 1941675) (lf 14564368533) (lf 3326269) (lf 1941675)))) (node (node (node (lf 1204363) (lf 96768768688270) (lf 51133398278219) (lf 3244363)) (node (lf 43432789794823) (lf 31339772715033) (lf 1630362445917470794) (lf 3416479)) (node (lf 17044376608787) (lf 630857) (lf 136905641320661) (lf 15704342558)) (node (lf 12886220956) (lf 8707854109071898132620) (lf 3326229) (lf 737347))) (node (node (lf 11208351879) (lf 106114751783057) (lf 68725987057741) (lf 3539291)) (node (lf 7674638256168252850316) (lf 1414163272302936090) (lf 13429788193594314358860) (lf 9664462864)) (node (lf 102814874558611) (lf 1646665) (lf 8121032761) (lf 16912449571)) (node (lf 12282290311) (lf 62128917192721) (lf 3260709) (lf 827482))) (node (node (lf 5033287691) (lf 133603213598867) (lf 1585320401054597152) (lf 3309929)) (node (lf 12013707411) (lf 35738221977629) (lf 1657386792527724592) (lf 827416)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 1711436585662906428) (lf 12214362166)) (node (lf 11745452171) (lf 5973385299) (lf 3162419) (lf 16912449637))) (node (node (lf 9731940491) (lf 3691405335) (lf 15571108006) (lf 3539313)) (node (lf 10256632912558071889926) (lf 35738221944865) (lf 13651113095330339110962) (lf 10469810204)) (node (lf 18144022437905) (lf 5436448843) (lf 3449251) (lf 128655343566906)) (node (lf 1548429) (lf 1777875) (lf 3440961) (lf 1548429)))) (node (node (node (lf 4764803079) (lf 35737416622121) (lf 12765561280206010400794) (lf 3457359)) (node (lf 79174434898054) (lf 35737953443865) (lf 130307900334283) (lf 3383707)) (node (lf 50029725442067) (lf 827469) (lf 136355885498580) (lf 16912449566)) (node (lf 417827) (lf 1504246261309030414) (lf 3244315) (lf 16241279043))) (node (node (lf 13356032135) (lf 16174817457) (lf 139103053652125) (lf 3408225)) (node (lf 1543675923) (lf 102816351084699) (lf 139104127639757) (lf 136349106503696)) (node (lf 102265051635850) (lf 4899528713) (lf 136905641238745) (lf 11677491246)) (node (lf 7046766631) (lf 131955422757064) (lf 3211559) (lf 16643981402))) (node (node (lf 10403029131) (lf 3825639475) (lf 13060808269526108487714) (lf 3457387)) (node (lf 14161240211) (lf 12953559227) (lf 132506789224625) (lf 16643981336)) (node (lf 18144022454287) (lf 58829174317131) (lf 139104597410012) (lf 12214640694)) (node (lf 15771984011) (lf 5973385237) (lf 3506487) (lf 138554169589866))) (node (node (lf 112710479126669) (lf 101717107957911) (lf 66528037642313) (lf 3342709)) (node (lf 31337759301653) (lf 106115288670369) (lf 133605898215603) (lf 136349911810076)) (node (lf 53328528793617) (lf 5436448781) (lf 3383707) (lf 138550948364346)) (node (lf 1433647) (lf 14564253847) (lf 3547567) (lf 1433647)))) (node (node (node (lf 2617434119) (lf 62125695688721) (lf 1810525) (lf 3162451)) (node (lf 82209907356971112272592904) (lf 12886417590) (lf 129758144315562) (lf 9663963152)) (node (lf 50029859659795) (lf 1745097) (lf 991287) (lf 12885426211)) (node (lf 827433) (lf 62127843434573) (lf 3408159) (lf 786510))) (node (node (lf 40133852274697) (lf 1466419) (lf 138553297830044) (lf 3514795)) (node (lf 3422740499) (lf 103366643761306) (lf 16980517101) (lf 286744)) (node (lf 85837127537679366701088780) (lf 99135754527527676485877768) (lf 136905574121688) (lf 11677769774)) (node (lf 7046897705) (lf 1728595) (lf 3326251) (lf 16107044960))) (node (node (lf 11476787339) (lf 3825639445) (lf 860261) (lf 3309933)) (node (lf 10182981059645284720658) (lf 16980091067) (lf 132506722107568) (lf 95667980976156)) (node (lf 1288047087694594062) (lf 58829979607051) (lf 3162371) (lf 136351656640566)) (node (lf 129205167022219) (lf 16443416787) (lf 3391803) (lf 136355683172466))) (node (node (lf 17043571204107) (lf 101167352135830) (lf 13282196222757233557544) (lf 3309943)) (node (lf 48932092846103) (lf 106115221553312) (lf 133605831098546) (lf 12214255646)) (node (lf 53328528777233) (lf 15906480331) (lf 3195149) (lf 12885688384)) (node (lf 1360113478899417126) (lf 118761350283414) (lf 3260741) (lf 1360113478899417126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f96357821f0e79 0x1cd23f3c4610959 0x1a9a3f4c21f0446 0x1fa63f486a1043a) (w 0xc8a3f5c3a50725 0x1a5c2ce47ed8692 0x5743f7c5eb0b3b 0x1fce34b85ea8fe3)) (q (w 0x1f6c3df84070da5 0x1fde092815c8feb 0xbd42fac5750be9 0xbd42b985f28ff3) (w 0x1a1434147fb8b4a 0x1ff622c846c8d07 0x113a3ffc6970b81 0x167431a480182f2))) (q (q (w 0x1772402c1611007 0x201e31a85dd8d2e 0x9fa404c7f30b81 0xdec3f6480b850a) (w 0x203e34b8664901b 0x1b42408c38f0645 0x15d42d348138532 0x17f433d865c8b4f)) (q (w 0x161a256c31b095a 0x76c10945878c7e 0x20563ff86648cbb 0x1bca40bc21d05e9) (w 0x9fa40cc7b3084e 0x19ac2d1481b854a 0xb1c375481d8b8a 0x39413f481f85e2)))) (q (q (q (w 0x208e092815e9043 0x70c100482582f2 0x20a637e8701104f 0x20ae0bc81750d5d) (w 0x1ed2416c24f0021 0x173a417c51d08b2 0x68c12285a90d0e 0x20c601480428b9f)) (q (w 0x1ecc419c22d09b5 0x57a41ac4a3094a 0x3ac0b04837903a 0x79c2ac483982e6) (w 0x17742f5483b83c6 0xb2417882ab107b 0x12c426c483f82f2 0x15c42e282029083))) (q (q (w 0x584422c5a31087 0x21260d5846e908f 0x1cd43a6884b8902 0x13f2426c7890f0a) (w 0x1fbc0b0484f8a1a 0x1a3c31b485185e6 0x215622688538d1a 0x17cc42bc63f0c79)) (q (w 0xbcc42dc44d10b3 0x185e335861690bb 0x171c30cc63f0c31 0x15be2b785d490bf) (w 0x17b22eac8030899 0x1132430c68d0d1e 0x189a431c5730c7a 0x219e31a88658d2e))))) (q (q (q (q (w 0x177a434c5730bc5 0x21b62cf886b8d1e 0x1a2a434c8690c59 0x198c2d7486f90ca) (w 0x37e06f81a30b1a 0xbec2c6c1e905fd 0xc6c2b6860290e3 0x7b417e48738b66)) (q (w 0x83243ac2e50aba 0x216417948778356 0x17162b885c490f3 0x80a421c8430be1) (w 0x4d22e0c5770b82 0xab209ac137001e 0x15d43374137847e 0x147c3a8487b89a2))) (q (q (w 0x15d42e4487d8f52 0x22060e7820e90ff 0xb94441c22905f9 0x221e0d58282910b) (w 0x1692444c68f0d19 0x217438545a58ae6 0x17e418d485d8e06 0x1bfc28f87149117)) (q (w 0x68c2b685b2911b 0x16ce02e82128adb 0xaec06a82750022 0x150a447c1cd057e) (w 0x78415d48918a1a 0xaea449c2d705f2 0x83244ac2bd00c6 0x76c24f489783b6)))) (q (q (q (w 0x1e2428e87869133 0x1d3428f87889137 0x227e28f87c2913b 0x18f422688a18eaa) (w 0x143427d45738ae6 0x229622c849a9147 0x842453c84305e5 0x22ae11888a98356)) (q (w 0x18d4456c6970c25 0x18a2458c397115f 0x12043ee48b38d1e 0x22de30b85a2916b) (w 0x8dc17e48b9872e 0x22f60d584709177 0x1be245fc1ab0425 0x1dca460c2c9058e))) (q (q (w 0x1d22461c6f5058e 0x1f5a462c6df05a6 0x582463c6f105a6 0x16cc15f48c98ff6) (w 0x4543d645b383b2 0xba40a948cb8dda 0xd3c26f48cd886e 0x15c433448cf8692)) (q (w 0x19424f845a91a3 0x1f1421587ac91a7 0x7c424f48d58dda 0x1a5c32948d783c6) (w 0xb340e182ae91b3 0x237610d82f491b7 0x1332421c84305e9 0x203c32948df902a)))))) (q (q (q (q (q (w 0x1fce3f9865291c3 0xbc2471c2490579 0x17ac17848e590c2 0xbc441e82ac91cf) (w 0x23ae343855e91d3 0x23b60d180090b52 0x1372338c68f0ce1 0x202417948ef842a)) (q (w 0x157c00448f18402 0x194c248455f8ac2 0x222433345618aee 0x194e34785c28aef) (w 0xa3436b45df8bbe 0x20f415746678516 0x1dd40e18746907b 0x1cc4146873491e7))) (q (q (w 0x15d62ba85e491eb 0x12822f2c5dd0d15 0x128247bc06300ca 0x184a47cc05f00c2) (w 0x203e2688613901e 0x15c633485710be1 0x195a47dc28b0d99 0x17862f088fd8cd6)) (q (w 0x23fe0f181e9041d 0xaba480c1c30925 0x1a3c32a45e18bc2 0xb0c251855c9207) (w 0x241e24184d8920b 0x195240ac8150401 0xfa42ae46538ca6 0x17e4343861e8cab)))) (q (q (q (w 0x17e4343860c8c3f 0x156a1b0c31b06c2 0x86c359460d85b6 0x7dc10e89098e86) (w 0x24263f489089217 0x1e22486c4a50aa1 0x129426742918522 0x237e46f8202921f)) (q (w 0xc8a477c4a311dd 0x146429f491187ba 0x11d4280853e9227 0x172643d85c8922b) (w 0xc6c00488eb0bf1 0x23ae15182fa90f7 0xb0248bc24b0505 0xb5c15f49198496))) (q (q (w 0x21ce43981a29237 0x112a48ec3e50aad 0xc8421f487990f2 0xebc227443d887a) (w 0x247e31f866c887f 0x248612581d50581 0x83a491c3e909f1 0x200c2254925845e)) (q (w 0x1a3c2cf492782ba 0xd541ad887a9253 0xd2c1a084709257 0x24be0f88556925b) (w 0x145a498c2d305e1 0x22bc223493389ea 0x123a49ac3a5072a 0xd1c0214937894a))))) (q (q (q (q (w 0x120426f402b8056 0x18a64948628868f 0x24a6092841b0fee 0x24e61ac81150835) (w 0x137c49dc1ed09b1 0x24fe335862a927b 0x125420a86578cae 0x73c008494186b2)) (q (w 0xc8a4a2c1ad1287 0x251e46784db0982 0x57c401c803089d 0x252e04283a71293) (w 0x10a4a6c11302b9 0x9605980af004a 0x112a4a7c4250835 0x254e20c895190ce))) (q (q (w 0x133231ec91f0c79 0x146a48fc4790442 0x12d424449558972 0x255a4acc50f12af) (w 0x13ec1ed82750a86 0x255e191895909f2 0x494334893f0839 0x24841d287330996)) (q (w 0x1cec1df86fd0e7a 0x19a44aa84f88cd3 0xc7c24184850e86 0x11cc23a81b112ae) (w 0x19a6251845908da 0x1cd447a816505e1 0xafc16c814d0586 0x45439986df1242)))) (q (q (q (w 0x17b4313894f024a 0x1a34345868f0d2e 0x1d1c3a484250a96 0x143c28883ed07d2) (w 0x13e439e83230a02 0x19a41fc832b0dfa 0x19425187390e76 0x126c1a9836700b6)) (q (w 0x1b02313c4590942 0x22bc1c9466982e6 0xb0c15f468d889e 0x1a5e20483fe8d1f) (w 0x132a401c80302b9 0x75c31348f5874a 0x2486203844a8c4f 0x112a49fc3a50e85))) (q (q (w 0x79c25049578c6e 0x1cc24aec45912b7 0x1d1c008824d0a3e 0x125c27c84ff0a1e) (w 0x1b7a24bc62712ba 0x19a437e462785c2 0x257e20386c092bb 0x1b02301c6030635)) (q (w 0x11ba4b0c735030e 0x13e44ac846d006e 0x154224bc49708b2 0x61c178895990c2) (w 0xe6c22649638592 0x259e0ef882c92cb 0x24c2403c8070899 0x17624b4c6410bea))))))) (q (q (q (q (q (q (w 0x25a422545d98bee 0x25ae16682ac92d3 0x25b6265863d088d 0x1fac4b7c6130995) (w 0x2bc3504971874a 0x1f404e8165042a 0x25ce1d284ce813b 0x125e24b84bb0645)) (q (w 0x1b024bac8670899 0x1a1c2fc49778532 0x156a2fcc31b0c86 0xf1c191492f925e) (w 0xc6a24bc4970976 0x149c2a545fd8bfa 0x132c2bb854a92f3 0x25f6244846c92f7))) (q (q (w 0x14fa4bfc4750995 0x49439949818902 0x261628685569307 0x261e0e08353093d) (w 0x153a4c4c1250561 0x49420d498b8a02 0x1806300831a931b 0x11324c7c51b09f1)) (q (w 0x2144c8c395115e 0x26561d381771327 0x49408a86270e65 0x187e30f831a8c4f) (w 0x18b2458c8b1089d 0x19c1b4462d8c7e 0x266624d8499132f 0x1d224bbc9770e69)))) (q (q (q (w 0x266e20f84250aae 0x267619280e507fd 0x12644528321132d 0x153a4cbc49708b2) (w 0xb24155899f8bca 0x75417c87330e6a 0x14040e0853903c2 0x9340d849a1847e)) (q (w 0x268e23780370022 0x263c21289a108da 0x78c27c855d0e92 0x1cf445284ff00ce) (w 0x265c191873b06fa 0x265e24b84590932 0x57a4d0c48109b1 0xc941cb49a5810a))) (q (q (w 0x26a614582f4934f 0x2144d5c8b902bd 0x26be0328368935b 0x24224d8c29d0a85) (w 0x6540e4490985d6 0x11f622f847c8393 0xd92194c3010651 0xc0c1b143658606)) (q (w 0x72e0ca81ca86c7 0x142a23fc45f08fd 0x118c284450b88c6 0x91e0cb82468a13) (w 0x12ba122c1970489 0x118425544af88c2 0xf1618283c48957 0x69a0e3c195038d))))) (q (q (q (q (w 0x66422b41a78326 0x11560cc845488af 0x173a466c07b1199 0xc0c49545cf832e) (w 0x15a62b480089257 0x222b5c56b0011 0x159400445638ac6 0x262b380088acb)) (q (w 0x68a064c58b0191 0x16ac0d145678b52 0x16a62d681a28b17 0x68a2d5c5af0345) (w 0x17ec18d41a38b62 0xc6e2ff831a8b5b 0x148a19fc60b067d 0x19fc29145af8cfa))) (q (q (w 0x17ee34085228b63 0x164a291c6790a45 0x1a1406445938d0a 0xcfe342833e8193) (w 0x16622c2c66b0b09 0x17dc2c445998c7e 0x16562fb85948b13 0x190a2cdc5f70b35)) (q (w 0x1a1c30245f78d0e 0x16d634385b48bff 0x148a2dcc6870b71 0x1a2432245238d0e) (w 0x15fe344857e8c0b 0x162a2b1c6890ac5 0x1a242d6458b8d12 0x159633d85648b5b)))) (q (q (q (w 0x17f22d4c67b0b51 0x198c00445fd8cf6 0x16ae33185aa8013 0x184218dc6630635) (w 0x18cc311460b8c66 0x15a631985688c23 0x15ea300c6330c01 0x17a42c1457b8bd2)) (q (w 0x163e2f4858e8b07 0x17322dfc5e90b7d 0x17a42e945cd8bd2 0x179e2f485e68ba7) (w 0x115a2b5c5e90ad5 0xc1c22a4457860e 0x115e22e845688ab 0x24ca22ac45d08a9))) (q (q (w 0x18c46945e987be 0x18ce0bb894a8c47 0x185231fc1af04a1 0x46c4b546439166) (w 0x198e13b82508c8b 0x4ca335c38909b9 0xaf233cc2bd00c6 0x35c33dc2c103c6)) (q (w 0xaa615484928cfb 0x174233fc62902bd 0x69414045d18ad2 0x1a161ee89228d03) (w 0x1a1e27d83df09fd 0xe64344c8b702bd 0x248e314841c91a7 0x106a499c1f10ab5)))))) (q (q (q (q (q (w 0x10ac08d855110de 0x143c4c0494b859a 0x26ce17182fc92d7 0x24e24dac29905e1) (w 0x234426749b78856 0x26ee229848e9373 0x256417949bd91b2 0x115c2b5864892b3)) (q (w 0x27061618550937f 0x13f24e1c56b0c49 0x271e11f89c5877e 0x214344c6890729) (w 0x2141d486889393 0x2736240893c9397 0x2562405c23f1015 0x136426f84a3042a))) (q (q (w 0x240c24749598902 0x274616d855c939f 0x153a4e9c32d0021 0xf0c49549d59112) (w 0x2766192839293af 0x1d1a4edc5f505e1 0x273c30a49dd8a3a 0x277e25184dc939f)) (q (w 0x153c32284e90831 0x5743f782f093c3 0x132c309839293c7 0x279e25184ca93cb) (w 0xbc00849e98aae 0x12ac300865e93d7 0x27b610a84d08957 0x27be11b82d705f9)))) (q (q (q (w 0x19124f8c4a50995 0x10ac27684e7133e 0x19162ba8644933f 0x136a4f9c513125d) (w 0x4944d249f5896a 0xa14280854293ef 0x10ac08d89e093f3 0xbd42b884d093c3)) (q (w 0x454215841893f7 0x54406680e293fb 0x24cc4cd49ff82aa 0xc8c2888a01883e) (w 0xf1400e89c29407 0x106c1ca81c5018a 0x12541c98733082a 0x1d04229824b06b2))) (q (q (w 0xf1c4cb84f909fa 0x219446c851f0e62 0x280c2238635115a 0x1cdc19183cd0a22) (w 0xe943a287470e32 0x267440141c58e86 0x13c431383a50d1a 0x123c25185570aba)) (q (w 0x18d44be88d908a6 0x19a4346844f064a 0xd643a183a50dfa 0xf124cec73b083e) (w 0x182431283290622 0x7402580c50ad6 0x270e3f584150836 0x24d431a88ad10ca))))) (q (q (q (q (w 0x1cdc1ac899d088e 0x1d0c1d287450e32 0xd9c4e9499d8e76 0x11641e4849912fa) (w 0x26743a08497132e 0x1ce439d81c50e8a 0x106c31386fc933b 0x157417486de9407)) (q (w 0x26ea502c41f084e 0xba42ae49bb8946 0x1b7c20f84bd140f 0xa644ed4a09884e) (w 0x1cd4360865b030e 0xb0c1738453091e 0x266c2ad84f90946 0x28241918511078e))) (q (q (w 0x276e20f84270dbe 0x280a505c1e909b9 0x280e223863510ca 0x280e501839b1415) (w 0x18d443289390df9 0x1a840c083a70892 0x1b7c11b82390e6a 0x15741c1843709ba)) (q (w 0x11261ac84bd1406 0xf12506ca030ab1 0xe841ce861f8c3e 0x105420d8447018a) (w 0x123c32c862d10ae 0x13e42298a0d0946 0xc8c1e68511078e 0x1cfc1ac89db0892)))) (q (q (q (w 0x1572224c7450e6e 0x12641a9837d1406 0xf1c1918a0508b2 0x11243a08497132e) (w 0x1052224c7450e8e 0x11244ce4a0386b2 0x11263a4873b0e72 0x1fac4cec01d0651)) (q (w 0x111a502c3a5072a 0x8ec4b04a0d90ae 0xe9c26e86a112c3 0x283e223844b0736) (w 0x1d1c39e851d0891 0x742b586088893 0x28141e1804b1423 0x105420d87eb072a))) (q (q (w 0x10dc1914a13874a 0x28562ae8435886a 0x5e436f873505ce 0x285436f4a1782da) (w 0x1052313c1150c4e 0x11641df849906a6 0x7a42ae4a15932e 0x1cf44af84489433)) (q (w 0x3142b544498e8e 0x14400e8a1b8c12 0x1fac20a841b143b 0xd642498935140a) (w 0x125c4b6874108ee 0xe9438c87370946 0x287e31386fc88ef 0x714510c3210819)))))))) (q (q (q (q (q (q (q (w 0x1d1c39e84010a3a 0x115c4e741c58e92 0x18043038647140a 0xd6434649cf8b5a) (w 0x7160e28738940b 0x103448ec3e31239 0x287e50f841a9447 0x111c512c63510ca)) (q (w 0x1d2425f8a22944f 0x71639d8449038a 0x152a224c18705e1 0x120c2364a239112) (w 0x257c3a34a298656 0x28ae11d82fc92bf 0x1cd435086df05ce 0x5940c3818502f6))) (q (q (w 0x28be195846c945b 0x28a2518c31d1331 0x3141e24a3388b2 0x13741a584da946b) (w 0x28e65198496946f 0x115c1e286110c8d 0x253c20a848f018a 0x152c345886511b2)) (q (w 0xcb40d784728c23 0xd9c1e480111477 0x28cc24c8999132e 0xbd439a4a3d88b2) (w 0x105251fc2150476 0xe4a51ac94f146a 0x1a824cec395133a 0x11141d384dd147e)))) (q (q (q (w 0x17d430b899d0736 0x188451a862f0c56 0x129c2d6831b0c0e 0xd6439b873f0c22) (w 0x28d610a82f4888b 0x106c3f58a1d1339 0xd642498935082a 0xcac23a87fd0e82)) (q (w 0x128c23b896d065e 0x11de1d287190e6e 0x287622c8a311429 0x1d041ac89c31269) (w 0x219446c8477143a 0xe942238635115a 0x1d143a387190e6e 0x137a23bc95f13ba))) (q (q (w 0x12f43a449c38476 0xf341e883230a96 0x28b43604a1d8946 0x28c651c8a3c945b) (w 0x12c00e80c5137d 0xe5420d8415091e 0x22b443288d90726 0x26fe1ac84470c6a)) (q (w 0x23642478453131d 0x2874191868b097a 0x3141df861f079a 0x1cdc39f841b082a) (w 0x152a50ec4a30e8a 0x191c0e286010a0a 0x23f4345848f08ae 0x1cfc50e862b10ca))))) (q (q (q (q (w 0x28c43a087470e6e 0x112a282c4a30e8a 0x123c32c885712ba 0xe742828a2908a6) (w 0x1cdc25189bf0742 0x1d041ac895f0e32 0x1d1c28f87311462 0x27743a284770e86)) (q (w 0xf14188899c8a0b 0x242b186210c0e 0x1054025801d018a 0x21941c983950836) (w 0xc462238635115a 0x11d411d89770a69 0x1a0c3a384d909ba 0x187c1e88a0f0c72))) (q (q (w 0x1cfc20d8415018a 0x28c43a083590e6e 0x1372323c7450e62 0x25dc17a495d92c2) (w 0x219432349618e6a 0x1a844ae844b0c6a 0xe6c1d0839d074e 0x1d041ac85050622)) (q (w 0x1d0c28f87311462 0x1c6439b895f08ee 0x11de4ee87450e8e 0x13e2282c4590931) (w 0x28a44ed4647878e 0x1d041ac848f08a6 0x10943a484a31472 0x191e288864692bb)))) (q (q (q (w 0x137c10a823b12c1 0x110c35089db0906 0x10943a4839b074e 0x1cc4518874106b2) (w 0x257432d85f50a3e 0x1d1c4ee874508ee 0x110c516844e8887 0x257c4ae865910ae)) (q (w 0x1d1c23b84250e92 0x107c50389dd0e8a 0x10943a484270dbe 0x19944bf444388ee) (w 0x26743a088ad0ffa 0x181c1d28745139e 0x257639b873f0b5a 0x25741ac84b90e81))) (q (q (w 0x714251832f0656 0x1d24210842313ba 0x110c3a18477084a 0x109c3a486df140e) (w 0x71623b841f084a 0xe4c02780190ad5 0x62c17e404f872e 0x17f431884328887)) (q (w 0x11de1c080aa8867 0xca20e2c1c50e75 0x15b432846318002 0x257e429844a92bb) (w 0x216422549618a9e 0x14124bfc2f112ef 0x26fe22c895b92b6 0xd16239834508dd)))))) (q (q (q (q (q (w 0xafa4e7c1af122d 0xdf44cc49db85b6 0xb024eec4590a0a 0xc745104a0f84a6) (w 0x28862ea815c943b 0x21061a4834f1081 0x77c516c131057d 0x11d4192846c9463)) (q (w 0x19f606c867c9473 0xafa51ec2c30a9d 0x290616b8a3f83aa 0x290e2cf88b313f9) (w 0x9f20e2c1c50e79 0x15b433b4a458496 0x3a404588ec948f 0x57c167822101ce))) (q (q (w 0x169c17882f502ba 0xc7c4894a498bea 0xa1428085409497 0x17d444482f10a9e) (w 0xe6c22686410c6e 0x133a4acc48112b2 0xbe2526c3950c26 0x8ec26e4a4f853a)) (q (w 0xde01b81b094a3 0x11b22abc4bd0aad 0xa0a01bc46f006e 0x10042a14a5384aa) (w 0x136411c83b894ab 0x121c1914a5789b6 0x102c204832294b3 0x28be2428a2e94b7)))) (q (q (q (w 0x12044c083e91225 0xf8c1c187ec94bb 0xc7c24389128fdb 0x2986242891294bf) (w 0x12042ae81e909b5 0x235c2ae4a638962 0x8dc39a4a658972 0xa1451b821505ea)) (q (w 0x28c07e816094cf 0x29a616482f081fb 0x27a2535c2c905e5 0x15724f4c4750a6e) (w 0x3d2536c4b905be 0x3541294a6f8066 0x244a129c2bb057e 0x71a538c31f0696))) (q (q (w 0x11b2539c5670b72 0x238c0084a7588ea 0x29de124828291c7 0x12d452b4a7981e2) (w 0x120452f89130642 0x24542654a5f838a 0x222431d88d10a96 0xefc34b49158c6e)) (q (w 0x1a5e0ae841901ca 0x3c41618a310021 0x139c1ff854f01e6 0x29ee2908731077e) (w 0x49439982dd147d 0x1a5c08681150dbe 0x7540fa469788ca 0x2424399821500ea))))) (q (q (q (q (w 0xb0c16488c505ea 0xa1414e854f0e6a 0x1a5c29f85450a02 0xc8a34bc6fd0e92) (w 0x7144cc869714c2 0x29ec39946978e76 0x45409283250dbe 0x109420a841b0fd6)) (q (w 0x222431a8865115a 0xefc1ff48c58c6e 0x29860ae841901ca 0x298409281d50e65) (w 0xd4c24f849908ca 0x1a5c1908913118a 0x219444489150946 0x18d431b85f50b4e))) (q (q (w 0x1cc4212844d0c82 0x7143a183a50a42 0x1d143a4873b0dfa 0x1cf437e8a5f0cd2) (w 0x231625c8a068d2f 0x624226885914cd 0xed411b86a10e6a 0x15141cd838314ae)) (q (w 0x120426d84d9083e 0x71439e84b114c6 0x109c46286de94bf 0x292436f4a63883e) (w 0x1cfc1918627086e 0xb0c2ae87190e6e 0x2982524c5f505e2 0xcbc1958a130826)))) (q (q (q (w 0xa74524873494cf 0x14fc2a28513050a 0x12642c8846501de 0x22c04783530012) (w 0x5740af8a610836 0x1cdc1e18a670c4e 0x22b432085a70e32 0x113425c863510ca)) (q (w 0x1cec53186fd0cd2 0xe943a285210e62 0x1a5c52f87430e7a 0x75424f4a49838a) (w 0x4941a9873314c3 0x12e45248419082a 0x19a4226863510ca 0x1d0c1d28a630dfa))) (q (q (w 0x1a5c39e873b14be 0x139446c89368d2f 0x1294265897b0cca 0x11d42408743074a) (w 0x1d041ac8745038a 0x218a272c73b084a 0x152c26f86930736 0x218e25184c503da)) (q (w 0x1294524c9150899 0x218c52b8743074a 0xa743608735030e 0x1cc418f83210a02) (w 0x1484489853f0a8a 0x10943a08745038a 0x1cf43a484e50e76 0x260c37e48638d2e))))))) (q (q (q (q (q (q (w 0x70420e810d057e 0x2364247849309d6 0x128c265866510ca 0xe943a2874106b2) (w 0x1b7c174855d0e86 0x120423a841f084e 0x22b44328a129307 0x132c4b686650666)) (q (w 0xcce1d2835912e2 0x25c630a88b3143d 0x18dc2268a170df9 0xccc2518a1f1166) (w 0x12143a183a51306 0x1c6439b84750902 0x1a5c3a083590e8a 0x714431873d0e76))) (q (q (w 0x11b41cd89d88667 0x130c2ae498389b2 0xba4517832313b3 0x109c36f853f0a26) (w 0x1a5c22d873b083e 0xccc0e288630e7a 0x130c4b88982942f 0x25c629f85130646)) (q (w 0x1d0c1d28a250899 0x1cd4261818712e2 0x28bc14e83230d82 0x151428985210e62) (w 0xd6422d87450a7e 0x1cf439d86970e82 0x285c19981c510c6 0x1a5e1e089d68667)))) (q (q (q (w 0x55c0ac82ed0211 0xb0c17c86fd0e6a 0x284c27383370a9e 0x24d44a784150726) (w 0x19042ca87190e6e 0x222431a8865115a 0x10941d284470c6e 0x119c1404109842a)) (q (w 0xd4c1fa849902b3 0x128c46884d10212 0xe94223896d0c76 0x14f427284810e86) (w 0x1cec212840108ea 0x1d1436085210e62 0x137a084c333038a 0x1d0c35084e58472))) (q (q (w 0x218e1cd83a5074e 0x153c1618a3111c5 0x43427386df0e66 0x116c0d78115024a) (w 0x11c437e894f082a 0x148439883f308da 0x222431a88650e8a 0x100421284470c6e)) (q (w 0xc9c23d833e929f 0x15942fe85a9007a 0xac416581c90b76 0xf0c27684130a9e) (w 0x1cdc39f84e70782 0xf61ad83590e32 0x2702193c2c910f1 0xcfe24f82bf0946))))) (q (q (q (q (w 0x152c39984a314c1 0x1d041a984e7007a 0x75419f403d86b2 0xcfe08681250e66) (w 0x1a843a183b309c9 0xcfc20c89a5007a 0xd643a086fd02e6 0x2194444894f06a6)) (q (w 0x18dc31c85a70aea 0x218c22386410c6a 0x296c1b686c10212 0x10043a2873b084a) (w 0x289a01ec1c50666 0x23444f4841f0712 0x1d0c1d2844f0c76 0x102c52d84010902))) (q (q (w 0xcfe433841a8213 0x12dc3138a630896 0x19a4084846d08b6 0x100439d83f30dfa) (w 0x296c39e803d0e92 0x42619981c50816 0x2b20acc53d02b1 0x75c0f287ed0132)) (q (w 0x20c40d78a6503c2 0x18cc350815908e2 0xfcc1fa86fd0c4e 0x1d0425b8499093e) (w 0x102c084835306b2 0x1d14290873114b6 0x1d2419984010e76 0xf60e2873d007a)))) (q (q (q (w 0x22cc1d28637088d 0x125c2408a150e86 0xd3c20084250213 0xfc44cb43338e76) (w 0x10521e0c7fd0686 0xccc1e043f190ca 0x1132199c1c5007a 0x18dc1ca84d1013a)) (q (w 0xe041bd861711a2 0xd4c4cc862b1166 0x26fc24b8a15074a 0x116424084850e86) (w 0x27623a8749084a 0x712209c39b09b9 0x153a04ec03d013a 0x75415d447b91ca))) (q (q (w 0xb0c16487330496 0x1cd4360818708f6 0xda272c285053a 0x151428084e508b2) (w 0x714212809d0a7e 0x1cec3a48333007a 0x266c084409d8e7a 0xf04200834f092e)) (q (w 0x27744c241098a1a 0x42429f8485092e 0x1ff2084c50d0e7a 0x14fa199c343069e) (w 0x42439d43c1890a 0x2760e2803d013a 0x1cdc1888481127d 0x12944b641098e32)))))) (q (q (q (q (q (w 0x12043a14497874a 0x71423a849709cb 0x16ee21284010e82 0x1c6439b88630621) (w 0x1382188c03d09c6 0xd6418844e18472 0x109420086278e82 0xb244ac45bb8b76)) (q (w 0x2742dd87488cd3 0x280408445bb8e7a 0xbc442c844e8213 0xb9c1d28735030e) (w 0x156c36f87430586 0xa1420f84271412 0x1b0408485410622 0x1d041ac84e314b6))) (q (q (w 0xf40e2850d0802 0x42604e873d0b76 0xe5420d81570df9 0x113433288ad10ca) (w 0xe9425289150996 0x714272842506b2 0x10520abc4750e82 0x1a2c3088865079e)) (q (w 0x129448a854b088e 0xc462128359074a 0x16ee3a484250c4d 0x100c30884a30889) (w 0xd6401e84e3080a 0xa142dd86c1084a 0x140418887430a8a 0x1d043a481570a7e)))) (q (q (q (w 0x55e0e2803d09c6 0x219446889e7143d 0xc461d286350c76 0x1b7c17281810e69) (w 0x26f4342444585d2 0xe2426583230cca 0x11142ad85590946 0xe942428311089a)) (q (w 0x143429f847506b2 0x1d0427281c5007a 0xf40ab850d0a7e 0x55c2868a01038a) (w 0x1cf40e2803d0212 0x3ac0ae403d813a 0x4262fc8456813b 0x113a0abc8570cb1))) (q (q (w 0x38c0a941c590ae 0x111612582bc8623 0x27c201ec03d0e75 0x235c15f44e5874a) (w 0x12fc2ac45bb83aa 0x184616b82f88bf3 0x1372313c2cd13c1 0xc8a350c4b50472)) (q (w 0x18f426746c193e6 0x1c6618f843a8dbf 0x57a399c2210ad9 0x854266473d821a) (w 0x1cfe2a082f908ea 0x14223a0c29d05f5 0x1fda33ac6010cea 0x291c28447438b4e))))) (q (q (q (q (w 0x9941ea86748e93 0x15442a583ab04cb 0xf1c28784f890c7 0x1544132854a91cb) (w 0x210448e832284cb 0x1fe432048418962 0x247611b84dc8ff3 0x106c0b1c62902c5)) (q (w 0xdf4488493f824a 0x253e0e084949223 0x113a4b8c23f09f5 0xf2a4c1c4cb0c7a) (w 0xd3c4be499787b6 0x18f4268499b88da 0x27061d7843f137b 0xaba4ebc82d0579))) (q (q (w 0xf439c486990d2 0x1ce60758928807b 0x15624f0c67f136d 0xf9428c49e783da) (w 0xebc36f843e93d3 0x1b7e4de844e887f 0x10624f8c34f0911 0x11d426849f38236)) (q (w 0x282622c897c9403 0xc9a509c1ad0421 0x76415f4327884a 0x97c05d80de942b) (w 0x10640dc810107ae 0x219417882f30282 0x190431a85f50b36 0x10c44b440df858e)))) (q (q (q (w 0xb4c218887887af 0x285e14c875e92d3 0x29aa50fc8ad072d 0x842512c42510b6) (w 0x15c44874a27845e 0x11f623e8534948f 0x295e203829912fd 0x15aa404c8090401)) (q (w 0xbc252fc11d0242 0x153a530c29505a2 0x98616882f104c2 0x29aa531c2170acd) (w 0x15a241ec2c9107a 0x105a533c11f0246 0x12ba20bc44d10ce 0xa4c17844af86ea))) (q (q (w 0x85c0d14a7b858a 0xbc10481b094fb 0x2a06213895294ff 0x13e253ac45314e9) (w 0x8421edc3e507b6 0x8cc1074a83812a 0x2a1e0ed82be950b 0x2a26092833f088d)) (q (w 0x2a2e23384d70421 0x84a546c22d041d 0x842547c21103c2 0x59417e4a918466) (w 0x112c43384149527 0x126c1bf8368952b 0x22bc1ca4a978942 0x26ce11a89b29533))))))))) (q (q (q (q (q (q (q (q (w 0x2aa54dc24f0579 0x3340aa4a9d8056 0xd4401240cd82a2 0x14cc2a54a9f8166) (w 0xafc06a82ba8a67 0x5340f7814e9543 0x2a9608a815e9547 0x24320bfc17f0db5)) (q (w 0x179616688db0bca 0x1252553c1a50405 0x79c10745e18bc2 0x17241014aa989aa) (w 0x243c0e188148b93 0x2aae1bd83b8902b 0x13fa556c0d30021 0x7645074aaf84a2))) (q (q (w 0x88c5238a6a941f 0x2ac60d58280948f 0x11ca559c1e709b5 0x177c1574ab58362) (w 0x23ee47d87548bbf 0x114255bc32b0645 0x10ea228c90f0c7a 0x2ae62ad85590712)) (q (w 0x1a9255dc4310bc9 0x8744d44abd843e 0x2afe11b86109353 0x2b06017803108e5) (w 0x11ba561c2c311e1 0x16dc0d34ac58902 0xdfc2504ac78ac6 0xea44d64ac98936)))) (q (q (q (w 0x26b63b386a50e02 0x2b2e04380910d39 0x2b2c38380830d55 0x2b3e1d484d0959b) (w 0x113a4c1c3a51305 0x2b461d28a999532 0x1dfc38181770d4d 0x1c1c08986e895a7)) (q (w 0x10c42254ad58ece 0x2b6607588c895af 0xc8a56dc4b50935 0x20ac5694add91ca) (w 0xafa56fc1650166 0x128424d81f1135e 0x36412881d51592 0xe52250c4fb09f2))) (q (q (w 0x8743bd49af874a 0x2b8626584cd074a 0x2b8e24d81f1057d 0x2b963bd80910e05) (w 0x2b9e0e385690b79 0x2ba635a822f0f0d 0xe52575c1e30419 0x2bbe20d8aed8c86)) (q (w 0x83c106805d13d5 0x2bc615f8aa113d7 0x184c1ca4af3839a 0xfa428b4af5921e) (w 0x8b44f54af78ab2 0x13ec343851a95f3 0x2bf61ac877c95f7 0x26461d383591321))))) (q (q (q (q (w 0xb7c25c8af714d9 0x2bfe16f825295ef 0x126a28bc6550a2d 0x2c060e886558972) (w 0x1e9228ac5170a29 0x1be228bc3a7075e 0x1aea581c425084e 0x1b2a582c6f7080e)) (q (w 0x2042583c7b7080e 0x109c3714811877a 0x22b41ca4b098ed6 0x15b432484569617) (w 0x2c3e1ac8392961b 0x1ac2588c3590729 0x6a41414b138456 0x1bac21887b8962b))) (q (q (w 0x14342ac4b179606 0x2c6e253854a9633 0x271258ec1db152d 0x2c5c46a49c58a02) (w 0x2c5e252870e91ab 0xeda509cac11425 0x134e1c2834b09a6 0x2c7e01680330421)) (q (w 0x109c38b8a070db5 0x2c7c5564b21884a 0x10d41c1843a9647 0x7b45794b2587d2) (w 0x2b6a594c1f1164f 0xc741de4b2b83a2 0xc841dc43bb8776 0x79c0f6820c877b)))) (q (q (q (w 0x2cbe1d2844c965b 0xbe2549c2151525 0x12fc26c4b3185b6 0x12fc11b8a369667) (w 0x159a59ac1890e06 0x5c194825d0bfe 0xe5c17a82f3037a 0x161c30c85eb0146)) (q (w 0x2b3410185c70ffe 0x120c599839b0e0e 0x69438686fb065e 0x12fc48341bd8d3a) (w 0x1bf40de87028b0f 0x2cd410a822d046e 0xed434e8471146e 0x12fc2c3834b0682))) (q (q (w 0x1564592855c837b 0x9a427685ce8683 0xab40dc825f0176 0x15d44a982f10282) (w 0x190406f85f50b36 0x109c08d844d10ba 0x1c2c0c0870d0df6 0x120426d40bb8e06)) (q (w 0x1b6c05d870881bf 0xb7c17482e50e02 0x12fc1cd83410586 0x97e25f8a0a8177) (w 0x2b344c842698176 0x127c0be870f0e0e 0x78434e86fd0e06 0x137411c822d046e)))))) (q (q (q (q (q (w 0x1c2c38486db06fa 0x107c1f484350646 0x2ec13485590aba 0x6f438540bb897e) (w 0x1f410740bb8176 0x6f629086fe82fb 0x61c35e42698e26 0x21761ac841a8b0f)) (q (w 0x27c24c8c3b50645 0x12c157453d8a7a 0x70c3ff85dd0402 0x282e0e1849093e3) (w 0x1af2592c4250e11 0x1b6a599c6db02f6 0x252c0f981f102a6 0x223259ac7170946))) (q (q (w 0x2cde03389d3049a 0x2ce619683c90021 0x11640338b3709fe 0x2ca4125803680cf) (w 0x2b6c2448b350e02 0xc8c34386850936 0x13e41f684591592 0xda403283c70c8e)) (q (w 0x2b2419583230e12 0x19e22c835300ce 0x256a59ac1e70a09 0x2b2033c45900ce) (w 0x8140ff8acd042a 0x2cde126801092b7 0x1fac36d86450c35 0x354067870b02a6)))) (q (q (q (w 0x8fc38383250022 0xd414082508c8b 0x11a429c8645001a 0x7540e887011346) (w 0x1c244d0871103c6 0xdec1be837f0702 0xc8c5648b3506a6 0x116427f80670a1e)) (q (w 0xd638b8b390656 0x116401a8b3909f1 0x12e441d88a4806b 0xfe427c437f8a1a) (w 0x9d42a2464588b2 0xc8c1a18485068a 0x75c56486450a1e 0x1164033837f006a))) (q (q (w 0x121459480368c8b 0x259c24d8ac90646 0x2c22c850f04a2 0x19c1bf8035001e) (w 0x116432284a10c8a 0x1a1c5648ab68943 0xd40eb84590942 0x4201ac06706fe)) (q (w 0xdfe06c80678c7e 0x10544ad887f0c5d 0x445908ac10052 0xdec38483c90e16) (w 0x146c24283231222 0xefc1bf84fb0d0e 0xd4c0eb81c1034a 0x1bf40f281e70a0a))))) (q (q (q (q (w 0x11cc2a381d503a2 0xdfe01a87fd08b2 0x19c006824d1569 0x107c2ae406788e6) (w 0x14161e484fe8943 0x7540eb81d100ce 0x223231fc03508b2 0x143431f8011035e)) (q (w 0x13ec27f837f0e2e 0x75c0e881d500ce 0xdfe01a845908e6 0x94231fc4590caa) (w 0x237a322c1ab1652 0x2b434e8acd043e 0x1ff423a806711f2 0x128c01a8473034a))) (q (q (w 0x1bf422c837f0936 0x19c125888c80cf 0xd4428d84fb0c8a 0x11cc244831f0696) (w 0x7b438880350ffa 0xdfc24d863f03e6 0x121456e406788b2 0xdfc56480350ffa)) (q (w 0xdfc56d806708b2 0xdfc56d406788b2 0x143c504463f88b2 0x12141914645863e) (w 0x12e4322898f11bf 0xd43fe80d909f2 0x11641bf8ac90936 0x2552033c63f00ce)))) (q (q (q (w 0x13ec3438323090a 0xdfc24d8ac900ce 0xd622c80350ffa 0x9f2033c0650271) (w 0xa742a2437f853a 0x13d406c82548c7f 0x24461ac87d68c8b 0x255611482e505f1)) (q (w 0x9524adc05f0419 0x268e140827d01a6 0x1c3a4adc95b0421 0x20a41008395130e) (w 0x1a743838acd074e 0x120444646fd8dfa 0x2ade01a87129413 0x59c04e4adb8a3a))) (q (q (w 0xafc0ec8aac813b 0x1c0d34add857a 0x192c32685b50b5a 0x1e22f81b708fe) (w 0x20ac34e81890e15 0x1d6c1d287508c97 0x2c8604887509057 0x113a594c3a51291)) (q (w 0x192c5694b35874a 0x2b4e0798b148c97 0x19d230fc3050c3d 0x654573467588c6) (w 0x25a60c0896895cf 0x267a507c00f141d 0x61c52b499f859a 0x2c56151861094af))))))) (q (q (q (q (q (q (w 0x11ea59cc1a914a5 0x215c2254b3b85a6 0x1eac1d386b8967b 0x2d060f3820c967f) (w 0xda25a1c3591295 0x78c43b4b4586f6 0x250e1268942968f 0x28125a4c4a50921)) (q (w 0xd142444a05874a 0xe943854b4b88de 0x2d3e0f782fc969b 0x1e7a4aec95d08fd) (w 0x1af25a8c6af0752 0x6ac13e4b53830a 0x2d5e1ac841c96ab 0x4ca5acc3590929))) (q (q (w 0x7441064b5b81a2 0xd461a8804296bb 0x4ca5afc0d10579 0xaf415d867d03a6) (w 0x2d8e1258afa96c3 0x2c2a32bc6570929 0x2d8427e4b6586b2 0x12fc2ae4b618496)) (q (w 0x12fc28a85f896cf 0x2dae0f382ba96d3 0x14625b6c2290c21 0xea43d34b6f87be) (w 0x10ac3db4b718d6a 0x1940994b738dee 0x1d625bacaa1057e 0x226625184a51132)))) (q (q (q (w 0x15aa5bbc1db15e1 0x15aa087c111021e 0x262c2a1411181d2 0x24342bb890e9317) (w 0x2de616e82be8aef 0xaea5bdc0950425 0x4bc15c4b7d8496 0x2914019827e8573)) (q (w 0x18f44874b7f8496 0x14542ac4b81889a 0x7545be8af69707 0xb0c15d4b8585ae) (w 0x2e261968470970f 0x2e2e1a583490a89 0x23fa28cc24b0a31 0x84a5c6c2c100ba))) (q (q (w 0x2e3415d4b8f8352 0x2e460f4895a971b 0x1a725c9c1ed1705 0x3c413f4b95843e) (w 0x10644e2854e972f 0x1c3c1ac8706938b 0x2e6e07982809733 0x15125cec0350e1d)) (q (w 0x25a5cfc54113d2 0x7c455482fd014e 0x8dc26f800f09b6 0xcc14f81b101ea) (w 0xff42a2847104f2 0x150a554c48107ea 0x19f427e4ba1853e 0x2e8e0e68aa08cfb))))) (q (q (q (q (w 0x208c5d2c1130dd5 0x12042a04ba782be 0x123c32982029753 0xb9411b82f88ca7) (w 0x70c08986f09757 0x167c43582ab055a 0x14342a04bad974e 0x1e7c1ac87ac975f)) (q (w 0x2e960928ba49763 0xaea5d9c3591251 0xb6c2ac4bb585b6 0x2ee62408036976f) (w 0x425ddc1c10419 0x8dc26d4bbd92b6 0x2eac2ac8539177f 0x1d525e0c4bf05ca))) (q (q (w 0x14843af4bc38a42 0x147c3ae4bc58fbe 0x1f0a5e2cbc50a3a 0x2f263e08bc78a3a) (w 0x2f2e08d81250db5 0x2f363da851d0f6d 0x1d425e7c1150dc5 0x1aba5e8c7591622)) (q (w 0x208a5e9c16f02e6 0x1f025eac201103a 0x217c1ca4bd78a3a 0x20c5ea485f8402) (w 0x2f6e59e85c697b3 0x2f625eec51d0de9 0x20125efc1c302ee 0xe625f0cb2f0122)))) (q (q (q (w 0x75432a4be38122 0x2f9610e82f28cab 0xbc25f3c1710d99 0x11fa5f4c28b02e2) (w 0x2443cf41b7836e 0x2fb6048884697d7 0x23225f7cbe70efd 0x19da5f8c21b0106)) (q (w 0x96c12285090ba6 0x112c2808a54848b 0x1fa43c2425b8a9e 0x3c12845099216) (w 0x19de11782fc8ba7 0x1fa615d82750419 0xbf2485c24b09f9 0x12c45284bf3846a))) (q (q (w 0x21a6434841a97eb 0x57a5fbc1ab1659 0x2f625fcc1250106 0x17d42244bd98386) (w 0x2ff6216860097f7 0x15b25ffc2990891 0x7042494c0185a2 0x13602681ca9807)) (q (w 0x3016217842d0c05 0x80a4b8c50112e1 0x2ff2026c1ff009a 0x138c4d14bfd885e) (w 0x140c2838b0c980f 0x80400d81a68a07 0xcec227401b83fe 0x111a586c3ad0996)))))) (q (q (q (q (q (w 0x2ff42a545338a66 0x10b41d283609813 0x2e321b0c425085e 0x2c341b04b8d83b2) (w 0x234442b890d121e 0x17b42f885f31112 0x26321b0c4a505e6 0x16d400d4c0b86a6)) (q (w 0x1ccc304401b8ace 0x12b61bc84ac981b 0x1132264c4c90921 0x15ac6024c0f884a) (w 0x304e30483289823 0x2440af4c158ad6 0x1a4c2988b3c982f 0x25fa60cc54f08f6))) (q (q (w 0x14ae60c852b0a52 0xbca4bfc23f107d 0x37a477c55111de 0x88c5674c1983ce) (w 0x24960e089249837 0x271644488b31389 0x27a60ec07d0421 0x18d45974c1f8072)) (q (w 0x303e1d78c0e9843 0x2dc00c833910f5 0x153c1bb804707b2 0x57c0ae844b089a) (w 0x215c34581430282 0x178c2ee85990b4a 0xb340898431055a 0x2de1178442808f)))) (q (q (q (w 0x50e09284251441 0x10d21bbc85b05e9 0xf6625f855d146e 0x133c22684a30941) (w 0x17c42f988d110ae 0x166631489388943 0x109c4f9487b934a 0x309625880de9847)) (q (w 0x1372613c50d0ab5 0x18c41b24c2992ca 0x233c1c4832286cb 0x10942a7463189ba) (w 0x30b625e83229857 0x241a59ecb3d0cb1 0x854101492d925a 0x2340448568985f))) (q (q (w 0x30ce06c82509863 0x18c261ac4b109b9 0x4944e2463187c6 0x2ff453e4c37884a) (w 0x49409b8c369873 0x17ac2f685dd186f 0x30f61ac898c9877 0x16ba61fc23309b9)) (q (w 0x74424f45af8636 0x7840f6849e9883 0x27c41b084929887 0x17ac46c81c3094a) (w 0xd86164821d05e6 0x137426f84c114b1 0x26461d9899093e3 0x12d406f49f193e2))))) (q (q (q (q (w 0x311607287f694b3 0x2ac413e895b1645 0x21da623c1ab1647 0x312e1168c4983a2) (w 0x137a626c35910bd 0x1252627c483076a 0x2444114c519206 0x24061ac890098a7)) (q (w 0x5840d280e50501 0x70c2ef882698ab 0x91e2e882468bbf 0x17463f184250f6d) (w 0x28b2402c805089d 0xc942384a2d83b2 0x31660f2815298af 0x4b62b285970259))) (q (q (w 0x20760b0881d0409 0x7c462dc1e7057d 0x317e1cd80ac98bb 0x18d42cf888904b5) (w 0x84401e425b8b3a 0x85403e81a503f6 0x65c061824683f7 0x91e62c82be8187)) (q (w 0x1ba262cc4591591 0x76c5bd4c6185a6 0x318e21886da96f7 0x31960f881e901bd) (w 0x1d6a633c0a71509 0xe943594c698902 0x246a635c5170d56 0x249a636c61103c2)))) (q (q (q (w 0x51415e4927822a 0xe9c3ce4c6f8292 0x31c6225844f084a 0x734639c22b041d) (w 0x2c8659086fe98eb 0x285e3338a170d85 0xa4633382910d8d 0x28d2333c1a518ad)) (q (w 0x2440b04a35850a 0x31e616f889498ef 0x31ee3ed84b10fa9 0x2daa63eca6714f9) (w 0x109c4934b6b85be 0x28fe16f8a3e924f 0x23c262dc2df18b5 0x2d9a478c21b010e))) (q (q (w 0x26e42d14c7f85be 0x25ce10e89729373 0xaf41258c5b1705 0x320631e8b2e98b7) (w 0x18f447a4c8392e6 0x874572463d965e 0xe944de8b2e990b 0x1ae421286ac937b)) (q (w 0x2c965928716990f 0x322637982d30fb9 0x2b4645c05d0265 0x1bcc08a87b2991b) (w 0x216642c8816991f 0x109c2cc4c91965e 0x1ecc3e8809102be 0x324e3798711191e)))))))) (q (q (q (q (q (q (q (w 0x325626e83b30875 0x32522ccc5991549 0x17e425f8c7f07d2 0x107c22645f98472) (w 0x325e2d38aa4992b 0x96c11f88211299 0x69414282809043 0xaba64cc20305ea)) (q (w 0x17cc2f182f303f2 0x1b8428f86f683f3 0x327624085449937 0xdd62a583750955) (w 0x1512255c2391869 0x280620084411402 0x340994c9f8cde 0x205c6444ca18016))) (q (q (w 0x74c5bc4ca385e2 0x329e6008c04994b 0x4e2654c4310de9 0x7d2655c00b001a) (w 0x8e44fa4cad8586 0xba421b89d893eb 0x23ce47987d493b3 0x44652c1311949)) (q (w 0x9ac1368bec995f 0x17ac13885c084d7 0x32c628e87a68b83 0x32ce25c82e91631) (w 0x234e180830311a5 0x1d40ea84b503e9 0x12e41b4849e996b 0x32e64ec81d5196f)))) (q (q (q (w 0x1ef265dc3f31335 0x165c0954cbd9762 0x1bc2062c0c50aca 0x1c42095c6e906b2) (w 0x165e23a8a0909ca 0x106255bc521156d 0x170a34bc41b0d2e 0x6940ff845318a2)) (q (w 0x1e8c25287a498a3 0x1d4414687a8997f 0x330659787da851b 0x21ca661c1810dd1) (w 0x21ce39487c90f2a 0x33163eb84250f61 0x13ea663c1e30935 0x1562619c4f91866))) (q (q (w 0x128c664c2bb09e6 0x116c24a848f0382 0x8e43534ccb88a6 0x33361cd83a709ba) (w 0x1b924b3c9671591 0x70c4c44ccf82da 0x3346252897a9313 0x2682669c4270dc9)) (q (w 0x12fc6664cd5897a 0x24e266bc3a50f0a 0x195c4c64cd9884e 0x7c426d46578386) (w 0x48c1af841c99b7 0x337e437854a99bb 0x2da2670c85d0e1d 0xb5c15e4b6985ca))))) (q (q (q (q (w 0x3396089815e99c7 0x325c3174ce782da 0x24464bccd902da 0xd6408a89ca99d3) (w 0x1c3c5fc86b099d7 0x2fe43554ced8ede 0x2446734cef8e0e 0x1dbc3d1870f0de2)) (q (w 0x2440b68ba699cf 0x1da43ce87090dd6 0x109c2ea8aa499e3 0x1edc28f875299e7) (w 0x5b40bb869a99eb 0x2e565ca871099ef 0x1f4267ccaa519e1 0x1c5a67dc7710386))) (q (q (w 0x1f8a67ec7771046 0x243a67fc7610a3e 0x32542ae4d018cde 0x33dc0bf869c992b) (w 0x1d9c048870082ff 0x1c5c40a871099ef 0x2af43b848158e02 0x1e9410f86aa957b)) (q (w 0x34160b6894c9a07 0x1b8a55bcab70dfd 0x341e5d38cf999f2 0x34263a5851f0ee9) (w 0x2fca685c1690dd9 0xb344104d0d85ae 0x1bcc3b88821808e 0x1f7439487c90f2a)))) (q (q (q (w 0x1c8c3c788209a1f 0x1da437587b90f5e 0x1b4c0c387849043 0x5e40b986c69a23) (w 0x161e0bc85869a27 0x1b2c3628c530d79 0x147c3ed4d158d92 0x24cc4c24d178eb6)) (q (w 0x8d434c49338a1a 0x4fa68cc17702e6 0xf1418a83d300d6 0x159400485810c42) (w 0x8d40c6406b8112 0xbe418ac2fb027f 0x5cc0b686ba87a7 0x8dc1ec45659666))) (q (q (w 0xe9408989488b03 0x1b4c36486c50122 0x13240ff4b338d76 0x236434184530a6a) (w 0x70428081a510fe 0x18d431c83bf09fe 0x2df45b089170c82 0x39422589530496)) (q (w 0x147449384270f4e 0x1ba43d487a30f3a 0x2ca464944c98f4a 0x632264c4c90122) (w 0x1ea229ac9ef0bf2 0x2c1a2fcc6c9080e 0x17e404883a519e6 0x14d42648b050fea)))))) (q (q (q (q (q (w 0xa1462d8b85021a 0x2a945fc806a8993 0x254c32085a70b36 0x147407380e90896) (w 0x2b543ce8927084e 0x1c843c686e90f52 0xe9440c406b8ece 0x167431a844b089e)) (q (w 0x2ccc03580911a0e 0x1ae03586c88a6b 0x18d4225841f16cd 0x1ac0488d070b3a) (w 0x31ec48e45358a6a 0x1b445fa86988c73 0xe9c3fa8639080e 0x33646798b2f0736))) (q (q (w 0x22cc31a8b07084e 0x244683859f0b3a 0x132429a8b050bf2 0x132617283d305ca) (w 0x1324172829d07a5 0x2e140868ce08993 0x338229ac2e518b6 0x14d4380811b15b6)) (q (w 0x109c225863510ca 0xa7438a84070e12 0x1c4a29ac6bd0e0e 0xb941e946398a3a) (w 0x159426486db0a6a 0x14744e787a68993 0x14d63d4801101e6 0x21d643a818b18d5)))) (q (q (q (w 0x112c227841f18fe 0x2440af859d0c6a 0x4bc098810d0a6a 0xffa29ac2e718b6) (w 0x156c5b582770bd2 0xe5c20f83250aba 0x27ba2f4c3a5165e 0x17a43fa8c7f028a)) (q (w 0x168c2ce86170c6a 0x10042fc809102be 0xb9c62d810d0a6a 0x107c43a4535853a) (w 0x2fca2f4c44b089e 0x16042f448758316 0x2b340af859d0c6a 0x1d9c3ce812510ea))) (q (q (w 0x314c356491d85ce 0x64c56349cf8d4a 0x87c268820308f2 0x1dc462987b28327) (w 0x1edc092877488f3 0xc0c4e784790326 0xe5407380e900a6 0x234468a816102be)) (q (w 0x18ec43f85a7115a 0x17a463586410c6a 0x247404882e710ea 0x11e617385808327) (w 0x101c3ba41938326 0x17e468a8c530b03 0x101c3ea45e9960e 0x107c532891d8da2))))) (q (q (q (q (w 0xe54597835306b2 0x21d423c8c6b0fea 0x185c31a85f905ce 0x2442f485a30b3a) (w 0x14d40c985f9160e 0x64e2648267053a 0x31b429ac1450ab9 0xb9c17c82fb03da)) (q (w 0x169c62a820293df 0x31ac64a4ac790fe 0x2b56173847903da 0xe9c35b84070d31) (w 0x2ca6225844d0bf2 0xbec0c5864115a9 0x2b3456382e705f2 0xbec17c818b042a))) (q (q (w 0x64e26482e70326 0x64c0b28d1905f9 0x14520c9c4c905ce 0x128c1ac8559173a) (w 0x2e54388843f15a2 0x101c3848acd0d3a 0xa7438a887508f2 0x1c1c35e84c905ce)) (q (w 0x22b437e44798326 0x2b54320863510fe 0xbec0c589ef03da 0x11e417382f9042a) (w 0x11e60c981f70992 0x61417e82350d39 0x1af423c818582ca 0x64e26482e70326)))) (q (q (q (w 0x3f62d3858901f9 0xd643b18a3f0f05 0xe54086877d1046 0x18d42d388ad02be) (w 0x28bc36044798c82 0x1e24286845b0993 0x107c203855b118a 0xba423c844d089e)) (q (w 0x1b1c3bd89d919ae 0x64c3818d1315ca 0x335c679877c88f3 0x2b9423c86e51a26) (w 0x64e0c987030ef6 0x2b6c5668b110e1d 0x27a23cc71510ea 0x18240368329007e))) (q (q (w 0x157c2b586a50afa 0x3a4091887506aa 0x1d941ca839701ce 0x2440b0815f0e3a) (w 0x169c09d847918a6 0x18d445686410b12 0x27be43a869c8d83 0xe9c4f78875139d)) (q (w 0x1b0632085a70d82 0x112c1d38875190d 0x169c68a49ef889e 0x27bc360c6410d82) (w 0x2cce21287aa95ab 0x33bc2ce86350896 0x2b5656a876710ea 0x2d8636c84070fc5))))))) (q (q (q (q (q (q (w 0x109443a86c11651 0xa7456a85f916c2 0x1c5456d8ce68d83 0x2f2c629885d15ab) (w 0x18d443286410b4e 0x1c0467b8cf896cf 0x2d9c0358706970b 0x112c32085a7170a)) (q (w 0x169c5c2406b91aa 0x2b525b3c64116ce 0xd6434a85a70bd2 0x2c14166894b0aa2) (w 0x160436245e98bf2 0xe6c52887f48b03 0x2ca42268b2f0946 0x16042fc8b670bd2))) (q (q (w 0x1ae03588d516c2 0x27a2f4c29d0d82 0xc3c01f809f80da 0xe5c304857d0652) (w 0x3a41d38a5f0abe 0x5844e7811d0242 0x1e3c048887502be 0x4ec38487230d96)) (q (w 0x22b432085890b4e 0x21d4356403f8c6a 0x113c01f87688afb 0x17a43ce857d074e) (w 0x19042d38cf0807f 0x273e46a844b0d83 0x10c43d54a51960e 0xfc4e74a5f8dd2)))) (q (q (q (w 0xfe14e85e9160e 0xbf468c81850d79 0xfe01f818582ca 0x1c544148adb19d9) (w 0x21fc0fb8acb158e 0x1d9a2f4c6410b4e 0x19042d385e919de 0x112c2128b3e8bd3)) (q (w 0x273e2f48829889e 0x2d842f484251651 0x7b437e45e9939e 0x8540fb8acd158e) (w 0x18d4456864110fe 0x18fe240863e8dfb 0x2c943ee8ac7193d 0x18fc635844d084a))) (q (q (w 0x85456688290802 0x8542f486fd139f 0x1bf656387088bd3 0x2b1e10a8641159a) (w 0x2b563ce83a70d59 0x2c1c22782fb0316 0x1eca5b3c2fb02ca 0x113450084010c7e)) (q (w 0x1bf456a866f089e 0x2d9c37ecacd042a 0x5940c585e9158e 0x17a601f82f905f6) (w 0x1c1c3888c63165d 0x23544104a018e2e 0xbe42f4813e9043 0x113a01fc03f05f6))))) (q (q (q (q (w 0x18fc58345e998d6 0x18fe56a844f0802 0x18fc2f486fd160d 0xf4e0c583d28bd3) (w 0x17a617c82fb0bd2 0x18fe594842516c1 0x17a41e98829139e 0x113a2f4c2f905f6)) (q (w 0x26c2be46fd95aa 0x2c1c22586fd11aa 0x20a22bec5e9053a 0x27bc3d5463f8c7e) (w 0x1bf62258b03084a 0x328455083511919 0x137462e81e703e6 0x1fd411a839b1386))) (q (q (w 0x17e45818b2f089a 0x15f431f86fd10ea 0x15f62f4829d007e 0x421e9c3d305f5) (w 0x92409881a51736 0x6344498c6d0406 0xbec43f83d3159a 0x1c221e9c2f9042a)) (q (w 0x2f322f4c10d02be 0x17a437ec2bd0496 0x19041e9829d0b4e 0x1ea22f4c03f0afa) (w 0x269c23948299962 0x20a45a584dd0736 0x9d412581e108b6 0xaf415f8c5d1482)))) (q (q (q (w 0x11e24d3c29d115a 0x57c34e8707074e 0x169c2f489a7021a 0xf4c14e8635115a) (w 0x2b3401f857d0c82 0x57c31c871488f3 0x7845be82bf021a 0x2b3423c818d05fa)) (q (w 0x19041e9829d0b4e 0x11e643a803f0afa 0x57c2f4c0910f39 0x169c37e810d0e12) (w 0x15f432083d3053a 0x92c5ee4639807e 0x2a9408686f7057a 0xf3428d46fd82be))) (q (q (w 0x20a428e890b078a 0x15ac31283bf0f52 0x17e449389fd01ce 0x1eac36487210f1a) (w 0x244044808d0dd2 0x114c5ac46fd8dfa 0x2df45b1870f0382 0x1c5428e871315b6)) (q (w 0x11e431c86fd0e0e 0x18d446c88650b4e 0x15f432083d3053a 0x30a201fc185007e) (w 0x208438b8a0118c6 0x7c40f482e30d82 0x2fc2b54185807e 0x34143018089011a)))))) (q (q (q (q (q (w 0x96c2018823008e 0x1c843c687670dd2 0xeac3d587a10d92 0x13745008d0f165e) (w 0x112c226839b0672 0x235c673425b9606 0xabc20d81c306a6 0x15d44328b851796)) (q (w 0x96c32086350b4e 0x7a40f881851606 0x61601f82c305c6 0x1ae171806b14a1) (w 0xfc16b803f030a 0xa7416b806a830b 0x1592035c03f030a 0xfe01f806b05c6))) (q (q (w 0x17e4035c3a50fe9 0x2d4a0c2c44b089a 0x5cc34c425b82ee 0x1ab212dc25b0d3a) (w 0x80a1e9c79d010e 0x1ecc35683d3043e 0x1b4c0bd86f287a7 0x1eac65f855088f3)) (q (w 0x18e6212877c8afb 0xe9c3c286a10d4d 0x113459787830736 0x1674459863510ba) (w 0x4942128c530b3e 0x1e2c3b1877d0ef6 0x64c01f87031a26 0xd644df87828d83)))) (q (q (q (w 0x18e43c546fd86a6 0x8140d981a68c73 0xafc2db81c10402 0x434091856305ba) (w 0x57c05e80e90dca 0x21fc2d38161154a 0x1c7c133844b0c82 0x344c31c877d0ef2)) (q (w 0x20860c9803f0d8e 0x57c43ac62910b9 0x1e0c4e7c10d134f 0x1a9c66686a118ba) (w 0x2cbc1cd83a70f0a 0xe741ca49ef889a 0x48c2b5892b0c06 0x5840af80bd01d2))) (q (q (w 0x190431a85a7115a 0x2084201840513de 0x18e43be877b15ca 0x1c7c36387031a26) (w 0x64c01f87810ef2 0xfac071403f8d82 0x31aa0a5c14b02a2 0x21c20a8c235046e)) (q (w 0x62c51541938316 0xbe40f5815287d7 0x2c1c638463985c6 0x2ca431f8c870f72) (w 0x1b0667e87b88c7f 0x31c20184050c3d 0x18d44c484190896 0x16741b7886b1166))))) (q (q (q (q (w 0x1fdc49481430b3e 0x2086092842502e6 0x24a63bb81250f71 0x26ca4f7c3830871) (w 0x49435249b38316 0x3c407980109403 0x294628e86b69483 0x2b1e3d383a70d69)) (q (w 0x1f343f180470ded 0x2b563ba87990e5a 0x1f5a581c09115a1 0x20125a9c7770386) (w 0x31da402c091074a 0xe9c5854b638b4e 0xd645814b0b8c6a 0x33dc092879c96cf))) (q (q (w 0x2e160b0815d0122 0xab2584cb090ed1 0xbac01f4b9b9796 0x1b8c08a8768979b) (w 0x2fce28e86d697bb 0x2b525fac66509a1 0x27025fcc6f702da 0x1fdc37549c1843e)) (q (w 0x7045bc4c29929a 0x316e41b820098ab 0x1ba2631c90d0f65 0x31c637586f11202) (w 0x31ee11b8cdb05f9 0x2a4057834d0085 0x22ee17188ba869b 0x2da2284c1f70a11)))) (q (q (q (w 0x34c5af4b699782 0x32366528cb896bf 0x344a649c2391969 0x117c4ae4c959a32) (w 0x29ce0ca8a7292bb 0x19f2281c1990a05 0x1184256467d849e 0x5d60ba8bf0895b)) (q (w 0x11a5f8c16919d5 0x5bc07e404782da 0x327e2458cca81fb 0x324a658c45909f1) (w 0xd245384c9385ba 0x140e23185028693 0x249a4f8c23913e1 0x6041eb492782da))) (q (q (w 0x29c60b68cf287af 0xe521ecc2e907b1 0xc7c1de4cb5874e 0x1ab4213869a877b) (w 0x2a0608d8a809973 0x1ef2665c5750559 0x87c3584ccd894a 0x2a9266bc1c319f6)) (q (w 0x1ee437c808302d2 0x17920b4c7170d72 0x78417e4cdb8236 0x339e16d8b7d19c3) (w 0x2d2a675c2490021 0x311c01e4ced8356 0x1abc685870a99df 0x1094225417f82fe)))))))))) (q (q (q (w 0x220e171888299e3 0x8a40d58aeb05f9 0x33ce0b386ec95d7 0xaba582cb050dd9) (w 0x2b543e14cf98382 0xab44e389f295ab 0xbe24f9c5dd10ca 0x341e1718cfd8452)) (q (w 0x1a7438383a91029 0x2056566870f172a 0xb34685c1130559 0x1c242158cda9a1f) (w 0x1c44380870f0db6 0x205640a871099b7 0x311268ac95b1481 0x20c5524c458b4e))) (q (q (w 0x34663b486e30d4a 0x69a68dc685131d 0x162c2e785b70006 0x11845054003832e) (w 0x9640d9800308ba 0x209c4c482af040a 0x240c2e280038386 0x4942cf85a310d6)) (w 0x6ce11f8988832f 0x109c597886710b9 0x9e45de42598236 0x22ec0f301e2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4036862325767564787850139144829966806031745038),(3,36271648783038509220282407),(4,14794586003383372562438),(13,6125535304633078786466832821059618),(18,7674746351356409421964),(21,1630345),(26,16309379102),(27,127558516916398),(30,1425454),(31,100611824025647),(35,2535548817783202240660741470543901),(38,91284894117785883143168038),(39,8296332496021207130562548075782162),(51,111612913737874),(53,9150665977802793820239),(78,10551785325185745502233),(79,45199187740554295383354310704821780488),(91,869298093920854161),(93,16980516894),(97,282270278373146871828672757766),(98,1683603422718953213516427619811334),(100,127242468005662085500534803),(102,8117414157133615882380),(111,136905372827824),(126,1072082975572320985181528924174),(132,34458075653734221088358466),(135,123615100178952994481725446),(136,1012654900665982928595003260938),(149,1053928080819183644),(150,1825580289944514897476308764278790),(154,12483526811),(155,1414228693312036890),(159,106114751668380),(161,309514329630138465305336471574),(165,6936696433977169428620),(168,106114751144017),(171,2974049),(172,9187528012229667905686),(177,1562766114872803342),(180,10552672603039532548143),(186,2398328957001978265617),(190,96768768688143),(191,10470162465),(194,12987624852547017867296),(201,106115221397649),(203,5821333838919109726230351664373774),(209,1819509228529057826),(211,1324087979945549830),(217,94907281256061970101428255),(219,1621361843598065703),(222,12214755358),(226,1932097572362125344),(227,1342104577880973322),(228,1342130966160039946),(229,1342130966965346314),(252,1059696320886729280101571313679),(253,3288653839),(290,36272091640008663909163026),(291,8117414171977022914708),(297,1089974476467519658),(300,279806791223248854758038175773),(301,9664471073),(303,139104395854013),(304,114859759342597481028821024),(306,517249969341432039186687935647780430217282),(308,16241836062),(309,23878388113937700028153887),(326,1116992768381034553),(328,136352327213111),(340,109411771653769707727052827),(348,6936818042713054355603),(392,66498742345054909403119756),(394,869298094524997788),(397,14794739153262386675778),(403,309514329630174497402702397472),(404,179225227747334),(409,133606435135689),(415,1589821252104175642),(416,1139540462124204220),(418,15168250022),(419,136905372598448),(420,1135044011537080521),(422,6493974569610265067654),(424,15637487750),(432,20771479611373918284407259527203119136),(433,12175328513094859710474),(434,817138957293764683090524438599),(442,517249969260297448407461202620828797698114),(443,29319845686888028120154144),(447,1121502422369714342),(477,16107839632),(478,14295900304),(480,136905573990601),(482,1522279351851835410),(489,11142914363602015477798),(491,4612122915974116999197),(492,139104395591837),(493,133605831155925),(501,1085473625686122641),(504,1860037229746470986),(521,132506990280785),(523,240188176272891670371462545434),(537,2515266406971510306941989988876316),(538,139103053611165),(542,16913244316),(543,34156139337730741036646417),(545,869298093987963025),(546,1094478076094898330),(548,11806353092076122865689),(552,2535581007247682056356713288040480),(554,23757406307),(555,23757471843),(558,833266548190077079),(571,62871706699349633019265160),(572,1080949679992872993),(573,37783211921949166198521888),(574,7627077364375599745621268613234728),(575,1621361843598065704),(587,309519165923820841466545766479),(592,794833976715789493584905240608),(597,1139543212648169617),(598,37480722275694266527842370),(599,1639378441600868433),(612,1139547610090799308),(617,15906709713),(624,1085497268139327633),(626,111225787599529900205940815),(641,563016481727340584),(642,133605830836371),(644,1080969473349263407),(645,13724936103172250435636),(650,1117027414004564156),(651,131947905556497),(652,9298262511619103187123),(657,213863065600054),(661,37783396411922745173442592),(665,7708187196958688130282974519984208),(666,9335115454173991379099),(670,131957033476281),(683,1139544862318362829),(687,14351864145614343323654),(688,1860046026913366058),(689,14499438098204019736582),(690,10469777441),(691,1747451634491129890),(692,14942159955973048975366),(693,15089733908562725388294),(694,1842027226665910306),(695,3449143),(696,3023169),(697,15828423408012115968032),(698,3547451),(699,37783101309053563100954672),(701,3350793),(702,114857251103395480815124540),(703,3219725),(704,1116994968679555130),(705,3350797),(706,3481873),(707,6510092321),(708,3547409),(709,1769969632627982370),(710,106115557163168),(711,3350805),(713,3449113),(714,3547417),(715,911194295558210286089262456862),(716,264946977058585738679398146062),(717,3547421),(718,3383583),(722,3514655),(723,3547423),(724,1787984031137464354),(725,1805998429646946338),(726,14499591248083033849922),(727,297140067504077441804152619062),(728,222109402808374),(729,846779546028261515),(730,3186983),(732,3186987),(733,129206173786266),(735,3350827),(736,11843057419692470886414),(738,3481903),(740,34155991687194967395319822),(742,3350833),(743,34458075451054643992657938),(744,1135043453593067613),(745,102266796662923),(746,1292586425543950368),(748,3547447),(750,3383611),(751,32340979549718945017839630),(752,32342381569829139229523994),(754,309519165923766777377276010522),(755,3350845),(756,49481177620495),(762,3547457),(763,3187043),(764,136345952133198),(765,224308426063926),(766,14647165200672710262850),(767,3187015),(768,14942313105852063088706),(769,15052993570294320398402),(770,3219811),(773,3318091),(774,1139544860908855483),(776,106115422945456),(777,3023183),(779,3481935),(780,3514703),(783,34458075586179676921987090),(785,1090000867430719627),(787,940939013525403965817992208413),(788,2842911),(790,3514715),(792,1085489020795486384),(793,3579064710499651502097),(796,8117436688325892325524),(798,34156139369260889183739936),(799,12987642871346728017952),(801,2842959),(802,134704335896755),(803,139104530219221),(805,12886081569),(809,267427390867211961919565250574),(810,139103993348283),(811,264948790484262715057731133471),(814,1058448728514674830),(817,837771247530205330),(819,15569838119),(820,616566981956874076480680189984),(821,1085489020191482032),(824,3416435),(826,297140974714950986839901093940),(827,869298093920878737),(828,6936818042713121456274),(829,12550815898),(830,134156727574675),(831,1562766664964194318),(832,101167351906343),(833,3449209),(834,133605831188693),(835,133605831123122),(836,24181431311140196295327758),(838,29319698112943136233275424),(839,102815746965565),(843,57491443542417847953778846112267059206),(848,132506923434129),(864,10552672619530864033806),(879,34155991763778153507848224),(894,8965982360984378499136),(908,121509726724252),(921,123616834470152191827386402),(924,227808473021290068920909422617),(926,1288114707726852110),(927,911199133549191299056666550380),(928,1121502422705299616),(929,15975290227836303171606),(932,297140974715023048830643142690),(1010,783705507583754289),(1011,1639378441399517260),(1012,56826413437437686773571754),(1013,12322934001327489499206),(1014,14832836817),(1015,2629919),(1016,1445673074652561430),(1017,2974017),(1018,136355548889177),(1019,10551947470165694996502),(1020,1589806406348177440),(1021,1292568830941724704),(1022,133606435258566),(1023,3383599),(1024,12986944725439260139551),(1025,29319698112917294823981078),(1026,279803768576604364068803043350),(1027,1418687215110324256),(1028,1445681871819456526),(1029,100615380738099),(1030,119311240405195),(1031,1508768004556062768),(1032,594282553597862061690189906060),(1033,1053908840372248633),(1034,76171182126821595641405470),(1035,11806425149669892284448),(1036,1080949679992873053),(1037,1116998272986529942),(1038,14206428078128464511811598),(1039,96719821358681035907727392),(1040,170160127129874611701270693198220056797206),(1041,10551947470165694996494),(1042,86441775180659589822799886),(1043,11142315338119512449038),(1044,16644980814),(1045,1080963972637270070),(1046,1094477525801844870),(1047,129207850967130),(1048,13423141001),(1049,132506990739631),(1050,8560077448862814265434),(1051,1364608281359892494),(1052,10551974489564368805902),(1053,16980541611),(1054,37781330205425513064038426),(1055,309514328670813196232205615135),(1056,1139543212648243404),(1057,19647110820272602746191886),(1058,1292559484488826894),(1059,14508844000472858901004302),(1060,127558516924591),(1061,1121528813534503087),(1062,68311392898444385069744174),(1063,1139547611231568050),(1064,19647258394216945615552526),(1065,3121505),(1066,1715924790516776992),(1067,3514721),(1068,13023910258534722691104),(1069,1445708812874547232),(1070,12765628834750780792858),(1071,24181431311148993462222862),(1072,3121473),(1073,34712057846538332384453968760861426198826306830402),(1074,3383643),(1075,2892123),(1076,27808651491857247890653210),(1077,3416379),(1078,2580767),(1079,3121499),(1080,12953518240),(1081,72539681625894416395173928),(1082,10588913034053053702170),(1083,100617126535338),(1084,29319845722916825407553568),(1085,2170445636063934371261629612638225),(1086,16644489294),(1087,3547439),(1088,96768768458891),(1089,106114617442461),(1090,139101174358176),(1091,100617260753046),(1092,3416445),(1093,14315123807345938333762),(1094,16644489246),(1095,6936818046562217615494),(1096,1139547611231617208),(1097,106115422945458),(1098,103366643826827),(1099,1058448728581857446),(1100,500184299868763656465291255862),(1101,136355683762240),(1102,136352328237120),(1103,16643784759),(1104,16644489312),(1105,1139547611231699122),(1106,133606502391978),(1107,19647258394225192422604814),(1108,100617126535310),(1109,1085473625350725774),(1110,3383631),(1111,2892111),(1112,29319698112943135964528654),(1113,3416411),(1114,1135044010932404336),(1115,2744607),(1116,1292577078822617102),(1117,132504104468637),(1118,127556637876399),(1119,100617059385486),(1120,1134992872366907451),(1121,8929061886975671803965),(1122,139103993299101),(1123,9298212941231439749181),(1124,19647110820264355939139598),(1125,85768349671451),(1126,1139523416203935892),(1127,132505715417264),(1128,3481969),(1129,2914887322415409610766),(1130,16912711773),(1131,15772238013),(1132,3383659),(1133,94905289007684416478355482),(1134,11806208971939372072977),(1135,136904835760332),(1136,3023211),(1137,6936818045460759527558),(1138,136905506963669),(1139,1855518784631537696),(1140,19647258443769736931311642),(1141,1116998823077920928),(1142,247607957051741242705001398278),(1143,7708108003858232444792497196466208),(1144,23878683284360327426474001),(1145,9150639005139001606187),(1146,13577312604388730871887),(1147,129207784136843),(1148,129207784038539),(1149,100062001111097),(1150,3481963),(1151,12685009038),(1152,109411771653779054783848495),(1153,3416427),(1154,139102985756733),(1155,132506990543049),(1156,1080959577744744497),(1157,1099011913835569335),(1158,14020088508102268911676),(1159,13577366650333239574576),(1160,9298212923638247186507),(1161,9298280542513307254996),(1162,874060931337305936670510252112),(1163,1094477526070509718),(1164,1094477526070542490),(1165,106115422830746),(1166,1117021357562667097),(1167,13577348635934797078569),(1168,12987052816778924392473),(1169,1292583126337929242),(1170,869290945081884715),(1171,3579078226246335963158),(1172,1135009369000501275),(1173,2028466290842674116885172300431366),(1174,132506990485670),(1175,16980541660),(1176,11806479192865420607517),(1177,139104933011676),(1178,34155733486843123370377230),(1179,13356005721448725102666),(1180,104576031414278396255133725),(1181,132506722107569),(1182,16175136976),(1183,27808651491856696255627278),(1184,32342381650910976496230442),(1185,8965941876972687024262),(1186,96218744414354),(1187,1085495068109471920),(1188,29319698112917294823981070),(1189,4612172457219889520669),(1190,10551803340134145040406),(1191,1630397080533745738),(1192,1562802403186245664),(1193,29319845736440270149648410),(1194,139101174431919),(1195,1873550777474809888),(1196,616566981956874076480680198176),(1197,96768768655499),(1198,4427691495237074878498),(1199,1715924790516842528),(1200,37783211944482009621430304),(1201,309517654397557380915957006361),(1202,1585381974309830688),(1203,73450914529229594131062918),(1204,4612122915974116933661),(1205,1121529914053034197),(1206,34156139369260889183813712),(1207,1508768004824694864),(1208,133605830336563),(1209,111225344855148633803726895),(1210,1562802403186180128),(1211,1445708812874612768),(1212,14020088512500382638172),(1213,37783212016548400826384464),(1214,1117024664151457990),(1215,443220316574990212290379595807),(1216,136905574195416),(1217,34156139369260888915304480),(1218,1139547611231781084),(1219,129758143275051),(1220,94904624852840169098043423),(1221,114857140314817161924935740),(1222,12765561280205473407007),(1223,9298276039463033012434),(1224,132505379938449),(1225,240188175867049786649616834577),(1226,3579082724901046706193),(1227,133055471313042),(1228,129758144512204),(1229,1117024664151597254),(1230,12323893258702270578760),(1231,4612203982417885093917),(1232,136905372827856),(1233,1089973376754573478),(1234,10551893412126692425745),(1235,264946977058585738679398121486),(1236,96718234826095207838384153),(1237,24181431293125797785845774),(1238,56220363783318729667117082),(1239,12322934001327489499150),(1240,1121530462130938039),(1241,12953297041),(1242,11806461178467179560985),(1243,104576695564619044209549341),(1244,1292595222710714416),(1245,1630433372470599754),(1246,34155991763780352463994912),(1247,16309379274),(1248,34155991763778151293124625),(1249,1085495067505336465),(1250,1032515441575152628765896966170),(1251,134156726722611),(1252,24181431311140196295327761),(1253,34155069322960886986653713),(1254,16712081616),(1255,383793754338753357110657146894),(1256,1139540462862344379),(1257,13355860106),(1258,1878069771875614780),(1259,8965964399367460831366),(1260,16980222109),(1261,1139516821147566234),(1262,133606502392029),(1263,132505111232621),(1264,2535566147130843000300927109513230),(1265,19647258430245742634549270),(1266,34156139369251542462447686),(1267,139104597016753),(1268,138554908754137),(1269,792729753094414482),(1270,1657421977235554384),(1271,138553297895633),(1272,136905372631185),(1273,8377239354492949303023205873852442),(1274,132506923630737),(1275,86441553765684209432911889),(1276,136903694131257),(1277,34155991687204313848217632),(1278,12765709898993713274909),(1279,8117522258918036971660),(1280,6862837363796154212368),(1281,12765628834750780817487),(1282,279806791223248859707182989344),(1283,139104060407965),(1284,132506789003294),(1285,13355929156955920621615),(1286,1932097572630626384),(1287,8929066404873044705419),(1288,98832305488410670100766730),(1289,124256626532487),(1290,846779546028163211),(1291,136351656190009),(1292,139104060407985),(1293,98832748210268439733944326),(1294,16644776141),(1295,1860030631871299598),(1296,29319845686869884500394006),(1297,1878069771875745884),(1298,309514329630138468605683433504),(1299,869290946491195534),(1300,16175087817),(1301,1085473625686147217),(1302,846779546028187787),(1303,16711958729),(1304,1058449279075721355),(1305,133606837936329),(1306,1441253597462929440),(1307,132506990485680),(1308,15167463495),(1309,15168102535),(1310,1711471770639171676),(1311,139103993028762),(1312,12282159242),(1313,10588994098295986184221),(1314,1094477526137757862),(1315,309519165923712737481087778833),(1316,5050854819189338533401534304747552),(1317,9298280542513307254985),(1318,34156139261164601313984526),(1319,1121502422705299632),(1320,136349106462736),(1321,8929061901822569136274),(1322,136905573728345),(1323,4464548965583463874585),(1324,136905372819632),(1325,16711885004),(1326,9298280542513911275736),(1327,1134992874514653262),(1328,11806479223652350337056),(1329,117269494144196338226946082),(1330,139103993299146),(1331,122407096840658888262115334),(1332,11806479192865622130720),(1333,11806479192865622065184),(1334,139103993299131),(1335,100066766545042),(1336,3579078221848289452046),(1337,30225285546890751952355338),(1338,13288415331),(1339,842273746773524627),(1340,102816619479187),(1341,11806208973589042167833),(1342,122105197422654854925770786),(1343,100067437764751),(1344,29319808829438023770046493),(1345,792729752825897095),(1346,1085463728873414798),(1347,1058449279075868826),(1348,240188176272918691969226989599),(1349,8892380107049778143374),(1350,132502896590990),(1351,11745411214),(1352,1085463728604979342),(1353,106115488948257),(1354,29319845736440270149992480),(1355,129207784259722),(1356,29319698112943136232964110),(1357,1094478076094660755),(1358,7674741838959682371724),(1359,8597119583838905966732),(1360,103366643761299),(1361,990879889489084564),(1362,10551947455322220896270),(1363,1360178899908419598),(1364,16712081559),(1365,114912589840528),(1366,98416425255046),(1367,8966135548799832473746),(1368,101167352111254),(1369,132506721845419),(1370,1017922379652120710),(1371,15772074014),(1372,1139544860371943580),(1373,309519165923789295375412863002),(1374,8855274904080005603375),(1375,132504104689848),(1376,15167774855),(1377,57124143269719434202447886),(1378,136905372745894),(1379,1089950282312065105),(1380,129207784546474),(1381,79170139185167),(1382,9664061455),(1383,13577312602188029493265),(1384,34155733468823776722681870),(1385,100617260753031),(1386,623996740063539188493866762271),(1387,12987070831177165439005),(1388,160949132097932079029763121166),(1389,15771574302),(1390,6936818041062713122950),(1391,62871226962395530910769183),(1392,111228259463236327041671215),(1393,1058470169796755610),(1394,105557411618831),(1395,19949416053143155257720838),(1396,8929021365024385925136),(1397,106115154436256),(1398,1562793056464879630),(1399,27808651518889292021841934),(1400,846779546095444138),(1401,103366643810479),(1402,309519165923712745178675937294),(1403,1139547061408850107),(1404,1085463728873496722),(1405,1135043461848514738),(1406,864749957629435968),(1407,1139543759182545066),(1408,139103993348271),(1409,279803768576604378913216659487),(1410,136349911556124),(1411,136345952141401),(1412,102265051127866),(1413,13023838208638473871374),(1414,111234162421339913628229664),(1415,12322906976431257542726),(1416,12322906976431257542670),(1417,1053939631328673808),(1418,1116998823010812080),(1419,1053911039865626654),(1420,1139547611231781052),(1421,14020088509751536353357),(1422,1058470169796796554),(1423,96768768532615),(1424,100059182391311),(1425,828762948562706598),(1426,138544975421470),(1427,130304745889967),(1428,12987624799770459734048),(1429,132506923581615),(1430,15906234534),(1431,12987016787981905813536),(1432,1139516821147680944),(1433,1134960438653182030),(1434,12987016787981637378080),(1435,1094475326778589318),(1436,73146875099735434166681735),(1437,37783211921949165929889821),(1438,1634859997224173600),(1439,1134986279256858705),(1440,130303940485286),(1441,37782916841612276182507549),(1442,14027415690),(1443,103916131188911),(1444,13356005721448725102634),(1445,136355549823142),(1446,62127843434526),(1447,106114684551309),(1448,79172421288017),(1449,9298212957725321977899),(1450,101167352135855),(1451,12765628834200420999194),(1452,13355924648408021327914),(1453,85772310077578),(1454,129204428857510),(1455,103366643605651),(1456,1135043453861503065),(1457,15975236178043704958998),(1458,15237492540077366697998),(1459,2292177233700854658721241505202207),(1460,139104463233217),(1461,139104127246514),(1462,106115422945455),(1463,138554908754131),(1464,1089950282312196177),(1465,1116978477884440669),(1466,914334090999971996),(1467,1058449279075877039),(1468,102815746990234),(1469,8670811983992216232071),(1470,1094478076094898346),(1471,1094477526137757831),(1472,309519165923789313519569469472),(1473,1139547061408858300),(1474,10552375305533225426966),(1475,102816283967549),(1476,15570616455),(1477,136903225057464),(1478,102816284008587),(1479,824254950485901447),(1480,103915594236043),(1481,1139547061408465073),(1482,1080943078694838302),(1483,101167352135827),(1484,128648967970846),(1485,11585257889863274291250),(1486,16308322334),(1487,1135044011537268920),(1488,1121530462130929846),(1489,103366643802259),(1490,85765866643483),(1491,10552240204141474078734),(1492,136905574195384),(1493,139104395731128),(1494,4746470102682812153075382714884110),(1495,1139547611231748280),(1496,7181434955),(1497,264946977058585753522872246294),(1498,1139516821147631786),(1499,1139544861982597307),(1500,1121528813534494894),(1501,96768768655403),(1503,132506990739649),(1504,139104932995265),(1505,12214755424),(1506,16644980918),(1507,16643940448),(1508,16644980832),(1509,85768014356507),(1510,106115153797167),(1511,6862891406993494630427),(1512,100953939833753197487767566),(1513,79167052046361),(1514,225322920576877649162462814222),(1515,16241336416),(1516,264946673646399610962649014289),(1517,1364644019581943840),(1518,837755296490446875),(1519,264948488215770193770485899281),(1520,279803768724178316658479456278),(1521,12322780866295170981919),(1522,11806425149670160719904),(1523,52780920479775),(1524,11806208974138932191257),(1525,52779712503823),(1526,23878056036510077672480790),(1527,105559558987807),(1528,34156102417216046910119953),(1529,16643940376),(1530,1855545175863590960),(1531,15906300079),(1532,623996740063539188497021026335),(1533,15975317252734481530905),(1534,122408351372412926619615298),(1535,11806461196059701379097),(1536,123617277192009961460531234),(1537,1630397080600928330),(1538,123315045737123898500644930),(1539,837770698042949747),(1540,8215316761691995404733564278341698),(1541,12766061180315008196639),(1542,98833855168052293745909794),(1543,106390084321065885076029457),(1544,20771215915288153484462596383238602758),(1545,224305204486150),(1546,21763284487978060213207046),(1547,10551893420373096783898),(1548,136905372336299),(1549,13577312602188029632529),(1550,96768768655375),(1551,673463561068343382183501725703),(1552,15200626076827052007456),(1553,12765583798204147130397),(1554,1139547611097555120),(1555,1139547611231649980),(1556,10552240204141474078742),(1557,14020088509750865256508),(1558,1139543212782420168),(1559,1360184397399375886),(1560,122406174417886809864421391),(1561,1099011914909302966),(1562,1139543212648169648),(1563,8458542304514273450104985848602655),(1564,170157800778040553344717729201773397532706),(1565,794830952076878642830650073119),(1566,104576031414278396255363103),(1567,1085497266528444561),(1568,129758144315567),(1569,15772238001),(1570,15975560461407943393311),(1571,101167352119471),(1572,129204898627759),(1573,132506923229359),(1574,264946674421302474197661204494),(1575,132504641470609),(1576,68612701957576669935296554),(1577,86441553765684210439553055),(1578,102814874550315),(1579,15570616391),(1580,133606435037354),(1581,14508844018487257410519054),(1582,15906332826),(1583,6493907013966452818001),(1584,702630266581557309),(1585,114856807863553935650013244),(1586,16712081597),(1587,8892271992068801568913),(1588,1121524412534620214),(1589,131951059804241),(1590,106115422945434),(1591,995398333932773533),(1592,109416420453971355838570524),(1593,96218677125262),(1594,102816082436238),(1595,10551893420373096783894),(1596,139100771729547),(1597,132506721984672),(1598,136128068075627420567365118791552516448262),(1599,139104395952315),(1600,13614206086488030568480),(1601,279807093454708262015361998880),(1602,864753254150823951),(1603,1134986277444886544),(1604,9298239962829606625341),(1605,85772310036623),(1606,139103993028765),(1607,1080949679992332315),(1608,279803768724178326555694850080),(1609,1085496715363197073),(1610,97313288888351),(1611,32342344752912628957028366),(1612,6491118844266153468700924303376398),(1613,136351656935452),(1614,136905372663992),(1615,109417121750045719400374346),(1616,10470252679),(1617,792357796324418850233786949664),(1618,12550643851),(1619,20771215915288153484462613428554760226),(1620,8928926761944420720733),(1621,12483518599),(1622,1062946280492335165),(1623,102814874484870),(1624,134156727967954),(1625,1139547611231772829),(1626,12322861933837510909966),(1627,1139539912032600202),(1628,702640713217318928),(1629,136355549823193),(1630,15704260683),(1631,1080992561818869838),(1632,871584749912701461206173081632),(1633,702614873418768417),(1634,1135035756072149085),(1635,129758144512189),(1636,76473524271219437389439146),(1637,1950091627960090650),(1638,1053911039865626720),(1639,7084252339176946802719),(1640,37783212016547851070570576),(1641,7084252339178893434944),(1642,1139547611097333965),(1643,594281947880267333963476230187),(1644,104576031436796394391986205),(1645,72544183090859547539398686),(1646,12765628834200420605963),(1647,1562817797959811164),(1648,106115489947808),(1649,106115422896282),(1650,10551803340134145040398),(1651,9335146982121907085472),(1652,32342344752912630030786589),(1653,842273747645841542),(1654,1117024664151318703),(1655,101167352119342),(1656,12987070831177367224352),(1657,702614320642777113),(1658,16644489306),(1659,102258474082319),(1660,1414224295265525786),(1661,8855491099955487432747),(1662,106115490054319),(1663,138555109589116),(1664,15938549891768062181424),(1665,1080943080641011759),(1666,10551974491763392094230),(1667,106115221545117),(1668,136351925583930),(1669,11584825526706189361181),(1670,106115422748817),(1671,11585118260681968443421),(1672,1080969471202172961),(1673,105559626096671),(1674,824255500577456279),(1675,136355549462640),(1676,708157923277882298731635933215),(1677,9298276039463033086162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1967033,get4 s1967033 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1967033 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c022dbc11b10b9 0x65c6294bbd9a32 0x339c5c94d198122 0x31325c9c2db05fa) (w 0x1a745ca87090752 0x2e5656687110e0e 0x2440b38197174d 0x2e5e1248b96989b)) (q (w 0xd32673c229188d 0x1c0a68ec20f03ca 0x2b268fcd130b0e 0x8120a3c0b1028e) (w 0x1b12642c1ff190a 0x30aa690c763030e 0x294a4afc42512be 0x2c3a06cc28301b2))) (q (q (w 0xb7c15f4d23874a 0x2b0a693c1d31a4b 0x2b0e16082bd0382 0x190429785f5102d) (w 0x34a610e844f0dbe 0x14c42688571102d 0x1c0a695c21d0a5a 0x14bc2684ccf999e)) (q (w 0xf1c27e452f85ea 0x334e669877c9a5b 0x333c0c081790db5 0x1dec0bc8706999f) (w 0x1df45ab877a9a5f 0xb1c52b4d318f06 0x190e3218b0e9a67 0x1b2a69ac0931509)))) (q (q (q (w 0xb242954d378532 0x28544714d39884a 0x29865308c38942b 0x30e606a80d709fd) (w 0x34ee387885d0e0d 0x30da69ec6850871 0xab269fc86b0592 0x17cc2f182f11016)) (q (w 0x35060e682129017 0x350e0ea84bb093d 0x22026a2c5111a59 0x93428248818452) (w 0x351e10e84cc8a0b 0x1c1c3748d0f0ecd 0x352607586d09a1f 0x15325ddc2151775))) (q (q (w 0x177a2a6c1c1170e 0x60c36945df858e 0xa7c2a241838d66 0x21726a5c481170f) (w 0xa443a646438c86 0x1b842f2875a8523 0x1ee22f2c7610eb2 0x35363eb87ab10ba)) (q (w 0x1ada631cc630f61 0x217a6a7c6a30a3e 0x318a6a8c3590386 0x22244598d4d0832) (w 0x35565a084dc9aa7 0x118c31081b90b55 0xf441e28a6b04c2 0x1e8a2d5c2f10a9e))))) (q (q (q (q (w 0x70c2ce87b118a6 0x20f6179883d0bd6 0x1dec3c584a51685 0x1e14372877d0f06) (w 0x355e06385aa9687 0xf26accacd0079 0x289e03e8091144e 0x10626adc51f0fa9)) (q (w 0x1fdc3148d5d824a 0x35861648a569abf 0x1e0c35883a71449 0xef44f74d638f7a) (w 0x356e6ad87589acb 0x10e26b3ca570d91 0x1ce43854d69877a 0x1d543de86cd1762))) (q (q (w 0xd644c68a088e73 0x1c3c4fb86b09ad7 0x18d42d388651ad6 0x33d439c8b290c82) (w 0x1c546b086bc93ef 0x1aaa594c70b0e06 0x1c1c3d1879d17be 0x2f4c3854bdf8f3e)) (q (w 0x2eca12dc25b0d9a 0x50c3ce4bd381d6 0x50c3de4d618f3e 0x34bc3cf4d6b9766) (w 0x1ef40bc87829a5f 0x35be0bc877c9adb 0x173a321c1250c85 0x6e412b826d017e)))) (q (q (q (w 0x29ac17887f7055a 0x1a542fa85a70aea 0x1dec09282c90afa 0x95e38387a10f3a) (w 0xb244c6886f1219 0x1eb43de8bb10e16 0x202a2e7c77f0f7e 0x1c226b8c0e50c5a)) (q (w 0x35b43874d6f9ade 0x1f4492803c9ae7 0x1abc4118c530926 0x18ac4e585a711fa) (w 0x12944c681250c5e 0x1eb43de8bb10e16 0x5cc36449258f7e 0x35de0b986d29aeb))) (q (q (w 0x21726bcc1730db1 0x243468b4d7b90ca 0x21a26bec8650d16 0x1baa6bfc3591796) (w 0x1aea6c0c70902d6 0xb344344d8382e2 0x361e1ac8d858236 0xc9c3c283a508a1)) (q (w 0x1f241e88748864f 0x243461581b90e52 0x3626164826114d2 0x1e1448684a50551) (w 0xd6420a83271b12 0x219432085f510ba 0x18dc444863511b2 0xb2463143278896)))))) (q (q (q (q (q (w 0x28343494d898efa 0x1ecc6c483a5141b 0x1eac69782569b17 0x263469c870284af) (w 0x18d44328359064e 0x3042d54d8d8896 0x1e0c3fb8d5d0592 0x22246c6870f0e4e)) (q (w 0x18dc2fa85a710ca 0x16ae22586410c6a 0x1c441d28a0d1219 0x2a22506c2c902f2) (w 0x28343c28703074a 0x362c2d58d7306b2 0x217e043885e8b57 0xbf410a815108a1))) (q (q (w 0x18dc444857d0586 0x1e8c3d287ab0896 0xe5c333820282a3 0x85452787508afb) (w 0x23446b084cf01d6 0x18ec635840d0d92 0x54422581490316 0xc7421e8401083e)) (q (w 0x1eac65f83e30872 0x5463838d750f4a 0x199e3d98c3d0e21 0x21941ac82a910b9) (w 0x21441c42a991b2 0x293c3568753141b 0x62c635890f042a 0x234432085a70292)))) (q (q (q (w 0x147c3a54a898c76 0x35d60e18d869ac3 0x1ab40e182c911e1 0x35fa6c3c7b10efa) (w 0x21b45d34d7f8386 0x21b65d2809111b6 0x21a447881250d39 0x36360e183590592)) (q (w 0x1c0c41186291319 0x20f2314c3591b1a 0x1ac409282c90436 0x2b34314870f0f06) (w 0x3ac3f846299b0e 0x4dc4e247f197d2 0xc7418f8438826f 0x1ab40e188f0907b))) (q (q (w 0x21c585844c91e3 0x86c5ef4b0b874e 0x192c314877b0d56 0x1e7c29587a88c53) (w 0x167c4d286b69b0f 0x361c4508d3f0a56 0x227467a81250592 0x26326c6c64b111a)) (q (w 0x28244328d3f197a 0x32f653585eb0bda 0x359420f89cd1b19 0x363e1648d869b1b) (w 0xd64432898d1651 0x8545358d630bd6 0x6ac4e68d8f1aaa 0xf46b2864b083e))))) (q (q (q (q (w 0x18a66c6841f0c52 0x1a9c09288751349 0x18a43bd87030f06 0x23ba314c64b083e) (w 0x190431b85f51112 0x1ab416483a7089a 0x23be3ce87ad0efa 0xa3469f85ed14d1)) (q (w 0x18a4477428d8f3e 0x18a620f8d650c96 0x14ac3458d7b0fa9 0x49425185511142) (w 0x2234146821509ba 0x107c49e89cd197a 0x15cc2f1428d8592 0x223411f8125055a))) (q (q (w 0xf741f4896b09fa 0xa341cd83830872 0x1c52146c2c9083e 0x167a2b9c70b1a72) (w 0x346462987bd1a7e 0xb2427185731b0e 0x23be0d58d548ae7 0x27342b9803d0466)) (q (w 0x4249ec267083e 0x8444ad83ff0062 0x8cc62381ab04ee 0x13f42b9824d007a) (w 0x10e41ee83e912d6 0x99c20f893d0706 0x1eda146c629051a 0xa343d6852b0cd2)))) (q (q (q (w 0x992146c41f0592 0x1374251854b0a52 0xe6c1ce83a10466 0x314c226844b007a) (w 0x21942d386350d16 0x1e0c092885d0c5e 0x1dec3bc877f0e06 0x107c14687810efa)) (q (w 0x2cda146c62909c6 0x1c2a2b9c283012a 0xf7421c493d9a3e 0x128c26e84fd0706) (w 0x1544119823f0a02 0x1a2c01e82ad0a9e 0x18bc43281c30aea 0x4941ac885d10d2))) (q (q (w 0x18a449e841f1ada 0x18a6164828d1a5e 0x1dfa49ec26f0005 0x18a614686291a3e) (w 0xa343148d6f0f59 0x11641c48d3c851b 0x177409b462993ba 0x269209bc5eb0bda)) (q (w 0x262a594c3a70baa 0xe0c335498b850a 0xa36314828c8cd7 0x22845d98d7110b9) (w 0x35a259bc1250f7a 0xbf43358d550316 0x34e61718cbd8356 0x2f3401e8231087a))))))) (q (q (q (q (q (q (w 0x346a69ec70b111a 0x25ac4f74d1b88a6 0xa3469e89ef939a 0xf403e88aa9a7b) (w 0x169c62988231142 0x1e7c3de885d0c5e 0x8c469c48ab824a 0x1d4469ccbcd007a)) (q (w 0x22ac21e87a90a3e 0xfac3514d63883e 0x26cc35b43eb85c6 0x147c69c83ea9ad3) (w 0x22ac6b18b291ad2 0xfae092843d083e 0xfac455c1651175 0x2f7c01e43eb887a))) (q (q (w 0x2f7e10a823b0462 0xa3469e89ef07d5 0x8c465e43eb8c52 0x33d421e8bcd007a) (w 0x27bc3d6843d05c6 0x33fa146c28d07d6 0xf411989ef1152 0x169c3608c5300fa)) (q (w 0x1ae41538d4d0c5e 0x4943c581791652 0x1f143d587170f72 0xfae1468629083e) (w 0x1f1421e8d3919fd 0xa364f783eb051a 0xfae15689710a9d 0x30f24b8c4e304ad)))) (q (q (q (w 0x30f64468d5b1afa 0x32f6294852d12f5 0x1c4438a84a5074a 0x18dc6604d398e1e) (w 0x34e469f81790a56 0xb244b885cf0b56 0x16aa4b8c41f09c6 0x1e0c1d284a5197a)) (q (w 0x1dec3bf87850f12 0x25c6271841f12e2 0x1a44468852d09c9 0x36243db87b11b16) (w 0x25c43d6879d0f66 0x25e24b8c28d083e 0x17e431b896d1112 0x5940c58c6b0c7e))) (q (q (w 0x21f45e6803d15d6 0x1e7c65f87a50f52 0x1134549890e92db 0xb0c15486350cca) (w 0x356c61e83a5094a 0x6124bcc8a11a2e 0xf431a8aeb02ca 0x1efc3338bcd10ca)) (q (w 0xf447e89009527 0x5944c68aeb0c56 0x30f61ac89250e16 0x215c4c68d39088d) (w 0x32f6345869310ca 0x152c2938529092d 0x129461e83a5197a 0x25b41ac89791526))))) (q (q (q (q (w 0x6ec19a895c892f 0x234416584e5121e 0x190c65e862b121a 0x1cb43ed83a5131a) (w 0xd6424b87c30e2a 0x2ca4358449792da 0x2bac0b2818b0a4f 0x1c3c5e68125007a)) (q (w 0x25b44bc84970f7a 0x25c4146841f087a 0x18d40428a1e892f 0x22f459786ad064a) (w 0x1c2424481650316 0x33d45e6803d15d6 0x10f441e87ad074a 0x25c424b879d0f66))) (q (q (w 0x125e314828d083e 0xab2294c33b12b9 0x18dc2ba8d531aae 0x2cbc4298b2f0c82) (w 0x214e1d0861e8c87 0x219442b8415089a 0x1d224b6c5eb0be6 0x29a453582610372)) (q (w 0xd6419383d512da 0x6e62a8854f094e 0xf561e7839d10a5 0x219442b8415089a) (w 0xc9c0dc868b0d26 0x6ec29441b986b2 0x1994487844709ca 0x129415483a50c6a)))) (q (q (q (w 0x1dec3c287830efe 0xb2e16482cb0e3e 0x6e42ba80bf0559 0x5e4317859f0fee) (w 0x1c4433381251a7e 0x1e1427187290f92 0x5e409b8642817f 0x1f443c1870f024a)) (q (w 0x29d209bc4e30e4e 0x2c3c24784e5064a 0x1a4445688d911a2 0x243425283a50d16) (w 0x4dc05f81b986b2 0x18a416585cf04ae 0x149414684e3083e 0x34c33140bf892e))) (q (q (w 0x129466f885c826f 0x2434437885c84af 0xc9e4358c368597 0xe2c54f44a78b3e) (w 0x119427c45298706 0x3ac41046438a7e 0x1c1c3d186c90ea2 0x165a331c79f0f42)) (q (w 0x1c3c252890111c2 0x13ea348c7110e16 0x18bc22985750366 0x4941ac885d0cae) (w 0x5cc0758d6a8367 0x1ef43688759074a 0x198c34881b30fa2 0x92331c4e30a7e)))))) (q (q (q (q (q (w 0x1a461538815046a 0x18bc2ba826f1311 0x95c42e893f0eb6 0x9be048812506b2) (w 0x1c7e0b980eb17c1 0x2e6420a47498da2 0x18d42d388651046 0xffc22683bf0c82)) (q (w 0x25c39c8b1f18d6 0x256c108825b00fa 0x119423382291366 0x14fc3318c33007a) (w 0x303a331c2a71362 0x1a4c355885702ee 0x1c1c65f854b1366 0x1c4240ac79f0f4a))) (q (q (w 0x21743584821962e 0x152c41081251652 0x18d431b88651112 0x62c4928c6b089a) (w 0x1a4401e485382ca 0x149c3de46919106 0x1d0401e826f04b6 0x49417189b31106)) (q (w 0xe2c40a88530d22 0x14041f484390706 0x10f441e86290cc6 0x125c05f828d083e) (w 0x9be4d88c32817f 0x1aac6358915181d 0x149e3cf87a5197e 0x1a4c42b8d6f165d)))) (q (q (q (w 0x107c3d686291b12 0x2fc14687b30f3a 0xbf464a87088cc7 0x129448a8b2f02ca) (w 0x107c31482e30f62 0xe9421e84970cc6 0x2fc3d9879d0f5a 0x25d44c640bf851a)) (q (w 0x35e4597449782f2 0x1eac6a688650c6a 0x1c5c09286290cc7 0x2fc3dc87dd0f8a) (w 0x360a05fc41f051a 0x16ac2e7428d82d6 0xf8c41e840c8b57 0x33343df45cf817e))) (q (q (w 0x34bc69f89568d23 0x1e7c3ce877b0e0e 0x214e501870e902b 0x5422bfc57f0c99) (w 0x3ac3a88a4f17be 0x15d461b815d0586 0x112c32086370b4e 0x1b243838173024a)) (q (w 0x1eca0a8c401083e 0x13e2470c79d074a 0x16ac40a49018a6e 0x5443ce45ab89c6) (w 0x26cc12d41518f3e 0x1f4248ac925102b 0xd6449b46678cce 0x1d6c0b98bd2924b))))) (q (q (q (q (w 0x24fe36987d10e22 0x1c3c41082a90371 0x21744d986b08553 0x219415481250c66) (w 0x24fc1d284470c6a 0x2ac401e42a9922a 0xaa414e803f127f 0x318a154c2eb122a)) (q (w 0x85444482fd0586 0x112c22886371512 0x1c243d98173074a 0x107c36587ad0f62) (w 0x54421e83f50552 0x10043f689cd0b56 0x54605f85cf083e 0xaa63d68c530e15))) (q (q (w 0x26320a8c62902a1 0x198a228c17912a2 0x273438b87dd024a 0x173c31487b9083e) (w 0x2fc0a887ed0f8a 0x326c2db8d5a817f 0x22820a8c86519ea 0x345c64d8d5b04b2)) (q (w 0x16de16388688b57 0x1e0c37282590f09 0xb1c52b86ca8b9f 0x1e7461186e88cc7) (w 0x35cc59748698f3e 0x1b5a48ac7bd0fa2 0xb1c47349518a3e 0x326c44e8151142e)))) (q (q (q (w 0x1ba41638d6682a3 0x2cda4abc77b0f52 0x1dfc376870b058e 0x1f5469986d092db) (w 0x219442e89718de2 0x173e2e781850c6a 0x1dfc376816b0e15 0x2634385416b999e)) (q (w 0x214a4bcc7bd1762 0x2f9c38548539aba 0x287e68f877f1407 0x1af24b6c96d0f3d) (w 0x1c541638a7594ae 0x3552544c6db0e06 0x2ac42fa81ab146a 0x394317803d0736))) (q (q (w 0x2ecc42e8d19092e 0x2f2c271897106b2 0x6ac548497184ce 0xfc64b803d00fa) (w 0x25c43c186e50d4e 0x255c5448b2902a2 0x5465e5841f12da 0x5444b685cf12ad)) (q (w 0x1a720a8cbcb083e 0x31141ff45cf8472 0x254c22583bf0c82 0xcac2fc8953824a) (w 0x107c3cf8707086a 0xa0c27b847292af 0xf419583ff0356 0x147c5d98d1901ca)))))))) (q (q (q (q (q (q (q (w 0x22843de870b086a 0x25b6271841f0f86 0x1af424a84071679 0x22f4229803d0386) (w 0xd6419584831452 0x1c54387888d086a 0x26ec4834971883e 0xe6c47e84351452)) (q (w 0xd6442e84970c56 0x49420f889d1ab6 0xf468c891c892f 0xcac2418953117a) (w 0x25c424b826709c6 0x267224bc96d083e 0x234453d852f181a 0x18ec35e85f5115a))) (q (q (w 0xe9459786410c6a 0x1bec387871106b2 0x14be38187150e1a 0x30439387c71255) (w 0x21744c6808f079e 0x219451088231aba 0x190431a83a50b4e 0x4944a981850fea)) (q (w 0xcbc19584970a5e 0x255c4b6841f086a 0x54650f80bf02a2 0x1eb43db86630dd5) (w 0x2c1c5ed8204892f 0xf40d281c30122 0x311a297c8bd08e2 0x34a410a803d054a)))) (q (q (q (w 0x1ecc58383a5137a 0xcac29784750906 0x35bc24b843519ea 0x1df43d687b10e12) (w 0x107c0a8879d0f6e 0x12c451b4151817e 0xe24323843a892f 0x2fc331c9dd08b2)) (q (w 0x2fc25c89dc8f8f 0x1c620a8c151123b 0xe943884719863a 0x332c320492b8e0e) (w 0x26ee47a87b292e3 0xff4510806b12a5 0x10d2035c12501ca 0x2d444fd4953890a))) (q (q (w 0x239a51ac77f0f7e 0x1bb45e582c713e6 0x239e0b587ad0efe 0x213e1fd8137109d) (w 0x1df2321c64307fd 0x2194178886910a6 0x113432086350bea 0xb0c0f4852918d6)) (q (w 0xefc1ee843b1572 0x1204473818f0c86 0xa14286853f083e 0x5ac1538891109e) (w 0x1e7c0d9870a8a53 0x2b820d9c7bd0f5a 0x14a22b8c8170ae2 0x544286853f12a6))))) (q (q (q (q (w 0x21946104529817e 0x14a44a9866290d3 0x2fc0a8850d0a7e 0x14a60e1894082a3) (w 0x58a473c2370cd5 0x136a0b1c853024a 0xffc232846b1682 0x1a146a2825101a6)) (q (w 0x254e118866b0876 0x326c43e8ce91119 0x10ea51bc8a11ab6 0x33d2473c51111ce) (w 0x254c544c03d146e 0x5fc4fb4953854e 0x19ac26c823b17be 0xf7421d83830712))) (q (q (w 0x2fc0a8841f12a6 0x16aa0bfc0bf0cc6 0x326c43e888d02da 0x2fc3318cf51142) (w 0x8c41ec417f82fe 0x2fc0a8817f07b3 0x11c401981b089b3 0x10d4241832b07fe)) (q (w 0x24449e81628b57 0x356c4468989024a 0x18ac43f857511fa 0xefc43e88530c5e) (w 0x107c26c803d0b56 0x33d40bf80bf09c6 0x59433b825a82c7 0x18d42d5c18509b3)))) (q (q (q (w 0x22341ac898d10ca 0xb9c4508d5b10fa 0x21f45b28634927b 0x6146ad8c6b159a) (w 0x23ac0b2818b0e72 0x33d4173893d007a 0x5440bf841f02c6 0x8dc24b4163817e)) (q (w 0x11642a98c3282ff 0x2fc153849793ba 0xd046aa416382c6 0x8c40d582e5165a) (w 0x2f340d9493d8e32 0x107c49e803d11ce 0x2f343d641b3817e 0x2fc33181b291cf))) (q (q (w 0x6ac5138ba68367 0x18bc357893d8b4e 0x1efc385897917e2 0x254e3de879f0dda) (w 0x1f44fbc2291151 0x169c4328d3b174e 0x254c0c286410c6a 0x254a513cbcb09b2)) (q (w 0x1bb438586cd02ce 0x27cc095841a92a7 0x15940c2863510ca 0x289c161855512a6) (w 0x1ab2095c41f1796 0x2e943198641127a 0x1c245838565030a 0x107c095879d0f5a)))))) (q (q (q (q (q (w 0x1c2c62686cc8257 0x1ef43d6879f0dda 0x138c095803d007e 0x6cc331826705d6) (w 0x4ae0b18151017e 0xfc3cf88ab12d9 0x58c1ec803d05d6 0x6ce05f81510256)) (q (w 0x239a0bfc17f0869 0xf6401e817f0366 0x4ac0b18151017e 0x26bc508899c8367) (w 0xd645878129024e 0xc1437d870f1a76 0xffa1ecc3a510a6 0xcbc1ec806b0656))) (q (q (w 0x214c33383bf086a 0x16ac31a88ad10ca 0x107c26c895712da 0x6cc0a8812b05ce) (w 0x23f4001406b817e 0x18bc315887f0aea 0x1c2c4bc81250122 0xf401f87bd0f3e)) (q (w 0xbac271841f00d6 0xe0b1826702a2 0xa035c45919d9 0x3a460a4003923a) (w 0x5841cb8121023a 0x22b43568085134a 0x190431a80b70b4e 0x111c0b9832f007a)))) (q (q (q (w 0x1b2c21a8bcd074a 0x1eb43d98709160e 0xc3c787230f3a 0x58c09582e70366) (w 0xe05f8151083e 0xc8c1ee884f07fd 0x2c641c4848508ca 0x224429f826f05ca)) (q (w 0xa9c0a880030a1a 0x330c3bd4003817e 0xf8c38c840c823b 0x314423841218006) (w 0xd3c1a18a29042a 0xd643f684350c62 0xf46ad887d0386 0x115c0ca84948257))) (q (q (w 0x4a409386050ac6 0x2174180801d0c0e 0x219446c87eb133a 0x24d42238635115a) (w 0x21f468b8359074a 0x216401e41299ab6 0x61c14c88bd0896 0x1dec3d487a50d92)) (q (w 0xf445e8cf482a3 0x22f401e41639922 0x22841338d190367 0x9be385879f0f7a) (w 0x1c2c36681710666 0x15561a784e30efe 0x18c22b1ca1705e9 0x6ca2d5c7ed1276))))) (q (q (q (q (w 0x54433383d918a6 0xcbc27185ab0252 0x22b432085a7069e 0x347c225863510ca) (w 0x48421a85550802 0x107c05f800307e6 0x2fc09084350666 0x58c3d941518006)) (q (w 0x17d417a82150c62 0x1b2c22582990c82 0x1edc3be87ad1ade 0x10d41a781510f3a) (w 0x107c1f987ed0242 0x5460018401017e 0xd3c1a1881504dd 0xc2718121086a))) (q (q (w 0x198c0b1c0bf02a2 0xccc21a426f817e 0xc0b1826f0667 0xfc0954163817e) (w 0xbac4678231007a 0x2fc0a8843502c6 0x4a2095c0030242 0xfc0d9412989c6)) (q (w 0xd3c1a1812b0252 0x107c0908435065e 0x54417580030802 0x482094c163017e) (w 0xc05f81290666 0x5cc2978cf48253 0xd3c1a186cb0e12 0x107c3d88121086a)))) (q (q (q (w 0x2fc00187ad0f3a 0xccc33141218252 0x48600180bf0242 0x8fc094c3ef09f9) (w 0x21743178575055a 0x1e7c3de86ed0236 0xe0c4d0412b8a1a 0x4841f1843b0712)) (q (w 0xe9468841518006 0x4762258447023a 0x2f2c5cd89c70831 0x18d443286410aea) (w 0x58c4d0811c82c7 0x10ec1c483830802 0xf8c55c82c30256 0x2fc00181210a1a))) (q (q (w 0xf8c55c82e5083e 0xc09080bf0a1a 0x1ecc10e8cee823b 0xa14145875302a2) (w 0x85432085f50892 0x107c3be88790896 0xf8c55c82c30802 0x1bac0bd80bf0a1a)) (q (w 0x48408e87ad0d96 0xf8c55c82e50006 0x2fc090850d0006 0x48420580bf086a) (w 0x102c21a87c70006 0xe05f80030242 0x1a9405fc11510f5 0x1d9c3b786e30e02))))))) (q (q (q (q (q (q (w 0x48663087aa823b 0x1be43eb89390e2d 0x45404e412b8f56 0xea410f8bf4813b) (w 0x1e741e986ad0ffe 0x290c5de41518f66 0x1da43bb86e30e02 0x1ba44fe870684df)) (q (w 0x1bc44fe870e8667 0xd0e20a833306b2 0xd3e3748aa50e0d 0x27821e9c86117c9) (w 0xf663e88711191e 0xafa205ccbf0a95 0x5140a48447839a 0x14be1d389928293))) (q (q (w 0x1c04352876b06b2 0x107c0a487670ede 0x28b44eb414982ca 0x29f40748a668aab) (w 0x169c17a8b8502be 0xb4422586410bea 0x1dd429585810532 0x1c0467b876b0d8a)) (q (w 0x1c743b687650ec6 0x12c04080c48b57 0x21941ca841510ba 0xe9c2268635115a) (w 0x11742b9408186b2 0x6ac623821112b6 0x19ac52d40c58466 0x1d2c28f877513de)))) (q (q (q (w 0x14bc3528233018a 0xd643b5841f0e02 0x1d9c3b58d210ede 0x20434e445d8006) (w 0x20638787050df6 0x353c29783591ab5 0x107c450887d0102 0x14be001843d0276)) (q (w 0x15ce0d582a51489 0x35944e6845d0a5e 0x18160d68a828a5f 0x4c4097c12f0021) (w 0x18c416e85548c63 0x1f1e11986050df3 0x14be21e845d0a5e 0x117429787c70c95))) (q (q (w 0x15cc67a445d887a 0xc3b48d65139a 0xc22e87690f8e 0x21d4358445d887a) (w 0x16aa297cb2902be 0x1ddc22e803d083e 0x1fb44f745738006 0x15ce2b985ab939a)) (q (w 0xca23e3c82d0cf5 0x298c07483a10bfe 0x158c63b83950732 0x18d42fa85a7115a) (w 0x1b0c203844b0c82 0xb443ab871b0122 0x356c1ac852b0a3e 0x112a2b1c41f007a))))) (q (q (q (q (w 0x18d420a839507aa 0x168c2ce88b30c2e 0x20e436b43d58b3e 0x158c3e6875f07aa) (w 0x356c1ac89a7023e 0x138c43e888d0122 0x107c22e803d1142 0x245a1eaccff113a)) (q (w 0x4ba22ec1af01e6 0x158e5be844500c6 0xf54427c45d05ba 0xf562d58573087a) (w 0x11742b182c30a55 0x16ac3b487b719ea 0xf543dc877d0f5a 0x287c21e8003083e))) (q (q (w 0x26cc0a4888287ab 0x2f346b041498006 0xf540a4803d0ed6 0xc3ba8003087a) (w 0x51422282a28293 0xb6411b88bb0c22 0x10f41ea81490ae7 0x15cc3b441498b56)) (q (w 0x10f41ea80030292 0x247c28141498b56 0x23f434589250a96 0x1054315886511a2) (w 0x13921eac4a506b2 0x215c332868b0a66 0xe94252865911b2 0x140c68d89248a07)))) (q (q (q (w 0x1dd41ea83bf0ed6 0x1dbc3bb87630ee2 0xd121eac41f0ece 0x2e22299cab50066) (w 0x15522b9c1ad0912 0x15cc097ca2d025e 0x15ce1ea82dd0aab 0x285c2d5cc911a2d)) (q (w 0x21f4450889d1a3e 0x15cc20f884f007a 0x10f40a483d5107a 0xe943e843d58006) (w 0x2cbc177890e8ae7 0x196446c88570cca 0x35ec33242ef874a 0x1ccc0e3890f00a2))) (q (q (w 0x124c22b86490b7e 0xe9416882ef126e 0x1dac1ac81b9094a 0x1db43bb87630ee2) (w 0x7dc38e87670ede 0x8841af8a72909f 0x98417a89370922 0x18dc2fa88d91112)) (q (w 0xa2c22586410c6a 0x1e943a886c9030e 0x1eac3bd87a3197e 0x3502429c79f0f42) (w 0xcb40d683ff005a 0x32fc24848598df2 0x245243ac7ab0f46 0x23f431a88751282)))))) (q (q (q (q (q (w 0x70420c862b10ca 0x114c15e82bb021a 0x21641df84f705ba 0x23ec51a4859883e) (w 0x14bc040487b8efe 0x854325807d10f6 0x7d4115810d0426 0x2e2423a8447039a)) (q (w 0x214c09d812f035a 0xe2c16e81cd16fa 0x21642008a5b0712 0x138c42781f708a6) (w 0x6b4239452f883e 0x14bc37c8853865a 0xc271841f109e 0x14be21e83d50292))) (q (q (w 0x8741d282ef0aed 0x1dc43b5803d124a 0x1d9c3b787770ec6 0x61c4bb89a88aef) (w 0x1dec3d287510d92 0x1fcc40b46f98f3e 0x1dfc3df88fb124a 0x1b423f9c7c50f7a)) (q (w 0x1e0c3ac87d11352 0x17d446c884f96b2 0x1fcc22586410c6a 0xafc0a581c102ca) (w 0x100422980110262 0xe5c1ac857290b3 0x208464145738732 0x1d643a487d090f7)))) (q (q (q (w 0x17b444482648e93 0x1be469789a9080a 0x32fc3d287510d92 0x1e843c687ab0ef6) (w 0x20438548ab8f3e 0x2b342d3815f1177 0x1064055862f0c96 0x4ec20f810d028a)) (q (w 0x239e34887c4919f 0x190c42c84010df1 0x3d427b84f300b2 0x2a6c15e82bf0022) (w 0x292202cc5630c62 0x1e9469788ab0756 0x14943cf87ab197e 0x2b3462d88ba857b))) (q (q (w 0x4340e085090c96 0xaec1c1838b0156 0x13cc21c8c6f0cf6 0xb414f854307d2) (w 0xcb409d83ff004e 0x114c2bb845d057a 0x107c271803d0006 0x9c2788ba0804f)) (q (w 0xc229857708ba 0x5c43f94027883e 0x1fce3bf870b0d9a 0x1d2642e87491a75) (w 0x43415f81c1109d 0x17d443288d90e92 0x347c22586410c6a 0x9c20086f90fe6))))) (q (q (q (q (w 0x15dc01e805908ba 0x10f41ea852f08a6 0xb7420f80030292 0x52421e84530aee) (w 0x9e297841f0006 0xf42528d211905 0x1ddc3b187710ed6 0x243202cc7670ede)) (q (w 0x11742b143d387a6 0xd645a8885e8aef 0x1be63de87bf0d5e 0x1f1a3f9c21d1379) (w 0x233c33d484f8c62 0xa41ff83bf09ea 0x11cc15e8ba10066 0x138c196845d1582))) (q (q (w 0x213c01e841f00b2 0x1641c58383194a 0x3ac63b4059883e 0xaf63ad87110da6) (w 0x11b21c5c27117a1 0x1641f783f31202 0x14bc01386850872 0x52421e800307aa)) (q (w 0x23d46b78c80804f 0xcb40d6847108ea 0x1ec425282dd025e 0x35bc64140598f66) (w 0x12943d680590e76 0x1da43be87b10f66 0x107c013879d0f72 0x9e0a4843d0006)))) (q (q (q (w 0x71a02cc2d911d5 0xf242df8011008a 0x1a144c788530c92 0x24dc249845308ae) (w 0x1dac1ac84a50a06 0x1dbc3bb87710eea 0x7dc271841f0ece 0xf5616c8554838f)) (q (w 0x2f3468441c7838e 0x1a6221cc76b007a 0x2c2c5f086a301d6 0xd645ca88a11a2e) (w 0x5940c58d5b10fa 0xafc0e0803d00b2 0x10e416c85630c62 0xc0a4883d038e))) (q (q (w 0x115e21e8027083e 0x23ac0a282a318d9 0x10e416c845708ba 0x10f4001883d038e) (w 0x33d20e3c0270292 0x1eb41ea873b179a 0xc0e38769107a 0x71e0138149087a)) (q (w 0x1c0405b89950d49 0xf561ac81b90586 0x1d9c380871f0d89 0xf5401e8bcd0e96) (w 0x1dbc3bb87710ed6 0x51444143d58ece 0x10fa21cc2d9088e 0x1aac2938d030802))))))))) (q (q (q (q (q (q (q (q (w 0x1e7c3d58cbf0f4a 0x1efc3f286f8887f 0x8141c58c7688af 0x18d443f85a7115a) (w 0x2b34040844d0c82 0x10fc0c58d0c8717 0x1e7c38386c902e6 0xafc0e08456887f)) (q (w 0x115e16c81450316 0x26cc15f825b139d 0x24422b82fd03c2 0xb6420f87bd0e16) (w 0x31ac0e0838a88af 0x5940a2818b057e 0xe2e16c813b083e 0x2b3412d815f0101))) (q (q (w 0x1d2431785a7046a 0x4340f082be8103 0x115c1c582fd0102 0xb6409d841f087e) (w 0xb6421c8577007a 0x1c22040c41f07aa 0x1b2c39d87530e3e 0x1eb416c84390aee)) (q (w 0x2043ce87690f66 0xc20f8027038e 0x2bc2013c149087a 0x20617882150586) (w 0x242a013c629004d 0x32420a4c3dd07d2 0x52a0e3c1870516 0xfa45d0438b8586)))) (q (q (q (w 0x87467b820087ab 0x1c0467b8c9687d3 0xa2c5fd44398ece 0x2ae436286410586) (w 0x107c20083e30896 0x10f63b586e30302 0x1d2c21e829f1121 0xf0221ec50d0ec6)) (q (w 0x10dc21a83c194b6 0x3424286843d087f 0x342221ec003004e 0x5b44ba44578006) (w 0x107c371870119b2 0x1dc41d2876f0ed2 0xc3b380271782 0x10f422b850d087e))) (q (q (w 0x125c001876b004e 0x2444d3443d804e 0x1b942cc8782887f 0x21411188c888af) (w 0x20b46a2843a892f 0x8cc30281d90cd6 0x1f435b8527950a 0xd643a38c97132a)) (q (w 0x28dc64d851f111a 0x9c20f88a11ab6 0x14be67a887d087a 0x33622aac51f0f6d) (w 0x326c4468b2f10ce 0x15544508d5b1a2e 0x107c297816b10fa 0x1a8c29387308a5f))))) (q (q (q (q (w 0x325c4ca807d0122 0x1d54370841f0dfe 0x1bfa293c75306b2 0x18d443285559272) (w 0x604293875b165e 0x1b843aa87590e9a 0x107c29787530ea2 0x9a293c43d004e)) (q (w 0x149e293852f8cc6 0x3322040c08105e9 0x6b442981cd165a 0x196a2bbc2e1025e) (w 0x327c41c86298b4e 0x22341ac86d70122 0x228467a8d5b0a3e 0x16ac44f46499452))) (q (q (w 0x327a2d5ca170c92 0x112c514863511b2 0x32441ac84070eb6 0x1d7c3aa87590d86) (w 0x285c43e85ab0ea6 0x10d41708577007a 0x107c013843d0a4e 0x16ac2c38a028b57)) (q (w 0x9c293843d191a 0x279c58a4527913a 0x19e45da458785b6 0xf2427a85ab85b6) (w 0x8bc1518b308c93 0xb6c475818d1512 0x19ae013843d0a4e 0x276c27981e7176d)))) (q (q (q (w 0x23ac514814518de 0x149c16d866b086a 0xffa33cc027087a 0x15dc1958cbb0a66) (w 0x23ac63784f509e6 0x19ac21a86790b0e 0x9c21e852705b6 0x149c646852f0a4f)) (q (w 0xf52293c027087a 0xb7c55c43d587c6 0x149c21e850d07aa 0x328407a43d5804e) (w 0x2a8455c83dd0c86 0xe2452d81e713b6 0x10f41ea82db176e 0xf5601385270a1a))) (q (q (w 0x10d421b850d0781 0xf06013852707aa 0x18d459780c50ee1 0x10e449c803d10ca) (w 0x1d9c3b78701023a 0x1dac3b186e30302 0xc3b483c1083e 0x8540488652823b)) (q (w 0x114c01e84a3034a 0x3144838471189e 0xed41958a290906 0x1dbc38089950d4a) (w 0x23c50d40c58ed6 0x267442e84150116 0x18d44568865135e 0x3143b883a5165e)))))) (q (q (q (q (q (w 0x1d9438e870102f2 0x1dac3b783590ec6 0x1d9c08e8435065e 0x9c001841f0ed2) (w 0x2bb420a40c58782 0xa945bf411d86b2 0xf76520891687ab 0x206a1f1c24b18f1)) (q (w 0x3c409944398496 0x11741f187c70872 0x10e61e080c5004e 0xf5617083d50ac5) (w 0xf0401380c50872 0x260a21ec52f0873 0x128c3b8858108ea 0xcac4ee8a330ffa))) (q (q (w 0x10d4001876b0ece 0x1dac3808179087a 0x10e401380030ec6 0x10f41ea852e887b) (w 0xf561e080270872 0x336437182e7016d 0x5cc225863510ca 0xf435286c50b02)) (q (w 0x1dac380803f132a 0x1d9c175841f06b2 0xb9c331876e85cf 0xf041ea80270ed2) (w 0x5fc03544398006 0x1dac01f803d0872 0xc3b482e70ede 0xf041ea802705d6)))) (q (q (q (w 0x11ac20683fe8007 0x1924078850514ee 0x92c55c87190b56 0x2e4a035c2db0292) (w 0x9c1ea806b18de 0xe1e080030496 0xc0628cb30cc5 0xf8c008406b804e)) (q (w 0x143448583c908ba 0xe241728b18818b 0x31403589b114b6 0x9c1e080030a1a) (w 0x147c29087de8007 0x2b4c0788010804f 0x2b5438a406b8506 0xa1411f88e8818b))) (q (q (w 0x5260d58ab10506 0x9ec008802d0425 0xb45c7417f8492 0xe265c885b285cf) (w 0xf21e0cd410079 0x1f404383d5841e 0xbe416b825087c7 0x10ae2158d848873)) (q (w 0x1c243878d7f0e01 0x1664371443d8e0e 0x120e3b487670ede 0x149e0ae87f7179d) (w 0x1342297c08502c1 0x4543da453392ba 0x3ac3d383a51442 0x1f0413486f50daa))))) (q (q (q (q (w 0x158e0b282670316 0x15de23a81a508e1 0x87440b85c11191 0x9ae048821d04d6) (w 0x13441388b630cdd 0x1ad45b8821f0b92 0x1f022c3c7a70122 0x109c3da4599874a)) (q (w 0x1926169854e8b83 0x1f82329cb6f1301 0x26042898405194e 0x296c191844d1002) (w 0x137c5f483850736 0x17ac31a8c4f01be 0x16742408215042e 0x31dc3ec88c90d6a))) (q (q (w 0x1f2c135809102ea 0x1e9c013872b0f2e 0x1b540b8828b01d6 0x296c6a541758f82) (w 0x8cc06f84df070a 0xf417580270902 0x9ae133826902ea 0x36c09e81530de9)) (q (w 0x16545f481070586 0xe1c08686410bea 0x296c3f68803089e 0xa2c07580270802) (w 0x41206dc6d502e2 0x1ccc2b5804101ba 0x100c20286030af6 0x20e4400808b011e)))) (q (q (q (w 0x17cc2ce859310ae 0xa2c07585eb0bde 0x37611083a502e2 0x4f620184050c05) (w 0x23c13180b911d9 0x165441c81070116 0x200c22786410b4e 0x276437a466381d6)) (q (w 0x1ccc60082cf0fc2 0x3745f48663027a 0x1cac3cb87cb0442 0xe9436a81710516) (w 0x19ae1b687a70f82 0x15ac2a3811f0865 0x101409e8913021e 0x2cbc40084010806))) (q (q (w 0x11d42ce885702ba 0x22c04785eb0be6 0x19ac46482f513f6 0x1e5c3e5832106da) (w 0xa2c07580270e56 0x1f041d286d502e2 0x11d45c3410f8f4e 0xe940b882eb13f6)) (q (w 0x1dcc0e682528867 0x2fa439982c3058a 0xf439580dd027a 0x43c52d843302ea) (w 0x1e9c36a828b0f82 0x1f2c3cb8267004e 0x30142548a4881bb 0xdcc47a44a99802))))))) (q (q (q (q (q (q (w 0x18ec45688d1133a 0x26721b9c3a50c6a 0x2cbc1b8837912de 0x1824328847f06e6) (w 0x73457f4373874a 0x12a43f082c50ee6 0xe940ba803d17d2 0x5c411083730e66)) (q (w 0x1f6452d84330e56 0x1e9c36a828b0f82 0x1e5c13380270a3e 0x2e408241758f96) (w 0x22c047856b0082 0x16742c9883902ba 0x15ec0ba85eb0bde 0x1cac20280dd06e6))) (q (q (w 0x10cc110817101d6 0xa2c3e0810f14b6 0x9c28f87a70daa 0x2e63ec879704ce) (w 0x198c32085f517d1 0x10cc11080b9089e 0x1f641d2810f14b6 0x1e5c3e5809b04d6)) (q (w 0xa2c3d380270e56 0x9a43e086d502e2 0x36c6a540b984ce 0x1f6410a848109be) (w 0x2b1c04284971192 0x5c43e080b90d6a 0x1e9c01382eb0516 0x1b54133826901d6)))) (q (q (q (w 0x113421287b48173 0x1f043f087a7074e 0x5bc0b0859d0c6a 0x1b5407587a7010a) (w 0x2ee4633867681b7 0x79c63284b508b6 0x1ad411d89c301be 0x9c2408bc101b6)) (q (w 0xc841db40db84ce 0xeda06ec3491226 0x9a405c878701b6 0x18141a6410f84ce) (w 0x1f4048803d15d2 0x181c1b241758d6a 0x10142fe85ad0c1e 0x2cbc227842d084a))) (q (q (w 0x18d42728397072a 0x168c2ce88d10c2e 0x158a11dc17302c2 0x5d4135c18b1952) (w 0xdb41c387c10476 0xd2406e8475021e 0x1e9c3cb87cb0736 0x36c3ec86d501d6)) (q (w 0x99c01386b504d2 0x3763f080b90f0e 0x2ba4087c6051a39 0x1ad403e8091007a) (w 0x9454f8a4a82eb 0x1ad411a8027169e 0x9ac3e040278f0e 0x1f643f080dd004e))))) (q (q (q (q (w 0x9a405c878701b6 0x1bd2013c6b504ce 0x158c3e080dd8b82 0x1e1c06d87d90316) (w 0x8ee13382690172 0x11fc47a848d0fcd 0x8665f6881d0432 0x8c10c88850079)) (q (w 0x193c32f86070652 0x100c20286010b5a 0xe54597844f06e2 0x234430b8635072e) (w 0x20e40b985a30b3a 0x8ec2cc81750f82 0x1e5c3e580270a8e 0x1b5407587a70a3e))) (q (q (w 0x2e43c380db0fb2 0x9e35a826704d2 0x5d40c580dd0ac5 0x113c32085a71072) (w 0x10043e08173074a 0x1b543d386b5004e 0x2e43c380db0fb2 0x27a013c26704d2)) (q (w 0x181c1948001002e 0xdc430185ad0b06 0x2cbc09d8403080a 0x1f2c3e0818d089e) (w 0xea404d86d50f2e 0x170444186f481bb 0x16143e080dd165e 0xe5c1ca859d0c6a)))) (q (q (q (w 0x5bc0b085a30c2e 0xea404286d501d6 0x1e1c06d87d9004e 0x1e9c13382690172) (w 0x161c2bb8bec81bb 0xc9406e8745043e 0x5842d18617072e 0x26c04283a902de)) (q (w 0x1e1c06d87d9004e 0x9a407587a70172 0x9ca013c6d504ce 0x57416881fb0186) (w 0x17645f48a6905ea 0xa2c07585f50b4e 0x30e3f78a688173 0x85467740db9046))) (q (q (w 0xbcc5f282f1050a 0x5d662b839681bb 0x1d745e6821d0f0d 0x63a0fdc7c1004e) (w 0x187a10cc0ad00ea 0x2443d3423b879e 0xa4c14b81a284d3 0x1f7c20386d484d7)) (q (w 0xdce048839686cb 0xbd414982970ad9 0x31521bcc72b0f96 0x1bd43b98387821a) (w 0x2a94412815f0402 0x1e1c0bc859d0ffe 0x1f04013875d179a 0xe74211844c879f)))))) (q (q (q (q (q (w 0x18d41bc86030867 0x1ed404883cf0bd6 0x1e1c0bc86d50f4e 0x1d743cb87cb179a) (w 0xde638987c1004e 0x1f045e68ce70079 0x9c3ae8787053a 0x116c1148b5c879f)) (q (w 0x131c1e781ab1696 0x1d743c38bcd007a 0x269a1e7c7c1004e 0x1f4c3b98425024a) (w 0x2da40e881cd0fc2 0x1c4c03e86d502e6 0x83410887a70f6a 0xf3c3ec82310356))) (q (q (w 0x9c3ae8bcd007a 0x113a1e7c7870f82 0x161431a80a30206 0x168c2ce8223092e) (w 0x58435a8ac70f4e 0xf3c3e0807d0126 0x12361bd83b68207 0x1d7224bc8b7135d)) (q (w 0xb9a254c027188e 0x6ac13e8aad03c2 0xb9e25480270eba 0x120464e83f71179) (w 0x22fc0ec82548953 0x9f425487d90206 0xf3c38981790356 0xb9c36a800f0f82)))) (q (q (q (w 0x2ac4013875d01ca 0x208a081c0270eba 0x1ed438983a51172 0xffc03e83250f4e) (w 0x1b540c38a5b151e 0x3643b983cf0f82 0x1d74081827704ea 0x12fc06f40d9804e)) (q (w 0x1c4a254c22d05cf 0x17ac2ee82ad0226 0x233437a88c30892 0x33c25487d901b2) (w 0x1f0411f825501aa 0x40c36a8285079e 0x290414140d98ee6 0x12a60d580270eba))) (q (q (w 0x366013875d01b2 0x1ad22b1c4a105e9 0x854111820f012a 0x1f643d383a50ac6) (w 0xafc5d18af90022 0xa1406c81cd05be 0x1f0408186d5030e 0xb7c44740d9879e)) (q (w 0x9c3ae81030016 0x1f6456384a08ac7 0x854116822b05ea 0x40c36a8187050a) (w 0x21da250c3cf0f82 0x1284013875d039e 0x22fc3ae44a181b2 0x33943894577804e))))) (q (q (q (q (w 0x17ac2ce88bf00fa 0xb0c17484490dea 0x73c2b187730942 0x1b540c3828501b2) (w 0x1f04013875d0206 0x73c45f40d9879e 0x1bd2250c0270eba 0x61c49882f10716)) (q (w 0xe2e1e787c10daa 0x39c07484051821 0x215c297844f089a 0xe2c2f585f30b3a) (w 0x6443d38ac70e26 0x24c02e80550d6a 0x1f2c00780450942 0xa14175872b0f2e))) (q (q (w 0x1f0408186d5030e 0x15606c87e1079e 0x30141c5c0e70ad5 0x57c0b08053080a) (w 0x1c4c1ca844f089a 0x4c04a87a7158e 0x61c39587970f96 0x167403e83cf0f82)) (q (w 0x17cc42b85eb115a 0x3014029856a8027 0x99204ac44d072a 0xe941ce87d913be) (w 0x101404a839b0882 0x149439587970f96 0xf3c3e086d5030e 0x16c204ac0d90fc2)))) (q (q (q (w 0x200422583a117fa 0x57c0b080e9012a 0x1f2c11587a70e26 0x1f040c385250f2e) (w 0x22b42ce807d079e 0x215c2f688890bd6 0x4c00880b50be6 0x9c36a80d90fc2)) (q (w 0x1b54009809700aa 0x4e02a80d90fc2 0x83204ac2490571 0x73404a8011005e) (w 0x85437a87730586 0xbd44988a6905e2 0x1b540c382850026 0x1f04013875d0206))) (q (q (w 0x15406c87e1079e 0x8fc25440138aee 0x29a42f585dd0556 0x7040e687730592) (w 0x3643f080550026 0x40c36a8187050a 0xf3c3e080270eba 0x1b5414c88c88027)) (q (w 0x2ac407287131a3e 0x1f7c1e782eb0f82 0x83410a88bf00fa 0x9c3ae80130356) (w 0x1c4c68f88c8805f 0xf3c17587c101ca 0x17cc29681c480ab 0x6241d782f513f6)))))))) (q (q (q (q (q (w 0x8b411587d90d6a 0x83410a802f050a 0x6ac3ef83cf0f82 0xbe013875d0026) (w 0x2d60a984350fc1 0x3541a288c30592 0x294c22d82ab019e 0x7440f281e30ee6)) (q (w 0xbc0e083cf039a 0x1d740d58283047e 0x3662f585dd004e 0x33c06a83450169) (w 0x294c461845b14d2 0x7340e881e50ee6 0xf3c06c82f10586 0xa041418285005e))) (q (q (w 0x2d6013875d0356 0x2d406cc1790e25 0x1ad205ac3cf0f82 0x33b43d380850466) (w 0x116c10a82991192 0x256c38986d51a3e 0x2d40728a4103ba 0x4c3ef81ab005e)) (q (w 0xbac3e080270eba 0x3643e04013879e 0xa5c36a402f879e 0x40e0da81fe816b) (w 0x1f04202840306f1 0x1d120c3c0130e8a 0x716389801304d2 0x101415cc4030b5d)))) (q (q (q (w 0x113c2268371080e 0x101c15c4371872a 0x41c1318a7c8573 0x16c414c8bff00aa) (w 0x4c3a283cf0e56 0xae42f585a10b26 0x18d41b883a1073a 0x5842d186170b3a)) (q (w 0xbc0e2871301ca 0x9c3e086d50f4e 0x1ed202ac7cb0f2e 0x15430081078842) (w 0xe841ce82b90896 0x1e5c3e587a706e2 0x185c01386d50f82 0x5842ce86350b46))) (q (q (w 0x1c4c01780e5038a 0x7c0da88ec805f 0x80c10080bd00a2 0x169c43f816102be) (w 0xbcc134805584ba 0x1cac3cb87cb05ea 0x17d40098745079e 0x6d63e0844f0c82)) (q (w 0x98c08583370081 0x1644077829305e2 0x157c004857914c6 0x57c05e802100a6) (w 0x24463b8373072a 0x6d410d82170f4e 0x17d42d38595115a 0x1f2c22786410c6a))))) (q (q (q (w 0x1f04013872b0f2e 0x1060098745079e 0x12bc2108b3d0925 0x4b4330860306b2) (w 0x3be1ce83a10ad6 0x7c07781230f69 0xafc3e981c1040a 0xb3c3b987e1186a)) (q (w 0x1e5c3e582c505a2 0xe6c26387c10e56 0xf3c10a80910082 0x31dc05e887f021a) (w 0xb0c00987450b4e 0x1440d3820481df 0x2f443f80910ad2 0x42e2da85a718ee))) (q (w 0x298c08580e90da9 0x1f2c17880ef14fa 0x85c013872b0f2e 0x1d142d38c77079e) (w 0x14aa077c7a70026 0x313c616410b980a 0x1f2c08587e109ba 0x42e1e787c10f2e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1990877),(3,36271648783038509220282407),(4,14794586003383372562438),(9,16241778802),(13,6125535304633078786466832821059618),(18,7674746351356409421964),(19,16241279031),(21,1630345),(23,16241582194),(26,16309379102),(27,127558516916398),(30,1425454),(31,100611824025647),(32,8928737590416823812127),(35,2535548817783202240660741470543901),(38,91284894117785883143168038),(39,8296332496021207130562548075782162),(42,589385676195802809921743210661550512922638),(44,9150454358104572428445),(51,111612913737874),(53,824256600089084042),(64,96720965439677298989531168),(74,6936818045461833425043),(78,10551947467966604615705),(79,45199187740554295383354310704821780488),(90,1089933786348986409),(91,869298093920854161),(92,4828281495608178119291935910309700216530485254),(93,16980516894),(95,264946977058585738679398146065),(97,10588994084000791724064),(98,76171477058537498595442720),(100,127242468005662085500534803),(102,8117414157133615882380),(108,1089933788496535585),(109,309512515282083774287235506190),(110,11806740428032691372064),(111,136905372827824),(119,589422233535836660993753506444393620693019),(126,1072082975572320985181528924174),(129,11142090152090762821673),(131,1089933788496765013),(132,34458075653734221088358466),(133,4549681453878720348198738328479341856466370592),(135,792729752423243918),(136,1012654900665982928595003260938),(142,32342160285473544417697806),(144,1134992873239355453),(148,134156727820466),(149,104581381609606656260014171),(151,8965964399368870273158),(154,12483526811),(155,102266997989527),(158,123314123386405014953541657),(159,106114751668380),(161,309514329630138465305336471574),(163,62871116281940435107168392),(164,453138950417373309717425946650),(165,6936696433977169428620),(168,8855085730907570954278),(171,2974049),(172,9187528012229667905686),(177,874059421176295198406792937531),(180,10552672603039532548143),(181,12886179873),(186,12323469967616364896270),(190,96768768688143),(191,56524034381555443589898378),(193,1080943082922844193),(194,12987624852547017867296),(195,1089933787959525401),(201,106115221397649),(203,5821333838919109726230351664373774),(209,1819509228529057826),(217,127556637876270),(219,1621361843598065703),(220,309519165923789313520307920956),(222,12214755358),(227,279803768724178326555627741209),(228,1342130966160039946),(229,1342130966965346314),(252,1059696320886729280101571313679),(253,1089933789570146351),(268,62871226962407076387733640),(285,34458075608697675058839570),(290,36272091640008663909163026),(291,8117414171977022914708),(297,1089974476467519658),(299,309520072839559989372977274906),(300,279806791223248854758038175773),(301,1179681),(303,139104395854013),(304,114859759342597481028821024),(306,517249969341432039186687935647780430217282),(309,14905419607258008141849),(311,623978000606476453233373339680),(326,85766269313055),(328,1116998272918487097),(340,10551969999160760197152),(350,86447051359318076710838304),(357,309519165923766794971609792538),(371,139104932995248),(375,7362824205291480153206371719323709),(392,66498742345054909403119756),(394,869298094524997788),(397,14794739153262386675778),(403,1032515439619671655611281924127),(404,179225227747334),(409,12765849529274463830094),(415,1589821252104175642),(416,1139540462124204220),(417,104580717175522187203534930),(418,15168250022),(419,136905372598448),(420,1135044011537080521),(422,6493974569610265067654),(423,10552240221736747139086),(424,15637487750),(432,20771479611373918284407259527203119136),(433,12175328513094859710474),(434,1117025756146049113),(441,12322785372643577421855),(442,517249969260297448407461202620828797698114),(443,29319845686888028120154144),(447,1121502422369714342),(451,102814873640987),(452,102816082608267),(453,1012654900665982928595003195398),(477,16107839632),(478,14295900304),(480,102815478431790),(482,1522279351851835410),(487,16241279040),(489,309519165923766780676683456544),(490,96768432914478),(491,4612122915974116999197),(492,39881586343669805999375561905334886414),(493,133605831155925),(494,1094477526070509706),(497,792726998207307791),(500,91280762078642418556985386),(501,7708093149182888012823166202634266),(504,1860037229746470986),(517,114856808354456192248676430),(521,132506990280785),(523,240188176272891670371462545434),(533,4612095886679368613917),(537,12986944727088460570656),(538,139103053611165),(540,7121271974850895151250),(542,70729023338863350105104414),(543,264946977058585746925802479642),(545,869298093987963025),(546,1094478076094898330),(547,103366643802266),(548,11806353092076122865689),(552,240188176272918688670088126495),(554,23757406307),(555,38883813485617791311710777597212483598),(558,133603213631623),(571,62871706699349633019265160),(572,1080949679992872993),(573,37783211921949166198521888),(574,7627077364375599745621268613234728),(575,1621361843598065704),(577,579412159191968562960497106958),(582,131955422748872),(587,10588940058398791647246),(595,710651029405472784137509625887),(597,1139543212648169617),(598,37480722275694266527842370),(612,1139547610090799308),(617,15906709713),(620,106115489980449),(624,1085497268139327633),(626,111225787599529900205940815),(641,898782251917670068164460511311),(642,133605830877331),(644,1080969473349263407),(645,13724936103172250435636),(650,1117027414004564156),(651,131947905556497),(652,9298262511619103187123),(657,213863065600054),(659,86445058993852977741291542),(660,264948790484262719457119920175),(661,37783396411922745173442592),(663,10551893412126692392977),(665,7464223873908349414731395671326754),(666,9335115454173991379099),(670,131957033476281),(678,114854852747382799903588395),(682,856709517258293228830286331933),(683,1139544862318362829),(687,14351864145614343323654),(688,1860046026913366058),(690,10469777441),(691,1747451634491129890),(692,14942159955973048975366),(693,15089733908562725388294),(694,1842027226665910306),(695,3449143),(696,3894502450994833706587220494114848),(697,827016490425324027076103684110),(698,3547451),(702,827035228701664509740657795086),(703,2957581),(704,1116994968679555130),(705,3350797),(706,3481873),(708,3547409),(709,1769969632627982370),(710,106115557163168),(711,3350805),(713,3449113),(715,911194295558210286089262456862),(717,3547421),(718,3383583),(722,3514655),(723,3547423),(724,1787984031137464354),(725,9334921798841399476370),(726,14499591248083033849922),(728,222109402808374),(729,846779546028261515),(731,227808473021317092718367973402),(732,3186987),(733,129206173786266),(735,3350827),(738,3481903),(740,34155991687194967395319822),(742,3350833),(743,132503029661712),(744,1135043453593067613),(745,102266796662923),(746,1292586425543950368),(748,3547447),(750,3383611),(751,264938815628572115872812056590),(752,32342381569829139229523994),(754,41875550224940676663520618621694238746),(755,3350845),(756,49481177620495),(762,3547457),(763,3187043),(764,136345952133198),(765,224308426063926),(767,3187015),(768,14942313105852063088706),(769,15052993570294320398402),(770,96768768483463),(773,3318091),(774,1139544860908855483),(776,106115422945456),(777,3023183),(779,3481935),(780,3514703),(785,1090000867430719627),(787,940939013525403965817992208413),(788,2973983),(790,3514715),(792,102814874558598),(793,3579064710499651502097),(796,8117436688325892325524),(798,34156139369260889183739936),(799,12987642871346728017952),(801,9187577560621595115670),(802,134704335896755),(803,139104530219221),(804,14020088509750529499165),(805,12886081569),(809,9298280542513911234771),(810,139103993348283),(811,264948790484262715057731133471),(814,1058448728514674830),(819,104580938887724695827374139),(820,616566981956874076480680189984),(824,3416435),(826,297140974714950986839901093940),(829,12550815898),(830,134156727574675),(831,1562766664964194318),(832,101167351906343),(833,3449209),(835,133605831123122),(836,24181431311140196295327758),(838,29319698112943136233275424),(839,102815746965565),(840,1080992561818869856),(843,57491443542417847953778846112267059206),(848,132506923434129),(864,10552672619530864033806),(879,34155991763778153507848224),(894,8965982360984378499136),(908,14832705692),(921,123616834470152191827386402),(924,70728875494694784866934816),(926,1288114707726852110),(927,911199133549191299056666550380),(928,1121502422705299616),(929,15975290227836303171606),(1010,783705507583754289),(1011,1639378441399517260),(1012,56826413437437686773571754),(1013,12322934001327489499206),(1015,2629919),(1016,19647258425742143007178777),(1017,279805884528888647386187292704),(1018,136355548889177),(1019,10551947470165694996502),(1020,1589806406348177440),(1021,1292568830941724704),(1023,3383599),(1024,12986944725439260139551),(1025,29319698112917294823981078),(1026,279803768576604364068803043350),(1027,1418687215110324256),(1028,1445681871819456526),(1029,1059731987518848873676346228762),(1030,119311240405195),(1031,1508768004556062768),(1032,594282553597862061690189906060),(1033,1053908840372248633),(1034,12953296929),(1035,11806425149669892284448),(1036,1080949679992873053),(1037,1116998272986529942),(1038,14206428078128464511811598),(1039,96719821358681035907727392),(1040,1080992561818869790),(1041,10551947470165694996494),(1042,86441775180659589822799886),(1043,11142315338119512449038),(1044,16644980814),(1045,1080963972637270070),(1046,1094477525801844870),(1047,129207850967130),(1048,13423141001),(1049,132506990739631),(1050,8560077448862814265434),(1051,1364608281359892494),(1052,10551974489564368805902),(1053,16980541611),(1055,309514328670813196232205615135),(1056,1139543212648243404),(1057,19647110820272602746191886),(1058,1292559484488826894),(1059,14508844000472858901004302),(1060,127558516924591),(1061,1121528813534503087),(1062,68311392898444385069744174),(1064,19647258394216945615552526),(1065,15168036999),(1066,1715924790516776992),(1067,3514721),(1069,1445708812874547232),(1070,12765628834750780792858),(1072,3121473),(1073,34712057846538332384453968760861426198826306830402),(1074,3383643),(1076,12802549347244810297376),(1077,3416379),(1078,3164365415521162457197691200069661),(1079,3121499),(1080,12953518240),(1081,72539681625894416395173928),(1082,109417084915129649931599914),(1083,100617126535338),(1084,29319845722916825407553568),(1085,326709954698558637939305040810972184576030),(1086,16644489294),(1087,3547439),(1088,106114617294987),(1089,106114617442461),(1091,100617260753046),(1092,3416445),(1093,14315123807345938333762),(1094,16644489246),(1095,6936818046562217615494),(1096,1139547611231617208),(1097,106115422945458),(1098,103366643826827),(1099,1058448728581857446),(1100,500184299868763656465291255862),(1101,136355683762240),(1102,136352328237120),(1104,16644489312),(1105,1139547611231699122),(1106,133606502391978),(1107,19647258394225192422604814),(1108,100617126535310),(1110,3383631),(1111,2892111),(1112,29319698112943135964528654),(1113,3416411),(1114,1135044010932404336),(1115,2744607),(1118,127556637876399),(1119,100617059385486),(1120,1134992872366907451),(1122,139103993299101),(1123,9298212941231439749181),(1124,19647110820264355939139598),(1125,85768349671451),(1126,1139523416203935892),(1128,3481969),(1129,2914887322415409610766),(1130,16912711773),(1131,15772238013),(1132,3383659),(1133,94905289007684416478355482),(1134,11806208971939372072977),(1135,136904835760332),(1136,131947905630289),(1137,6936818045460759527558),(1138,136905506963669),(1139,1135039063197065312),(1140,19647258443769736931311642),(1142,247607957051741242705001398278),(1143,1085481871687942319),(1144,2920931929297993432087000225538080),(1145,9150639005139001606187),(1146,13577312604388730871887),(1147,129207784136843),(1148,129207784038539),(1149,100062001111097),(1150,3481963),(1151,12685009038),(1153,3416427),(1154,139102985756733),(1156,1080959577744744497),(1157,1099011913835569335),(1160,9298212923638247186507),(1161,9298280542513307254996),(1163,1094477526070509718),(1164,1094477526070542490),(1165,106115422830746),(1168,12987052816778924392473),(1169,1292583126337929242),(1170,109412398870107956041179215),(1171,3579078226246335963158),(1172,1135009369000501275),(1173,131947905556510),(1174,132506990485670),(1175,16980541660),(1176,11806479192865420607517),(1177,139104933011676),(1179,13356005721448725102666),(1180,104576031414278396255133725),(1183,101167351906350),(1185,8965941876972687024262),(1186,96218744414354),(1187,1085495068109471920),(1188,29319698112917294823981070),(1189,4612172457219889520669),(1190,10551803340134145040406),(1191,1630397080533745738),(1192,16643448856),(1194,139101174431919),(1196,616566981956874076480680198176),(1197,96768768655499),(1198,4427691495237074878498),(1199,37783211944481459865616416),(1200,37783211944482009621430304),(1201,309517654397557380915957006361),(1202,1585381974309830688),(1203,73450914529229594131062918),(1204,4612122915974116933661),(1205,1121529914053034197),(1208,1589803657770450970),(1209,111225344855148633803726895),(1213,37783212016548400826384464),(1214,1117024664151457990),(1215,443220316574990212290379595807),(1216,136905574195416),(1217,34156139369260888915304480),(1218,1139547611231781084),(1219,129758143275051),(1220,94904624852840169098043423),(1221,114857140314784724117061689),(1222,12765561280205473407007),(1223,9298276039463033012434),(1224,132505379938449),(1226,3579082724901046706193),(1227,133055471313042),(1228,129758144512204),(1229,1117024664151597254),(1231,4612203982417885093917),(1232,136905372827856),(1233,1089973376754573478),(1234,10551893412126692425745),(1235,264946977058585738679398121486),(1237,24181431293125797785845774),(1238,56220363783318729667117082),(1239,12322934001327489499150),(1241,12953297041),(1242,11806461178467179560985),(1243,104576695564619044209549341),(1244,1292595222710714416),(1245,111230030328147205528698959),(1246,34155991763780352463994912),(1247,16309379274),(1248,34155991763778151293124625),(1250,1032515441575152628765896966170),(1252,24181431311140196295327761),(1253,34155069322960886986653713),(1254,16712081616),(1256,1139540462862344379),(1257,13355860106),(1258,1878069771875614780),(1260,16980222109),(1261,1139516821147566234),(1265,19647258430245742634549270),(1266,34156139369251542462447686),(1268,138554908754137),(1269,792729753094414482),(1270,1657421977235554384),(1272,136905372631185),(1274,132506923630737),(1275,106115154436238),(1276,136903694131257),(1277,34155991687204313848217632),(1278,12765709898993713274909),(1279,8117522258918036971660),(1280,6862837363796154212368),(1282,279806791223248859707182989344),(1283,139104060407965),(1284,132506789003294),(1285,13355929156955920621615),(1286,86441775126610894857117713),(1287,8929066404873044705419),(1289,124256626532487),(1290,6936818045462168944774),(1291,136351656190009),(1292,139104060407985),(1294,16644776141),(1295,1572897),(1296,29319845686869884500394006),(1297,1878069771875745884),(1298,309514329630138468605683433504),(1300,16175087817),(1301,1085473625686147217),(1303,16711958729),(1304,1058449279075721355),(1308,15167463495),(1309,15168102535),(1310,1711471770639171676),(1311,139103993028762),(1312,12282159242),(1315,309519165923712737481087778833),(1318,34156139261164601313984526),(1319,1121502422705299632),(1320,136349106462736),(1321,8929061901822569136274),(1322,136905573728345),(1323,4464548965583463874585),(1324,136905372819632),(1325,16711885004),(1326,9298280542513911275736),(1327,1134992874514653262),(1328,29231426707906249435325580566021436396928479019040),(1330,139103993299146),(1331,122407096840658888262115334),(1332,11806479192865622130720),(1333,11806479192865622065184),(1334,139103993299131),(1335,100066766545042),(1336,3579078221848289452046),(1338,4464548965583463874590),(1339,842273746773524627),(1340,102816619479187),(1341,11806208973589042167833),(1342,122105197422654854925770786),(1343,100067437764751),(1344,29319808829438023770046493),(1347,1058449279075868826),(1349,8892380107049778143374),(1350,132502896590990),(1351,11745411214),(1352,1085463728604979342),(1354,29319845736440270149992480),(1355,129207784259722),(1356,29319698112943136232964110),(1358,7674741838959682371724),(1361,990879889489084564),(1362,10551947455322220896270),(1363,1360178899908419598),(1364,16712081559),(1365,114912589840528),(1367,8966135548799832473746),(1368,101167352111254),(1369,132506721845419),(1370,1017922379652120710),(1371,15772074014),(1372,1139544860371943580),(1373,309519165923789295375412863002),(1374,8855274904080005603375),(1375,132504104689848),(1376,15167774855),(1377,463043377573595008880301309966),(1378,136905372745894),(1379,1089950282312065105),(1380,129207784546474),(1381,79170139185167),(1382,9664061455),(1383,13577312602188029493265),(1384,34155733468823776722681870),(1385,100617260753031),(1387,12987070831177165439005),(1388,160949132097932079029763121166),(1389,15771574302),(1390,6936818041062713122950),(1391,62871226962395530910769183),(1393,1058470169796755610),(1394,105557411618831),(1395,19949416053143155257720838),(1399,27808651518889292021841934),(1400,846779546095444138),(1401,103366643810479),(1402,309519165923712745178675937294),(1403,1139547061408850107),(1405,1135043461848514738),(1406,864749957629435968),(1407,1139543759182545066),(1408,139103993348271),(1409,279803768576604378913216659487),(1410,136349911556124),(1411,136345952141401),(1412,102265051127866),(1414,111234162421339913628229664),(1415,12322906976431257542726),(1416,12322906976431257542670),(1417,1053939631328673808),(1421,14020088509751536353357),(1422,1058470169796796554),(1423,96768768532615),(1424,100059182391311),(1425,828762948562706598),(1426,138544975421470),(1427,130304745889967),(1428,29319845682366284873023505),(1429,132506923581615),(1430,15906234534),(1431,12987016787981905813536),(1432,1139516821147680944),(1433,1134960438653182030),(1434,12987016787981637378080),(1436,73146875099735434166681735),(1437,37783211921949165929889821),(1439,1134986279256858705),(1440,130303940485286),(1441,76171182126824894981734459),(1442,14027415690),(1443,103916131188911),(1444,13356005721448725102634),(1445,136355549823142),(1446,62127843434526),(1448,79172421288017),(1449,9298212957725321977899),(1450,101167352135855),(1451,12765628834200420999194),(1452,13355924648408021327914),(1453,85772310077578),(1454,129204428857510),(1455,103366643605651),(1456,1135043453861503065),(1459,2292177233700854658721241505202207),(1460,139104463233217),(1461,139104127246514),(1462,106115422945455),(1463,138554908754131),(1465,1116978477884440669),(1466,914334090999971996),(1467,1058449279075877039),(1468,102815746990234),(1469,8670811983992216232071),(1472,309519165923789313519569469472),(1473,1139547061408858300),(1474,10552375305533225426966),(1475,1121523865061163190),(1477,136903225057464),(1478,102816284008587),(1483,102816686727315),(1486,16308322334),(1487,1135044011537268920),(1490,85765866643483),(1491,10552240204141474078734),(1492,136905574195384),(1493,139104395731128),(1494,4746470102682812153075382714884110),(1495,1139547611231748280),(1496,7181434955),(1497,264946977058585753522872246294),(1500,1121528813534494894),(1501,96218407903275),(1503,132506990739649),(1504,139104932995265),(1505,12214755424),(1506,16644980918),(1507,16643940448),(1508,16644980832),(1509,85768014356507),(1510,106115153797167),(1512,100953939833753197487767566),(1513,2170445636063934492872013892542489),(1514,225322920576877649162462814222),(1515,16241336416),(1516,264946673646399610962649014289),(1518,837755296490446875),(1520,279803768724178316658479456278),(1521,12322780866295170981919),(1522,11806425149670160719904),(1524,11806208974138932191257),(1525,52779712503823),(1526,23878056036510077672480790),(1527,105559558987807),(1529,16643940376),(1531,15906300079),(1532,623996740063539188497021026335),(1534,122408351372412926619615298),(1535,11806461196059701379097),(1536,123617277192009961460531234),(1537,1630397080600928330),(1538,123315045737123898500644930),(1539,837770698042949747),(1540,8215316761691995404733564278341698),(1541,12766061180315008196639),(1545,224305204486150),(1546,21763284487978060213207046),(1547,10551893420373096783898),(1548,136905372336299),(1549,13577312602188029632529),(1550,96768768655375),(1551,673463561068343382183501725703),(1553,12765583798204147130397),(1554,1139547611097555120),(1555,1139547611231649980),(1556,10552240204141474078742),(1557,14020088509750865256508),(1559,1360184397399375886),(1560,122406174417886809864421391),(1564,133605830647955),(1565,794830952076878642830650073119),(1567,1085497266528444561),(1568,129758144315567),(1569,15772238001),(1571,101167352119471),(1572,129204898627759),(1573,132506923229359),(1577,86441553765684210439553055),(1578,102814874550315),(1580,133606435037354),(1581,14508844018487257410519054),(1582,15906332826),(1583,6493907013966452818001),(1585,114856808354456190638047292),(1586,16712081597),(1588,1121524412534620214),(1589,131951059804241),(1590,106115422945434),(1591,995398333932773533),(1592,109416420453971355838570524),(1593,96218677125262),(1594,102816082436238),(1595,10551893420373096783894),(1596,139100771729547),(1597,132506721984672),(1598,136128068075627420567365118791552516448262),(1599,139104395952315),(1602,11142698173774585741350),(1603,1134986277444886544),(1604,9298239962829606625341),(1605,85772310036623),(1606,139103993028765),(1607,1080949679992332315),(1608,279803768724178326555694850080),(1609,1085496715363197073),(1612,6491118844266153468700924303376398),(1613,136351656935452),(1614,136905372663992),(1616,10470252679),(1617,792357796324418850233786949664),(1618,12550643851),(1621,12483518599),(1622,1062946280492335165),(1623,102814874484870),(1624,134156727967954),(1626,12322861933837510909966),(1627,1139539912032600202),(1628,702640713217318928),(1631,1080992561818869838),(1634,1135035756072149085),(1635,129758144512189),(1640,37783212016547851070570576),(1641,864776896872423488),(1642,1139547611097333965),(1643,594281947880267333963476230187),(1644,104576031436796394391986205),(1645,72544183090859547539398686),(1646,12765628834200420605963),(1648,106115489947808),(1649,106115422896282),(1650,10551803340134145040398),(1653,842273747645841542),(1654,1117024664151318703),(1656,12987070831177367224352),(1657,702614320642777113),(1658,16644489306),(1659,102258474082319),(1660,1414224295265525786),(1661,8855491099955487432747),(1662,106115490054319),(1663,138555109589116),(1664,15938549891768062181424),(1666,10551974491763392094230),(1667,106115221545117),(1668,136351925583930),(1669,11584825526706189361181),(1670,106115422748817),(1671,11585393033590585540658),(1673,105559626096671),(1674,824255500577456279),(1675,136355549462640),(1676,2312459641490674747247342876098591),(1679,12885696545),(1681,100949475383920686996774982),(1682,139100771664026),(1683,139100771532939),(1684,299615645240530850851462701088),(1685,36574175408367542557073440),(1686,134156727787698),(1687,12885540897),(1688,12766200846878434131994),(1690,1085463728873414795),(1691,66526493810745),(1693,12766200791903456444442),(1695,1032515439619671655611617468447),(1697,129206375235771),(1699,13577312604388730609711),(1700,1053900590612209687),(1702,12766281934764289785882),(1704,264946674421302480245042307086),(1708,11678121999),(1709,136355146809450),(1710,12765561280206010277919),(1711,27808651527885493341773846),(1718,1053947873034772511),(1722,309517351981630540618521763869),(1723,1080925489729904671),(1728,85767947296801),(1732,940906974040006873023993561147)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1967033 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a402886810409 0xf34085829b01d2 0x15b42c586010bb6 0x1cac3cb87cb14fa) (w 0x85401780270eba 0x2f40098745042e 0xbe1e782ed050a 0x3bc01782930da9)) (q (w 0xf3c43f85a718ee 0x1d140488ac70736 0x1e9c1ce83a10026 0xd1a017c7c10082) (w 0x12fc26e40ef842a 0x1f7c53087e10217 0xbc320844b01de 0xf3c39587970f96))) (q (q (w 0xe841cd80130e8a 0x8543e080410f4e 0x3be10a810a805f 0x193c14a850708f9) (w 0x1f846028bfd0ada 0x1e5c3e587df01de 0x85c26387c10e56 0xd1c1e780130e8a)) (q (w 0x1a0c42b80ef8896 0xe6c01785ef0be6 0x1f0402087a70742 0x18d4077402f842a) (w 0x57c2d0859d0d06 0x2441cd8215005e 0x1e9c1d080130e8a 0x15aa017c7c10082)))) (q (q (q (w 0x80405e801f00a2 0x1ffc63b815f0406 0x300200fc0910b3a 0xbd417980b5816a) (w 0x1f84602801f0bd6 0x1cac3cb87cb097e 0xe840098745079e 0xbc3e080410f4e)) (q (w 0x1cac3e580b481df 0x30141e782f505e6 0xbcc161855d0fc2 0xf3c3e087970f96) (w 0x41c30140b5883e 0x3bc05a85eb003e 0x1d1439587970f96 0x1e9c1ce83a10026))) (q (q (w 0x7e01787c10082 0x19042fa805505e9 0xbc00f844b10f2 0x1e5c3e587a70122) (w 0x1d141e787c10e56 0x2c200fc7130026 0x61c36a402f8432 0x8541a383648083)) (q (w 0x2c600f87c10082 0x1f7c2fd8c0112b1 0x1b543da8407084a 0x1f04013872b0f96) (w 0x1d1400f8041042e 0x260205ac3cf0026 0x1f841b280ef8a26 0x264420087c1016a))))) (q (q (q (q (w 0x7c020821b0d6a 0x2c41e780130e8a 0x70c53587e6803f 0x2d66958d288163) (w 0x9740df85230acd 0x19042fa82f505e6 0x1cac3e586df089e 0x7ec1e787c1004e)) (q (w 0x4c3a2801f0fb2 0x41e0df895c804f 0x1e9a00dc1030035 0x1f040138103874a) (w 0x210a013c01f0fb2 0x40c694410b834a 0x1f641e787c1004e 0x9e0098745003e))) (q (q (w 0x4c3a281fb0081 0x7e00f87d9004e 0x17d417a805505e5 0x17d443f8c98804f) (w 0xf3c06c801e8083 0xe94458401f8f82 0x3661698be480ab 0x1052081cb75093d)) (q (w 0xb7404a412d884a 0x61e0d58472812b 0x13920d3c03f0efd 0x2441e041b591a2) (w 0x7bc05941bf80fa 0xdf41b441c583d2 0x866101803c83f7 0x9a61168ab31519)))) (q (q (q (w 0x1abc3de8bd90e15 0xa4650b8290852b 0x208a14dc4bf140d 0x1da215cc1251246) (w 0x1fc2167cc290a4e 0x1dfc3aa86cd1196 0x12641bd8998866f 0xdc61168af286cb)) (q (w 0x27ea1bcc1710fe1 0x76c04043c1843a 0x11f60e88c72879f 0x32fa250c2290421) (w 0x21d2254c4a3114a 0x32fc32d86950a9a 0x17d406e44af8f56 0x23741e7803c8a0f))) (q (q (w 0x135c233820c879f 0x14b61ac89948a47 0x120a2a6c5eb102d 0x96438745639612) (w 0x1c0438587110e12 0x177a2bbc6db0e0e 0x1e743d1811b043a 0x1ba43b3877b0f4a)) (q (w 0x57408684468af3 0xbd4179826d0586 0x2bc2223c5f50b4e 0x15ee0e682d70452) (w 0xdc22c3c6291249 0x244404458b98ca 0x2dda2c8c21d102e 0x11322cac1f103da)))))) (q (q (q (q (q (w 0x109c20d4599875e 0x2ea44f48c9c8b5f 0x81466b8abc8b6b 0x207c3be45c18406) (w 0x16be08d85ae8bb7 0x1efa2efc459152d 0xd644e445ef9aee 0x1acc3e887a518d6)) (q (w 0x17f60f4820c8bf7 0x183e0ec86078356 0x2c109805d1429 0x183e0d581d90c1e) (w 0x245c22d8ac1117d 0x183c1248011039a 0x1fbc4d2461f8356 0x60c388810d079e))) (q (q (w 0x2dec2fe8a870d66 0xa140e687a50c3e 0x442bd87851562 0xa0c30781ab0492) (w 0x5c44f141838356 0xb0438882c3021a 0x9dc14280e50576 0xa743c281cd0306)) (q (w 0xb5c15243cf8da6 0x9dc0e682bb079e 0x1740bf43cf8306 0x60a0bfc27b0426) (w 0x7a462341839482 0x6ac0c185b3079e 0x84e6c0877c8307 0x1b8a1e7ccdb0e2d)))) (q (q (q (w 0x16ce36d86eb131a 0x84e3b482130bb5 0x176e3d981250ee1 0xbe22fecd130efd) (w 0x16343a0461f8546 0xb5c3f4458d853a 0x18a65b68229039a 0xc0c183848f0f25)) (q (w 0xebc4dc815e8ca3 0xdec23b43af8106 0x197e457844e88ef 0x2b62331c5811669) (w 0x354645466b8516 0x19e604188468cef 0x1a063e289af0f55 0xb462381e915b9))) (q (q (w 0x832016c27700ba 0x5140c74683845a 0x7ac15f855d0156 0xb7c01781e103da) (w 0x51411a8b30828b 0x7b429a818c828b 0xb7c6368b3110e2 0x1c44567869c8a6b)) (q (w 0xf661ec87b28d0b 0x17f235ac23505fd 0x1ad450f45fd82e2 0x4ca36ac16504b6) (w 0x1b965368a3f086a 0x1bd617988611855 0x1c5a37cc0f319d5 0x1c3c383871109ca))))) (q (q (q (q (w 0x92c22d8ac48e27 0x210464e471f84f6 0x77c258849f06ce 0x16d413b86f90e3e) (w 0x351a38fc2770496 0x1cae3bf87bf11ce 0xb437c81d9117d 0xf7c1e5402d8df2)) (q (w 0xb6016803c8e77 0x349a3a0c2770da9 0x14dc23841318262 0x296c1fb83211572) (w 0x144c26188de87ef 0x4c41fb85450a86 0x157413b827b0df2 0x40e0ef81028e8b))) (q (q (w 0x1c443e889a70f65 0x1ef44d387ac8e8f 0x1d263a389bd0e16 0x24438889bd0e15) (w 0xd440a247498e92 0x1e7c5e68277047a 0xe0c0fa82150e92 0x43402e80570876)) (q (w 0x144c3a0800b057e 0x40c20f854508ea 0x9ec1fb85430aa6 0xb40fb81310e8a) (w 0x40e37c82770e3e 0x1be408182b71a4d 0x4c60e981f48207 0x11ca0a2c3e701c5)))) (q (q (q (w 0x48442843f787fa 0xfda21dc7070ef6 0x154e13d824b08b6 0x23442a584cd0fb9) (w 0x1d162cf85a31112 0x1c44385892b12f5 0x14043a2815b02d2 0xbc2a18509159a)) (q (w 0x310c1a883f505f2 0x134c46a847501ca 0x174032849f0946 0x77c51882bf021a) (w 0x92c0818b9f0aa6 0xb413b86f90016 0x1dea032c7410e3e 0x1e9437487ab01b2))) (q (q (w 0x1f7410e878a81b3 0x265c39d85428207 0x17c4468868482b7 0x10ec0d382f310a2) (w 0x63c0128509159a 0xedc16b81e903de 0x349c28c831f0642 0x150c2a284750daa)) (q (w 0x19415a82c301ca 0x9dc37c871f005a 0x1c2c3f98702804b 0x92016c7110e0e) (w 0x2c94016402587ea 0x2de4012402d8e16 0x9603282b3056a 0x2f8a032cb250e15))))))) (q (q (q (q (q (q (w 0x1bd20b4cc77116e 0x1e7c3bd879d043a 0x1efa13bc7a50f56 0x123221dcc6b16a2) (w 0x19443d434b8696 0x1c1c38587030e2e 0x23dc571448d8e22 0x188c23741df83be)) (q (w 0x1bc1a64519857e 0x319415f45538016 0x146202fc05f00ba 0x74c0f481ed09ae) (w 0x1a415a813089af 0xee455584c100e6 0xd2426b818f0aa6 0xa7465281d300be))) (q (q (w 0x273412585b504ea 0x4841d2872a80bf 0x10445385c90cde 0x25a43cf4349843a) (w 0xd2404887ab0dd2 0x2443a34349843a 0x10041a487a5191e 0xb40ad88d507fe)) (q (w 0x5ac01e8475034e 0x92c5cf80250492 0x163409f861082b7 0x119c23481df02b6) (w 0x92c0d28275173e 0x4fe02f860f194a 0x2ac0e2805d057d 0x11341cd8c6b00de)))) (q (q (q (w 0x17cc46888570e56 0x63c46a8ca30be2 0x2c23a8351034e 0x11bc652816b03a6) (w 0x69a037c28508b6 0x2b2a0adc16b1946 0x1841cc839318be 0x7bc0f488d706a6)) (q (w 0x2b2c0c780a8838b 0xe5c5a687108153 0x15c62180a902be 0xafc5ba810d00ba) (w 0x32940b581d3038a 0xcca054c02b064a 0x4843ce827709ce 0x2cbc46541c58f56))) (q (q (w 0x23540df815f191e 0x2a42388475005a 0x215c00f81a7038a 0x17cc2ce88ad10ca) (w 0xf4037815b0bd6 0xa04142829d02d6 0x17c3078ca5027e 0x2e7a02fc0250496)) (q (w 0x6bc008406f88ce 0xa74012805f0502 0x116c5a540a98492 0x2da413a829d15ee) (w 0x8d429a413f8496 0x2f2209fc13f0c22 0x92c01e8bcd0152 0x126a054c13f0c52))))) (q (q (q (q (w 0x2a4449413f83b6 0x2fac0af415b853a 0x114c248865b0b4e 0x239c28e87c115f6) (w 0x1c2c0b281c1021a 0x338c6708bcd0f7a 0x2a416b82bb03aa 0x11ac1ff41c582b6)) (q (w 0x103406b8c39122e 0x31bc38c85ab16b6 0x15645c1855d0a22 0x338c67081e7112a) (w 0x56c05482d70576 0x2bec23383dc81af 0x35c0e284db17ae 0x7840f38895179a))) (q (q (w 0x2a40ad82d70576 0x2a45e687c28153 0x2a6314803d02b6 0x15642ae80030a29) (w 0x1ea206bcbf705ca 0x1adc38a81251652 0x109444181650316 0x1f8c05487750f6e)) (q (w 0x13a4122415b81ae 0x2a044b080c707a2 0x10ca0e2c2cd084a 0x1f7c11d89c50c6e) (w 0x10943e680c7133e 0x31e11f811b059a 0x166c0a080f90dad 0x46c6118d5f0c5e)))) (q (q (q (w 0x101406387a881f3 0x1c5406280f90dae 0x1bdc3f182cd084a 0x25c2063c0a90eea) (w 0x99c0638ad7038a 0x1bdc08d87e3059a 0x1b5a063c0a90eea 0x56c37b80c702f6)) (q (w 0x1592063c0d70f6e 0x3e601e81651106 0x127a0adc0a90b01 0xd4c0e881c597ee) (w 0x45466c841b0ede 0x14b4624876e83df 0x7bc37189b30d4a 0x219411487670e02))) (q (q (w 0x10940ad844b0c6a 0xf406b80f90eee 0x101c32f415b8152 0xd6435e839b072a) (w 0x2fdc38784dd0e0e 0x23ba0f7c22915b6 0x167431a844d0736 0x7be11481ef1046)) (q (w 0x1b44122c1c11691 0x83422987f516c2 0x101c0d58ced137e 0x18d44c6844b06a6) (w 0x167c2ce88b31206 0x147400982291046 0x31c4fb807d03de 0x140c122433381ae)))))) (q (q (q (q (q (w 0x1c3c10684530e0e 0x1c4456d81ab19da 0x31c0f783330e2e 0x27dc03e822901ae) (w 0x167431a863e83df 0x109446a86c11366 0x1f406b80a903de 0xf407c815b13ee)) (q (w 0xf841f383fe81f3 0x440a9832d01c6 0x57c09b824d021a 0x1c24001806b174e) (w 0x7940f1895b188e 0x169c3b481ab041a 0x1f40b2844b0c82 0x83458381e305fa))) (q (q (w 0x147400981ab13ee 0x4de05480c70452 0x56e1cd84dd18d5 0x32ac1ff814502a5) (w 0xc414184f7001a 0x26cc04b8b1f1582 0x79428e801311aa 0x12844ad820d03c6)) (q (w 0x4dc20f82290356 0x2a406b80c701f2 0xe943ee401383ee 0x153c063c44d0f56) (w 0x8a45a38a4e81af 0x2d1a009c01301f3 0x2d643cf41378452 0x1eb4411859f1206)))) (q (q (q (w 0x7040e8870b0f7a 0x1284106845300fa 0xbf40b281ab19da 0x4c3b58229026e) (w 0x1a2207cc0f90152 0x136409bc7bd06b2 0xe6c0f181d10f3e 0x8a40d584dd041a)) (q (w 0x49407c89f700fa 0x1c2c05480130ed6 0x4e00987ad17ee 0x12640e083530855) (w 0x109429640f98936 0x7be629879e828b 0x7bc0b286b504b5 0x49415685e30b4a))) (q (q (w 0x1dac14e87ad0e16 0x9160548013007a 0x1f1427985490e7d 0x6942ae837f1346) (w 0x17144c68203083e 0x168c1a988b311a2 0x7bc621849b0b3e 0x7b410a8165052a)) (q (w 0xbec385808303c2 0xf43b587bf053a 0x8d435780a90026 0x7be3d682c3149e) (w 0x1abc3f2825b0cf1 0x331c452806e849b 0x167c43588db0f7a 0x7c4089894d0f8a))))) (q (q (q (q (w 0x1bb40b282e503c6 0x8d44d982ff05f2 0x2a43b5803d049a 0x9f40d280130f7e) (w 0x91411f827f01ca 0x1be385829d03de 0x1bc11b8c6505f1 0x4c01e8bcd053a)) (q (w 0x7be5e6870a80df 0x235417284b90ab9 0x1ef44df8353131a 0x14743e080031a32) (w 0x33942cf88b30f5a 0x1b343b586ed02ce 0x8d63cf80910f86 0x14741a989bf0f81))) (q (q (w 0x1eb414a81251396 0x26cc3f2825b0d5e 0x1f0c3b5879f046a 0x99c5e687bf007a) (w 0x4c01e806f03de 0xb8c37642358152 0x59412d81671456 0x1b3411a803d03de)) (q (w 0xd9426e41678026 0x1ef422c8237096a 0x1f043cf87ad1a32 0x1dac3e181670a3a) (w 0xf403781ef04ce 0x2f3411a80a90026 0x1bb2009c013007a 0x1ef43e2879f1aea)))) (q (q (q (w 0x1be46a876b0f5a 0x40c10e84a50f05 0xf62054c4d10996 0x1f7437987110122) (w 0x2b9422b41038f4a 0x57a0b3c77b0e06 0x2d6a0cbc125032e 0x2ea20f7c887171a)) (q (w 0x8d64f8850f053e 0x1a8a122c3a9072d 0x244042803d18ea 0xcd4265424d80fa) (w 0x73410742958662 0x1eac52f8b80853b 0x16cc16687b885f7 0x21ac45982ad0836))) (q (q (w 0xbfe5d28ba70b3e 0x1f4198c39b14e1 0xa02199c6e909ba 0x79c26e4349804a) (w 0x11140f1891886ff 0xf6640987d48773 0x1d621a4c34904f9 0x143427c43dd9a92)) (q (w 0xf9e0b8866a87c3 0x2ca209fc595027d 0xadc0bf442b82ee 0x111609d886c82ff) (w 0x1eb2248c2eb0ae1 0x87c1d744998e72 0x2e60b880b8875f 0x18426d84670939)))))))) (q (q (q (q (q (q (q (w 0x74410684b5151a 0x10940dc4171845a 0x125e24b81608373 0xa0224dc2df0ab5) (w 0x26dc3ea449d87fa 0x135e3f186f70f6e 0x1edc5b980bf0fa9 0x2fe3f186f70d6e)) (q (w 0x582274c1c31039 0x4944e4450381ca 0x1da2288c7ad1762 0x11d4272451586b2) (w 0x14d602e85528a33 0x25a288c5110d5d 0x33143de45499322 0xabc5a981c307d6))) (q (q (w 0x57c2cf886b1112 0x1e74478877c87d7 0x4941f5455b8f62 0x1a7410d8d5087d7) (w 0xfac38787030e0e 0xfae3258acd0ab6 0x1d8c3818ae50571 0x2cbc08142b98efa)) (q (w 0x33ea2b8c8d500de 0x157416182af17ca 0x17ac31a85710986 0x2e9c2cf859d10d6) (w 0x15dc2bc8563174a 0x120e24187008b1b 0x3534554852b11e5 0x21ac459880b055e)))) (q (q (q (w 0x2e945d3859f0b4a 0x1bc24188c1087a 0xf40d3816b11aa 0x22441ec45958026) (w 0xbc41fa81c3050a 0x4c0d3880b055e 0x15742518c70855f 0xabe15782c3058e)) (q (w 0x169443589030bd6 0x2e945d3859f0b3a 0x69c0b580030ac6 0x109c2db43d98026) (w 0x1c045e581c306b2 0x1c24385870f0db6 0xf642ca45ab8e0e 0x4c01e81a70b56))) (q (q (w 0x15e4157857087b3 0x240c2f5863507b2 0x167c2ce85a510d6 0x16ac2b18ba5174e) (w 0x5ac001803d034e 0x334c22b42af8026 0xf663be877f0ef6 0x128c06f8d370f6d)) (q (w 0x8fc2a88215138a 0xab46a682f305e2 0x21ac45988890bd6 0x2e945d3859f0b3a) (w 0xa3614684831182 0xb3412086750a9d 0xe742038403008e 0x1e7436586eb0ea6))))) (q (q (q (q (w 0xce4391878f0f5e 0x1bc44d386e8808f 0x112c0238327059a 0x222431a8d4d089a) (w 0x167c2ce84991166 0x138c1ec8ba70026 0x1b32023cba511aa 0x120a120c56519e6)) (q (w 0xa342b8c241008e 0x30fc34e428d91aa 0xe6c1d384a3007a 0xb34577894b087a) (w 0x1b6c3808bcb06b2 0x1c24385870f0e2e 0xa3646a828d0e0e 0xb3638589210e29))) (q (q (w 0xb3421ec4bf1309 0x16bc2bb88650c6a 0x1c1c3878359054e 0x1c2438586db084e) (w 0xb3421e8710854f 0x2462166c70b165e 0x124c086888d0382 0x34ec2bb8359087b)) (q (w 0x109c3838035173a 0x2194384870b0db6 0x4c37f457991b2 0xb0c5ff851f0e06) (w 0x10f438045958aba 0x1c3c1538d3b06b2 0x165425185790962 0x219446c89330e2a)))) (q (q (q (w 0xb3432086350bea 0x1c2c36d84270e0e 0xb4c29542a78e12 0x22340098703059b) (w 0x1c0221ec4270e2a 0x150c0b183ef1216 0xf5c4af82850a02 0x1c24385842719e2)) (q (w 0x1b6c009870305a6 0x24c44fc864882c7 0x190431b85f51112 0x2cbc4ac87108963) (w 0xb4c0b184010962 0x109c38380130e06 0xc1538717087a 0x1c2438586db0aca))) (q (q (w 0x282429f41638d7a 0x11ec59785010e22 0x1bfc169828b0962 0xe6c11b83468963) (w 0x1c0c597844d0e22 0x1c1c21381630962 0xc1538717087a 0x1c2438586db0aca)) (q (w 0x140458d44b18d7a 0x165c08b853f0476 0x2adc3878d3b0686 0x18dc43288d11112) (w 0x101425886350c76 0x1c1c38684e30802 0xa9c38b843d084e 0x1c2c36d85650006)))))) (q (q (q (q (q (w 0x12c60b186bd0e12 0x128c4108bbf0e05 0x9ca2bcc54b0c92 0x11c400481a501da) (w 0xfcc142823f0c42 0x14fc2a084fd078a 0xefc2bc850107a2 0x165c1a181170232)) (q (w 0x2194468888910ba 0x18ec31b870f0bb2 0x33c455b86410c6a 0x10f40b186ff0962) (w 0x159421382a70e2e 0x1af4384870b0db6 0x138c38286fb0e0e 0xf7449340098006))) (q (q (w 0x8bc14e40ed9272 0xb3c356803d0efa 0x244045808f0172 0x20e40758a0d00fa) (w 0x3b43c786cb0ea6 0x18d443286410b4e 0x256463140b98896 0x18dc444877d05a6)) (q (w 0x3de07b8140822f 0x1b443c182d307ae 0x45c49c8115124e 0x166c27180b90026) (w 0x112c31a88650c82 0x4aa05cc0090482 0x45e31a88651266 0x296c23a85571375)))) (q (q (q (w 0x11241428543175e 0x261461384a30586 0x45c3dc86cb0efa 0x19042fa80030026) (w 0x1df208bc63b11a2 0xb0c1678be90c1a 0x1b2c3a98c2701d6 0x2e408b80ed0f72)) (q (w 0x19042d385f50006 0x904225863510ca 0x23c57340b98012 0x1b845ac88390122) (w 0xefc27c890b08a6 0x263454a811f0246 0x1bac1ac885d0b66 0x2e437386f10d76))) (q (q (w 0x236443286410b4e 0x24120844b0c6a 0xd7c2b485b08173 0x249c20d801901ce) (w 0x1ba41a7809d022a 0x1e343ce87210d92 0x149427180b90f46 0x18d443286410b4e)) (q (w 0x6600482410896 0x23e445281ed041d 0xf24429801103ba 0x2bea05cccb108b2) (w 0x4fc58085df0ba6 0x11645958ced03a2 0x13745a2849e81db 0x12d40e88171045a))))) (q (q (q (q (w 0x46633f8418822f 0x4fe1648c3b14d5 0x1f41cd837f041d 0x167c31b8823089a) (w 0x7c41994141845a 0x734579820f05ba 0x129c4124163845a 0x78426e41718592)) (q (w 0x8be56484b306ca 0xa7619084b51331 0x32243b586410cc5 0x229c17f80410242) (w 0xac0178509159a 0x23541208013034e 0x54c12881a5007a 0x23dc0ef8b4b01da))) (q (q (w 0x7b40f8800f11f2 0x7cc1fe835306d2 0xa744be89bf076e 0x8fc18f8003006a) (w 0xfb432388e50d0e 0xc844cc83c709f2 0x1c0414c89628057 0x1c2c38b80650e2a)) (q (w 0x53c0b540ed8d7a 0x3ac3a9429d82ca 0x348c68b42a78d96 0x18d4456887d1ab6) (w 0x33fa199ccf5030a 0x54a1afccf5084a 0xb0c64d836580ea 0x227467f847b1676)))) (q (q (q (w 0xdfe1af82911a3e 0x227467f8b3b1935 0xd7c1bf81911546 0xc55782911872) (w 0x13e41f6850111ca 0xdfe68f8647078e 0x1374146822d1ab1 0x152c16184a3029e)) (q (w 0x24a46a643d18a9e 0x1c9c02743d78e2e 0xc941e88c6b161e 0x3041e283ff0c4a) (w 0x343c1a180e5060a 0x53c00482130a4e 0xf6c1e6800309c6 0xef41f68687047e))) (q (q (w 0x15d42d385f50322 0x153c16188ad0c82 0xac31a886507ae 0x191c31f86371112) (w 0x13e42808d1f11ca 0x15c0aa404f878e 0x24fa060c139026a 0xa14072832506e6)) (q (w 0xb3c687897d18d6 0x53c1e8804f0012 0xf5c2a782c30182 0x15d445688651112) (w 0x190431a86370b4e 0xc1de81910c7e 0x2394343823f063e 0xf1c27c83ed0a02))))))) (q (q (q (q (q (q (w 0x141468f86470056 0x244157404f86fe 0x343c55880c1807a 0x219416783d701ca) (w 0x190431a85a70aea 0x2414285310896 0x3060608008826b 0x1ba2109c2a51561)) (q (w 0xf406081a71676 0x6ac1fb8212855f 0x30415787aa8427 0x4d668f80c5026a) (w 0x1f5c3dc8d190eed 0xd92157c7ab0e2e 0x1dd21e2c47b0586 0x1ea21e6c6c50532))) (q (q (w 0x1edc3ea81970122 0xf46164852b0e2a 0xf344d3810d0789 0x1c043b4876f19ee) (w 0xc09a83d10ece 0x99c01e82af034e 0x13c10984e31a3e 0x14044728687047e)) (q (w 0xac1e384f907da 0x20fa027c37f0c8e 0x1b2c3b482990386 0x347c0d382af084a) (w 0x4d6662806504ce 0x174409a82130079 0x191c271837f009e 0xac343823f11ca)))) (q (q (q (w 0x137c23484a0809f 0x96c1de80970666 0x84e11483250026 0x4c10781e30c3d) (w 0xbac2b8800886ff 0xdfc03e89b3078b 0x17e2109c2290426 0xa3416189610122)) (q (w 0xbe4004824119fe 0x6c45a582370c72 0xd7c109803d0546 0xfb428088e50006) (w 0x34323802b09f2 0x34c1ff8c39001e 0x1a1c0278013155e 0x2282027c3db078e))) (q (q (w 0x17f44da42138026 0xab42ee85eb0d9a 0x494109877f0592 0x1f143d6876b0f86) (w 0x1a1c11f804f0e16 0x2282027c64711ca 0x1a1c027824b11ca 0x26dc6528c9a8427)) (q (w 0x21f4615868b10ca 0x22721bfcd5b111a 0x4bc1148c9b05a6 0x33fc1bf82c315e2) (w 0x33d441681d90496 0x13e428088e510a6 0x13c125802b078e 0x76610986470d0e))))) (q (q (q (q (w 0x59468f80590ac9 0x1b5c29586c680b3 0x295c44e437f8db2 0x1f8c23d8788879b) (w 0xa46148837f079a 0xb0c15982b51236 0xad6125805906be 0xa8c01b8abf0911)) (q (w 0x2444d388c6879b 0x59c15f8121021a 0xffa0b3cca503a6 0xf4619684730066) (w 0x33d415a81670521 0x24125805906be 0xf341e8882d194a 0x92c10981d9007a))) (q (q (w 0x13e4280802b009e 0xf6c323868711ca 0x115a015c31f078e 0x2fc03e837f14ae) (w 0x58c69a8a8d0586 0x4aa027c57b06e2 0x61431a88650686 0x23540048cf5009e)) (q (w 0x2ad44a280b9194a 0x20b41df83f908e6 0x93c015898f0a36 0x1572027c24b00b2) (w 0xcca05cc2df164e 0xcac191896718fe 0xc05c8ab5064a 0x13c12580590056)))) (q (q (q (w 0xcac4cd83fe8173 0xc497832309ea 0x1d4c5b3875a817f 0x147c3a886ff0eb2) (w 0xd640b4412b880e 0x1ea43db87d501d6 0x4ae095875f0e2a 0x58e36b851f0d85)) (q (w 0x1d643a98a050eb5 0x59e203851f0ea2 0x109c37b82e1025d 0x4ac01e81670f6e) (w 0xc744be832502c6 0x93c12580f5017e 0xac001865518fe 0x2e4027824b00b2))) (q (q (w 0x13e429b83fe809f 0xfbc27a85428173 0x15ec14f812b8172 0x92c07a846d156a) (w 0x1d140af40f5849e 0x4c456685090946 0xbea097c10d0a6a 0x1d2405587a30736)) (q (w 0x19dc0978215047a 0x23540e982bf021a 0x63c2b2803d0206 0x26f410e83d8825f) (w 0x4bc16182770122 0x159401e810311aa 0xb5c18a8610825f 0x11a429c8389025e)))))) (q (q (q (q (q (w 0x4be28084750902 0x4bc01b857b170d 0xfcc1fc84f907c2 0x259c039800901ea) (w 0x10c4168323194a 0x92c015804f145e 0x1dfc1458080809f 0x259c3de40f58af6)) (q (w 0xcac1cc83231762 0xf455a8091064a 0x167430b85eb01ea 0x232c120815d0b46) (w 0x1e7c0158ca503a6 0x1b34075824f0022 0x13c385824b0eaa 0x96c4d985fc809f))) (q (q (w 0x3ac04e8c770dda 0x1dfa07ac70b0d9a 0xa1414582150c22 0x15bc2e282730406) (w 0x3ac07a85a10b46 0x1e7c3aa86cd0122 0x89a097c70b0f5a 0x1bf42e589af196a)) (q (w 0x10e43be87810b52 0xa141458289051e 0x6542b7861704e6 0x20742d085a3042a) (w 0x8fc0488c7717da 0x4aa098c0eb02e6 0x8fc139887d050a 0x1d416e81528257)))) (q (q (q (w 0x57456686e9021a 0x175c2d28839013a 0x3ac098879d0256 0x11b4127824b0006) (w 0x2760b98473034a 0x1b84095c0750159 0xe6c1d38cd90d46 0x7042ef8bd10eb2)) (q (w 0x185c1018205042a 0x167c2d188b30b8a 0x91a098c7530ea2 0x57c370810d05ba) (w 0x1d4c1268131154a 0xc0b9809d0ea2 0x27623981a50496 0x79412d873d057d))) (q (q (w 0x57a098c2dd00ea 0x54c0aa810d02ca 0x1aea098c2dd0262 0x4c60988565154a) (w 0x1aec1cd812b0d31 0xd6466c8395196a 0x8540e085df0da2 0x171430b8203040a)) (q (w 0x4c42cf85a31166 0x27436586c90122 0x38c560800b0006 0xcc014824f0056) (w 0xcb423981a5025e 0x92c0278853007a 0x309c389409d847e 0x4ae23a888d1412))))) (q (q (q (q (w 0x19941df806507e1 0x223409580b9184e 0xd45ce82dd06b2 0x27438387090012) (w 0x11cc0d28033025e 0x214c196803d08da 0xc11f824b009e 0x223445187168067)) (q (w 0x107431588d10b2e 0x1c243858b9d06b2 0x31d401e404f8e0e 0x113403e8c87013b) (w 0x1a040bc8c1b0152 0x11d445a878b074a 0xe6c1b5838e8257 0x128c20b889500f6))) (q (q (w 0x1e142f782c31912 0x10942728c2b0a96 0x185c31a868b0256 0xd6420e862b10ca) (w 0x4ae33d810d08ea 0x4ac3dc84e50f65 0x21a420c412b88ea 0x1ec46628d6d0fa2)) (q (w 0x4ae33d810d0256 0x109420c886f0815 0x202097c79d0f56 0x9b401e8081839a) (w 0x57c0ae824d0122 0x169c4328d3102f2 0x4ac33786650bea 0x14e41918893025e)))) (q (q (q (w 0xc51788a30902 0x43402784fb0a02 0xefc1fc846d0cf6 0x2dac2ae412b89fe) (w 0x7542ef413185be 0x300c15d416791ee 0x235431582dd11fa 0x1ef41ac8257083a)) (q (w 0x1e7c3e287bf0d22 0x9fc09541858f5a 0x120429c8167030a 0x19ec08681310a36) (w 0xfec1fc850108da 0xcc27f84fb077e 0xe3a019c02b0006 0x27ac11581ed0776))) (q (q (w 0x4e455a81cf00ae 0x1ab202bccab00ce 0x1a9435386b9144a 0x13c4e4812e80cf) (w 0x21457a8cc48257 0x4e64ca89290bb6 0x1c0438b8a250e05 0x28943bd41678e12)) (q (w 0x24a409c879d0ece 0x31ac033812b02ce 0x83c10a822b0c96 0x4ae1a980611102) (w 0x1c1c3ce81250ecd 0x1da4523877c8273 0x25ec6628c87084a 0x4720c2c9290bb6))))))))) (q (q (q (q (q (q (q (q (w 0x6143848b9d00ca 0x6163258c6b0272 0x234447a85fb0f65 0x13c097815f0b46) (w 0x7c417c864b030a 0x24c1dd838f0946 0x4ac034807d0412 0x11d40058073156a)) (q (w 0x1702034c47308da 0x22d2039c25b106e 0x109430b83590d02 0x57c08c85a3198a) (w 0x5940a685648257 0x1ee40da87b2830b 0x57c09585a30f62 0x2440398079030a))) (q (q (w 0x120423a804f025e 0xa9c274404f9146 0x1dba039c7b10ed2 0x4ae0928425023a) (w 0x4ac365817300e5 0x24a42ed8091074a 0x1c444958cd080e7 0x4ae5ce871700ca)) (q (w 0x12040958073009d 0x42039c4751146 0xefc429894500d2 0x9fc02b88a30a02) (w 0xc8c1fd84fb0a72 0x11b4240802b145e 0x13fc1e483f908e6 0x4e2034c0030066)))) (q (q (q (w 0xf4071804f00e6 0x69428083bf00d2 0x13ec29c827f00ae 0xac517832307f6) (w 0xfe4239846d0902 0xc01984ff0792 0x5445ea826e809f 0xbc0a98909159a)) (q (w 0xa40718d1f0572 0x4401e82f91582 0x7040e881e103c6 0xd4c1bd838106ce) (w 0x4ac02789bf18b2 0x69423a8501077e 0x14e413f80571146 0x28bc19183fb09f6))) (q (q (w 0x11cc23684810056 0xcc27f83c907f2 0xc4437640298006 0x12ec07c838103c6) (w 0x422027c9bf18b2 0x23f426589250746 0x1074214862b11a2 0x1a443de8bb104ae)) (q (w 0x1f143df8125009e 0x1e443d6879f0ed6 0x15c014870b0f76 0x14e4191827f06da) (w 0x138c51788a30902 0xefc019802b0006 0x13ec28083c907f6 0x13fc1fc846d08ea))))) (q (q (q (q (w 0x13e009881a8053 0x105a02bc12516ad 0x5b408a825f0736 0x12fc64d855d084e) (w 0x27b410740698536 0x18ac01e88d1128a 0x47420a807d0122 0x47c573407386b2)) (q (w 0x1074249808f0122 0x23644d78cdd00ae 0x199418088ad10ca 0x157425188f513ca) (w 0x1cc2138c9b05d2 0xd640348d17074a 0x223467a8d5b10fa 0x13c23a83bf1142))) (q (q (w 0xfec1fc846d08e6 0x12e4663855c809f 0xf240148afb009e 0xbfa014c00309fe) (w 0x2b446a826f159a 0x7b4269829d02a6 0x16c45284b903e2 0x23dc47c81d706a6)) (q (w 0x642027c035137e 0x54c0aa805d015a 0x48446a852a80af 0x15c03780c1018a) (w 0x134c0768adf055e 0x138c25181ed03e6 0xf40d382670006 0x48429540578026)))) (q (q (q (w 0x5ac0048bf90f56 0x69c46a806f0182 0x1d9a02dc013007a 0x1763ce879f027e) (w 0x174048884502bd 0xabc10a8239005a 0x18c0b2819103ea 0x15c0a98155021a)) (q (w 0x11d4133800309c6 0x1c4009803d034e 0x34643b8402d80b6 0x1a9202bc7b30fa2) (w 0x13741cd899107d6 0x229c10e821b00ae 0x295a031c4e30122 0x1e7c3d486c9084a))) (q (q (w 0x138c15780630f3a 0x96c29a8aa280c7 0x29d438a406982ca 0x1a4031870b00ca) (w 0xb416181e903e2 0x150c0d2826700b6 0xd4402781a707de 0x9d4008802b01c6)) (q (w 0x6ac322803d035e 0xf24128801308e6 0x8fc1df83f908da 0x24bc00180330052) (w 0xa401980030c8a 0x2d2c13d80be805b 0x295a027c4bf0986 0x1ea437486c9084e)))))) (q (q (q (q (q (w 0x3040d3879d0f3e 0x21dc02dc013007a 0xba40f181e9114a 0x1434027855d0586) (w 0x14e424e404f8006 0x1512031c46f08e6 0x11b2034c3f308d2 0x9d403480718172)) (q (w 0x18e27c806304f6 0xac031804f0a35 0xb427c80290066 0x1dc42c08ad0809f) (w 0x2eb42b140638ece 0x5ac106803d159a 0x78c0f480bb1322 0x8bc12f8bab0586))) (q (q (w 0x23342618b4b0aba 0xd14191850d047e 0x130c172855c80e7 0xd1419180730542) (w 0x33c61c802b0006 0xa4019804f155e 0x1ce01684f90a1a 0x6c412f854911fd)) (q (w 0x28a419184bd0aba 0xbc43f78ba6815b 0x15dc1ec8563142e 0xb9447f816b00fa) (w 0x2334261855d0586 0x2b40d88b01017e 0xac001850d00e6 0x30e4007800d09f2)))) (q (q (q (w 0x13c55780d3019e 0x1ce0148033005a 0x2b603e88d50789 0x7d205cc8ff05c6) (w 0x29604b820b014a 0x2fe15588070931 0x1ddc3b781b90ee1 0x2fc3b3876b0ed2)) (q (w 0x1b8c08a8256817f 0x1da43bb876f0ee2 0x201c15840c58ece 0x240628ba50932) (w 0xe3c0a9839b11aa 0x29410781c103ca 0x2b2052c36b0006 0x79c0f9820f02a6))) (q (q (w 0x2e426c82fd014a 0x6c4001829f0452 0x2d0c46088e8814b 0x5ac2bb80c5174a) (w 0x7442ef40ed91aa 0x294260883281f3 0x6c4234806901f2 0x120c46083d880d3)) (q (w 0xa7446a8009017e 0x7040f18ce1029a 0xe3c106839b014e 0x1f404b80790456) (w 0xdac0018b2d151e 0x163404886c8814b 0x9040768b430516 0x2fe46a83cf018a))))) (q (q (q (q (w 0x1e8c3d58abb0dd1 0x179405f83c50122 0x9040628103174a 0xc46a83cf00de) (w 0x199405482bc80df 0xe5c30d88ad0b4e 0xe6c24682770122 0xb0c0b281e9028e)) (q (w 0x53431c81530322 0x264021806f00f6 0x1be00180a5007a 0x2b3462d82ff17b9) (w 0x5ac01788d50a12 0x26417c81530086 0x7040f081e3007a 0x3e41a9834b0702))) (q (q (w 0x1bc01a89bf0bbe 0x11bc23a84810a72 0xc8c038832500d2 0x34c039898f145e) (w 0x340078c39019e 0x13e4280804f155e 0xcc014823f005a 0x1e12014c02b0006)) (q (w 0x1f743d9877102e2 0x152c06387c48057 0x167c2ce88890c6a 0x2e9c5ee815e805b) (w 0x34bc1b087a4805f 0x1e843cf87a30f56 0xce0488cf70f1a 0x1e0a015c02b0f7d)))) (q (q (q (w 0x1c3c3d8876f02e2 0x10e0498010806b 0x1e7c3de85110ed5 0x35c473404f8e16) (w 0x167401688890c6a 0x3c04b402d8b3e 0x24443dc4069801a 0x1eac3ee868100df)) (q (w 0x1ce2f7871080e3 0x1e7a049c3a50d11 0x29638587ad026e 0x2fe071819102a9) (w 0x1efc3578b511391 0x10fa063c70b0f3e 0x33fc43e8d5b084a 0x3b644680d799ea))) (q (q (w 0x92c01e88a100b2 0x24da07cc2bf021a 0x10941ac81b905de 0x33d467f887d1ab6) (w 0x114c084c89d1a2e 0xd64063411d88b2 0x4ae3d6879f0f7a 0xdc4115864b023a)) (q (w 0x116407c8af30af6 0xa4279849b0496 0x3e615f810d0006 0x47603289c9190d) (w 0xd6408e833f0899 0x1df42238d00823b 0x1c243dc87530f66 0x10aa097c64b023a))))))) (q (q (q (q (q (q (w 0x4bc3878b13198a 0x19ba097c2150496 0x1e943bd84cf088e 0x1c1c3a887ab0952) (w 0x92c0958c6b025e 0x1164115864b042a 0x126c579857b06e2 0x434001802909e6)) (q (w 0x1164014412f857e 0x14fc28c87b2826f 0x11342008cc5084a 0x1bc4688635089e) (w 0x57c34485a30b3a 0x1c2408e8b9c828f 0xebc355414d828e 0x1c1c3d584a90f4a))) (q (q (w 0x96c0958c6b029a 0x994678414d959a 0x167c2ce88890c6a 0x28840ae83ad0756) (w 0x1e94364842501d6 0x1e843a887ab0952 0x138c383878d0f3a 0x1ecc212874682a3)) (q (w 0x2440a383a50fba 0x12344d98008828f 0x5342928151028e 0x5946868d1e828f) (w 0x3d20a3c14d028e 0x1d543de87bf0b0e 0x5363d6879f0f8a 0x8dc4a34147828e)))) (q (q (q (w 0x2ea42408409053e 0xf409b81471302 0xafc08680f9025e 0x13cc24d824b08a6) (w 0x113207cc0030052 0x356c2128b5902ae 0x16467f8cf510fa 0x37c26e88a10736)) (q (w 0x4be15e887480b3 0xa8c45082f90211 0x2cbc2128070828f 0x215c63b82bd054e) (w 0x1c604885a50c32 0x2f840378b491989 0x14f432180e5092e 0x2441d280a918da))) (q (q (w 0x2d643e8416d88ea 0x11c432c816d0f66 0x171c3368205034a 0x218a038c09100e2) (w 0x1a2c2268cf1161a 0x196446c88570cca 0x1e9465f8875084a 0x1e343ce87a10f56)) (q (w 0x1c629284e300e2 0x1c445ac8157165d 0x1c1c3848b9d00ca 0x343412d407180e2) (w 0x53403881651a3e 0xf41968059028e 0xadc0f081d30022 0x7040ea81cd03ce))))) (q (q (q (q (w 0x93c27b845301f2 0xa4279849b0496 0x295400c40598006 0x2419b810900e3) (w 0x5ac46a8453053e 0x126c161824b0052 0xb5c16e800309e6 0x326a07cc02900b2)) (q (w 0xcdc67a80d7022a 0x136c291803d0012 0x92c07c80df09ba 0x7c40f482b30586) (w 0x5ac00184f30936 0xa402c82d705ba 0x9da02cc02908b2 0x316a06bc02d182e))) (q (q (w 0x7841a68acd0a12 0xaec04c81c103ca 0x140406b82c3112a 0xa7c0c7800900e2) (w 0x235409b810d007a 0x19ec65080030262 0x57c004407180b2 0x1f427e8501005a)) (q (w 0x4416188ff0792 0x1c40e68b8d0576 0x4c446a8137021a 0x16433d8ca10006) (w 0x7844a38b86805b 0x273411a82bb077a 0x1eca038cc650902 0x23442578b590152)))) (q (q (q (w 0x168c2d38cc51206 0xe6c0ae8a210b3e 0xc8c1ff838f01ca 0x121428084f10a1e) (w 0xc5c3854308ea 0x4ba054c48d08a6 0x21fc2d388d9190a 0x11c43208635034a)) (q (w 0x13f41cd8537089e 0x100452d83ef071e 0x79401e829f0152 0xcb40e081cd03ce) (w 0xb74318836b0576 0x114c038802d194a 0x164098867b021a 0xb601481370006))) (q (q (w 0x2042038c53b0251 0x4cc1e384851366 0xc33e84fd0a7e 0x79c44a836b0cf6) (w 0x1c416b82bb03ca 0x2d7c53740a99126 0x21d206bc3ff08e2 0x18d445688d906e6)) (q (w 0x2354004839b089a 0xcb41918631071e 0x14e406b83250656 0x1c405484f10a1e) (w 0x79c0f281e101be 0x225415d836b0382 0x15ec44982d7007a 0x4c433d8453005a)))))) (q (q (q (q (q (w 0xa409b800300b2 0xb5c67082ba805b 0x35e0b28d1f0153 0x13f41ff83e50a35) (w 0x2d6c10683c908d6 0xaec16e81e90266 0x4c401481cd171a 0xf207cc67b0006)) (q (w 0x35c01680f901da 0x164098867b021a 0x1efa016c1370006 0x240c1cd8925139a) (w 0x3d4048859f014a 0x1e7c3d6870b007a 0x235416540d78f7a 0xaec3df82c305ba))) (q (q (w 0x228406b81cd0b16 0xa433d810d08a6 0x4c43e2879f0f5a 0x35e3de87550006) (w 0x35c0b280a917dd 0x4dc02c802d0e16 0x1e7c21f87bc805b 0xb3458240a98f5a)) (q (w 0xe6c08189cd09ae 0x35342268b2f0896 0x167c2ce88b30c6a 0x2354054809102be) (w 0x1ea44ac87a481af 0x1b240908a5707a6 0x2a406b87a30f56 0x7bc01e8009034e)))) (q (q (q (w 0x117431888d502d6 0x19ec086802d0026 0x4dc00180590262 0x21d45978666805b) (w 0x167445989030c6a 0x31407282cf0b3e 0x14fc1e4850107fe 0x11ac00881c104d2)) (q (w 0x83c440860508ce 0xa8c038818d0942 0xf1467e82fd00fa 0x4c22980b90012) (w 0x23540148229005a 0x2d640e083e280b3 0x18d445688d9196a 0x1a741ac83a7089a))) (q (q (w 0x1c1c3848b9d00ca 0x1ac45e986a480e3 0x1dba054c6a30d32 0x2a4215852d024a) (w 0x2cfc49489c88153 0x33142128c8706b2 0x273428b40b98152 0x10940758a210736)) (q (w 0x1eac09c86c90d56 0xca2062c0b90ea2 0x160c2ff806d183e 0x10b4202813d1116) (w 0x1134227835d06ae 0x185c31a8cb5072e 0x2142d1859d0b0a 0x1ab43658a0d074e))))) (q (q (q (q (w 0x1ec43ce87b90ea6 0x316062878f0f5e 0x2dc68382a300e2 0x114c02c813b05c6) (w 0xa41148013005a 0xa8c1cd89cc80b3 0x2dc68380c7009e 0x1dac092801305c6)) (q (w 0x1ef45d8870b0f5a 0x2dc46a8498816f 0xa422c80590ed6 0x2d6202cc02d0026) (w 0xaa40e1859f1206 0x1eb43cf876b0f7a 0x8dc06f887c816f 0x282c5ac84a310ea))) (q (q (w 0x2e12063c1c30026 0x1c1c3a886c901d6 0x49c19c823a81af 0x33c4294844d0866) (w 0x1c3438b80651a76 0x18b442b80d718a6 0x31c32d86590b4e 0x2e2063c0b70026)) (q (w 0x1d9c67b85631366 0x11a06bc0130e02 0x331404880a91366 0x35c063870f0f46) (w 0x2dc00982eb09c6 0x26cc0628cf48153 0x1da40488445008e 0x1ec43ce87090f72)))) (q (q (q (w 0xbac22980b70152 0xf422c80478026 0xb401480590153 0x2054120800880b3) (w 0x1daa02cc059018b 0x100415180190932 0x128467e846b07fe 0x13cc22c80ad11fe)) (q (w 0x944069802909ee 0x31402c8013005a 0xb401480a911aa 0x127c0234019818a) (w 0x1ec1078369007a 0x1a417b81e503e6 0x26cc0a781530c72 0x33c062801905c6))) (q (q (w 0x164128800f01aa 0x4c01680290006 0x309c0f6861e8033 0x4c00c82e50aba) (w 0x1743bd40198006 0x1452023c7070f56 0xd42528a4d148e 0x31ac03380850056)) (q (w 0x4aa02cc64b008e 0x1763d6876b024a 0x1df43c181250239 0x1f5a033c64b0ec6) (w 0x1ee3dc8929023a 0x174635806700b2 0x59a02cc64b008e 0x192c02c870b1256)))))))) (q (q (q (q (w 0x16610a822d0456 0x33d2038c0710e15 0x1ab452387b301be 0x2a63d887690efa) (w 0x2b63b38d3f0ef5 0x3162968a010239 0x19c0628d3f0edd 0x10942268637015a)) (q (w 0x1ec3d540678152 0x172033c15b00ce 0x1c4033804f0826 0x29a41438732809f) (w 0x10a42fa860314d6 0xe8c1cf82cb0cb6 0x137447387bf091e 0x1c943c887bb0736))) (q (q (w 0x1f1416487bd06b2 0x83c0e085e080bb 0x49402e80a500fa 0x1ef43bf83590592) (w 0x1e7c3e287550ed6 0x15441eb405d8f5a 0x23042cf88b31112 0x23541ec802f0ac6)) (q (w 0x356c1ac848e805f 0x1c42033ccf510fa 0x116402c407b8056 0xbc4f5814a8153) (w 0x7cc107807d00d2 0x1c425181f103ce 0x2a4062c459009e 0x2a60c8825b08a6)))) (q (q (w 0x1d4c36583e70ef9 0x114c05b80710172 0x34b2038cacd04b6 0x55412880bf07da) (w 0x7a411e828d019a 0x2b3422c807103d6 0xc02380a9007a 0x64412d802d0052)) (q (w 0x94469640718032 0x55406680e307da 0xa3402781f103e6 0xb401484530006) (w 0x2b3410a819104b6 0x116400c80710a12 0x4f8052 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1990877),(3,36271648783038509220282407),(4,16308731934),(9,1581239),(12,1990849),(13,6125535305539846956169048141152290),(15,1982578),(18,1121499123834839191),(19,71946493676246668789299004826024402958),(20,1990882),(21,623995230898675196042659749902),(22,1990843),(23,5111746634093908737721898098745358),(25,5111761502068322764252038065020943),(26,601709588337529731969444487182),(27,127558516916398),(30,1425454),(31,100611824025647),(32,1072111387911702669827462397966),(33,788210208870621318),(35,76171292618134849119977504),(38,91284894117785883143168038),(39,1135040708975132719),(42,34155733468823776454246414),(43,39881586417942883810440381230634762271),(44,76171292807289339253235887),(45,614091710363004201716082245692),(46,2810215160453045441664407564136889177379962911),(47,9298280512273448853643),(49,614090801897351179370078928910),(50,16912195614),(51,13356559730728378400866),(52,9866182799),(53,824256600089084042),(55,1135035757279961163),(56,1135040708975132720),(57,16107044897),(61,76171292834310937016926222),(64,11806758476516061282336),(73,279803768244540444497489903630),(74,842273747042017427),(78,102814069145646),(79,45199187740554295383354310704821780488),(82,8633508616042910531598),(86,8458366501617141354900510942543903),(88,60486364449180741304786930597185806368),(90,36574175444396339576037408),(91,8633913949909273665568),(93,16980516894),(96,73450877455585366116630607),(97,10588994084000791724064),(98,2810224687196244731629583149835100177226809376),(100,127242468005662085500534803),(102,8117414157133615882380),(108,792357796324581029849627746336),(109,309512515282083774287235506190),(110,11806740428032691372064),(111,136905372827824),(119,1139547611097399509),(123,5760432126540293277546574053056535),(126,1072082975572320985181528924174),(131,4427691495237410521122),(133,50475051297868320851886094),(135,792729752423243918),(136,1012654900665982928595003260938),(139,16175161519),(140,27808651527870649867649038),(144,1134992873239355453),(150,12765709902292852555850),(154,343043509669865892868919796406682808369199),(156,12482887707),(158,123314123386405014953541657),(159,4928935048016985983930494062166047),(160,8438079135112114140526081416101919),(161,309514329630138465305336471574),(162,37782879903088132489469969),(164,453138950417373309717425946650),(168,41875611087024768606591409508002824218),(172,9187528012229667905686),(177,16644489240),(180,23879015370789649801011222),(184,601676641603635984366515249166),(186,12323469967616364896270),(190,96768768688143),(191,6899906540717217112215),(193,1080966727188471920),(195,124258102993071),(201,106115221397649),(203,2312459641489936854962547059843086),(209,1819509228529057826),(211,105565397712943),(217,127556637876270),(219,1621361843598065703),(220,37783101309056312618377276),(222,12214755358),(223,842264395085242383),(226,1058456975388827818),(227,279803768724178326555627741209),(228,1342130966160039946),(229,1342130966965346314),(239,129207784398987),(252,1059696320886729280101571313679),(253,14832722058),(268,1360182748199043086),(282,9187573055920845275281),(288,10469253151),(290,12322933991431280402446),(297,1089974476467519658),(300,279806791223248854758038175773),(301,1179681),(304,114859759342597481028821024),(308,132506721837198),(309,14905419607258008141849),(326,76171292838837626388840462),(330,1657386792527667271),(333,139104395952285),(339,100061598179351),(340,10551969999160760197152),(343,623992508823026418805413109792),(371,139104932995248),(397,14794739153262386675778),(403,1032515439619671655611281924127),(404,179225227747334),(408,7711175922004307189774),(416,1139540462124204220),(419,136905372598448),(420,1121499123901980838),(421,131957033410763),(423,10552240221736747139086),(432,20771479611373918284407259527203119136),(433,12175328513094859710474),(434,8117414155484147122321),(440,132503769145519),(442,517249969260297448407461202620828797698114),(443,29319845686888028120154144),(444,2398346975798534291481),(451,102814873640987),(452,102816082608267),(453,1012654900665982928595003195398),(476,133603213631642),(477,16107839632),(478,14295900304),(480,34155991687204313848209440),(488,124259311173767),(490,96768432914478),(499,2398324453952106733582),(500,91280762078642418556985386),(507,15167963287),(533,3579082724898160984081),(537,12986944727088460570656),(538,139103053611165),(541,16107307089),(545,869298093987963025),(548,11806353092076122865689),(552,240188176272918688670088126495),(554,23757406307),(571,7564079388915934544008),(572,1080949679992872993),(574,129204361502862),(575,1621361843598065704),(584,279807093712985189348247199776),(597,1139543212648169617),(598,37480722275694266527842370),(612,1139547610090799308),(617,15906709713),(624,1085497268139327633),(626,111225787599529900205940815),(641,1288112508703596558),(643,15975704588691050037280),(645,13724936103172250435636),(657,8892380107049778143402),(661,37783396411922745173442592),(663,10551893412126692392977),(665,7464223873908349414731395671326754),(670,131957033476281),(678,15200626059232449781792),(681,792721505079378059),(682,856709517258293228830286331933),(685,579413972137967121037298884640),(687,14351864145614343323654),(688,1860046026913366058),(691,1747451634491129890),(692,14942159955973048975366),(693,15089733908562725388294),(694,1842027226665910306),(697,827016490425324027076103684110),(698,3547451),(701,12953542831),(702,827035228701664509740657795086),(703,2957581),(704,1116994968679555130),(705,3350797),(706,3481873),(708,3547409),(711,3350805),(712,279798327561762288056119066655),(713,3449113),(716,12987016787981905428497),(717,3547421),(718,3383583),(722,3514655),(723,3547423),(726,14499591248083033849922),(727,12765583798203610259485),(732,3186987),(733,129206173786266),(735,3350827),(738,3481903),(742,3350833),(743,132503029661712),(744,1135043453593067613),(746,1292586425543950368),(749,1080966172666748955),(750,3383611),(755,3350845),(756,49481177620495),(762,3547457),(763,3187043),(767,3187015),(768,14942313105852063088706),(770,96768768483463),(771,103916131180714),(773,3318091),(777,3023183),(779,3481935),(785,1090000867430719627),(787,940939013525403965817992208413),(790,3514715),(792,102814874558598),(793,3579064710499651502097),(798,34156139369260889183739936),(808,199027308986435),(809,9298280542513911234771),(811,264948790484262715057731133471),(814,1058448728514674830),(820,616566981956874076480680189984),(824,3416435),(833,132502896591014),(838,29319698112943136233275424),(839,102815746965565),(843,57491443542417847953778846112267059206),(848,132506923434129),(879,34155991763778153507848224),(882,9335110957173178515594),(926,1288114707726852110),(929,15975290227836303171606),(1013,12322934001327489499206),(1019,10551947470165694996502),(1020,1589806406348177440),(1021,1292568830941724704),(1023,3383599),(1024,12986944725439260139551),(1025,29319698112917294823981078),(1026,279803768576604364068803043350),(1029,1059731987518848873676346228762),(1030,119311240405195),(1031,1508768004556062768),(1035,11806425149669892284448),(1036,1080949679992873053),(1040,1080992561818869790),(1041,10551947470165694996494),(1043,11142315338119512449038),(1044,16644980814),(1045,1080963972637270070),(1047,129207850967130),(1048,13423141001),(1050,8560077448862814265434),(1052,10551974489564368805902),(1053,16980541611),(1059,14508844000472858901004302),(1060,127558516924591),(1061,1121528813534503087),(1062,68311392898444385069744174),(1065,15168036999),(1066,1715924790516776992),(1067,3514721),(1069,1445708812874547232),(1070,12765628834750780792858),(1074,3383643),(1077,3416379),(1081,72539681625894416395173928),(1083,100617126535338),(1084,29319845722916825407553568),(1086,16644489294),(1087,3547439),(1091,100617260753046),(1092,3416445),(1093,14315123807345938333762),(1094,16644489246),(1095,6936818046562217615494),(1098,103366643826827),(1099,1058448728581857446),(1100,500184299868763656465291255862),(1101,136355683762240),(1102,136352328237120),(1104,16644489312),(1106,133606502391978),(1108,100617126535310),(1110,3383631),(1113,3416411),(1118,127556637876399),(1119,100617059385486),(1122,139103993299101),(1124,19647110820264355939139598),(1125,85768349671451),(1126,1139523416203935892),(1128,3481969),(1129,2914887322415409610766),(1132,3383659),(1136,131947905630289),(1137,6936818045460759527558),(1142,247607957051741242705001398278),(1145,9150639005139001606187),(1146,13577312604388730871887),(1147,129207784136843),(1149,100062001111097),(1153,3416427),(1154,139102985756733),(1161,9298280542513307254996),(1170,109412398870107956041179215),(1172,1135009369000501275),(1173,131947905556510),(1174,132506990485670),(1175,16980541660),(1177,139104933011676),(1179,13356005721448725102666),(1183,101167351906350),(1185,8965941876972687024262),(1187,1085495068109471920),(1188,29319698112917294823981070),(1191,1630397080533745738),(1192,16643448856),(1194,139101174431919),(1196,616566981956874076480680198176),(1197,96768768655499),(1199,37783211944481459865616416),(1200,37783211944482009621430304),(1201,309517654397557380915957006361),(1202,1585381974309830688),(1205,1121529914053034197),(1209,111225344855148633803726895),(1215,443220316574990212290379595807),(1216,136905574195416),(1217,34156139369260888915304480),(1219,129758143275051),(1220,94904624852840169098043423),(1221,114857140314784724117061689),(1224,132505379938449),(1232,136905372827856),(1234,10551893412126692425745),(1235,264946977058585738679398121486),(1237,24181431293125797785845774),(1238,56220363783318729667117082),(1246,34155991763780352463994912),(1248,34155991763778151293124625),(1254,16712081616),(1256,1139540462862344379),(1257,13355860106),(1258,1878069771875614780),(1260,16980222109),(1261,1139516821147566234),(1272,136905372631185),(1274,132506923630737),(1277,34155991687204313848217632),(1278,12765709898993713274909),(1279,8117522258918036971660),(1285,13355929156955920621615),(1287,8929066404873044705419),(1289,124256626532487),(1292,139104060407985),(1294,16644776141),(1295,1572897),(1297,1878069771875745884),(1298,309514329630138468605683433504),(1303,16711958729),(1308,15167463495),(1309,15168102535),(1310,1711471770639171676),(1311,139103993028762),(1312,12282159242),(1318,34156139261164601313984526),(1320,136349106462736),(1321,8929061901822569136274),(1323,4464548965583463874585),(1324,136905372819632),(1325,16711885004),(1326,9298280542513911275736),(1330,139103993299146),(1331,122407096840658888262115334),(1332,11806479192865622130720),(1336,3579078221848289452046),(1339,842273746773524627),(1340,102816619479187),(1341,11806208973589042167833),(1342,122105197422654854925770786),(1343,100067437764751),(1344,29319808829438023770046493),(1347,1058449279075868826),(1349,8892380107049778143374),(1351,11745411214),(1352,1085463728604979342),(1354,29319845736440270149992480),(1355,129207784259722),(1356,29319698112943136232964110),(1358,7674741838959682371724),(1362,10551947455322220896270),(1363,1360178899908419598),(1364,16712081559),(1365,114912589840528),(1368,101167352111254),(1377,463043377573595008880301309966),(1378,136905372745894),(1380,129207784546474),(1382,9664061455),(1383,13577312602188029493265),(1384,34155733468823776722681870),(1385,100617260753031),(1387,12987070831177165439005),(1401,103366643810479),(1406,864749957629435968),(1407,1139543759182545066),(1409,279803768576604378913216659487),(1415,12322906976431257542726),(1416,12322906976431257542670),(1422,1058470169796796554),(1424,100059182391311),(1425,828762948562706598),(1426,138544975421470),(1430,15906234534),(1431,12987016787981905813536),(1433,1134960438653182030),(1434,12987016787981637378080),(1436,73146875099735434166681735),(1440,130303940485286),(1449,9298212957725321977899),(1450,101167352135855),(1452,13355924648408021327914),(1454,129204428857510),(1456,1135043453861503065),(1463,138554908754131),(1467,1058449279075877039),(1468,102815746990234),(1469,8670811983992216232071),(1474,10552375305533225426966),(1475,1121523865061163190),(1477,136903225057464),(1483,102816686727315),(1486,16308322334),(1487,1135044011537268920),(1490,85765866643483),(1497,264946977058585753522872246294),(1500,1121528813534494894),(1501,96218407903275),(1504,139104932995265),(1505,12214755424),(1506,16644980918),(1507,16643940448),(1512,100953939833753197487767566),(1518,837755296490446875),(1521,12322780866295170981919),(1522,11806425149670160719904),(1525,52779712503823),(1529,16643940376),(1531,15906300079),(1535,11806461196059701379097),(1539,837770698042949747),(1540,8215316761691995404733564278341698),(1541,12766061180315008196639),(1545,224305204486150),(1546,21763284487978060213207046),(1548,136905372336299),(1550,96768768655375),(1554,1139547611097555120),(1559,1360184397399375886),(1560,122406174417886809864421391),(1568,129758144315567),(1569,15772238001),(1571,101167352119471),(1573,132506923229359),(1578,102814874550315),(1582,15906332826),(1586,16712081597),(1588,1121524412534620214),(1596,139100771729547),(1597,132506721984672),(1598,136128068075627420567365118791552516448262),(1604,9298239962829606625341),(1606,139103993028765),(1608,279803768724178326555694850080),(1609,1085496715363197073),(1613,136351656935452),(1614,136905372663992),(1618,12550643851),(1622,1062946280492335165),(1623,102814874484870),(1626,12322861933837510909966),(1627,1139539912032600202),(1628,702640713217318928),(1631,1080992561818869838),(1634,1135035756072149085),(1642,1139547611097333965),(1644,104576031436796394391986205),(1653,842273747645841542),(1656,12987070831177367224352),(1658,16644489306),(1660,1414224295265525786),(1666,10551974491763392094230),(1668,136351925583930),(1669,11584825526706189361181),(1674,824255500577456279),(1675,136355549462640),(1676,2312459641490674747247342876098591),(1682,139100771664026),(1697,129206375235771),(1709,136355146809450),(1710,12765561280206010277919),(1732,940906974040006873023993561147)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1967033 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85402780c50079 0x114c12d819100e2 0x13e00c802d0052 0x11fc4448c090c9d) (w 0x1bc22f81bb066a 0x260c02a86370606 0x36a038cb3515a2 0x1f143b5877f11f6)) (q (w 0x4e40a840a98f5a 0x140429280a900e2 0xffc27e8401081a 0xac1e480cb019e) (w 0x149403881508173 0x140428d84010152 0x35406884fd07fe 0xc8405c8153021a))) (q (q (w 0x137c262802b063a 0xc01780cd014e 0x119c0f981f10946 0x10c1e48b2d08d6) (w 0xb400c81e7041e 0xa411584590c0a 0xa2c4b14071809e 0x19438087030d7a)) (q (w 0x2a638586ff0e2e 0x169c1ac82a702c1 0x133c037866f006a 0x1b3205cc3a5149a) (w 0x2e43aa877f07ce 0x11c05384df0056 0x2a40178071019a 0x2cb410784670086)))) (q (q (q (w 0x128c0f881e703e6 0x181400c802d0006 0x13c014822b08b2 0x4405380cc805f) (w 0x148c545895b03c6 0x136c26e807508ce 0x10e1158605051a 0x11e38b88210151)) (q (w 0x1eac494806f0125 0x58414580c280df 0x1da415386cb0efa 0x249405640718ea6) (w 0x1d631a863711b2 0x2cbc3b381710ef5 0xd4038842500ea 0x11c02e809380de))) (q (q (w 0xc017804300f6 0x116400c802d08a6 0xbe014804f0456 0x1dec36482c906f1) (w 0x10e3a881390ece 0x17ac3d888350ac1 0xa2c07584490286 0x6e4365407b8592)) (q (w 0x6e43ac40a98da2 0xb24054807b0ea6 0x1d4597407b874a 0x1d63b4876f084a) (w 0x1df436380eb0285 0xe9403a807b0e9a 0x1d0c32d407b8086 0x1f5c36c8b5901d6))))) (q (q (q (q (w 0x1eac3dc87610eee 0x3ac2128bb28153 0x1d6c36987b30fa2 0x2a4021807b0ee2) (w 0x79c134804700ba 0x84410784670382 0x64229802f00fa 0x13c1158459005a)) (q (w 0x116405b402f8052 0x2d4c054404788a6 0x8d432b8d0880bb 0xd4015842506b2) (w 0x10c048809300e2 0x11c229845900ba 0x8d4388402b943e 0x1c0c35e888d038e))) (q (q (w 0xac38386ff00ca 0x13c017803d008e 0x6450f802d0052 0x147c4798b588057) (w 0x167c4818cf51ab6 0x254401e80911072 0x1d2c0cb8758805f 0xf4048802f0ea6)) (q (w 0xf40238459111a 0x24cc43e845309c6 0x19a017ca1f0006 0x167c2ae89030946) (w 0x3ac1bc87f70586 0x33d43ba875f024a 0x2b440f3817c806b 0xa6c1748d170aba)))) (q (q (q (w 0x109c3518c9b0456 0x1d2c09284510c66 0xd6401a84070a3e 0x58c67a8d5b113a) (w 0x287c43e845308b2 0xa4499888d005e 0xc01680190056 0xc01589331142)) (q (w 0x311c5fb8a188057 0x116405b803d005f 0x24cc1528a1f08a6 0xe9405a81a6806b) (w 0x30468c829b0fa2 0x99c271802f007a 0xd449982a5143e 0xb1c37440438006))) (q (q (w 0xa642a6404780b6 0x15742518a0b11b2 0x11c14d82e90f4a 0xbc3d1877b007a) (w 0x287c22984590086 0x11e0018933054a 0x1f540178d190079 0x11c3d4845904ce)) (q (w 0x24cc1528a1f09c6 0xa6c03140478006 0xf406083590122 0x1d9c22c802f0ede) (w 0x24cc1528a1f008e 0x15a023c003006a 0x3040e1829b0b22 0x20bc01787b1007a)))))) (q (q (q (q (q (w 0x1da43be87b70532 0x99c27180470f3a 0xc49982a5143e 0x1c4405a803c808f) (w 0x1c5414d802f1256 0x287c02387030012 0xc01a8933054a 0x1b5c22c80428013)) (q (w 0x1af436486cb0d8a 0xe00189330012 0x3a40af8c7d004d 0x262d38b850122) (w 0x295c38886690e29 0x1af45ce82c90372 0x1c5c03287010e06 0x287c38387090e16))) (q (q (w 0x34640a0803c805f 0x1edc3d487d5064e 0xd616484e30cd2 0xcc021c8a90079) (w 0x4fc0b8821500fa 0x1ecc28386948067 0xb2401a80331b12 0x30744d3403384ce)) (q (w 0xf409281ab00b2 0x69c3be877b0f06 0xa144bf40338066 0x83459181c100d6) (w 0xd60d5805912b6 0x11e4f8840912d5 0xf41b0855b00ae 0x1e743be82c9006a)))) (q (q (q (w 0x10942e8878f0f5e 0x99c2718033198a 0x1dc402386a48067 0x1dbc3ba8075028a) (w 0x114c01987690ece 0x1bc3ee403388b2 0x16410880df00fa 0x1f8c01e8bf70356)) (q (w 0x99c2718033055e 0x164623403388b2 0x9fc2ce8502806b 0x4d45ff823f0bd6) (w 0xb240cb852b0d96 0x287c13382af034e 0x19041688008808f 0x16042128cf10a56))) (q (q (w 0x1c743b2876d0d8a 0x2629287690ece 0x331421285e9008d 0xabc00482c90a56) (w 0xa9401a803d034e 0x99c27180330a4a 0x260178459143e 0x5240d580591a29)) (q (w 0x2dc09282c9007a 0x1eb43e2876b0efe 0xc22c802f0012 0x640158453143e) (w 0x1da2001c029005a 0x2fac385400994d2 0x1c4404887a48033 0xae599879c8053))))) (q (q (q (q (w 0x2f72016c06103f5 0xb1c3bd402f974a 0x2441ea40338dd2 0x2ac11e403580fa) (w 0xe141a3404783d6 0xf0c60a404f81be 0x217420a801d0096 0x22b44328b110726)) (q (w 0x20c013401d86b2 0x3459c404b8436 0xbc410a8cac80af 0x87436f405985ea) (w 0x6a40e6868280b7 0x18e001801e80bb 0x6dc10140678a42 0x5d2037c21f09a2))) (q (q (w 0x2b3a038c07d0412 0x2d6439340758c26 0x4f203dc1950332 0x6b45bd40838716) (w 0x2a60d586828127 0x6ac10681e90575 0xe5423a880e815b 0x1a9c01883a908e2)) (q (w 0x310c115888f06a6 0x85432e807d03d2 0x1e140d5877b041a 0xc600981db0152) (w 0x92c01883491135 0x76c05680130356 0x22fc03081c48063 0x1c623a80708153)))) (q (q (q (w 0x221c07880a90021 0x7740d5806a8153 0x250a054cad30152 0x2b60d5820d1426) (w 0x2b40f081ed1149 0xffa056c0a908b2 0x95205ac4650a7a 0x2a445f822b00d2)) (q (w 0x2d740f08031015a 0xc600987350356 0x1e0c3bd8afd0731 0x1cd40c383250062) (w 0x13943c540698026 0x22b42ac877f0cca 0x14e4426877b00d2 0x2d040f1889b0a3a))) (q (q (w 0x99c03e8207188e 0x11d400f87830356 0x1cd4018845b1092 0x5bc29740698026) (w 0x6ac0348a8e8153 0x912034c0130e6a 0x1e143bd86a700ea 0x1f410a822d0456)) (q (w 0xc9403488bf041a 0x116c424818708ea 0x4c01887350356 0x262c53440038006) (w 0x108c44540318592 0x2143a840698842 0x69c00140758d46 0xe9c2ea852e815b))))))) (q (q (q (q (q (q (w 0x2e6271845a816f 0x188a05fc4e30795 0x138c48940c189c6 0x3162718a5c8187) (w 0x283a063c4e314a5 0x138c41440cb89c6 0x3462718bc4819b 0x94a069c4e30ca5)) (q (w 0x138c5b740d789c6 0x3ae2718b9e81c7 0x2bfa00fc3b9003d 0x138c02b40ed89c6) (w 0x7419a8b0e80af 0x129431a863d115a 0x1d6c3ac8761089a 0x1c6c3aa87510ea6))) (q (q (w 0x342078c5210e9e 0xe9434640f59772 0x21942aa875881f3 0x1d44200844b0c6a) (w 0x5ec3a98d430207 0x296c361837d0eaa 0x42606886e1083e 0x1d4a076c1cd01d9)) (q (w 0x18d4273886513fa 0xb4c2188ad712c2 0x1b8420080ed0ec2 0x4763aa86ff0482) (w 0xb6c4e881e701ad 0x4742bd874c824f 0x854027875a823b 0xb6c3a6887917ca)))) (q (q (q (w 0x112c32085f50586 0x157425b81028253 0x10043a984270252 0x296c08e803d0212) (w 0x1b84361875502f6 0x1bfc5908aa48207 0x19042d38753007a 0x5ec081876115ae)) (q (w 0x1b8420086c30eaa 0x1d4a081c0d1023a 0x3412084c6e1084e 0xbc437f811301ee) (w 0x19042fa85a70b36 0x60436181090896 0x1d2c37082c70802 0x34207bc7550206))) (q (q (w 0x8c45dc410994b6 0x9643a84113809e 0x2e4089875b0ea6 0x5ec081874b0eb2) (w 0x34452d86e10eaa 0x16ba07bc0f70e9a 0x15d443282b1130e 0x13b422586410c6a)) (q (w 0x1d4c08d8a81084e 0x40c3a58401096e 0x296c370875502f6 0x1d4a07bc0f701a2) (w 0x15d443288890c4e 0x2b5c32086350c6e 0x10040bd80f70ec2 0x1d54081874b0dc2))))) (q (q (q (q (w 0xe344ff40f78d86 0x296c20484370aba 0x226401e410385c2 0x2a543ad835317ca) (w 0x15443a684e712b2 0x109416182d912be 0x222432085f501a2 0x1bfa089ccf10c6e)) (q (w 0x46e361875502e6 0x47624383b509c1 0x12fc08e84350535 0x2e407a875a823b) (w 0x4a650e810881eb 0x21c43f88ad0af9 0x113c35186410c6a 0x8544d0839b0766))) (q (q (w 0x3d402784b30ea2 0x46c200875b18d2 0x4a439881090eaa 0x694590820281eb) (w 0x85436f847508e2 0x190443f83a50e62 0x1d32095c11b166a 0x11d429e805b0326)) (q (w 0x16e263811b0802 0x8743a682e30885 0x2c8423881a50406 0x190443f87310256) (w 0x16c1f9811b166a 0x131c39880f70776 0x100407a8755074a 0x2ac41884708257)))) (q (q (q (w 0x20c405940ab953a 0x154192847114fe 0x9a055c0ab00fa 0x1d3437f8b21043a) (w 0x1dc02d80ab0316 0xc743a7871b0eae 0x46c59a8641074a 0x15fc037405b8802)) (q (w 0x32d419e804900da 0x87c04380a10146 0x4ac02d86a31382 0x21fc2c488ad11a2) (w 0x2cd432086350c76 0x4ec08d8401074a 0x4241b6875501ee 0x3d409485250e62))) (q (q (w 0x10dc09340498ea2 0x434543875880b7 0x1d4c319814500db 0x1a8c02d87610ea2) (w 0x16e3aa818b05b2 0x1be54380930c61 0x11b423a84e518d1 0x234403787590172)) (q (w 0x46c67881130c76 0x1d82037c7530ea2 0x10041f9806f01da 0x1be024875501ee) (w 0x64203bc233009d 0x100450e805b00de 0x1bfc024810901ee 0x514089806c80b7)))))) (q (q (q (q (q (w 0x1d443a986a30c66 0x1004081806f0ec2 0x1243aa80f70236 0x16e094805b0dfe) (w 0x13b414a89050559 0x19042ba841d01f2 0x18ec468863510ca 0xb0c67c406d966a)) (q (w 0x1d6425b855d093e 0x1d84036835306b2 0x1d5c20f842500d2 0x19042ba874b0e9e) (w 0xac2036c11b166a 0x357442e84ed0392 0x157c2b485bd00da 0x18d4073857510ca))) (q (q (w 0xe9459a88030c82 0x23c04580770eb6 0x1d3c38d875100ea 0x1d2c36181250236) (w 0x4240fb86ff00b6 0x12602484010eaa 0x33c43b08cd51055 0x25242ce839b0c6a)) (q (w 0x100409280491046 0x1bfc08487550236 0x4a43a9805b0e96 0x16e016855c8093) (w 0x2f92036c5210235 0x1d944ed87790d1e 0x43424a81c10386 0x17ac49b815f0f36)))) (q (q (q (w 0x171c3ff89030b4a 0x1be18383030b86 0x349408688d30f19 0x8040e088270eca) (w 0x147400f407780de 0x9c408680070e9e 0x19940b0815f099a 0x24dc32d88d90b4e)) (q (w 0x1d9403b879b094a 0xc0c03788270406 0xc34184830b060e 0xc14181812c800f) (w 0x1be25a8c40803f 0x1e6a03bc2c71a15 0x87400f8795184a 0x1e6402088b3042a))) (q (q (w 0x24428e861b0c2a 0x18c181830117c6 0x4c3bc870502f2 0x1e3c033874f0f22) (w 0xc040b4401f8f1a 0x1de438281790606 0x1e44033874f0026 0x7e00f80e50f1a)) (q (w 0x1c140bc821d000d 0x19c3a780130ef2 0x30bc06f40078f22 0x194456284a3034a) (w 0x1e6443f89030f2a 0x147430d8615000e 0x2e43c68be30122 0xc0c180801f0f26))))) (q (q (q (q (w 0x1342003c70500c6 0x240c33284951776 0x1fac1d28615115a 0x1e6456287950f1a) (w 0xc1c18183010a3a 0x212423a81ab0f22 0x1d3c031848b0172 0x7e003873700ce)) (q (w 0x1f43ca8a910d51 0x1e341cc87eb010a 0x1e4418183010c36 0x19c3a781ab0e0a) (w 0x842020c0070e6e 0x1f4043c8bf03c2 0x1d3c00387370356 0x8545ae409380ce))) (q (q (w 0x394558828505ea 0x1c140bc809302c2 0x6ac3c880130ef2 0x1c39b80670e9e) (w 0x169c2fa801f0f26 0x2b43a640078082 0x48c0af401f80ce 0x39c08840418116)) (q (w 0x14c60a4093800e 0x252405e8021066a 0x244581880500aa 0x57a010c007074a) (w 0x60c3b840538ff6 0xbcc0bf868e80ab 0xa142f5827d0502 0x8540af80530b3a)))) (q (q (q (w 0x76c32e820d00fa 0xe0d581f70006 0xa5c14980e911d9 0x1fe42cc40a1800e) (w 0x16400f40ab8312 0x32a02cc61b0bea 0x272059cb1d11ee 0x35a04ec07d0122)) (q (w 0x11da05ec2dd03aa 0x26421d8095031e 0xd4c1b38a990022 0x56423888311a86) (w 0x1e94039840107e6 0xf401480130f7e 0x2b2418e875b0306 0x350c1b38010812b))) (q (q (w 0x2541ff846b14ee 0x2a5a04ac75b1592 0x2660078a7708d6 0x14fc191851300bd) (w 0x11ac232832b0506 0x26400881df14b6 0x75404a8a5b07fe 0x25603185210eb6)) (q (w 0xda408c810d0b75 0x2fc3ee8321084a 0x121405a86e5077e 0xd242398471037e) (w 0x1d6c19681af01e6 0x1ecc38887bf0a42 0x2c03180730f4a 0x139c4ea400b801a)))))))) (q (q (q (q (q (q (q (w 0x57c08c8c890b3e 0x363ee810d0c62 0x34160805f19d5 0x31e2006c7dd084a) (w 0xefc04a8a41004a 0x43431888190232 0x1d6c0ea800d147e 0x19c01487b30f7e)) (q (w 0xf438880630016 0x1e9458887d08017 0x206423c844a801b 0x109442d8a68804b) (w 0x57402080928053 0x1ce003856880cf 0xc6a04ac0070ad5 0x1c3004099800e))) (q (q (w 0x32e003888a817f 0x157a06bc0070b59 0x1c53340ed800e 0x3d60038c3081e7) (w 0xdd207bc0070959 0x1c01340f9800e 0x40e003813c804f 0x12a00ec0070039)) (q (w 0x1c034404b800e 0x1e003808280d3 0x2b2041c013034d 0x5dc05b40ad8026) (w 0x11342118102816f 0x22c1d841099002 0x35c076861d00fe 0x1fe210842300d2)))) (q (q (q (w 0x192088c8c9003d 0x24aa032c41f0aba 0x44e38383a70b9e 0x3aa08cc48101d5) (w 0x13208dc4810176 0x2c41cb8b0f03fa 0x16e4299830f066a 0xa5c2b685670cc2)) (q (w 0x1bec386801b0d7a 0x24fc26782f304ba 0x26f423a854507ea 0x147438a811b0e22) (w 0x17d4383870900c6 0x18d4456864110fe 0x1c2c226863b11a2 0xa14009870304ce))) (q (q (w 0x13617a80ac8037 0x19042fa81bd0036 0x1c2c0318113089a 0x7b403240b1842a) (w 0x41a058c0b103d2 0xbd459a825d0676 0x41e2f5863505e6 0x109c03282e90db5)) (q (w 0x215c2678b2f0946 0x1c242f885f311a2 0x2e426441138e16 0x107c25c84c30237) (w 0xbd4161801b00ca 0x147438a811305e6 0x2ec388892b037a 0x6e385870700c6))))) (q (q (q (q (w 0x19638180130379 0x18a00dc0630036 0x14e4237406580ca 0x311c0e8883b0172) (w 0x147438a88770356 0x1c4410e803d037a 0x2c400d806500c6 0x212c38a401b8176)) (q (w 0x18c62580b90a3a 0x140442a854a80cb 0xd1c4c084a30736 0x1c544f8840901be) (w 0xf410d869d0a3a 0x2c94058806300ca 0x1c0c00d87170e16 0x2bcc38040658026))) (q (q (w 0x17d406e82c30592 0x874597803d0c82 0x4c38180650e22 0x1c2c59280b10e0e) (w 0x2602032c01b0e2e 0x6f205dc04f14b6 0x17b2032c06300ca 0xbd428084a31446)) (q (w 0x6f405680bb01be 0x1c2c59280b100c6 0xa14032801b0e2e 0x6f42fa804c8227) (w 0x44c3888b2f0c82 0x1c540328707050a 0x1c2c00d8b250a3a 0x17c44a404d80c6)))) (q (q (q (w 0xbcc0d780110586 0x1c042fa8b970692 0x1c242268a250c82 0x1c5c28e871500ca) (w 0x134385801b164a 0x6e03181bd015a 0x6c1cd83471255 0x1c2c058851d0e2a)) (q (w 0x119c44b401b80c6 0x296c64e404d8166 0x7a415f404f809e 0x73443b405f83c2) (w 0x334425875080cb 0x18c08b80b90a42 0x20ec30385588163 0x33aa059c1ab165a))) (q (q (w 0x32fc4b187670712 0x1b2405987ab0056 0x2ac444382850a72 0x2e4429884907ee) (w 0x2b40d580cd0f3e 0x44e03185210ea2 0x2ac401582850155 0x8ac520855d0d56)) (q (w 0xb4030821503d2 0x2cb445f8877093e 0x2b40d5879f03a2 0x18c29087510226) (w 0xe24520402d8f4a 0x1860318281180e 0x32da016c0b10059 0xac446687a30382)))))) (q (q (q (q (q (w 0x3c06a80cf1312 0x1e7414180c7047e 0x107c605400f8ece 0x1e8c25c88c5093e) (w 0x6940ff81c10386 0x1ffc2ee8865001e 0x68c14b82f50bd6 0xb2416287ab14fa)) (q (w 0x4c39087a10066 0x4e42908751007e 0x6c3ce86c90ece 0x1e7c016803d00c6) (w 0x35741d680688157 0xab44e684ed0f4a 0x1e8417985eb0bba 0x1e92058c39b019a))) (q (q (w 0x31e10a821d068e 0x215c084839b0162 0x3b4055880b0c5a 0x394073809301ea) (w 0xfc06687210f42 0x1d9c09c85210ea2 0x1e7c031879d0d92 0xf400d8089011a)) (q (w 0xa1440b40b1805a 0x3c55487a5180e 0x16742f5859f10d6 0xb243d580130066) (w 0x2c40ae85a503f2 0x3342908751007e 0xb401e87670272 0x3e031801b0f3e)))) (q (q (q (w 0x144c24289d90645 0xfd413c85430a8a 0x26242118362819f 0xf0c1218d5d083a) (w 0x33c055860b01ea 0xcc16487ab001e 0x169443588b303f2 0x224058815d0b3e)) (q (w 0xfc00980cd0e42 0x1d9c09c85210ea2 0xf4031801b0f3a 0x422007c79f005a) (w 0x85c063856d0736 0x301a019c7210f42 0xbd4055c1a5050a 0x18d453d80330406))) (q (q (w 0x168c2ce85c50bd6 0x1d4401f800f1046 0x18c3b38521019a 0xf43cf879d0036) (w 0x282007c02d0d92 0x44423804501ce 0xd245cb81a5035e 0x1e8400d82f5050a)) (q (w 0xfc00786c90e42 0xce3cf802d007a 0xffc5bc832d0c61 0xf7c1f281e70dd2) (w 0x2aa406f80bb14e2 0x1aac3d2839b1322 0x85410d821d018e 0x1163cf803f0f3a))))) (q (q (q (q (w 0x57c1a783870401 0xcc2f5859d0ffe 0xf43ce801b008a 0x1062019c00f005a) (w 0x2d464683bf0056 0x11cc23880b90902 0x4343188275065a 0x1e740318b790576)) (q (w 0x329452082dd0f3e 0x11cc53c89d28057 0x7540ff80b9034a 0x18c652802b0382) (w 0x11643287ff007a 0x106c0ae836f000d 0x109c08a844b089a 0x215c2f588650b3a))) (q (q (w 0x18c462a40a18be6 0xd240d281af03fe 0x1163ff803d008a 0x13c06f81e70055) (w 0x11410a821d0f4a 0x17ac43280a10dd2 0x1b2439087a10f3a 0x2343cf803f001e)) (q (w 0xf400d80330112 0xf44318402b805a 0x2e407183e518ba 0x4744c880df0176) (w 0x85406387a51926 0x18c14282f5102e 0x2b343cf803f001e 0xac016803d0066)))) (q (q (q (w 0x2e5c0d78cae808b 0x11600780450692 0x28bc4188341008d 0x8e402f80d90182) (w 0x18c2a981e903da 0xb40c7800f007a 0xd245cb81af0022 0x2b3403e8013001e)) (q (w 0xac016803d0066 0xb9c3d2400f808a 0xbc440b82150242 0x114007828505ea) (w 0xb401e803f0056 0x3e03180cd0f3e 0x18c00785210ea1 0xae08f80ec801f))) (q (q (w 0x14744e6829b0ded 0x27343f1402d80c6 0xb6031851d005a 0x18c46289d90235) (w 0x1f6c01287dd0067 0x109c01680630a3a 0x962258cf1083e 0x23c073807f0d2d)) (q (w 0xb201fc15f02ba 0xb620f8425084e 0x2a94022c08f0d2d 0x253c5bc4047822a) (w 0x2a54086877509d6 0x1f541ac885d08a2 0x1140af407f8a3a 0x1bdc350807e808b))))))) (q (q (q (q (q (q (w 0x1cb435b802d008e 0x1474007801b139a 0xb6009801f00c6 0x15cc07480931825) (w 0x15404e800b02c2 0x4c00f81250bb6 0x1ca400d800f0082 0x1fe031851d0fb6)) (q (w 0x1acc03f83a1007d 0x219446c802d0e52 0x190431a85a7115a 0x18c1cd83a1004a) (w 0x32012c00f0036 0x176c02a809d0016 0x2e007801b024a 0xf40d5822b0421))) (q (q (w 0x2524006c07d0122 0x1f6c359800b005b 0x18c28e800f0036 0x18d44568013003e) (w 0x31941b2400b889e 0x260407780c507da 0x18c4e689910812 0xd4c2dd87d4807f)) (q (w 0x1dd404e83951622 0x494086800f007e 0x17c60c40898036 0x22452886a516f2) (w 0x147400d810d024a 0x1204134408d80c6 0x24401e802d14a2 0x6c046894900fa)))) (q (q (q (w 0x18d44568063001e 0x317406f40a1889e 0x45401786f70472 0x3c28e802d021a) (w 0xf2058c0630036 0x2443588aab00de 0x11c5528cd9065e 0x1a7c65c869b139a)) (q (w 0x2c05080b114a2 0x190431a85a710ca 0x6c0318025089e 0x1dc4d6400b801e) (w 0x13b41c8803d0006 0x106420d80910d62 0x4545528cd9005a 0x15d42d383a5084e))) (q (q (w 0x2cd431a88650c82 0x75458886f08007 0x43401782bf013a 0x1a6c06e802d0586) (w 0x22b432085f5074a 0x238a012cb350c6a 0x37465281af0586 0xbe05c876f08e6)) (q (w 0xfa42518c410079 0x16f419481cb052a 0x1c7404980f30c12 0xd4c192802f0b76) (w 0x2b441cb8b1101d2 0x4c00f806302c2 0x22b443f85f5074a 0x10431d88d10c6a))))) (q (q (q (q (w 0x3c59a86410b4e 0xbe00d8125021a 0xe9400d802d001a 0x784032400d801e) (w 0x1a9404882bf007a 0xb0c0868125005e 0xc012800d01ba 0x4c00f80630036)) (q (w 0x3c59a86410bea 0xf40d580868007 0xc4a4807d0122 0x2c00783a50036) (w 0xbd407d80a28007 0x22f424082a48017 0x88c01e80551562 0x394192800b0436))) (q (q (w 0x162445680b7072e 0x190431a84110bea 0x18cc2278a99024a 0x6c00183a7010a) (w 0xe009801f001e 0x256c04b805d00ad 0xf402a81ab0422 0x208c10a821b01ca)) (q (w 0x18c2d380fd0152 0x21404d8013003e 0x27a005c01b001e 0xca42d180390b0a) (w 0x10442c185ff134a 0x1134084835b0196 0x190465a83970866 0xe9c0428a710c36)))) (q (q (q (w 0x3f4111800a801b 0x6c1d38085001a 0x100c009801f001e 0xb52005c003080a) (w 0x40c00385e70336 0x3607484250846 0xca41aa85ff0195 0x18d44568397072a)) (q (w 0x3fc178800d089a 0x104411816101d2 0x101420185f50b4e 0x23d2006c3a514e2) (w 0x96110847f01ee 0x14012810709a1 0x19340af83290b3a 0x35c21284110bfe))) (q (q (w 0x2c44219844d0196 0x19043378397072a 0x1014201800d0c36 0x3dc2674005874a) (w 0x3630d866f161e 0xa4c07f87f705a9 0x17d42d382f305ea 0x17fc2f38329001a)) (q (w 0x109c21180690206 0xe942028403084a 0x14ca006c005011e 0xa4c14b85450e5a) (w 0x17d446882f5050a 0x26f4320863b08ea 0x1014200800d089a 0x854454400d874a)))))) (q (q (q (q (q (w 0x1f4048803d001a 0x322002c51d000a 0xa140808b55047e 0x6ac108821505ea) (w 0xf0c2d0859d0bd6 0xf400380ed02ba 0x108c03e80910116 0x364d5840500d2)) (q (w 0xca400681230055 0x3620280690bfe 0x2d54285823f09dd 0x14c01e82850526) (w 0x74405c40258406 0xae031818710ee 0x81453e8a7b0395 0x9410a802b007a))) (q (q (w 0x8c207841108aa 0xe5c1ca8b11064a 0x19c42e286170bd6 0x5842cf85a30b3a) (w 0x34000808f01d2 0x3c009801f0a3a 0x2fc21280630036 0x19cc03485b90bee)) (q (w 0x100c20284230132 0x47439640018006 0x1cbc394869f0dba 0x147421284270002) (w 0x7c00180050016 0x18c00d800f0026 0x169c03f86b28003 0x3631a88ad0c82)))) (q (q (q (w 0x1bc4011c48113e9 0x34046869b0dee 0x147400e8045008e 0xc002800b080a) (w 0x6c0078013003e 0x22b432085a700c6 0x4226863510ca 0x1cb4011807a801b)) (q (w 0x147400687290d3e 0x7c00180050016 0x18c00d800f0026 0x4226863511b2) (w 0x1f542558b608003 0x18c28e89cd0d6e 0x7541588770801b 0x1f7425c849f0382))) (q (q (w 0xd4c07c800d0fa2 0x217420d84e709da 0x21ac45988890832 0xe6c00580670b3e) (w 0x4220839d0206 0x1014009801f000a 0x6c00780030806 0x814112400d80c6)) (q (w 0x67414981cb05ea 0x17ac13081a2803b 0x5842cf88890b3a 0xa5c01d81048047) (w 0x163c13080e10046 0x16842c9859f1112 0x8e0b0859d0bd6 0x541cc83590039))))) (q (q (q (q (w 0xb541318105002e 0x17ac011826b05e2 0x16742c985c50c2e 0x23c0b085a10b46) (w 0x47c08a8093012a 0x2c00681250246 0x6c009801f000a 0x100c05f844100c6)) (q (w 0x179c2e685bf080a 0x3c000839d0206 0x2734396400b8006 0x41cd800b0e52) (w 0x4c00f8003000a 0x18c28e800f0036 0xe6348b868003 0x29a40788b770e95))) (q (q (w 0xbd410a85210a8e 0x1ca002c2f10586 0x1fdc0d1808f01ce 0x2bcc3a58a7b1046) (w 0xf410a82210586 0xa1440b82f505e2 0x2e02085210e36 0x78c532803517a1)) (q (w 0x12006cb8b0682 0x343b0854f05da 0xe0c10a821d007a 0xd2c26983b709a2) (w 0x15145c5850108ea 0x2344444800b0a86 0x18dc2fa85a7115a 0x113432086350c76)))) (q (q (q (w 0x131c290804901a2 0xcc3704005874a 0x107c21284270ec2 0xc007801b000a) (w 0x4068804905d6 0xa7a002c0630a42 0x1d2a005c00105d6 0x222401e8031009a)) (q (w 0x18dc10a821d0bea 0x11344de80f10c82 0x1240688761084a 0x11d41d284c70a42) (w 0x85403c80ae801b 0x29c44de807d00ea 0x2764370818f084e 0x121400685130646))) (q (q (w 0x2c2a1854508ea 0xbac00183a5000a 0x124068800f0036 0xe03185210002) (w 0xf4370809114e1 0x144c191895513b2 0x28f417c40058a86 0x26f431b82151112)) (q (w 0x143b08425089a 0x140423a8485074a 0x32742a185450eb6 0x2f43a540058092) (w 0x2e53888230dc2 0x24403a847d0079 0x19042d3800b00fa 0xe9459780f10017))))))))) (q (q (q (q (q (q (w 0x14843b08425098e 0x29c1078036801b 0x29641de81e70172 0x273463d80c301be) (w 0x343ad8c69046e 0x124068801b001e 0x1b82006c0630a42 0x14e4538892f086a)) (q (w 0x5601e80370122 0x96437084350065 0x28bc00a857b0e96 0x6c00280b90eb2) (w 0x2f043ad83a500c6 0x2c5974005801e 0x1425c855d083e 0x2f04172875b074a))) (q (q (w 0x344001801f001a 0x1484007801b0002 0x101407b400180c6 0x2cd422689730806) (w 0x87401386410cde 0x16a001c3a50122 0x21dc45f849f03d2 0x12e4001803d03a2)) (q (w 0x182001c5470916 0x6ac42480b30a72 0xe5c51c84d0800b 0x874013861b0cde) (w 0x2e4002803d0122 0x1edc391801b0006 0x43a980ad0a3a 0x3c1d280630a42)))) (q (q (q (w 0xf402586408007 0x8e4116844d0d5a 0x12fc2ae80df083e 0x1ecc4e6839b18ca) (w 0x1edc391801b0006 0x43a980ad0a3a 0x22001c0630a42 0x186c13a85f50576)) (q (w 0x2e460c8397158a 0xffc4fa8239064a 0x3c06180d3077a 0x3ac14287b9015a) (w 0x261cd8c6500c6 0x13040f0849f0171 0x296c406894708da 0x2aa4004840907e6))) (q (q (w 0xf40488063139a 0x1a004c01b001e 0x84217805101d2 0x32442c880530222) (w 0x1ecc470821d0782 0x1c8c07582850012 0x2b4009851d0f6e 0x1ee403185210ea6)) (q (w 0xf404880010006 0x1342003c01b001e 0x238410e80270cde 0x1c23a84810f66) (w 0x3c00d803d0122 0x2b428e87b70e46 0x18c29080010ea6 0x1ac4bf8768800f))))) (q (q (q (q (w 0x21dc032895b0382 0x27ea004c1ab015a 0x238445f805900e2 0x8b40f081eb0f66) (w 0x1841428009042a 0x6c00381ab17ee 0x1d4c0568013001e 0xc3dc80630a42)) (q (w 0xd2460340018002 0x2732001c0630356 0x276443986ef0662 0x6c2008a5b1306) (w 0xc5c230845f001e 0xc6418981a1033e 0x428e87cd0f5e 0x2764377400780c6))) (q (q (w 0x144c1d2832314e2 0x15142a187c9090a 0xf40488007193a 0x1ebc007801b0006) (w 0x14843ab851d0f9a 0x24b2003c0630002 0x37c1a082150216 0x21cc4e68c65097e)) (q (w 0x3c00d80910922 0x67c18b846108be 0x2b418c83130342 0x14843ab851d0f9a) (w 0x1c14280630002 0xe9410a89fa8013 0x45c0e887c910ee 0x2401e80050172)))) (q (q (q (w 0x117c0078007050a 0x1d5c28e87cd015a 0x1e03180010a42 0x21cc42b89651399) (w 0x10942a5863d0d26 0x1ebc3e680070f9e 0x67c0d083130632 0x118c22f8461062e)) (q (w 0x3c031851d0002 0x1e08c80628003 0x87459780270c81 0x151c21280070da6) (w 0x1afc36786cb015a 0xc01e80910002 0xca003c01b001e 0x1aec320844d083e))) (q (q (w 0xe9410e8a71004e 0x435f86cf0d96 0x2600d800f0122 0x2e2c26a8c650681) (w 0x2436989cd009e 0xc01e80070db2 0xdda003c001015a 0x157406f841f042a)) (q (w 0x273463284bf0736 0x260038285015a 0x324419584850365 0x3c019841f086a) (w 0x1b4c0038285015a 0x43a005c0010012 0x1f401e86990456 0x4545388c910856)))))) (q (q (q (q (q (w 0x2c0c786bb084e 0x6c00486d3074a 0x1b2c0568013001e 0x260008007050a) (w 0xf436285f50101 0x2cbc64880290c82 0x1a62005c425074a 0x22b4048815f0112)) (q (w 0x18d401e85a70096 0x11341b886bb0c82 0x25641cd86c505a6 0x1b4c4e68c650cd2) (w 0x2436c84250016 0x1b3c35f8007050a 0x3c00d80ad0d96 0x18c5f985250002))) (q (q (w 0x148436140078002 0x60318001000e 0x1f140e880b90009 0x844142807d01b6) (w 0x1f0c0d5800310ee 0x1d54009877f0a3a 0x18c00d87ad0a42 0xc3e140058002)) (q (w 0x14c28e8003850a 0x85411586af010a 0x4c3bf8125000a 0x1eb43b585210eaa) (w 0x4031801b001e 0x80c0558052800b 0x14843aa80130efe 0xaa42d185c50032)))) (q (q (q (w 0x1dac0928005007a 0x18c007801b0f5a 0x27d405240078002 0x1abc4e684810736) (w 0x1c10e821b0f7e 0xf400c851d0f86 0x1d54009877f000a 0x18c3b581250a42)) (q (w 0x1600087ad0036 0x273452c839b0149 0x19401e821d0f7e 0x1f0c009877f000a) (w 0x1e00080630a3a 0x86c3df803f0d5d 0x434009877f043a 0x26000801b1196))) (q (q (w 0x2401e82dd15e5 0x1c000801b1196 0x7345bc4007800a 0x18c0038bc68013) (w 0x2e451d40078002 0x2de465281d50022 0x1dfc0318ac30492 0x400d88cb0026)) (q (w 0xf2005c005021a 0x434465800b0012 0x1c00080050036 0x311c0d282188013) (w 0x171428e87c30692 0x57c02985a3050a 0x6c03180070012 0x4009877f000a))))) (q (q (q (w 0x1f40488042800f 0x2f0c007801b000e 0xd22003c00100c6 0xa143e185c5154e) (w 0x57c029851d0b46 0x14843aa80830016 0x6c031803d0032 0x1c10a80050002)) (q (w 0x147400182f48013 0x854031859d0bd6 0x4c3bf8009000e 0x1cf402f40038002) (w 0x3c00d81ab037e 0xc0048007000a 0x603180011786 0x18c50f801300d9))) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h59 h76 h86 h95 h97 h107 h111 h115 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1967033 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1153 u31 31) u55 55),Z2223,Z3639⟩,⟨Z307,(R (R Z1392 u95 95) u123 123),(R u115 Z2678 115),Z3857⟩,⟨Z581,(R u34 (R u1 Z1663 1) 34),Z2965,(R Z3965 u79 79)⟩,⟨Z793,(R u98 Z1938 98),Z3375,Z4071⟩⟩,⟨⟨(R u1 Z103 1),Z1200,Z2330,Z3703⟩,⟨Z377,(R (R Z1442 u84 84) u90 90),(R (R Z2752 u119 119) u125 125),Z3900⟩,⟨Z632,(R u98 Z1739 98),(R u63 (R u59 Z3031 59) 63),(R Z3993 u103 103)⟩,⟨(R u18 Z898 18),Z2016,Z3463,(R Z4106 u103 103)⟩⟩,⟨⟨(R Z164 u2 2),Z1236,Z2446,Z3764⟩,⟨(R u1 Z421 1),(R (R Z1499 u95 95) u125 125),(R u86 Z2795 86),(R Z3922 u76 76)⟩,⟨Z694,(R u98 Z1826 98),(R (R Z3119 u123 123) u128 128),Z4029⟩,⟨Z1023,Z2070,Z3536,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1303 18),(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨(R Z484 u2 2),Z1536,(R Z2911 u128 128),Z3944⟩,⟨(R (R Z749 u31 31) u47 47),Z1874,Z3318,Z4049⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u98 Z2152 98),Z3594,Z4166⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1161,(R u107 Z2252 107),Z3651⟩,⟨Z314,Z1397,(R (R Z2699 u84 84) u114 114),Z3868⟩,⟨Z590,(R u34 Z1714 34),Z2989,(R (R Z3971 u79 79) u109 109)⟩,⟨Z797,(R u98 Z1948 98),Z3399,Z4077⟩⟩,⟨⟨(R u65 Z117 65),(R u86 Z1210 86),Z2335,Z3735⟩,⟨Z400,Z1455,Z2767,Z3904⟩,⟨Z638,(R (R Z1770 u43 43) u51 51),(R u59 Z3074 59),Z4009⟩,⟨Z960,Z2021,Z3488,(R Z4112 u103 103)⟩⟩,⟨⟨(R u1 Z201 1),Z1273,(R Z2457 u47 47),Z3774⟩,⟨Z429,Z1504,Z2872,(R (R Z3928 u76 76) u103 103)⟩,⟨Z713,(R u98 Z1836 98),Z3197,Z4033⟩,⟨(R Z1046 u22 22),(R u107 Z2106 107),Z3543,Z4145⟩⟩,⟨⟨Z244,(R u59 Z1345 59),(R u115 Z2630 115),Z3829⟩,⟨Z517,(R u86 Z1546 86),Z2922,(R Z3949 u103 103)⟩,⟨Z779,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3325,(R Z4055 u109 109)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u98 Z2160 98),Z3613,(R u86 (R u82 Z1113 82) 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1180 u95 95) u119 119),Z2285,Z3668⟩,⟨Z320,Z1404,(R (R Z2722 u55 55) u61 61),Z3877⟩,⟨Z620,(R u34 Z1720 34),Z2997,(R Z3977 u79 79)⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),Z1971,Z3427,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1217,Z2345,Z3745⟩,⟨Z404,(R (R Z1473 u31 31) u61 61),Z2781,Z3913⟩,⟨Z652,(R u34 Z1800 34),(R u59 Z3081 59),Z4017⟩,⟨(R (R Z964 u81 81) u84 84),Z2034,Z3495,(R Z4128 u109 109)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1282 u81 81) u90 90),(R Z2461 u64 64),Z3800⟩,⟨(R u65 Z443 65),Z1513,(R (R Z2884 u55 55) u64 64),(R Z3935 u76 76)⟩,⟨Z721,(R u98 Z1841 98),(R (R Z3201 u61 61) u64 64),(R Z4038 u103 103)⟩,⟨(R u86 Z1053 86),(R u34 Z2125 34),Z3560,Z4158⟩⟩,⟨⟨(R u86 Z281 86),(R u59 Z1361 59),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3835⟩,⟨(R u107 Z554 107),(R (R Z1629 u31 31) u64 64),Z2946,Z3956⟩,⟨Z783,(R u34 Z1910 34),Z3335,Z4061⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u107 Z2198 107),Z3617,(R u86 (R u82 Z1120 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1189,(R (R Z2299 u47 47) u61 61),Z3686⟩,⟨(R (R Z352 u79 79) u103 103),Z1413,(R (R Z2747 u119 119) u125 125),(R Z3895 u76 76)⟩,⟨Z627,(R u34 Z1726 34),(R (R Z3016 u90 90) u114 114),Z3981⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1984 u47 47) u55 55),Z3456,Z4099⟩⟩,⟨⟨Z146,(R u86 Z1224 86),(R (R Z2376 u109 109) u112 112),Z3760⟩,⟨(R u1 Z411 1),(R Z1494 u95 95),(R u86 Z2788 86),Z3917⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1810 34),Z3112,(R Z4022 u103 103)⟩,⟨(R u18 Z981 18),(R (R Z2059 u103 103) u112 112),Z3517,(R Z4132 u109 109)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1293 18),(R u115 Z2525 115),Z3808⟩,⟨(R u65 Z452 65),Z1529,(R (R Z2906 u119 119) u128 128),(R Z3939 u76 76)⟩,⟨Z735,Z1866,(R (R Z3225 u125 125) u128 128),Z4045⟩,⟨Z1063,(R u34 Z2137 34),Z3579,Z4162⟩⟩,⟨⟨(R u86 Z289 86),Z1375,Z2665,Z3850⟩,⟨Z569,(R (R Z1654 u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z3960⟩,⟨Z787,(R u34 Z1922 34),Z3351,Z4065⟩,⟨Z1132,(R u111 (R u107 Z2207 107) 111),Z3632,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1154 u31 31) u55 55),Z2236,Z3641⟩,⟨Z308,(R (R Z1393 u95 95) u123 123),(R u115 Z2679 115),Z3860⟩,⟨Z585,(R u34 (R u1 Z1666 1) 34),Z2966,(R Z3966 u79 79)⟩,⟨Z794,(R u98 Z1942 98),Z3380,Z4074⟩⟩,⟨⟨(R u1 Z104 1),Z1202,Z2331,Z3704⟩,⟨Z378,(R (R (R Z1444 u76 76) u84 84) u90 90),Z2753,Z3901⟩,⟨Z633,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u59 (R (R Z3042 u43 43) u51 51) 59),(R Z3997 u109 109)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2017,Z3464,(R Z4109 u103 103)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z1254,Z2450,Z3765⟩,⟨(R u1 Z423 1),Z1500,(R u86 Z2799 86),(R Z3923 u76 76)⟩,⟨Z695,(R u98 Z1827 98),(R (R Z3120 u123 123) u128 128),Z4030⟩,⟨Z1038,Z2083,Z3538,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1305 18),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R u86 Z1540 86),Z2912,Z3945⟩,⟨(R (R Z750 u31 31) u47 47),Z1875,Z3319,Z4050⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u98 Z2154 98),Z3595,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1167,(R u107 Z2257 107),Z3654⟩,⟨Z315,Z1400,Z2700,Z3873⟩,⟨Z591,(R u34 Z1715 34),Z2991,(R (R Z3972 u79 79) u112 112)⟩,⟨Z817,(R u98 Z1949 98),Z3405,Z4078⟩⟩,⟨⟨(R u65 Z118 65),(R u86 Z1211 86),Z2339,Z3738⟩,⟨Z401,(R (R Z1469 u31 31) u61 61),(R Z2776 u22 22),(R Z3906 u103 103)⟩,⟨Z639,(R u115 (R u107 Z1780 107) 115),(R u59 Z3075 59),Z4011⟩,⟨(R u115 Z961 115),Z2025,Z3489,(R Z4113 u103 103)⟩⟩,⟨⟨(R u1 Z205 1),Z1274,(R (R Z2458 u47 47) u64 64),Z3793⟩,⟨(R u65 Z434 65),Z1507,(R (R Z2880 u55 55) u64 64),(R (R Z3930 u76 76) u109 109)⟩,⟨Z718,(R u98 Z1837 98),(R (R Z3198 u61 61) u64 64),Z4034⟩,⟨(R Z1048 u22 22),(R (R Z2115 u97 97) u109 109),Z3547,Z4147⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R u59 Z1350 59),(R u115 Z2636 115),Z3830⟩,⟨Z518,Z1606,(R u59 Z2926 59),(R Z3951 u109 109)⟩,⟨Z780,(R (R (R Z1904 u97 97) u103 103) u109 109),Z3327,(R Z4056 u112 112)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u98 Z2161 98),Z3614,(R u86 (R u82 Z1114 82) 86)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1181 u95 95) u119 119),Z2294,Z3680⟩,⟨Z329,Z1406,(R (R Z2724 u55 55) u61 61),Z3878⟩,⟨Z621,(R u34 Z1721 34),Z3003,(R Z3978 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1979 u47 47) u55 55),Z3434,Z4093⟩⟩,⟨⟨(R u65 Z128 65),Z1218,Z2354,Z3756⟩,⟨Z405,Z1478,Z2782,Z3914⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1801 34),Z3085,Z4018⟩,⟨(R u18 Z971 18),Z2053,Z3496,(R Z4129 u109 109)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1285 u81 81) u90 90),Z2488,Z3801⟩,⟨(R u65 Z446 65),Z1516,Z2897,(R Z3936 u76 76)⟩,⟨Z722,Z1852,Z3220,(R Z4040 u109 109)⟩,⟨(R u86 Z1057 86),(R u34 Z2126 34),Z3561,Z4159⟩⟩,⟨⟨(R u86 Z283 86),(R Z1362 u31 31),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3847⟩,⟨(R u107 Z558 107),(R (R Z1630 u31 31) u64 64),Z2947,Z3957⟩,⟨Z784,(R u34 Z1911 34),Z3337,Z4062⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u111 (R u107 Z2201 107) 111),Z3618,(R u86 (R u82 Z1121 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1190,(R (R Z2300 u47 47) u61 61),Z3688⟩,⟨Z353,Z1418,(R (R Z2748 u119 119) u125 125),Z3896⟩,⟨Z628,(R u34 (R Z1729 u2 2) 34),(R (R Z3017 u90 90) u114 114),Z3983⟩,⟨(R u18 Z887 18),Z2011,Z3458,Z4101⟩⟩,⟨⟨Z149,Z1228,(R (R Z2377 u109 109) u112 112),Z3761⟩,⟨(R u1 Z415 1),(R (R Z1495 u95 95) u125 125),(R u86 Z2789 86),(R Z3918 u76 76)⟩,⟨Z671,(R u34 Z1813 34),Z3113,(R Z4024 u109 109)⟩,⟨(R u18 Z983 18),(R (R Z2061 u103 103) u112 112),Z3521,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1297 18),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3809⟩,⟨Z459,Z1530,(R (R Z2907 u119 119) u128 128),(R Z3940 u79 79)⟩,⟨(R Z745 u31 31),Z1867,(R (R Z3226 u125 125) u128 128),Z4046⟩,⟨Z1064,(R u98 Z2145 98),Z3582,Z4163⟩⟩,⟨⟨(R u86 Z293 86),Z1381,Z2666,Z3854⟩,⟨Z573,(R (R Z1655 u95 95) u128 128),(R (R Z2960 u123 123) u125 125),(R Z3961 u79 79)⟩,⟨Z790,(R u98 Z1932 98),Z3359,(R Z4067 u103 103)⟩,⟨Z1135,(R u111 (R u107 Z2209 107) 111),Z3633,Z1135⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z1155 u31 31) u55 55),Z2241,Z3642⟩,⟨Z309,Z1394,(R u115 Z2681 115),Z3861⟩,⟨Z586,(R u34 (R u1 Z1668 1) 34),Z2977,(R Z3967 u79 79)⟩,⟨Z795,(R u98 Z1943 98),Z3395,Z4075⟩⟩,⟨⟨(R u65 Z115 65),(R Z1205 u22 22),Z2332,Z3706⟩,⟨Z381,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2755,Z3902⟩,⟨Z634,Z1746,Z3071,(R Z3999 u112 112)⟩,⟨Z917,Z2019,Z3465,(R Z4110 u103 103)⟩⟩,⟨⟨Z194,Z1259,Z2453,Z3767⟩,⟨(R u1 Z424 1),Z1501,(R Z2800 u114 114),(R Z3924 u76 76)⟩,⟨Z701,(R u98 Z1828 98),(R (R Z3122 u123 123) u128 128),Z4031⟩,⟨Z1043,(R Z2088 u43 43),Z3540,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1306 18),(R u115 Z2623 115),Z3826⟩,⟨Z512,(R u86 Z1541 86),(R u59 Z2914 59),Z3946⟩,⟨Z777,Z1877,Z3321,Z4051⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u98 Z2157 98),Z3596,(R u86 (R u82 Z1108 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1177 u95 95) u119 119),(R (R Z2275 u76 76) u112 112),Z3661⟩,⟨Z317,Z1401,Z2710,Z3874⟩,⟨Z618,(R u34 Z1716 34),Z2992,(R Z3973 u79 79)⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u98 Z1950 98),Z3417,(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z125 65),(R u86 Z1212 86),Z2341,Z3739⟩,⟨Z402,(R (R Z1470 u31 31) u61 61),(R Z2778 u22 22),(R Z3908 u109 109)⟩,⟨Z643,(R u115 (R u107 Z1792 107) 115),(R u59 Z3079 59),Z4013⟩,⟨(R u115 Z962 115),Z2028,Z3491,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u1 Z206 1),Z1277,(R (R Z2459 u47 47) u64 64),Z3794⟩,⟨(R u65 Z437 65),Z1510,(R (R Z2881 u55 55) u64 64),(R (R Z3931 u76 76) u112 112)⟩,⟨Z719,(R u98 Z1838 98),(R (R Z3199 u61 61) u64 64),Z4035⟩,⟨(R u86 Z1051 86),Z2117,Z3551,Z4149⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),(R u59 Z1351 59),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3831⟩,⟨Z520,Z1617,(R u59 Z2928 59),(R Z3952 u112 112)⟩,⟨Z781,Z1905,Z3328,Z4057⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u98 Z2163 98),Z3615,(R u86 (R u82 Z1115 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1182,(R (R Z2297 u47 47) u61 61),Z3682⟩,⟨Z332,Z1407,(R (R Z2726 u55 55) u61 61),Z3879⟩,⟨Z622,(R u34 Z1723 34),(R (R Z3013 u90 90) u114 114),(R Z3979 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1982 u47 47) u55 55),Z3439,Z4095⟩⟩,⟨⟨(R u65 Z129 65),(R u86 Z1222 86),Z2374,Z3758⟩,⟨Z406,Z1479,(R u86 Z2783 86),Z3915⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1802 34),(R Z3097 u64 64),Z4019⟩,⟨(R u18 Z972 18),Z2056,Z3498,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1286 u81 81) u90 90),(R Z2511 u51 51),Z3803⟩,⟨(R u65 Z449 65),(R Z1525 u22 22),Z2901,(R Z3937 u76 76)⟩,⟨Z723,Z1854,Z3222,(R Z4041 u112 112)⟩,⟨(R u86 Z1058 86),(R u34 Z2131 34),Z3575,Z4160⟩⟩,⟨⟨(R u86 Z287 86),Z1369,Z2647,Z3848⟩,⟨(R (R Z559 u76 76) u79 79),(R (R Z1631 u31 31) u64 64),Z2948,Z3958⟩,⟨Z785,(R u34 Z1917 34),Z3339,Z4063⟩,⟨(R u86 Z1126 86),(R u111 (R u107 Z2203 107) 111),Z3619,(R u86 Z1126 86)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1191,(R (R Z2302 u47 47) u61 61),Z3690⟩,⟨Z361,Z1427,(R Z2749 u119 119),(R Z3897 u79 79)⟩,⟨Z630,(R u98 Z1735 98),(R u63 (R u59 Z3019 59) 63),Z3985⟩,⟨(R u18 Z891 18),Z2013,Z3460,(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨Z150,(R Z1233 u84 84),(R (R Z2378 u109 109) u112 112),Z3762⟩,⟨(R u1 Z417 1),(R (R Z1496 u95 95) u125 125),Z2793,(R (R Z3919 u76 76) u79 79)⟩,⟨Z677,(R u34 Z1815 34),Z3117,(R Z4025 u112 112)⟩,⟨(R u18 Z984 18),(R (R Z2062 u103 103) u112 112),Z3524,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1299 18),(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨Z462,(R u86 Z1534 86),(R (R Z2909 u119 119) u128 128),Z3941⟩,⟨(R (R Z747 u31 31) u47 47),Z1868,(R (R Z3227 u125 125) u128 128),Z4047⟩,⟨Z1065,(R u98 Z2148 98),Z3589,Z4164⟩⟩,⟨⟨Z300,(R (R Z1389 u95 95) u123 123),(R Z2670 u51 51),Z3855⟩,⟨Z574,(R (R Z1656 u95 95) u128 128),(R (R Z2961 u123 123) u125 125),(R Z3963 u79 79)⟩,⟨Z791,(R u98 Z1936 98),Z3372,(R Z4069 u109 109)⟩,⟨Z1141,(R u111 (R u107 Z2214 107) 111),Z3635,Z1141⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1158,Z2242,Z3644⟩,⟨Z310,Z1395,Z2690,Z3866⟩,⟨Z588,(R u34 (R u1 Z1669 1) 34),Z2978,(R (R Z3969 u79 79) u103 103)⟩,⟨Z796,(R u98 Z1944 98),Z3397,Z4076⟩⟩,⟨⟨(R u65 Z116 65),(R Z1208 u22 22),Z2333,Z3733⟩,⟨Z388,Z1447,Z2761,Z3903⟩,⟨Z637,Z1753,(R u59 Z3073 59),Z4007⟩,⟨(R Z941 u51 51),Z2020,Z3467,(R Z4111 u103 103)⟩⟩,⟨⟨(R u1 Z195 1),Z1260,(R (R Z2456 u47 47) u64 64),Z3773⟩,⟨(R u1 Z426 1),Z1503,Z2859,(R Z3925 u76 76)⟩,⟨Z711,(R u98 Z1829 98),Z3177,Z4032⟩,⟨(R Z1044 u22 22),(R u107 Z2093 107),Z3542,Z4143⟩⟩,⟨⟨(R u65 Z239 65),Z1341,(R u115 Z2624 115),Z3827⟩,⟨Z513,Z1542,(R u59 Z2915 59),Z3947⟩,⟨Z778,Z1888,Z3323,(R Z4053 u103 103)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u98 Z2158 98),Z3604,(R u86 (R u82 Z1109 82) 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1179 u95 95) u119 119),Z2281,Z3665⟩,⟨Z318,Z1402,(R (R Z2721 u55 55) u61 61),Z3875⟩,⟨Z619,(R u34 Z1719 34),Z2994,(R Z3976 u79 79)⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1955,Z3420,(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z126 65),Z1216,Z2343,Z3741⟩,⟨Z403,(R (R Z1471 u31 31) u61 61),(R Z2779 u22 22),(R Z3909 u112 112)⟩,⟨Z650,Z1799,(R u59 Z3080 59),Z4015⟩,⟨(R u115 Z963 115),Z2031,Z3493,(R Z4125 u109 109)⟩⟩,⟨⟨(R u1 Z207 1),Z1280,(R (R Z2460 u47 47) u64 64),Z3799⟩,⟨(R u65 Z440 65),Z1512,(R (R Z2883 u55 55) u64 64),(R Z3932 u76 76)⟩,⟨Z720,(R u98 Z1839 98),(R (R Z3200 u61 61) u64 64),Z4036⟩,⟨(R u86 Z1052 86),(R u34 Z2119 34),Z3553,Z4151⟩⟩,⟨⟨(R u86 Z276 86),(R u59 Z1357 59),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3832⟩,⟨(R Z536 u43 43),Z1620,(R Z2937 u61 61),Z3953⟩,⟨Z782,(R u34 Z1906 34),Z3333,Z4060⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u111 (R u107 Z2197 107) 111),Z3616,(R u86 (R u82 Z1119 82) 86)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1187,(R Z2298 u47 47),Z3684⟩,⟨(R (R Z348 u79 79) u103 103),Z1411,Z2732,Z3881⟩,⟨Z625,(R u34 Z1724 34),(R (R Z3015 u90 90) u114 114),(R Z3980 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1983 u47 47) u55 55),Z3445,Z4097⟩⟩,⟨⟨(R u65 Z130 65),(R u86 Z1223 86),Z2375,Z3759⟩,⟨(R u1 Z408 1),Z1490,Z2787,Z3916⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1803 34),Z3111,Z4020⟩,⟨(R u18 Z974 18),(R (R Z2058 u103 103) u112 112),Z3500,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1290 18),(R Z2512 u51 51),Z3806⟩,⟨(R u65 Z450 65),(R u86 Z1528 86),Z2904,(R Z3938 u76 76)⟩,⟨Z726,Z1855,(R (R Z3224 u125 125) u128 128),Z4042⟩,⟨(R u86 Z1059 86),(R u34 Z2132 34),Z3578,Z4161⟩⟩,⟨⟨Z288,Z1370,Z2664,Z3849⟩,⟨Z568,Z1649,Z2958,Z3959⟩,⟨Z786,(R u34 Z1918 34),Z3341,Z4064⟩,⟨Z1129,(R u107 Z2205 107),Z3620,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1192,Z2329,Z3697⟩,⟨Z375,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z2750 u119 119) u125 125),Z3898⟩,⟨Z631,(R u98 Z1736 98),(R u63 (R u59 Z3025 59) 63),Z3987⟩,⟨(R u18 Z893 18),Z2014,Z3462,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨Z159,Z1235,(R (R Z2379 u109 109) u112 112),Z3763⟩,⟨(R u1 Z420 1),(R (R Z1497 u95 95) u125 125),(R u86 Z2794 86),(R Z3920 u76 76)⟩,⟨Z693,Z1824,(R (R Z3118 u123 123) u128 128),Z4026⟩,⟨(R u18 Z985 18),Z2064,Z3525,(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1302 18),(R u34 (R u18 Z2557 18) 34),Z3816⟩,⟨(R Z483 u2 2),(R u86 Z1535 86),(R (R Z2910 u119 119) u128 128),Z3943⟩,⟨(R (R Z748 u31 31) u47 47),Z1872,Z3317,Z4048⟩,⟨Z1069,(R u98 Z2151 98),Z3591,Z4165⟩⟩,⟨⟨Z302,(R (R Z1390 u95 95) u123 123),(R Z2671 u51 51),Z3856⟩,⟨Z575,(R (R Z1657 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),(R Z3964 u79 79)⟩,⟨Z792,(R u98 Z1937 98),Z3373,(R Z4070 u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R u107 Z2220 107) u123 123),Z3637,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
