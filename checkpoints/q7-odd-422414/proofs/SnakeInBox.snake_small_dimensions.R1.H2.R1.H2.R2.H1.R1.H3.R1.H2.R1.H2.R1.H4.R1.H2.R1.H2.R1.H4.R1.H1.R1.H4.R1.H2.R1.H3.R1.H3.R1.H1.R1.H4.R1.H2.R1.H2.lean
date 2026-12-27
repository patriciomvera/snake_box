import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 10603487262) (lf 548871) (lf 548871)) (lf 88521357598865) (lf 7047094345) (lf 1657386792259289136)) (node (node (lf 43433863553039) (lf 131953610063926) (lf 43433863553039) (lf 43433863553039)) (lf 15637815465) (lf 132505178595533) (lf 8389566525)) (node (node (lf 29139004497941) (lf 133056342933606) (lf 29139004497941) (lf 29139004497941)) (lf 97318524493969) (lf 66526963769429) (lf 3522871)) (node (lf 102815008776339) (lf 4094124059) (lf 893029) (lf 3375481))) (node (node (node (lf 2617434119) (lf 10604216350) (lf 2617434119) (lf 2617434119)) (lf 1466531) (lf 13893214411) (lf 63228563054643)) (node (node (lf 113810124955787) (lf 13825065027) (lf 113810124955787) (lf 113810124955787)) (lf 129205167022219) (lf 8855446076609772716176) (lf 3514795)) (node (lf 47830836371463) (lf 133603213598867) (lf 123709622395033) (lf 3211591)) (node (lf 103914386186389) (lf 4094074909) (lf 15504007335) (lf 10939924496))) (node (node (node (lf 110511187435657) (lf 15704809578) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 14832738507) (lf 134706483601589)) (node (node (lf 97316511015053) (lf 133054732320846) (lf 97316511015053) (lf 97316511015053)) (lf 12685025453) (lf 6241853525) (lf 3391773)) (node (lf 7896026202252887867526) (lf 16443187381) (lf 53332555767837) (lf 3539287)) (node (lf 88521357615247) (lf 581699) (lf 136905372803241) (lf 86871619387416))) (node (node (node (lf 11476885643) (lf 15369355310) (lf 11476885643) (lf 11476885643)) (lf 1384489) (lf 114363102445710) (lf 66528305946681)) (node (node (lf 3422724115) (lf 133055940280416) (lf 3422724115) (lf 3422724115)) (lf 96768768688270) (lf 1540279456911376406) (lf 3244331)) (node (lf 7969822190145161576584) (lf 8120639543) (lf 1585320401323032608) (lf 3506535)) (node (lf 53328528793625) (lf 47834058006599) (lf 129207784521898) (lf 86871887822876)))) (node (node (node (node (lf 1335431) (lf 102265185058846) (lf 1335431) (lf 1335431)) (lf 123705863938201) (lf 14027399367) (lf 132506990739664)) (node (node (lf 43432789794823) (lf 12482797626) (lf 43432789794823) (lf 43432789794823)) (lf 25841543503883) (lf 114912858284177) (lf 68726792364093)) (node (node (lf 117108525703317) (lf 133056611369066) (lf 117108525703317) (lf 117108525703317)) (lf 132503030800529) (lf 66526963769369) (lf 3408193)) (node (lf 12550660251) (lf 103916399648939) (lf 1941733) (lf 3506553))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (lf 10773348927599370633250) (lf 13893197963) (lf 16309313747)) (node (node (lf 113811198697607) (lf 15435874371) (lf 113811198697607) (lf 113811198697607)) (lf 3288703019) (lf 12470512450370236071954) (lf 3227913)) (node (lf 100615582834835) (lf 4094074931) (lf 8265118743802991411352) (lf 3440975)) (node (lf 121508719730829) (lf 8389107741) (lf 1908841) (lf 9664225296))) (node (node (node (lf 1812045835) (lf 16241680498) (lf 1812045835) (lf 1812045835)) (lf 56628540137479) (lf 14027432077) (lf 2040051)) (node (node (lf 114910844559503) (lf 14362124374) (lf 114910844559503) (lf 114910844559503)) (lf 15906218125) (lf 7852433429) (lf 3473695)) (node (lf 84628054252200188107210772) (lf 1396146674501828646) (lf 12839492372788570325020) (lf 3440993)) (node (lf 720663361889681550) (lf 598083) (lf 1925227) (lf 102264782405656))) (node (node (node (lf 24740957921293) (lf 133052584837166) (lf 24740957921293) (lf 24740957921293)) (lf 7046766631) (lf 62127843434573) (lf 1693419988130136120)) (node (node (lf 3422773267) (lf 15436914790) (lf 3422773267) (lf 3422773267)) (lf 3288719405) (lf 118211661586583) (lf 3440943)) (node (lf 17044376608779) (lf 8120639541) (lf 1013430876934635680) (lf 3342697)) (node (lf 2214830105) (lf 127007486189767) (lf 68727060930637) (lf 102265050841116)))) (node (node (node (node (lf 89070240874630) (lf 123155906297886) (lf 89070240874630) (lf 89070240874630)) (lf 1008894837821505680) (lf 14564335817) (lf 132506722107568)) (node (node (lf 113809185431691) (lf 12483076154) (lf 113809185431691) (lf 113809185431691)) (lf 102816082665643) (lf 132506252353741) (lf 3195139)) (node (node (lf 47830433718291) (lf 136355548954736) (lf 47830433718291) (lf 47830433718291)) (lf 1466419) (lf 136904298930391) (lf 3522881)) (node (lf 1286173) (lf 103366643826858) (lf 1612345848116297798) (lf 3219847))) (node (node (node (lf 13355901063) (lf 13825761358) (lf 13355901063) (lf 13355901063)) (lf 1417385) (lf 5436448843) (lf 1099011914909499570)) (node (node (lf 7600842263877932630150) (lf 16643981379) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 4094042157) (lf 16309215443) (lf 3457297)) (node (lf 118208171548823) (lf 4094074901) (lf 14832722075) (lf 3162451)) (node (lf 8117414157133615939724) (lf 851282596235411612) (lf 66527500754985) (lf 15369109520))) (node (node (node (lf 2885902347) (lf 1335420) (lf 2885902347) (lf 2885902347)) (lf 96218610196615) (lf 1695823) (lf 1990887)) (node (node (lf 6493974569610265067656) (lf 131955757547606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360113478899384334) (lf 14832836821) (lf 3195173)) (node (lf 119307280507029) (lf 100617327796375) (lf 14832803997) (lf 3539297)) (node (lf 87421510402190) (lf 1679561) (lf 7181459499) (lf 123155503644696))) (node (node (node (lf 95118293082253) (lf 12214362166) (lf 95118293082253) (lf 95118293082253)) (lf 3825541129) (lf 44535523123217) (lf 1024107)) (node (node (lf 14161191059) (lf 16241279077) (lf 14161191059) (lf 14161191059)) (lf 7583703087) (lf 1777753) (lf 3162419)) (node (lf 87421711769739) (lf 101717107875993) (lf 1859683) (lf 3441009)) (node (lf 6509830173) (lf 118211393151111) (lf 132507057627309) (lf 123155772080156)))) (node (node (node (node (lf 2617319431) (lf 128653464518686) (lf 2617319431) (lf 2617319431)) (lf 417827) (lf 14564270217) (lf 7852679251)) (node (node (lf 96217938927759) (lf 131953878499386) (lf 96217938927759) (lf 96217938927759)) (lf 129205167038635) (lf 123709085524113) (lf 3326211)) (node (node (lf 30238650327059) (lf 16644014200) (lf 30238650327059) (lf 30238650327059)) (lf 102816485367955) (lf 136904298930389) (lf 3227973)) (node (lf 85837127663781805736280076) (lf 102816283967642) (lf 128108608643271) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 1876003) (lf 84122371432583) (lf 84122371432583)) (lf 1876141) (lf 7315529805) (lf 68727597867093)) (node (node (lf 82208726765350394861289480) (lf 15369617486) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7315234829) (lf 1744981) (lf 3522841)) (node (lf 118208171532435) (lf 12148170901) (lf 14765605018) (lf 3359063)) (node (lf 1288047087694594062) (lf 175925887434784) (lf 136905372803303) (lf 133050571571216))) (node (node (node (lf 11476770955) (lf 113261375242286) (lf 11476770955) (lf 11476770955)) (lf 127005875364007) (lf 1504245711217672206) (lf 1892535)) (node (node (lf 7674638256168252850312) (lf 15369764960) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524477583) (lf 1761367) (lf 3326245)) (node (lf 6789122479188201341064) (lf 3825655861) (lf 1008927826794610844) (lf 3342691)) (node (lf 2214846493) (lf 1876173) (lf 129207851638955) (lf 131951596797976))) (node (node (node (lf 17043571204107) (lf 12214640694) (lf 17043571204107) (lf 17043571204107)) (lf 12416524455) (lf 62128917192781) (lf 876603)) (node (node (lf 12013756563) (lf 1015909) (lf 12013756563) (lf 12013756563)) (lf 7583703081) (lf 66526963769431) (lf 3359031)) (node (lf 10537361555) (lf 1116994424628740264) (lf 1089997568963535010) (lf 3539313)) (node (lf 6509830161) (lf 1646665) (lf 62129454063665) (lf 131951865233436))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10940039198) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863954585) (lf 7047159881) (lf 132507057856689)) (node (node (lf 25840603750411) (lf 133053121708086) (lf 25840603750411) (lf 25840603750411)) (lf 15637881001) (lf 114912858316945) (lf 8389501021)) (node (node (lf 46731190542357) (lf 136354877866086) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 53332287332377) (lf 3277117)) (node (lf 10671579283) (lf 3959840811) (lf 958565) (lf 3424633))) (node (node (node (lf 9597689991) (lf 11677319203) (lf 9597689991) (lf 9597689991)) (lf 1859747) (lf 129206509478091) (lf 16443662563)) (node (node (lf 113811198697611) (lf 14362001475) (lf 113811198697611) (lf 113811198697611)) (lf 6862972516324592599178) (lf 1728595) (lf 3547567)) (node (lf 47832447049751) (lf 8929043885775664726162) (lf 136904298930329) (lf 3244363)) (node (lf 121508719763613) (lf 8389107765) (lf 127008828350631) (lf 95667175669776))) (node (node (node (lf 110512261177481) (lf 16107044899) (lf 110512261177481) (lf 110512261177481)) (lf 56628540153895) (lf 15906480331) (lf 1117027414004498612)) (node (node (lf 114908697059469) (lf 136353267253326) (lf 114908697059469) (lf 114908697059469)) (lf 15906250925) (lf 7852466261) (lf 3359007)) (node (lf 7896026205551422750854) (lf 12685058197) (lf 68725987057741) (lf 3244381)) (node (lf 88521357582479) (lf 614467) (lf 132506789159081) (lf 10939990040))) (node (node (node (lf 13624369291) (lf 126455514972206) (lf 13624369291) (lf 13624369291)) (lf 3288670247) (lf 113813011087502) (lf 66527500640313)) (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (lf 96768768655502) (lf 1540278906820018198) (lf 3309867)) (node (lf 7969822190145161560200) (lf 66524279136297) (lf 1585320401054597152) (lf 3539303)) (node (lf 2214846481) (lf 56630687948871) (lf 1941613) (lf 10940022812)))) (node (node (node (node (lf 1204363) (lf 10603749406) (lf 1204363) (lf 1204363)) (lf 123705863938193) (lf 14564270279) (lf 132506990739632)) (node (node (lf 43433863667727) (lf 113262180548666) (lf 43433863667727) (lf 43433863667727)) (lf 58827026571307) (lf 132506252353743) (lf 14020088509751603462204)) (node (node (lf 954862087519248530) (lf 136355146301546) (lf 954862087519248530) (lf 954862087519248530)) (lf 797232803100295312) (lf 123709622509781) (lf 3440961)) (node (lf 12550627475) (lf 103916399648923) (lf 2007269) (lf 3539321))) (node (node (node (lf 11208351879) (lf 12482723875) (lf 11208351879) (lf 11208351879)) (lf 1384611) (lf 129206509461643) (lf 16309313715)) (node (node (lf 113811198828687) (lf 15704342595) (lf 113811198828687) (lf 113811198828687)) (lf 4094009387) (lf 14430150867) (lf 3326217)) (node (lf 118207768879251) (lf 7852171315) (lf 9150562459341049888920) (lf 3457359)) (node (lf 6936696433977169445004) (lf 95509714816837451367415836) (lf 66528037642343) (lf 113259361976336))) (node (node (node (lf 1812062219) (lf 16643981347) (lf 1812062219) (lf 1812062219)) (lf 88858040197222780681601030) (lf 15906611405) (lf 2040039)) (node (node (lf 114908697043081) (lf 15369683030) (lf 114908697043081) (lf 114908697043081)) (lf 1433647) (lf 14564368595) (lf 3490079)) (node (lf 84628054252200188107210760) (lf 1396146674501828630) (lf 15101305045) (lf 3473761)) (node (lf 87971601793174) (lf 630851) (lf 7315742819) (lf 10201096216))) (node (node (node (lf 42333143965709) (lf 136351119769646) (lf 42333143965709) (lf 42333143965709)) (lf 3825606697) (lf 44535523155985) (lf 1693419987324829752)) (node (node (lf 5570256915) (lf 15705350250) (lf 5570256915) (lf 5570256915)) (lf 62125695688749) (lf 14430134423) (lf 3457327)) (node (lf 32437673631771) (lf 8120639529) (lf 123709823844512) (lf 3244397)) (node (lf 53328528777241) (lf 113812943986823) (lf 110016824868412175078228012) (lf 10469531676)))) (node (node (node (node (lf 1105927) (lf 10604027934) (lf 1105927) (lf 1105927)) (lf 1008894837687255184) (lf 15638077641) (lf 1085497268139327664)) (node (node (lf 87420906365063) (lf 15369453626) (lf 87420906365063) (lf 87420906365063)) (lf 96218878664843) (lf 123709085556881) (lf 3227907)) (node (node (lf 30238650343447) (lf 16107143280) (lf 30238650343447) (lf 30238650343447)) (lf 63225610018867) (lf 123709622509721) (lf 3547567)) (node (lf 33537051025429) (lf 103366643826842) (lf 1612345848116297766) (lf 3342715))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 13356032135) (lf 13356032135)) (lf 1482921) (lf 6241755211) (lf 2007157)) (node (node (lf 1187857) (lf 1015875) (lf 1187857) (lf 1187857)) (lf 3288702989) (lf 14430134419) (lf 3490065)) (node (lf 100615582834823) (lf 7852236853) (lf 14161633435) (lf 3277139)) (node (lf 8117414157133615890572) (lf 103916332548268) (lf 108807456308923179341512744) (lf 126453501706256))) (node (node (node (lf 5033385995) (lf 100067235512366) (lf 5033385995) (lf 5033385995)) (lf 127005338443943) (lf 1504246261309063238) (lf 1990871)) (node (node (lf 7674566190327676371080) (lf 133055269191766) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1360112928808026126) (lf 16443449557) (lf 3227941)) (node (lf 119309428007063) (lf 12282388631) (lf 14832738461) (lf 3162467)) (node (lf 1318945) (lf 1745097) (lf 7181262891) (lf 15369175064))) (node (node (node (lf 112710479126669) (lf 113261912113206) (lf 112710479126669) (lf 112710479126669)) (lf 7046897705) (lf 62128917192783) (lf 1024059)) (node (node (lf 10403111059) (lf 16242221170) (lf 10403111059) (lf 10403111059)) (lf 62125695688721) (lf 53332287348821) (lf 3277107)) (node (lf 102815008792731) (lf 136901614280857) (lf 106994141370980030466244642) (lf 3457393)) (node (lf 2214797329) (lf 127007486173319) (lf 1067481769849749676) (lf 15369207836)))) (node (node (node (node (lf 1543626759) (lf 131951999451166) (lf 1543626759) (lf 1543626759)) (lf 811043) (lf 8560262142083443769480) (lf 7852679219)) (node (node (lf 113810124972175) (lf 133053390143546) (lf 113810124972175) (lf 113810124972175)) (lf 102816082649227) (lf 132505178546321) (lf 3350935)) (node (lf 47830836371475) (lf 133603213615283) (lf 123709622493337) (lf 3260741)) (node (lf 103914654638235) (lf 1548349) (lf 15638257831) (lf 83572547584016))) (node (node (node (lf 110510650499207) (lf 1876131) (lf 110510650499207) (lf 110510650499207)) (lf 1876149) (lf 5436448781) (lf 68727597867061)) (node (node (lf 82209907429036952849072140) (lf 126457662455886) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879686315) (lf 5973385299) (lf 3162395)) (node (lf 100615985488007) (lf 16443154611) (lf 14094516378) (lf 3424599)) (node (lf 1288047087694561294) (lf 175925887369248) (lf 132506789404873) (lf 136349106503696))) (node (node (node (lf 10403045515) (lf 117659421818926) (lf 10403045515) (lf 10403045515)) (lf 127005338427527) (lf 114912858300559) (lf 1761463)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 96218744414351) (lf 48934106587159) (lf 3211559)) (node (lf 7969714099905612644488) (lf 66524279136309) (lf 1843297) (lf 3359079)) (node (lf 53328528793629) (lf 1876181) (lf 129758144512202) (lf 133051108442136))) (node (node (node (lf 17043571204103) (lf 15369420854) (lf 17043571204103) (lf 17043571204103)) (lf 11342766217) (lf 62128917192777) (lf 1702428836518248506)) (node (node (lf 14161240211) (lf 1876092) (lf 14161240211) (lf 14161240211)) (lf 7583703057) (lf 53332287348761) (lf 3424567)) (node (lf 102814874558603) (lf 1531963) (lf 1876069) (lf 3277173)) (node (lf 88521357631641) (lf 5973286983) (lf 1657386792527921232) (lf 133051376877596))))) (node (node (node (node (node (lf 1138823) (lf 95668115193886) (lf 1138823) (lf 1138823)) (lf 123705863954577) (lf 5973286921) (lf 132507057660081)) (node (node (lf 43433863536651) (lf 136351656640566) (lf 43433863536651) (lf 43433863536651)) (lf 8560118009301034123400) (lf 123709085573321) (lf 8389369917)) (node (node (lf 86321931657363) (lf 15436054630) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849681) (lf 66526963769417) (lf 3350935)) (node (lf 102815008776331) (lf 3959840795) (lf 1876195) (lf 3449251))) (node (node (node (lf 11208302727) (lf 11678277678) (lf 11208302727) (lf 11208302727)) (lf 368681) (lf 15772262603) (lf 16443662547)) (node (node (lf 96217938911367) (lf 15033172035) (lf 96217938911367) (lf 96217938911367)) (lf 8633859947400709554314) (lf 63227757764691) (lf 3383707)) (node (lf 47832446984199) (lf 1482805) (lf 136903761928345) (lf 3342667)) (node (lf 121506572181645) (lf 4094009373) (lf 15503777959) (lf 100065222246416))) (node (node (node (lf 900812294115631238) (lf 16107462768) (lf 900812294115631238) (lf 900812294115631238)) (lf 56628540203047) (lf 14832771277) (lf 1103514964915290292)) (node (node (lf 97317584773263) (lf 13825441870) (lf 97317584773263) (lf 97317584773263)) (lf 12684992653) (lf 5973385237) (lf 3408159)) (node (lf 1253401) (lf 16443220149) (lf 53332555702301) (lf 3318163)) (node (lf 87421577519247) (lf 680003) (lf 9150634525732254580904) (lf 95667712540696))) (node (node (node (lf 13624500363) (lf 128654538260526) (lf 13624500363) (lf 13624500363)) (lf 3825541159) (lf 1712209) (lf 1693419988130267224)) (node (node (lf 3422740499) (lf 15033401440) (lf 3422740499) (lf 3422740499)) (lf 96218677297294) (lf 119311441748119) (lf 3326251)) (node (lf 1269787) (lf 66524279136281) (lf 123709890961569) (lf 3211625)) (node (lf 53328528793617) (lf 98530627489893313900199942) (lf 62129722712141) (lf 95667980976156)))) (node (node (node (node (lf 1335435) (lf 113260301500446) (lf 1335435) (lf 1335435)) (lf 123705863905425) (lf 15638012103) (lf 1085497268139327664)) (node (node (lf 87420906365067) (lf 117660227125306) (lf 87420906365067) (lf 87420906365067)) (lf 58827026554891) (lf 123709085573265) (lf 3162371)) (node (node (lf 1237015) (lf 15704490090) (lf 1237015) (lf 1237015)) (lf 1080961229026328744) (lf 119311441764505) (lf 3473729)) (node (lf 12550627467) (lf 103916399583387) (lf 1892455) (lf 3162491))) (node (node (node (lf 13355835527) (lf 12483584058) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 15772246155) (lf 16309182643)) (node (node (lf 6420178585566483398790) (lf 16107044931) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3020251149) (lf 16309199059) (lf 3244301)) (node (lf 87421443301511) (lf 4094107701) (lf 14832787659) (lf 3490127)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 62129454243913) (lf 117657408552976))) (node (node (node (lf 2885804043) (lf 16644333688) (lf 2885804043) (lf 2885804043)) (lf 88859811084653856798556166) (lf 14832738445) (lf 2040023)) (node (node (lf 114910844559501) (lf 126458199326806) (lf 114910844559501) (lf 114910844559501)) (lf 1360113478899417126) (lf 14832804051) (lf 3522847)) (node (lf 84122774184073) (lf 1396146674501730326) (lf 15101305037) (lf 3490145)) (node (lf 87971601793166) (lf 696397) (lf 7315742795) (lf 113259898847256))) (node (node (node (lf 9887797121271134789642) (lf 11677958190) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 3288670217) (lf 53331750412361) (lf 1121530463204868280)) (node (node (lf 5570453523) (lf 16107044965) (lf 5570453523) (lf 5570453523)) (lf 3288719401) (lf 14430036119) (lf 3506479)) (node (lf 10404224881745549475850) (lf 8120639513) (lf 123709823778976) (lf 3285391)) (node (lf 2214830097) (lf 118210990497927) (lf 132507057873101) (lf 113260167282716)))) (node (node (node (node (lf 1006706695) (lf 15369224222) (lf 1006706695) (lf 1006706695)) (lf 319523) (lf 14027399305) (lf 1990771)) (node (node (lf 96216999387271) (lf 126456320278586) (lf 96216999387271) (lf 96216999387271)) (lf 129204361732267) (lf 132505178579089) (lf 3285391)) (node (node (lf 47830836387863) (lf 136355683172466) (lf 47830836387863) (lf 47830836387863)) (lf 92487031319405306755432466) (lf 119311441666201) (lf 3178821)) (node (lf 51129237069837) (lf 103366643761306) (lf 1612345848116068390) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 14362632278) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1876137) (lf 5167996941) (lf 68727597867123)) (node (node (lf 44532435656719) (lf 117661569302606) (lf 44532435656719) (lf 44532435656719)) (lf 4094009357) (lf 16309182611) (lf 3522833)) (node (lf 118207768879239) (lf 12416622771) (lf 14765670602) (lf 3293523)) (node (lf 1302559) (lf 103915929829532) (lf 108807751456828358694338600) (lf 128652524994576))) (node (node (node (lf 5033517067) (lf 102266258800686) (lf 5033517067) (lf 5033517067)) (lf 100616656707719) (lf 1504246261309063182) (lf 1990839)) (node (node (lf 7674638247921714299016) (lf 136353804124246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524510375) (lf 16443482325) (lf 3260709)) (node (lf 119307280490633) (lf 828762948696850582) (lf 123709890928797) (lf 3260771)) (node (lf 18144022470681) (lf 1876169) (lf 130307900334283) (lf 126454038577176))) (node (node (node (lf 918828892453707914) (lf 117659958689846) (lf 918828892453707914) (lf 918828892453707914)) (lf 7046766601) (lf 53331750412305) (lf 942187)) (node (node (lf 12013723795) (lf 16643981413) (lf 12013723795) (lf 12013723795)) (lf 7583703085) (lf 66526426882133) (lf 3309875)) (node (lf 10671595675) (lf 136901614182553) (lf 133606435250403) (lf 3482023)) (node (lf 53328528744465) (lf 1035941177416278150) (lf 1080994217999302828) (lf 126454307012636)))) (node (node (node (node (lf 2617368583) (lf 133051511095326) (lf 2617368583) (lf 2617368583)) (lf 1368227) (lf 1663051) (lf 64329148424243)) (node (node (lf 113811198713999) (lf 136351925076026) (lf 113811198713999) (lf 113811198713999)) (lf 129205167055019) (lf 132506252353681) (lf 3449251)) (node (lf 47832446984211) (lf 102816619585683) (lf 136903762026649) (lf 3293509)) (node (lf 121506840682651) (lf 4094124061) (lf 128108608413863) (lf 85771570872336))) (node (node (node (lf 92919001325703) (lf 15436374118) (lf 92919001325703) (lf 92919001325703)) (lf 1026919682631073954) (lf 7315628109) (lf 112434676543674628493180980)) (node (node (lf 82209907429036952849072136) (lf 128656685744206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992683) (lf 6241820755) (lf 3244315)) (node (lf 118208171532423) (lf 12685090997) (lf 1810525) (lf 3473751)) (node (lf 1288046537603203086) (lf 175925618933792) (lf 132506789404841) (lf 9664692240))) (node (node (node (lf 11476787339) (lf 123156980039726) (lf 11476787339) (lf 11476787339)) (lf 8486285992611741450374) (lf 114363102478534) (lf 1117025763931635894)) (node (node (lf 1204243) (lf 128657893703776) (lf 1204243) (lf 1204243)) (lf 792729753094504590) (lf 1540279456911474758) (lf 3309863)) (node (lf 7969822190145161576596) (lf 3825655849) (lf 1585320401323098192) (lf 3424615)) (node (lf 18144022437905) (lf 125358554317000) (lf 129758144512170) (lf 136349643374616))) (node (node (node (lf 25840603766799) (lf 126456051843126) (lf 25840603766799) (lf 25840603766799)) (lf 15637749927) (lf 62128917192721) (lf 8389566573)) (node (node (lf 14161436819) (lf 128658296356966) (lf 14161436819) (lf 14161436819)) (lf 97318524526737) (lf 66526426882121) (lf 3473719)) (node (lf 10537361547) (lf 4094124083) (lf 827491) (lf 3342709)) (node (lf 88521357631633) (lf 7047028807) (lf 1657386792527921200) (lf 136349911810076))))) (node (node (node (node (node (lf 1204359) (lf 100066161770526) (lf 1204359) (lf 1204359)) (lf 88521223381137) (lf 7047028745) (lf 132506789224625)) (node (node (lf 25840603750407) (lf 12214829110) (lf 25840603750407) (lf 25840603750407)) (lf 1400875) (lf 132505178595529) (lf 68727329366077)) (node (node (lf 99516339658901) (lf 131957099724906) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833297) (lf 53332287234073) (lf 3375425)) (node (lf 10671579275) (lf 3959775259) (lf 1908965) (lf 3473785))) (node (node (node (lf 13355786375) (lf 12214255651) (lf 13355786375) (lf 13355786375)) (lf 434221) (lf 15772278987) (lf 16443662515)) (node (node (lf 113810124955783) (lf 1876035) (lf 113810124955783) (lf 113810124955783)) (lf 8633913990596238000266) (lf 47834460741651) (lf 3211529)) (node (lf 87421443301523) (lf 3825639475) (lf 9150593986187843240136) (lf 3359055)) (node (lf 121508719730837) (lf 8389107757) (lf 1044962122311188646) (lf 102264245534736))) (node (node (node (lf 900812294652502150) (lf 16241279011) (lf 900812294652502150) (lf 900812294652502150)) (lf 56628003266567) (lf 15906513101) (lf 1117027413064843444)) (node (node (lf 114909770817679) (lf 123159664394326) (lf 114909770817679) (lf 114909770817679)) (lf 15906349229) (lf 7852499029) (lf 3440927)) (node (lf 48929945346057) (lf 1499191) (lf 68725987057693) (lf 3375457)) (node (lf 720663361889681550) (lf 811075) (lf 9150666052578913616040) (lf 100065759117336))) (node (node (node (lf 7453250302387237781643) (lf 131953073193006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 2751782921) (lf 53331750412365) (lf 1693419988130267192)) (node (node (lf 5570224147) (lf 15435874405) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 14430134471) (lf 3359023)) (node (lf 17044376608787) (lf 3825639449) (lf 123709823844560) (lf 3309929)) (node (lf 6509830175) (lf 118211393167559) (lf 62129722712109) (lf 100066027552796)))) (node (node (node (node (lf 1335443) (lf 117658348077086) (lf 1335443) (lf 1335443)) (lf 725166411895472272) (lf 13490512009) (lf 132506990543024)) (node (node (lf 96216999387275) (lf 123157785346106) (lf 96216999387275) (lf 96216999387275)) (lf 90068884532266470469812234) (lf 132505178595473) (lf 3187075)) (node (node (lf 17044108140563) (lf 133057014022256) (lf 17044108140563) (lf 17044108140563)) (lf 1080961228892078224) (lf 123709622509769) (lf 3506497)) (node (lf 6862900449933387776138) (lf 102816351084699) (lf 57731273252903) (lf 3187075))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (lf 1482915) (lf 1053955576194228362) (lf 133605898215603)) (node (node (lf 7600770206283894702214) (lf 16241279043) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 7315234859) (lf 14295916691) (lf 3326221)) (node (lf 100615985504407) (lf 3825639445) (lf 14832787611) (lf 3539279)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 66527500755017) (lf 123154966773776))) (node (node (node (lf 5033287691) (lf 1015843) (lf 5033287691) (lf 5033287691)) (lf 100617059377319) (lf 15906480269) (lf 2039991)) (node (node (lf 114910844690577) (lf 128657222615126) (lf 114910844690577) (lf 114910844690577)) (lf 1360113478899417102) (lf 14295916693) (lf 3178789)) (node (lf 101715094462613) (lf 1396146124410372118) (lf 15101304989) (lf 3514795)) (node (lf 87971601760398) (lf 11953940565911115726914) (lf 7315742763) (lf 117657945423896))) (node (node (node (lf 86321394720907) (lf 102266795671606) (lf 86321394720907) (lf 86321394720907)) (lf 7046832169) (lf 62127843434569) (lf 1024115)) (node (node (lf 12013707411) (lf 16108003440) (lf 12013707411) (lf 12013707411)) (lf 3288719377) (lf 972895731106496662) (lf 3522863)) (node (lf 87421711769747) (lf 101717107974297) (lf 123709555343520) (lf 3375473)) (node (lf 53328528777233) (lf 127008023109831) (lf 132507057873069) (lf 117658213859356)))) (node (node (node (node (lf 1543577607) (lf 126454441230366) (lf 1543577607) (lf 1543577607)) (lf 352291) (lf 15638143177) (lf 7852679267)) (node (node (lf 113809185431687) (lf 128655343566906) (lf 113809185431687) (lf 113809185431687)) (lf 102815948431499) (lf 132506252353737) (lf 3293443)) (node (node (lf 47832447000599) (lf 16241361010) (lf 47832447000599) (lf 47832447000599)) (lf 102816619602099) (lf 136903762043033) (lf 3195205)) (node (lf 85837127663781805736280084) (lf 846779546229620890) (lf 1612345298024710182) (lf 3416479))) (node (node (node (lf 9740205152083657170950) (lf 15033720928) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1482925) (lf 6241787981) (lf 66528306159669)) (node (node (lf 44533509529617) (lf 123159127523406) (lf 44533509529617) (lf 44533509529617)) (lf 7315365933) (lf 1089988771796639890) (lf 3490073)) (node (lf 100615985488019) (lf 12685058227) (lf 14765670554) (lf 3342675)) (node (lf 1288047087694594070) (lf 175925887434800) (lf 108807751488355205353373736) (lf 131951059927056))) (node (node (node (lf 9597722763) (lf 11677491246) (lf 9597722763) (lf 9597722763)) (lf 100617059360903) (lf 1504246261309030414) (lf 1892567)) (node (node (lf 7674638256168252850316) (lf 14362312790) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524510351) (lf 9003002018649834406036) (lf 3309861)) (node (lf 119309428007061) (lf 1515577) (lf 123709890863261) (lf 3309923)) (node (lf 18144022470673) (lf 1745101) (lf 130307900137643) (lf 128653061865496))) (node (node (node (lf 1171471) (lf 123157516910646) (lf 1171471) (lf 1171471)) (lf 11879653543) (lf 62127843434513) (lf 942139)) (node (node (lf 14161207443) (lf 16644874360) (lf 14161207443) (lf 14161207443)) (lf 3288670225) (lf 53332287348809) (lf 3326259)) (node (lf 102814874558611) (lf 833265998702641304) (lf 1053968771944571042) (lf 3506545)) (node (lf 6509830169) (lf 1035945575462789254) (lf 1974385) (lf 128653330300956)))) (node (node (node (node (lf 4764852231) (lf 136350046027806) (lf 4764852231) (lf 4764852231)) (lf 1400995) (lf 12175328511995280900106) (lf 7718199347)) (node (node (lf 96217938911371) (lf 12483264570) (lf 96217938911371) (lf 96217938911371)) (lf 129204361715851) (lf 8265082710607389065360) (lf 3482023)) (node (lf 30238650327047) (lf 133603213631667) (lf 136904298930377) (lf 3342661)) (node (lf 86322065875085) (lf 8389107771) (lf 15504007367) (lf 86871082516496))) (node (node (node (lf 92919001391241) (lf 15704342563) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 14027432139) (lf 136905641320661)) (node (node (lf 79724190736521) (lf 131955220676686) (lf 79724190736521) (lf 79724190736521)) (lf 15906218155) (lf 7852433491) (lf 3326235)) (node (lf 118209782210711) (lf 12416622741) (lf 68725987057749) (lf 3490135)) (node (lf 88521357615255) (lf 1441184869865881632) (lf 136905372803273) (lf 85772107743256))) (node (node (node (lf 13624270987) (lf 11677769774) (lf 13624270987) (lf 13624270987)) (lf 8486322021408760414342) (lf 114363102478478) (lf 2039929)) (node (node (lf 1812111379) (lf 131956428636256) (lf 1812111379) (lf 1812111379)) (lf 96768768688294) (lf 1540279456911474710) (lf 3162411)) (node (lf 7969822186296669536392) (lf 3825655833) (lf 1585320401323098144) (lf 3457383)) (node (lf 2214846489) (lf 1630279) (lf 129758144315562) (lf 10201563160))) (node (node (node (lf 43432789811215) (lf 128655075131446) (lf 43432789811215) (lf 43432789811215)) (lf 12416589993) (lf 123709085573325) (lf 8389566557)) (node (node (lf 7748434236364146507923) (lf 131956831289446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849709) (lf 66526426882073) (lf 3506487)) (node (lf 12550643867) (lf 4094124075) (lf 860261) (lf 3252619)) (node (lf 123705863954589) (lf 5973352521) (lf 1657386792527724592) (lf 10469998620))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e8a48dc5810bd5 0x114a48ec2fb05e2 0x10441ee491f88e6 0x118c204845e9243) (w 0x249648e86009247 0x1d6a493c07d059d 0x1e6436149298f32 0x6dc495c7070d87)) (q (w 0x24be3c286e8925b 0x24c646d85ab11c5 0x16ac499c5090fa9 0x24de3cc8706926b) (w 0x244446f85090fb1 0x24ee02e80ac9273 0x117a49ec0f30725 0x1a7c3c3493f8906))) (q (q (w 0x1c423c3c75f0cce 0x25061de87118d46 0x250e3ae87850d8d 0x24ce481893311b5) (w 0x1b2c1de86a10e1d 0x251e0b28392928b 0x1c2c4a4c7850f05 0x1dc24a6c6671297)) (q (w 0x25463c1894f8f0a 0x1b9a28ac51507b9 0x1b0c3c049538f32 0x1e143a449558376) (w 0x158c4acc78312af 0x158a4aec66912b7 0x16ac332495f83ce 0x258e361874692c3)))) (q (q (q (w 0x1e643c049658376 0x1a743c1866892cf 0x25ae494878092d3 0x25b62d589610b22) (w 0x8a438e87450dad 0x1c2a4b8c3cf12df 0x252c1de49738f0a 0x1a7c3af49758cd2)) (q (w 0x25e649b86e692ef 0x14d24bdc9670df1 0x10fc490497d884e 0x26063cc876e92ff) (w 0x260e241848907b9 0x1cfc4b086a10f11 0x1b3635186cc930b 0x17ac38c877f0ed5))) (q (q (w 0x1d3c35945eb879e 0xb924c3c7770d67 0x9141664989853a 0x263617883bc9317) (w 0x263e37587750d91 0x26460e780f30399 0x24924c9c12d039d 0x78c3d749258b56)) (q (w 0x198c300499583ce 0x1d1c3b783bd0ac6 0xc8400849978e0e 0x8140e749998442) (w 0x1bc63c786f09337 0xd224cec13f03a1 0x26043ad499f86c2 0x263c0dc475b8bf6))))) (q (q (q (q (w 0x6e41cd89469343 0x1a7c38386c90772 0x1a9637386eb0d4a 0x1b9e0f081130375) (w 0x15ac2b684cb12fd 0x6ea4a3c5390a6e 0x15ba4d1c3bb1256 0x122c2b749a58a42)) (q (w 0x26a605581cc934f 0x27c4d5c8350021 0x214c0558872935b 0x20a404f8010935f) (w 0xdc40ac49b190a6 0x26d63a7874c9367 0x26e62b089b78e1e 0x15ba4ddc7750e55))) (q (q (w 0x1d3c39649bd892e 0x1bea4dfc6ed0e5b 0x258c2b0469d8d3a 0x5e40be80109383) (w 0x271642880109387 0x4241bc8370021 0x12141ee482d905a 0x27261f7845c938f)) (q (w 0x14524e3c54d138d 0x1a7c375450d8a1a 0x1bae38682d10a2b 0x424e5c47f07b9) (w 0x27361ee883b9076 0x273e0c181870021 0xd3237cc7990df1 0x252c33449d192f6)))) (q (q (q (w 0x275637c870693a7 0x1a8437f49d7869a 0x276e365834d13b3 0x1b1c4eec7850e75) (w 0x1ce24f0c4e113bf 0x27963c089e38f32 0x1de24f3c69d0d8d 0xd3a4f4c6010d46)) (q (w 0x424f5c6cb13b2 0x1a8c37749ed9052 0x27be4ee87288d47 0xd8446a49f189c2) (w 0x22124fac87513e7 0x27de43b887509f2 0x1e524fcc9e30e8d 0x1a8436547958f2e))) (q (q (w 0x24de49b87388d97 0x27ee43b836111c5 0x1a86350874d0ac1 0xb824fec0a10399) (w 0x61400849ff8156 0xc5434a86f29403 0x20d411e46958daa 0x1c541e74a039196)) (q (w 0x23ec428823c940b 0x8a434d86d890a3 0xf3c197896e8d37 0x1b662148538865f) (w 0x72a4b7c09f0399 0x28260c08a07824e 0xe5241ac8351401 0x28240084a01831a)))))) (q (q (q (q (q (w 0xeea414c86f1052 0x6240e84a0b936e 0x283e14e82de941b 0x28460c2809f03a1) (w 0x742509c29d0bbd 0x1bac1dd4a158156 0x28660c181ca942f 0x1d1c50dc7990e4d)) (q (w 0x287e4dd86c8943b 0x16e44664a2188ae 0x24bc37d4a2391a2 0x216451081ba925f) (w 0x17c0564a21900a 0x6ea512c46108ba 0x1e143944a2793c2 0xe7c1ce87fe9453))) (q (q (w 0x1f941d4886c9457 0x1fdc1d4890c945b 0x28c62d58594945f 0x42519c9450375) (w 0x20c40084a35904a 0x28de19c810a9063 0x28c51cc29b05c1 0xb444c781ba9477)) (q (w 0x97610e825c947b 0x183c30584130b89 0xf541ed8526947f 0x104420b86109483) (w 0x291634f87729487 0x291e42d84f910d5 0x292615e82c70bbd 0xef2525c3f308c1)))) (q (q (q (w 0x128c29d4a4d85de 0x1740684a4f883a 0x7ec0e5405980b2 0xde2529c13114a3) (w 0x10ba52ac231046e 0x295e29b853b0882 0x14342774a598156 0x297625583dc94b7)) (q (w 0x118252fc3110721 0x16242f94a6188ca 0x195c329890094c7 0x233432888d294cb) (w 0xe4a532ca6514cf 0xb4a534c335067a 0x1e3c3464a6b925e 0x29b611480030d9e))) (q (q (w 0xeea537c5090cd1 0x19344694a718e0e 0x194c46a4a738c92 0x29de539891514eb) (w 0x29e643a865511a5 0x29e432d86531105 0xb3c4bc83ba94f3 0x1a3c346800294f7)) (q (w 0x1a3e20483f68d1b 0x20da53ec03108c1 0x25ec3354a7f8306 0x1a3c22f497b869a) (w 0xaec153468f88c6 0x1562540c2e505c6 0xe6c1dc4a83899a 0x87410f82e4950b))))) (q (q (q (q (w 0x1f72540ca81150f 0x214a544c35f06c2 0x62429b4a8b86c2 0x2a3e1ef84ee951b) (w 0x17d4548c48707b9 0x139c255844b08ba 0x19a2273c53b0a72 0xd945374a9386ca)) (q (w 0x2a56122859694df 0x2a5e11185850af1 0x1bf254cc0a7039d 0x18c2f04a9b8d3e) (w 0x178c2ee4a9d80c2 0x2a862138462953f 0x17842ed82bf09cd 0x195c3298a97084e))) (q (q (w 0x183c209849e89cf 0x17c2f04aa38c16 0x27544cf4aa580ba 0xd841de4aa7877a) (w 0x26064c087269553 0x1a7c3864aab8c02 0x2ab601982e28d3f 0x15e234fc69f0ee5)) (q (w 0x15e23b9c64b0c92 0x14ea557c6550cb2 0x72a558c18b0966 0x27541a54ab381ee) (w 0x14da55bc3b9156b 0xb0c1704ab98316 0xb041704abb857e 0x9dc1704abd857a)))) (q (q (q (w 0x9dc017825e957f 0xb92560c2e105ca 0x2a6c3af4ac380c2 0x744275853a8ebf) (w 0x2b1624384609537 0x1822563c30105c5 0x25cc1dc4ac98b76 0x6241cc46fb8df6)) (q (w 0x1cc63c7873092e7 0x271a565c6351189 0x122c2b349c78a96 0x29c0558a34959b) (w 0x21640528830959f 0x72c02d8183159e 0x109c29d4ad1839e 0x264e053899295a7))) (q (q (w 0x36a56aca850725 0xbbc3db44198832 0xb2c1788ad790ce 0x2b5e48e8ad695b3) (w 0x2b6e053802f03a1 0xed256ec4b10a75 0x1e143ae4adf8462 0x2b8e1f7846295c3)) (q (w 0x199a572c54d07b9 0x13441ee49d193a2 0x2ba6055845e95cf 0x1c9a575c3e708b9) (w 0xc3a4b3c66912ce 0xa042e24aed846e 0xf72577c6090c1e 0xf72578c50b0a1e))))))) (q (q (q (q (q (q (w 0x102c1ee4af38a3e 0x2bde2a58ae495eb 0xd3257cc4ff0cd1 0x272a3afc5950ebe) (w 0x2ac2314485890a 0x2bee245845c9397 0x42377c9e90ddd 0x1a741a547c38f86)) (q (w 0x2bf61a2864693d3 0xf72115c22b0021 0x104c1ee4aff892e 0x2c0e04681cc9603) (w 0x14ac2b784450ad5 0xe62295c3d107ae 0x10442b54b05863e 0x9143ea4b078ada))) (q (q (w 0x23410281cc9613 0x15de2c285769617 0x10e11a804307b9 0x158a505ca0b0abd) (w 0x1d3c3bb4b0d88fa 0x2c461018a08961f 0x157a589c42708b9 0x27541de4b1589f6)) (q (w 0x1a541144b178696 0x2c66195861b0d2b 0x2c6e0db89df09bd 0x2c7629d84410a6d) (w 0x15e22d1c5a3152d 0x6ea2bcc6530cae 0xee258fc34b13ce 0x274c1dc4b218752)))) (q (q (q (w 0x17ce22585f293a7 0xe62591c1890725 0x62429d8b258bb2 0x2ca650e855c964f) (w 0x158a595c47308aa 0x2cbe2708b2d93f2 0x2cc6290851b07b9 0x19ac17385a90c21)) (q (w 0x2bca599c36d077a 0x124457f4af38a32 0x182416185f28923 0xd141c84aff8c22) (w 0x258c2b1433b8676 0x11d459bc1b9166b 0x5ac0db4b3980fe 0x14244ad866a9677))) (q (q (w 0x8c023495b8b56 0xb92023c0db01ae 0x16c22f4abf957e 0x8040e74b3d80c6) (w 0x2c3e587874c967f 0x11ee2d6847b0bf5 0x17822d6c1750399 0x8040e34b41885a)) (q (w 0x28742294b43811a 0x276439f4b458ac6 0xd2a4ecc4e10696 0x279c1a54b478622) (w 0x1cec4ab855e9693 0x2cd659a81b692af 0x48c4f0c9e1036d 0x2d361508b049697))))) (q (q (q (q (w 0x1e8a5a7c46d0ac5 0x9dc12e4b5188ea 0x2d560ed87e496a7 0x165c2c882690495) (w 0x137439f874f0ec2 0x1c1436e87370952 0xc34b86990e8a 0x208c42b81210236)) (q (w 0x9a633988548497 0x266413446dd8316 0x1c7e38f83ce96af 0x6da5acc17f0769) (w 0x2d6e0b2817f16aa 0x14f42a88b550abd 0xafc2b885e096ab 0x2d7e545834a96bb))) (q (q (w 0x11cc3adc75b0b21 0x1d3c39f4b618b56 0x1fc0918a2096c7 0x80c23287a3100a) (w 0x15ac2b381d3041a 0x258c0db4a2190b2 0x214c523812316aa 0x194c42d86550c92)) (q (w 0x152c3f2885d03b6 0x14d40b289c3100a 0x270e412853b139e 0x16ac4b089510bf5) (w 0x2c824a8c86310ce 0x1f944e7c7510e22 0x74c0fd855f1516 0x1c4c3804b658396)))) (q (q (q (w 0x13545ab86308e03 0x2d9e51087c496af 0x13c452384ff10ba 0x2d5c36e853696d3) (w 0x10b443688250022 0x117236ec9c30baa 0x1d6a4e1c45f005a 0x128404b846307be)) (q (w 0x2d5e2d589c308ca 0x2d824e7c9cf0abd 0x219c5ab885907c6 0x11cc4a84b5790ba) (w 0x2d641c8495190ce 0x291c4a885ef04d2 0x2546436886b0bc6 0x114c27f811713e1))) (q (q (w 0x159c51084650f8a 0x21641f1895110ba 0x14dc20e85d7084e 0x134c26a86270a6a) (w 0x214c43186330c82 0x21ac329885b0caa 0x2c3c2ae46418c92 0x4b45b249518bf6)) (q (w 0x2d5c5ae85f493e3 0x288643185e310c2 0x18ac2f0838f0545 0x20140918b3496af) (w 0x7bc3398855164e 0x2d544b18b5a96b3 0x215459388050246 0x17bc5ab86310ce6)))))) (q (q (q (q (q (w 0x21b442e8a471442 0x209429d85350a96 0x1954429800507ae 0x1924435865310b6) (w 0x15b2510c6dd0c82 0x17ec0db846503a6 0x1e643c2876f0d8e 0x2d9a5abc7390e76)) (q (w 0x13825aec4f109fe 0x14da5abc12316ae 0x1d1c3638b5516b6 0x1ce439d87990f0a) (w 0x13825adc12309c2 0x1f1408b81eb12ae 0x14f42a889f10fca 0x2d6c40281890a6e))) (q (q (w 0x216c523826910a6 0x1bfc5af41eb90d6 0x48c270873f0e9e 0xc444298189100a) (w 0x152c29b8b5d04d2 0xf8c43681eb10ba 0x1754213863110b2 0x216c43586411442)) (q (w 0x1954329864910a6 0x190632888630dba 0x1b763d1809b1009 0x288622e89c307ed) (w 0x157a5adc4730bfd 0x5fc3f24b5f83ce 0x2cd433981db10aa 0x14d25b0c1650246)))) (q (q (q (w 0x19041ee844b0886 0x48c0db464190c2 0x21540c4880496cb 0x2dae10687c496cf) (w 0xf3c3a9878f0e29 0x164423786390ae6 0x1e043b085fb12c2 0x1cfc3cc874f0ede)) (q (w 0xf8c2d584dd0e72 0x1c5625683dc88df 0x16ac2c847398bda 0x1cec4a785fa8e7f) (w 0xf8c23784dd08d2 0x277426f446f8b56 0x1c641e7473b8e92 0xf8c5b4846e8e33))) (q (q (w 0x111c510886d10b2 0x208c42b84430896 0x218c2f185c910be 0x1c54433886b10b6) (w 0x1904251861510c2 0x194c32a88530ca2 0x218432087390c92 0x19063a3856088df)) (q (w 0x1ce6212854d0a69 0x253e27089f90ab9 0x1f1238ec71d079d 0x7a41dc4b6986da) (w 0x25643324b6d86da 0x2dc60ed855e96df 0x1b760f381f90db9 0x2dce22a8a1d0ac1))))) (q (q (q (q (w 0x1cac3ba86c90371 0x2dde03f845716eb 0x247a5bcc18d0a75 0x48c1a54b299652) (w 0x135e08484d696f7 0x11cc3ad867d12d9 0x1d6e43188670b56 0x25b6431873f10cd)) (q (w 0x2df6335894b0771 0x115a3aeca290eb9 0x92c3938b45009e 0x1f94091879903b6) (w 0x2d542a8894f0e8e 0x92e1f184b90a7a 0x2d5c270867d1309 0x26162d583e30246))) (q (q (w 0x2614402818904d1 0x152c29b8b5d02ca 0x21ac32a885310ce 0x21641f1886d0c92) (w 0x2616431865310b6 0x1384339812316cd 0x114c39587750e7a 0x14d429b8b5d083a)) (q (w 0x261457784650a96 0x218c430885907c6 0x194c42d865510a6 0x11bc436864910d6) (w 0x26162a5897c8e57 0x11cc594472b8e56 0x109c29e885907c6 0x28a629d8537083a)))) (q (q (q (w 0x291c435875b10d9 0x194c42d83e30c92 0x7ac0084b2990c6 0x18c454e80f910da) (w 0x20941f18b290ae2 0x192452388671452 0x1954431865310b6 0x1e2433e89609453)) (q (w 0x25442ae874d0e9e 0x14f4510886d08ca 0x28a442c897d084e 0x21ac43188670b56) (w 0x1924395885d148e 0x2d8429b474d8ca6 0x2c9c134424b8496 0x15c4315824b100a))) (q (q (w 0x216c3248a470c2a 0x92e32a88530ca6 0x201407c80f50395 0x7ac0e981e70022) (w 0x18c4032841d168a 0x209412585dd0bb6 0xf8c3248a470caa 0x7ae431865310b6)) (q (w 0x1f94315816516b1 0x15442ed853b0f46 0x21644be8427091e 0x2bbc232886d03d6) (w 0x1cac42e8a470e9a 0x214c324846f10c2 0x7ae329885b0caa 0x7ac125c73907b9)))))))) (q (q (q (q (q (q (q (w 0xf8c3ad472b90c2 0x15c42228a2110b2 0x10942ed853510da 0x14d23a6c85b10c6) (w 0x1d34577843f088a 0xf74395885d148e 0x194c237886103d6 0x24920f5c64910d6)) (q (w 0x11944338863091a 0x21641f184528e57 0x1e1439487710e56 0x119454586670f06) (w 0x18cc26984d50ace 0x92c43188670b56 0x21ac42d865510c2 0x188c2ed841d0c92))) (q (q (w 0x92e237865303d6 0x2a2c5ae896708a5 0x122c26a885907c6 0x92c57784650922) (w 0x1954429886310c2 0x18cc324886b10b6 0x7ac31185db083a 0x247a125c46f0ca6)) (q (w 0x109c42c44d387c6 0x1e0c3c2872909a6 0x1cae20e863312c2 0x1d1c3f285470ab9) (w 0x1c9c402879902ea 0xf8c29b845316c2 0x21b4213841d10b2 0x119421f83dd09aa)))) (q (q (q (w 0x291c395886715de 0x188c2ed824b10ba 0x218c237886103d6 0x21ac42d865510a6) (w 0x7ae32886530c92 0x274a125c5b90c11 0x1fc0dc45b986da 0x1c9e1af83bc8c47)) (q (w 0x15da077c0ef146d 0x162c32245778446 0xc8e11083228c8b 0xa9a151c21f0545) (w 0x87c15242a7843e 0x97e10e825e854b 0x191a321c58b0c85 0x161c2e346478b16))) (q (q (w 0x17d62c485f48b8f 0x2b3a2e2c5870b89 0x88c3b9472b8142 0x1d6e1118aae8e9b) (w 0x15e23b8c4d515f9 0x15fc2d945798446 0x18f62c1863c8b67 0xa3a20fc3c3083d)) (q (w 0x15fc2da428f842e 0x16de2bf85b68b6b 0x12a218ac2190629 0x85412644a9878a) (w 0xf961e083e4849b 0x2b022b9c21b0ae5 0x160c58c4773950e 0x1a5e34b80028b07))))) (q (q (q (q (w 0xa34cc6990005 0x1a4c00146918d22 0x1a4e36782288007 0x8a2367c6d10451) (w 0x1b5411446d18da6 0x8a636b82288da7 0xf3a36ac717079d 0x1e4c33d43cf8e36)) (q (w 0x19ee3c6867a8daf 0x1ac2360c7970d81 0x1d3c35b46b18eea 0x1ad638986b48d6f) (w 0x1d4a35cc7130d71 0x1e3c35d47138f1e 0x1b7e3c786de8d77 0x1a4233dc78f0cf5))) (q (q (w 0x1e4436746918f22 0x1b563c886d48d9f 0xa354c77f0d51 0x1dfc36840038efe) (w 0x1c5e3bf87188da3 0x1b4a38cc76d0ea9 0x1db41e746d38eda 0x1c6e3a28734879f)) (q (w 0x1c7234bc7450d2d 0x1c14355471d8e8a 0x1abe38286ae8d57 0x1b9235fc7050d7d) (w 0x1c1437b46e58e0a 0x1a6638286988def 0x4210ec21d0021 0x88c008422f845e)))) (q (q (q (w 0x87e10f80108447 0x42110c2210021 0x20bc008422d845a 0x1cd640180108e0b) (w 0x423a2c83d0021 0x2114008474f9092 0x1d563f180108ea7 0x423b6c84d0021)) (q (w 0x1e8400847759082 0x26004823c8023 0x8f2006c00d0479 0xf1c2b9400f801e) (w 0x162c3b8423d8afa 0x15f610c85828ae7 0x1c522c1c1e51671 0x1c723b8c1eb10c2))) (q (q (w 0x176a3bfc4fd09ea 0x1dc43148783884a 0x1842237c1eb08de 0x298c16182310b8a) (w 0x1e36338886c8f0b 0x1e3e00680090441 0xef23c8c39d0771 0xb9c1dd479386da)) (q (w 0x16bc2d889708f2f 0x1e6601481408b5f 0xa923d0c2bd0769 0x1f8e1cc8393057a) (w 0xeea401c00b01f6 0x1a7c2ff48258e22 0x1a5c37a482f8776 0x19a44f284de907b)))))) (q (q (q (q (q (w 0x21162108a209083 0x1dc27089ef08b1 0x1e344324849821a 0x2dd422c446f88de) (w 0x18441618a628f1b 0x5cc1c9484d8c12 0x28a61d3869a92cf 0x28de48e8a2d0775)) (q (w 0x5c40e680570359 0x2abe52285fe950f 0x124c560c20b0ad9 0x1741524acf8aae) (w 0x252e4a5866a95fb 0xb9c2d48b19877a 0x28d2594c60f0c12 0x2ce6006800f0012))) (q (q (w 0x11dc5aacb7508a9 0x19c44324b5780fe 0x2d8608684e296b3 0x176a420c1171081) (w 0xafc2fa4b678bc6 0x2dfe2ed85e116eb 0x137a5c0c08d1469 0xac10e4b83822e)) (q (w 0x21061b28840970b 0xefe388839b077d 0x16ca3b3c71d0ecd 0x1d9636785b38eca) (w 0x73a5c3c4270a71 0x62429c4b898126 0x2e36337886c9717 0x2e462378b8f90d2)))) (q (q (q (w 0x25241a5861b0ccd 0x1140af4b938d3a 0x2e5e50f8622972b 0x14d25ccc1650a71) (w 0x2dfa5cdc4a3083a 0x1a7c3004b7f884e 0x1e4c3e24b9d877a 0x82c0e98209123a)) (q (w 0x72c0a881ac8f27 0x2ce64308b38923b 0x2bba5cfc1f70771 0x7ec5164ba18cae) (w 0x16ce36a85b29747 0x1b5620684090c11 0x2e9630784130c15 0xef238dc71b0ead))) (q (q (w 0x10cc2294ba785ce 0x6c34c4ba9886e 0x2eae22b8453009e 0x137427080e70951) (w 0x12a45d58736975b 0x39e26e84e101ce 0xf3a5d7c443085d 0x128c39981eb07f2)) (q (w 0x215c42f84dd175a 0x1d0c2a44bb190d2 0x17b43c145498e2e 0x114c027841e8e2f) (w 0x1a6c3b4474388ae 0x2ece4db855e8f07 0x10b429c4bb58772 0x2eac3924bb7831a))))) (q (q (q (q (w 0x107422a47438e86 0x2ee634083b89757 0x2e3a39dc73b0abd 0x19cc4364bbb8ca2) (w 0x2d2c4294bbd90aa 0x1f9440281db0caa 0x14dc0b2817f0312 0x2eec5de886307c6)) (q (w 0x2d2e42d8a47171e 0x21260e688490395 0x74c0fe8b511689 0x1d245af48499092) (w 0x201409184e113ba 0x195442983e31092 0x291c5dd88630a7a 0x5fc29d841d10b6))) (q (q (w 0x7ac1e883d30ab2 0x2d2c5c7867110ca 0x21b433988550ab6 0x191e1a286469093) (w 0x1f94402854716e1 0x3625a5c17f0312 0xee41db81d305ce 0x1c4454586690d02)) (q (w 0xec4f187810e82 0x1dc23284750f46 0x109422c84530ee2 0x28d429c8655083a) (w 0x2e3c25a886b176e 0x19c4432873d1376 0x21b433988551696 0x128c26e89dd0e92)))) (q (q (q (w 0x2eec43183e31092 0x72a01dca4710b6 0x28d40f388050276 0x2e025a8c1d3169a) (w 0x20143e281cd13e2 0x21545a881e703ee 0x21b4338867310ca 0x1d2429e855f03a6)) (q (w 0x157423a87a313ba 0x1d2401d853d0a5e 0x128c25a84dd13ba 0x2eec43183e31092) (w 0x291c42d886b171e 0x14be19b83228077 0x27c61cc8849872a 0xec5a8c653171d))) (q (q (w 0x2dc64e081b68077 0x12da5c0c10501fd 0x1ce45ddc53901f6 0x2ef61eb854d084a) (w 0x13725dfc4910ad9 0x3f44014bc187c6 0x1f945168b6c9007 0x218c1f184e0945b)) (q (w 0x19544298651022e 0x1f940f68a3696db 0x28b45b54a378f46 0xa642fa4b6b946e) (w 0x1e4e3c98b6a9787 0x1d04516c7111459 0x14843e2811709c2 0x2efc2b7854f09e2))))))) (q (q (q (q (q (q (w 0x11bc24b83d310c2 0x13825b5c65510a6 0xb9c08b83bd126e 0x2d742908a430f8a) (w 0x12a25aec4970ace 0x22434c84f50e6e 0x5a40b384e109c6 0x2265b281230376)) (q (w 0x80c3e284ff16d9 0x1b0c4f18089100a 0x153c3f28b210e0e 0x1144411885716ba) (w 0x2a2c0e9885308de 0x2174434865510d6 0x218c1f18b6b0076 0x21a442d886b0ca2))) (q (q (w 0xec42e886d0cde 0x1f14516878a8113 0x208e27885210cd6 0x126451b869f1249) (w 0x2da4411469f88ca 0x16ac34f856f0a42 0x2c1c2a7865110c6 0x1a7e433846f10d6)) (q (w 0x208e2f08bc30bb5 0x21b4337869f10d1 0x1a7e044803b10ba 0x11a623485e90bf5) (w 0x1dfc5d8863912c1 0x25b411e875708d2 0x194443183e30b56 0x278c4948949148a)))) (q (q (q (w 0x1e4c383870b0e1a 0x216c435885710be 0x19bc434867110ca 0x219c01d885d10da) (w 0x15aa01dc69f0112 0xea044cbbf0a16 0x107429c403b96a2 0x10be217853888d3)) (q (w 0xf722f4c4a316c1 0x2dd234fc5530aa2 0x1d5e2ed85e10896 0xf723bfc5ed0bb5) (w 0x14741ee47938b7e 0x1c9420f451d8a4a 0x134422289208a4b 0x24862f6860890bf))) (q (q (w 0x14d24b6c27f1671 0x51c0dd4a2d9776 0xe7c1dc4a37817a 0x5e60bc85369517) (w 0xe441ca80f90645 0x2d4634c87249673 0x2d762fd841d16cd 0x582322c3450c89)) (q (w 0xaec1854b61807e 0x2da61e98b9096cf 0x24825b5c4650c21 0x26dc2b149218922) (w 0x2dd608981b696db 0xf725c8c9b50ac5 0x6241ca4bbb888a 0x129c5a8841e9787))))) (q (q (q (q (w 0x1374027801b079a 0x278c48f845701ce 0x15744a787471436 0x1c4068404f88e6) (w 0x18442f7896c929f 0x19245c7496d8c12 0x1c4c349403b8076 0x7325e2c23d16a3)) (q (w 0x28b25e3c09b03fa 0x2f265bf875707ae 0x2f2e22e840b1441 0x28b25e6c4cb12f9) (w 0xafc1514bcf8842 0x25c0488a348547 0x2e0e27d8b8297a3 0x57a5e4c4271791))) (q (q (w 0x9e1fb8031004e 0x2f325e9c69f0a71 0xfa422e4bcd89a2 0x1dfe211877e97ab) (w 0x164a4acc9590abd 0x6e22d8c5b10486 0x18741a54bd782ca 0x2f6609181ba8c3b)) (q (w 0x2ec2573c44115cd 0x119423c845d07be 0x258433e863912a2 0x1d1c3a489e31292) (w 0x2f424a8c4270b56 0x14ec22f87a3096a 0x15745a5846508fa 0x109c339885512a2)))) (q (q (q (w 0x219c30a803b10b2 0x117a3d1cb5910c6 0x62c29d48638856 0x108c49f4867896a) (w 0x25462218608927f 0x2baa240c4811521 0x108c5104a91890e 0x3a43464b4b87a2)) (q (w 0xf5c2934bb18d26 0x110c3c24bd187a2 0x25464a8884c8f0b 0x2d623c2c78515dd) (w 0xc841cc4bdb9626 0x18a43bf877097bb 0xec42c8b5903d6 0x291c435886d0f46))) (q (q (w 0x1944329885b0c92 0x7ac2438b1283d7 0x21b43d1803b10b2 0x291c328885b10d6) (w 0x21745c786490ca6 0x56c19f896c8ee3 0x2e8c505496d82c2 0xb9c40287c512da)) (q (w 0x18440868123022e 0x1034207840b09c2 0x1d1c4f1877107be 0x7ac24388530abe) (w 0x21b43d1803b10b2 0x216c3248a4710d6 0x2e3c32a86510ca6 0x2644402440f90ba)))))) (q (q (q (q (q (w 0xfac2158a3503ce 0x74c36e846108be 0x21640f58487081e 0x21ac43687a30076) (w 0x194c42d8649148e 0x2d6442e8b8f0ca2 0x2c3c2b141eb90da 0x158a2fdc5fb081f)) (q (w 0xf7c53046dd89f2 0x5e625a81788ee3 0x2d62134c17f04d1 0x21644368539084e) (w 0x151c3f282690076 0x7ac29e885d10da 0x9a65b7856283d7 0x18023d1c44707b9))) (q (q (w 0x1f1623e8b0d161e 0x72a3f2c16f0391 0xfa454b496d826e 0x12142058bda9323) (w 0x218401d885916d2 0x2e34434846f10da 0x27742714a4783d6 0x2f6429d86c70946)) (q (w 0x201459e885b0246 0x28d41ef83e700ee 0x117422f88530e56 0x109c32a88671386) (w 0x19c4339886510aa 0x1214523856f03a6 0x218401d885916d2 0x2e34434846f10da)))) (q (q (q (w 0x44c58f403b83d6 0xf9e380834c83d7 0xacc21d84c5065d 0x65e0cc819704d6) (w 0x21ba159c16f13d9 0x273a197c6730312 0xdb4442443b8a8e 0xcbe197888688df)) (q (w 0x87a262c29d0731 0x15d42f0472b80c2 0xace0b882b28aeb 0xe62402c3a90775) (w 0x10a422f48558542 0x2186213845e90b3 0x21fa432c67310dd 0xdb45da486d8ce2))) (q (q (w 0xe8c1dc49cf8a12 0xbb43494a3586d2 0x15541ee4a4785d2 0xbb41144a618aae) (w 0x62429d4b0f85d2 0x2da619b839896b3 0x344f64b6f872a 0x1e925c6c87b001e)) (q (w 0x245c64b8f88ea 0x2e8e0fb87c6971b 0xe525edc09505c5 0x2a5c2f04bdf853a) (w 0x2f8e30382e297c3 0x7425f2c2ff05c1 0x2f8a5f3c183024e 0x28c231459b8b36))))) (q (q (q (q (w 0x2afc12f82e497c7 0x2fae01982e497d3 0x14d2572c4d115c9 0x289a5f6c53901f6) (w 0x7fc0e64a27822a 0x2ac2304bef82e6 0x73404c87a497e3 0x15dc318865c97e7)) (q (w 0x6140c089ec97eb 0x2fe650e845497ef 0x15b25c6c87b1719 0xc841c94bfb891a) (w 0x11842208af497fb 0x16ac58c4af588be 0x169412f4b1985e2 0x19ac4b5859497ff))) (q (q (w 0xc4276814092d7 0x300613e825e89db 0x300e04b809113d9 0xe42602c25305bd) (w 0x2e3a603c39501f2 0x26be42989af0132 0x2e3e1f8809708c1 0x882604c48708b9)) (q (w 0x28fa605c0f50052 0xb4251fc23105fe 0x60c0e846ef8dde 0xcdc1da4c0d8272) (w 0xef2608c2c1181f 0x3d411049d793ae 0x14e42668bba9827 0x4e450c4bbb8a76)))) (q (q (q (w 0x305e1558a6c982b 0xb9260cc29b13e1 0x275a60dc21f043a 0x7b41dd49d786be) (w 0x123c3d7439d873a 0x29fe0c38a7e983b 0x176a60fc44b0be9 0x72a151c5e10546)) (q (w 0x4e43e14c218272 0x10245dd4c238f9e 0x1782612c46308be 0x1b7c3494c27884e) (w 0x1c9e17887268dbf 0xd22614c9790599 0x17d2615c7070df2 0xe6c53d4c2d858e))) (q (q (w 0x60c07b81d0985f 0x4ec09b89aa9863 0x12dc26685389867 0x2c0a04c3596f2) (w 0x133425b4c37800a 0x30ee12288da9873 0x1182562c3eb1589 0x30f6243884d081a)) (q (w 0x30fe2b785550909 0xfda525c0a71495 0x16fc30443f7881a 0x177422185e09883) (w 0x226433989128887 0x311633988c49887 0x1e7a623c6730f79 0x1eaa624c0810116))))))))) (q (q (q (q (q (q (q (q (w 0x312e624880d00fa 0x1802626c3e308ad 0x11cc2fd4c4f88ee 0x30ee61d88768bf7) (w 0x11cc5fccbf90ac5 0x314e09184de98a3 0x275a62ac7270f9d 0x14e262bc2f1048a)) (q (w 0x239262cc4250a9a 0x157a62dc88f0ce6 0x44c5194c5d8a8e 0x31862f785dc98bf) (w 0x1152631c123163d 0x30b41ca4c6588e6 0x1b8a633c4430bba 0x243a74c698d2e))) (q (q (w 0x20b2635c8f3001a 0x31b6449800d0012 0x31be09680a5039d 0xb7a638c183140d) (w 0x34004821f043a 0xb7c02d8b8498e7 0x3c6364b8585c2 0x31d66038b8498db)) (q (w 0xe52639c00f18e5 0x3439a4c7598ea 0x205400788150012 0x18442238a6298ef) (w 0x6040e84a638c16 0x29410f4c79824e 0xbfc16f82e30526 0x25664ac866898f7)))) (q (q (q (w 0xe4263ec0fd0a75 0x9e416f4c7f867a 0x8045c44c8184fe 0xa4455e83949907) (w 0xcd619a8c7e990b 0x31fe23a847d117d 0x1842643c203039d 0x5bc6104c898922)) (q (w 0x30860c08c209917 0x29404c809f0021 0x323e05281d0991b 0x29646064c91827a) (w 0x624648821f0966 0xe4a52cc29d0536 0x2c40e84c938646 0x230264bcc13192b))) (q (q (w 0x1741ca4acb9596 0x326e0c281cd1933 0x302e0e68c0b0725 0x302a64ec3e310e5) (w 0x17c56e4c0b9936 0x60409381c6993f 0x328614e85e0838f 0x295a5fac65117e9)) (q (w 0x298a559c00b1566 0x2f6a651c2df053a 0x25416e4bdb84a2 0xf72652c30104a2) (w 0xb8a249c4930932 0x3182653c029005e 0x6401b4ca9852a 0xf5c24f4019880a))))) (q (q (q (q (w 0x24404b8734893f 0x32b623985609957 0x17f2657c81515ed 0x1040ad4cb18b56) (w 0x32d633b881c9967 0x250265bc49b07b9 0x5fc29b494185ce 0x32ee4df82d09973)) (q (w 0x210265ec6731041 0x27422f484189fe 0x32f44044cbf891a 0x227427f87c8997b) (w 0x221427f87c69983 0x171e20985c69987 0x33163e184ff0ed9 0x331e27c84ff0fa1))) (q (q (w 0x331c3ee84fb11c5 0x231c28487ce9993 0x333666488d51997 0x333e3ed84fb11c1) (w 0x112668c05d05bd 0x33441714045882a 0xf4459889bc99a3 0x3356328881c99a7)) (q (w 0x335e140827d05c5 0x298a61ec3d11879 0x7545ba4cd98b82 0xc6618c839296eb) (w 0xe4c1ca829b1825 0x337629e853699b7 0x26543cf81f91021 0xcee14e833a932b)))) (q (q (q (w 0x337e440847310e5 0x15ba4a3c54f128d 0x41c0b14ce195e2 0x3396045887299c7) (w 0x338a673c4730ac5 0x27b21b9c51d06e6 0x1d32674c127025a 0x16143ad474d8b0a)) (q (w 0x15e62c285788eb7 0x17ca322c4d50c89 0x4fc61945f38b12 0x2ffe0198bfe827f) (w 0x62619ccc71995 0x26c655401984ce 0x32ae0978ce884cf 0x31023c7c00f0f1d))) (q (q (w 0x4b46414487890e 0x2e863268ba09883 0x2aca57ac4d115e9 0x8c466c4ab38306) (w 0xdce11d83729907 0x16ba422c3d11089 0x8e451f45af8afe 0x30660058c18947f)) (q (w 0x2a5a4e7c1f7139d 0x1ffa663c5a10c56 0x31b2665c8e503b6 0x1c0c748939126) (w 0x109c65f418f800a 0x32fe2138c2498db 0x1676019859d1801 0x336646284750f79)))))) (q (q (q (q (q (w 0x33a63ce84750fd9 0x175c03282bf054d 0x16561f18594854f 0x33ae2c385890c15) (w 0x33b646283e31209 0x33be119865904b9 0x1a3a678c16f12d9 0x1845c24cf380ca)) (q (w 0x24142d5891899eb 0x33e609781ca99ef 0x2b122dac7830b69 0x11dc45b4783814e) (w 0x2644cd4ac58f5e 0x177422185f49337 0x33f60078c1a99f7 0x24006800f0ed9))) (q (q (w 0x10ac3474cff91ee 0xa7463a4d01800a 0x341614a82de9a07 0x23ea227c44f00e9) (w 0x341e47b88f30c6a 0x1db44e2863518d5 0x341c004800d001e 0x261e4c380bc8c6b)) (q (w 0x24006800f0445 0xc5c3c74d078b0a 0x342e007821c9a13 0x34363dc84771181) (w 0x118a381c6d30e05 0x21d2556c0a9155a 0x16ac3334cc39986 0x62c63e83929a1f)))) (q (q (q (w 0x5a40b3869898fb 0x344e0bf85389a23 0x2de268acb6309c5 0xc141704d17885a) (w 0xe541d78d089a33 0x2541724d1b8732 0x347e1f184e29a3b 0x348667d82c30bb9)) (q (w 0x164a691c4a319b9 0x62c5c24d258b56 0x34a61f1880c9a4f 0x2882073c3e301cd) (w 0x19bc66a4a21884e 0x19142b2866c9a57 0x13fc08b897a8acb 0x3204683464586ca))) (q (q (w 0x19456e497b866a 0x4f46114c8180c2 0x1bac1db4c2389b2 0x3400487749a5b) (w 0x87a697c8eb001e 0x21ca698c00f0012 0x16da699c8bb048a 0x12541ee47678ece)) (q (w 0x34de04088c09a6b 0x34e633b8675112d 0x34ee09181130f9d 0x20da3afc2450ebd) (w 0x34f6006800f0012 0x34ec3e3811510e9 0x34fe00680109a77 0x1d1269ec8d91a79))))) (q (q (q (q (w 0x23a4006800f0012 0x31ae0078c6a91d3 0x11526a0c2451479 0x240a4dfc2cf137e) (w 0x18426a1c885048a 0x22c4b24d45891e 0xbbc1dd4965995a 0x352604584589a8f)) (q (w 0x48c1a64d4b87c6 0x2d9409189ea9a9b 0x199c30b85929a9f 0x354601481ca8c2f) (w 0x87a6a9c2f10775 0x22da6aac12b026a 0x22c51e4d578116 0x239433788e09ab3))) (q (q (w 0xbbc03e8a329ab7 0x1bde37b877c9abb 0x2cc23bec27f0619 0x232c3f78d5f8aae) (w 0x77c40b4d618a26 0x2ad43934d638faa 0x26468c4ab586be 0x269610189a49acb)) (q (w 0x6e26b3c25105c5 0x1f44074d6980fa 0x35b6339888c9ad7 0x2f126b7c66f11a5) (w 0x14fc38e4bc58c76 0x28a61d18a289ae3 0x35ce0e681711355 0x5cc605cc0b0395)))) (q (q (q (w 0x35de1638c749aeb 0xa3a6bcc67111ad 0x35bc46b4d7b809a 0x150c29f871e9adf) (w 0xb346bd82d08a7f 0x14162828b4e9af7 0x2fba5a7c5431ae1 0x5dc18c4d718132)) (q (w 0x35fe33888ce9afb 0x2e1a6c0c1771355 0x1a1c2fe4b8782fe 0x5bc50346878cce) (w 0x360e07984c4940f 0x29142ff86830ac1 0x361638789b50e1a 0x2ae2500c2a11401))) (q (q (w 0x2640e64d87896a 0x35b66b688d69b13 0xb822f5c43d0bd5 0x23c51c4d8b853e) (w 0x363605182e09473 0x31926c7c42717d9 0x219c4d54d91883a 0x36560b88b029b27)) (q (w 0x21626cbc4271385 0x176429d48598122 0x280a6ccc4b50c62 0x199a6cdc30305fe) (w 0x10942ef4d9d8c76 0x12342b74d9f8bda 0x15ac2aa84929b43 0x2b3c5988da38ade))))))) (q (q (q (q (q (q (w 0x231c3d687ef1b4b 0x74c0f381e303b2 0x369e0ef87cf1196 0x1f9254fc571153d) (w 0x8fc1a747e5824e 0x211623f88449b53 0x2f3e1eb854d179d 0x18426d5c64913e9)) (q (w 0x47c3464dad8812 0x36c623f8b309b5f 0x29926d9c1050285 0x19444664db58c2a) (w 0x30060158c009b6f 0x6dc363837d13d1 0xdd42e0866c93d3 0x73409389ac9b73))) (q (q (w 0x31bc6b949ad8396 0x5bc4d547e58fca 0x31bc3f289ad013e 0x146c24947e583f6) (w 0x256a4d6c56b0ada 0xff42db495b88e6 0xf721fec5930b2e 0x16de3078a430896)) (q (w 0xff2521c1191b5d 0x1dc16843fd847a 0x1214579856e9ae7 0x2bca6d7c5550aae) (w 0x36ee2b6856f0aae 0x18f26dec64911a5 0x20c34b4dbf8ef6 0x12742b64dc1810e)))) (q (q (q (w 0x34ec4074dc3840a 0x16de26885b69b8b 0x36da6e3c48b0c21 0xb3a6dbc875048a) (w 0x1846124dc9931e 0x177a6e5c5e1154a 0x1e4a6e6c2bb0586 0x17c630786110be2)) (q (w 0x280a3c9c495196d 0x29e265bc309060e 0xb9c5b54dcf8cee 0x19ac261863c96d7) (w 0x153c56044c38cce 0x374659885669583 0x15aa6e9c5c307b9 0x8344d64dd595e6))) (q (q (w 0x375e02f8dcc935b 0x37661778081059d 0x376e48586711231 0xc526eec3610771) (w 0x21b4443483d907a 0x377e33f89d290db 0x2aa26f0c29114c5 0x1dc4d14aa985de)) (q (w 0x279e4f38d4c9bc7 0x230a68dc17f1a35 0x157c2b084f908ea 0x379e33788829bcb) (w 0x1e861c987a10731 0x1af600186bd02d9 0x263c1694de981d2 0x19bc48a498f8376))))) (q (q (q (q (w 0x37b633a890c9bd7 0x28f26f7c67111b9 0x24ac0dc4df180fa 0x37d633783149be7) (w 0x12a40b686bf0e6d 0xf1427140eb81d6 0xa7401d46bf8782 0x864074883c9bef)) (q (w 0x37ee5c2803a9bf3 0xbde1ae82f70779 0x37f60918b4916c9 0xeaa6f4c04b1bd1) (w 0x28c55f43ab8e06 0x37fe03e89a28e07 0x3806338866f1211 0x2a52701c3a90fd9))) (q (q (w 0x321401d4e0587c6 0xe5460783989c0f 0xa7468e4e09853a 0x13dc2368b2e9a3b) (w 0x2a417244f787c2 0x383634e8da89c17 0x36a26ffc2ef1bfd 0x36a61cc82df0622)) (q (w 0x157a706ce0d0d8d 0x13e43dd4e0f89f2 0x1b726f2cde50abe 0x1b72674c7fd19d2) (w 0x33a42a3891919b2 0x11cc3db4ce99bca 0x1d3a6f2cc7f0f56 0x19c43da4e118cde)))) (q (q (q (w 0x385633788209c27 0x37b448b4e17903a 0x37ae6f589189bdb 0x38661af8117156d) (w 0x386e3d2835f0f35 0x123c2e083090c21 0xa4417e82e09c3b 0x388603983dc9c3f)) (q (w 0x2062672cce5100d 0x1f1a711c8210ce2 0x1f02237ca8908de 0x389626c8d3b022e) (w 0x1f7a713c29918c1 0x19bc3ed4e298cde 0x38b604581ba9c57 0x38ac3ef4e2f822a))) (q (q (w 0x38c633788509c57 0x1e3a698c00d1a61 0x31aa183c3070612 0x20453d4c6b91e6) (w 0xd843d24e3385de 0x2abc3644e358f76 0x38de33a8882955f 0x2ebe03285d7175d)) (q (w 0x244a5adc2f116b5 0x26323fcc7f90752 0x38e665689b7936e 0x24be169892f133d) (w 0x233a71dc53d0ac1 0x19bc4724e3d8cea 0x390633988869c7f 0x32ee1228cbb1899)))))) (q (q (q (q (q (w 0x2ed2721c92b1641 0x15f2722c4f906c2 0x31a41474e4781da 0x1aa635486ac98d3) (w 0x9c634682710d25 0x34a346c9d51a99 0x120e28e848300e6 0x1ab60f3868d0779)) (q (w 0x36026efc6851bbd 0x26343fc4d8182f6 0x19c445e47f98772 0x271433887749c93) (w 0x393602886bc9c97 0x243a727ce111389 0x3c69f4e518cde 0x151c3fd4d3f8012))) (q (q (w 0x395671b887e9ca7 0x222a6f6ce011bd9 0x1cc0d64c45988a 0x154408481ac9c03) (w 0x396608381589caf 0x226a3d3cc470f4d 0xdc45b04c478cde 0x29ae535834e96c3)) (q (w 0x1e7272dc06f01a5 0x1cd272ec1f103f2 0x278c0734e5f8252 0x9142ca4e619436) (w 0x244c33889068b2b 0xd8427c866a9cc7 0x10ee0f8843a9ccb 0x280a733c85f0359)))) (q (q (q (w 0xd844614e69875a 0xd8467f4e6b90e6 0x13e45da4e6d971a 0x39be1ab8e38976b) (w 0x13725a1c1711685 0x1dbc4f18e61097a 0x11cc2d5804f0c02 0x1bfa027c3e309f2)) (q (w 0xc441a74d159a2a 0x39ce1508b409ce3 0x234a73ac2bb1a61 0x343c44e4e3d9c7a) (w 0x242a687c8951132 0x202273bc89d0cf2 0x225a40cc8190cf2 0x19c444f48978ce6))) (q (q (w 0x19e443f4e798cf2 0x76c59d4e7b90de 0x224c339885083b7 0x2cee33989169127) (w 0x311c44f4e7d8cee 0x47c6344c479cfa 0x8aa634c05501c6 0x7dc3e04e7f885a)) (q (w 0xf8c47f4e8183ce 0x1f3428488c29d07 0x1b3435a8a369d0b 0x34fe3d88d3e946f) (w 0x3a1e3ef8e2f1041 0x235a744c5470ff9 0x2462745c7df09f6 0x3a1c4624e899d12))))) (q (q (q (q (w 0x11cc49c4e8791ae 0x156c2af85611d0a 0x225e73c88969273 0x14e429d862f0ead) (w 0x39e444b890c9d1b 0x3a3e2e082849cf3 0x3a4646084750f71 0x3a4e44e86731231)) (q (w 0x2312728ce511225 0x3a5e4608e958cde 0x31aa74cc39b035d 0x11cc7284e9b9c62) (w 0xa842f04e979d2e 0x340048d0a9d3b 0x3a7e3b786009a17 0x345a3e2c2f30f89))) (q (q (w 0x3a866f68bb71872 0xb3a751c21f0bc1 0x19bc46b49a19342 0x10943ab8a2c9d4b) (w 0x38c35e4ea787ae 0x1f144894ea980a2 0x1f164898cf70f7a 0x234755c1870399)) (q (w 0x3abe09d8b889d5b 0x1ee2758c18312d9 0xb242274d379a6e 0x113e0988c228593) (w 0x3892611c3ad1af9 0x7f46ca4d7d868e 0x24861ec89209b2b 0x3a8249ec0f51279)))) (q (q (q (w 0x15fc2da4e258016 0x17ae2c085ea8b6b 0x37fa6d2c2071b49 0x78c6ae4dff83c6) (w 0x17c611c85f09abb 0x334a0eec1dd146d 0x38946234a3787aa 0x16de67585b699a7)) (q (w 0x30d2712c7171d4d 0xf4c24f4ea180be 0x4ec09b821e893f 0x22ec56589609d4f) (w 0xf5c2174961917e 0x10be52b84b7099a 0x3a9c565c2210731 0x72c4b680291d42))) (q (q (w 0x34c2759c189039a 0x2c75042bf857e 0x34a669488169d43 0x3ad644a83e31115) (w 0x313275bce130f79 0x4ec54c4eb99376 0xcdc67783549533 0x20840ea87fe99df)) (q (w 0x15ac28d8bbe83ab 0x3aee23b8c4c977f 0x11a75ec6bf1145 0x33ea023c56f0832) (w 0x13fc3eb4419858e 0x93c5074ebf919e 0x3b0e18e82209d83 0x223644684f9111d)))))))) (q (q (q (q (q (q (q (w 0x58a762cbed0e9d 0x235a022c56f008a 0x244a763c8e509f2 0x19bc48c4ec98cde) (w 0x33fc27c8d3c9d97 0x32d44044d3d9406 0x234427c88de9013 0x19dc44e4cb59222)) (q (w 0x11cc5974ecd922a 0x3b46446889c9d9f 0x327a769c2911a61 0x327e64082e1170a) (w 0x33ea6c5c08f1b15 0xdb458c4ed5843e 0x1d143a987c31daf 0x384276dccd31db3))) (q (q (w 0x3b6c01d4e1199a6 0x3a0276dc55b199a 0x3b6c759c1d31d66 0x240402788d29db7) (w 0x19bc42388af1182 0xa942e48bc91ca2 0x62c1cc8393057a 0x2c54b87c515b2)) (q (w 0x8cc56f404f8076 0xd540fe825d0726 0xc7409b818112da 0x19bc4b2881c84bb) (w 0x1b344a48e8712c2 0x14f42af87510e92 0x394408680f71572 0x1f1654b8ded1792)))) (q (q (q (w 0x258256fc2f10599 0x25864a489b519ce 0x8fc56f86e90dda 0xe6414387c506aa) (w 0x37b4728818b1792 0xc7454b804f04ba 0x156c6668edb0076 0x3a040c0896c809f)) (q (w 0x13e76d804f03a6 0x3a5c75989b70ac5 0xec7288ded1792 0x3334623804f06ae) (w 0x3232027ca970ab6 0xa74633425d83f2 0x334c70889c48f8b 0xe6414e8dec936f))) (q (q (w 0x13c4db831d0316 0x7f44b6404f988e 0x196c32a804e936f 0x32361008a08809f) (w 0xeec38589610e1d 0x62c5e483930736 0x334c727831d1bda 0xec178865b152e)) (q (w 0x3a5e32d8cd292c3 0x3a5c7278a091c2d 0x13c4b081d303ce 0x2a74633404f9ca2) (w 0x258654b829b1bda 0x393c6f6818b0f89 0x13e0278a9712c2 0x196c53c866f1d8d))))) (q (q (q (q (w 0x13c27c855b068e 0x1a0433f8a0a809f 0x13e32a804e8f8b 0x2fb24b0c099167d) (w 0x311a505c4270eae 0x29c2027c655009e 0xa1c6174a718736 0x30be1cc8393167f)) (q (w 0xe541c9831d043d 0x397e0978e5e9d2f 0x3ace0c081730ea9 0x1cea614cc290775) (w 0x14ec29c84a30a7a 0x103e20786008e77 0xa8a76dc09110c5 0x397c0e54edd884e))) (q (q (w 0x1efa72fc7c30e6a 0x2d0276fc171025e 0x81c0d54b41853e 0x3b8e18e83989dc3) (w 0x87c1cc4ee5853a 0x79c3f04ee78442 0x79c4064ee983e2 0x3bb60f388169dd7)) (q (w 0x1cd272fc1f71cbd 0x3ba40bb8eef83ce 0x267604f899c9de3 0x242a779c40907e9) (w 0x245461a8675085a 0x3bd6749800b0caa 0x149277bc4270d1d 0x32b426986991752)))) (q (q (q (w 0x3bdc461808507c6 0x1c1c3878a1b136a 0x17241dd8077048e 0xa941788c2f1852) (w 0x240c458884b10d6 0xa1c3b680dd11aa 0x195448a42478732 0x91c772890b0cea)) (q (w 0xc741cd8399057a 0x244477a876d1d2e 0x28742694247809e 0x107421388c3195a) (w 0x12d429b853b0a7a 0x1db41238e771d9a 0x240c48888d51dea 0x1db2123c65b009e))) (q (q (w 0x1db2292c181030a 0x13c0c5886b831a 0x19547664247848e 0x1db2123c04f048e) (w 0x1eec40f8cf11b2a 0x7c40fc81e70ffa 0x13e027824703a6 0x3462123c3e31181)) (q (w 0x29a46774a1d811e 0x3b9414e8aca9753 0x91e12389009597 0x93e181824f05bd) (w 0xd5251fc5ef147d 0xf745d28b5304fe 0xaf42eb8e9b046a 0x3dc25783991752)))))) (q (q (q (q (q (w 0x2edc74b8ee7063a 0x1c5c62385370a72 0x1f6a5a9ca971bda 0x4a4743866f139e) (w 0x69c1da4ba59d4e 0xe6415e80ff1752 0x1b345d240ff863a 0x4a4666855f0ea2)) (q (w 0xe6c18e839901fe 0x3a5c32d8ee7084e 0x311c6f68d170a76 0x13c5a9853d0076) (w 0x19bc12340ff8ab6 0x13741ef8c0919da 0x196c6b784f912ae 0x176c2ac858917a6))) (q (q (w 0x3fc251852d099a 0x1c5c2ad8b530a7a 0x3fe54b804f1bda 0x37b407f8b411595) (w 0x106a07fca97188e 0x1172021c5c30086 0x19cc75a41a78902 0x195407f424799da)) (q (w 0x2a740c58e4e81ff 0x311c6f68a9701fe 0x255e2138ea281ff 0x1a3a4a0c9410ea1) (w 0x3fa5a9c06300b6 0x7dc3cd40ff8caa 0x4bc5818ba583f2 0x25b40e58e5f03a6)))) (q (q (q (w 0x3aca581c1d3036a 0x3b7a677c18503e2 0x16c0e781f103ee 0x5ec7784e4f83a6) (w 0x123c76d4e5f9dd2 0x5d40f887549cef 0x74c7588b031c9e 0x1d540f38e168eab)) (q (w 0x205207fc65501fe 0x10469a475583ce 0x23c02c8e5701ae 0x1661828a1d00de) (w 0x2bca42cc48f10b1 0xcf41aa44218842 0x2c0e0ef87cc943b 0xb8c172827f1da5))) (q (q (w 0x393e0558c1a9a6b 0x1dbc3c08687076d 0x1a1e3b189290e22 0x30d6005818d1869) (w 0x254272bc1870db1 0x18223c2c7850b0e 0xe62304c5870b12 0x10341fa435386a6)) (q (w 0x10a459e853892a3 0x263417886ea9d0f 0x218e05088628dd7 0x30d274dc4b31571) (w 0xbec5ce4c358852 0x108e2118af09d67 0x272457785ed15e1 0x108e566850f0846))))) (q (q (q (q (w 0x302a6becd7d1b89 0x7b43cd4dc58312 0x2e2609e8b889d6b 0x3b360f481f30f39) (w 0x3b5275aceb50f7d 0x30dc0e84ed3845a 0x3b4e1118ed29dab 0x1d4a76fc2030ad5)) (q (w 0x2fa2773c181030a 0xddc3364ef18536 0x8ec11a858b0b0e 0x161e0c28b0a86ef) (w 0x42a336caa50399 0x3bd60ad8161067e 0x25c2223c4470bb5 0x1a60cc806900d6))) (q (q (w 0x1e72035cecd1d69 0x1ef20ccc1e303b2 0x3bac45b497180fe 0x23760f388dc9d6b) (w 0x3b3645b81f90f55 0x1eba775c1df0f7d 0x2e965d287d103e6 0x188a77bc1f7106d)) (q (w 0x3baa77cc4751382 0x2040084eeb83b2 0x1264106856e9df7 0x20340f187aa9dfb) (w 0x1fc40ec88109dff 0xc141714ee99dd2 0x3c0e4ed81b69e03 0x3c1640684731035)))) (q (q (q (w 0x205a1dbc2f1076d 0x11bc1de4f078e7e 0x1f040f487e09e13 0x380c4624eeb9dd6) (w 0x3c2e0ec87fe9c07 0x254c23b82f31d3d 0x3c361228a169d3f 0x3c3e3d982450f49)) (q (w 0xe4c18d82910f1d 0x26643f14f11872a 0x294e0b98a529e27 0x3c561cd8287072d) (w 0x1f0a78bc46f1a59 0x2ecc3934f199b2a 0x22fc43987cd03ee 0x44c7164bb3916e))) (q (q (w 0x3c7614d821e9e37 0xee4173839b18e9 0x3c860f188169e3f 0x1a9649783110d49) (w 0x3c8e47f82451101 0x15ba4edc9db1c59 0x32c2792c499040a 0x44c4ed45cb8b96)) (q (w 0x1f840f6879e9e4f 0x3c7e78f83bc9e53 0x3cae47181e7103d 0x3cb643b81e7100d) (w 0x31aa794c1991e51 0xb8401d4f2f84fe 0x34ec6be88069e63 0x2f2c30484209afb))))))) (q (q (q (q (q (q (w 0x289a210c5110916 0x277c27145118116 0xf9e1f387409797 0x3562799c02b04bd) (w 0x2bdc2b34f35848a 0xb7c60082e09e6f 0x21d46a088cc9803 0x35ac3d64f39901e)) (q (w 0x3cee03f81ba9ad7 0x18042ff82b70b69 0x3cf603781ac856f 0x3cfe03f82fb1345) (w 0x3d0628185070e3d 0x5ae0b58df30739 0x15ba1cec09108c1 0x10f42ff4f438b6e))) (q (q (w 0x11e43a3876f0ac2 0x3d1623e80bc88f3 0x3d1e18780cf0399 0x6ea15dc2bb1e5d) (w 0x3cbe03e8dc99b92 0x12415a801704e1 0x2ec05e81b901c6 0x9c6196807d0376)) (q (w 0x1440108265182d 0x6e416882cf01c6 0xcb436686a30376 0x84028869884cb) (w 0x6e416882cf01c6 0x22c36189531c5a 0xcb65b68a4c856b 0x305e0b981fd0395)))) (q (q (q (w 0x245a2dac2730b69 0x9941dd46898d12 0x6da132c711077a 0x37e087814901be) (w 0x31040e5816f0e9d 0x1fec0fc87b91686 0x74c0fb87db03e2 0x1d3a087c1e7103a)) (q (w 0x34a5a1c093011a 0x5d40e44f498f26 0x5340848f489e97 0x4b46ca874e9e93) (w 0x1fec3dc810f024e 0x7c40fc881d0fb6 0x1d3a087c1e703ee 0x6ca7a6c12d024e))) (q (q (w 0x32e462340cd819a 0x3d4604f8be49e9f 0x1fea42ac18510a9 0x23840f68f538a9e) (w 0x3ab47aac7b9021e 0x28643a74f5783a6 0x31047ab8a199e9a 0x396a7a6c1d31eaa)) (q (w 0x7647a94e5b8122 0x43c4708f4d103a 0x3d565de8dec9e9b 0x36a67ac00b19e9) (w 0x55603981ad02aa 0x43c47088f31359 0x112448e4f579e9a 0x7b43fd81e3103a))))) (q (q (q (q (w 0x23cc5988f570f72 0x23847a681d30ad6 0x23840e9856d021e 0x1fec0ba8f4d021e) (w 0x1ee40f181ed103a 0x3c945304f4d9eae 0x7a47a94f578ad6 0x43c4708f4d0fb6)) (q (w 0x1bc0b881ac9ea7 0x124c2658f4e9eb3 0x1fec7ab8f530ada 0x7cc0f4881d0f72) (w 0x23847a687db03be 0x43e47981d3021e 0x2afa7a6c11314f1 0x3d6e01d8f53853a))) (q (q (w 0x26825b6c47316d9 0x24242ef82871732 0x178c20e810f0b9a 0x174c1c386d69213) (w 0x1b3415a82cf0372 0x17fc3bc876f0d46 0x43c42388af1212 0x1bdc18a438788aa)) (q (w 0xea46a945d38c7a 0x19ee33d8a048c7b 0x2c4a36bc5090abd 0x249a37bc4110816) (w 0xb9c6f1490985e6 0x2e6612b8988924f 0x8826f1c9e309bd 0xe627aece0b0146)))) (q (q (q (w 0x295a7afc31d01e6 0x375c1724f6181ee 0xa6c1a88d0905be 0x375e2568a8c86a3) (w 0xa6c6428abf0019 0x3d964c084549ec7 0x3d9e2ee85ef18cd 0xb1616082c501b5)) (q (w 0x36006800919f9 0xa9457e800519e5 0xf741258b4a99e7 0xc3a125c4870902) (w 0x1d6c5fa44878466 0x124c2b64b4b8c62 0x77c7174bf5840a 0x38be4c4803a99fb))) (q (q (w 0x1152085c10b02b5 0x107422c4b97972e 0x5840178db29ed3 0xfc326828502c6) (w 0x1704327830906ea 0x44c0ef89d69b67 0x3db601689889ed7 0x137a7b7c2f1117d)) (q (w 0x17fa7b8c4ff022a 0x22c0de4f7385f6 0x3dd62f18a12837b 0x36aa7bbc8cb15ed) (w 0x3de66b78dab8caa 0x15843a887111642 0x1a7c3f788d703e2 0x3dee1e9853d1196)))))) (q (q (q (q (q (w 0x3df64078d6b0371 0x74c6d38d75101d 0x26ac6c083189eff 0x12747a18dc28633) (w 0x77c7c0c8c7101e 0x26aa7c1c1d303ee 0x3e166208d95191a 0x3e146d3cda7101d)) (q (w 0x3e0e7c187cf1ada 0x1fbc0f881d91f01 0x26aa7c0c1d31f06 0x203c5888c410b0e) (w 0x35b40f881d9118e 0x32dc1d68f7e8b0f 0x203a7bfcd6d1f02 0x7dc0f387cf1f0a))) (q (q (w 0x161c3e74f81918e 0x3dfc3f7858783d2 0x9143378a669eff 0x216c1cd8f1711ae) (w 0xbc44d5893d10ea 0x1dc049813f15e6 0x305c5678f5710b6 0x35c46d28bef1616)) (q (w 0x3dfc46881d31196 0x4fe2c387ef1ada 0x369a533c5571c01 0x1fbc6b6817f027e) (w 0x161c3f78f810b0e 0x7e4463413f9ada 0x35b22c3c13f0f5a 0x4b40e58d7182e6)))) (q (q (q (w 0x78c4074da783a6 0x369e09f87ad1b4e 0x1eb46d381ed0fdd 0x7cc3e74da7827e) (w 0x369e09f87ad1b4e 0x380651b8a61177d 0x5466b08151150d 0x544543c54f0ad5)) (q (w 0x360450481cb1356 0x78c3e787ef101e 0x369c6b681f303da 0x74c09f87ad0b0e) (w 0x5460fd8a86827f 0x35b40b981fb1239 0x2cc46b0856d0892 0x7ec0c888cb02a2))) (q (q (w 0xeec1cd839482a3 0x2e2a224c2ef0e22 0x11243a845878a7a 0x11d42c3813f0ac2) (w 0x28402e805f116a 0x7343d6812d1356 0x35b45048f850396 0x231c3f2885b03f6)) (q (w 0x26ca0a8cd7102a2 0x35b201ec03d0266 0x32dc06d444982fe 0x25140dc458791a2) (w 0x24761d78e688fcb 0x399a4a2c8cb1b49 0x1bc46fa40c38186 0xca415883ab0d26))))) (q (q (q (q (w 0x1b0c06e87070772 0x6ec58f8a330286 0x56c1ab810d0052 0x4fc41988c902c6) (w 0x9840c8837b10ea 0x26ce03b880f1ada 0x234471c853d1a25 0x36c45a885b0f26)) (q (w 0x23c02f835704fe 0x8ac0b0806f0122 0x35b409f88cb0286 0xfc4d981050212) (w 0x35861038945118e 0x36c6b8c41b1c41 0x6e408c8e4c9b4f 0x254c16786c31c5a))) (q (q (w 0x1e4c46882f1132e 0xa0c46a8da708ca 0x22d40b0837504fe 0x25c014802d10b6) (w 0x4246b08013012a 0x232c45188331366 0x6441bd8875027e 0xfc4a288c7040e)) (q (w 0x26ce03b880f1ada 0x1c1c26382b50e3d 0x23544fa83bd0cd2 0x234465b81550a3a) (w 0x11b423984670a7a 0x1e2c2b1855f08ca 0x20cc46482650ea2 0x81c09f88cb1146)))) (q (q (q (w 0x11241198945118e 0x424293415589e2 0xa0e141841702b2 0xa140ab80c30c21) (w 0xad601f82070506 0x234415a83751d1d 0x22d40aa82e705e2 0x25c014802b10b6)) (q (w 0xfc4a288cb012a 0x36a15ac0770892 0x1e4a20bc073092a 0x125610380c30212) (w 0xa0c335810d12a9 0x27d424a86110b52 0x232c20b851d11aa 0xfc4a28207027e))) (q (q (w 0x26cc27880770892 0x17e42b14283901e 0x1c1c3a3866b077a 0x125636386c31292) (w 0x1944602829d1c79 0xbc43e288d68bf3 0x16ac46685f910b6 0x17e609f86690cd6)) (q (w 0x157c1cd853d035d 0x1e2438889b50772 0x23544fa85f90f16 0x1cc115851d020a) (w 0x81c09f88cb00ae 0x11246b68945118e 0x203c4d982b509e2 0x216a02bc28311a2)))))))))) (q (q (q (q (q (q (w 0x8ac388808f1aa6 0x6c408287510736 0x119442f80c312be 0xa0c468805701b6) (w 0x231c103813f1196 0x13c4224803f128a 0x15e40789b3056a 0x14f411581050359)) (q (w 0x1d4445a855f1cb6 0x32442d826502aa 0x15c17383010182 0x1dc4d984f1056a) (w 0x4fc45188331192 0xfc4a288c7040e 0x235a02bc80f0892 0x1c2c4a486690cfe))) (q (q (w 0x147446a89f5077a 0x157c23280d300e6 0x81c09f88cb0ac6 0x15c01f8945118e) (w 0x120c45a40c185ce 0x9944c6808b13ea 0x232406087510e22 0x4fc46588a31066)) (q (w 0x15c407803f040e 0x306180885b05ce 0xe6c4fa86491925 0x35b409f8d53131a) (w 0x11946b880d28193 0x32438789b50ac6 0x42408281430062 0x216c060816302c2)))) (q (q (q (w 0x232c180827f0502 0x25144638207027e 0x15c224803f0466 0x58c08280c88183) (w 0x55609f898d06ae 0x94401a814f0509 0xf7411584130812 0x37e2141c109020a)) (q (w 0x12c00e83330c36 0x6ec4ae834b069a 0x4341dc88d5166a 0x58c0ad835706ea) (w 0x228c0aa803b0506 0xdec43a813f1196 0x1c0436687110466 0x35b4232895f0ea2))) (q (q (w 0x42474c83b882ab 0x104428e83dd13ea 0x1d44388815510be 0x1194037807312be) (w 0x232c06080d901a2 0x25144638207027e 0x15c4078449007e 0x6bc4fa8a848183)) (q (w 0x4fc465885f0a3a 0x38b469a803a82ab 0x58c0ad8279021a 0x1d4438886cd02aa) (w 0x123c4af8109116a 0x105c06c84650f26 0x232c06088d1196e 0x25144638207027e))))) (q (q (q (q (w 0x11246b6803f0466 0x2ec2060c057101e 0xd3400e804b0652 0x1b3438081bb0696) (w 0x14f42b08b710ea2 0xee41cd82b1035e 0x746f44155877a 0x6ec0db834b069a)) (q (w 0x55438386c30df2 0x9fc08680d908ca 0x23240b1815b06ae 0x21d409f88a31066) (w 0x231c103819106f6 0x35b401f8261128a 0x13c402b880f0892 0x102401a41558182))) (q (q (w 0x1bc039822b07ba 0x53c13f827901a2 0x414084803f040e 0xa140398b008507) (w 0x1b0c716428581a2 0x260c06488b50e0e 0xbc142830110b6 0xa0c0b0810d0286)) (q (w 0x4fc465879311a2 0x112401f8233040e 0x3042788057101e 0x3260aa81050212) (w 0x8ac1ee80310835 0xa04037807302c2 0x32406c80d304fe 0x13c40aa8109020a)))) (q (q (q (w 0x81c46580570182 0x38f201fc151007e 0x35b448e88cb1e22 0x35b401f891d17be) (w 0x39bc0b040578892 0x260c42f88d1116a 0x10406980c18f26 0xa5c033844107ba)) (q (w 0x41429e89ab0286 0x1c40d581b10212 0x3e14463813f1196 0x216c6b6803f123a) (w 0x81c4a280570892 0x157c4a080d88193 0x55629e84f110be 0x41c0d5806f0631))) (q (q (w 0x247410384491406 0x3260648d6d007e 0x6ac0388a691405 0xfc48e82070892) (w 0x27d40aa42839ada 0x280c1b9828319c6 0x6bc0d5844d00e2 0x2474463813f1196)) (q (w 0x25142248d6d007e 0xa0e0648039040e 0x260c46889651169 0x6c40698f490a7a) (w 0x4240838a0300e2 0x4fc465810d0506 0x24747c2880f118e 0x112442d8d6d007e)))))) (q (q (q (w 0xe4103894500ae 0x14f406042838192 0x280c03881b101a6 0x4fc4658109020e) (w 0xd5c0aa40c1840e 0x3040d7815902b6 0x232c06480390506 0xfc48e88c7027e)) (q (w 0x15c224885b1ada 0xc5202bc207128a 0x98c34986f11d4a 0xee41a5834d0562) (w 0xc941b989f5077a 0x113403880bf1406 0x1a7438381af0356 0x1b1c36180dd020a))) (q (q (w 0xa40dd8d810286 0x4fc41988c9021a 0x203c103837b10ea 0x35b401f891d1f0a) (w 0xeaa060c05700ee 0x19ac158826f0d02 0x1c444a483bd0772 0x157c4ac87510e92)) (q (w 0xdcc278835711aa 0x280c0ad8159064a 0x14f42268071017e 0x20cc46481af0356) (w 0x81c0c8837b027e 0xfc48e8945118e 0x30606080571ada 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,657604719695413264),(12,1188999232510689289),(19,569517707961641409315949715604),(29,1425454),(30,6752269527285920596103),(31,64684246725420150080806998),(33,4888595568657767060404891605606545),(34,4564077006535383658608659358941318),(35,557135888315051691075982991500),(39,9150666050926625734753),(43,64684246671374754992210006),(44,4888625268034374978970069171839115),(52,212523165492193875645485026686786584676457498682802193),(53,85772108693537),(68,8892357587952868188320),(96,529893348731906500894261387350),(97,4624926718781908451817054773846159),(102,544756790596415182150296567953),(111,708186330525489717430808944659),(115,465561775529117575319551556915063255744546),(117,34457485285851971472023562),(119,116560246309013),(127,9150620989088540336225),(133,4381525415372983356216728001593480),(135,16241279009),(159,14362001441),(168,963857741969039446),(181,17833426870879088896253966),(188,133605428011155),(199,837756402579759239),(203,212523165492200682788326650029407069528578917757329434),(204,85771570913311),(211,8892357580805170086086),(222,10551893420373029634070),(227,6899802946929194852494),(234,711654511353274393),(237,10551974491763392094230),(238,1072082975572320985181528924174),(245,16926990841650492131713038),(270,91819019944070),(271,94018043199622),(272,98416089710726),(273,124804368777350),(276,14905419600110310195234),(277,92918531571846),(278,95117554827398),(279,99515601338502),(286,194621209395299),(291,1035941176475836487),(293,616566986052672832369568940239),(294,10847144907794660253702),(295,1085468127255675049),(302,6457076578413041164321),(303,1035927981128999046),(306,8782530966338077492384473463119886),(307,932325396946477086),(308,36574286156395326617550880),(312,26127374804763130214761429541334613198299161944081),(327,10994736881380184383498),(337,8670987639222433071242),(338,1053937981860438154),(339,130305752514731),(345,6715331001493094449206),(347,500915584819723041118006952914951292125218),(349,8929057396574412693618),(351,1067478468093370536),(354,7674696810111240904840),(356,130302598029450),(379,1441182120080048145),(387,8892357563211104788625),(394,11289920815357093109778),(401,1089971177462849682),(406,29319698112930490037305361),(407,100066229706806),(410,102816753819818),(413,1103511113872875695),(424,4766930814040091064588401508540555),(425,842273747041992855),(441,75263159357832243644145800),(443,1121522215793639576),(451,3724553878042078718229620873445212446706098190),(462,936862535235281035),(475,1441214007192518703),(479,1950162546258739232),(487,14794739153262386675778),(498,12027664488512367419398),(499,1544765462204956694),(507,1049465171377447046),(510,59822521789457141373682874577469112358),(519,34155991763778153507848224),(523,72845344589573134576918664),(524,8855504637700055998634),(527,1486246156249423882),(528,9187564042676491460815),(529,5030634339837354449519372133859535),(535,73148646126795141430788234),(541,563003285641297949),(545,129207784546474),(547,1058470171273437386),(548,117658281533526),(551,968361341193633816),(564,14765211723),(567,136351656902713),(572,15200626076826045120544),(573,13577312604388663763017),(576,1085492868750647503),(578,1026944424327389391),(579,1080963428250910864),(584,1085492869623087313),(585,1026944424327389329),(586,86744892178375571109511200),(591,1008923428546789520),(596,1522279351851835410),(609,931043344219167655751412285492),(610,1058448728716075162),(617,100949475365906288218857546),(619,73752592536779443454320793),(627,1058471271187734682),(630,896316391606640786),(635,3579060206902842753046),(642,12987052816778052313120),(646,1026940026482163865),(648,217903743965704388027491803161),(650,3481903),(654,1121521666105114777),(658,9150427321111833264248),(661,9150598488137598763160),(663,1089975025887764626),(671,123315045737123898500644930),(676,307039356319737415769300418588),(690,616567288136508743590943850657),(697,136355885326525),(698,1094503917571096746),(699,15705358563),(700,1859799),(702,4316799350066922192914),(705,3579064710499651502097),(707,4340950692645365682779890639568982),(714,108202698242195238399959087),(717,8892380109248801398926),(718,128106460790951),(721,133056142303399),(726,87971601817742),(727,2454431560583041301546289728946210),(728,13208413748962376736809),(729,2271889873848535144671761798807592),(730,297137347494716231541116469282),(731,1085489020795486384),(732,4464634531777024884761),(738,1117020816129196200),(739,1117024664621293736),(741,111225640025577310462435376),(745,307044495029234019142147137554),(756,1540347081171591238),(757,307042076882487431396084695084),(760,9187564032779745624237),(761,130307833176236),(762,131957301805228),(765,34156139369260888915304480),(772,16175112400),(779,931039112868091513011654033446),(782,93696068076206599713513494),(785,10551893412126692425745),(794,9150675030637351862389),(798,11806479219253095694365),(800,1855536378965262368),(801,136355885498548),(802,4464580488031405129753),(803,136355885252797),(822,8670987616130876784779),(829,2515301073221988146218706173182010),(835,108505704541429080116363312),(836,1089933789302071357),(838,11843201539279130247199),(839,8486466158039661658246),(840,14499438098204019736582),(841,14315123789751604543522),(842,2312442300355490579888528234397714),(843,14942159955973048975366),(844,15089733908562725388294),(845,15089887040847405711394),(846,3449143),(847,125359158263965),(848,1932097572630560800),(849,3547439),(850,412453301866889118076855437401900301148174),(852,2203913),(853,3350793),(854,29319661111355401872654367),(855,3350797),(856,3481873),(857,3514641),(858,3547409),(859,3514649),(860,3547417),(861,3186971),(862,163425615864559321056148537350),(863,188022327369750),(864,3416349),(865,3383583),(869,3514655),(870,3547423),(871,14499591230488700059682),(872,14647165183078376472610),(873,14794739135668052885538),(874,132506990485703),(875,12987052816778924392473),(876,120960171851915),(878,12987052816778589241376),(879,11031603344631304355874),(882,3350827),(883,10551974489564368805902),(885,4169216388078565064718),(887,34155991687194967395319822),(891,129207180583113),(892,3383607),(893,170978085109792),(896,3547447),(897,932341341543014539),(898,80273610948675),(904,3547457),(905,3187043),(906,1094500067938238664),(907,132506923581645),(908,3285347),(909,2908499),(910,14942313105852063088706),(911,15052993570294320398402),(915,11806425144171730042905),(917,94018647244934),(918,3514703),(920,3187027),(922,711649014735487006),(924,129207717478605),(925,61056435924611024069853206),(927,13208413754460270772294),(929,55497418957532510145617503549334413330),(930,1035908187906162790),(934,2040035),(935,1089951383434608754),(937,1080944184179867760),(938,125904685375521),(939,1080993118353596618),(941,1859767),(942,2941263),(943,31435871654542306642878486),(946,2271889873848535090615370251567138),(947,2434166482744992868098160277864488),(950,1116972981198831736),(952,113808983597127),(953,8486322025257252348046),(954,1053922586415644778),(958,1080965627274182828),(959,1085496717980852429),(961,1085481323139948679),(962,74962293200719307437859016),(963,1616858794464968760),(966,23879015370781403396653070),(967,1026919683100868776),(968,1441184320109936669),(969,1085492868750647441),(970,3416445),(971,175933739204640),(972,7896026202252887867535),(976,842272098311438490),(977,1067478470241165512),(979,12483428368),(993,684627416971264024),(1009,8633918497494601515146),(1010,2066251526631850197006),(1020,11806997156850347401248),(1025,1053958323832209555),(1026,1441220603456782365),(1028,133053390503966),(1036,128655343992862),(1041,8855495625551522644155),(1042,238048294338592),(1044,450658537199416747288189943862),(1046,837749804301860922),(1047,4169450593402606714912),(1048,927821796849270862),(1050,64684431147823790921138262),(1051,1008886590141939808),(1053,125903880405126),(1054,2312358120432819174024336059219974),(1056,4464634531228745654297),(1058,1035951623716331725),(1060,73146911988722182323912850),(1062,1085496168627699916),(1064,98967590600828),(1066,1058448728715944075),(1068,132505043869835),(1071,125359158403281),(1072,129206576603278),(1073,1058460275534192779),(1074,102266796220470),(1075,133604220297363),(1077,9150427318912206028920),(1078,15704965174),(1094,8265105217604838694970),(1097,102266662387880),(1099,15704998013),(1134,1053965465220816927),(1140,1035926881885814886),(1156,11142342353119804121105),(1165,13429788191944845393964),(1166,7896057746692873887830),(1167,12322934001327489499206),(1168,8892389116998885998797),(1169,113813011112078),(1170,111227595520068409375907920),(1171,6530791449827391823894),(1172,3383655),(1173,2629919),(1174,1445673074652561430),(1175,36572035410396463296200718),(1176,9150621011627119288416),(1177,9150621011629736509529),(1178,69518842983037269615321177),(1179,2810177),(1180,871584749913088801011032358944),(1181,6420237140058287759494),(1182,103366643605651),(1183,1058459725644046478),(1185,2941215),(1186,8301998689811487137878),(1187,1026944420837302426),(1188,3449209),(1189,1445722007819452472),(1190,1445722008624889912),(1191,53199119357155448965939336),(1192,1049465170840576134),(1193,3383599),(1195,8670987641968527491206),(1196,36574286124867380446691360),(1197,299615645461932311582263738393),(1198,36574286124865180886564896),(1199,1585320401054597151),(1200,788217356233130129),(1201,2892063),(1203,846779546229530781),(1204,1896081971361808440),(1205,36573843430029008950460454),(1206,824246703410593939),(1207,788217906391629963),(1208,648586521364127759),(1209,102816283967647),(1210,4464634531776756580384),(1211,3481959),(1212,2629935),(1213,8375664084311025746090),(1214,129207381934287),(1215,1026940026280878283),(1216,3023183),(1217,1026937277300465809),(1218,1058469621786099919),(1219,111526358554691710335696904),(1220,1058448728514674830),(1221,11142297321521979711530),(1222,1441214006924009504),(1223,14206428078128464511811598),(1224,1089995918286594247),(1225,932333094467477639),(1226,123155906691105),(1227,124523824041332732282142752),(1228,1094477525801844870),(1229,1013406134097330321),(1230,7932924206644854997131),(1231,1396182408629731366),(1232,14508844018487257410519054),(1233,2213825479221526577166),(1234,1013424278857834649),(1235,1085491219751624864),(1236,932341340871843994),(1237,963850593868234838),(1238,1026944424863801489),(1239,55011991501149145550733358),(1240,55011991514685236757053486),(1242,3514721),(1243,6752224489640446550161),(1244,1445708812874547232),(1245,3481935),(1246,1085491219751575712),(1247,24181431311148993462222862),(1248,1292586425543950368),(1249,114363102478471),(1250,80273610948732),(1251,1026944424931369167),(1252,1040449725382910154),(1253,932356186829086879),(1254,7822338331537795268742),(1255,544988887400284185),(1256,36574286156372784414244886),(1257,4464634531777025081376),(1258,2629943),(1259,2029358041783033077782),(1260,26599578080273431238426646),(1261,195611453197918226425913270294),(1262,3449175),(1263,2810143),(1264,26599578080260235488083990),(1265,3383639),(1266,3088727),(1267,10588822942266880737311),(1268,151046518514938761147261861910),(1269,1292563332980850710),(1270,819735405792378934),(1271,2810191),(1272,8929066404872709161106),(1273,1117010361103884343),(1274,1117010367546572857),(1275,9150593984536427307062),(1276,2892119),(1277,1117015865104793657),(1278,932333094467485835),(1279,932341891634380959),(1280,129205234262155),(1281,963869287847886934),(1282,14315123807345938333762),(1283,720663362091032723),(1284,842261101920067731),(1285,1080993118353481875),(1286,102815008735374),(1287,1058448728581857446),(1288,842269348257251467),(1289,1062978718233223343),(1290,932341340804694166),(1291,2213825487468333629454),(1292,73145915760945114779795570),(1293,3383631),(1294,6973693518111768363158),(1295,2744607),(1296,8671005660219488985288),(1297,9187528005075795230806),(1298,62871780463815627174445190),(1299,26599578080260235488075790),(1300,15089999657227509891106),(1301,10469482555),(1302,1089992070465749194),(1303,128653330300989),(1304,13208413754460270542886),(1305,2066251526631850164238),(1306,1441220608355901472),(1307,1085491218744606873),(1308,842269899086766219),(1309,932347939015483531),(1310,14508844000472858901004302),(1311,9150670557278186627245),(1312,1117018616703426774),(1313,117570471175457090184601610),(1314,3481969),(1315,14315123789751940145186),(1316,129206173802669),(1317,1040445877024710791),(1318,1441182670238515217),(1319,10335445067),(1320,716158662750707862),(1321,968376734893449369),(1322,136351858475181),(1323,1053957775351300234),(1324,968376735967305887),(1325,68916704763853643288092822),(1326,1026938926702100680),(1327,103366643761203),(1328,1026944424931295389),(1329,1085496168627437740),(1330,7651246166),(1331,68009641239055374371422353),(1332,102816753819802),(1333,16624574905800796888285198),(1334,2028404384168011861222355525255174),(1335,13872496542762679066649),(1336,226512079290400),(1337,16711041110),(1338,136355750281302),(1339,8053997654),(1340,7651115062),(1341,2213825487468602064910),(1342,936862532081139847),(1343,1008893738108371040),(1344,8633913992245169733770),(1345,1008927826727501980),(1347,123709554950301),(1348,136349642858551),(1349,1441220604195176480),(1350,120960373448863),(1351,972895731106103367),(1352,1085485721589465289),(1353,13872496542762075086873),(1354,13208332681418425950255),(1355,16242229475),(1356,932345738918355079),(1357,968384981230633102),(1358,129207784136843),(1359,129204025663587),(1360,129206509420686),(1361,72846488503903778604712080),(1362,129207784038539),(1363,36572072326404258522251296),(1364,11806461172968749006865),(1365,1508768004556062768),(1366,932356185352691847),(1367,1292595222710714416),(1368,118211057508499),(1369,1053955573241077907),(1370,34154183771167204275593238),(1371,2213861520664204410902),(1372,120960373448851),(1373,130303873360014),(1374,103915594293390),(1375,96218677321870),(1376,123709018054801),(1377,788221204657979531),(1378,8265069165717538734161),(1379,788222854663643278),(1380,1085497268072218825),(1381,71031291808897980798419078),(1382,1085491220020134095),(1383,123708816728209),(1384,720663361620656174),(1385,129206710821018),(1386,11806758478171301412896),(1387,131953073455153),(1388,131951059410991),(1389,932336942758183047),(1390,133605092835482),(1391,1360149213027319846),(1392,3449191),(1393,1040449725315760270),(1394,1026944424931434696),(1395,1026942225639629000),(1396,936862535503962271),(1397,968388282987135177),(1398,1080963428250878096),(1399,74962293209726508034818248),(1400,1026944424662982860),(1401,1121521666642092236),(1402,8412710712440176369806),(1403,125359426871496),(1404,13872496542762007986201),(1405,1085491219147604166),(1406,1053937981860438159),(1407,8892384613399460028624),(1409,927825091356794911),(1410,1094477526070542490),(1411,123709823721632),(1412,8486186851289478258712),(1413,1013397337668722827),(1414,12987016787981636993041),(1415,14905419600110645796898),(1416,1013412731167121555),(1417,129206576603334),(1418,12986944727638752886809),(1419,2066283061725987340310),(1420,36574175471422334782791712),(1421,26599578134303431016529942),(1422,14094540954),(1423,16926990841650492131688462),(1424,1441220603993653277),(1425,103366643826847),(1426,8670992143371883397274),(1427,8670992147220174094495),(1428,72846488431799447536992288),(1429,34155733486843123370377230),(1430,1544788004408262688),(1431,29319698144468883111936022),(1432,1026944424662892697),(1433,931027632500442595834974175257),(1435,29319698112917294823981070),(1436,8929070911221921120426),(1437,16241279035),(1438,114363102093451),(1439,6973639401789924311054),(1440,129207784300683),(1441,8928940284290255675506),(1442,29319698112943136233275424),(1443,1396214294534086678),(1444,1292563883072307222),(1445,74962403921718345767469234),(1446,8966176068551893532811),(1447,122408351372412926619615298),(1448,13097638680886774136866),(1449,8486466158036507517062),(1450,24181431311140196295327758),(1451,34155069322960886986653713),(1452,115462278439071),(1453,13577312604388260962351),(1454,111229846392136172734906443),(1455,1585320401323098143),(1456,65288746528717261354746001),(1457,3514711),(1458,10551929453568162258970),(1459,797232803033186448),(1460,851283146058317978),(1461,132506721067057),(1462,11843318655411645177888),(1463,102816485294234),(1464,29319845686869884500394006),(1465,29319845686895725909377038),(1466,10551785325185745502233),(1467,24181431293125797785845777),(1468,115462278439051),(1469,11437373169657520209951),(1470,4464580488581496635424),(1471,1080993118353481932),(1472,63475173277808086433841299),(1473,12618009843415447429145),(1474,792729753094414482),(1475,1058466872604188829),(1476,968361891486376071),(1477,120959836577951),(1478,819754099772031030),(1479,968388282986668167),(1480,1932097572362125344),(1481,127243907144476693860114454),(1482,4381495706021261461097490666356870),(1483,198094285300860488051325018126),(1484,8670811988390866698375),(1485,14764630091),(1486,4169432579003828797472),(1487,1441205211099496473),(1488,8892393618398818992328),(1489,819738701575143457),(1490,123155504037921),(1491,175933739171872),(1492,467997858884264306003884032134),(1493,1504313881341321230),(1494,103375628089503363965288518),(1495,130305953980587),(1497,4868332964280395761704454691864623),(1498,36573585126071830688759840),(1499,129207381745803),(1500,1441220608087490592),(1501,1026935627563204762),(1502,1090000317541171405),(1503,8892357587952867737753),(1504,12618036865563303231567),(1505,103366643761311),(1506,20771641895413779856041442210100871202),(1507,932332544577454225),(1508,8929305124793776521423),(1509,1292580927314640918),(1510,129207180632271),(1511,1089994819244777677),(1512,1117015867454570701),(1513,1026931779137937562),(1514,1040445877025063113),(1515,1288114707726852110),(1516,10551929453568162258958),(1517,792729753027223687),(1518,1094477525197996179),(1519,1058449279075868826),(1520,1090000317876617386),(1521,932356186829086859),(1522,1085463729074946190),(1523,87421443268750),(1524,8486322025257252274310),(1525,896312544523829383),(1526,14765605011),(1527,1013412731167154318),(1528,936862535235526815),(1529,55012581873554787681091600),(1530,8412728728488221335697),(1531,6899902026121131114550),(1532,29319698112943136232964110),(1533,1013430876330262673),(1534,1094478076094660755),(1535,109413622153383),(1536,8597218666330316988586),(1537,7637771781922016583734),(1538,1040428282691272873),(1539,103366643761299),(1540,1085481323207401670),(1541,846779545021571226),(1542,118208171499662),(1543,103915862720668),(1544,103915862761628),(1545,98416425255046),(1546,118208238706835),(1547,842260552030011537),(1548,8929066404873044705419),(1549,788210208669253766),(1550,8892339564757392293904),(1551,131957301944492),(1552,968376734960574611),(1553,102816485187731),(1554,1026934528051200142),(1555,129207784562858),(1556,2213825487468602114080),(1557,1445686270402904102),(1558,131957301805245),(1559,56523849801454888566390798),(1560,116009148244110),(1561,1008923974476701785),(1562,1089988771460898955),(1563,963870386017198219),(1564,1089992620221554834),(1565,8486511180284925698087),(1566,1085496166949920910),(1567,68917073748281311054004381),(1568,87421443252359),(1569,16107651184),(1570,13825949774),(1571,1982650),(1572,711647911263723535),(1573,927828394320977935),(1574,12322888959833724805134),(1575,13577312602188029493265),(1576,34155733468823776722681870),(1577,12617969311018801094687),(1578,792346308282311911044574208032),(1579,34155954681116278529400854),(1580,129207717437594),(1581,15033909344),(1582,12987070831177165439005),(1583,16926990832643292876972046),(1584,1085496717980573866),(1585,26296202859679909463449614),(1586,12322934001327489499150),(1587,8855495625550381531290),(1588,144292186425721043604700185687782081126423),(1589,1089970077414260850),(1590,1058469621383159953),(1591,788217906391621767),(1592,87971601784979),(1593,8412526042313250930856),(1594,846779546095444138),(1595,810742502202261534),(1596,842260551761551502),(1597,8892118868581690892434),(1598,111063292403859),(1599,1080977166776803345),(1600,133605092581515),(1601,1121528814071316649),(1602,842269349196808334),(1603,1013397337601654926),(1604,8892375604000980631728),(1605,968361891486474387),(1606,842260551761551505),(1607,788217356300238983),(1608,968370137823658119),(1610,510083890325488161882828259462),(1611,510085402036187522577743298694),(1612,846779544618786955),(1613,846779545021571211),(1614,7600878270131204579382),(1615,8966085990511495233675),(1616,1058470170803527855),(1617,72846340763301508094984358),(1618,788223404620783751),(1619,96768768532615),(1620,1085496717980590253),(1621,716156463526002742),(1622,12987016787981905813536),(1623,1013431425616298014),(1624,13577348635934797389872),(1625,65289410570967669760229521),(1626,9150666047630171045977),(1627,8892294512816187121750),(1628,120960373448861),(1629,255041945181199821217651351566),(1630,12483543070),(1631,1058471270650429582),(1632,9150422813659485626426),(1633,9150548930945954291766),(1634,74959009283906837427200087),(1635,15235178663),(1636,1117015863091470423),(1637,1008892086759727135),(1638,1117015867252736089),(1639,8929233021562488823895),(1640,96768768655499),(1641,16242098315),(1642,127004197142558),(1643,128104850071694),(1644,927820696397815889),(1645,6936818041062713122950),(1646,14094123101),(1647,8855364996965891448886),(1648,8412728725739174199456),(1650,7600878300365559554063),(1651,12987016787981637378080),(1652,871584748658485019619367772192),(1653,16175112368),(1654,1035941172315086919),(1655,6899798441129268748321),(1656,824246703410618515),(1657,70730646913613844503167147),(1658,96768768565387),(1659,1117019159747502185),(1660,824246703410593945),(1661,1080993118353195178),(1662,10551929466763308425241),(1663,1116991675178483832),(1664,8671005660219421343883),(1665,1058449279075877039),(1666,1058442681200779430),(1667,124806650757288),(1668,8412557571359201657000),(1669,1026919682631073959),(1670,8929151952371149840465),(1671,931005871798895159290219675704),(1672,123615100178952994481725446),(1673,120959836577949),(1674,1400667318371532822),(1675,129206710657163),(1676,1085463728873414798),(1677,8412557571358597644445),(1678,8670811983992216232071),(1679,12618036865013211848726),(1680,1080993118353236138),(1681,10335526995),(1682,13208413754460270772262),(1683,842269899086971035),(1684,8486430102296889712670),(1685,127004197232670),(1686,2213861516815712436238),(1687,1053941280395296874),(1688,1026919682631098536),(1689,8486430115490425069607),(1691,8929151952371149299727),(1692,15704998003),(1693,963870386016215063),(1694,74961665921321318558793817),(1695,810742502202146832),(1696,255032272593907155633241767950),(1697,9150620988537844391975),(1698,1085495067438088337),(1699,1441184869261770769),(1700,12322780866295170981919),(1701,100949106358957323512569887),(1702,11437373169657520111647),(1703,26296165943667166837727258),(1704,720663361889624199),(1705,1441214007192444960),(1706,968367938397724810),(1707,8265069139324829949967),(1708,23878056036510077672480790),(1709,16242180192),(1710,252227419736555537),(1711,8412728729038312677529),(1713,1035914785915191329),(1714,1085463728873529489),(1715,792729753027199111),(1716,10551749296938616569873),(1717,7895918111459421577231),(1718,14362820694),(1719,16242098262),(1721,1360165705768886310),(1722,846779545021571229),(1723,8744598960837414461610),(1724,14362173526),(1725,747805852612901954708832616486),(1726,963870386419859479),(1727,128657222770774),(1729,8670811985642087702675),(1730,97020909219052508233990176),(1731,133605428256915),(1732,788217906391629969),(1733,1058442681200550027),(1734,932341891634380939),(1735,129207381909651),(1736,12323339334091253866510),(1737,73450139657882208379650134),(1738,87421711687819),(1739,129206576603271),(1740,73753441172555982942978195),(1741,8892294512816187367510),(1742,13872514559910437388341),(1743,132506923409578),(1744,1013428677307007121),(1745,8412728726285708402833),(1746,1026944420635943057),(1748,767579348133044891700750114838),(1749,133605024776249),(1750,1085495067035623600),(1751,75264044999739703767072925),(1752,8412728726838752960665),(1753,5050916743696431468205068545892497),(1754,16308289622),(1755,8966081490204429246503),(1756,9187577559522083152025),(1757,9187505493131415257245),(1758,136903559888982),(1759,14757953769650516557876),(1760,122406174417886809864421391),(1761,1085491220019667089),(1762,103366643679391),(1763,1085495068646301872),(1764,14508844018487257410486286),(1765,8670996659617236861067),(1766,129206173704365),(1767,5771845686),(1768,8412728728487953268889),(1769,8892380107599735521449),(1770,9187505493132220924064),(1771,1094495670025805983),(1772,1360130521329647633),(1773,16644915320),(1774,1441218405239021600),(1775,4612231005115496464416),(1776,72846414752945833545949355),(1777,1860035030454779926),(1778,1080977169931051089),(1779,133053121798198),(1781,16644980856),(1782,1982698),(1783,128657893859424),(1784,14508844000472858901004305),(1785,1445673074652561422),(1787,129205167022126),(1788,282270278373146871828672757766),(1789,792727003308638254),(1790,26296202859679909463449626),(1791,270241818246037521),(1792,8892357587948841181337),(1793,113260167282749),(1794,108202661326189092844003375),(1795,842268248410013742),(1796,8670811983992618975386),(1797,932341341542989959),(1798,1292624905967648790),(1799,12987052816778924843040),(1800,1089988767366824061),(1801,128652525150224),(1802,10604142622),(1803,16241639454),(1804,3210003715043029680153),(1805,819738704729284624),(1806,1121528812259319953),(1807,842269349196734606),(1809,15704768542),(1810,1090000317608280269),(1811,1085496717980688557),(1812,10201489432),(1813,16241590296),(1814,10551893420373096783894),(1815,1058448727910498350),(1816,98967590600819),(1817,2914855805465093472273),(1818,1116992772810154000),(1819,133053121650742),(1820,34155733486838174024327200),(1821,1585388571379499040),(1823,15033327712),(1824,12214296630),(1825,1292601816290426909),(1826,36573585126071830688751648),(1827,4316911943906366947368),(1828,128656685899854),(1829,128652659474566),(1831,7637740263871517638790),(1832,16242311280),(1833,8928926761944420720733),(1834,133056611926070),(1835,120960171892875),(1836,55617266144289887205113992),(1838,85771571437601),(1839,6899793937529641377825),(1840,68623707732133345900019043124610875426),(1841,16108044400),(1842,13872496536165609562167),(1845,1117005969499996217),(1846,9150404814659709632569),(1848,1396214294466838550),(1849,129207784398987),(1850,1026919682966642856),(1851,1085496716705276043),(1852,1917114),(1853,128655344189494),(1854,1982523),(1855,1058457524204880006),(1856,86871619936289),(1857,8855473044873370263623),(1858,9150512885652569923662),(1859,120960239394955),(1860,1116978477548707933),(1861,963853891463290969),(1862,8966198612939584725146),(1864,8929151952371149709393),(1865,16644522104),(1866,13825368142),(1867,6936818045460759527558),(1869,120960708993171),(1870,1058470170803527819),(1871,11179235872605787774993),(1872,8929188004810353401995),(1873,8670987639219748421766),(1874,14362239062),(1875,824252750724522122),(1876,163425616196627736531044589574),(1877,87971601694859),(1878,87971601719435),(1879,824246703410520199),(1880,100616052662419),(1881,4169432579003828666385),(1882,1008919576832491553),(1883,15704653840),(1884,15680196381248863199246),(1885,100949475365900790123339790),(1886,188030850195478),(1887,8634040080387332194393),(1888,8670811988390934077609),(1889,842273747645841542),(1890,8929215034653381017714),(1891,1008923972597653593),(1892,16107069552),(1893,16643981427),(1894,1008919575892967457),(1895,279803768576640410460558196758),(1896,9150593984536695742522),(1897,1080993112984207494),(1898,64684246680382504472526987),(1899,36574175471422334178689049),(1900,39881505204134218898388170430679998496),(1901,1058460275534078091),(1902,8670987641971212140682),(1903,1013430876934234265),(1904,56825306493165181198278796),(1905,842273747041992851),(1906,8670811988390866796691),(1907,8855279415932480438384),(1908,123155906789409),(1909,86871888822305),(1910,1035914782559707169),(1911,5829828728713110102049),(1912,69520134529876093897367686),(1913,1035942827086372998),(1914,534854175943384603354314457224),(1915,8264798946442770391065),(1916,29319845682366284873023505),(1917,44131105699797614385815567),(1918,1013428676904296593),(1919,927828394321231905),(1920,1085463728604979342),(1921,16926990787607296603275286),(1922,8855364983771751915550),(1923,886434587192676242981432901662),(1924,11807033199947459985440),(1925,85770228736031),(1926,31132053712089917333700622),(1927,8486322008206566809616),(1928,73450656103665879947215002),(1929,73450877460084016599351430),(1930,842270997188419627),(1932,48060594291948071934803992),(1933,86441110935733452277014553),(1934,842269349062525062),(1935,11806758476523107713056),(1936,1035914782559182865),(1937,8855473083357954695207),(1938,1013428676904345745),(1939,195611453197918226425913270297),(1940,86871888756769),(1941,1117015863494377505),(1942,1008906382692761633),(1943,14508844018487257410486289),(1944,96768432914478),(1945,1035927981128999055),(1946,255039526407083772286255489046),(1947,1026944424595816648),(1948,38219645765129442846264554911344803854),(1949,10551893412126692392977),(1950,66496823744058005491163275),(1951,34155069259910492203434001),(1952,123314123386405014953541657),(1953,8892344074954157195424),(1954,673473537104535523494402834440),(1955,594274391761979509924695326862),(1957,720663362091008142),(1958,513457638600810519),(1959,133055672631453),(1960,8892118868581959327883),(1961,1058448728514699406),(1962,133056008208589),(1964,66496823753066854013345931),(1965,1058448728111824942),(1966,62568515887658852229988495),(1967,842273747041968275),(1968,8634004052691838460042),(1969,68915671611061580860604555),(1970,1661872248267030542),(1971,8670987630975223414938),(1972,1504313881274138638),(1973,247724370334834713),(1974,8670866033785418596487),(1975,1080977165501472815),(1976,12618117929806504124441),(1977,1657386792527724561),(1978,1058456975657263213),(1979,1013431426556166230),(1980,14362001465),(1981,8154424768004377722960),(1982,708166385832406592823859871770),(1986,64684431147824890902618198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32623284730b0d 0xbc406d879311a1 0x15843a8826505ce 0x25c42d88b50192) (w 0x20cc4648039012a 0x1dc09f88cb1146 0x32464c89aa8193 0x280c03881b10a7a)) (q (w 0x3040848105020e 0x3e1440780570892 0x2514463803f123a 0x42a01fcd6d040e) (w 0x1f3a02bc3d30822 0x8dc18640c1807e 0x2bf476a40c98466 0x173c4844107854a))) (q (q (w 0x188a0aac5ff0217 0xc4461741ab8d86 0x4341cd8077156e 0x6be0e58c0b039a) (w 0x6c616382c31a05 0xa0e1708f3305bd 0x2832142c2f11ed5 0x4fc3e789d7021a)) (q (w 0x73215ac2f100ee 0x31e41008c41106a 0x1c444fa898c8587 0x14f42b087510c92) (w 0x4b44d58c351cae 0x20445a818903a2 0x31e416187ad08fa 0x21d4122813f056a)))) (q (q (q (w 0xad66b6807710b6 0x35ec1a482270629 0x263438389530df2 0x11ec1f2422785e2) (w 0xc362e885cf0b2e 0x89c213861517c1 0x1bd4390830d119e 0x4646e086910dc6)) (q (w 0x2914166834d050e 0x1c344a986f91252 0x228c419898d0e0e 0x20c122858d027e) (w 0xbc404588b5010e 0xc367528dbc8233 0x21d41bd811913ea 0x35b442d82b5101e))) (q (q (w 0x80c4eb87ce8233 0x4fc0e881cd021a 0x1b8c37a8226856b 0x62415a42278d2e) (w 0xad617880771ad6 0xc663e7810d13ad 0x4fc10282c3039e 0x23544fa8b188587)) (q (w 0x8342b784f10a46 0xa1445a87cf091a 0xad4161880f0116 0x1dc08c88c705e2) (w 0x21d4122813f1ada 0x5a4521411990b6 0x20cc4078f390372 0xad643a813f1146))))) (q (q (q (q (w 0x28246208c9b1355 0xe9434982b50402 0x1f3c365803f0fde 0xd741ac86ed0736) (w 0x1bac1688a1706be 0x20cc4648d6d05e2 0x21d4122858d027e 0xda15ac11910b6)) (q (w 0x3d143778275080e 0xb4437686b308fa 0xd6437542c385e6 0x285c17b83a50452) (w 0x1c1c09f88331192 0x1a5c17982d112a6 0x38c451883302d2 0xb4437686cb1efa))) (q (q (w 0x46479c811f048a 0x216c15a87ad05e6 0x203c43a813f0b1a 0x231c1048dba823f) (w 0x27d4138846508fa 0x47c3f786eb142e 0x23244078f391afa 0x232c09f88a31066)) (q (w 0x1bb436586b30b1a 0xad43d682f305a2 0x46442d8875048a 0x11dc49288d4823f) (w 0x264c0b088b50a46 0x72c02d89ab0046 0x1eb41018b11190e 0x43442d813f18aa)))) (q (q (q (w 0xb0c355871e8453 0x5c20381470982 0x3d1458686ef0ac2 0x8a4463847d08f2) (w 0x1acc09f88a31192 0x1dbc38386ed136a 0x1eb417982d112a6 0x27ca00bc85b048a)) (q (w 0xd3446b866f14e6 0x1ba434e811f002e 0xad43d682f305a2 0x21d46b682450232) (w 0x19446b7401790b6 0x5e00b8119919a 0x3063f7835f0181 0x158208fc0fd0645))) (q (q (w 0x148477e422988fa 0x203c6be89da84e3 0x199a15ac875027e 0xb0e2d58cb10cfa) (w 0x1e042c98bc50ccd 0xbde37e86f912ee 0xdd642d8db71add 0x134072801b044d)) (q (w 0x1bac1668349069a 0x19c44a986f906ea 0xbc44c687070cde 0x216c00b835711ae) (w 0x21d409f88a31066 0x1a5200bcd6d06f6 0x1e2c38883b90652 0xbe417a857d0cce)))))) (q (q (q (q (q (w 0x29142e58592844f 0xef4383870d1252 0x192446a85ab044e 0x4fc41988c901ca) (w 0xb3646688cf11a6 0x89c2c98a9f1961 0x1c342d58929148a 0xa7478f8a770e0e)) (q (w 0xd241a680e5059a 0x20cc09f837b119a 0xa7478f42279192 0xbd66bc88ce859b) (w 0x89c37c8707059a 0x234c3288dab027e 0x89e6b6801710ea 0x89a1bac25b1c15))) (q (q (w 0x26d411442279d4a 0x17dc3a68d20874b 0x8fc6b6829d05be 0x5c6bc88cf044e) (w 0x18541618a648757 0xb7c17388d71ade 0x2354113823f053a 0x1c34522870b1292)) (q (w 0x233c1d589f5059a 0x35b409f80171af2 0x89e1378764802f 0x9be3058d7714c5) (w 0x4fc4fa894d1641 0x82470042c38cbe 0xef41d480c08757 0x30643a813f0776)))) (q (q (q (w 0xd7c7a08a29173d 0x151c3f7803f0f9e 0x228c41988c90a86 0x1a7c5c343e590ea) (w 0x110604d84608827 0x2e2c29c8bd7101d 0x1dc5064449827e 0x1c5c38a863088f3)) (q (w 0x164c46783110ae2 0x1be449486710692 0x23341dc82450e0e 0x17042de85c313ea) (w 0x35bc4658875027e 0x16a400b88d111ae 0x8f438c86f288f7 0xd342c980e5062a))) (q (q (w 0x2994241c2450692 0x24a437c86150ce2 0x280c15e8c608a43 0x120c2c983250ae2) (w 0x185432888cd048a 0x233c49486f90b52 0x4fc59087070ce2 0x24743f788d706f6)) (q (w 0x35bc43a847b1b56 0xe6c6b6801711a2 0x199c31d848288f7 0x161e4a4869d15c2) (w 0x16c431c867f00d1 0x29dc2e282c307f2 0x59449486c10c92 0x131438387090ae2))))) (q (q (q (q (w 0xeec3d683250bba 0xc146cd86031822 0x2324466828305ce 0x21d409f88a31066) (w 0x234446b8d6f0c2a 0xa741cd85a9002e 0x11ec01d8d79119e 0x19446b6891d0fde)) (q (w 0x9f416f40699ade 0x233c14e80690606 0x35b423d803b1af2 0x1fba034c01711a2) (w 0x16f446a891d0586 0x23446b688cd1446 0x18cc2d488d7002e 0x161c385427d80d2))) (q (q (w 0x21d409f89f50772 0x235c6b7861506f6 0x16a423dc8d51ada 0x17c22d8c27d0736) (w 0xf741608a49087e 0x17042df863f1406 0x234446588cf0b62 0x1a41a28d6f002e)) (q (w 0xbd22d8c8d70ce2 0xec6cd8c01053a 0x35b400b88d10b62 0x9f42c68069068a) (w 0x18ec290870680d3 0x21d409f82c31642 0x35b446b8d6f06f6 0x25246ce427d8b52)))) (q (q (q (w 0x2aa4383870b0a42 0x9f43f7803f0f5a 0x35bc1bd8875027e 0xb0e2d48d6d11ae) (w 0xd2c02580e902d9 0x1b3438081b70376 0x1aec34086670f16 0x28d47848b21148e)) (q (w 0x18ec6fc416d8772 0xd34333804b003a 0x25240db81bb0696 0x1c1c38586c30df2) (w 0x20cc4648d3b02da 0xdec43a813f1146 0x35b446b8d6f0c2a 0x5b64fa88d50b52))) (q (q (w 0xe4c0b9827d0fdd 0x2f0a13ec0691ada 0x280c33888cf0532 0x5b4407827d0636) (w 0x1a46b688d71ade 0x235416189f511aa 0xa746bf416d93ea 0x5b401d8c7504fb)) (q (w 0xb0e0348d6d11ae 0x1a0417b87870905 0x91423d83a70746 0x19c44678d0310b6) (w 0x9842de88cd13ea 0x20cc46488d50586 0x35bc30a837b10ea 0x35b400b88d111ae))))))) (q (q (q (q (q (q (w 0x344a161c0690b52 0x192416142f7884a 0xa040b642c39ade 0xe420b6c30d0586) (w 0x366c18d827d84fa 0x1a4161816d0076 0x5c46888d71ade 0xcc55040699ada)) (q (w 0x1dc45a898902db 0x203c4d581b90c46 0x4fc0c4818b031a 0x1b0c46784c502ca) (w 0xe6c1dd87071af2 0x366c18d82e7027e 0xc143d68d6f1ada 0xc6c13e801711a2))) (q (q (w 0x35bc00b88d11b36 0xe4213ec8d71ada 0x254c08c898b050e 0x8dc18580c10e0e) (w 0x35b446b88750466 0xa0613e885b05ce 0x1d643b48aa907f9 0x254c5148ae10e0e)) (q (w 0x262c61482610dd2 0x9141c882871cea 0x232c09f88331192 0x234465b87ad05ce) (w 0x35ac0b9839884c3 0xed46148a17050e 0x32dc130839b0582 0xb9c46888d7027e)))) (q (q (q (w 0x39441e4261848a 0x3de41a683490036 0x285c383804d0df2 0xc2c1cd80c11852) (w 0x8cc11b83250502 0x4fc451883304c2 0x235c6b7861506f6 0x17241738d6d002e)) (q (w 0x21d408c824505ea 0xd22130c27d10b6 0xeec38386f91b56 0xa06188813f0736) (w 0x285c1438bc31ad5 0x742161c13f1852 0x35ac0b981510632 0x29da0a8c13f00ee))) (q (q (w 0x1ba434e82f5933e 0x1fbc0a8830d85a2 0xc1c14082c30752 0x91413083110636) (w 0xb9c13e885b0232 0x35bc30a88cb10ea 0x35b400b88d111ae 0x986122830c8233)) (q (w 0x1fbc1d482810585 0xbd213ec24502a2 0x9f406087070df2 0x235c6b7861504c2) (w 0xc4443a82451ada 0x231c7bd8dd68183 0x18442328793093a 0x22c40782619196))))) (q (q (q (q (w 0x158213ecd45116a 0x1c1c3a3895f07ca 0x1152140c8d7027e 0x6e40dd82d318d2) (w 0xa0436189531436 0x127440788c70ce2 0x9f4308826108ca 0xbb43d68d45116a)) (q (w 0x20cc06082e905de 0x35b41bd813f1146 0x235c6b7801711a2 0x21d4122811900d2) (w 0xbbc0a88a168183 0x9f6122813f0166 0x22d43e7835f0569 0x1eb46a2803f04c2))) (q (q (w 0x1a142a387ef04fa 0x1d4430884650ac2 0x234446b8d6f027e 0x4640348d6d002e) (w 0x259a130c875048a 0xd7c1dc82b50736 0x351401f88b50f9e 0x35b400b88d1027e)) (q (w 0xfe43a811900d2 0x1eb4177815105a1 0x21d41228d6d007e 0x2c8201fc6a30e22) (w 0x4fc01f87ef1b56 0x98438888d71ade 0x231c24e8610807f 0x1a408c80c1007e)))) (q (q (q (w 0x11220a8c01711a2 0x233c1c886cb0bae 0xb44338839b0dda 0x3ddc45a8081142e) (w 0x182c3088dc7092e 0x231c0a887ad05de 0x235c09f80c1007e 0x1a46b6801711a2)) (q (w 0x36d443a82450232 0x3784137403f9ade 0xe640bb83b48183 0x94411989991356) (w 0x340c3288d8b0506 0xa7416f860b0bde 0x4646b780690182 0xfc42d801711a2))) (q (q (w 0x60405741519ada 0x5de1708cf5170a 0x13144cc862b1549 0xb84015815102ee) (w 0x1a4060829d05be 0x46400b88d11ade 0x5466b6803f10b6 0x184451d845b1b25)) (q (w 0xa7416f82e10056 0x23446b780690182 0xfc42d8119002e 0x31ca00bc1511ada) (w 0x15aa01fc3af075a 0x19dc441406995ee 0x46603f8b968183 0x143268649085d)))))) (q (q (q (q (q (w 0x1e045994151800e 0x19d443f42618e0e 0x9f63288e5484df 0x2624262802f1825) (w 0x30632880c08503 0x4f409c8c1913d9 0x19443b942b58ca6 0x2a32161c29b1832)) (q (w 0x192417acb4b0ae6 0x304c4f680f71c6e 0xa0443f82b519b6 0x2fdc50a80ab0586) (w 0xc3627d8562856b 0x2ac50a828110d9 0xc645508a808633 0x2ac50a8adb0062))) (q (q (w 0x335c2e34319800a 0xd1632585a70c0e 0x26241d1ce4110dd 0x39ec055816d0156) (w 0xb920b6c3190312 0xc660558be90b4a 0xad60b682b51cf5 0x3d1a1f2c0cf061d)) (q (w 0x17743028abb157e 0x2fc41728be90b42 0xad4055831913fe 0xf940e743fd82da) (w 0x18144f683fd01e6 0x2fc42ee842b1576 0x2afc18c85a108c6 0x2ac4ff8be905ca)))) (q (q (q (w 0x27b21f2c2b502da 0xf9414f83fd8306 0x21ec65f816d056a 0x1e420b6c2b50156) (w 0xad60e9820308de 0x295c443828110c9 0x2c0c18c3103a2 0x19454d43e582da)) (q (w 0x7441018773186e 0xf944f68187039a 0x2842215c86f0182 0x27b42158bf70586) (w 0xefc3a043e587ca 0x11bc31684e10726 0x10bc0a88a571986 0xf8c00b8007000a))) (q (q (w 0x21cc140827d10fa 0x5c08681d3000a 0x4f41d18ca705ce 0x5b40e681d10406) (w 0x15b20a8c32f07ca 0x27c1fe427d8b6e 0x2aca140c151014a 0x5b4720886f098a)) (q (w 0x27b414081cb1826 0xcbe0a880a5013e 0x21ba137c4c504dd 0x293c26e43bf8cee) (w 0x1c1c50d89e308b2 0x220c32482b51986 0x80c43e83e30cee 0x1dc43980c1002e))))) (q (q (q (q (w 0x30426c8dce8183 0x2f746f388868183 0x220a15aca57053a 0xad425a80fd04de) (w 0xad625a8a5684df 0xcbc060826f10dd 0x27c05289ed0502 0x3060b687e702a2)) (q (w 0x3040ff887b128d 0x221a060c0c102ea 0x26c42d641518cde 0x1f1c3f38c7118de) (w 0x21dc16581f503de 0xa7415a41ef8182 0x220c005818117ba 0x1d20fac15102da))) (q (q (w 0x171406a8c1707a2 0x27b41288025005e 0xc1414d82e30c22 0x1e944408e1f1aca) (w 0x11944d7847508e6 0x21dc0b688730596 0x220c32486510182 0x27b2137c1f502a2)) (q (w 0x7d45088a0d014a 0x74c0f78bf283eb 0x6240fa810d165e 0x19244fb887704de) (w 0x21f41f180c10ca6 0x5b443988830ca2 0x3061d1815114f2 0x13741e684a70e85)))) (q (q (q (w 0x19e450d89e31cc2 0x5b61f185630e8e 0x54158833114d9 0xef406f814904da) (w 0x2bda0f7c1bb0296 0x102c57341f5892e 0x9be32a8e5084db 0xee20f7c1ef0771)) (q (w 0x5944964281925a 0xcbe0ec87f6856b 0x2b92198c3611139 0xf366d089ad04e2) (w 0x2f621f2c1d90ff9 0xff6441881d021e 0x102e42a82a11091 0x10ae1c985730a6d))) (q (q (w 0x10be32486270c4a 0x2392224c2c70be5 0xc0c602445b9bde 0x138c25d84a888f7) (w 0x17b4125448389c2 0x129e32b88d28497 0x129a1b9c37318d5 0x37cc1dd44bb8246)) (q (w 0xb45f6822a8a43 0x2c4c43084271d0e 0x16c62138dca8ae7 0x295a2decf650bfd) (w 0x1716005818b1006 0x32ca2e3c4d91e99 0x94456345cb840e 0x17c61048b068ba3)))))))) (q (q (q (q (q (q (q (w 0x26fa2f9c4271245 0x9943a845f9850e 0x181e04582f1195a 0xff2312c35f18bd) (w 0x1f44d046278156 0x19fe20e8f748c7f 0x22c132872f070d 0x43c47888af108e)) (q (w 0x1a4e1b08aa6870f 0x7aa34ac1891b11 0x21020f5c35f03be 0x332355c61b0c3e) (w 0xd7c1a640cd819e 0xade1f082b68d77 0xf863b1878b0c2d 0x185e0918bcb17b1))) (q (q (w 0x1b8e29c8a830a75 0x16da377cc4d1189 0x78c79f45b790be 0x1c2617f878e8de3) (w 0x1c5618b824f05be 0x7861f181e10a21 0x3a043e881df1021 0x2b3c1058dd48a23)) (q (w 0xea46ff471994c2 0x1c8648287f50f66 0x35223a1c2f11225 0x23623a4ce2d143e) (w 0x2b1446f47558eaa 0xa742ee47659bca 0x225433989048ed3 0x115e23b84568ee7)))) (q (q (q (w 0x1382200c4010b69 0x1e1e27d85b5822e 0x2ac4d480f3039d 0x1f160028b528f5b) (w 0x10fe231843f08c1 0x23123f7c7111a8d 0x2c0c40647fd9c92 0x20ce1c68d269007)) (q (w 0x1d3a41acdd31911 0xbc451e483d831a 0x212632d8c349083 0x263241ec18b1079) (w 0xc14308485b9856 0x21d6045826490cb 0x3c32463c0a703a1 0x1842464c2ef00fa))) (q (q (w 0x8040e548cd8b82 0x742098c1890262 0x24760c480a50276 0x4cc12a837106a9) (w 0x249612b803a86e3 0x188e17d8aaf0c45 0x233e4678ebf09bd 0x1c1a15fc589057d)) (q (w 0x222435e492d9bc6 0x12c00a81931056 0x37c0a581490702 0x1b3435c83b90376) (w 0x2c6c26f87410e22 0x289200ac11503be 0x2b5c50b40df873a 0x37b20c9c03b0332))))) (q (q (q (q (w 0x19246f641998caa 0x1a5475687e2873b 0x7b441087bd0312 0x8aa34ac1d303b2) (w 0x2ac02e80291566 0x25062d681cb15fa 0x388c0f3894711c9 0xebc1cc88511282)) (q (w 0x1a543ff817f075a 0x1a5673c81d311f6 0x2504711894711b9 0xeb41d783991a5e) (w 0x23ac73c81d302fe 0x1dd247dc6950ce2 0x1ed46388c411d5a 0x7a40f68e230fae))) (q (q (w 0x19c447d87f703b2 0x239234ac1d30d2a 0x237433888fb83ce 0x24861eb89209283) (w 0x3d424a2c16f136d 0x7f47ac42938526 0x25561058a66929b 0x18921e6c20d0799)) (q (w 0x6c43b4462583be 0x16de67585b68363 0x2bba4b2c60915fd 0x122c21149678c12) (w 0x7960f28ef88847 0x89a0b5c1d902d5 0x105402b42278afe 0x10560f188c880af)))) (q (q (q (w 0x10a06fc00501bd 0x81c6d9404387a6 0x26ae0c28f629193 0x188a205c00b0815) (w 0x81c02c462388ee 0x181e0f3860680b3 0x26be246809b08bd 0x3fa4d8c29d05c1)) (q (w 0x63475040ff8cbe 0x26de0058c9e9367 0x26aa021c49b0085 0x78c31149ab813e) (w 0x1660be80588c47 0xe4a4f9c29d1ecd 0xcba4face790d2a 0x27d40bf8f0b0ce2))) (q (q (w 0x39e434a8b231c46 0x1f41778520865f 0x27d632980168d2b 0xcbc0cc8ded16ca) (w 0xd84324890a943f 0x1b0c38383b91447 0x21fc1d48a1f144b 0x6646f6890d0fee)) (q (w 0x39e40bf8165065e 0x89c178824c921b 0x314c27184fd0b1e 0x1b6c18a84c301da) (w 0x1b4c36786f30ef6 0x48c6a68dfd04c6 0xac41d08653002e 0x24641b083bd0772)))))) (q (q (q (q (q (w 0x1a744ee8707073a 0x287c36386c31292 0x1ffc443884f11f2 0x18540cc890d0ce2) (w 0x5941bd832f1bda 0x62c725801302fe 0x19a2076ce79031a 0x2d2a126c4df1c8e)) (q (w 0x98e73c8ded0856 0x37e40c883250f41 0x3a4025801f0d7a 0x1c1c3618b6517b2) (w 0xe4c1cd83b9156e 0x22cc091837b06c2 0x7e09184e3109e 0x1d04388836115a9))) (q (q (w 0x246413184a3003e 0x39e41978ded0c2a 0x66443680ed09b2 0x1af40258bd8803f) (w 0x2adc38380e90d86 0xea074c1230772 0x192400f42638116 0xbbc797401f9bda)) (q (w 0x268c78a8dc88563 0x1f8c0328c248857 0x1dc04588bd0732 0x3b473c832f0856) (w 0x23ac0cc886d0246 0x10ae165801f0ce2 0x263c122865111f9 0xa1c42c88bd0116)))) (q (q (q (w 0xcbc6f683990fc6 0x21b409180ed1cf2 0xb2c00f86710332 0x10ae21582f11cc6) (w 0x19c421582b10f69 0x6644368123003e 0xe6c6ff42b1865e 0x1ed41588287072e)) (q (w 0x48c0768e790856 0x7c338819910da 0x37b451281ba8563 0x37e43618b648857) (w 0xd845908ab70e0e 0x19241d6890b0fee 0xdec6f68615064a 0xe6c33888ab0246))) (q (q (w 0x37b451180e88987 0x1ec455883f06f6 0xcbc091839b0856 0x66443680ed0726) (w 0x3a600f86711cf2 0xbec4858c831cc5 0xee41dd836105ce 0x3a45b286c30e0e)) (q (w 0x130c3d08d310322 0x10ac03d807911d6 0xe4c1cd8399057a 0x21b40918e7901da) (w 0x7c338832f0332 0x1ee3288dec80f3 0x1742074c42f0c61 0x3a425a8e4b012a))))) (q (q (q (q (w 0x39e41cc829b1bda 0x2d941b08e428857 0x19243fb81691216 0x10ac69783ad0986) (w 0x3a425a8e4b0026 0x1e43da807b0aee 0x7c338832f1bda 0xe6414d8393057a)) (q (w 0x39e40cc886d01da 0x359a00fc2b10076 0x7c4fa40798152 0x1f8a00fcded0332) (w 0xe646f68a591902 0x39e400f8e230312 0xd7c49683b880f7 0x323a076c7df022e))) (q (q (w 0xa6c72582b1825a 0x2462215ce790312 0x3b63ef80ed09fe 0x45c1dc8937119d) (w 0x3b433887d71216 0xbd46f640ed9512 0x7c7118e791646 0x3b217ac39d00f6)) (q (w 0xcbc3f180ed8856 0xe6c0c4839910da 0x39e400f8e231646 0xe740cc807b002e) (w 0x37b417a84b50946 0x41c10181cc8857 0x664215829b00ba 0x6241cc8b23057a)))) (q (q (q (w 0x1ec73c801f1c46 0x744086873a820f 0xcbc3f18afd00ca 0x6241cc8b23057a) (w 0x13e473c801f1c46 0x1ec00b839d1bb6 0x3b4083845b0332 0xe7417a84a3096a)) (q (w 0xe641cd807b002e 0x7c71181891646 0x6646f68e7910da 0x3842e9401f865e) (w 0x5241a5832b0992 0x13fc08b83651526 0x1e043a087010d72 0x5d4528406593c6))) (q (q (w 0x38627c895880f7 0x33fa00ac4ff0029 0xd8440340ed994a 0xaf61748226820f) (w 0x347a17acbb51021 0xfac230432b8246 0x12c00e8df8865f 0x2d946a68b7b0742)) (q (w 0x1b3438083b917b2 0xbbc31f401d8e22 0x10ae4c18b8e8743 0x130e49187a308bd) (w 0x206c40b8d291461 0x2082264c80f103e 0xf8c3a445d192e2 0x204436b881e8ba7))))))) (q (q (q (q (q (q (w 0x1af677688da8c7f 0xa0a367ce1f0075 0x2c0574295852a 0x41c40f46d3800e) (w 0xcc6198886e8daf 0x1b6e44083611221 0x1bce22a8c651589 0x20bc38786830749)) (q (w 0x20421d2c2fb0776 0x3a1476b47499aae 0x22ec45f87cd1186 0x206c04588be8ef7) (w 0x1fa41d4889e8f47 0xc0c384483f9456 0xc846cc83988e13 0xd8455b48598316))) (q (q (w 0x233e7ae82e4917b 0x243629c8c390a75 0xafe2ed82bf0bc1 0x3092491c4ad1bd9) (w 0x34541a7492d8852 0x27fc153860a926f 0xd12153c0ab1362 0x177216ac5d905aa)) (q (w 0x181416a82e50b42 0x2fc42cd89cb054e 0x3a0c45f42a78156 0x21f4091881685ab) (w 0x946128803a868b 0x137c43e81170fa9 0x7b43d7459b9782 0x1f22305ce5d0fe2)))) (q (q (q (w 0x22423e4c7df0ce6 0x2332448c8f90ce6 0x19cc3ff48cd8606 0x192462349718fd2) (w 0x22fc65d88fe93eb 0x314c64e834493ff 0x137469484df09ba 0x22ec65888c2868b)) (q (w 0x2f0250fc5ff08e6 0x16b24fccce713f2 0x11b429f4a2383f6 0x65a29fc55f0ac6) (w 0x474536419787fe 0x35b21b1c363024a 0x13121ffc4f90ca6 0x5fc4a34a2581fa))) (q (q (w 0x36ec24c87189457 0x26b41388cae8e33 0x2bdc2b64a3b902a 0x26b2527c2711487) (w 0x108479b4a51995e 0x148e2918da094b3 0x3132530c2870bc1 0x1fca531c5ab1556)) (q (w 0x1d7a40ac81503b2 0x1eaa3afc3e30246 0x299e3d287b31976 0x29b604082f31975) (w 0xcfe0b0833f02b5 0x7a540cbdf0075 0x13fc1304a838622 0x2a160f187a484c3))))) (q (q (q (q (w 0x206c40f8d291e0d 0x2a9e23b8f72953f 0x2bc2555c2f10bfd 0x36141de49219242) (w 0x1be430e84de955f 0xc6c00f4abb93c6 0xf5c1254ac59bda 0x10144c386008497)) (q (w 0x65405d44058806 0x11f435989b50452 0x1efc0f887d0930f 0x1fc60f487f0958f) (w 0x2b3e43b8dfd1021 0x11d403f8eb90d91 0x1bdc1ee4ad59e76 0x15e42f046f7979a))) (q (q (w 0x31bc093872a95af 0x1cae4b08d891aca 0x2b6e4cc8b2701d1 0x1d1c0dd84db0abd) (w 0x11643978a1b0d9a 0x14ec29b841d0a7a 0x266426244db8946 0x2b9e1388af695cb)) (q (w 0x23f2577cb5d08a9 0x2a144034af18ce2 0x1e6c3d883aa950b 0x26623d8c1df03c6) (w 0x37b45628d0b17b6 0x26c470f82e3003e 0x4b40e44afd9472 0x35442d64aff8126)))) (q (q (q (w 0x2a642884b0182ea 0x1a7c4be4b0383a6 0xf4c65f84ad031e 0x2c1e09d88c6831f) (w 0x19546f680a91731 0x99603e82649637 0x2c9e457881d0f72 0x2c1a132c2ef04c9)) (q (w 0x19bc3de4b078312 0x178414383a10f72 0x3ca40b2803b152e 0x385c213890d02fe) (w 0x195458d81990cb2 0x123c5e443a1960e 0x195432c8861152e 0x132c0ad4b07812e))) (q (q (w 0x24141d487f49637 0x19545838dec8feb 0x26521d0c0070742 0xd52583c1d31532) (w 0x11f41d24b3386de 0xb1616283b2874b 0x7ba59ac67111d5 0xa453e41ef8106)) (q (w 0xdbe1b78e5894fb 0x4240ad84d10199 0x1c416080d31306 0xfac29344d1929e) (w 0xf45b080350212 0xdbc268800904aa 0x196c54c8ee90eaa 0x74c58380970072)))))) (q (q (q (q (q (w 0x2c6a01ac1330c9e 0x1954623403d899e 0xdbe32d83a104ab 0x103a1f5cabf0075) (w 0xd4581440f85e2 0x13fc4a5898c806b 0x30cc2dc44d186da 0x17847af82228a4f)) (q (w 0x14ec07b821e8b73 0xdbc42485b9071a 0x252e32a8ded084e 0x109c1b7821f0b71) (w 0x252c49e86551bda 0x19546f6894b1402 0x88c0c58ee28b73 0x3fc6ad494b8bc2))) (q (q (w 0xed46f586590a9e 0x14e474b8ba90c9e 0x21244a5829d0532 0x37b41b784270b72) (w 0x62c10f45b98caa 0x109c424894b0b72 0x311c1b786551bda 0x309c3ba436f8caa)) (q (w 0x16e6111882d0cf2 0x19e607b80f315a5 0x316a3bac21f0b71 0x28c778484996e2) (w 0x112c309494b800a 0xbfc16f4445888a 0x1a2225c2570522 0x329c01d406984e2)))) (q (q (q (w 0x28061198aec929f 0x2a661ef80770c2d 0x9413d80ff04bd 0x1d443888bb895db) (w 0x2c1e33787fe9607 0x2bda58dcb6d1319 0x10642ee4b5387d2 0x6c60d88cfa8833)) (q (w 0x2d762b68db10ad5 0x2d860b8808d0391 0x336c4d5829b16d1 0x2d860fe8b6096d3) (w 0x313a5b6c20319f1 0x191447149819302 0x1db25b8c8770fa2 0xd947934b878146))) (q (q (w 0x2240fa8ce0971f 0x7d62ea85a68113 0x38242628cc71c4d 0x311c14e8d27141e) (w 0x6c614e81b08b4f 0x1d3a2eac1810e9d 0x37b2507c0a5013e 0x261c3764b9795a6)) (q (w 0x1f417989091342 0x2dd41b28b48930f 0x11946cb4b498226 0x75e0eb8d689733) (w 0x31aa5d8c6910d4d 0x2bdc5df4325864a 0x16c476e4bb5946e 0x27f60c389fc9773))))) (q (q (q (q (w 0x2efe4c98c710e9e 0x129e48a84f9094d 0x2f162138d971d89 0x245a5e4cddf122d) (w 0x25644e78bcd8d02 0x7dc1b685091792 0x7f46054bc98fb6 0x7bc3734bd782fe)) (q (w 0x220c5eb881d0226 0x245c21d87fb0c9e 0x21a447888af108e 0x2e7c1cd89f503ee) (w 0x10ee327888283df 0x1b3435c81ef06be 0x7dc2af87510e22 0x7bc6678a7283df))) (q (q (w 0x2f2448a87db0ab6 0x23042478bc483df 0x2e0c08b83e68d73 0x207454684a314ee) (w 0x192c48046e79e4e 0x21a437382451707 0x24541af853d03ee 0x14f45db86b90dcf)) (q (w 0x193c44189f51bda 0x1f6c5e4891503de 0x1fec0b28b748d73 0x2e2c6898539103a) (w 0x140c283867a97af 0x2d6c6738aaf087a 0x7dc47888af08e6 0x21a41788ded0b92)))) (q (q (q (w 0x23042138bd68a07 0x1b0c52289b50a06 0x1c9c383870d0e1e 0x220c1af86b9121e) (w 0x37b44fa837b0c9e 0x2f2448a81ef0a7a 0x7be3ed81f710d2 0x7dc1b685090659)) (q (w 0x14f45eb89f4865b 0x1b0c1968561122a 0x293438789b50e0e 0x140e43481f706be) (w 0x234c12283ef1201 0xf7c03b878705a2 0x140c2328b1310c2 0x2934383895313c6))) (q (q (w 0xdbc213888306be 0x1f6c0fb88c11bda 0x21a40f787b905de 0x26d4373856087df) (w 0x7dc1af8a4d0e1e 0x11d4196891513ea 0xcb448a843b10d2 0xfbc43487b908ea)) (q (w 0x35ca0f7c7db03de 0x193c4418861048a 0x254c177864b1202 0x1ee44348a4d0e0e) (w 0x109c5488af6865b 0x13fc21dc8d307df 0x1f6c47984f10ace 0x140e0f788e10916))))))))) (q (q (q (q (q (q (q (q (w 0xf4c1f481f5034d 0xf7c2da88d283eb 0x15cc58983ef1106 0x17bc6e3830b06de) (w 0x140c3358b290b52 0x278c4a4832d122a 0x23cc52687070e16 0x1f6c3dc81f310d2)) (q (w 0xcb60f788e10916 0xfbe1af836f1105 0x118a196c7db065a 0x2a5c16780770b3e) (w 0x178c2ef85db050e 0x254c52284271556 0xfbc52687070e1a 0x21a4177832d121e))) (q (q (w 0xcb63ed87b903e6 0x1c943728e7d051d 0x15421a82ad083e 0x1ac416784550176) (w 0x1c1c38689531436 0x21a417785c9149a 0x220c327891487df 0xfbc21ac35f06da)) (q (w 0x21a419688c11a6e 0xcb63ed87b903e6 0x2f121f7c4350fb5 0x914431890116a6) (w 0x1dc31282d1103a 0xdbc4308b131106 0xbbc0f788e111e6 0x1c1c4a9832d08ca)))) (q (q (q (w 0x1f6c0f983ef149a 0x16ca281c7b910d2 0x45c26f866b097e 0x245446984ff1526) (w 0x914480864b0cae 0x278c47888af0482 0x293438589490e0e 0x141e3dc886903e6)) (q (w 0x24041f18f690bc1 0x220c32c8a790eb6 0xb3c16882870a0e 0x343469b846b08e2) (w 0x254c50d85031182 0xcb41f78a4d0e0e 0x21a43dc82ef03e6 0x3abc708432d8fb6))) (q (q (w 0x207410289171d62 0xd1c32d8a7919fa 0x238419687db10d2 0x6240d743ef83de) (w 0x3c6c40e8205188e 0x1c1c36183ef1106 0x7bc47087db077a 0x269a238c869065a)) (q (w 0x26bc2208dc304da 0x10ea136c49d040a 0x2bd403b8a33022a 0x43c24e89a70ada) (w 0x9b6479826d103a 0x2bdc062840d1b8d 0x23cc24e88611626 0x2f1419681ef11c2))))) (q (q (q (q (w 0x230473b826d0877 0x12743ed810f08e2 0x9b60f788e1065a 0x238473b849d0875) (w 0x269a21dc32d03de 0xcb424e843b04fa 0x9b417381ef11c2 0x10ee7a1856c84fb)) (q (w 0x220a238c1ef11c2 0x1c1c36183ef1e36 0x82c40e87fb1642 0x9f44608471040a) (w 0x127413682e7122e 0x7bc470810f10d2 0x234a136c32d0fb6 0x1b0c67e8e2d0b8e))) (q (q (w 0x9b4487898d0e0e 0x9f63ed810f10d2 0x3ac444181af188d 0x43c43482f10306) (w 0x6be0c48c468307 0x8140c18b43039a 0x243c196827d103a 0x60e0f788e104da)) (q (w 0x26bc03b86251039 0xdbc21388611106 0xbc40c188c1091a 0x2384434826d121e) (w 0x10d419687db03de 0x3d520c1cded0fb6 0x245a0f7cb310a26 0x2eec0b286950752)))) (q (q (q (w 0x119424b8455083a 0x7bc56685671182 0x1cbc03e83ab0ff6 0x23c4101881d04ca) (w 0x8343dc8847115e 0x43c0c188f3176a 0xdc05c426d90d2 0x1a9c1478225055a)) (q (w 0x2e600186910dc2 0x8407181690d62 0x29ec34a8a170e1a 0x245c1d483bb1346) (w 0x5ac1368af707f2 0x20743dc807d05de 0xeac101820d0ff6 0x23cc4578847176a))) (q (q (w 0x17240c1814510d2 0x2e20b5c10f1bda 0x64c01080e302d2 0x1f448489a30d2a) (w 0x14bc61740b985e2 0x6246e28d3716da 0x20741018bbf1622 0x1c344a986b10172)) (q (w 0x1ee431e83a90e0e 0x153c1fc82710ff6 0x23cc457884715ee 0x37b42e48183028a) (w 0x5ac48782f1021e 0x39f4623891710d2 0x2e420380bc82d3 0x1c1c38689530d62)))))) (q (q (q (q (q (w 0x1de431e83a90c02 0x207459387fb00fa 0x1ee4101820908ca 0x5a44d6856b0ace) (w 0x22bc42389171cfa 0x37b42e4814511e2 0x23cc0c181ef021e 0x21a40b5890f05e2)) (q (w 0x14f42a383868173 0x22bc42384730c0e 0xbc405c88e111e2 0xc4550416990d2) (w 0x260c01c8097007a 0x25f45f68bc50e9e 0x109c0c188f3176e 0x1c4431e416b9bda))) (q (q (w 0x11942b08751122e 0x2e408788e110d2 0x185c46941938a7a 0x2e5c25984a3044b) (w 0x20f43a7826d87be 0x365c5898edb00ee 0x43c0b5819310c2 0x23041b788831bda)) (q (w 0x12ec0ed416b82d2 0x2a5c1b084a7092a 0x226c4fa8bb9122a 0x2e408788e111e6) (w 0x23041b788831bda 0xd5c35641db82d2 0x240401388d3048a 0x25f41f983f1099e)))) (q (q (q (w 0x1bdc1ee8193107a 0x24fc550845f197e 0x2e447088f30be6 0x109c43482f10306) (w 0x23041b788831bda 0x2c4a013c1db02d2 0x31c41e874f04da 0x9c03b80970122)) (q (w 0xdbc44181db02d6 0x37b408781691182 0x2c4c4c88822804f 0x109c20983d10912) (w 0x5a66238ded11e6 0x1cbc29e846918c9 0x230404588750c0e 0x1fec623817f02d2))) (q (q (w 0x23c44578847004e 0x17dc05c810f11c2 0x58a013c86905e2 0x1a7c0d64169834a) (w 0x56c2e580bf02d7 0x31aa0c9c207020a 0xf7401680710086 0xe420b80d901b6)) (q (w 0x2f12016c20711e6 0x23840878e0f0a7a 0x196444140438172 0x1c441de836100e3) (w 0x234c08780430ea2 0x245473b848f0cae 0x38473e857c834b 0x234c17482ed18c6))))) (q (q (q (q (w 0x238443489c9034a 0x1dc213865f021e 0xd845e2853d10c2 0x1d3c06e836f1106) (w 0x243c05c8e771b2e 0x1b8a06ecded004e 0x1dfc41e86f70326 0x19e406e8a970546)) (q (w 0x21842138d970e9e 0x60c05c88f31cee 0x376013890f1bda 0x9144698123131d) (w 0x3fc29d88830966 0x238443480070316 0xa1c48080b9021e 0x64e6f68a970bc2))) (q (q (w 0x58419f82bb0059 0x243426682070a1a 0x23cc29d86e30a72 0xb60c180390172) (w 0x1a2c1dc86610abd 0xea43ca87070e8e 0x1fec36286c30a8e 0xb40b2817f0372)) (q (w 0x176c2f181930e9e 0x43c4708e9d0bc2 0x374460808b0172 0x37b454b871710d2) (w 0x311c48b8027121e 0xf8c52d88d2805b 0x594299878d07be 0x22c0c1810f11e6)))) (q (q (q (w 0x2a5c38b890110d2 0x1074013890f1bda 0xb4c2c386e88327 0x27c420d82870b52) (w 0x196c52e8361048a 0x136443484ef14f2 0x6960c188f30a1a 0x196c5d08baf13e1)) (q (w 0x240447981a507da 0x27bc5e041a58e9e 0xf8c27c84db1a96 0x16bc2c841db8116) (w 0x158411e850108ce 0x1a6c5a787130a7e 0xbb45878a470a0a 0x21d43a38a3505d2))) (q (q (w 0x11643978a1b0e22 0x238447888af108e 0x37b42e480b9021e 0x692136c8690116) (w 0x23cc52e84b30082 0x1d7413641a58306 0x69427783df08b2 0x64c0ed88d30a1a)) (q (w 0x39f4016841d085a 0x23844798917188e 0x17240c180b9021e 0x21a406e88c10116) (w 0x37b454b87171202 0x1382016c027121e 0x1d3a0c9c3e309f2 0x234c09a812b1ce6))))))) (q (q (q (q (q (q (w 0x1b1c4ee8c470326 0x2a5c016810d1c5a 0x43c47081831202 0x3744608ded0172) (w 0x89c333402d90d2 0xef45e6832905d2 0x211c1b08b1f0772 0xb42c6808b004e)) (q (w 0x141438386c71292 0x21a471686c30e8e 0x43c06e88c111c2 0x1c601680710172) (w 0x1964441812314c9 0xb6016858d00e2 0x59450d8bab1219 0x13e42b18b370e8e))) (q (q (w 0x238425584af11a6 0x1e4c23280b9021e 0x123c460808b11e6 0x21a4013890f005a) (w 0x107429e8b7280e3 0x190206ec53b0a6e 0x6e43fd86c30a8e 0x1c406e816502fe)) (q (w 0x23040458917188e 0x21a40168465091e 0x243c05c810f11c2 0x38ec29a402d804e) (w 0x2d54361841d0e8e 0x1c606e81650372 0x22bc2a385410cf5 0x6966f685c911e2)))) (q (q (q (w 0xea459081970775 0x1c1c3a381a50abe 0x1fec36286c30d82 0x211c0b2817f0372) (w 0x43c47088f1115e 0x27d448b837b0172 0x2c3a0cbc02d122a 0x285c38e8db9064a)) (q (w 0x15641d484b909aa 0x23c445788470ff6 0x245c05c810f10d2 0x76e47981830a3a) (w 0x1a7c464804106e5 0x91471381db040e 0x14743258901152e 0x11b40cb8537163a))) (q (q (w 0x23cc045807108ce 0x6d408788e110d2 0x37b44fa864f1106 0xb448a81830172) (w 0x2e5a0cbc027121e 0x23042478d97107a 0x37b4013890f032e 0x65e016891513ea)) (q (w 0x1d3c1ef84b30449 0x21846cb8b1300ee 0x220c087848f1cee 0xb448a8ded0c9e) (w 0x65c2518027121e 0x185c1f18b82804f 0x193c441810f14ee 0x65c251802d122a))))) (q (q (q (q (w 0x21a401388c10116 0x29ec0108ea8804f 0x1a1450b89a30d2a 0x9943a885610a8e) (w 0x245c016c07d05de 0x23c4457884706f6 0x2e408788e110d2 0x311c23280270f72)) (q (w 0x15241578986832f 0x1304341843d0bd6 0x2c341148aab080a 0x76e03e82ef08fa) (w 0x211c48b8e7d0059 0x238408780270f72 0x22bc47888690172 0x7d45e986e2805b))) (q (q (w 0x2cf454b85990b46 0x2b46cf85e10bbe 0x109c6cb8b131276 0x243c0168e9110c2) (w 0x9943a8877903b6 0x23cc47888af108e 0x2e408788e110d2 0x172401387b9036a)) (q (w 0x2862013c1971bda 0x60c1008c411d5a 0x35d2016c027103a 0xea444d87fb03f6) (w 0x20740c1839b073e 0x2c0470840ad804e 0x19cc44d8a531412 0x9c40e818303f6)))) (q (q (q (w 0x1fbc3dc4197922e 0x151c2b0802d0ea2 0x238443481970ff6 0x245c23280b9021e) (w 0x24520edc917015a 0x12cc12588d30086 0x7043a78ad30dc6 0x2efc21388611b2e)) (q (w 0x8a4748890f10c6 0x1c3c4da8ded0ac2 0xb43dc82ef0776 0x60c087886911e6) (w 0x2b40ed8027103a 0x23840cb87fb0a8e 0x1d9a013c9170172 0xb613984030cc6))) (q (q (w 0x10e3b786890bfd 0x25ba056c02f1311 0x60426240b982e2 0x5c6013874f1826) (w 0x9c0b880a50159 0x145b440ad9bda 0x2b44798027030a 0x3d4c4938ec0815b)) (q (w 0x13144f8839b06a2 0x2c08688f317be 0x43c41e80270536 0x37b400280ad103a) (w 0x5c6182890e815b 0x60e01780291311 0x60c3a78c131b05 0x2b601380ad1bda)))))) (q (q (q (q (q (w 0x32a20cbc3650699 0x13fc2da41db8b42 0xeec1738d2683eb 0x20740dc86c30e0e) (w 0xa747a980770382 0x9c11982310762 0x66c1cd816503a6 0x8446e8820e844b)) (q (w 0x349c29883050c0a 0x6c43b48ca10886 0xa740cd88f3152e 0x7bc0af4229804e) (w 0x844107833d0686 0x262468e8c6b0046 0x349c0c1825b0582 0x8940cd88f3107a))) (q (q (w 0x6241148027053a 0xc4470681ba8337 0xa74262807705be 0x8960918ded15fa) (w 0x1d1c1dd80430ac1 0x2f7c62340438e0e 0xc0463542299bda 0x226a136c02705fa)) (q (w 0x43c01382cd1516 0x96407f427386c2 0x1674230425984ae 0x1dc313427d85c6) (w 0x47c56942ad804e 0x1bea15dcded06de 0x220c171c99f06c2 0x131411f82590622)))) (q (q (q (w 0xa74693839b05be 0x9c6f6810f1a06 0x13645398915188e 0x264112881c84b3) (w 0x3f406e88831d22 0xaec3a788c11dca 0xb7c1cc802b066e 0xa744d98d2700ee)) (q (w 0x234c6238d031362 0x37b408788f304b2 0x11cc0b840dd804e 0x5c622880271d22) (w 0x245c38786830d41 0xc1448783bb105e 0x374173810f004e 0xb0424342258736))) (q (q (w 0x286c6c88a1284b3 0x1dc41780430bc6 0x17dc12c8c6b1ea6 0xb9c6f6810f004e) (w 0x5c411282c10736 0x394c2b0422581ba 0x31ac4da83ad122e 0x243c3cb83030e1e)) (q (w 0x43c0138171044a 0x89606e82c10736 0x20f426283370575 0x109c6508a9706ea) (w 0x37b414e82251182 0x6ac0214225804e 0xe844878c7f1182 0x9b43848b390f72))))) (q (q (q (q (w 0x374173810f11e6 0x2f7c41e81650722 0xa741128bc3103a 0x692021c0271bda) (w 0x11540f284f70866 0x1dc3dc88c11d22 0x8fc4c48d1d119e 0x1b2434e89bb069e)) (q (w 0x220c0918b650d8e 0x43c26c8043062e 0x20f40b28c0706f6 0x2f0c40e83910622) (w 0x2f7c0bf87fb053a 0x10e0138ded044a 0x160c2a283fb0349 0xdec08781e516ee))) (q (q (w 0xa745e1881d02ca 0x8945ef817f0ff6 0x3740b880271bda 0x245428b815e82e3) (w 0x947b586930fb6 0x9c3dc8d1d047e 0x2b41738ded021e 0xfc40548462834b)) (q (w 0x69444141ab884e 0x9b418b83350672 0x6ac46081710f72 0xc4440e804311a6) (w 0x2f7c1c88bc3107a 0x37b4013829d044a 0x226a021cc4701ba 0x9f430840dd9676)))) (q (q (q (w 0x6961f48c0882e3 0x1d1c27087710ac5 0x6ae36386c313ba 0x29920f2c25b1a39) (w 0x19f457c42258b1a 0x2c443dc87db154e 0xff44608a0f1336 0x1b0c4a48a45055a)) (q (w 0x1c1c385870d00ee 0x168413983611312 0x10c470864b122a 0x245c056890f044a) (w 0x220c62380270362 0x45c3ed42598cb2 0x1be45078c870696 0xef46fe8707103a))) (q (q (w 0xb9c0b2831106c2 0x340c5ef8391180e 0x2b402188e1021e 0x1752136c027053a) (w 0x207450881cf014a 0x9c0b2819b16ca 0xb7a056c0ad021e 0x2dbc635870903b6)) (q (w 0x1c1c36180ad098a 0x220c136891704e6 0x192c32c847b122a 0x89401388f3053a) (w 0x2b66f680dd04b2 0x2a5c06ec1b1188d 0x125c0edc027015a 0x8966f6804311c2)))))))) (q (q (q (q (q (w 0x382212cc1db1bd9 0x6745ef426d8a62 0x19720cec26d0346 0x159c287826d8a3e) (w 0x311c6508e27033a 0x2a5c02188e104b2 0x9c6f68347015a 0x3384136419d844a)) (q (w 0x10c47088f3137a 0x8941e88347015a 0x2a5c6f680dd033a 0x207206ec027015a) (w 0x10743dc8119035e 0x2304232849d02ca 0x108c2b385370a6a 0xf7432e850b0956))) (q (q (w 0x197c57b81db0e2e 0x10c470810f11e6 0x37b41a380ad152e 0x1fc1fe411981ba) (w 0x83410187b9103a 0x1b34166835f0fb6 0x1194229872f0e22 0x23042b3856b07c6)) (q (w 0x110c613841d15e6 0x2bdc14e8ca114ee 0x240408788f313ea 0x37b41a380ad152e) (w 0x46448a80dd004e 0x300206ec04311c2 0x18142b6410f8c06 0x13142d385310336)))) (q (q (q (w 0x93c6848d1b0722 0x328414e81b10bde 0x23cc6f68c470ed2 0x2a5c02188e1004e) (w 0x9e06e8883015a 0x38aa021c98108ad 0x19c43eb40ad8ca6 0x1a7473840dd8fbe)) (q (w 0x66e32880268233 0x36545c48c8b0f85 0x6be61b8b60833b 0x76e7578cf11e31) (w 0x2f1a112c649004d 0x1f447408ac702ea 0x3d843e14259974a 0x9c56d87c884db))) (q (q (w 0x1f7c12c866f04da 0x6bc58087c301ee 0x74c0e58ba503b6 0x2b1c3e88e8102ea) (w 0x2e947408ac7033a 0x9a0cec7d103a6 0x1fc43941af8ca6 0x1fc46141db8f4a)) (q (w 0x29b445b42598f76 0x236c43b87af11be 0x2dc2136c76510ba 0x30ec46d88df0b56) (w 0x45c440427391c6 0x11d4597427d8fb2 0x31f448642ad87c6 0x9ac16843178312))))) (q (q (q (q (w 0x1b1c34e82411a9a 0x27fa120c6c90a2a 0x114444087b70102 0x35f408980ac84d7) (w 0x24141798d408227 0x117a192c07d1226 0x170c30943298916 0xd463108224865b)) (q (w 0x176c2ee841d0bf1 0x9ae13588be86af 0x25ba1b9c07f1d75 0x11dc5364387830e) (w 0xec63298dec873f 0xfb61f880a91542 0x242a1f7c37510d5 0x9c54b86751942))) (q (q (w 0x18e031894b0caa 0x2d943638119003d 0x5fc40f83e50246 0x221455081650312) (w 0x235411f83a10233 0x382c01980a907da 0x18e1f780630eda 0x5940db8189103d)) (q (w 0x2ac0dd881e8743 0xe841cc43fb80ee 0xeec19b87070d86 0xb8455e82e719fe) (w 0xb9c6d443378736 0x1b1c0c589a30d3a 0x2a41fd876d103e 0xcdc03b80a30156)))) (q (q (q (w 0xe541b7839b110a 0x8fc1b78118866f 0xcc0c58b8505b2 0x2fa419b83ed11aa) (w 0x2e141b782d907de 0xb9208cc3370316 0x62c08c8e0b170e 0xaec1cc4119866e)) (q (w 0x1db40c58bdd0466 0xcde55f87030152 0x195c08c812311a9 0xebc40f828307ca) (w 0x33fc4428a150582 0xe645b7831d1826 0x1c005818b180e 0x2a41164119866e))) (q (q (w 0x33fc1608abd1b1a 0x46419b8b6f072a 0x2352031c11900c6 0x1bc408cc12315ba) (w 0x17c38487bb1222 0x230c17282df011e 0xe541cd839900c6 0x23dc5b789ab103e)) (w 0x18ecb05110a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,8412526041763293757582),(7,1026919682631073939),(8,657604719695413264),(10,56219515116004345651650585),(11,14362787926),(12,1188999232510689289),(14,71946777681974904163101240706308759581),(15,1917106),(19,1982578),(22,277330306792439746886575341625),(26,1008920128266493985),(29,1425454),(30,7859263322892843270280),(31,68915745429563624255717533),(33,34155991682703462462791694),(34,4564077006535383658608659358941318),(35,557135888315051691075982991500),(39,9150666050926625734753),(43,517519691585273118271856623762),(44,72846193135295276053045387),(49,9150517408498885935224),(50,6957173539756478022558477596229657),(52,8412728726285708370065),(53,85772108693537),(56,63472184558449734371762190),(60,932341891634372743),(61,87421711753366),(68,8892357587952532553888),(86,14429650968),(92,788217906391654539),(96,100067303481398),(97,4624926718781908451817054773846159),(100,131953543487662),(102,66498631664601462463430801),(110,15704719384),(111,7674777888649368551563),(112,36574286124867380379582496),(115,465561775529117575319551556915063255744546),(116,8966135548799899549850),(117,34457485285851971472023562),(118,614072667604566413065298436216),(119,116560246309013),(127,1035928528602734689),(131,819742001720664094),(133,91278068836016347458822161),(135,72846525437937515333279914),(137,6715326495137976279063),(140,614091709182268431167991832599),(143,1089987120515678387),(152,968376734893416593),(159,14362001441),(168,12214755382),(170,7464674484083645453358037196857361),(180,547234786147519752868272906376),(181,68916151136325609156935820),(182,1271282688770091462077457424766480533688680471),(184,72845455409661261185933454),(187,510087819961685794521800114310),(188,133605428011155),(193,1058448728514551943),(199,4929207434422451005105035929567367),(201,103367622153040725921095702),(203,11437526291493953937430),(204,1917111),(205,1892466),(206,123155503128600),(210,1085494517682487497),(211,8892357580805170086086),(213,710640149700285549333606301718),(215,1761394),(216,1080993118353318063),(222,10551893420373029634070),(227,6899802946929194852494),(234,711654511353274393),(235,10551749296388726538257),(237,7600878292668978028559),(238,1072082975572320985181528924174),(240,255044967790932804961032200217),(242,8671010148973494280327),(245,247725469376651278),(247,1089996469250498713),(250,12618117929805699014681),(270,91819019944070),(271,94018043199622),(272,98416089710726),(273,124804368777350),(274,2039922),(275,277330306866150144393750085666),(276,133053524861082),(277,92918531571846),(278,95117554827398),(279,99515601338502),(286,194621209395299),(288,86743637538542289527496718),(291,1035941176475836487),(293,75264524660125465249964237),(294,511841506800300719987525046715560516452374),(295,1085468127255675049),(296,92919940833326),(298,1523895),(300,9150512881256066441231),(302,6457076578413041164321),(303,1035927981128999046),(304,124528251687765581783891993),(305,95662813470735),(306,1072086299601811589398001868817),(307,932325396946477086),(308,36574286156395326617550880),(309,39881505337842623694847602782835703855),(310,4868347825001918953402195382108247),(311,16107626608),(312,123708548259985),(313,5030631862445970836595770831593519),(318,8855256894083166822423),(320,2213861508018545573910),(321,8486322025807343861928),(322,4169211884478937686041),(327,10994736881380184383498),(329,1085463729074856075),(330,71032878224385271357874344),(337,8670987639222433071242),(338,1053937981860438154),(339,72846451641941377930354847),(342,255044967790932804960025493521),(344,788217356300263559),(345,6715331001493094449206),(346,1445740694684819478),(347,33615875857147258226051416261281351975910085296162),(349,1089984921358196890),(350,277330306866150144393750110242),(351,1058470170803470504),(353,56523997470041351514079371),(354,62871116326989076771250312),(356,130302598029450),(358,11806974655902626807840),(362,8855473096552094556231),(369,4464382312055279239200),(378,4543650976843788991229304192106526),(379,1058466872469971101),(387,8892357563211104788625),(390,12986944724889504055321),(394,11289920815357093109778),(395,8929188013058972672159),(396,62569253788949747051257990),(398,5030639277088446153065438007877752),(401,1089971177462849682),(402,4868347794773201938262183125368849),(404,1085491219147604110),(405,103366957998188231465033759),(406,8892393607402762928297),(407,936862535436583047),(408,1116994974383554617),(410,102816753819818),(413,1103511113872875695),(415,7969808679346279465096),(418,846820507706706249576388157522),(424,136895842115635),(425,842273747041992855),(427,584378731272890501937238499342),(433,164713282704414588596787910232872816140298),(439,1695927),(440,824256599686324359),(441,100949475365900790123454481),(442,1040445325121503367),(443,1121522215793639576),(451,96218006151307),(462,2040042),(463,34155954825249060334985233),(465,12483739702),(466,4612194978515621511185),(469,1085492869622636697),(472,1917143),(475,1441214007192518703),(479,102266796138550),(486,1026944423991386257),(487,14794739153262386675778),(496,130568453148416927244681254),(498,1116978477548183583),(499,1544765462204956694),(501,93469830922286),(507,1049465171377447046),(511,1094476972153380953),(512,297137347494756763937762803746),(514,279801350429790208583092281358),(517,73148682898672905106964619),(519,34155991763778153507840032),(521,8670996649171406512285),(522,3800299525401533997073),(524,1080993118353334442),(527,1486246156249423882),(528,9187564042676491460815),(533,8412683688093565460615),(535,134706483388570),(541,1085491219214500000),(543,113813212414094),(544,936862535235395729),(545,129207784546474),(546,1085495068377850032),(547,1058470171273437386),(548,130307833176253),(549,8892172917275381571719),(551,968361341193633816),(555,12322933991431280402446),(557,15705309280),(567,136351656902713),(572,102815008735247),(573,1085494515534741673),(576,1085492868750647503),(577,103375628089502813068115986),(578,1026944424327389391),(584,1085492869623087313),(585,1026944424327389329),(591,1008923428546789520),(596,1522279351851835410),(609,8744783628215493673102),(610,1058448728716075162),(612,7261716728910819203424703360581662),(616,36574175475925384050245657),(617,100949475365906288218857546),(619,73752592536779443454320793),(627,1058471271187734682),(630,896316391606640786),(635,3579060206902842753046),(642,12987052816778052313120),(646,1026940026482163865),(648,123155906756641),(650,3481903),(656,2213825479221526609934),(657,9187491972433707212945),(658,9150427321111833264248),(659,554661820739554943553971159065),(661,9150598488137598763160),(671,8276094665860160089353458796740640),(690,616567288136508743590943850657),(698,1094503917571096746),(699,15705358563),(700,1859799),(714,108202698242195238399959087),(717,846820506821127387566534443087),(726,87971601817742),(727,2454431560583041301546289728946210),(728,1058471271925932171),(731,132505983983792),(732,7637789809514732667014),(734,34156139261164601313984526),(738,1053955575053140115),(744,711647914283884559),(745,255041945144283810672975011862),(756,1540347081171591238),(757,307042076882487431396084695084),(760,1013430875927584921),(761,129206509445262),(762,131957301805228),(764,51684530623402246461054990),(765,34156139369260888915304480),(772,16175112400),(773,123155772473377),(779,26297162157928485549760526),(782,93696068076206599713513494),(785,4169450592850904563729),(786,247724369865023502),(794,9150675030637351862389),(798,11806479219253095694365),(799,871584749322576784880501506073),(801,136355885498548),(802,4464580488031405129753),(803,136355885252797),(822,8670987616130876784779),(828,129206509035667),(831,1058448728514207819),(835,108505704541429080116363312),(838,11843201539279130247199),(839,8486466158039661658246),(841,4464359791308229099552),(842,2213820975621899239441),(843,14942159955973048975366),(844,15089733908562725388294),(845,15089887040847405711394),(846,3449143),(847,125359158263965),(849,3547439),(850,412453301866889118076855437401900301148174),(852,2203913),(853,4464630027627306311705),(854,29319661111355401872654367),(855,3350797),(857,3514641),(858,3547409),(859,3514649),(861,1396146123604959254),(862,1035951070201561121),(863,188022327369750),(865,3383583),(869,3514655),(870,3547423),(871,842268247806033966),(872,14647165183078376472610),(873,927828394523099279),(874,132506990485703),(875,1116992773749678110),(876,120960171851915),(877,1117024661197946937),(878,12987052816778589241376),(879,11031603344631304355874),(881,1008918480274292890),(885,4169216388078565064718),(887,100952906554882888905129998),(888,4169319978016350322705),(889,827011653689239581708784320526),(891,1058471271321952460),(892,3383607),(896,3547447),(898,80273610948675),(900,8892357563211104788655),(904,3547457),(906,596756014607177867081553363110),(907,132506923581645),(908,9187505493128194007185),(909,2908499),(911,15052993570294320398402),(912,69518990660566599514447894),(917,8892118861434395500689),(918,3514703),(920,3187027),(922,711649014735487006),(924,129207717478605),(925,61056435924611024069853206),(927,13208413754460270772294),(929,131949717233711),(930,1035908187906162790),(932,8265069173412978876431),(934,2040035),(937,1080944184179867760),(938,125909115060257),(939,1080993118353596618),(943,257522661221303457866307723295),(946,1080987069696835665),(948,1062978719843836079),(950,1116972981198831736),(953,15436562534),(954,932347387246100614),(957,5030631862445306618670890688569376),(958,1080965627274182828),(961,1085481323139948679),(962,74962293200719307437859016),(966,23879015370781403396653070),(967,1026919683100868776),(968,1441184320109936669),(969,1085492868750647441),(972,7896026202252887867535),(976,842272098311438490),(977,8855364983772758269967),(979,12483428368),(982,932341340871843987),(984,8892344039765488967711),(994,1035945575932190859),(996,12483493912),(1009,8633918497494601515146),(1010,2066251526631850197006),(1016,1008892084880678937),(1018,126454307012669),(1020,11806997156850347401248),(1022,15705161806),(1025,927828394858102817),(1026,1441220603456782365),(1028,133053390503966),(1034,125904685858849),(1036,128655343992862),(1041,8855495625551522644155),(1042,238048294338592),(1044,450658537199416747288189943862),(1046,837749804301860922),(1048,927821796849270862),(1049,851283145722814619),(1050,72846193360505497414140073),(1051,1008886590141939808),(1053,125903880405126),(1055,12483526717),(1056,34153888569210582989979662),(1058,1035951623716331725),(1060,554653356045023658538445258774),(1062,1085496168627699916),(1064,98967590600828),(1066,1058448728715944075),(1068,1099011915513290899),(1069,34154220687175000105730080),(1071,125359158403281),(1072,129206576603278),(1074,1085495067505189009),(1075,133604220297363),(1078,15704965174),(1082,8782530970267750493429418411950111),(1094,8265105217604838694970),(1096,1523813),(1097,102266662387880),(1099,15704998013),(1118,4464382312055279190038),(1123,932332544376094855),(1126,1121528812326477993),(1127,7637758287067730985106),(1134,1053965465220816927),(1140,1035926881885814886),(1149,123153624080415),(1156,11142342353119804121105),(1158,1089988771125084306),(1165,13429788191944845393964),(1166,842273747377578119),(1167,12322934001327489499206),(1168,72846451646456524242100439),(1169,15705219283),(1170,100616522227758),(1172,3383655),(1173,2629919),(1174,1026934524829876363),(1175,36572035410396463296200718),(1176,9150621011627119288416),(1177,9150621011629736509529),(1178,69518842983037269615321177),(1179,26297162157928486757777430),(1180,871584749913088801011032358944),(1182,103366643605651),(1184,128657893105695),(1185,2941215),(1186,824246153520504977),(1187,1026944420837302426),(1188,3449209),(1189,8486434621845811880075),(1190,8117283551094550700171),(1191,96767157788718),(1192,1049465170840576134),(1193,3383599),(1194,8301958157414907936913),(1195,8670987641968527491206),(1196,36574286124867380446691360),(1197,299615645461932311582263738393),(1198,36574286124865180886564896),(1199,1585320401054597151),(1200,788217356233130129),(1201,2892063),(1202,1085496168627806416),(1203,9150670557827942711496),(1204,1896081971361808440),(1205,36573843430029008950460454),(1206,824246703410593939),(1207,788217906391629963),(1208,12483526684),(1209,102816283967647),(1210,4464634531776756580384),(1211,3481959),(1212,2629935),(1213,8375664084311025746090),(1214,129207381934287),(1215,1026940026280878283),(1218,1058469621786099919),(1219,279803767063804708592002768913),(1220,1058448728514674830),(1221,11142297321521979711530),(1222,1441214006924009504),(1223,14206428078128464511811598),(1225,932333094467477639),(1226,123155906691105),(1227,124523824041332732282142752),(1228,1094477525801844870),(1229,1013406134097330321),(1230,7932924206644854997131),(1231,1396182408629731366),(1232,14508844018487257410519054),(1233,2213825479221526577166),(1234,1013424278857834649),(1235,1085491219751624864),(1236,932341340871843994),(1237,8412557569709665673355),(1238,1026944424863801489),(1239,1013423729169129617),(1240,1058448728581857422),(1241,1089988770118361227),(1242,3514721),(1243,1094492918763610251),(1244,1445708812874547232),(1245,3481935),(1247,24181431311148993462222862),(1248,1292586425543950368),(1249,114363102478471),(1250,80273610948732),(1251,1026944424931369167),(1253,932356186829086879),(1254,7822338331537795268742),(1255,544988887400284185),(1256,36574286156372784414244886),(1257,4464634531777025081376),(1258,2629943),(1259,2029358041783033077782),(1260,26599578080273431238426646),(1261,195611453197918226425913270294),(1262,3449175),(1263,2810143),(1264,26599578080260235488083990),(1265,3383639),(1266,3088727),(1267,10588822942266880737311),(1268,151046518514938761147261861910),(1269,1292563332980850710),(1270,819735405792378934),(1272,8929066404872709161106),(1273,8670987630975357657242),(1274,2039994),(1275,9150593984536427307062),(1276,279805582297415733729571758112),(1277,1117015865104793657),(1278,113810192195723),(1280,131953543487632),(1281,963869287847886934),(1282,14315123807345938333762),(1283,720663362091032723),(1284,842261101920067731),(1285,1080993118353481875),(1286,102815008735374),(1288,842269348257251467),(1289,1062978718233223343),(1290,932341340804694166),(1291,2213825487468333629454),(1293,3383631),(1294,6973693518111768363158),(1295,911198830801286066893874798640),(1296,8671005660219488985288),(1297,87421711753358),(1298,8670920076980946944147),(1299,26599578080260235488075790),(1300,15089999657227509891106),(1301,1026944422649266333),(1302,1089992070465749194),(1303,128653330300989),(1304,13208413754460270542886),(1305,2066251526631850164238),(1307,1085491218744606873),(1308,842269899086766219),(1309,1013396787845799966),(1310,14508844000472858901004302),(1311,9150670557278186627245),(1312,1117018616703426774),(1313,1026944424058880160),(1314,3481969),(1316,129206173802669),(1317,1040445877024710791),(1318,1441182670238515217),(1319,8412728721887661858961),(1320,68917073653673829418016798),(1322,136351858475181),(1323,1053957775351300234),(1324,616566985831280376637992591560),(1327,103366643761203),(1328,129207784521771),(1329,299615645461887276137289482254),(1331,38219483505848382429570116017480400910),(1332,102816753819802),(1333,16624574905800796888285198),(1335,13872496542762679066649),(1336,226512079290400),(1338,136355750281302),(1341,2213825487468602064910),(1342,114363102060679),(1343,1008893738108371040),(1344,1058449279075696686),(1345,1916979),(1346,819742003264143393),(1347,123709554950301),(1348,136349642858551),(1350,120960373448863),(1351,972895731106103367),(1353,13872496542762075086873),(1354,13208332681418425950255),(1355,16242229475),(1356,60149335686491133622616095),(1357,968384981230633102),(1358,129207784136843),(1359,7261716728910819167369514036420638),(1360,129206509420686),(1361,72846488503903778604712080),(1362,129207784038539),(1364,11806461172968749006865),(1366,932356185352691847),(1368,118211057508499),(1369,1053955573241077907),(1370,34154183771167204275593238),(1371,2213861520664204410902),(1372,120960373448851),(1373,1022573837773095336522956595222),(1374,103915594293390),(1375,96218677321870),(1376,123709018054801),(1377,788221204657979531),(1378,15705006261),(1380,1085497268072218825),(1381,71031291808897980798419078),(1382,1085491220020134095),(1383,4543710409148386094868209466605594),(1384,720663361620656174),(1385,129206710821018),(1386,255044967754003262176997064721),(1387,129207046324394),(1388,131951059410991),(1390,133605092835482),(1391,1360149213027319846),(1392,3449191),(1393,1040449725315760270),(1394,73450914353572713774268550),(1395,1026944424930910353),(1396,936862535503962271),(1397,968388282987135177),(1398,1035919732711039073),(1399,7464753749122787689680939686420494),(1400,128658296512614),(1403,125359426871496),(1405,1085491219147604166),(1406,8412557567510642303118),(1407,5903674260600472608903),(1408,87971601817735),(1409,1589839395790716960),(1410,1094477526070542490),(1411,10469924892),(1412,8486186851289478258712),(1413,1013397337668722827),(1414,12987016787981636993041),(1415,14905419600110645796898),(1416,1013412731167121555),(1417,129206576603334),(1418,12986944727638752886809),(1419,2066283061725987340310),(1420,36574175471422334782791712),(1421,34155733468823775514845216),(1423,16926990841650492131688462),(1424,1441220603993653277),(1425,103366643826847),(1426,8670992143371883397274),(1429,34155733486843123370377230),(1430,1544788004408262688),(1431,29319698144468883111936022),(1432,1026944424662892697),(1433,6752323580377926148246),(1434,15705350269),(1435,29319698112917294823981070),(1436,8929070911221921120426),(1439,6973639401789924311054),(1440,129207784300683),(1442,29319698112943136233275424),(1443,1396214294534086678),(1444,36572035410387666330664985),(1445,74962403921718345767469234),(1446,8966176068551893532811),(1447,122408351372412926619615298),(1448,13097638680886774136866),(1450,24181431311140196295327758),(1451,34155069322960886986653713),(1452,115462278439071),(1454,8412728728487885799577),(1455,1585320401323098143),(1456,716158662482206859),(1457,3514711),(1458,10551929453568162258970),(1459,797232803033186448),(1461,132506721067057),(1462,1013410532143874201),(1463,102816485294234),(1466,10551785325185745502233),(1468,115462278439051),(1469,11437373169657520209951),(1470,4464580488581496635424),(1471,1080993118353481932),(1472,63475173277808086433841299),(1474,792729753094414482),(1477,120959836577951),(1478,819754099772031030),(1479,299605367821352953635194265625),(1480,1932097572362125344),(1481,127243907144476693860114454),(1482,4381495706021261461097490666356870),(1483,133055001518234),(1484,129206508904529),(1485,14764630091),(1486,4169432579003828797472),(1487,1441205211099496473),(1489,819738701575143457),(1490,123155504037921),(1491,175933739171872),(1492,467997858884264306003884032134),(1494,103375628089503363965288518),(1495,130305953980587),(1496,9777071615334374522886),(1497,4868332964280395761704454691864623),(1498,1085492869622661273),(1500,8670996659617236730030),(1501,1026935627563204762),(1502,1090000317541171405),(1504,12618036865563303231567),(1505,103366643761311),(1509,1292580927314640918),(1511,1089994819244777677),(1512,1117015867454570701),(1513,1026931779137937562),(1514,1040445877025063113),(1516,10551929453568162258958),(1517,792729753027223687),(1518,1094477525197996179),(1519,1058449279075868826),(1521,932356186829086859),(1522,1085463729074946190),(1523,87421443268750),(1524,8486322025257252274310),(1525,896312544523829383),(1526,14765605011),(1527,1013412731167154318),(1530,8412728728488221335697),(1532,29319698112943136232964110),(1533,1013430876330262673),(1534,1094478076094660755),(1535,109413622153383),(1536,8597218666330316988586),(1537,7637771781922016583734),(1538,1040428282691272873),(1541,846779545021571226),(1542,118208171499662),(1543,103915862720668),(1545,98416425255046),(1546,118208238706835),(1547,842260552030011537),(1548,8929066404873044705419),(1549,788210208669253766),(1550,8892339564757392293904),(1551,131957301944492),(1552,968376734960574611),(1553,102816485187731),(1554,1026934528051200142),(1555,129207784562858),(1558,131957301805245),(1560,116009148244110),(1563,963870386017198219),(1565,8486511180284925698087),(1566,1085496166949920910),(1567,68917073748281311054004381),(1568,87421443252359),(1569,16107651184),(1570,13825949774),(1571,1982650),(1572,711647911263723535),(1573,927828394320977935),(1574,12322888959833724805134),(1576,34155733468823776722681870),(1579,34155954681116278529400854),(1580,129207717437594),(1581,15033909344),(1582,12987070831177165439005),(1585,26296202859679909463449614),(1587,8855495625550381531290),(1590,1058469621383159953),(1591,788217906391621767),(1592,87971601784979),(1594,846779546095444138),(1595,810742502202261534),(1597,8892118868581690892434),(1598,111063292403859),(1602,842269349196808334),(1603,1013397337601654926),(1604,8892375604000980631728),(1606,842260551761551505),(1608,968370137823658119),(1610,510083890325488161882828259462),(1611,510085402036187522577743298694),(1616,1058470170803527855),(1617,72846340763301508094984358),(1618,788223404620783751),(1620,1085496717980590253),(1621,716156463526002742),(1622,12987016787981905813536),(1626,9150666047630171045977),(1628,120960373448861),(1629,255041945181199821217651351566),(1630,12483543070),(1631,1058471270650429582),(1632,9150422813659485626426),(1633,9150548930945954291766),(1634,74959009283906837427200087),(1636,1117015863091470423),(1637,1008892086759727135),(1638,1117015867252736089),(1640,96768768655499),(1641,16242098315),(1642,127004197142558),(1644,927820696397815889),(1646,14094123101),(1647,8855364996965891448886),(1650,7600878300365559554063),(1651,12987016787981637378080),(1652,871584748658485019619367772192),(1653,16175112368),(1654,1035941172315086919),(1655,6899798441129268748321),(1657,70730646913613844503167147),(1659,1117019159747502185),(1660,824246703410593945),(1661,1080993118353195178),(1663,1116991675178483832),(1664,8671005660219421343883),(1665,1058449279075877039),(1666,1058442681200779430),(1667,124806650757288),(1668,8412557571359201657000),(1669,1026919682631073959),(1671,931005871798895159290219675704),(1672,123615100178952994481725446),(1673,120959836577949),(1675,129206710657163),(1676,1085463728873414798),(1677,8412557571358597644445),(1678,8670811983992216232071),(1681,10335526995),(1682,13208413754460270772262),(1683,842269899086971035),(1684,8486430102296889712670),(1685,127004197232670),(1686,2213861516815712436238),(1688,1026919682631098536),(1689,8486430115490425069607),(1692,15704998003),(1693,963870386016215063),(1694,74961665921321318558793817),(1695,810742502202146832),(1697,9150620988537844391975),(1700,12322780866295170981919),(1701,100949106358957323512569887),(1702,11437373169657520111647),(1703,26296165943667166837727258),(1705,1441214007192444960),(1706,968367938397724810),(1708,23878056036510077672480790),(1710,252227419736555537),(1711,8412728729038312677529),(1713,1035914785915191329),(1718,14362820694),(1722,846779545021571229),(1725,747805852612901954708832616486),(1726,963870386419859479),(1731,133605428256915),(1732,788217906391629969),(1735,129207381909651),(1738,87421711687819),(1739,129206576603271),(1743,132506923409578),(1745,8412728726285708402833),(1746,1026944420635943057),(1750,1085495067035623600),(1751,75264044999739703767072925),(1757,9187505493131415257245),(1759,14757953769650516557876),(1762,103366643679391),(1764,14508844018487257410486286),(1766,129206173704365),(1772,1360130521329647633),(1773,16644915320),(1774,1441218405239021600),(1775,4612231005115496464416),(1781,16644980856),(1782,1982698),(1784,14508844000472858901004305),(1787,129205167022126),(1788,282270278373146871828672757766),(1789,792727003308638254),(1790,26296202859679909463449626),(1791,270241818246037521),(1793,113260167282749),(1794,108202661326189092844003375),(1795,842268248410013742),(1796,8670811983992618975386),(1799,12987052816778924843040),(1801,128652525150224),(1802,10604142622),(1804,3210003715043029680153),(1805,819738704729284624),(1806,1121528812259319953),(1809,15704768542),(1810,1090000317608280269),(1811,1085496717980688557),(1812,10201489432),(1814,10551893420373096783894),(1815,1058448727910498350),(1816,98967590600819),(1817,2914855805465093472273),(1818,1116992772810154000),(1820,34155733486838174024327200),(1823,15033327712),(1826,36573585126071830688751648),(1829,128652659474566),(1831,7637740263871517638790),(1838,85771571437601),(1839,6899793937529641377825),(1841,16108044400),(1842,13872496536165609562167),(1845,1117005969499996217),(1846,9150404814659709632569),(1852,1917114),(1855,1058457524204880006),(1860,1116978477548707933),(1861,963853891463290969),(1862,8966198612939584725146),(1865,16644522104),(1866,13825368142),(1867,6936818045460759527558),(1869,120960708993171),(1870,1058470170803527819),(1871,11179235872605787774993),(1873,8670987639219748421766),(1874,14362239062),(1875,824252750724522122),(1877,87971601694859),(1878,87971601719435),(1879,824246703410520199),(1881,4169432579003828666385),(1882,1008919576832491553),(1883,15704653840),(1886,188030850195478),(1889,842273747645841542),(1891,1008923972597653593),(1892,16107069552),(1893,16643981427),(1894,1008919575892967457),(1895,279803768576640410460558196758),(1896,9150593984536695742522),(1897,1080993112984207494),(1899,36574175471422334178689049),(1900,39881505204134218898388170430679998496),(1903,1013430876934234265),(1904,56825306493165181198278796),(1906,8670811988390866796691),(1907,8855279415932480438384),(1908,123155906789409),(1909,86871888822305),(1911,5829828728713110102049),(1913,1035942827086372998),(1914,534854175943384603354314457224),(1915,8264798946442770391065),(1917,44131105699797614385815567),(1919,927828394321231905),(1920,1085463728604979342),(1921,16926990787607296603275286),(1922,8855364983771751915550),(1924,11807033199947459985440),(1925,85770228736031),(1927,8486322008206566809616),(1928,73450656103665879947215002),(1929,73450877460084016599351430),(1934,842269349062525062),(1936,1035914782559182865),(1937,8855473083357954695207),(1938,1013428676904345745),(1940,86871888756769),(1941,1117015863494377505),(1942,1008906382692761633),(1944,96768432914478),(1946,255039526407083772286255489046),(1949,10551893412126692392977),(1950,66496823744058005491163275),(1952,123314123386405014953541657),(1957,720663362091008142),(1959,133055672631453),(1961,1058448728514699406),(1962,133056008208589),(1965,1058448728111824942),(1973,247724370334834713),(1974,8670866033785418596487),(1975,1080977165501472815),(1976,12618117929806504124441),(1977,1657386792527724561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46419bc9eb1e75 0xe6418888c303c6 0x23dc5b789ab103e 0xb8402f823f110a) (w 0x97c13b8a390f76 0x18c18e8b05000a 0x97e17382de8233 0x9de01589b11bb5)) (q (w 0x1dc4d1812314e9 0x221413b82dd04be 0x97e1ca839b160a 0x1b0c12c8bd914e9) (w 0xeec67f8707194a 0x18c12f82e70582 0xe54442881f0736 0x1eea12ccb0516de))) (q (q (w 0xf940f183af01da 0x207c1ca8b6f04b2 0x9660528abc81db 0x29412c8abf19fd) (w 0xe5408c899901da 0x3b66f5839916de 0x4665ab85cd0c45 0xa7407686511bd5)) (q (w 0x1c2418d8dea84b3 0x9641c58d0311ee 0x2d5c33f862284bf 0x59412f891103c6) (w 0x1eec40f82591186 0x29404a829d00c6 0x96402d80f90eda 0xb9c0f1852081f3)))) (q (q (q (w 0x1dc40f86d3170a 0xe6c12c816500c6 0x1eec14e80f90722 0x3e6052852480c7) (w 0x18c04a818b0ed9 0x18e12c80f900b6 0x7a12fcbfd1bd9 0x18c07c825f0712)) (q (w 0x97e04f80a50eda 0x97c52b80fd12e5 0x1db403180ab01f2 0x37b207cc09f014a) (w 0x2c003801f1332 0x1db213bc06304bf 0x207a047c095011e 0xec216ec7bb03c6))) (q (q (w 0x18c6f642e180c6 0x1c241c78d26863b 0x464488801f158a 0x230c48588f702ca) (w 0x33443168a568233 0xadc22b43a18e12 0x11dc17d86f106e6 0x29144dd83a11222)) (q (w 0x1b241ae8359047e 0x48c5ec8c63066e 0x2b14188831f110a 0x230c47b884b003e) (w 0xb8446a831d0232 0x9dc04787bb05ba 0x3e440f806300ee 0x3e65ee8026811f))))) (q (q (q (q (w 0x28c054825f0ed9 0x3ba2031c063011e 0x20547948eeb00d2 0x124c527406983a6) (w 0x146c794881503a6 0x1a67758ee900d2 0xea047ca3714a1 0x2bc46764119898a)) (q (w 0x1eca13bc7fd07c6 0x77c3cd42b783c6 0x78c3e042dd8f3e 0x29aa16ec2dd03e6) (w 0x86610b8219042a 0x20c2170c2ff1a09 0x1c041f0431d9df6 0xcde2588026863f))) (q (q (w 0x9a1b9c655004d 0x18c4013431b8636 0xec64cc80268743 0x9a1f2c62f004d) (w 0x18ac01343ed8c52 0xc8e30a832287df 0x12da1fdc4ad004d 0x12d401343fd8c2a)) (q (w 0x106e3168026882f 0x190a211c6150cb9 0xc8401344338c2a 0x10d656e80268643) (w 0x9a21ec615152d 0x18545164457969a 0x11c6433802688d3 0x9a243c6151779)))) (q (q (q (w 0x185460c417982f2 0x125630a8634891b 0x2f3a24bc6150ac9 0x15d401344a78c2a) (w 0x12c66c38026895b 0x311a25ac6151671 0x3a3401344b78c2a 0x12ee30a8cd28973)) (q (w 0x26ca26ac6151c49 0x185440444d98c2a 0x14064db802689b7 0x9a281cf11004d) (w 0x18547a745079e26 0x143e30a8f548a17 0x9a289cb05004d 0x10bc01345179696))) (q (q (w 0x102e30a840a885f 0x37b228ec61513e1 0x3a401345218c2a 0x149630a890c81d3) (w 0x9a1ffc3ff004d 0x18540f7452f90b2 0x1506572802683df 0x2e5a08fc615023d)) (q (w 0x63c01345458c2a 0x63e30a8228804f 0xc5a114c6150575 0x2b9c4d642bb8c2a) (w 0x1526157898a862f 0x295a2b2c1891921 0x14742a04337866e 0x25446d64573853a)))))) (q (q (q (q (q (w 0x27b22bac4ef07ea 0x3b94060457d8cb6 0x6242b2857d04be 0x1da41638e088afb) (w 0x3a6c32b81a3087a 0x308412f854117be 0xcda163c1890aca 0xb1c72785730a42)) (q (w 0x6242b2857d068e 0x284404f82c2858f 0xb0e0c482c7133a 0x1404f829f17d1) (w 0x17fc20085fc853f 0xcde2398b44858f 0x11a2200c6f70a41 0x11a22b2c3d7084a))) (q (q (w 0x251a234c5350996 0x15ce0ff853582ea 0x724069806f1955 0x160e0ef88068afb) (w 0x1f1a2c3cb8b0745 0x7b43d281e9062e 0x21ec3f381f110ee 0x2cc40b485688b33)) (q (w 0x15f62be8f2c82d3 0x74c0ac8cab1e59 0x16740cf857c8b3b 0x34c039806f02d2) (w 0x5a62cc81d310f6 0x217c796894d1955 0x74c43d816302b2 0x6840e6457d8b32)))) (q (q (q (w 0x6846ba83a28343 0x5a46d2857d1e5a 0x5a62cc81d310f6 0x686046809313d9) (w 0x2cc22bec02913d9 0x27b40798f2d12aa 0x58c2cc887b1956 0x5a40e981590052)) (q (w 0x50c0a8843482c7 0x2c046805f00b6 0x74c0ac802902c6 0x19bc21a416382d2) (w 0x27b402f805b0b3b 0x68444380290286 0x5a42cc8163020a 0x2cc462c886c8b3f))) (q (q (w 0xe8a2d1c87b1e5a 0x5842cc85a302fe 0x58c08281a10b3e 0x58e2cc81d302d2) (w 0x34406987930ef9 0x30c19e82c482d3 0x305c0b781c91dc2 0x3cb2061c15702a6)) (q (w 0x21ec06182c59b4a 0x30e0b1859903a6 0x167e13f833d1719 0x155c52a80db0366) (w 0x74c43d87190926 0x3322abc3d70b32 0x34c0b4885f0582 0x3cb44b081a101a2))))) (q (q (q (q (w 0x21ec1eb80c30aae 0x55c0a9859903a6 0x305c1d140c382c6 0x30c066cb311e5a) (w 0x58c0a9859910f6 0x30c03980cc8187 0x58c0a9859910f6 0x67c57f89ec80e7)) (q (w 0x74c655815b020a 0x1be2cc806f00e6 0xb12061c54f0ad1 0x1be2cc887b00de) (w 0x9fc0bd857d01a1 0x3cc19e8b8d0766 0x155452a81ad0366 0x16640e9887b0e32))) (q (q (w 0x3cb46ca8caa819b 0x53c0378599019a 0x167c06d40cd82c6 0x1c642498ee114aa) (w 0x32ac4f68f2d01e6 0x53c2cc81d310f6 0x3ce0b1806f019a 0x17c02d859d0285)) (q (w 0xa4079800b011a 0xb040b440f3910e 0x4b415980b91dc2 0x34c2498f2d1956) (w 0x53c06680f301a2 0x58c2cc81d310f6 0x3d2c79640b980de 0x1bc43d80d30926)))) (q (q (q (w 0x74c05c815b0212 0x36a066c59900e6 0x1c64249837904fe 0x21ec06681a11e5a) (w 0x42419f806f02c6 0x74c05c815b020a 0x5aa037c59900e6 0x3cb40d082b3020a)) (q (w 0x1042cc81d310f6 0x369403780bf0072 0x1662039c59910f6 0x253205cc87b1b4a) (w 0x7240a68cab0d3e 0x74c43d8f2d0566 0x1bc01c80410b32 0x161a020c0b900e6))) (q (q (w 0x3b7c2b6851b12fe 0x21ec54281f910ee 0x1be02087a503a6 0x16640fc854f10ed) (w 0x10603780410f4a 0x14d2037c8771746 0x1bc2cc81d310f6 0x10602087c70b06)) (q (w 0x32e2037c20b1b45 0x1bc24984cb10be 0x15b2037c3a310f6 0x1be105806f0a9e) (w 0xe8c689842710d9 0x21ec2b940738a9e 0x357c61f856a8173 0x21ec51540bf96ba))))))) (q (q (q (q (q (q (w 0xb3443640cd8746 0x357436188530e0e 0x21cc0d78d7d1e76 0x201c020807308de) (w 0x1e940a883a30172 0x894066820900de 0xbbc65d406f82a2 0x8c4148828280e7)) (q (w 0x6740fb87f08173 0x34625e8bc0819b 0x27c052825d106d 0x2412d8c7a81a7) (w 0x7e441b40f3800e 0x96c17240118022 0x115445b414d814a 0x168415381b0829f))) (q (q (w 0xa744c4814d0632 0x54e29086590156 0xb7c0abc29d0a41 0x58c16b8bc282c7) (w 0x72c0d1850a82c7 0x14741da811f01ea 0x19640c48b6f0732 0x38220abc15702c6)) (q (w 0x6c40bb8ceb007e 0x2942d08bc30a42 0xb6416d82530132 0x38220a9c15302ae) (w 0x306a0abc5210312 0x6040c2838d029a 0x5a61d6815682c7 0x33fc00685270fa5)))) (q (q (q (w 0x3d4c290416b892a 0xed45f781fb02d6 0x58c0e681d302d2 0x5cc0c741638736) (w 0x54e0a9815702c6 0x8920abc03b0c96 0x8e411a823b1c62 0x8e411a8e3082c7)) (q (w 0x12745b341698476 0x8d41ea896719d6 0xd8a0b5c1630b12 0xd3c175808506b6) (w 0x1c044c582d30692 0x23bc51887630d46 0x91418883e302d6 0xa1c01d83a11172))) (q (q (w 0x17743b4852d084e 0x224c33888eb057e 0x66c1b988e910f6 0x15ec2c5858502d2) (w 0x23dc45388390b12 0x8e411a885102c6 0x38c40d741778476 0x8d40bb88cb02f7)) (q (w 0x31da0bbc23b0472 0x1f4c620872d1a96 0x16543228d3f0ec2 0xec45c8245073e) (w 0x2dfc216821f083a 0x12c415f85dd0ed2 0x16ac449867111d6 0x66c0d788e9002e))))) (q (q (q (q (w 0xf642c2834702d2 0x21440b188f70b12 0x5dc11d8239046a 0x38c41b941778bee) (w 0x8e411a817710f6 0x1da40b541778476 0x19c40cd88eb0bba 0x16242c288930cde)) (q (w 0x8ec11c823510a2 0xea0b5c17711de 0x288459a41778586 0x21441ea8169035e) (w 0x22e411d8239046a 0x119430488ef08e6 0x66a0cfc16b11b2 0x8e411a823b1c62))) (q (q (w 0x6ce3408e448343 0x21ec7368ddf12ba 0x6bc1b98a031a7a 0x23dc428816b11b2) (w 0x8e411d823502c6 0x8e411d82351c62 0x5a40cd819e82c7 0x49c0ae416382c6)) (q (w 0x3fc41d8379020a 0x1f4c69f8d951882 0x7c40fb81f90fe6 0x8d411d8a410eaa) (w 0x74c0b588d90472 0x5ec0d088f702c6 0x41611d8239046a 0x31046ca8a071399)))) (q (q (q (w 0x7c40fc87f31a7e 0x8d41ea823b0eaa 0x23641ed83d90472 0x58e0b181d302d6) (w 0x193c0b1852906ed 0xf6c1ea81050c9a 0xabc147410582d6 0x5a62a78cb882c7)) (q (w 0x266a0b5c47d1ee5 0x82c543417b821a 0x87c1cc85b8833f 0x3dc01480a11826) (w 0x72677788368343 0x19aa11ac9950122 0x41405f423993ca 0x81e1038f3c817f))) (q (q (w 0x21b433883250f79 0x94e76389188477 0xc4550841b003d 0xdbc07b81430052) (w 0xa40188aa10a42 0x96e1b780f70286 0x37c212ec9411c45 0x1ed447e824505e6)) (q (w 0x96a13fc90710fe 0x120453e425b89d6 0x304c00f4283820a 0x12ac2428460851f) (w 0xfec24242a7820a 0x13342b542b3820a 0xafe08284850996 0x70c0df8cbf0a41)))))) (q (q (q (q (q (w 0x414159825b057e 0x80c4d28a42837f 0xace08280f70282 0x13a42b781c3054d) (w 0x70e0df825b09ca 0x96c0e18a7d0565 0x24b20dfc36f037e 0x109c22d41c3820a)) (q (w 0x119459642a7837e 0x5046668a7d09be 0x3dc251810d002e 0xa0a159c36f037e) (w 0xdbc07b81411246 0xea141c42709d6 0x393c4f6874518ae 0x4343a98657089e))) (q (q (w 0x96c09e836f01ee 0xaca141c2830852 0x109c14182a7073a 0x109c214828e8507) (w 0xa0e12d8283025a 0x96c0d08105184a 0x71414184628343 0x1dd20e2c1a104b6)) (q (w 0x6240c381c50062 0x68612d80f70342 0x16e441b8cef0731 0x87c0df8c130342) (w 0x7320dfc25b01ee 0x29c01884630a66 0x6840e9825b037e 0x6840e98eaa837f)))) (q (q (q (w 0x6860df825b0142 0xf720dfc7170a41 0x41428641c5820a 0xa0e08284e684b7) (w 0x1242147c1050909 0x41459842a7820a 0x3e082800e8567 0x1a7a004c1050011)) (q (w 0x4145dd42bf820a 0xb5e0828c24858b 0x124a16cc1050f1d 0x4144e342db820a) (w 0xbae082848085cb 0x342218cc1051911 0x4146d74325820a 0xd6e0828dba867b))) (q (q (w 0x34c21b1c1051b49 0x4145e94377820a 0x69e08281a686f3 0x140a02cc10500b1) (w 0x414183438d820a 0xeb60828af6860f 0x321d9c1050f25 0x4145fa400d820a)) (q (w 0xf6608289aa87ab 0xfa1edc1051a35 0x4141d5403f820a 0xf7608284128757) (w 0x251a1e6c1050799 0x4142d84413820a 0x121608288348903 0x342a215c1050855))))) (q (q (q (q (w 0x41438a4491820a 0x125608284c28927 0x28aa258c10514b1 0x41449044bd820a) (w 0x132e08287188987 0x92a272c1050e11 0x41465f424b820a 0x7be08281ee89cf)) (q (w 0x2ee2274c1051769 0x41401344eb820a 0x140e08286f6804f 0x2bf2044c1050111) (w 0x41418b450b820a 0x23e082808e862f 0x1002286c1050ae5 0x4140794401820a))) (q (q (w 0x41608b819681e7 0xee20cbc9fb16f5 0x654036451b9452 0x1acc36580bb0372) (w 0x1b4376810a80db 0x179c2f2871f0d5e 0x101426085ff0b02 0x2ec400c410b85e6)) (q (w 0x2f410a802101c6 0x77416881bb0372 0x1de435186cd0d6a 0xbcc58685610216) (w 0x42e2e785fe8043 0x1d2c3518a4502a9 0x8617980210ea2 0x12437686b30175)))) (q (q (q (w 0xbcc14689a11212 0x1b435480368093 0x180415c8275028e 0x6ec58685610bfe) (w 0x26d43b780bb017a 0x1bb44a986b30d96 0x1aa4036403785e6 0x2c342b081470032)) (q (w 0x6636589b50376 0x2f2036c7770215 0xa2c03686b30032 0xf2401b82d11212) (w 0xbcc01083cb0002 0x3af2000c0770092 0x222200cc8a30246 0x12dc0cd40218ce6))) (q (q (w 0x12633788b2806f 0x122c5d2406d8336 0x1c144c98a7d091e 0x2ac0e987ad039e) (w 0x13fc59788a48177 0x29f43e584650916 0x73c382810d1326 0x2ec05583c10f5a)) (q (w 0x16a45d38610817b 0x1e042b1866b08ca 0x1d044f187110e8e 0xf141e084f909ba) (w 0x7d44f182608217 0x2294101848b0f96 0x22c405d80bd0216 0xd1c1e0829f044a)))))))) (q (q (q (q (q (q (q (w 0x59427340bb80da 0xf0430b81b700ee 0xbaa05ec123078a 0x109c430868f004e) (w 0x78c3d440279312 0x8fc05e8027013a 0x1d0436687011a9a 0x2ec40581231d7a)) (q (w 0x1ea2013c8a300da 0x1fc23285a910ca 0x25dc22c84530b22 0x48c75e873d1376) (w 0x228c1e383c30782 0x22ca05dc06d1152 0x262405ec8890ce6 0x1164085c23f00ee))) (q (q (w 0x1cf438089bb069a 0xf0c1e08ebd0e82 0x11640858596828f 0xf0439e89bb12ee) (w 0x22c2085c3c70786 0x229427c8155844a 0xcec2974195990e 0xc0c339800f1112)) (q (w 0x16a417086111166 0x2b842cb8591047e 0x29422c87050e52 0xf1c1e1819500ee) (w 0xf041e2810b09ba 0x22cc65180208217 0x1fac1d588a48043 0x1ea41de81ed03f2)))) (q (q (q (w 0xb8401082e7060a 0x165c2c8823f0b52 0x1cbc394871115c2 0x1f2c085846508a6) (w 0xa7c0a3810d022e 0x9c45080bb1016 0xf1c1e183c11146 0x6bc03688a9068e)) (q (w 0x19dc44440218092 0x62403e880a804f 0x228424784e70f52 0xf0c1e0846508a6) (w 0x283440540bb80ee 0x2ec43088a11a92 0x2ee1e183c100ee 0x228c09189731015))) (q (q (w 0x109c2f0843d035e 0x116416988a1050e 0x1d8439683c30176 0x2f41a6810d0622) (w 0x1d8c35187010692 0x9141e083c70b2e 0x1b4454802110ae 0x19bc1b081548043)) (q (w 0x892010c0211166 0x106c52b40bb8092 0x22ac33888b28217 0x1cfc45840218042) (w 0x66c11288a9028f 0x267a0aac3c70782 0x262c1cd828714be 0x1c443518701076e))))) (q (q (q (q (w 0xf04122873f0ec6 0x8445682f1078e 0x66c454419586c2 0x215c05d88b1032a) (w 0x51a05dc0bd0092 0x1afc39e8977044a 0xf1c1e08a15021a 0x228c01088ad1152)) (q (w 0x2f20a3c0bb035e 0x5520a3c1470312 0x202c00c873d12ee 0x8445681af028e) (w 0x14842138ca0828f 0x10f401380bb02ab 0x5ec4054027828e 0x51e05d80191d7a))) (q (q (w 0x6bc21e81b10a41 0x5ee05e80bb0042 0x229423b81470f51 0x1cb45b1891f08a6) (w 0x8445683c30782 0x860bd80271142 0x29438281810a81 0x277400c880b053e)) (q (w 0x262403b84590e52 0x228405d83470786 0x8fc0bd80bd004e 0xf1c01087610b2e) (w 0x19bc45588a90782 0x6603688b30ce2 0x6600c837310e1 0x2b32010c0770b59)))) (q (q (q (w 0x12400c4027875a 0x2b2c0c5821c8033 0x9a2024c2571682 0x11cc2d589f90c32) (w 0x17dc0d884b680db 0x183a05dc58d087a 0x28741c840bd8766 0x19a431b8226828f)) (q (w 0x196c443417b8cd6 0xa8428e419586c2 0xc7c1a641dd831a 0x33dc6aa8e2906ca) (w 0x3b243268c671d96 0x10f40d8803b048a 0x19bc48284b70a42 0xa14714421d821a))) (q (q (w 0x221c32b821c84d3 0x744410421d8cde 0x1cb41698d4900ee 0x28c43b187610d46) (w 0x319c20e8ecb050e 0x14ec46283df0c9a 0x2414278854509de 0x6c401d8ec90cde)) (q (w 0x12dc2908657087a 0x1ef467b8e9e84eb 0x1dc049864d05a6 0x3b2428e81d1050e) (w 0xec12282750966 0x12dc290843d0362 0x19bc4438657120a 0x1ef418b88e4850b)))))) (q (q (q (q (q (w 0xd9423b84730fbe 0x1cb43b783e115de 0xb4c37689530d46 0x319c7658cf7050e) (w 0xec1228ec90c9a 0x12dc290843d0362 0x2084045866f120a 0x10f40d8803b050a)) (q (w 0x221c32b84b70a42 0xa0c46242858cde 0x9d425989c5050a 0x6c401d8245043a) (w 0x241425b8521087a 0x87633788870cae 0x2dfc21384471b2d 0x1ef401c8ef484eb))) (q (q (w 0x6e40eb87df03a6 0x110a0ebc7ff16ea 0x1b2428a82d3050e 0x13c429083d703ae) (w 0x195c4828245087a 0x231404588230cde 0x6c401d866f04ea 0x12dc2908657087a)) (q (w 0x74c2b58cca83af 0x14c427783df0f1a 0x13c40eb841d0a66 0x22c0c5817f02ca) (w 0x6c401d8275118a 0x20842908657087a 0x75e33784b70312 0x20840eb813504d1)))) (q (q (q (w 0x8740c58189138a 0x3b240d8803b048a 0x241421e84b70a42 0x75e33788870cae) (w 0x7545c7864d1d95 0x2a847148245118a 0xc401481350076 0x195c48285210306)) (q (w 0x12dc0c4882102fe 0x2a3c3c641d58cde 0xa1c2f0841d0a66 0x6e4364851505a6) (w 0x8760b282450116 0xc0c2778bff1ed9 0xa746508b850a66 0x74c0448cca84d3))) (q (q (w 0x13bc25581a68113 0x23141f88427050b 0x9a401d8089043a 0x5fc0c4882103aa) (w 0x221c48284f1096e 0x10f429087170cde 0x2aa43de41d58cae 0x654352428b862e)) (q (w 0x23ea0cac08b05a6 0x6540e980890826 0x193428e8ecb050e 0x231421e8717096e) (w 0x91429081d50506 0x19bc4438657120a 0x254c3838aa8832b 0xb4c3de8ecb051b))))) (q (q (q (q (w 0xa1c03b80930c9a 0x72c28e81d103a6 0x12dc12281951042 0x19bc4438657120a) (w 0xa7428e419583aa 0xd7c4ed42b98a42 0x208446282eb83be 0x4d409e84e71c52)) (q (w 0x9140ca810d0052 0x27140ea82b90076 0x19bc4438905096e 0x65632b852103ae) (w 0x4e471482eb1041 0x1514462810d0256 0x19bc25b818b0966 0x325c20a88208257))) (q (q (w 0xe6c0eac3070f7a 0x2ebc1cc839516de 0x254420486d50c22 0x91409584ef07ea) (w 0x19bc48284f10596 0x14ec2a280070cae 0x4ae25b818b0966 0x18441fa849b015d)) (q (w 0x38c427284ef1ea6 0x1da45b780f5021e 0xec161829d098a 0x62c25985450256) (w 0x75c7138195000e 0x10f427884b70a42 0x4ae33788870cae 0x1484095800b03b9)))) (q (q (q (w 0x13ba095c65b096e 0x13942db86111de6 0x10f42ee81b1021e 0x1c74d84b30cae) (w 0x131415c8b6f01ea 0x1484213865b096e 0x7542db8574832b 0x1c74d8657120a)) (q (w 0x2dbc28e80f5023e 0x196c44384b70732 0x1484213842d0cde 0x10620cac1950076) (w 0x14841cd81950af2 0x96c09a821c832b 0x10941228b8f0fbe 0x1f920eac427118a))) (q (q (w 0x1ef412d807f08de 0x60c18282e704d2 0x2240ea803b1a4e 0x193448284191d96) (w 0x271441086570af2 0x5940bf818b0312 0x196c44384b7032a 0x109c462842d084a)) (q (w 0xea0cac66f0a42 0x75412d813504d2 0x17d45a480890fbe 0x177476582370622) (w 0x193425a8391120a 0x196c44386570af2 0x6545e18821084a 0x27140bf87ff02ca))))))) (q (q (q (q (q (q (w 0x148421684b70316 0x252454941d58cde 0xe520ebc6c70c36 0x65625b819503aa) (w 0x20845ba81d71691 0x5940bf81890ffe 0x2b5a0eac4b70cde 0xa120cac521032a)) (q (w 0x4d410e88c507e2 0x75404487df04b6 0x196c443812b02fe 0x2ac410f829d0076) (w 0x195c48281950542 0x12dc2bc88230cde 0x4d63268ecb0a42 0x2245c7828b0fbd))) (q (q (w 0x2d7c47240898dc6 0x26d438380890a9e 0x22c16986ed12a6 0x14e4141853d118a) (w 0x208c143812b026a 0x9143268ecb0af2 0xa7401d8657120a 0x221c29084b7032a)) (q (w 0x1ef2044c66f0cb6 0x24c0e982d3051a 0x2a6c09e81cb00ee 0x91404488210312) (w 0x195c32689051d96 0xec143865b110e 0x19bc558821f053a 0x65429084b70542)))) (q (q (q (w 0x4d64c388208113 0x1dc4ac861b125d 0x74429e88e503a6 0x2e2c09e8c590396) (w 0xec143812b0312 0xa84558821f053a 0x2240ca8521096e 0x19bc32d888706c2)) (q (w 0x25a20eac64d1d96 0xb4c49786e90c36 0x75441041d786c2 0x221c09581d70116) (w 0xa7401d82870cb6 0x3b2c29084b7032a 0x7420eac66f0c9a 0x87609e81dd8126))) (q (q (w 0x96e12286571209 0x12dc14e803b03aa 0x196c44381950a42 0x4d447241d58cde) (w 0x1ef44ca87ff1d92 0xf740d3847f014e 0xfc46cb84630856 0xf441eb81d5118a)) (q (w 0x19bc558821f0112 0xa7401d82a1050e 0x22629084b7032a 0x96c32681d71d95) (w 0xa1c32d88870256 0x65414e803b0116 0x22421388c5096e 0xd5a09ac66f0a42))))) (q (q (q (q (w 0x1dc17788e519b2 0x72c0e887bd0406 0x23143ef844f0262 0x31430741318312) (w 0x2fe4764846519b2 0x2ebc20e812b18a2 0x22421388c5032a 0x72c0e981d10a42)) (q (w 0x4d441084b70312 0x25e4784412b8cde 0x1ef4177864d059e 0x74c09588e5040a) (w 0x624143865b0396 0x4d44108131028a 0x22421385d9175e 0x654150829d0076))) (q (q (w 0x226290866f096e 0x4ae09e81391389 0x4ac0e880770111 0xa8409a88210312) (w 0x19bc29084b7032a 0x1cd460d82628113 0x32095c0771062 0xa747a98c8516de)) (q (w 0x4d611882948263 0x325209ec3010075 0x5bc0058007128a 0x5d4209416f826e) (w 0x77c3ff88e51042 0x6560e981e903ee 0x29320eac25f1cf1 0x10745fc41d783e6)))) (q (q (q (w 0x1dc0b2813083e7 0x89a12dcbd916ca 0x310a113c2e90666 0x2c9407442638316) (w 0x14ec62180070762 0x97c0058263082e 0x2c4a12fcec91886 0x712131c4e71532)) (q (w 0xafc29b8565095e 0xa0e0fe8d8884d3 0x4120ebc35f03ad 0x24ac5ec4285848a) (w 0x82405f428b9bba 0xe00c80028413 0x1a62146c0190d2d 0x641e742958032))) (q (q (w 0xbae00c8a048573 0x3442179c0190b5d 0x645a743018032 0x39e00c80e6860f) (w 0x37e218fc0190bd5 0x647a0433b8032 0x5b600c816c8693 0x21d200ec0190039)) (q (w 0x6429f43578032 0xb600c802c8783 0xb200cc01904c9 0x33bc72f402d8afe) (w 0x44e0da811284cb 0x7821e1c4510de5 0xb0c0a941e189f6 0x37e1f480de82a7)))))) (q (q (q (q (q (w 0xb0e4ca87b11e51 0x2b8c1b7806117d1 0xb5c05180050852 0xb5a1e2c0a30852) (w 0x1a3c5f185a51586 0x10a400280a3078a 0x48c5e58b648147 0x1b5c17a881e85af)) (q (w 0x2c002823485eb 0xb721e2c1c30142 0x70c0508091017e 0x24479483c503a6) (w 0x37a05fc1c30142 0x37e05183ad05ca 0x21b211dc23b04fd 0x5c01d823b0246))) (q (q (w 0x2bec5898e230477 0x244051836f0852 0x1b6406f82e5017e 0xe5a1e2c1c30142) (w 0x32f42ef84b9185a 0xfb424043979c46 0x2441cb823b078f 0x152c1fe854d00ba)) (q (w 0x28405f80df0016 0x10a41b780a30386 0xf1c42640df8db2 0xff41e2840d01be) (w 0x15342a582e5075a 0x10a429d800b0db2 0x1b641d682e515d6 0x120429040df8852)))) (q (q (q (w 0x10a421a8657087a 0x21fc23e80008477 0x5aa000c7a51102 0x173c7878f23148a) (w 0x9fc6e48a3d0d92 0x2b6403b812317b2 0x185c43640018002 0x1dc00081a707be)) (q (w 0x5c05f81c30122 0x14e426684a30476 0xec1b784290a76 0x66c06f845b0146) (w 0x10a411d800b0a4a 0xf1c0e180a11c46 0x8ec00585250a76 0x11944e040018852))) (q (q (w 0x3402048c26317b2 0x16c030842915ae 0x6bc3e240a38002 0x28c000818d1a72) (w 0x61c0be80688147 0x61c26d40bf8002 0x206206fc001031a 0x63403080df095a)) (q (w 0x10a400080a3030e 0x1842568e7881bf 0x421480a3031a 0x5ac0c68d3882d7) (w 0x14f442441a78002 0xb5c251897d130a 0xf7c0c681650246 0x2fc22f846508c6))))) (q (q (q (q (w 0xdbc571801701be 0x69c03085df092a 0x28c000805b0852 0x40c6816b077e) (w 0x363c751400186de 0x2fb400082230002 0x1860b682ac80b7 0x28e47281e71041)) (q (w 0x3c2a05fc1e30f79 0x1ef406fc2db0186 0x5ae15981d303c6 0x32c4e280fb0359) (w 0x3c2c0f187bd0072 0x133401e84cf0ad2 0xacc41081d302d6 0x10cc0bc89c4807b))) (q (q (w 0x5740ad83410072 0x132c084855509ae 0xacc41081d31e16 0xf641080bf007a) (w 0x74c06f80bf1041 0x81a065c2b31042 0x3c2c084855502fa 0x2fc065803d1042)) (q (w 0x77c3ef403d9042 0x2fe201ec821007a 0x3a2c15640bf8102 0x1f7c08b80cb91ae) (w 0x6144e240df91ae 0x71c01d81cd18de 0x25ba07dc0770102 0x282463789c5030a)))) (q (q (q (w 0x424039803a8213 0x241406f88d701f6 0x1ce040807281f7 0x158c084c9f504a5) (w 0x56e2ad8a1b0e8e 0x73409381871389 0x1cc01d8c6f039e 0x56c626807708ea)) (q (w 0x235c2c6847501f6 0x3c7403340fb81be 0xac4371844d138a 0x19e5f381891716) (w 0x19dc030855b0211 0x114c20e8067113e 0x7ec1f1855b109e 0x37c07d80730076))) (q (q (w 0x2a32030c8d708ea 0x158429e8a0d0bd2 0x286c0ad89dd0e8e 0xf8c23a80610e52) (w 0x289466e406191ae 0x56c3a3856103aa 0x29462689c51436 0x18403b81c1013e)) (q (w 0x11d407d80730076 0x48c56a406191ae 0x18646b80611042 0x257c033c64f04a5) (w 0x17446268a1b0e8e 0x11d4059855b1042 0x1ce030888711ae 0x286c3a380670ac5))))))))) (q (q (q (q (q (q (q (q (w 0x11e462640678ab6 0x221c46b847500ce 0x954033c07300c2 0x27e0308887021a) (w 0x4bc129806713e9 0x1cc04f80cb055a 0x156c46b8061110e 0xd8430e866880c3)) (q (w 0x1ce10184e880cf 0x93c24981470011 0x6c204fc2570896 0xdcc04f8659087a) (w 0x27e0148255053a 0x12da059c5d712cd 0xdcc12b809f1312 0x137c691855e813f))) (q (q (w 0x1c1c38789e3136a 0x37e213805a8197 0x13ec51340fb9b2e 0x17b40e2410987c6) (w 0x1ecc0fc88da825f 0x56e04481ae828f 0x20820aec4b7035d 0xc1401d416b9e16)) (q (w 0xc391841e82f3 0x11944da830c8007 0x2d1c28b417d8dfe 0x3843a886330e02) (w 0xae46df41a78abe 0x40c0808407086e 0x157c62e8a930cd6 0x1e040a4814b0ac6)))) (q (q (q (w 0x1bfc37c86b7136a 0x7c29083110696 0xea080c50906ca 0xa4401d410385fe) (w 0x38141a8834e8293 0x5b4597414b848a 0x6b634080e082db 0x7061b68ddf139e)) (q (w 0x96a0e1c25b0075 0x71e01d82cd1256 0x137a098c1310075 0x252434e89dd00ce) (w 0x2ee05d803a80cf 0x73e5d6873105d5 0xea103cbe50075 0x328401d423b919a))) (q (q (w 0x2e617f80b884af 0x85610b821505a5 0x230a09ac2fd0269 0x2f6210bccad1c1e) (w 0xa543ac425b93ce 0x6bc6b64263847a 0xd846fe427f8246 0xbec23e89968523)) (q (w 0x119c2a18560853b 0xb361a483c0855b 0xbae15683670d36 0x9a17dc12300cd) (w 0xb945ea4027834a 0x122422e41a5875a 0x2fec16e42fd87d2 0x1ef2104c1d30412))))) (q (q (q (q (w 0xacc0af42ff80c2 0x37e2a780de82bf 0x2ada182ce330f79 0x24641d1836104fe) (w 0x227c1c2838104aa 0x11f47594341896e 0xd464f482808693 0xcde2fd85cd066d)) (q (w 0x13e40c98ce711fd 0x14f423280fa86cb 0xd4207dce0f0dba 0x2464443836104fe) (w 0x12dc1a08255113e 0x25604a803a84ff 0x122c61e87850651 0x10c402980028683))) (q (q (w 0x1e9a001cc4d08b2 0x4840014053862e 0x377c0d9895886a3 0x22744478ed10367) (w 0x17c43e443679ada 0x128c1fd8015038a 0x5662c854f0a6e 0x92424183010e6d)) (q (w 0x1be42738d4d048e 0x7438380770e82 0x1fa46ee828b02ce 0xd9c44b8015107e) (w 0x5940ae8d6d0246 0x227441584b704fe 0xcc44378037112a 0xeac660401584aa)))) (q (q (q (w 0x25244ee824d1a1e 0x20fc1d386810486 0x37f41408f030d8e 0x35b41b3812316ca) (w 0x21bc198801502ba 0x95413f889d112a 0x5613f8673006e 0x760db81650e75)) (q (w 0x59e0da83cd0585 0x90e00a81e718b5 0x1a43d383630f91 0x78c0ef81b50486) (w 0xbe41de4015802a 0x258c00e41b586ba 0x7621380fb09f2 0x90e2318beb17d1))) (q (q (w 0x98a124c1230039 0x2740b8421b8436 0x14f40484171891e 0x16fc09740918946) (w 0xd34193833a825f 0x12c1228087069e 0x21e21e84ea8097 0x1c040db804b0375)) (q (w 0x10f4151404b8d9a 0x139c133809d082e 0x276000842715a6 0x272c276812d1c9d) (w 0x114401d8ad10f5a 0x6ee232830c836f 0x1492131ca9d0cd9 0x61e0058187085a)))))) (q (q (q (q (q (w 0x29ba133cae90075 0x1f3454481171576 0x5b61f1816c84ff 0xe1c6388c6f1da5) (w 0x159c2df89648547 0xb0e24584210962 0xea054c0a90075 0xb2c05840a5814a)) (q (w 0xb7e16f803a8163 0xa9217cc3030075 0xb2c18542a58596 0xa6e14d803a8603) (w 0xea04cc0990075 0x284c01d40ab8156 0xc2e60d803a8607 0xea186c48d0075))) (q (q (w 0x31bc01d4327980a 0xd8e63a803a86bb 0xea1b3cca90075 0x346401d4381942a) (w 0xe1e556803a870b 0xea1cbc97b0075 0x31b401d43a79a4e 0xf1668e803a877f)) (q (w 0xea1e3c2cb09d5 0x25bc01d424f849e 0xf2e280803a8793 0xea1e6c2cb1751) (w 0x28fc01d43cf9682 0x16602c803a87af 0x1f8a1c6c38d0075 0xb2c28343e18596)))) (q (q (q (w 0xfc6600803a87d3 0x33ca1facd890075 0x3401d43fd8596 0x10164f9803a801b) (w 0xea1ecc3d90075 0xfc01d42938526 0x101e4d4803a807f 0xea060c0c10075)) (q (w 0xb2c2e244098ed2 0x32616580c8881b 0xea20ac47b0075 0x247401d437586ea) (w 0x107e419803a8833 0xea210c4930075 0x1e401d42b18562 0x1096467803a80f3))) (q (q (w 0xea214c4e50075 0x1cac01d442b97b6 0x10ce780803a8863 0xea21ac5410075) (w 0x6c401d44379296 0x111e704803a8363 0xea225c50b0075 0x43c01d41838306)) (q (w 0x7960f2803a821f 0xea136c2cb04d9 0x3b401d425984b2 0x18e031803a81db) (w 0xea0c7c18f0075 0x3c7401d42e185c2 0x2e605c803a889b 0xea14fc29f0075))))) (q (q (q (q (w 0x53401d40f381e6 0x54e0a9803a829b 0xea069c0d30075 0x12401d415582aa) (w 0x5be165816e8093 0xea141c2830075 0xb2c043409f813e 0x5c60b8803a810f)) (q (w 0xea121c2430075 0xa8c01d4135826a 0x4fe0ad813e8077 0x2d605b80b505a1) (w 0x732050c0a11a01 0x56c0e981cb0f32 0x4fc06880e6816f 0x278c4da8ce70aba))) (q (q (w 0x19ac3c087891436 0x5465e40d18b56 0x2c640d78ed08547 0xb2e44e83470662) (w 0x31c4198c0d30615 0x74c0fb819d06ba 0x262c1c1885a889f 0x254c17882450596)) (q (w 0x267a165c98d0e0e 0x1c0444583b706fa 0x25ac3c583e30e22 0xd842d582451cca) (w 0x281c19843b789f2 0x674218835d1cba 0x3ea198c1d303ee 0x33c3d3435d936a)))) (q (q (q (w 0xd2434781b7070e 0x6bc2d5842710c2 0x12dc62d8c430ee6 0xd841a3829f0156) (w 0xb2c3b940cf8546 0xd8406780871886 0x1e9c100803a810f 0x16ac4ad83490f92)) (q (w 0x310c62287730596 0x21c1b084b718b6 0x5d404e40878546 0x7c40fc89710f4e) (w 0x21c151801518b6 0xedc14f844e819f 0x33c62d8c430ee6 0xa8c1a38087027e))) (q (q (w 0xd7438740879d26 0x33e1b087ff0f22 0x6de055817509cd 0x377438783ff1721) (w 0x6dc133883f08ca 0x22340d94267884e 0xd1c44f81af002e 0x1e9a165c4b706c2)) (q (w 0x1d4404e8711149a 0x5c06780fb02ea 0x99c1658673035e 0xa8c00a8347096e) (w 0xb2430640cf86c2 0x36406a85a903fa 0x10cc11f8aed12d6 0x1e9c23281790132))))))) (q (q (q (q (q (q (w 0x94c0308ced02da 0x12dc14f815d002e 0x19cc4278773188a 0x131c4f181ce81b3) (w 0x377472289d30e0e 0x8449741cf86c2 0x20fc1be837f03fa 0x1e9c233846d039e)) (q (w 0x94c0308ced02da 0x364122815d002e 0x1dcc1658673109e 0x33c25b8891188a) (w 0xd8404382a3068e 0xa7c198406198b6 0x36620b8b80819f 0xc440868b61138a))) (q (q (w 0x5d41b0899f069a 0x12fc38d84a882bb 0x1374334823d023a 0x2d8c3c08e0509c2) (w 0x1bf437f86f912ee 0x2d8406c882c823b 0x574188810d0ce6 0x91c08e899f069a)) (q (w 0x5d457f809d188a 0x1dcc4b887a7048a 0x7dc0ce80cf096e 0x13e41b081f103f2) (w 0xa8c00a85c9068e 0x18409f81d3010e 0xea00ace9318b6 0x13fc11c40618406)))) (q (q (q (w 0x86c692408783ea 0x6c02680e51132 0x1a4c168834d0706 0x1be44a982451316) (w 0xd841de87071252 0x1e9c2328eb28037 0x13605583bf10c2 0x5a043c3e3010d)) (q (w 0x3114043809d835e 0x1842d587c9009a 0xd8425b83471886 0x4142c781f4809b) (w 0x2df438386f913c6 0x5c41f84ff1bba 0x1cc0d7850d0f92 0xd8425b8347009a))) (q (q (w 0x310c178801a809b 0x41404e401b896e 0x20fc6ee87070df2 0x6c039850d0f92) (w 0x12dc3b9804d048a 0xa8c00a85c9068e 0x6dc1df806a8037 0x1340438c44809b)) (q (w 0xec1b085ab0f92 0x74c00a87731886 0xee151801b027e 0x12740bc809901ad) (w 0x14ac286806b00ea 0xa7c0ad81d300e6 0x541a3803b07ae 0x180201dc01b0546))))) (q (q (q (q (w 0x24a4351876f016a 0x26bc2c987a70ec6 0xbc41e384270ae2 0x31141cf8052809b) (w 0x16ac32287c9009a 0x543b98c43048a 0xec00d813f0546 0x10ec24e87b28077)) (q (w 0x25c2026c2e705de 0x1cc28687c903d2 0x54151801b0076 0x1d5c02d40159d26) (w 0x82200dc42704ea 0x24201dc1d3067a 0x139c569853900ee 0x2d940b28053884e))) (q (q (w 0x1860bc817080b7 0x1842016c4f30059 0x21e1d980bd025e 0x1ef200ac9f50029) (w 0x19a048c7ff03da 0x109c292409d822e 0x109c28180268157 0x1102013c657090e)) (q (w 0x80461b40b5891e 0x295413c8490817b 0x52067c161067e 0x178c1634015806e) (w 0x78c26587bc806f 0x35e0e9882102d6 0x3663da81ed0fed 0x561d180151cf1)))) (q (q (q (w 0x1dea082c0b117cd 0x17c058412f9636 0x5d42d68b010a72 0x520aec1ff0a9e) (w 0x10c3cf401584aa 0x3c941d6856a82c3 0xeb41ea416d840a 0x5b60b685190a3e)) (q (w 0x5864068c4b02c1 0xb32047c20d011d 0x3fc41b4171855a 0x3abc6ca8ef682eb) (w 0x6de0e98ba5033a 0x520e7c2ff1209 0x10f40d841e386f6 0x2a411141e9802a))) (q (q (w 0x109c121847104ae 0x7b600a8df7086e 0x206c36d81c711a1 0x7c600a8881035e) (w 0x27ec0d781c7002d 0x7e600a88771022 0x85c0e18683110d 0x29144da8a9f143e)) (q (w 0x1c3438786c31252 0xeec0f881f90e0e 0x107c0bf82e71dd2 0x5c1c883990736) (w 0x6c42b881af07de 0x546fb81e903da 0x7e605d826e8387 0x236c45d84730b79)))))) (q (q (q (q (q (w 0x109c03b82e703f2 0x178c71782df083a 0x10f420480490bc2 0x540e1826f1bee) (w 0x7b20e1c1c306e6 0x109c12b843d06e6 0x7a411241ed802a 0x47c52b41c38386)) (q (w 0x545b78399061a 0x7e618d801483d3 0x520ffc2990029 0x37dc00a42098542) (w 0x90e1d880148473 0x520c6c18d0029 0x5fc00a418b8316 0x6260c4801482ff))) (q (q (w 0x520c2c1850029 0xe2c00a4247871e 0x5ce0b9801484ab 0x520c0c1810029) (w 0xe5400a42678722 0x9e61c9801484eb 0xc5214cc3990029 0x52400a42a183c6)) (q (w 0xa6e14d80148293 0x52151c3210029 0xa5c00a42ad8712 0xb261d78014852f) (w 0x52165c1e31051 0x115c00a42cd9622 0xbfe238801485a3 0x52181c3030029)))) (q (q (q (w 0x3e400a43159572 0xc6e5bc801481f3 0x52186c30d0029 0x302c00a43219786) (w 0xcf61b180148663 0x5219fce2f0029 0x29a400a43479c0e 0xcd619a80148693)) (q (w 0x52192c3250029 0x24f400a435d9a2e 0xdee63e801486c7 0x521bec1e31af5) (w 0xe9c00a437f872e 0xcee0f1833a8707 0x52075c1e301d5 0x1b3c00a4387878a))) (q (q (w 0xe2e26c80148713 0x521c7c3cd0029 0x3a5c00a4391991a 0xe361c680148727) (w 0x521cac7a10029 0x35d400a43979dce 0xe8e1f080148733 0x521d3c3e90029)) (q (w 0x3a7400a43af9a26 0xede28980148763 0x521ddcc170029 0x2a0400a43bd896a) (w 0xf1642a8014877f 0x5208cc1190029 0x101400a43c7951a 0xf561ec8014879b))))) (q (q (q (q (w 0x521a9c3530029 0x2e2c00a43d787b6 0xf6e6e2801487b3 0x5201fc03f0029) (w 0x10bc00a43dd87ba 0xfa6204801487c3 0x521ffcf5b0029 0x102c00a4405881a)) (q (w 0x9360f1824c8813 0x52205ce9b0029 0x106400a440d96b2 0x107e20f80148833) (w 0x52210c4210029 0x95c00a442f8a3a 0x10c6713801484af 0x192219cb230029))) (q (q (w 0x3a400a406583c6 0x10ee562801481d3 0x52220c4bd0029 0x10d400a444f8a5e) (w 0x10de21b8014886b 0x520d8c1b10029 0x112c00a4447888e 0x60e0c180148897)) (q (w 0x520f2c1e50029 0x3b400a425984b2 0x11465b7801481db 0x5215dc2bb0029) (w 0x25cc00a406380c6 0x996132801488a7 0x58a226c44d0029 0x2e400a416383c6)))) (q (q (q (w 0x5a60b480148173 0x520bbc1770029 0x55c00a415382a6 0xbde17b801482af) (w 0x520aac1550029 0x3b0c00a40498092 0x1166611801488af 0x5222ecab10029)) (q (w 0x71c00a41318262 0x12e0f1804a802b 0xd1c006c3eb0019 0x1dc0f1c451038f) (w 0xfae5b28bd902ca 0x3a222fc1c30a41 0x118e2268243082e 0x14dc29e8361034d))) (q (q (w 0x5c20d812309f2 0x7c6ed8247035e 0x70c436845b1c46 0x69e22f822508be) (w 0x6aa215c13d0855 0xfac09180dd09f6 0x6bc108801700ae 0xd1c1c484a102fe)) (q (w 0xbc006843f08c2 0x392c21280a90066 0x21b422d8e23003e 0x70c00081d50876) (w 0x6ba006c1a708be 0x2e6c16b402f88be 0x14f448183e309a6 0x26ec3a3821706ca)))))))) (q (q (q (q (q (q (q (w 0x1b0c36d8e6b13ba 0x2d946fe86c70d92 0xf8c19b40338246 0x21cc43f89f70b56) (w 0x5c440888510fa 0x1b5c27c80d080af 0x203440b881f1e0a 0x22f2068c81b1002)) (q (w 0x59407682750736 0x15c06880330246 0xce00b801f0622 0x2b3c1cd816504e9) (w 0x238c4fd8123117a 0xc4401988771022 0xbc1128017003e 0x340d3845f0386))) (q (q (w 0x340e1825c801b 0x1e2006c1c30332 0xcac461402f85f2 0x27dc27c881f1206) (w 0x7a019c017068a 0x8e429040578472 0x21b45ec8e2280f3 0x42a0d3c7410d9a)) (q (w 0x1e4121838d005e 0xa6c02b8247055a 0x108a017c00d0472 0x68c06d40578112) (w 0x111a06dc3b50352 0x9ec06d83b30aa2 0x10a4007831505be 0x10bc22886d301fa)))) (q (q (q (w 0x5206dc131077e 0x33a443b881113f6 0x6bc00b88250ea2 0x5fc20f82e702f2) (w 0x5613382990736 0x39fc1ae83ed0761 0xb7c6fd8251086a 0x7e4151842905b2)) (q (w 0x2e40f68057002a 0x148400ac02f001a 0x104406787d08217 0x18340d18f710066) (w 0x7142ac82f5034e 0xfec29e84450892 0x50c18d85390946 0x10dc1e5805f002e))) (q (q (w 0x3b41cd80770456 0x3cc41f8825104f6 0xb6416f8dfb067a 0x7c0fc82a30852) (w 0x2e401780150216 0x36c21a4015801a 0x1641c280950232 0x1444774899502fe)) (q (w 0x3405c823903da 0x72404a844a805f 0x14840308a57082e 0x26540bf805902f2) (w 0x5401785111dd2 0x36c08c4015801a 0x73c46240598472 0x256337806191ca))))) (q (q (q (q (w 0xbc02c838302f2 0x193405c823903da 0x148400a800d044a 0x12200ac015044a) (w 0x4641db8421087a 0x24941aa402f8472 0xed419a822f0306 0xe0c081832504ce)) (q (w 0xf5c017818d0316 0x664017c239049e 0x3600a800d0093 0x71a00ac1750ed9) (w 0x114414c82210152 0x91c00f40cf81f2 0x3b612a801e81b7 0x8e40c1833502b1))) (q (q (w 0x50e0bb84228217 0x2940984159801a 0x116a052c29f086a 0xb9c6668f090196) (w 0x3a4121894f0562 0x41c0810d0342 0x2942bb8177002e 0x3a600681590312)) (q (w 0x10ec20d83d514ad 0x2940bac189003e 0x3a400681590312 0x73455980d281d3) (w 0x29407481d3080e 0x34e0ac800d0312 0x29fa032c06503e9 0xb4421a40e984ca)))) (q (q (q (w 0x13c46d81990176 0x10640c4804904de 0x332024c0d3001a 0x554112404f836e) (w 0x2ee02481ed0aee 0x156467d849f0475 0x14dc16c81cb0346 0x26408f83cd01ea)) (q (w 0x114421e84d5085e 0x2940988119077e 0x62402481770472 0xe74024400d801a) (w 0x742006c0bb001a 0x193c00640a59d4e 0x10f40aa400d8092 0x11342598a568093))) (q (q (w 0x4f424240bb8472 0x3c057854b183e 0x110c1f483cd0816 0x7a421784510262) (w 0x34211830d0176 0x10ba024c049087a 0x126024800700f2 0x2ee147832f0389)) (q (w 0x34e2a583fb0a6d 0x118c42280a90175 0x7b40678577035e 0x2a600680d30002) (w 0x2ee1ae83ed079d 0x111c0d883e502d1 0xac16f82c10852 0xefc22880bb086a)))))) (q (q (q (q (q (w 0x3411c81310232 0x33e14d84628177 0x33c07ac41b0531 0x47e02480bb0aee) (w 0x47c29d805f03c5 0x33c07c82990442 0x33e02480bb0aee 0x3e602480bb003d)) (q (w 0x185c03f8e130ba1 0x388c3fe827710da 0x3e40fc83770856 0x140a48a570946) (w 0x6bc00b80bb019e 0x295c07a80490152 0x2a405d80cf000a 0x201444340498092))) (q (q (w 0x159a03fc06f0fce 0x43c30284230986 0xfa41c185310362 0x148421e800d0bc2) (w 0xed2067c0790092 0x36c02440f59402 0x353c43640f983da 0xc44212823f1c46)) (q (w 0x6bc00b80ed04ce 0x33c02481650316 0xa0207cc1ed01f2 0x47e6be810f88de) (w 0x9408f820d0215 0xed45008343070e 0xb62085c39b0582 0x38d208fc135027a)))) (q (q (q (w 0x1f9409ace6b16ae 0xffc1818077083a 0x5560fc82d90bea 0x5660dc8b6503b5) (w 0x1c1c03f81351bf9 0x373420e81590d86 0xf9439c811f02aa 0x42c133831103f2)) (q (w 0x7c40d882e70472 0x1a1a085c1af002e 0x41c410811f8b56 0x42c40b881f153e) (w 0x15c40d781f1002e 0xe0c17381b11da6 0x340bf818d0316 0x8e4067804902ca))) (q (q (w 0xacc107410781f2 0x14c430285670ada 0x367c0bf85e107d2 0x42e11c838302f2) (w 0x8e0118025067d 0x207c69481f50f81 0x1d046be810f100e 0xe6c011882502be)) (q (w 0x341c13381830686 0x42c1bf83ef0446 0xe0c6cf82e705f2 0x1240b2818d0316) (w 0x5c05c823901f2 0x33c0068107035e 0x3e602480db004b 0xc446ed829110d9))))) (q (q (q (q (w 0x5c0b280ed04ce 0x33c01281af01f2 0x960128e230092 0x5a2024c17f00d1) (w 0x33e0b5803d0342 0x1a40e984130019 0x960128049004a 0x1482024c1af1af9)) (q (w 0xb0a076c43d0362 0x3e6006802503da 0x148407c80b900b1 0x42c290405981da) (w 0x10f4006805901da 0x1a2012c025044a 0x9202cc1d30882 0x2a40ba40b98286))) (q (q (w 0x940c480b90176 0x2e608c801e8153 0x4641df850d181d 0x94006874d079a) (w 0x3601281890152 0x36006839d0151 0xedc22b843d1549 0x3404f81310232)) (q (w 0x63476940258472 0x94006809f0316 0xc3a012c00d005e 0x662017c03f0592) (w 0x21da006c00d004a 0xeb429b4025832e 0x3403c819a807f 0x2a62288228813f)))) (q (q (q (w 0x3c16085a105bd 0x6c42178451077e 0xc9a007c00d013e 0x2a4057800f027a) (w 0x4c4186842f000e 0x148404f80b9001a 0xee2007c00d0336 0x16841b3409f8d1a)) (q (w 0x46422882d905c2 0x1e4006800f082a 0xd8412d400f8a42 0x34007819a80f3) (w 0x2a611c80db001f 0x62c0c6822304ad 0xb0407a40b9884e 0x341ba80b88177))) (q (q (w 0x5a05cc0a9001e 0x99c32b839b0516 0x4ac4f687350442 0x62c054800d0eda) (w 0xef206dc00f031a 0x36c0f280bb1402 0x3c006817f0706 0x2ee29080b90152)) (q (w 0x29c2057c0af0615 0x11bc6fe40db8d86 0xce4012807f02be 0x33a406d82670622) (w 0x1b0c34e87070e8e 0x9619a81590d8e 0x9406dcd2b1041 0x8c0048657002e))))))) (q (q (q (w 0x5e408180af0306 0x6346cf838305ce 0x3c0b2817f0316 0x3405480bb082a) (w 0x5aa004c5210172 0x24007817f0cde 0x3432c800d0336 0x3e325800c8013)) (q (w 0x26006864b0011 0x524011c1530335 0x63a012c009001a 0xbe1188283005e) (w 0xc4416f823f05c5 0x464060839b0582 0x5dc0ab8259077a 0x14840068009004a))) (q (w 0x8b4166806a8153 0x74c1fa83c90c16 0x5dc0ab802f0152 0x240068025029a) (w 0x12c00d0336 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695883),(1,454634856566621551944209795503267858464774),(4,1294382),(6,1884206),(7,2039854),(8,8264798949741574537249),(10,74961887327287846869483654),(11,14362787926),(12,130869909533786226404089873),(13,131957167767759),(14,581894384839842749094849404950),(15,1917106),(16,87971601817615),(17,1117019712724918318),(18,9150666024538145505326),(19,8892389116449130143859),(22,33853797202363193859080249),(25,56829527426906984994210541569772888146),(26,1008920128266493985),(27,61149295034321960945753504327458455586),(29,9187491972433573027873),(30,8301953654364767748129),(31,123709152624794),(32,12214255649),(33,34155991682703462462791694),(34,4564077006535383658608659358941318),(35,557135888315051691075982991500),(36,819742003801505815),(37,1072090532207275337998464704534),(38,72846267147453198103879727),(39,8264965591175064076321),(41,581894386057327857961223323679),(43,136354878374003),(44,15100788769),(45,708172734500528820218369409055),(48,69521499733069779044368416),(49,136349039394862),(50,307045703955067151167474892825),(51,127243907144467899847467030),(52,10604478497),(53,85772108693537),(54,2454456322406842629050850762940448),(55,123707273224246),(56,63472184558449734371762190),(57,132506251944089),(60,36573216024530230370885646),(61,87421711753366),(63,11806929617149453795360),(67,9187564045424397779089),(68,1761395),(71,8892344040315849678878),(72,85771571658785),(74,69521499733069779044294688),(76,87420906364974),(78,127243907144467899847467033),(79,26296350438138847948963871),(80,8671005660219421483147),(81,123155906527265),(82,6752278533935486582922),(85,8670933598773535981683),(86,14429650968),(88,7600707155339020124207),(89,614091105937186054678360162475),(90,1085481322938622097),(91,6715330999843625779233),(94,64684246689392452439253131),(95,240186966941230172021448769553),(96,100066228879406),(97,1013428677374115997),(100,131953543487535),(101,97021979058146242017361942),(102,123155772538913),(103,8301967190452954169377),(104,41210936217151952927231320315168219166),(105,123709353574514),(107,1121520012877594657),(108,1053928084376207393),(109,15503441950),(110,15704719384),(111,1058469621383012486),(112,36574286124867380379582496),(115,56831271426894235268499945912483307554),(116,1008893738108370977),(117,4206235996806088712202),(119,116560246309013),(121,72846303838283764163731502),(125,106394143028113660692848672),(127,1035928528602734689),(128,4746383458970722347661785047441430),(129,132503030833198),(130,510079356632272149642579329071),(132,255044967754003262176997089294),(137,819738698756382743),(140,129204562903086),(142,3467930593980750763120406401560156361378422831),(143,108505704541429080049254448),(151,337599989490908789311275045379361833607200),(159,704545),(163,1035951069262037025),(164,11611234350),(165,59489240974877389944358554225391034390),(166,1040424983082360878),(167,100953571006960863132860430),(168,12214755382),(171,8523359626942741372974),(173,215),(174,8301962662114248228911),(176,4178567610930157226200157911375902),(177,1342132619454013450),(179,8892344067253883641887),(180,15101214877),(181,86871888592929),(182,136904298455185),(183,7600882804521855770671),(184,1010265462141132823406800273433),(185,10671595675),(187,14429708334),(189,511804786755282129721090455014657052999714),(190,11474816119501614219289),(191,1286299),(192,10671579283),(194,10671579275),(195,1058463570847686771),(196,1302683),(197,1269907),(201,103367622153040725921095702),(202,8321769497),(204,1917111),(205,1892466),(206,123155503128600),(207,123709554925713),(208,14161666199),(210,1040455223813464266),(214,309521583406471140555536924704),(215,1761394),(217,309521583406453126156691890208),(218,1441214006856851488),(221,12987449133545797451801),(222,10551893420373029634070),(223,132506319429747),(224,37783396411920547626352665),(226,14228750536),(231,69521130482891247806177312),(234,1917075),(235,1441182120482643985),(238,716157013214765191),(240,31133418915283602346598425),(245,247725469376651278),(247,123709622001779),(249,61356564410153483244929038),(255,15772000427),(259,1085462629361762350),(260,15771984011),(266,166029410197518),(268,247723820377620494),(269,4206335084793312657414),(270,968361341395017863),(271,94018043199622),(273,124804368777350),(274,2039922),(275,2373319253934111589751169952899106),(278,95117554827398),(279,99515601338502),(282,67707483562114764608946209),(286,194621209395299),(288,86743637538542289527496718),(289,98415552807026),(291,12013887643),(292,581894384839842749096392917023),(293,9187564045424532250829),(294,62480652685583583982843168605641965590),(297,1117015867252506713),(301,26296202859673312393682958),(303,16107331696),(304,124528251687765581783891993),(305,1058470167984726155),(307,12617924778),(308,71032288009629259174928499),(309,39881505337842623694847602782835703855),(310,4868347825001918953385699486392367),(312,123708548259985),(313,5030631862445970836595770831593519),(314,12617859226),(316,12617924762),(318,8855256894083166822423),(319,4605615709386669192257265234823796636101754935),(322,93696215596118192817561625),(325,36573216047057574356574222),(326,1823976541990764550),(327,123709286916303),(329,1085462628623540270),(330,1841990940500246534),(331,11611234443),(332,11946770586),(334,15200662114420499152913),(336,1378164161628233746),(338,1053936882281431087),(339,132506252378321),(345,123709622419609),(346,1445740694684819478),(347,1035907085977788447),(348,1805998431794724936),(349,963881383549460595),(350,277330306866150144393750110242),(351,14832697501),(354,114912522731674),(355,61146921975065661993044060364001869858),(356,12684992669),(357,55012028466725677159202870),(358,123705729687699),(362,8855473096552094556231),(365,123709286916241),(366,86871620321313),(367,96768433111086),(369,4464382312055279239200),(370,123709890896079),(373,479138343840596640478122039811007288967193),(377,299613227610234533879222730786),(378,5030592233855168493473991294713886),(379,129207381893277),(381,127243907144467899847467039),(382,1040445326933696657),(383,13557194866),(384,797231703320035375),(386,43525904654474289323786272),(387,14942425704640249831496),(395,15100747921),(396,1085495068646342832),(398,62265066808017147323080719),(399,37480722275694266527842348),(400,12617859231),(401,819754100241612915),(404,1085491219147604110),(406,8892393607402762928297),(408,103364831731866),(413,4206091864025759563782),(416,74962293200719308578742414),(418,846820507706706249576388157522),(420,12416622746),(424,3724368744993763753526966644780789643459313678),(425,100616723710103),(427,1072086300081431446061037387807),(429,1121520016233332893),(430,15772303499),(433,12617703571),(439,1695927),(440,824256599686324359),(441,1499250),(443,98967590625448),(444,111064097464474),(445,13557530771),(446,91284894117780385517895718),(452,95117487751214),(453,117657341878387),(455,57128497300358411217584175),(456,87421443268753),(457,846777345595490438),(458,98967993155738),(459,1080951332146298992),(460,103364831731869),(463,34155954825249060334985233),(464,1099002567986659442),(465,1053940179675463727),(466,4612194978515621511185),(467,8633769856713981050927),(469,132506251927705),(470,15101305032),(471,14765605021),(472,129207784521867),(477,87421711728785),(478,846776797584769139),(480,1010265462141132823407404638240),(481,100953570727747032017616910),(482,129204562944139),(483,14765670559),(492,14765605023),(493,12617777311),(494,129206509437085),(496,16442933362),(498,124808731189362),(499,1544765462204956694),(503,15235178610),(507,1049465171377447046),(509,14295916658),(510,70730646913613844368941103),(512,119310904819827),(514,128656686080047),(516,8670789457197181001843),(517,14765711507),(518,14094516383),(519,34155991763778153507840032),(525,14161436786),(529,1117019165787865203),(535,819748601005752435),(536,132506923581613),(537,12617924767),(542,15436898419),(551,134156190376050),(552,12148097178),(553,11946770591),(555,100617327558790),(556,12147990675),(557,15705309280),(558,14430060691),(564,990911229396074611),(567,136351656902713),(579,1058469621853167731),(587,616564265563687257995042103411),(591,1008923428546789520),(595,1013427577795747955),(596,1522279351851835410),(605,14362435699),(612,7261716728910819203424703360581662),(613,1121520013012082833),(616,36574175475925384050245657),(618,1058470171608981619),(627,129206509060238),(635,3579060206902842753046),(642,12987052816778052313120),(646,15100797085),(647,123709421101171),(648,123155906756641),(650,3481903),(653,1012731670813146644380595273760),(656,1917043),(657,9187491972433707212945),(658,963881381267652723),(661,9150598488137598763160),(674,115462613713011),(676,91277921235013572783104045),(714,108202698242195238399959087),(717,846820506821127387566534443087),(745,255041945144283810672975011862),(761,129206509445262),(764,51684530623402246461054990),(773,123155772473377),(786,247724369865023502),(798,11806479219253095694365),(799,871584749322576784880501506073),(802,4464580488031405129753),(803,136355885252797),(828,129206509035667),(835,108505704541429080116363312),(841,4464359791308229099552),(842,2213820975621899239441),(845,15089887040847405711394),(846,3449143),(849,3547439),(853,4464630027627306311705),(854,29319661111355401872654367),(861,1396146123604959254),(862,1035951070201561121),(865,3383583),(869,3514655),(870,3547423),(872,14647165183078376472610),(875,1116992773749678110),(879,11031603344631304355874),(881,1008918480274292890),(885,4169216388078565064718),(887,100952906554882888905129998),(892,3383607),(904,3547457),(907,132506923581645),(912,69518990660566599514447894),(922,711649014735487006),(925,61056435924611024069853206),(929,131949717233711),(930,1035908187906162790),(932,8265069173412978876431),(934,2040035),(937,1080944184179867760),(943,257522661221303457866307723295),(946,1080987069696835665),(950,1116972981198831736),(957,5030631862445306618670890688569376),(961,1085481323139948679),(977,8855364983772758269967),(1018,126454307012669),(1020,11806997156850347401248),(1022,15705161806),(1025,927828394858102817),(1048,927821796849270862),(1051,1008886590141939808),(1056,34153888569210582989979662),(1064,98967590600828),(1069,34154220687175000105730080),(1078,15704965174),(1123,932332544376094855),(1134,1053965465220816927),(1165,13429788191944845393964),(1172,3383655),(1176,9150621011627119288416),(1177,9150621011629736509529),(1178,69518842983037269615321177),(1179,26297162157928486757777430),(1180,871584749913088801011032358944),(1184,128657893105695),(1185,2941215),(1188,3449209),(1193,3383599),(1195,8670987641968527491206),(1206,824246703410593939),(1210,4464634531776756580384),(1212,2629935),(1218,1058469621786099919),(1222,1441214006924009504),(1223,14206428078128464511811598),(1225,932333094467477639),(1226,123155906691105),(1231,1396182408629731366),(1232,14508844018487257410519054),(1235,1085491219751624864),(1242,3514721),(1244,1445708812874547232),(1245,3481935),(1247,24181431311148993462222862),(1249,114363102478471),(1250,80273610948732),(1256,36574286156372784414244886),(1257,4464634531777025081376),(1258,2629943),(1259,2029358041783033077782),(1260,26599578080273431238426646),(1261,195611453197918226425913270294),(1262,3449175),(1263,2810143),(1264,26599578080260235488083990),(1265,3383639),(1269,1292563332980850710),(1270,819735405792378934),(1275,9150593984536427307062),(1277,1117015865104793657),(1278,113810192195723),(1285,1080993118353481875),(1291,2213825487468333629454),(1293,3383631),(1295,911198830801286066893874798640),(1297,87421711753358),(1303,128653330300989),(1305,2066251526631850164238),(1309,1013396787845799966),(1310,14508844000472858901004302),(1314,3481969),(1316,129206173802669),(1317,1040445877024710791),(1318,1441182670238515217),(1322,136351858475181),(1328,129207784521771),(1329,299615645461887276137289482254),(1331,38219483505848382429570116017480400910),(1341,2213825487468602064910),(1345,1916979),(1354,13208332681418425950255),(1360,129206509420686),(1361,72846488503903778604712080),(1370,34154183771167204275593238),(1376,123709018054801),(1380,1085497268072218825),(1385,129206710821018),(1388,131951059410991),(1391,1360149213027319846),(1392,3449191),(1400,128658296512614),(1409,1589839395790716960),(1411,10469924892),(1412,8486186851289478258712),(1413,1013397337668722827),(1415,14905419600110645796898),(1417,129206576603334),(1418,12986944727638752886809),(1419,2066283061725987340310),(1420,36574175471422334782791712),(1421,34155733468823775514845216),(1423,16926990841650492131688462),(1424,1441220603993653277),(1429,34155733486843123370377230),(1433,6752323580377926148246),(1435,29319698112917294823981070),(1439,6973639401789924311054),(1442,29319698112943136233275424),(1448,13097638680886774136866),(1450,24181431311140196295327758),(1457,3514711),(1458,10551929453568162258970),(1461,132506721067057),(1462,1013410532143874201),(1469,11437373169657520209951),(1481,127243907144476693860114454),(1482,4381495706021261461097490666356870),(1484,129206508904529),(1486,4169432579003828797472),(1487,1441205211099496473),(1490,123155504037921),(1495,130305953980587),(1497,4868332964280395761704454691864623),(1504,12618036865563303231567),(1512,1117015867454570701),(1516,10551929453568162258958),(1537,7637771781922016583734),(1542,118208171499662),(1543,103915862720668),(1545,98416425255046),(1546,118208238706835),(1550,8892339564757392293904),(1555,129207784562858),(1560,116009148244110),(1565,8486511180284925698087),(1568,87421443252359),(1572,711647911263723535),(1573,927828394320977935),(1574,12322888959833724805134),(1580,129207717437594),(1585,26296202859679909463449614),(1592,87971601784979),(1626,9150666047630171045977),(1629,255041945181199821217651351566),(1633,9150548930945954291766),(1634,74959009283906837427200087),(1636,1117015863091470423),(1638,1117015867252736089),(1642,127004197142558),(1644,927820696397815889),(1647,8855364996965891448886),(1650,7600878300365559554063),(1654,1035941172315086919),(1659,1117019159747502185),(1660,824246703410593945),(1684,8486430102296889712670),(1686,2213861516815712436238),(1689,8486430115490425069607),(1693,963870386016215063),(1697,9150620988537844391975),(1700,12322780866295170981919),(1701,100949106358957323512569887),(1702,11437373169657520111647),(1705,1441214007192444960),(1708,23878056036510077672480790),(1710,252227419736555537),(1713,1035914785915191329),(1726,963870386419859479),(1735,129207381909651),(1739,129206576603271),(1772,1360130521329647633),(1773,16644915320),(1775,4612231005115496464416),(1791,270241818246037521),(1793,113260167282749),(1794,108202661326189092844003375),(1799,12987052816778924843040),(1802,10604142622),(1804,3210003715043029680153),(1805,819738704729284624),(1806,1121528812259319953),(1809,15704768542),(1812,10201489432),(1814,10551893420373096783894),(1816,98967590600819),(1818,1116992772810154000),(1820,34155733486838174024327200),(1823,15033327712),(1841,16108044400),(1842,13872496536165609562167),(1845,1117005969499996217),(1860,1116978477548707933),(1861,963853891463290969),(1866,13825368142),(1874,14362239062),(1875,824252750724522122),(1878,87971601719435),(1882,1008919576832491553),(1883,15704653840),(1891,1008923972597653593),(1892,16107069552),(1893,16643981427),(1894,1008919575892967457),(1895,279803768576640410460558196758),(1897,1080993112984207494),(1899,36574175471422334178689049),(1900,39881505204134218898388170430679998496),(1908,123155906789409),(1909,86871888822305),(1919,927828394321231905),(1921,16926990787607296603275286),(1924,11807033199947459985440),(1927,8486322008206566809616),(1936,1035914782559182865),(1937,8855473083357954695207),(1940,86871888756769),(1941,1117015863494377505),(1946,255039526407083772286255489046),(1973,247724370334834713),(1975,1080977165501472815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3401282370045 0x53411640258012 0x6040c2800d0292 0x94011802f8012) (w 0xe22011c009001a 0x192c01140258132 0xc441714023801a 0xef408c80c10736)) (q (w 0x40c16f823f046e 0x14840bb81570292 0x55c0a4820700c6 0xb24035406382ee) (w 0x18c0e98c7104ea 0x9400780f3045a 0x8c40a48293005e 0x5dc0068157046e))) (q (q (w 0x32004c0230012 0x3432c80090336 0x23141b0875e8013 0x221c410890519ee) (w 0x3b2c752866f1d92 0x2d52006c01b0112 0x1482007c05500a2 0x24006c43d001a)) (q (w 0xaac36f837c8047 0xabc36f8162804b 0x23140918f34805f 0x221c3a18821120a) (w 0x224752866f0036 0x1460048521087a 0x19bc031c0d70145 0x1182011c02300a2)))) (q (q (q (w 0x1ef2028c077091e 0x1ae42888c51c3a 0xa1c4dd8c270ddd 0x9145ec898f0d92) (w 0x2dac51e40998246 0x214409180990b82 0x10c433780891d4a 0x2a600482450a42)) (q (w 0x2a4045807d00d5 0x10c4337800900ae 0x19bc482843d0a42 0x8c33781511042) (w 0x5ac1d58e2880af 0x1ae33781950146 0x1142011c02300ae 0x48c004898f050e))) (q (q (w 0x231202bc0891d4a 0x15c03b808b09ce 0x91433785210012 0x24011866f120a) (w 0x19bc443866f1042 0x3202bc06b0047 0x15c011866f00c6 0x52c271400d8012)) (q (w 0x119403b80988047 0xf7c6768b131542 0x27741a7861f09c6 0x9145b286c70d3a) (w 0x241441088870246 0x2433780891d4a 0x18e0068165087a 0x6d456f80251aa5))))) (q (q (q (q (w 0x18c290402585e2 0x199c27e82bc80c7 0x186c18989110cd2 0x48c6318a33131a) (w 0x1b0c38386c71292 0x10e4007407d97b2 0xb1c3b5802f1236 0xb3c1ac82ab0da2)) (q (w 0x23143a1898d1aa6 0x291428a870711f2 0x1b0c120866f1d92 0x48c5ec82190d92) (w 0x3c0448016801f 0x242e4858d0cbe 0x235c1b0807c801f 0x19bc0448ecb109e))) (q (q (w 0x18c2c68009001e 0xaf2007c06301b6 0x28cc5c984fd0626 0x3b2c1b082fb18c6) (w 0x48c5ec82190d8e 0x16340048089002e 0x3c031864b0bee 0x3a52007c06301b6)) (q (w 0x36c004800f0116 0x177a007c52100c6 0xd6414382ab006e 0x354c4c682cf06c2) (w 0x1454383884f0e86 0x2f6436486c3148a 0x109c764858d0012 0x22433788d70a42)))) (q (q (q (w 0x62c1f989c4805f 0xbc03b84e71542 0x19bc29080890976 0x3b2a017c063001e) (w 0x192c00b88e50492 0xbc3378089004e 0x1582007c063001e 0x74744876d1732)) (q (w 0x3c29040278002 0x3e0a8806301b6 0x196c007402f8cb2 0x18e327800e806f) (w 0x239203ec4f900d9 0x2414462825300da 0x19bc7648ecb1d4a 0x1b6017803700c6))) (q (q (w 0x107423284690acd 0x38a204ccd4b189a 0x10c26887bd062e 0x1d0c67b8ced0116) (w 0x3b247658ea5118a 0x1b403180090cde 0x207a01bc02f006e 0x196c407864f00fa)) (q (w 0x20340178817001e 0x582021c0371036 0x134469487c11476 0x207c32d85ab101e) (w 0xbc401788170c9e 0x2044004800f1036 0x146a01bc0370086 0x5c417482ed05d6)))))) (q (q (q (q (q (w 0x1b638387470087 0x1f671689df0325 0x2f041b484a505e5 0x25244ee86690cca) (w 0x352c5a2872908ce 0xac59940a987c6 0xdc423280d506ee 0x5fc1238b3700ea)) (q (w 0x1429285e102ca 0x1601c8133000e 0x1ca430c89dd1781 0x1420e8d4b0152) (w 0x1604582e705d2 0xc20e8a611341 0xd5c001c72f1a92 0x38a403e811b000a))) (q (q (w 0x3b1c03083e30212 0x213c47c80891d4a 0x10c42e481bf120a 0x4c004808b087a) (w 0x16472891901fe 0xeb43de82711c51 0x138404c8dd909fe 0x277428a89bb050e)) (q (w 0x107436386c90bc2 0x2404585d31c5a 0xa015c8d707c6 0xc5c3de801905de) (w 0x48408a811b1c52 0x2404585c90056 0x235c1f1884f11f2 0x246448280050cb6)))) (q (q (q (w 0xdc00788c5087a 0xe290802f00c6 0x1607183e306a1 0xe70a866f0005) (w 0x2400084570745 0xbe278819e8057 0xe007836f0005 0x3e3ee83170f75)) (q (w 0x3dc23285f9085d 0x22c01e841d0186 0x5a42a783af03de 0x38a44628743090e) (w 0x74c004866f0146 0x2c1c0bf800302b6 0x148400181df03b2 0xdc0358002806f))) (q (q (w 0xe633780a2806f 0xf409981291389 0x19bc25d8e290a1e 0xc0ef803902b6) (w 0xbf41bc4037806e 0x19c446e403982fe 0x265401b8039084e 0xe60018ee90146)) (q (w 0x3400d80350055 0x3ba40bf8039087a 0x33a006c0370006 0x340ad84a70cde) (w 0x3ca2006c0370006 0x74c01d8eeb0a46 0xd618486128057 0xe4774817f00ad))))) (q (q (q (q (w 0xdc1b7800d0006 0xac29584008073 0x74c01c8167134e 0xdc006800302b6) (w 0x87c21740039c2a 0x72c01480b0801b 0x304c0e84037839a 0x9e201cc0090162)) (q (w 0x34ca01dc453167e 0xee201ecc3b1c72 0x73202bc35f0196 0x18e04681d1017a) (w 0x10bc19182370549 0x4e40e8406b8746 0x102400480b1001a 0x45c767408d8006))) (q (q (w 0x239467688871d16 0x5c3378e29118a 0x97c1c880890133 0x87404c8ec88153) (w 0x1024054800d1882 0x266290864b0006 0x26432580890129 0x25632780030312)) (q (w 0x26607e80770075 0x1f7c3ec863d0f7d 0xff2054c7f906be 0x342178409052e) (w 0x25400180090c9a 0x282c29040af8c96 0x192c21e8095015e 0x2e60d08544815f)))) (q (q (q (w 0xc05780bb918e 0xdbc0018189012a 0x30ec6964095812a 0x6740fb82f106be) (w 0xe6c325825f18e2 0x241c583db001a 0xa403b804102b6 0xc0e981cb039a)) (q (w 0x49c0084095812a 0x2be4fe809b174a 0xc0c4864f0129 0x342048520812b) (w 0xf437540bd8006 0x14f4100807708de 0x102c60a8c0d011a 0xc00484050cae))) (q (q (w 0x21cc4a4827e807b 0x2c6c383870b1186 0xbc4664846f1e12 0x2c1c881048183) (w 0x21dc04e87d08017 0x3c24060870b11c6 0x97c04a82f11992 0x27600480030016)) (q (w 0x97c04e803d002d 0x1eaa01ec095017a 0x26fc4a988c3053a 0x1d940e88077059e) (w 0xbc40608c41025a 0x4346648066813b 0x1dc3d781d11882 0x1c2c4a982cf1bb2))))))) (q (q (q (q (q (q (w 0x27ec43b898d0e0e 0x107404e88b711c6 0xbc404480170a4a 0x10bc14380950012) (w 0x3b24001803d000e 0x151404c84e6807b 0xbc400180090a42 0x24000800d04be)) (q (w 0xc01e80bb007a 0x29201ec0030312 0x115c01d845300ee 0xc0048089030e) (w 0x2433787430a42 0x13e445a4067807a 0x1d4422a85631186 0xa1c19040998e5e))) (q (q (w 0x1a8c6a982cf0736 0x2640a7409d8e22 0x149420e809d0e5e 0x1dc46380070cb6) (w 0x1d9456c813b03a2 0x26609d88c703ba 0x196c65a81f30a49 0x22fc3b28077000e)) (q (w 0x7440ee809911be 0x24033813b118e 0xf601e80950006 0xf200ac6590029) (w 0x38fa01ec0030312 0x107429e8bb31656 0x3dc666840d078e 0x241c5800d0016)))) (q (q (q (w 0xa403b815b012a 0x74c0c481cb039a 0x19e7648003007a 0x74c4b68cf9009d) (w 0x13c0578066809f 0x6240e581cd0052 0xf601e81d30006 0x13e69986bb0f99)) (q (w 0x38a44438e8b00ad 0x5c08683630736 0x114471840578cde 0x183c2e086e3175e) (w 0xeec06380c50c22 0x2c02b81d10396 0x10143a684d50862 0x18447280030012))) (q (q (w 0x193401e864b0cde 0x10240064057817a 0x1e040bd400d8006 0xd2c78486f905d2) (w 0x45c35584f70196 0x38a444388c5109e 0x19e237866f1d96 0x22466680170bee)) (q (w 0x2f40058057007a 0x108c2c680090006 0x15e71f80570112 0xd7c270824507cd) (w 0x3a2c6768905022e 0x5c3378e29110e 0x256326864b0012 0xc0411983230729))))) (q (q (q (q (w 0x3104096807b1546 0x149438b85d7012a 0x1c21781ff0012 0xf43a6864d00ae) (w 0x3334033407b8006 0x2fa033c0171882 0x94c46287bd19b2 0x19c04cc66f012b)) (q (w 0x19e0038525083a 0x224033858d0845 0x15c2fb80030012 0x38fc290807b007a) (w 0xe52033c65b00af 0xe4c09b816f071e 0x193c004801508ae 0x149420e8098802b))) (q (q (w 0x54003813b03ba 0x193c0048067030e 0x61a02bc0570006 0x5600180150cb6) (w 0x15e29080571c7d 0x2f4411983491729 0x15641da83d10496 0x72c52481a30426)) (q (w 0x26c25984af01e2 0x19e42138d8f06f6 0xc00684e715a6 0x139a033c057007a) (w 0x15c0018067014e 0x15e02b836f0a42 0x15a011c3e30045 0x31c202bc0030312)))) (q (q (q (w 0xd41bb406783f6 0x9a422c849b0b76 0x33420681ff0bae 0x304c00580f708a6) (w 0x540c3800d006e 0xa40ad803d0012 0x15c0e981cb039a 0x126c19640158006)) (q (w 0xc2420682690bae 0x3dc066845906ee 0x304c14c821f0016 0x10f42188263006e) (w 0x56c01e8009002a 0x74c0e581cd0052 0x10ba00ac00300ae 0x54290403580ba))) (q (q (w 0x4200ac0030312 0x26c3058ba500ce 0x27f40e581cd0052 0x3104074401183a6) (w 0x440b9860b019a 0x560018057002a 0x73201ec09511c9 0x109c22e40578126)) (q (w 0xd601a806a80cf 0x3404682051829 0x1ae32d80150006 0x1ee05882050395) (w 0x11a046cc3101ee 0x108c1198ac90192 0x7fc2eb8075008f 0x72c6098299072a)))))) (q (q (q (q (q (w 0x3164102816d05b6 0x234206803f07a6 0x540358187001a 0x2312046c0030012) (w 0xe6c143866f060a 0x23401c82790532 0xc03581870012 0x3a9c03d81d08073)) (q (w 0x61c01c84570532 0x54001800900d6 0x115c75382988073 0xc1028b0b0396) (w 0x87c14c406b802a 0x54286800280f7 0xfdc24b40398072 0xe542118b130692))) (q (q (w 0xaec0d282e50396 0x109c6c7867901fa 0x3400a800315a6 0x37c01c800d00ce) (w 0xe41b780150072 0x81402b40398a42 0x75c4bc8dd880af 0x38a446288870f7a)) (q (w 0x5402b80090cde 0xe4003842f050e 0xe400380ab0006 0x33b2033c5210112) (w 0x18644f184dd0cb2 0xbbc52689750e0e 0x38a43de836d09fe 0x196c3378ecb1d4a)))) (q (q (q (w 0x193c09d88c700ae 0xc00a803900ce 0x3401a40398012 0x73416681cb025a) (w 0xc00a8b6d0406 0x4b405e400d8012 0xb345b682030396 0xd600a80030072)) (q (w 0xe6001816d0029 0xed42eb8499008d 0x143429d803f00ea 0xcc40ad800918b2) (w 0x2c2c609829903fe 0xe405b80f7002a 0x72c0e6802900d6 0x34001803503a6))) (q (q (w 0x8241a9400d8a42 0xa400480b10812 0xc00681cb039a 0x72c05c803503a6) (w 0x1484001803503a6 0xd02001c0030312 0x3624580a71496 0xdca00ac0030449)) (q (w 0xc0cd40298006 0x331476c876c806b 0x3394045804e8073 0xbc43838a330df2) (w 0xd7c439403f931a 0xd7c40340478f9a 0x10c48240678f82 0x30ec12287d511ce))))) (q (q (q (q (w 0x1c1c0458a3313b6 0x1ae71686c30e8e 0x21dc3e38043110d 0x1d1c10a806b10f2) (w 0x1b2436185150e0e 0x10e0458a331c5a 0xb9c17780870f49 0x1be4036406b8012)) (q (w 0x2c52036c9d7069a 0x12c04f87510d0a 0x21cc69988bb118a 0xc02188b70f9a) (w 0x91403640438012 0x204440388171042 0x200440987c1101a 0x1f52021c0090086))) (q (q (w 0x1a74004835f0046 0x21f2011cae113ba 0x8c43b87c703c2 0x11bc0048e2d0d8e) (w 0x35f4021804700ce 0xd4288815b002e 0x1bc59087e68087 0x82c026406d910e)) (q (w 0x3c8c1228f0f0fea 0x1c1c1dc806d13b6 0xfc6ae8a330d86 0x34ea01fc08b1c5a) (w 0xc004803f035e 0xee45608e02807f 0x1be43d58707093a 0x3dac1a68d5d1ede)))) (q (q (q (w 0x1f344398d330226 0xd40218009007e 0x2c8456087e0807f 0x206c3cf8707093a) (w 0xd3417882ef0df2 0x136410800913ae 0x201c40b82450092 0x24001803f0f82)) (q (w 0x1f3a01fc0350086 0x8e1af8023015a 0x127428c854b0acd 0xbbc4408e1b00d6) (w 0x1c1c011807f05e2 0x2471686c70d86 0x11c001804908de 0x19c0218035007e))) (q (q (w 0xbc2704023807e 0xf8c1a686ff16c6 0x132c2378d63048a 0x10416e88031afa) (w 0x74c0ad813f00d2 0x2401a80430046 0x2a0c55a40238052 0x37418881ea805f)) (q (w 0x1ff4045886d003e 0x8c71180230012 0xe9a011c0230332 0x5cc03180b7000e) (w 0xc00480cd174a 0xfe29e83d8800f 0x9e414c8077167d 0x672021c00903a2)))))))) (q (q (q (q (q (q (q (w 0x1524442404783ee 0x13042018935063e 0x2c6c50f8b9d1266 0x254c178893908e6) (w 0x26d43868a450e0e 0x2442033c98d0e1e 0x22043ec82d500ca 0x9cc001877b00ce)) (q (w 0x70448840658012 0x11c032812f0fb2 0x5c666819b04e6 0x172400a846f02b6) (w 0xba032c0090006 0x1f4443b8067822e 0x1f34033887280d7 0x3334731806b1636))) (q (q (w 0x11bc0ad8017000e 0x8c0048065002a 0x183c0be834a80cb 0xc8421985d70622) (w 0x3c245cf82e70736 0x62408b80cb0e76 0x1f7c0d987dc80cf 0xf8c08e406780ce)) (q (w 0x22dc47188db050a 0x1ae00180090fa2 0x11bc035804700cd 0xd42e48ccd002e) (w 0x8c032801502b6 0x22140e08886808f 0x104032c7c710ee 0x56c6668017008e)))) (q (q (q (w 0x7f401e4047802a 0x40420e83db0ffe 0x386447c873b0736 0x37418881c1022e) (w 0x333400f845b1bb6 0x5400b81890012 0x8c0ad8047000e 0x54666801700ca)) (q (w 0x8c0ad8047000e 0x3c3c040803a800f 0xd2c027834d0622 0x1e6a01ec1890012) (w 0x45c3e687d5073e 0x275401e404784fa 0x2b64023803d9e12 0x11e004802308de))) (q (q (w 0xe4027c647089d 0x814585805707b6 0x6240698009008e 0xd400181af002e) (w 0xe60118007002a 0x81402b81410395 0x3c3c2d48644808f 0xb9c17783190f76)) (q (w 0x34c08b803d0012 0x1f3201ec0030312 0x9141778d2d0102 0x1f543df879b0752) (w 0x113c023803d0fbe 0xd401c850d07c2 0x240c481af002e 0x11bc00380230006))))) (q (q (q (q (w 0x13c05b4039802a 0xc0c483db01a6 0x1c011803903a6 0x11ac15c4039802a) (w 0x12a43d280e70e66 0x166c02386390222 0x278c22789d309c2 0x9841f083a91436)) (q (w 0xfe444082a7110e 0x330c0e283e31632 0x31640d780d3002e 0x209c02080090312) (w 0x1f9c44287c710f2 0xc0cd887d00de 0x54237803910e6 0x376201cc0070046))) (q (q (w 0x1bf414387bd0a2a 0x28bc1a583210ce2 0x37470c81170736 0x11bc05b8a830ffa) (w 0x11c0ae8017002a 0x8c01c84050312 0xe443680070012 0x1e0148003035e)) (q (w 0x374004802f1cc5 0xb1415a80a88047 0x3b4c6cb800907ba 0x4001842705fe) (w 0x28f43128b08805f 0x17cc244807715b2 0x3b4c6cb8009005e 0x4001842705fe)))) (q (q (q (w 0x13fc126402f800e 0x350c174894913ba 0x96c51986c70482 0x278201ccbd918c6) (w 0xca40b283df199a 0xdcc00b84e71542 0x2c2201ec4270006 0xf403b825b0072)) (q (w 0x5c2378009005e 0xbe001800706e6 0x300c43b83291101 0x330c3d2801d1dae) (w 0xbc3e3887d110a 0x357400b842705fe 0xc003837308de 0x56c6be80350012))) (q (q (w 0xbe0018373002a 0x116c4da81bb08c1 0x27641a086ff07be 0x13fc188807716f6) (w 0x376c06e801f0072 0xc1b980090046 0x5c6be802f10da 0x5401a846f02b6)) (q (w 0x8e001800706e6 0x14244da8ddf0c7d 0x1341a688110dfe 0x9140248821103e) (w 0x8c3e08807102e 0x2400a846f006a 0x1442011c00306e6 0x88a011c02300b2)))))) (q (q (q (q (q (w 0x6c27382ff014e 0xc0c48001084e 0x37455a8e628037 0x88c4ab402f90da) (w 0x139c17f80a70073 0x2840018189084e 0xd4011803d82b6 0xafc1094047800e)) (q (w 0xf1c05a8783001a 0x7340d08031005e 0x5c05388c7022e 0x40d783110486) (w 0x2406e801f0312 0x1c1b980150046 0x11c43680470006 0x2da003c00306e6))) (q (q (w 0xdcc02381d50312 0x1e00380230006 0x30ea006caf11209 0x9a011cd43003a) (w 0x9e0bf86c30e8e 0x30ec3a4884111bd 0x22c699402f9022 0x2a52018c6ad1466)) (q (w 0xb5447f8bd91286 0x2d42023c81b0f46 0x276c11e82a906b2 0x2f64120898f1ab2) (w 0x3c8c47680470246 0x206c3d18843117e 0xbda023c0090006 0x350c6ac40498aa6)))) (q (q (q (w 0xbc40188e6b06c2 0x5c0048123005e 0xbc0688810805f 0xc0ad8017008e) (w 0xbe00a80350b92 0xbc466f8a63002d 0x2204439887d19ca 0xbc43b81af110a)) (q (w 0x5401a80030012 0x1c1c1ac8024805f 0x1b243618f030a2a 0x23d4425891102ca) (w 0x2400e805300b6 0xcea00ec1230b92 0x274400983330106 0x27c12d885b1e06))) (q (q (w 0x238c46f8931106e 0x48c011801d13f6 0x109c17f80010012 0x4e0ad80170006) (w 0x206c40f84f91631 0x7636b8811102e 0x16ac20784651385 0x27dc440887d13da)) (q (w 0x740098877110a 0x417f815b002e 0xc004802f084e 0x19a2009c015006a) (w 0xa2c7328031044e 0x13dc481836109f2 0x1b1c4a4808b0432 0x138200ec1231c5a))))) (q (q (q (q (w 0xf8c2ca89db005a 0x1c4233801d048a 0x277457080330946 0x240458e2d0d8e) (w 0x33b200ec0170246 0x1e2c33484e10d02 0x27c02584f90e82 0x39ac69988bb1186)) (q (w 0x17dc0018009003a 0x4c0ad80170246 0x22da00ec035002a 0x744fd8c3b13b6) (w 0x56c00b80090246 0xbd200ec035002a 0x13e44108ddf035a 0x8e36b8811103e))) (q (q (w 0x540ad8017003a 0x157c58180e0803b 0x140dc40259bbe 0x1d443a386cd1436) (w 0x2c3c1448a7a805b 0xc1c34282950d36 0xb42828e0f0782 0x221c012836b06d2)) (q (w 0x339403e811b0242 0x22144fb887310fa 0x201c413887910ee 0x240ad8017003a) (w 0x7600a80350b92 0xbfc029802700b5 0x9e0918003084e 0x20dc6ae8c1d1385)))) (q (q (q (w 0x24091802713f6 0xc21382ff0002 0x92013c15b002e 0x9c011402589f2) (w 0x4c00e815b002e 0x643d24023802a 0x3ec4e18751091e 0x21e443b888513da)) (q (w 0x5c0118807104e 0x109c00082ff02b6 0xc0048013003a 0x4e0018373002a) (w 0x762a389b90c79 0x230a011c42d0761 0xd32013cd431ab2 0x1c1c04586f91a66))) (q (q (w 0x9c1b0898d1466 0x48c004804705e2 0xb61fd8984804f 0x1e451e82ef001d) (w 0xc5c6258721048a 0x51409180270756 0x12007c009000e 0x646ff86950e5e)) (q (w 0x1f9c1d483170f4a 0x1bc43e8ce510e6 0x3c4138879110e 0xe2002c0070012) (w 0xbfc016828f1b2e 0x5c00284270002 0x1724001803502b6 0x350a002c0150026))))))) (q (q (q (q (q (q (w 0xeac3f0400f86c2 0xe7c50b881b0752 0x914003880d1896 0x66004879f05de) (w 0xbfc39a828f1385 0xc2138001005a 0x1324178811e804f 0x5c00c808f008e)) (q (w 0x5436b881f02b6 0x172400380271042 0x335440b82450026 0x2400288070006) (w 0x8d2002c00306e6 0x109c27382ff012e 0x2654001806902fe 0x13d40754013800a))) (q (q (w 0xb4c27084e300aa 0x1d241f18d4b037a 0x1b2c5b180131d6a 0x1bf437f85151376) (w 0x5479589fb1a9a 0x79c01a86bd1876 0x1a40c880090246 0x1409f80410006)) (q (w 0xb4c14382988033 0xb61888009048a 0x18cc25185710741 0x2b8433483451c0a) (w 0xc004894913ba 0x1e0431d8668805f 0x381437a89290542 0xc004821b051a)))) (q (q (q (w 0xc4042802c8063 0x394092802f0dd2 0x4744cf834d0622 0x5fc0098eb51a52) (w 0x200405180690b92 0xc66a8817048a 0x13e436b80090082 0x1409f80151e56)) (q (w 0x3c82009c0191022 0x2b642328a671976 0x132c1ad8eff1892 0x74c004802b0c96) (w 0x4c1d58041027e 0x1403480070052 0x2b6465d82b68033 0xb6c0cd8eff1892))) (q (q (w 0xacc21380c308ca 0x5fc02483af01a6 0x4fc0e980090a9e 0xa400983ab0082) (w 0xc0028069000e 0x1a1c01384c88057 0x207c12282f10b56 0x205c41086d71036)) (q (w 0xeac00c802b19aa 0x1a401480410026 0xc004800502b6 0xbc458b4005800e) (w 0x7c73183610622 0xd846ed40139bb6 0x9e4f58e2c8033 0x22c013800f163d))))) (q (q (q (q (w 0x1ef41ef8050801f 0x35744ec8c63118a 0x13e4188807d004a 0x116c00680190026) (w 0x240918ddb003e 0xc0d7801710da 0x4e00a8035000a 0x4e00980051c45)) (q (w 0x4e00980050331 0x388c00980051281 0xd043fe4013800a 0x48c03c800f00ee) (w 0x6bc42d80171cc6 0x91400a8ddb0032 0x244368035001a 0x7c18880130006))) (q (q (w 0x3e0028e23000a 0x66400780590025 0x107401f4005800a 0x1cbc3a883c30ac2) (w 0x11f404082f1013a 0x4e09688c6801f 0x9e22d800f1d6d 0x60008013074d)) (q (w 0x31041cb80630ea5 0x624000401384be 0x600380030012 0x74c008899301d1) (w 0x1dc2398cba8023 0x7343a288310596 0x3104100800900c6 0x20dc00b80070722)))) (q (q (q (w 0x90c01d402980c6 0x2c0c48003063a 0x87a005c009000e 0x1c0218299024e) (w 0x4a015c0030486 0x4e0038003035e 0x8040c48ead0055 0x1e72015c0071882)) (q (w 0x299a007c7ed001e 0x288c1cd8077074a 0x1c00781fb0732 0xaa007c009003a) (w 0x24002801305e2 0x9b4007826a803b 0x1d940ad801700c2 0x7456c8035000a))) (q (q (w 0x3e002801b0012 0x43fe80271cc5 0x14004800f003a 0x1c6208028801f) (w 0x310400982f101d2 0x440ad80350012 0x1c00781d318e2 0x8465d4013800a)) (q (w 0x2b643058ecd0eca 0x1040088013028e 0x2400781d3027e 0x3e01a8005000e) (w 0x18c009c24300f5 0x3104001815b0312 0x6e00280070722 0x1ebc3dd8e350049)))))) (q (q (q (q (w 0xd741f280228043 0x127c0594023878a 0x303c2ac832107a6 0x10c438b840d078e) (w 0x10c11283ef0836 0x84177800b025a 0x5c1128009000e 0x6c01a815b00c2)) (q (w 0x1400780230312 0x8c01b81fb0006 0x1c00180090312 0x5a005c01b000a) (w 0x21b400c81cf004a 0x376c3fe845b035e 0xd4001800b002a 0xd401e400b8036))) (q (q (w 0x2c00080050016 0x128c2064001800a 0x17414c8311126e 0x7341f1810d00be) (w 0x91476681cb006e 0x4fc020801102e6 0x40a3860b03a6 0x1c00480350036)) (q (w 0x29540224001800a 0xf1460780ef0462 0x72c01b82b3025a 0x31641ed815d01a6) (w 0x80c00180090312 0x2e0028001000e 0x40398015003a 0x1a4a007c007000a)))) (q (q (q (w 0x376c122831105e2 0x3400f8e6310da 0x3c0018009044a 0x140008073006a) (w 0x5cc1da400d800e 0x8b4117829904ce 0x264c4fe8243043e 0xb34001800d001f)) (q (w 0x1c00280010406 0x24433880d8801b 0x4a004c00902ba 0xc62081891616) (w 0x2a008c007059a 0x140008011002a 0x400680110012 0xb34101800f000a))) (w 0x1400380030002 0x306e6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h32 h59 h61 h95 h96 h97 h109 h123 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3961,(R u1 Z11 1),(R u1 Z11 1)⟩,Z808,(R u34 Z1811 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z310,Z4046,Z310,Z310⟩,(R u82 Z1009 82),Z2040,(R u61 Z3184 61)⟩,⟨⟨Z471,Z4155,Z471,Z471⟩,Z1214,Z2235,Z3579⟩,⟨Z656,(R u61 Z1457 61),(R u34 (R u18 Z2560 18) 34),Z3858⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3980 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z864 65) 82),(R u109 Z1880 109),Z2932⟩,⟨⟨Z341,Z4079,Z341,Z341⟩,Z1069,Z2063,Z3337⟩,⟨Z530,Z1280,Z2267,Z3644⟩,⟨Z703,(R u32 Z1512 32),(R u123 Z2635 123),Z3899⟩⟩,⟨⟨⟨Z185,Z4008,Z185,Z185⟩,Z922,(R u98 Z1936 98),Z3001⟩,⟨⟨Z382,Z4111,Z382,Z382⟩,(R u82 Z1113 82),(R u34 Z2128 34),Z3452⟩,⟨Z562,(R u82 Z1329 82),Z2342,Z3724⟩,⟨Z752,(R u34 (R u1 Z1663 1) 34),Z2691,Z3919⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4027,(R u65 Z237 65),(R u65 Z237 65)⟩,Z970,(R (R Z2009 u111 111) u119 119),Z3087⟩,⟨⟨(R u1 Z414 1),Z4138,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3521⟩,⟨Z616,(R u32 Z1401 32),(R (R Z2459 u47 47) u64 64),Z3791⟩,⟨Z784,Z1751,(R (R Z2752 u119 119) u125 125),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3965,(R u65 Z26 65),(R u65 Z26 65)⟩,Z816,(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z318,Z4051,Z318,Z318⟩,Z1026,Z2044,Z3197⟩,⟨⟨Z498,Z4159,Z498,Z498⟩,Z1227,Z2242,Z3615⟩,⟨(R u109 Z660 109),Z1478,(R u98 (R u82 Z2586 82) 98),Z3863⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3984,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R Z900 u2 2) 18),(R u109 Z1893 109),(R u123 Z2952 123)⟩,⟨⟨Z345,Z4091,Z345,Z345⟩,(R u18 Z1077 18),(R Z2089 u45 45),Z3353⟩,⟨Z541,(R u18 Z1293 18),Z2271,Z3683⟩,⟨Z717,(R u32 Z1516 32),Z2647,Z3904⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4012,(R u1 Z199 1),(R u1 Z199 1)⟩,Z937,(R u98 Z1944 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z389,Z4116,Z389,Z389⟩,(R u82 Z1121 82),(R u34 Z2137 34),Z3464⟩,⟨Z588,(R (R Z1363 u31 31) u59 59),(R Z2354 u45 45),Z3760⟩,⟨(R Z772 u111 111),(R u34 Z1714 34),Z2700,Z3924⟩⟩,⟨⟨⟨Z261,Z4031,Z261,Z261⟩,(R u18 Z974 18),Z2014,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4142,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1184 32),Z2211,Z3539⟩,⟨Z620,(R u32 Z1407 32),(R Z2483 u111 111),Z3800⟩,⟨(R u32 Z789 32),Z1778,Z2767,Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3972,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z827 u96 96),(R u98 Z1836 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z330,Z4057,Z330,Z330⟩,Z1051,Z2051,Z3319⟩,⟨⟨Z516,Z4163,Z516,Z516⟩,Z1235,Z2255,Z3619⟩,⟨Z671,(R (R Z1495 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z906 82),(R u34 Z1906 34),(R Z2963 u125 125)⟩,⟨⟨Z349,Z4099,Z349,Z349⟩,(R u18 Z1087 18),(R u109 Z2102 109),Z3395⟩,⟨Z545,(R u18 Z1305 18),(R u109 Z2311 109),Z3697⟩,⟨Z721,(R Z1547 u96 96),Z2656,Z3911⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4016 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,Z949,Z1958,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z400,Z4120,Z400,Z400⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3489⟩,⟨Z595,Z1381,(R u109 Z2362 109),Z3764⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1735 98),(R u61 Z2718 61),Z3931⟩⟩,⟨⟨⟨Z287,Z4036,Z287,Z287⟩,(R u18 Z984 18),Z2018,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R u65 Z441 65),Z4147,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1191 32),Z2223,Z3553⟩,⟨Z646,Z1428,Z2488,Z3828⟩,⟨(R u32 Z793 32),Z1790,Z2795,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3976,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),(R u61 Z2918 61)⟩,⟨⟨Z334,Z4061,Z334,Z334⟩,Z1058,Z2055,Z3327⟩,⟨⟨Z524,(R Z4167 u126 126),Z524,Z524⟩,Z1267,Z2261,Z3635⟩,⟨Z695,(R (R Z1499 u95 95) u125 125),Z2623,Z3881⟩⟩,⟨⟨⟨Z172,Z4002,Z172,Z172⟩,(R u82 Z912 82),(R u34 Z1917 34),Z2977⟩,⟨⟨Z374,Z4107,Z374,Z374⟩,(R u18 Z1095 18),Z2117,Z3439⟩,⟨Z551,(R u82 Z1322 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3716⟩,⟨(R (R Z748 u31 31) u47 47),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2678,Z3915⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4022,(R u65 Z226 65),(R u65 Z226 65)⟩,Z961,(R (R Z1984 u47 47) u55 55),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z404,Z4134,Z404,Z404⟩,Z1161,Z2170,Z3496⟩,⟨Z612,(R u32 Z1395 32),(R Z2381 u126 126),Z3774⟩,⟨(R u32 Z780 32),(R u98 Z1740 98),Z2745,Z3936⟩⟩,⟨⟨⟨Z302,Z4042,Z302,Z302⟩,(R u82 Z998 82),Z2025,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R u65 Z449 65),(R Z4151 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1200 32),Z2229,Z3572⟩,⟨(R u109 Z651 109),(R Z1442 u96 96),(R Z2538 u97 97),Z3832⟩,⟨(R u32 Z797 32),Z1799,Z2878,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3962,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z810,(R u34 Z1813 34),Z2898⟩,⟨⟨Z314,Z4047,Z314,Z314⟩,(R u82 Z1011 82),Z2041,(R u61 Z3185 61)⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,Z1215,Z2236,Z3602⟩,⟨(R u109 Z657 109),(R u61 Z1465 61),(R u34 (R u18 Z2561 18) 34),Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3981,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z866 65) 82),Z1881,(R u123 Z2940 123)⟩,⟨⟨Z342,Z4081,Z342,Z342⟩,Z1070,Z2064,Z3339⟩,⟨Z531,Z1285,Z2268,Z3665⟩,⟨Z713,(R u32 Z1513 32),Z2636,Z3900⟩⟩,⟨⟨⟨Z186,Z4009,Z186,Z186⟩,Z926,(R u98 Z1937 98),(R Z3013 u126 126)⟩,⟨⟨Z383,Z4112,Z383,Z383⟩,(R u82 Z1115 82),(R u34 Z2131 34),Z3460⟩,⟨Z564,(R u82 Z1331 82),Z2343,Z3745⟩,⟨Z755,(R u34 (R u1 Z1666 1) 34),Z2692,Z3921⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4028,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),Z3091⟩,⟨⟨(R u1 Z417 1),Z4139,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3524⟩,⟨Z617,Z1403,(R (R Z2460 u47 47) u64 64),Z3792⟩,⟨(R u32 Z785 32),Z1763,Z2753,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3967,(R u65 Z28 65),(R u65 Z28 65)⟩,Z818,(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z320,Z4053,Z320,Z320⟩,Z1027,Z2045,(R Z3203 u64 64)⟩,⟨⟨(R Z510 u66 66),Z4160,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1229 u96 96),Z2250,Z3616⟩,⟨(R u109 Z663 109),Z1479,(R u98 (R u82 Z2587 82) 98),Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3985,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z901 82),Z1894,(R u123 Z2953 123)⟩,⟨⟨Z346,Z4093,Z346,Z346⟩,(R u18 Z1081 18),(R u109 Z2091 109),Z3359⟩,⟨Z542,(R u18 Z1297 18),Z2273,Z3684⟩,⟨Z718,Z1525,Z2652,Z3906⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4013,(R u1 Z205 1),(R u1 Z205 1)⟩,Z938,(R u98 Z1948 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z392,Z4117,Z392,Z392⟩,Z1129,(R u98 Z2145 98),Z3465⟩,⟨Z590,(R (R Z1364 u31 31) u59 59),(R u109 Z2356 109),Z3761⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1715 34),(R u61 Z2705 61),Z3926⟩⟩,⟨⟨⟨Z262,Z4032,Z262,Z262⟩,(R u18 Z981 18),Z2015,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4144,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1186,(R u123 Z2212 123),Z3540⟩,⟨Z621,(R u32 Z1412 32),(R (R Z2484 u111 111) u128 128),Z3813⟩,⟨Z790,Z1779,Z2778,Z3947⟩⟩⟩,⟨⟨⟨⟨Z88,Z3973,Z88,Z88⟩,(R Z829 u96 96),(R u98 Z1837 98),(R Z2911 u128 128)⟩,⟨⟨Z331,Z4058,Z331,Z331⟩,Z1052,Z2052,Z3321⟩,⟨⟨Z518,(R Z4164 u126 126),Z518,Z518⟩,Z1239,Z2256,Z3620⟩,⟨Z677,(R (R Z1496 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3872⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3995,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z907 82),(R u34 Z1910 34),Z2965⟩,⟨⟨Z353,(R Z4101 u126 126),Z353,Z353⟩,(R u18 Z1088 18),(R u109 Z2103 109),Z3397⟩,⟨Z546,(R u18 Z1306 18),(R u109 Z2320 109),Z3703⟩,⟨Z723,(R (R Z1548 u96 96) u126 126),Z2670,Z3912⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4017,(R u1 Z212 1),(R u1 Z212 1)⟩,Z950,(R (R Z1979 u47 47) u55 55),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z401,Z4121,Z401,Z401⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3491⟩,⟨Z601,(R u123 Z1383 123),(R u109 Z2364 109),Z3765⟩,⟨Z777,(R u98 Z1736 98),(R u61 Z2720 61),Z3933⟩⟩,⟨⟨⟨Z288,Z4038,Z288,Z288⟩,(R u18 Z985 18),Z2019,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1192,Z2224,Z3559⟩,⟨Z647,Z1436,Z2513,Z3829⟩,⟨(R u32 Z794 32),Z1791,(R Z2804 u126 126),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3977,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z840 1) 18),Z1850,(R u61 Z2919 61)⟩,⟨⟨Z335,Z4062,Z335,Z335⟩,Z1063,Z2056,Z3328⟩,⟨Z525,Z1268,Z2262,Z3637⟩,⟨Z700,Z1500,(R u123 Z2629 123),Z3895⟩⟩,⟨⟨⟨Z174,Z4004,Z174,Z174⟩,(R u82 Z914 82),(R u34 Z1918 34),Z2978⟩,⟨⟨Z377,Z4108,Z377,Z377⟩,(R u82 Z1103 82),(R u34 Z2119 34),Z3441⟩,⟨Z555,(R u82 Z1323 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3719⟩,⟨(R (R Z749 u31 31) u47 47),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2679,Z3916⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4023,(R u65 Z231 65),(R u65 Z231 65)⟩,Z962,Z1988,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z405,Z4135,Z405,Z405⟩,Z1167,Z2174,Z3500⟩,⟨Z613,Z1398,Z2435,Z3784⟩,⟨Z781,(R u98 Z1742 98),(R (R Z2747 u119 119) u125 125),Z3937⟩⟩,⟨⟨⟨Z305,Z4043,Z305,Z305⟩,(R u82 Z999 82),Z2028,(R u61 (R Z3149 u45 45) 61)⟩,⟨⟨(R u65 Z450 65),(R Z4152 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1202 32),Z2230,Z3575⟩,⟨Z652,Z1447,Z2541,Z3847⟩,⟨Z804,(R u34 Z1801 34),(R (R Z2880 u55 55) u64 64),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3963,(R u65 Z24 65),(R u65 Z24 65)⟩,Z812,(R u34 Z1814 34),Z2901⟩,⟨⟨Z316,Z4048,Z316,Z316⟩,Z1021,Z2042,(R u61 Z3187 61)⟩,⟨⟨Z486,(R Z4157 u126 126),Z486,Z486⟩,Z1218,Z2240,Z3613⟩,⟨Z658,(R u61 Z1466 61),(R u98 (R u82 Z2577 82) 98),Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z890 18),(R u109 Z1886 109),(R u123 Z2941 123)⟩,⟨⟨Z343,Z4085,Z343,Z343⟩,Z1072,Z2067,Z3341⟩,⟨Z532,Z1288,Z2269,Z3670⟩,⟨Z715,(R u32 Z1514 32),(R u123 Z2640 123),Z3901⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4010,(R Z190 u66 66),(R Z190 u66 66)⟩,Z935,(R u98 Z1942 98),(R Z3016 u126 126)⟩,⟨⟨Z387,(R Z4113 u126 126),Z387,Z387⟩,(R u82 Z1119 82),(R u34 Z2132 34),Z3462⟩,⟨Z565,(R u82 Z1332 82),Z2344,Z3756⟩,⟨Z761,(R u34 (R u1 Z1668 1) 34),Z2697,Z3922⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4029,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z972 18),Z2011,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z420 1),(R Z4140 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1181 u95 95) u119 119),Z2200,Z3525⟩,⟨Z618,Z1404,Z2474,Z3794⟩,⟨Z786,Z1768,Z2756,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3969,(R u65 Z29 65),(R u65 Z29 65)⟩,Z821,(R u98 Z1828 98),(R Z2908 u119 119)⟩,⟨⟨Z328,Z4054,Z328,Z328⟩,Z1039,Z2046,Z3317⟩,⟨⟨Z512,(R Z4161 u126 126),Z512,Z512⟩,(R Z1230 u96 96),Z2253,Z3617⟩,⟨(R u109 Z664 109),Z1481,Z2594,Z3865⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3986,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z902 82),(R u109 Z1898 109),(R u123 Z2954 123)⟩,⟨⟨Z347,Z4095,Z347,Z347⟩,(R u18 Z1082 18),(R u109 Z2096 109),Z3375⟩,⟨Z543,(R u18 Z1299 18),(R u109 Z2307 109),Z3686⟩,⟨Z719,Z1532,Z2653,Z3907⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4014,(R u1 Z206 1),(R u1 Z206 1)⟩,Z940,(R u98 Z1949 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z395,Z4118,Z395,Z395⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3467⟩,⟨Z593,(R (R Z1366 u31 31) u59 59),(R u109 Z2357 109),Z3762⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1723 34),(R u61 Z2708 61),Z3928⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4033 u126 126),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z982 18),Z2016,(R Z3123 u128 128)⟩,⟨⟨(R u1 Z426 1),Z4145,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1187 32),(R u123 Z2216 123),Z3542⟩,⟨(R Z643 u45 45),(R u32 Z1413 32),(R (R Z2485 u111 111) u128 128),Z3823⟩,⟨(R u32 Z791 32),Z1781,Z2782,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3974,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),Z2912⟩,⟨⟨Z332,Z4059,Z332,Z332⟩,Z1053,Z2053,Z3324⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,Z1260,Z2258,Z3632⟩,⟨Z680,(R (R Z1497 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3874⟩⟩,⟨⟨⟨Z139,Z3996,Z139,Z139⟩,(R u82 Z909 82),(R u34 Z1912 34),Z2966⟩,⟨⟨Z362,Z4103,Z362,Z362⟩,(R u18 Z1093 18),(R u109 Z2109 109),Z3399⟩,⟨Z547,(R u82 Z1316 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3704⟩,⟨Z724,(R (R Z1552 u96 96) u126 126),Z2671,Z3913⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4018,(R u1 Z213 1),(R u1 Z213 1)⟩,Z951,(R (R Z1982 u47 47) u55 55),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z402,Z4122,Z402,Z402⟩,Z1156,(R u98 Z2160 98),Z3493⟩,⟨Z606,(R Z1388 u95 95),Z2368,Z3771⟩,⟨Z778,(R u98 Z1737 98),Z2732,Z3934⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4039,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z986 18),Z2020,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R u65 Z446 65),Z4149,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1197 32),Z2226,Z3560⟩,⟨(R u109 Z648 109),Z1440,Z2525,Z3830⟩,⟨Z795,(R Z1795 u97 97),(R Z2805 u126 126),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3978,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R u65 Z859 65) 82),Z1852,Z2922⟩,⟨⟨Z336,Z4063,Z336,Z336⟩,Z1064,Z2057,Z3333⟩,⟨Z528,Z1273,Z2265,Z3639⟩,⟨Z701,(R u32 Z1503 32),Z2630,Z3896⟩⟩,⟨⟨⟨Z175,Z4006,Z175,Z175⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1922 34),Z2990⟩,⟨⟨Z378,Z4109,Z378,Z378⟩,(R u82 Z1107 82),(R u34 Z2122 34),Z3445⟩,⟨Z556,(R u82 Z1325 82),Z2329,Z3721⟩,⟨(R (R Z750 u31 31) u47 47),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2680,(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4025,(R u65 Z232 65),(R u65 Z232 65)⟩,Z966,(R (R Z2005 u111 111) u119 119),(R u123 Z3068 123)⟩,⟨⟨Z406,Z4136,Z406,Z406⟩,(R Z1176 u95 95),(R (R Z2191 u47 47) u59 59),Z3505⟩,⟨Z614,(R u32 Z1399 32),(R (R Z2456 u47 47) u64 64),Z3787⟩,⟨Z782,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2748 u119 119) u125 125),Z3938⟩⟩,⟨⟨⟨Z308,Z4044,Z308,Z308⟩,(R u82 Z1000 82),Z2031,(R u61 Z3182 61)⟩,⟨⟨(R u65 Z452 65),Z4153,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1211,Z2231,Z3577⟩,⟨(R u109 Z653 109),(R u61 Z1454 61),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨Z805,(R u34 Z1802 34),(R (R Z2881 u55 55) u64 64),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,Z814,(R u34 Z1815 34),Z2904⟩,⟨⟨Z317,(R Z4049 u126 126),Z317,Z317⟩,Z1023,Z2043,Z3195⟩,⟨⟨Z497,Z4158,Z497,Z497⟩,Z1224,Z2241,Z3614⟩,⟨(R u109 Z659 109),(R u61 Z1467 61),(R u98 (R u82 Z2583 82) 98),Z3862⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z894 18),(R u109 Z1892 109),(R u123 Z2942 123)⟩,⟨⟨Z344,Z4088,Z344,Z344⟩,Z1074,Z2068,Z3352⟩,⟨Z539,(R u18 Z1290 18),Z2270,Z3680⟩,⟨Z716,(R u32 Z1515 32),(R Z2643 u119 119),Z3902⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4011,(R Z191 u66 66),(R Z191 u66 66)⟩,Z936,(R u98 Z1943 98),(R Z3017 u126 126)⟩,⟨⟨Z388,Z4115,Z388,Z388⟩,(R u82 Z1120 82),(R u34 Z2134 34),Z3463⟩,⟨Z574,Z1341,Z2345,Z3758⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1669 1) 34),Z2699,Z3923⟩⟩,⟨⟨⟨Z244,Z4030,Z244,Z244⟩,(R u18 Z973 18),Z2013,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1182,(R u123 Z2210 123),Z3536⟩,⟨Z619,(R u32 Z1406 32),(R (R Z2482 u111 111) u128 128),Z3799⟩,⟨(R u32 Z787 32),Z1777,Z2757,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z824 u96 96),(R u98 Z1829 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z329,Z4056,Z329,Z329⟩,Z1048,Z2047,Z3318⟩,⟨⟨Z513,Z4162,Z513,Z513⟩,(R Z1234 u96 96),Z2254,Z3618⟩,⟨Z665,Z1490,Z2604,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z903 82),(R Z1901 u97 97),Z2958⟩,⟨⟨Z348,Z4097,Z348,Z348⟩,(R u18 Z1083 18),(R u109 Z2097 109),Z3380⟩,⟨Z544,(R u18 Z1302 18),(R u109 Z2309 109),Z3688⟩,⟨Z720,Z1534,Z2655,Z3909⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4015 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,Z948,(R u98 Z1950 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z399,Z4119,Z399,Z399⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3488⟩,⟨Z594,(R (R Z1367 u31 31) u59 59),(R u109 Z2359 109),Z3763⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),(R u61 Z2709 61),Z3929⟩⟩,⟨⟨⟨Z275,Z4034,Z275,Z275⟩,(R u18 Z983 18),Z2017,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u65 Z440 65),Z4146,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1190 32),(R Z2218 u111 111),Z3543⟩,⟨Z645,Z1423,(R (R Z2486 u111 111) u128 128),Z3826⟩,⟨Z792,Z1789,Z2783,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3975,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R u61 Z2917 61)⟩,⟨⟨Z333,Z4060,Z333,Z333⟩,Z1057,Z2054,Z3325⟩,⟨⟨Z522,(R Z4166 u126 126),Z522,Z522⟩,Z1262,Z2259,Z3633⟩,⟨Z694,(R Z1498 u125 125),(R (R Z2620 u55 55) u59 59),Z3875⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4000,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z910 82),(R u34 Z1916 34),Z2969⟩,⟨⟨Z373,Z4105,Z373,Z373⟩,(R u18 Z1094 18),(R Z2114 u97 97),Z3437⟩,⟨Z550,(R u82 Z1319 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3706⟩,⟨(R (R Z747 u31 31) u47 47),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2673,Z3914⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4020,(R u65 Z221 65),(R u65 Z221 65)⟩,Z960,(R (R Z1983 u47 47) u55 55),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z403,(R Z4123 u126 126),Z403,Z403⟩,Z1158,Z2166,Z3495⟩,⟨Z607,Z1394,Z2370,Z3773⟩,⟨Z779,(R u98 Z1739 98),Z2736,Z3935⟩⟩,⟨⟨⟨Z300,Z4041,Z300,Z300⟩,(R u82 Z997 82),Z2021,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u65 Z447 65),Z4150,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1199 32),Z2228,Z3561⟩,⟨Z650,(R Z1441 u96 96),(R Z2537 u97 97),Z3831⟩,⟨(R u32 Z796 32),(R Z1796 u97 97),Z2859,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3979,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R u65 Z862 65) 82),(R Z1877 u45 45),(R u61 Z2931 61)⟩,⟨⟨Z340,(R Z4064 u126 126),Z340,Z340⟩,Z1065,Z2059,Z3335⟩,⟨Z529,Z1274,Z2266,Z3641⟩,⟨Z702,(R u32 Z1504 32),(R u123 Z2634 123),Z3897⟩⟩,⟨⟨⟨Z184,Z4007,Z184,Z184⟩,Z917,(R u98 Z1932 98),Z2994⟩,⟨⟨Z380,Z4110,Z380,Z380⟩,(R u82 Z1109 82),(R u34 Z2125 34),Z3449⟩,⟨Z557,(R u82 Z1328 82),Z2341,Z3722⟩,⟨Z751,(R (R u32 Z1632 32) u64 64),Z2690,Z3918⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4026,(R u65 Z233 65),(R u65 Z233 65)⟩,Z967,(R (R Z2008 u111 111) u119 119),Z3071⟩,⟨⟨(R u1 Z411 1),Z4137,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3517⟩,⟨Z615,(R u32 Z1400 32),(R (R Z2458 u47 47) u64 64),Z3789⟩,⟨(R u32 Z783 32),Z1746,(R (R Z2750 u119 119) u125 125),(R Z3939 u126 126)⟩⟩,⟨⟨⟨Z309,Z4045,Z309,Z309⟩,(R u82 Z1007 82),Z2039,(R u61 Z3183 61)⟩,⟨⟨Z455,Z4154,Z455,Z455⟩,Z1212,Z2233,Z3578⟩,⟨(R u109 Z654 109),(R u61 Z1456 61),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨Z807,(R u34 Z1810 34),(R (R Z2883 u55 55) u64 64),(R Z3960 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
