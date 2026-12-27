import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2557794 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 131951999451166) (lf 548875) (lf 548875)) (lf 123708011454609) (lf 1679561) (lf 132507057856721)) (node (node (lf 43433863553039) (lf 131953878499386) (lf 43433863553039) (lf 43433863553039)) (lf 4094042157) (lf 123709085556881) (lf 139104597278908)) (node (node (lf 30238650343447) (lf 138554572243056) (lf 30238650343447) (lf 30238650343447)) (lf 133603213615283) (lf 120410617757850) (lf 3522881)) (node (lf 86322065875085) (lf 1414163272303001642) (lf 128108608413863) (lf 83572547584016))) (node (node (node (lf 10134560903) (lf 15033720928) (lf 10134560903) (lf 10134560903)) (lf 1417379) (lf 14027399367) (lf 134706483585203)) (node (node (lf 82209907429036952849072140) (lf 14630469699) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288719403) (lf 14295916691) (lf 3178773)) (node (lf 6715326495144419672198) (lf 16443187381) (lf 123709890977949) (lf 3391835)) (node (lf 18144022454287) (lf 68723570860077) (lf 136905372803241) (lf 133050571571216))) (node (node (node (lf 900812294652502150) (lf 11677491246) (lf 900812294652502150) (lf 900812294652502150)) (lf 8486322021408760414342) (lf 119860459298954) (lf 139104664576181)) (node (node (lf 7674638256168252850312) (lf 16912449614) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622097) (lf 16443416787) (lf 3195173)) (node (lf 1269787) (lf 12282388631) (lf 9298167940976811278492) (lf 3228009)) (node (lf 35736342749209) (lf 7084401006900703232156) (lf 129758144315562) (lf 131951596797976))) (node (node (node (lf 13624500363) (lf 123157516910646) (lf 13624500363) (lf 13624500363)) (lf 15637749897) (lf 15906611405) (lf 136905641238713)) (node (node (lf 12013723795) (lf 15435874405) (lf 12013723795) (lf 12013723795)) (lf 132504104607917) (lf 53332287234073) (lf 3424567)) (node (lf 120407060603027) (lf 106115288719513) (lf 1859683) (lf 3252619)) (node (lf 88521357631633) (lf 1441187618913452064) (lf 925799) (lf 131951865233436)))) (node (node (node (node (lf 1335431) (lf 11677319203) (lf 1335431) (lf 1335431)) (lf 319523) (lf 1630279) (lf 132506990739632)) (node (node (lf 43432789794823) (lf 12885450816) (lf 43432789794823) (lf 43432789794823)) (lf 11879686315) (lf 132505178546321) (lf 3195139)) (node (lf 87421443301523) (lf 133603213598867) (lf 68725987057755) (lf 3227973)) (node (lf 121508719763613) (lf 12685107379) (lf 127558852591782) (lf 10939924496))) (node (node (node (lf 11208351879) (lf 15704809578) (lf 11208351879) (lf 11208351879)) (lf 1482925) (lf 14027399305) (lf 134156727763122)) (node (node (lf 97316511015049) (lf 15704342595) (lf 97316511015049) (lf 97316511015049)) (lf 3154468879) (lf 14698569875) (lf 3490073)) (node (lf 84122774184073) (lf 9002857885867424759956) (lf 121510733389981) (lf 3244381)) (node (lf 1288047087694561294) (lf 68723839311901) (lf 1117020816129196200) (lf 86871619387416))) (node (node (node (lf 2885804043) (lf 11677769774) (lf 2885804043) (lf 2885804043)) (lf 7046766631) (lf 7315497035) (lf 136905641074869)) (node (node (lf 1812111379) (lf 128657491050586) (lf 1812111379) (lf 1812111379)) (lf 35737416572945) (lf 16443416725) (lf 3326245)) (node (lf 32437539397643) (lf 1515577) (lf 53332555800609) (lf 3309933)) (node (lf 53330676293663) (lf 1581231) (lf 139104396091627) (lf 86871887822876))) (node (node (node (lf 95118293049483) (lf 131953610063926) (lf 95118293049483) (lf 95118293049483)) (lf 90068884478223274941366282) (lf 5436465227) (lf 16712007864)) (node (node (lf 14161436819) (lf 16912449637) (lf 14161436819) (lf 14161436819)) (lf 132503030800529) (lf 1558296054712647754) (lf 3391803)) (node (lf 120407194820755) (lf 136901614297241) (lf 133056343859362) (lf 3449251)) (node (lf 123705863954585) (lf 12953559201) (lf 876623) (lf 10603487262)))) (node (node (node (node (lf 89070240874630) (lf 12482723875) (lf 89070240874630) (lf 89070240874630)) (lf 1368227) (lf 15503777927) (lf 1085497268139327664)) (node (node (lf 87420906365063) (lf 12885729344) (lf 87420906365063) (lf 87420906365063)) (lf 11879686285) (lf 1080978823225868432) (lf 3326211)) (node (lf 10671562903) (lf 1482805) (lf 53332555767837) (lf 3359055)) (node (lf 6936696433977169445004) (lf 12550824107) (lf 66527500754985) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 16241680498) (lf 13356032135) (lf 13356032135)) (lf 88859811084653856798556166) (lf 50033081294923) (lf 66528306159701)) (node (node (lf 97317584773261) (lf 14630469710) (lf 97317584773261) (lf 97317584773261)) (lf 11879702695) (lf 1744981) (lf 3490077)) (node (lf 101715094462601) (lf 1396146674501828630) (lf 139103322218701) (lf 3440993)) (node (lf 10671579287) (lf 139100906021021) (lf 7315742763) (lf 102264782405656))) (node (node (node (lf 10403029131) (lf 133052584837166) (lf 10403029131) (lf 10403029131)) (lf 11879653543) (lf 6241755149) (lf 1117027414004367540)) (node (node (lf 5570224147) (lf 138553095848026) (lf 5570224147) (lf 5570224147)) (lf 97318524526737) (lf 14094483606) (lf 3309867)) (node (lf 32437673615371) (lf 35737953558553) (lf 1585320401323032608) (lf 3482023)) (node (lf 35736342732817) (lf 1532063) (lf 139104127639725) (lf 102265050841116))) (node (node (node (lf 774704907479523466) (lf 105565599039546) (lf 774704907479523466) (lf 774704907479523466)) (lf 129205167055019) (lf 1712209) (lf 1711436585663037500)) (node (node (lf 117108257235091) (lf 136354877866086) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 121510733439179) (lf 3522875)) (node (lf 8043618172539944263826) (lf 106115288604825) (lf 893029) (lf 3219847)) (node (lf 106113677893785) (lf 869298094524989600) (lf 647215) (lf 102265185058846)))) (node (node (node (node (lf 1543626759) (lf 639011) (lf 1543626759) (lf 1543626759)) (lf 368681) (lf 7047094345) (lf 1666395641519816754)) (node (node (lf 783713206245908618) (lf 133053792796736) (lf 783713206245908618) (lf 783713206245908618)) (lf 15906218125) (lf 12470404363979179180050) (lf 3547567)) (node (lf 12282159251) (lf 12685058227) (lf 105180088500219139439820828) (lf 3277139)) (node (lf 8117414155484147122316) (lf 35738222026805) (lf 132506789404841) (lf 9664503824))) (node (node (node (lf 92919001391241) (lf 16912769148) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 120410282221707) (lf 139104933028083)) (node (node (lf 6493974569610265067656) (lf 15704342606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 792729753094504590) (lf 7852466261) (lf 3473695)) (node (lf 828750302635278484) (lf 101717107957927) (lf 139103053652125) (lf 3162467)) (node (lf 18144022470673) (lf 139101174472877) (lf 130307900334251) (lf 119856968712216))) (node (node (node (lf 11476787339) (lf 105565330604086) (lf 11476787339) (lf 11476787339)) (lf 11879653513) (lf 13758980237) (lf 1693419988130267224)) (node (node (lf 10134659219) (lf 131956428636256) (lf 10134659219) (lf 10134659219)) (lf 106114751783057) (lf 14094483606) (lf 3277107)) (node (lf 87421711769747) (lf 66524816023605) (lf 123709823778976) (lf 3506547)) (node (lf 53328528744465) (lf 864793395251757214) (lf 132507057627309) (lf 119857237147676))) (node (node (node (lf 17043571204107) (lf 123157785346106) (lf 17043571204107) (lf 17043571204107)) (lf 1417261) (lf 53331750412305) (lf 139104664527037)) (node (node (lf 954862087519248530) (lf 136355146301546) (lf 954862087519248530) (lf 954862087519248530)) (lf 63225610002451) (lf 120960977617098) (lf 3408193)) (node (lf 85837127663781805736280084) (lf 7084382990303170461848) (lf 7047274535) (lf 3441021)) (node (lf 123708011454621) (lf 811075) (lf 7584194609) (lf 119857371365406))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133051511095326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7084274890716363292816) (lf 1745097) (lf 132507057856689)) (node (node (lf 25840603750411) (lf 133053390143546) (lf 25840603750411) (lf 25840603750411)) (lf 7315267629) (lf 132505178579089) (lf 139104060407996)) (node (node (lf 30238650327059) (lf 136355683172466) (lf 30238650327059) (lf 30238650327059)) (lf 133602810945683) (lf 1810525) (lf 3547567)) (node (lf 103914386186389) (lf 1414163272303001626) (lf 127008828350631) (lf 85771570872336))) (node (node (node (lf 11208302727) (lf 15435874339) (lf 11208302727) (lf 11208302727)) (lf 1482915) (lf 15638012103) (lf 133605898215603)) (node (node (lf 79724190736521) (lf 15033172035) (lf 79724190736521) (lf 79724190736521)) (lf 3288719399) (lf 133605361361107) (lf 3277077)) (node (lf 1253401) (lf 12685058197) (lf 139103053766869) (lf 3440987)) (node (lf 17044242358287) (lf 68723570860061) (lf 132506789159081) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 11677581358) (lf 1138699) (lf 1138699)) (lf 8486322024707295297670) (lf 128656552321162) (lf 134706483601589)) (node (node (lf 7674638256168252833928) (lf 123159932829786) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 14295916693) (lf 3227941)) (node (lf 32437673631771) (lf 100617327796375) (lf 9298154428528259072156) (lf 3309929)) (node (lf 53328528793625) (lf 9298023808194401697964) (lf 129207784521898) (lf 133051108442136))) (node (node (node (lf 7453250302387237781643) (lf 12214640694) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8560118009301034123400) (lf 14832738445) (lf 16712106216)) (node (node (lf 14161207443) (lf 15704342629) (lf 14161207443) (lf 14161207443)) (lf 132503030833297) (lf 66526963769369) (lf 3506487)) (node (lf 102814874558603) (lf 136902151184567) (lf 106993846205060452603936802) (lf 3375481)) (node (lf 123705863954589) (lf 1441187618913386528) (lf 925775) (lf 133051376877596)))) (node (node (node (node (lf 1204363) (lf 11678277678) (lf 1204363) (lf 1204363)) (lf 352291) (lf 43435608825863) (lf 1085497268139327664)) (node (node (lf 43433863667727) (lf 12885540928) (lf 43433863667727) (lf 43433863667727)) (lf 12684992683) (lf 132506252353681) (lf 3227907)) (node (lf 10268893331) (lf 6863008549520194945170) (lf 53332555816989) (lf 3260741)) (node (lf 103914386137229) (lf 12685107371) (lf 127008761233574) (lf 95667175669776))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 13355835527) (lf 13355835527)) (lf 98967590600866) (lf 15638012041) (lf 133605831098546)) (node (node (lf 114908697059465) (lf 16107044931) (lf 114908697059465) (lf 114908697059465)) (lf 3154436111) (lf 16309182611) (lf 3522841)) (node (lf 101715094462613) (lf 1499191) (lf 139103053766813) (lf 3318163)) (node (lf 1288046537603203086) (lf 95509714816837451367415836) (lf 1117024664621220008) (lf 10939990040))) (node (node (node (lf 5033287691) (lf 126455514972206) (lf 5033287691) (lf 5033287691)) (lf 3825606697) (lf 6241787981) (lf 139104664330421)) (node (node (lf 3422724115) (lf 131956025983066) (lf 3422724115) (lf 3422724115)) (lf 62126769446953) (lf 1098999269653364884) (lf 3162407)) (node (lf 50031738724379) (lf 35737953558581) (lf 53332287299617) (lf 3342701)) (node (lf 18143888220177) (lf 1581215) (lf 132507057873101) (lf 10940022812))) (node (node (node (lf 95118293082253) (lf 133053121708086) (lf 95118293082253) (lf 95118293082253)) (lf 129204361732267) (lf 5436465167) (lf 136905574121656)) (node (node (lf 7748434236364146507923) (lf 128658296356966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607889) (lf 1558296054712647706) (lf 3440955)) (node (lf 120407194820747) (lf 106115288703129) (lf 133056612294818) (lf 3506553)) (node (lf 123705863954577) (lf 12953526433) (lf 876591) (lf 10940039198)))) (node (node (node (node (lf 1105927) (lf 12483584058) (lf 1105927) (lf 1105927)) (lf 1400995) (lf 126457260597382) (lf 1990771)) (node (node (lf 96216999387271) (lf 126456722931776) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 1728595) (lf 3350935)) (node (lf 10268893319) (lf 7852171315) (lf 68725987057741) (lf 3457359)) (node (lf 8117288054694580748428) (lf 12550824091) (lf 108807456308923179341512744) (lf 9664225296))) (node (node (node (lf 40133852274697) (lf 16643981347) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 58829979639883) (lf 66528306159669)) (node (node (lf 114909770817677) (lf 15033172046) (lf 114909770817677) (lf 114909770817677)) (lf 11879702671) (lf 6241820755) (lf 3359007)) (node (lf 101715094446217) (lf 1396146674501730326) (lf 123709890863261) (lf 3490145)) (node (lf 720663361889681550) (lf 106115557138589) (lf 59930564976683) (lf 105563317338136))) (node (node (node (lf 11476770955) (lf 136351119769646) (lf 11476770955) (lf 11476770955)) (lf 12416524455) (lf 14027432139) (lf 1135041812513849524)) (node (node (lf 3422773267) (lf 15033213024) (lf 3422773267) (lf 3422773267)) (lf 132503030849709) (lf 1720470) (lf 3359023)) (node (lf 50029859659787) (lf 66524816023607) (lf 1585320401054597152) (lf 3359091)) (node (lf 53328528777233) (lf 1499311) (lf 130307900154029) (lf 105563585773596))) (node (node (node (lf 918828891648401546) (lf 12482797626) (lf 918828891648401546) (lf 918828891648401546)) (lf 129204361715851) (lf 53331750412365) (lf 1711436585662906428)) (node (node (lf 99516339658901) (lf 138553901154406) (lf 99516339658901) (lf 99516339658901)) (lf 63225610018867) (lf 121510733439131) (lf 3277117)) (node (lf 8043618172539944263818) (lf 136902151184553) (lf 958565) (lf 3375485)) (node (lf 123705863938201) (lf 581699) (lf 13503521123394619293742) (lf 105563719991326)))) (node (node (node (node (lf 2617368583) (lf 1335374) (lf 2617368583) (lf 2617368583)) (lf 434221) (lf 5436416009) (lf 1666395641519685682)) (node (node (lf 783713206245908614) (lf 136352327729216) (lf 783713206245908614) (lf 783713206245908614)) (lf 8707709976289488486540) (lf 12470512450370236071954) (lf 3383707)) (node (lf 10671546503) (lf 16443154611) (lf 123709890978005) (lf 3293523)) (node (lf 8117414157133615890572) (lf 35738222026797) (lf 136904835915977) (lf 126453501706256))) (node (node (node (lf 110511187435657) (lf 100067235512366) (lf 110511187435657) (lf 110511187435657)) (lf 127005338427527) (lf 129206375243915) (lf 136905641320661)) (node (node (lf 7674566190327676371080) (lf 16107044942) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 6241820693) (lf 3490079)) (node (lf 828746454143238280) (lf 101717107957911) (lf 9298167940976811344076) (lf 3309923)) (node (lf 35736342749213) (lf 139101174472861) (lf 129758144512202) (lf 123155503644696))) (node (node (node (lf 13624270987) (lf 12214362166) (lf 13624270987) (lf 13624270987)) (lf 15637815465) (lf 14832771277) (lf 1693419988130267192)) (node (node (lf 10403094675) (lf 133055940280416) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 66526963769429) (lf 3309875)) (node (lf 87421711769739) (lf 66524816023593) (lf 15101296800) (lf 3539315)) (node (lf 53330676293657) (lf 1581121) (lf 1135037413930401964) (lf 123155772080156))) (node (node (node (lf 17043571204103) (lf 12483076154) (lf 17043571204103) (lf 17043571204103)) (lf 3288703019) (lf 53331750363153) (lf 139104127525053)) (node (node (lf 1237015) (lf 138554169589866) (lf 1237015) (lf 1237015)) (lf 92487031301390908245950482) (lf 990912328639266970) (lf 3440961)) (node (lf 85837127663781805736280076) (lf 9150449853405433594024) (lf 6913024039) (lf 3506557)) (node (lf 106113677861009) (lf 630857) (lf 7584161873) (lf 123155906297886))))) (node (node (node (node (node (lf 1138823) (lf 136350046027806) (lf 1138823) (lf 1138823)) (lf 8265006124671624773784) (lf 1745101) (lf 132506789224625)) (node (node (lf 43432789794827) (lf 136351925076026) (lf 43432789794827) (lf 43432789794827)) (lf 7315365933) (lf 132506252353737) (lf 3162371)) (node (node (lf 30238650327047) (lf 138554706460786) (lf 30238650327047) (lf 30238650327047)) (lf 133603213631667) (lf 53332555817045) (lf 3178821)) (node (lf 103914386186381) (lf 1414163272302936090) (lf 127558852821190) (lf 86871082516496))) (node (node (node (lf 13355786375) (lf 15436374118) (lf 13355786375) (lf 13355786375)) (lf 1417385) (lf 13490512009) (lf 134156727894226)) (node (node (lf 97316511015053) (lf 827459) (lf 97316511015053) (lf 97316511015053)) (lf 3288719375) (lf 120410819158163) (lf 3211543)) (node (lf 84628054252200188107210772) (lf 16443220149) (lf 121510733455517) (lf 3490139)) (node (lf 1288047087694594070) (lf 68723839311925) (lf 136904835670185) (lf 138548129792016))) (node (node (node (lf 1006739467) (lf 119858445107246) (lf 1006739467) (lf 1006739467)) (lf 1384489) (lf 1679437) (lf 139104933028053)) (node (node (lf 1204243) (lf 14630559834) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 16443482325) (lf 3260709)) (node (lf 50029859676187) (lf 12282290327) (lf 9298167940976408625308) (lf 3342697)) (node (lf 35736342749201) (lf 1581243) (lf 1941613) (lf 136349643374616))) (node (node (node (lf 9887797121271134789642) (lf 126456051843126) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1400875) (lf 15906480269) (lf 136905574121656)) (node (node (lf 12013756563) (lf 16107044965) (lf 12013756563) (lf 12013756563)) (lf 106114751733905) (lf 66526426767385) (lf 3522871)) (node (lf 120407060603019) (lf 101717107875993) (lf 133606435250403) (lf 3408249)) (node (lf 88521357598865) (lf 1441187618644951072) (lf 925743) (lf 136349911810076)))) (node (node (node (node (lf 1335435) (lf 12214255651) (lf 1335435) (lf 1335435)) (lf 417827) (lf 15503794375) (lf 132506990543024)) (node (node (lf 87420906365067) (lf 119859653066816) (lf 87420906365067) (lf 87420906365067)) (lf 15906218155) (lf 1080987069898653896) (lf 3260675)) (node (lf 87421443301511) (lf 8929061900174174208146) (lf 68725718605853) (lf 3293509)) (node (lf 121506572181645) (lf 103916399648939) (lf 1908841) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (lf 1368103) (lf 1044949476249747592) (lf 2007157)) (node (node (lf 114910844559503) (lf 16643981379) (lf 114910844559503) (lf 114910844559503)) (lf 11142049619144025096206) (lf 133605361344659) (lf 3244315)) (node (lf 88520954929289) (lf 31339772796951) (lf 139103322218709) (lf 3375457)) (node (lf 10805829783) (lf 139100906021045) (lf 1925227) (lf 95667712540696))) (node (node (node (lf 2885902347) (lf 128654538260526) (lf 2885902347) (lf 2885902347)) (lf 7046832169) (lf 5436448781) (lf 1135043461982863572)) (node (node (lf 1812127763) (lf 133055537627226) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 14161600663) (lf 3309863)) (node (lf 32437673615379) (lf 66524279136309) (lf 1585320401323098192) (lf 3285391)) (node (lf 35736342732825) (lf 1532087) (lf 132507057873069) (lf 95667980976156))) (node (node (node (lf 112710479126669) (lf 136351656640566) (lf 112710479126669) (lf 112710479126669)) (lf 129205167038635) (lf 5302214671) (lf 2072701)) (node (node (lf 10182981059645553156114) (lf 131956831289446) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7084346957107568115856) (lf 1558296054712582170) (lf 3473723)) (node (lf 120409073868939) (lf 136902151184565) (lf 827491) (lf 3539321)) (node (lf 123708011454623) (lf 12953460897) (lf 843855) (lf 95668115193886)))) (node (node (node (node (lf 1006706695) (lf 12885426211) (lf 1006706695) (lf 1006706695)) (lf 1466531) (lf 1646665) (lf 64329148424243)) (node (node (lf 96217938927759) (lf 128655746220096) (lf 96217938927759) (lf 96217938927759)) (lf 12684992653) (lf 63228026200147) (lf 3449251)) (node (lf 12282175639) (lf 4094107701) (lf 53332555702301) (lf 3490127)) (node (lf 8117414157133615939732) (lf 846779546229620890) (lf 136905372803303) (lf 9664315408))) (node (node (node (lf 84122371432583) (lf 16644333688) (lf 84122371432583) (lf 84122371432583)) (lf 127005875314855) (lf 50033081278475) (lf 112434676543674628493180980)) (node (node (lf 114910844559501) (lf 827470) (lf 114910844559501) (lf 114910844559501)) (lf 11745452199) (lf 7852433491) (lf 3408159)) (node (lf 6789122479188201341064) (lf 1396146124410372118) (lf 139103322218653) (lf 3514795)) (node (lf 1318945) (lf 139101174472885) (lf 7181262891) (lf 10201096216))) (node (node (node (lf 13624254603) (lf 138550143057966) (lf 13624254603) (lf 13624254603)) (lf 15637749927) (lf 14832738507) (lf 1135043461982617780)) (node (node (lf 5570256915) (lf 126458870415456) (lf 5570256915) (lf 5570256915)) (lf 97318524493969) (lf 14094483606) (lf 3211569)) (node (lf 50031738740763) (lf 66524279136297) (lf 123709890896033) (lf 3391859)) (node (lf 53330676293661) (lf 1499295) (lf 139104396091597) (lf 10469531676))) (node (node (node (lf 918828892453707914) (lf 12482887738) (lf 918828892453707914) (lf 918828892453707914)) (lf 129205167022219) (lf 53331750412361) (lf 1711436585126035516)) (node (node (lf 117108525703317) (lf 131957099724906) (lf 117108525703317) (lf 117108525703317)) (lf 63225878454323) (lf 121510733373595) (lf 3350935)) (node (lf 8043618172539877081226) (lf 136902151184537) (lf 1892455) (lf 3391869)) (node (lf 106113677893777) (lf 614467) (lf 1974385) (lf 10603749406)))) (node (node (node (node (lf 2617434119) (lf 14630469667) (lf 2617434119) (lf 2617434119)) (lf 10773348927599370633250) (lf 7047159881) (lf 1666395090623021106)) (node (node (lf 783713206178758790) (lf 138551351017536) (lf 783713206178758790) (lf 783713206178758790)) (lf 1433647) (lf 14698586323) (lf 3178765)) (node (lf 12282224791) (lf 12685090997) (lf 123709890977997) (lf 3342675)) (node (lf 1302559) (lf 35738222026781) (lf 136904835915945) (lf 128652524994576))) (node (node (node (lf 110512261243017) (lf 102266258800686) (lf 110512261243017) (lf 110512261243017)) (lf 127005875298439) (lf 129207314768011) (lf 136905641320629)) (node (node (lf 7674638247921714299016) (lf 16241279054) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622125) (lf 7852433429) (lf 3522847)) (node (lf 828750302635278472) (lf 12416639143) (lf 8265136760400524181660) (lf 3342691)) (node (lf 53328528793629) (lf 139100905971869) (lf 129758144512170) (lf 126454038577176))) (node (node (node (lf 11476885643) (lf 12214452278) (lf 11476885643) (lf 11476885643)) (lf 12416524425) (lf 15906513101) (lf 1693419988130136120)) (node (node (lf 14161191059) (lf 136354475212896) (lf 14161191059) (lf 14161191059)) (lf 132503030849681) (lf 53332287332377) (lf 3359031)) (node (lf 120407194837147) (lf 66524816023577) (lf 123709823778976) (lf 3309941)) (node (lf 53330676293649) (lf 35738222010417) (lf 1135039063399170220) (lf 126454307012636))) (node (node (node (lf 25840603766799) (lf 126456320278586) (lf 25840603766799) (lf 25840603766799)) (lf 3020251149) (lf 62128917192721) (lf 139104597410012)) (node (node (lf 17044108140563) (lf 133057014022256) (lf 17044108140563) (lf 17044108140563)) (lf 92487031319405306755432466) (lf 120960977617050) (lf 3473729)) (node (lf 88521223397517) (lf 1531963) (lf 128108608643271) (lf 3539325)) (node (lf 123705863905425) (lf 696397) (lf 7584161841) (lf 126454441230366))))) (node (node (node (node (node (lf 1204359) (lf 138549069316126) (lf 1204359) (lf 1204359)) (lf 1335331) (lf 14228750536) (lf 132506990739664)) (node (node (lf 25840603750407) (lf 138550948364346) (lf 25840603750407) (lf 25840603750407)) (lf 7315234829) (lf 123709085524113) (lf 3187075)) (node (node (lf 10256632912558071889926) (lf 138555109113976) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 133602945163411) (lf 53332555817037) (lf 3195205)) (node (lf 103914654638229) (lf 1414162721943142426) (lf 127558852821158) (lf 9663963152))) (node (node (node (lf 10134610055) (lf 15704342563) (lf 10134610055) (lf 10134610055)) (lf 1482921) (lf 15638077641) (lf 134156727894194)) (node (node (lf 114908697059469) (lf 15435874371) (lf 114908697059469) (lf 114908697059469)) (lf 3154468903) (lf 16309248211) (lf 3375385)) (node (lf 84628054252200188107210760) (lf 16443154581) (lf 139103053766861) (lf 3539291)) (node (lf 1288047087694594062) (lf 68723839311917) (lf 1080992019110232232) (lf 85772107743256))) (node (node (node (lf 1812062219) (lf 123156980039726) (lf 1812062219) (lf 1812062219)) (lf 3288670247) (lf 5436448843) (lf 139104933028021)) (node (node (lf 1543675923) (lf 126458467762266) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 14832803989) (lf 3309861)) (node (lf 32437539397651) (lf 828762948696850582) (lf 1843297) (lf 3244397)) (node (lf 53328528793617) (lf 1581239) (lf 110016382146554406048989228) (lf 138548666662936))) (node (node (node (lf 86321394720907) (lf 128655075131446) (lf 86321394720907) (lf 86321394720907)) (lf 58827831894059) (lf 8707854109071898132620) (lf 16712106168)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 132504104607913) (lf 1794139) (lf 3359035)) (node (lf 120409073885339) (lf 136901614297257) (lf 128658297348258) (lf 3424633)) (node (lf 106113677910169) (lf 12953559225) (lf 876647) (lf 138548935098396)))) (node (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (lf 811043) (lf 13490512007) (lf 132506722107568)) (node (node (lf 96216999387275) (lf 123158187999296) (lf 96216999387275) (lf 96216999387275)) (lf 12685025453) (lf 1008921229187940496) (lf 3293443)) (node (lf 100615985504407) (lf 8929061901273685835922) (lf 68725987057749) (lf 3342661)) (node (lf 121508719730837) (lf 103916399583387) (lf 66527500755017) (lf 102264245534736))) (node (node (node (lf 13355901063) (lf 16241279011) (lf 13355901063) (lf 13355901063)) (lf 30239724216359) (lf 1663051) (lf 68727597867123)) (node (node (lf 97316510998665) (lf 16912449603) (lf 97316510998665) (lf 97316510998665)) (lf 11879702699) (lf 1089990970819895442) (lf 3391773)) (node (lf 101715631349911) (lf 1396146674501828646) (lf 123709890928797) (lf 3408225)) (node (lf 87421577519247) (lf 139100906021037) (lf 7315742795) (lf 100065759117336))) (node (node (node (lf 9597722763) (lf 131953073193006) (lf 9597722763) (lf 9597722763)) (lf 7046897705) (lf 7315628109) (lf 1135043461982863540)) (node (node (lf 3422740499) (lf 136354072559706) (lf 3422740499) (lf 3422740499)) (lf 91882494582086001678942224) (lf 1720518) (lf 3244331)) (node (lf 50029859659795) (lf 35737953558569) (lf 1585320401323098144) (lf 3309935)) (node (lf 53328528777241) (lf 1532079) (lf 139104127639757) (lf 100066027552796))) (node (node (node (lf 112711552966797) (lf 138550679928886) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498123) (lf 12322785372643846045710) (lf 1711436585663037532)) (node (node (lf 86321931657363) (lf 133056342933606) (lf 86321931657363) (lf 86321931657363)) (lf 8855301943827497320616) (lf 1558295504352788506) (lf 3506491)) (node (lf 6862900449933387776138) (lf 136901614280857) (lf 860261) (lf 3187075)) (node (lf 88521223381137) (lf 106115557171361) (lf 843823) (lf 100066161770526)))) (node (node (node (node (lf 2617319431) (lf 12886237248) (lf 2617319431) (lf 2617319431)) (lf 1859747) (lf 5973352521) (lf 1666395641519816786)) (node (node (lf 711647915559436422) (lf 131954281152576) (lf 711647915559436422) (lf 711647915559436422)) (lf 15906349229) (lf 63228026183699) (lf 3514795)) (node (lf 10671546515) (lf 12416622771) (lf 68725987057693) (lf 3162451)) (node (lf 8117414157133615939724) (lf 1548349) (lf 132506789404873) (lf 123154966773776))) (node (node (node (lf 110511187370119) (lf 16912449571) (lf 110511187370119) (lf 110511187370119)) (lf 127004935774343) (lf 129207314784459) (lf 112434676557187076642734132)) (node (node (lf 114910844690577) (lf 15435874382) (lf 114910844690577) (lf 114910844690577)) (lf 11745452175) (lf 6241853525) (lf 3440927)) (node (lf 720660063086346376) (lf 12416639155) (lf 139103053717661) (lf 3539297)) (node (lf 18144022470681) (lf 106115557073053) (lf 130307900334283) (lf 10201186328))) (node (node (node (lf 10403045515) (lf 102266795671606) (lf 10403045515) (lf 10403045515)) (lf 12416589993) (lf 15906480331) (lf 2039929)) (node (node (lf 5570453523) (lf 128657893703776) (lf 5570453523) (lf 5570453523)) (lf 132503030849705) (lf 1622166) (lf 3162419)) (node (lf 85232590957988797898440714) (lf 66524279136281) (lf 15101296848) (lf 3424627)) (node (lf 35736342700049) (lf 1433759) (lf 139104396091565) (lf 10469621788))) (node (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (lf 6862972516324592599178) (lf 62128917192783) (lf 139104664527069)) (node (node (lf 954862087250813074) (lf 133056611369066) (lf 954862087250813074) (lf 954862087250813074)) (lf 63225878470707) (lf 120410684874907) (lf 3375425)) (node (lf 1286173) (lf 136901614182553) (lf 7047274595) (lf 3416479)) (node (lf 123705863938193) (lf 680003) (lf 7584194665) (lf 10603839518)))) (node (node (node (node (lf 9597689991) (lf 14631067738) (lf 9597689991) (lf 9597689991)) (lf 1384611) (lf 7047028745) (lf 134706483716307)) (node (node (lf 1187857) (lf 639043) (lf 1187857) (lf 1187857)) (lf 26941189349391) (lf 16309199059) (lf 3457297)) (node (lf 12282159239) (lf 12416622741) (lf 139103322218715) (lf 3359067)) (node (lf 18144022454295) (lf 68723839311931) (lf 136905372803273) (lf 131951059927056))) (node (node (node (lf 900812294115631238) (lf 105564793733166) (lf 900812294115631238) (lf 900812294115631238)) (lf 6715398561535624495238) (lf 128657491853515) (lf 139104664576213)) (node (node (lf 7674638256168252850316) (lf 16643981390) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 14832804051) (lf 3178789)) (node (lf 828750302635262088) (lf 12416639127) (lf 9298167940976811344028) (lf 3211625)) (node (lf 18144022437905) (lf 139100905906333) (lf 1062978719843958954) (lf 128653061865496))) (node (node (node (lf 13624369291) (lf 119858981978166) (lf 13624369291) (lf 13624369291)) (lf 15637881001) (lf 14027432077) (lf 1693419987324829752)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 66526963769417) (lf 3408183)) (node (lf 102814874558611) (lf 136901614297269) (lf 15101198496) (lf 3342709)) (node (lf 88521357631641) (lf 1441187618913452080) (lf 925803) (lf 128653330300956))) (node (node (node (lf 43432789811215) (lf 128655343566906) (lf 43432789811215) (lf 43432789811215)) (lf 7315234859) (lf 132506252353741) (lf 139104597409980)) (node (node (lf 17044108140551) (lf 136355548954736) (lf 17044108140551) (lf 17044108140551)) (lf 133602945179827) (lf 120960977551514) (lf 3506497)) (node (lf 103914654638235) (lf 32439015923739) (lf 128108608643239) (lf 3383707)) (node (lf 123708011454617) (lf 11953940565911115726914) (lf 7583965233) (lf 128653464518686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22fa484c4a7099d 0x22da485c8ff0bc6 0x212a486c5e10bc6 0x213a487c8ed0bca) (w 0x243e48785e10bde 0x1bdc359c77f0d65 0x1bda489c1a51223 0x138c3e049158efe)) (q (w 0x69248bc8ff11b2 0x1a64380491982aa 0x1bfa48dc3e50e03 0x247635d83e50d2e) (w 0x1bec48fc7690ecd 0xf94491c65b1243 0x249e2b28584924b 0x1cc2369c77f0da5))) (q (q (w 0x154c3b3c7670ed2 0x1acc39649298cba 0x24b63bf87629257 0x1b1a497c77f0dcd) (w 0xffc10e870d0e56 0x24b649686dc9263 0x13e2499c2550b55 0x3943154935894e)) (q (w 0x1af634c86bc926f 0x1f8249cc61f0b75 0x44c26b493b873a 0x177c2f388ec927b) (w 0x25060aa81a6927f 0x7143cb49438392 0xc2400849458392 0x1dbc36b4947842a)))) (q (q (q (w 0x25261a9832e8daf 0x135a4a5c3210ca9 0x4040d4494d8842 0xc5c185494f8386) (w 0xa2c146867e92a3 0x255649786f692a7 0x7241cf83e10702 0x25662e4860692af)) (q (w 0x1c224adc5c90b81 0x14641ff87290ec2 0x257e31c862892bb 0x6a24b0c5c90b75) (w 0x1cba4b1c3e31222 0x1fb24b2c7750eee 0x1dca4b3c3cb0792 0x1cd439949698d36))) (q (q (w 0x15444b5c6ff0e67 0x1c4a4b7c3e312db 0x12142af47138ea2 0x1c5639a871492e3) (w 0x154234ac6950dc1 0x1ddc37c46e19256 0x25d61f189738eea 0x25de0b081650021)) (q (w 0x1cb44bcc77f0e3d 0x25f634b86ee92f7 0x1ad4374c7770dd1 0x25f64be872492ff) (w 0x25de409897710ed 0x58c40fc81f0021 0x25de4bb816702be 0x424c0c9790ee5))))) (q (q (q (q (w 0x205c00849839072 0x20864108010902f 0x101a409c8130021 0xf8a4c2c5310a5a) (w 0x2c0b8498792d6 0x1dfc36e417182e6 0x1b76496833282e7 0x1bda496c9210cb9)) (q (w 0x262e199898982e6 0x1b8a4c6c2f10705 0x263e35d83330d2e 0x424c8c6950d6d) (w 0x149c203480f901e 0x26563bb87749327 0x237234bc6970d75 0x1aee430888f06a6))) (q (q (w 0x8aa4cbc70507fd 0x178c3fb48399072 0x17bc2c949999002 0x178c445499b8bca) (w 0x1b224cfc897133b 0x13f2349c21d0d26 0x18e433346c981c6 0x268e25484d29343)) (q (w 0x42138c2710b81 0x1ba436f49a581ca 0x26a619a8383134f 0x16f24d5c6390c4d) (w 0x1dfc38849ad8aca 0x26be3bb87208e23 0x18324d8c6390cc5 0x16642c449b38baa)))) (q (q (q (w 0x165442749b58466 0x63c07c49b79096 0x1ffa4dcc323098e 0x1fda4ddc8010bbe) (w 0x1ffa4dec7fd0bda 0x1f9a4dfc7f70bd2 0x21524e0c39f073a 0x23ea4e1c7cd0752)) (q (w 0x222a4e2c7df0752 0x272641f89c78be2 0x424e5c91d0351 0x206c00849cd9016) (w 0x273e25084d29037 0x274612882550c1d 0x183430484270b51 0x1ff40a187dc93a7))) (q (q (w 0x17ac42749d590fa 0x177c42649d791ea 0x15aa4ebc9d70bca 0x17024ecc05f0b82) (w 0xe124edc28b052e 0xf924eec3a304ce 0x1da43ab49df8582 0x1d4a3b4c6eb0eaf)) (q (w 0x278e37b89e18efe 0x95c17649e58c32 0x27a64b983e093cf 0x101a4f5c9730ce5) (w 0x1ddc36f49ed893a 0x25a43a949ef8eaa 0x27c612f842c92d3 0xf824f9c1730ee5)))))) (q (q (q (q (q (w 0x1dbc34249f58dee 0x18c6318865c93ef 0x20124fcc4e30cb9 0x1ddc3aa49fb8c5e) (w 0x1a6c3a986188eab 0x23e41a988948ea7 0x27ee4fd880693fb 0x1a1634386850005)) (q (w 0x2082343c62f0c35 0xd4c3e249ff82d2 0x25541f04a0186a2 0x28164aa83849407) (w 0x281e41d8353107d 0x19d234cc6990de1 0xd5c4fc46f18b8a 0x15a610b856893f3))) (q (q (w 0xe0c504c92f0ee5 0x17402f85c29417 0x282e5058672941b 0x18243068427091d) (w 0x28461a983e4941f 0xcba509c5c90b79 0x172433e49a7934e 0x285e1a987f2942b)) (q (w 0x264a50cc2f70c39 0x42c26849938a46 0x287631686809437 0x287e34183250cf9) (w 0x2e2510c2f70705 0x165c3034a2385ca 0x289e2628682944b 0x1c1438bc76f0e2d)))) (q (q (q (w 0x28ae31788c09453 0x1402516c3571135 0x14742034a2f894e 0x28ce1d187d29463) (w 0x136236ec6dd0cb5 0x226a51ac02d0062 0x28de316862f0cc6 0x155a51cc45509f9)) (q (w 0x96c2d44a3b884e 0xf0251ec6070c1a 0x13dc2694a3f851e 0x114c210840689ef) (w 0x101a520c55709ae 0xc843294a43897e 0x28c2522c6630cd2 0x6b42ad4a318a36))) (q (q (w 0x292618b8378948f 0x198c333825f0b4d 0x1eae3d580109497 0x1a6e34d87730ce9) (w 0xffc00189f70e09 0x134c25f855a8e0b 0x87e10f801093ef 0x156a526c485080d)) (q (w 0x1eb2527c55f08b6 0x153a528c83b06a2 0x10142a04987930e 0x129c269453f8a7e) (w 0x294e26286248a83 0x13f252ac4a309fa 0x16943314a578a42 0x198c12f86668b4b))))) (q (q (q (q (w 0x296e1c5867e94b3 0x69452ec92b0a9d 0x28e651c850094bf 0x1ad2530c3050c55) (w 0x25fc0d34a638eee 0x29961cf81c50706 0x10d621884350e09 0x299e21384210b11)) (q (w 0x19f2534c5650c49 0x17c2214a6b852e 0x6a2221c4fd09f2 0xf82536c3311322) (w 0x24b41f04a6f8752 0x156c0fb8490925b 0x29c620284030aae 0x1c7a539c4610bb5))) (q (q (w 0x132a34dc4e90d36 0xb9c3044a75899a 0x29e62ca860e94ef 0x2464390ca630e41) (w 0x183a531c15509da 0x197c53dc2bb0b1a 0x293623f8a4c94fb 0x29fe219814509d9)) (q (w 0x183c303829314e5 0x2a06495855294e7 0x1fc23c8a83834e 0x2a1e0a181a4950b) (w 0x2a26203849d0881 0x2a2e3c081b90f4d 0x30c05f801f0081 0x2a3628484ec803f)))) (q (q (q (w 0x2a3e275897b0a9d 0x1c9430b87350eb1 0x2a4e12e803e9523 0x16aa54ac5cf0b75) (w 0x190c31d822b0b9a 0x6944c88330952f 0x2a0654081a49533 0x8d454dc5990b0d)) (q (w 0x2a7e23a8552953b 0x14341cb81990f99 0x1f32550c66f0ce2 0x142c42a8aa38762) (w 0x1c3c1ff4aa58a12 0x2a9e09c87ac8e1f 0x8ac2ee82371535 0x16140188586846f))) (q (q (w 0x18fc11b8225152e 0x10142b286250c86 0x2a6e08a87ac846f 0x20fa4b9c9730ce9) (w 0x11c42a84aa992ce 0x2ab630086629557 0x2abe41f839f1079 0x251a558c5ed1095)) (q (w 0x2c13b4ab384ea 0x2ac44214ab58616 0x2ae620984ce956f 0x2aee39b870114dd) (w 0x134a372c7030dc9 0x196a017c4cf005e 0xf445574abd8692 0xe0a557c7ed12ce))))))) (q (q (q (q (q (q (w 0x2a741854abf8746 0xa3455985dd0456 0xcd441d4ac18aca 0x161c1a1823e9587) (w 0x2b0a54bc565152e 0x16642c38341045a 0x1b7c54b82250bba 0x17c55087750eee)) (q (w 0x4456085c300aa 0x171426980fb01c2 0x18b44058237080a 0xbc426284c90c86) (w 0x189431f88550c56 0xcd23bacab70aca 0x1dd44224a978dca 0x13e402f89a48eeb))) (q (q (w 0x18ac262877514aa 0x2adc2b282370c4a 0xbc55c42379016 0x154449581a68eeb) (w 0xd9e1b386689257 0x8dc20385cb121d 0x8d45598ab4934b 0x16742c285870062)) (q (w 0x170c18d822b0caa 0x26942b286250c56 0x101c22b85cf0ba6 0x101a11bc80b046e) (w 0x155a4d2c5cb093e 0x1d7255ac46108ba 0xffc31a870d0e56 0x161c12986688c6b)))) (q (q (q (w 0xcdc313475d8b3a 0x167411a85869573 0x18f417f86269583 0x213c2f188429587) (w 0x1c2638483fe958b 0x24ce2c289330b15 0x2b12563c5950cc5 0x1eb211bc237134a)) (q (w 0x20ec503835703fe 0x2b260aa8aae934b 0xe1a565c6390cf9 0x2ea566c83d02aa) (w 0x270c41f4acf806a 0x2b4e316867295a3 0xffa56ac15509d9 0xc6c32a470d8e1a))) (q (q (w 0xf8256bc6250c56 0x196256cc35d039a 0x76c5544adb8ece 0x42c3d64aa98386) (w 0x20f256ec4e309a6 0x2a8e0aa81451546 0x1e2a514ca2907fd 0x7240e3883f05d6)) (q (w 0x2b8639a872495bf 0x1fb2571c16d0a01 0x1c7a572c83d07a2 0xe44566471f922a) (w 0xe0248ac2f104ca 0xe4448a883d155e 0x2b9248ac2f104ca 0x132a566c1450296))))) (q (q (q (q (w 0x148c33e4ae581ea 0x2aee55d854e95cf 0x16f42dd80610881 0x281c1ae8a9a95d3) (w 0x24841f04a9b907e 0x18fc296867c95d7 0x2bbe33e885495db 0x1822578c5030a12)) (q (w 0x2bd615d8af38b1a 0x13f4072802f0021 0x101426280610882 0x9da072c62b0c4a) (w 0x3921c6c38d0516 0x114c2ab40e59016 0x2be62038af788aa 0x26b42b285bb01ca))) (q (q (w 0x2a3257dc237156e 0x1dcc39286731592 0x1b9c377877f0e6a 0x14241c88915107a) (w 0x16ec07289ac8dcf 0x39655b82370aca 0x211434186e710a9 0x394203843708aa)) (q (w 0x18943168afb108e 0x16ec030838d085e 0x2adc4d685650c56 0x181a072c80b046e) (w 0x1fc0d3438d8b2a 0x1c961b186668dcf 0xc322b3c2170acd 0x84411f430d842a)))) (q (q (q (w 0x90e1088242847f 0x9da2b5c2170ad5 0x84412042778426 0xc3e10a830e8483) (w 0x2542185c2150615 0x82c134477f842a 0x164e2b7859284d3 0xbf22b9c5730c6d)) (q (w 0x83417d42fd841a 0x171e2b885c685f7 0x126a24cc3f70931 0x824118449b87ee) (w 0x8c610785628413 0x273a2b1c56f1335 0x14bc53846378216 0x245610b89d89017))) (q (q (w 0xa21ac3f50869 0x1a44001468f8d1e 0x1a2634480028d23 0xa345c68b0005) (w 0x1afc10e40038d1a 0x1afe360821c8d1b 0x872360c6c30439 0x1b1c10e46c38d8a)) (q (w 0x1b1638383fe843b 0x17ca1ffc70b07fd 0x1ddc35745f38e9e 0x1a7e3a8869e8d5f) (w 0x1ac2354c7350d51 0x1c0c35546b18e6a 0x1b1e3b787388d57 0x1a22365c76f0d95)))))) (q (q (q (q (q (w 0x1dc435f46898ee2 0x1b163b886c48d7f 0x1a2a381c7610e81 0x1d84360468b8ec2) (w 0x1c1e3b087088d83 0x1b0a001c74d0005 0x1d341ff46c38e9a 0x1c26395871a87ff)) (q (w 0x1c32347c72b0d1d 0x1bd4348470b8e56 0x84610880108d23 0x42111c2230021) (w 0x81c0084217842e 0x84e1098010840f 0x4210ac2150021 0x1fac00842218442))) (q (q (w 0x1c3641280108deb 0x4238dc8310021 0x1f2c008472b905a 0x1ce641a80108e6b) (w 0x423a0c8290021 0x2411540118f12 0x36006822a8013 0x8c2007c00f0455)) (q (w 0x2452115c56d07f2 0x71c542423180ba 0x1d3617082768adb 0x18420384a30881) (w 0x8a411e830a8e9f 0xe4420882770b16 0x1d3a3a8c0e9042a 0x16ec07289ad15ee)))) (q (q (q (w 0x1d3e55b82370aca 0xa4c11285a90c1d 0x52c55f47618bb6 0x1dc619d877e8edf) (w 0x8523bbc0e109a5 0xf823c4c00d0012 0x118430647cb873a 0x20962ea8a3c8fd7)) (q (w 0x163e2c785911261 0x1fb22c8c3c51079 0x3ec269482987aa 0x20c639081a6905b) (w 0x294a36dc68f0db5 0x13043154835897e 0x17a442149158c4e 0x266e2f4884c92a3))) (q (q (w 0xa4c2ed474f8e9e 0x210a4ecc6070c1e 0x2544426474f8e9e 0x294e1d3869292a3) (w 0x52c33a898109d9 0x2b1a538c3a30a1a 0x143453f4a858c76 0x2ade4b983e294ff)) (q (w 0x197a55fc6910e79 0x1634490c3e51242 0x2b2630686070576 0x3400780091399) (w 0x2bf6249862895f7 0x16545394aff85e2 0x171415d8ab69603 0x2ade2ca86070c1e))))) (q (q (q (q (w 0x14742ab84531269 0x136620884d89607 0x10d2582c9950ce5 0x2c1e27584ed092e) (w 0x101c584c4bf0ee9 0x2c3638083e09617 0x29ba587c98109d5 0x2c1435a4b1193d6)) (q (w 0x6e441e81a50746 0x2c42582c967078a 0x20fc54d89c303a2 0x2b3426980fb160a) (w 0x215431788450f9a 0x2c16281848b0f16 0x1714303857d15d1 0x1ad442689950cde))) (q (q (w 0x6b43f681a50bd2 0x133c269884301f6 0x21142af81b5159a 0x18bc5858ac5160a) (w 0x215425f850310a6 0x146c29787cd0a5a 0x2b363a78851080e 0x101c2628ac71611)) (q (w 0x19ca566cacd158a 0x2c161d1814b161e 0x19cc3b7861509d5 0x2c4648883e0961f) (w 0x404589c2f71531 0x1eb441d89a5107a 0x7fc4b383c7078a 0x25d433949a5836a)))) (q (q (q (w 0x25d6317850d0752 0x177258ac3b10d01 0x2c662e18b17851a 0xd2454d835d154d) (w 0x2b342ad4aa7907e 0x2c7638587429637 0x266a58fca1510a9 0x2c8e33e8b218b92)) (q (w 0x256c42a4b2590aa 0xf645378275085e 0x45454d89cd08de 0x134c01786370812) (w 0x1bdc2f4884d099e 0x69c35c86b30e26 0x1fb43e6807f028a 0x7fc0f481f3107e))) (q (q (w 0x1c2c3a4495b836a 0x10c41428b278b8e 0x29fc27686730cde 0x69c35a89af132a) (w 0x1fb40a2850d00fe 0x21240fc81ed0f9a 0x2c7253fc1b51082 0x196c23785930862)) (q (w 0x1adc35c891f0e26 0x1fc4e581a90592 0x3ec2ba8a470fda 0x133c26987750812) (w 0x101c25888411092 0x1e2c23888430bea 0x2c7656685570916 0x18bc53f883f06ba)))))))) (q (q (q (q (q (q (q (w 0x256c3d681b50bea 0x11c4245878b0926 0x2b3442184b10aae 0x12c6203874f10a2) (w 0x1f343f681451349 0x80a4d2c1f903da 0x132c3408a47030e 0x6d42698b1d0c5a)) (q (w 0x1eb44d2883f06ba 0x11c4245878b12b6 0x214456688430aae 0x21540c3c4070e9e) (w 0x6a2258c4930962 0x1acc3f68a7f80fe 0x3ec09386a7148e 0x122c3c5884309a6))) (q (q (w 0xcc2728b1d8aae 0x256c3d6835d0962 0x20fc23881b50926 0x155c245878b134a) (w 0x21445668843080e 0x2c7c42644b18e9e 0x26bc27585e90a1a 0x1fc0a281a70d6a)) (q (w 0x256c3f687cd0982 0x210c0da81e903e6 0x155c245878b08e2 0x2c7e39f859292b7) (w 0xb241d28b298d7e 0xf941f0865b058a 0x8aa595c6f70ec6 0x3fc07e8153157e)))) (q (q (q (w 0x27840d481a70c2e 0x17b42f48b2b0d66 0x3fe317835d00fe 0x270c537850d13d5) (w 0x3fc3f681e30f9a 0x2104424866d0c5e 0x3fe1ae81b51012 0x21540c384c11645)) (q (w 0x256c3d685f501fe 0x1e2c4d2883f0962 0x210c20385570916 0x3fe3a78851159a) (w 0x6a41e681011075 0x1db403f883d0d7a 0x24b432e8aaf073e 0x1304592835d0c5e))) (q (q (w 0x3fc01984e5163a 0x12c44ad87ad06ba 0x122c3c589a5107e 0x2b3420388430aae) (w 0x2c6c0da874f10a2 0x2732019c853158a 0x3fe269802f01be 0x61e27c84fd00be)) (q (w 0x2b3420384b1893a 0x2732019c033108a 0x2c124adca1b0226 0x5a44e649a58a1a) (w 0x178c42749eb82d6 0x26542e28aa09437 0x1ad411280730c12 0x80c005815f0576))))) (q (q (q (q (w 0x272c0d483d906f2 0xcfc0978121107e 0xbc1a483eb01f6 0x1324324866909a6) (w 0x2b1c2ca862d0982 0x1fb403f85ed1096 0x1e2c4218b1b036a 0x155c4228ac50916)) (q (w 0xcfe0198407159a 0xbdc37b892f0edd 0x20f441d8a5107c2 0xf5455787cd107e) (w 0x78c0f481ed07a2 0x214419f81b5033a 0xcfe4228b1b0e9e 0x1a042e8831d15f5))) (q (q (w 0x191452c86670cfa 0xfac19f885487d7 0x25442038033159a 0xfae322867c867f) (w 0x101c56684b1067d 0x254624984d2867f 0x2946286814b161d 0x13aa550c49d09a5)) (q (w 0x2bba55fc1450a1a 0xcfa577c62d0c5e 0x25d441f4b05949e 0x6d430682bb07da) (w 0x1f3442a85e3109e 0x1184299898508b6 0x21444228843067e 0xc943414b0f8e9e)))) (q (q (q (w 0xcfc23f8a1a9637 0x2c961928650963b 0x210c5878b1d0aad 0x13a2582cb0510a6) (w 0x36c07b4a919522 0x181a587c19b032e 0x1c8c48f86590b1a 0x1a0a595c4e9163b)) (q (w 0x16ea592c67d164a 0x9dc2de4b2d88aa 0x1f3430f8aa5077e 0x140c2858af10d06) (w 0x10bc2298b2a954b 0x2cbe0ea89869657 0xa3c57d83b5107e 0x18343e685990576))) (q (q (w 0x116c29c83970c0e 0x2cc62ea867d0cfe 0x16ea24dca290935 0x2bc4552861f0876) (w 0x28f422d8a149453 0x16ea552c5650c3e 0x101c5148aa51656 0x8dc0728493093e)) (q (w 0x214442985e9109a 0x2a962818b229453 0x2cc433e845b1479 0x2a964218aa50baa) (w 0x101c24f80e51335 0x2b14514862d154a 0x214442a88451086 0x16643208afa9453)))))) (q (q (q (q (q (w 0x9b451e8607142a 0x16ec2de845308aa 0x123a552c23715d2 0x1664304860705d2) (w 0x192c20283bf15f6 0x28545928683158b 0x17a4425884d0b92 0x1f342f1884f0bda)) (q (w 0x210c42385030a16 0x93c2c94b238c26 0x197c1918aa69657 0xb8c2c6867f15f6) (w 0x1e2c31682e905d6 0x11e458e860d0c0e 0x247c397854d08e2 0x178c4278723135e))) (q (q (w 0x20f417b883a9663 0x2a8c3f68a5b07aa 0x185c30e862d0cfe 0x15342b0872d13c2) (w 0x10bc23485bb0b82 0x17a442684e909d6 0x2a9c53b8afa9667 0x1a0c264864b051e)) (q (w 0x18244298a15164a 0xbac5534b358b92 0x116c203848f098e 0x16343048607166a) (w 0x172442986590cba 0x20ec54d8330966b 0x134c1ea896701f6 0x185433f8aa30fda)))) (q (q (q (w 0x1b9448f8b350c5a 0x214c30987370e62 0x1eb254dc4930b92 0x20fc0ed84d30222) (w 0x1e2c56f82eb0fda 0x153c23884790c1a 0x296c41e4b378a9a 0x18542e08265070e)) (q (w 0x13b459a842f0c5a 0x1cc454d8699123e 0x2ccc2498b370e6e 0x17a442685c91662) (w 0x211c59185e3109e 0x214c30988551086 0x28a642288471452 0xeec55383e1107d))) (q (q (w 0x2c9434184c9072e 0x1f34281885315e2 0x164c32d4a5b8a16 0x2bec553891f048a) (w 0x192c1dd83bf0df6 0x2bbc3418a5b0992 0x21342e48a15164a 0x17b42f185e9109e)) (q (w 0x142c36287cd0e7e 0x212428185070a92 0x184c26d84df1082 0x4442694a5b90a6) (w 0x14dc29c84069537 0xeec591c68315e3 0x6f40e487cd107e 0x2a9c193867e9663))))) (q (q (q (q (w 0x20fc1f183e5072e 0xba417582e315f6 0x11e4306878b0576 0x1822553c55108e2) (w 0x6cc2be8607015a 0x13ac21781410b76 0x14e457440ad89d2 0x187430d856115de)) (q (w 0x1e2c05687230eae 0x7540ee82f70f9a 0xf4441d883f107a 0x135c24983d512ce) (w 0x2cc43f681111536 0x1f32056c5c9108a 0x1c8e0a28aa31646 0x13b4551c46d034d))) (q (q (w 0x17a442685c90e46 0x1cdc35e85e3109e 0x1872577c72d12f2 0xbdc2dd8b358ac2) (w 0x13a441d883d085e 0x2a6c24983d507a2 0x25e44f08aef0fda 0x17a442685c90e5a)) (q (w 0x1fb259bc5e3109e 0x13b424987231536 0x1bdc234897909d2 0x2b459b8aa70aa2) (w 0x212c427884d0b92 0x296c2f685e30bd2 0x138c3d688451086 0x10bc27440ad90a6)))) (q (q (q (w 0x3942b284930b76 0x183414786828e47 0x10ec229845504ee 0x2ba455285bd0b76) (w 0x213c4268565046e 0x17b42f185e91096 0x127c5724a5b9086 0x296c4284aa58c7e)) (q (w 0x21544238a29015a 0x28a61718afa815b 0x12ba553c1db07c1 0x2b9626b84cf01c6) (w 0x163455e4b39881a 0x2b7c41f860907e2 0xa142e34abd8392 0x2c1a59dc66f0ce6))) (q (q (w 0x171a583c1a70032 0x165c2c24b3d8e8e 0x100c59c4b3f881a 0x139c2a380ad1673) (w 0xbb411486509683 0x9440c481f10cfe 0x181c2c4853d016e 0x10342cb8b250c12)) (q (w 0x154459b84010806 0x139c2a38b41036a 0x1eb42f6884b0c26 0x21542e4885309c6) (w 0x13b205bc5e9109a 0x1f343f681451062 0x165c05681ef03ca 0x11ac23c86070f16))))))) (q (q (q (q (q (q (w 0x2dc238854b08d2 0x139c2a388550b92 0x17b442585e3109e 0x138c3d685e9109a) (w 0xbdc2c840b790a6 0x4540e4883b107e 0x124c54d84d30fda 0x11ba0c4c6170c32)) (q (w 0x133c3f684090342 0x2a3427484931536 0x8ac39d870b0862 0x1c5442088490312) (w 0x6263b989e115c2 0x6220d0c5c50cde 0x158430c41898c5e 0x20f441d8ae905ee))) (q (q (w 0xf141e3848313c2 0x20fc3c5860d0ec6 0x7240e38adf157a 0x10c61cb862f155e) (w 0x139c0d081890ce6 0x10c20c4c62f109a 0x1dec33786730b8a 0x18bc42684e70312)) (q (w 0x196c57a83e48313 0xe7c41e83cd140e 0x2c1c48c41a1907e 0xf140d0443182aa) (w 0x21245578431107a 0x2a32218c62f1012 0x171421845919546 0x265448f866f0ce6)))) (q (q (q (w 0x1cc438086bd12f2 0x154439b872d0e5e 0x18bc2f685e90312 0x1af441681a88313) (w 0x2a6c3f68b3b0efa 0x1cec1158a910926 0x11cc383870b0e8e 0x21242a5846908d6)) (q (w 0x10c62f685e91082 0x79e0ef81e715a1 0x5143e681f10341 0x17140f387ed0b22) (w 0x265448f866f0ce6 0x1cc438086bd12f2 0x154439b872d0e5e 0x18bc2188189036a))) (q (q (w 0x178c42780b70cda 0x138c3d684db09be 0x45411f40b790a6 0x1354128802d0313) (w 0x2b7c59b840d14ce 0x21342e486090c0e 0x212c54d87ed0bd2 0x2cc459b41a18bda)) (q (w 0x2a6c3f681a10b2e 0x212c2f4884d0b92 0x25e459984930bda 0x178c42785c90e5a) (w 0x21542f4884d016e 0x17b459c884a8343 0x1fb40d684d283cf 0x139c0f380ad15de))))) (q (q (q (q (w 0x6843d68aa910aa 0x1cb44bc8b330926 0x172405b86130a8e 0x21342f1884f10aa) (w 0x165c05641a18bd2 0x153c23881b50c0e 0x6842e485470a9a 0x178c42784e710aa)) (q (w 0x17a442685ed1096 0x1b1458f40ad816e 0x196432e8495049e 0x1de44bc891f09d2) (w 0x125427441a18ee6 0x17143a38b1d0e0e 0x11cc0d0866f1676 0x17b4238846908ea))) (q (q (w 0x2cea0d0c62f0bd2 0x1d143a5859307f6 0xa1412783150d26 0x19bc33986590cba) (w 0x1cbc3988995123e 0x2b431781a10a9a 0x214c40488411092 0x17a42f685e3109e)) (q (w 0x8ac30c40ad816e 0x1a0c2018ac4816f 0x21342e48b250cfa 0x1f342f685e91096) (w 0x140c284850b10aa 0x184c2f1884f015a 0x10342c240ad8a8e 0xfee08a84d68343)))) (q (q (q (w 0x2cfa218c40d09ad 0x13a655884d58aca 0x17a44268851046e 0x108c21086068a97) (w 0x296c26a884a8b23 0x286c27388550bda 0x2b442885e9109a 0x183421386088e2b)) (q (w 0x252c193813a9523 0x2bec01183010c4e 0xa242cc858b04ee 0x183430384110226) (w 0x101422984ab139a 0x16ec57480e50876 0x212c4d6856509aa 0x152c38a866d0bda))) (q (q (w 0x214427385e9109a 0x214c27187ad015a 0x135411b43019436 0x104411e858a846f) (w 0x39421d84ab139a 0x159426a85bb15d2 0x252e15d83e48e2b 0x183a551c4111279)) (q (w 0x8c05d4abd85d6 0x6d42c5878b0052 0x15342a7841108f2 0x1164229872f139a) (w 0x1c8c2dd89af0876 0x101c2f6884b0aca 0x152c072849f0956 0x213c05688510602)))))) (q (q (q (q (q (w 0x213c42884e90bc6 0xa64cd80ad0bc6 0x1c52180c56515ad 0x4440d94237846e) (w 0x178c590884e89d3 0x16ea2a5c50910aa 0x299c52d47158aca 0x1664303860904a2)) (q (w 0xefc1de8afb1562 0x152c2f1884f0d06 0x142c3e6850309ce 0x2b4428850910aa) (w 0x127c31240298052 0x152e26a884c815b 0x1622391c63f0159 0x2cac32e4a5b881a))) (q (q (w 0x1b1439f8ac58cb2 0x185c06b84988d8b 0x1d8c4f080d78c32 0x265c38b862f0d8a) (w 0x129c26a80e48d8b 0x1b1439d822a95a3 0x10f407f46c58e16 0x16ea07fc4f909fa)) (q (w 0x1584577c5cb086e 0x124c24e8617080e 0x2bd63b189e101fe 0x27342088a350b11) (w 0x13e427e843d02c2 0x1e2c241860a946b 0x1fb413b856d0512 0x1740a0815d02ce)))) (q (q (q (w 0x172c21b85c109fe 0x163451a849d080e 0x1b1420a8af50cb2 0x145c289862f0f9a) (w 0x214428188411092 0x213c2f4884d15a2 0x21142f6884b0bc6 0x17242588b24882b)) (q (w 0x215428784148c17 0x213c4268ad10c16 0x17b42f185e91096 0x140c014884510a6) (w 0x12a40b289cc882b 0x32362c4f909fe 0x116405d4af58766 0x2734206893c960f))) (q (q (w 0x2c7621b843d080e 0x12a458e8aa30d89 0x212c42680ff0962 0x145c3e685ed0bd2) (w 0x138c3d68503108a 0x213c305884c8d8b 0x215458ec5e30bd2 0x211428186130d8a)) (q (w 0x105642984150052 0x21420c3c4a7030d 0x21142818187082a 0x1c0c3a344158052) (w 0xfc2362cb3b158a 0x20a4503470385d6 0x16343078abd15be 0x265448f86c49053))))) (q (q (q (q (w 0x1b16317872f0e62 0x20a632c88290cb9 0x2abc2e28adf0c19 0x1d944ca86730cde) (w 0x1e2c362854f1052 0x11c423a847308f2 0x35a362c62f109e 0x1d1c1158b3b07fa)) (q (w 0x1a3436087090d8e 0xa141278315043a 0x19cc33786590cba 0x1cc44f08995123e) (w 0x1b142a6872d0e5e 0x214440488490c5e 0x212c2f4884d15a2 0x93e422884f0bda))) (q (q (w 0xd1418ac02d047d 0x16244ac8251129a 0x264c548840d0b2e 0x93c42a8b1d0b92) (w 0x17a4425884d15a2 0x213c42288530bda 0x28bc0b28544849f 0x151620684ce87fb)) (q (w 0xa420a85e3049d 0x19cc4b2854e849f 0xc0420180e48d8b 0xe8c17b8a0a8e13) (w 0x5940b687cd107a 0x10f441d85010282 0x134c01789cd022a 0x18bc27187ad15ba)))) (q (q (q (w 0x2cec4b480d68e8f 0x1cec3a487170456 0x1e2a3b2c70b132e 0x15443f68489038e) (w 0xf43998111085a 0x185c08a823f0eb2 0x158449e84d70b12 0x101c59f840d0b2e)) (q (w 0x12743b2844508e6 0x21242d687470926 0x211426d84df1082 0x18bc2fa84e30f5a) (w 0x2ac4428899b0aea 0x100420183fc8e8f 0x266c25380e5087a 0x61c56e802f139a))) (q (q (w 0x151c3368747094e 0x93c0148845082a 0x9440c440e590a6 0x2a4449e84d70b12) (w 0x182c4c9840d0b2e 0xa2c13b41898b92 0x13f4341838f07fb 0x16444ad84d0871f)) (q (w 0x2c921c7c38f1326 0x10f41c7849d09e2 0x6242b485bb0b7a 0x138c3d6899b0b92) (w 0xa44228853049e 0x2ac20c4c0e510aa 0x61c2678993081a 0x39442a8189094e))))))))) (q (q (q (q (q (q (q (q (w 0xa650d8029108a 0x6ca072c03904c5 0x1e2c086815d0122 0x7540ee87ad0f9a) (w 0x20fc3f681b51552 0x108c2c3418792ce 0xe7459741898b16 0x1c5422a8ae8849f)) (q (w 0x104426b438f8aca 0x182e2c884ce882b 0x182a3a3c6e10349 0x187c33f460b8b92) (w 0x270c56c475995d2 0xa2403847658f9a 0x16ec118817d0162 0x13fc23385c10c1a))) (q (q (w 0x1c623f84370b96 0x1c401984850aad 0xa44238a1b0ab6 0x121423f833e8067) (w 0xcc4cd40718aae 0x10b4096855e8067 0x165c2068a4d09ae 0x178c3d6884b109e)) (q (w 0x1df438087650bda 0x2b3429089c30ce6 0xcc281851b0a3a 0x18bc41f8029108e) (w 0xce429885510a2 0x2c60148071108d 0x4b6201842115c9 0x2c12058c0b11435)))) (q (q (q (w 0x79c582417d92e2 0xce0198029108e 0x212a0f3c0711435 0x152e2f685e90a96) (w 0x1d96200859713b1 0x1d3a404c0fb12a1 0xa442380330a96 0x147403840339436)) (q (w 0xa4423833f160a 0xf1c4e883148a97 0x165c206858909ae 0x152c24285ed1096) (w 0xce01488470066 0x286a2a5c12d0abd 0x26bc55f40338066 0x147c2a548298d6a))) (q (q (w 0x211c019855b130a 0x175459248498052 0x2ba42cb856890a7 0x286c4adc5c912b2) (w 0x147c2aa85e9109a 0x212405889850a62 0x212601488470066 0x211c2ad851f02f9)) (q (w 0x5f650d80330052 0x212c426859712b1 0x178c42785ed0bd2 0x5f405885551387) (w 0xcc01488470e9e 0x149452240299092 0x259c41f81d50f9a 0x149420340338b2a))))) (q (q (q (q (w 0x166c52240b18a52 0x170c2308b1682fb 0x127452248498b76 0x19924e6c595146a) (w 0xf8433983490c5a 0x1cdc3978701132a 0x281e55b84710aa2 0x16544e687cd0a2e)) (q (w 0x1b3c13449cd90aa 0x27345584a0b8d82 0x21544b3883f155e 0x46c20a49cd8052) (w 0x27364e68a1a945f 0x10f454484231489 0x13fc25884d7086e 0x1eb44f5811101fe))) (q (q (w 0x27343f68aa9030e 0x165450340ff8052 0x2abc41f8ab1030f 0x215450d802912ce) (w 0x12c642380ff0a06 0x286c01480331561 0xce42380ff0962 0x2bec07fc2570cd1)) (q (w 0x1a0c3048647051e 0x12c62e48a150b2a 0x273655880291436 0x2a4423882bb12dd) (w 0xe7450d85c912b2 0x20fc1e881d5107a 0xa43f689670b36 0x213c2cf8958907b)))) (q (q (q (w 0x2ac24b3c47108ee 0x264c29587cd107a 0x211c01989cd0a06 0x259433a4033908a) (w 0xc411f483d8aa2 0x266a4b2c5870b0a 0x130452240338066 0x25924b7c595158e)) (q (w 0x161c3ae8669067a 0x95c514848e867b 0x16dc4f5c6090c0e 0x100c202864909f2) (w 0x2b1c522866912de 0x181a19ec595067a 0x213a503c5cb0906 0x17b42f1884b067a))) (q (q (w 0x167c203433d8052 0xcf619e88449453 0x174c51ac05d04ed 0x682557c5bb0b86) (w 0x47c20a41a18b36 0x2b162628a44956f 0xa4566c595158e 0x100c2cf8a4495b3)) (q (w 0x2b6656c8ab095bb 0x286a56fc5cb0c0d 0x1a0a19ec33d15b2 0x101a56cc5d113b6) (w 0xdd43344b058b9e 0x27364e6833c962f 0xf9457d82e1107d 0xd2454882bb04ae)))))) (q (q (q (q (q (w 0x191c33b8a1b163b 0x264c2cd86630cd2 0x1cdc3808ab10052 0x259c3e681bd0aa2) (w 0x273428189930a56 0x211c4228029067a 0xe7c1f040338066 0x1f360b084fc867b)) (q (w 0x19924b3c39f07c5 0x266a4e6c64706be 0x10dc54a40338066 0x2c7e1d68680952b) (w 0x2c8620184271489 0x2ac2595c1e70065 0x146c28e833f02fa 0xa401988451656))) (q (q (w 0x5f428f81e682fb 0x2bea019c8450066 0x19244f583770b9a 0x2b1c56e8a450cd2) (w 0x178c425884f0b2a 0x1654522417d8bda 0x5f4425884f080a 0x183a0bec5ed0bc6)) (q (w 0x1dec12b87331556 0x17142e6866f15f6 0x18b4324840513d6 0x2b1c5548a450cd2) (w 0x213c3d68b390b2a 0x17b42f1817d1096 0x21542848855108e 0xa401984e7108e)))) (q (q (q (w 0x79e192865282fb 0x174428ec3bf0d05 0x15444b58b1c90ab 0xb843c5883f03ba) (w 0x116c4f58afb0912 0x19a4323825708e2 0x2b1c30486070a06 0x211c2e484b10b2a)) (q (w 0x5f60be8a1b0052 0x17242d080ff0c11 0x12c62c6895881ff 0xbb20bec17d1561) (w 0x101419f478b8512 0x178c4db48478806 0x15a42dd496b8bda 0x1c42ca85cb08aa))) (q (q (w 0x16ea038c423067e 0xcfc55a8af70afa 0xcc2738ae50846 0x5f40148847148a) (w 0x169c1138652867f 0x108c038833f1496 0xcc2738a4515ca 0xce0be88470052)) (q (w 0x2562038c96b0051 0x1c450d833f949a 0x266c0be88470066 0x5f65268ade8067) (w 0x25922d3c9e90ce5 0x12b431548478eba 0x26de1cf81869337 0x13e24f4c1010349))))) (q (q (q (q (w 0x101a4f5c46108ae 0x8dc4234a1b88b6 0x17a4427884d0aca 0xa401980710bc6) (w 0x124c3ba402989ce 0xa60148ab080e3 0x212c4278ad11099 0x21142f685e30bd2)) (q (w 0x2e2014c0330052 0x175c33f403380d6 0x21162b281a0846f 0x101a425c3a314a1) (w 0xa3413b484d8b96 0xb3c35f86d4909f 0x1b562608406859f 0x19fa014c0291085))) (q (q (w 0xfac2034a518ba2 0x2c427f43eb9326 0x101c2e78b249553 0x197c2fe83e49563) (w 0x2b7e317867295a3 0x14f257bc7670a9d 0x4642694b1d8806 0x18ec3124b2b8956)) (q (w 0x12ac2694b2f893e 0x246e48d87369663 0x1d82599c2570c1d 0xc64185476188ae) (w 0x1d863b08a3c966f 0x2a4259dc59914ed 0x11545214b418b92 0x2d1611e85889687)))) (q (q (q (w 0x154a256c4ad0f99 0x101442947cd95b6 0xdde1bb866890a7 0x5640d94adb8b3a) (w 0x2d26317892c968f 0x6425a5c10b026d 0x25f41c24b4d8766 0x13c627884ce92fb)) (q (w 0x298a558c9851561 0x4045364b4f8202 0x2d4e1b9866896a3 0x24ca5aac14b09d5) (w 0x38c10849338aca 0x17a442e40e3805a 0x5644074b5790ce 0x2aee28b8aba96b3))) (q (q (w 0x259a5adc35d10d9 0x170a5aec50912da 0xe8c33a4b5f8aca 0x2d660ad8b5896c3) (w 0x1a424b9c97312cd 0xf825b1c14d02a2 0x259a5b2c359074a 0x1a3a5b3c39f140a)) (q (w 0x101a0a7c14f02a6 0x93a5b4c5330a5e 0x120c4d9424f8a16 0xaf415f821c9367) (w 0x3c006880e96d7 0x2dbe296868296db 0x2db25b8c2b10b11 0x17b442e4b6d8012))))))) (q (q (q (q (q (q (w 0x2dd62f8883a96e7 0x21a42f283d71075 0x2de618c868096ef 0x13e25bdc5b10ce1) (w 0x161a5bec4ff01ce 0x172c3064b7f8466 0xedc1d98b6c9703 0x65c06d819a9707)) (q (w 0x984215801e81b7 0xa4c3414b858186 0x9541204b87851e 0x1c542b28b188483) (w 0x203c4a3899a9633 0x266e147860c928f 0x2e261b5837116d9 0x1f225c5c145034d))) (q (q (w 0x264c27e4b8d83a6 0x2b165628662971f 0xd2430b89ef0665 0x2e4633186690c5a) (w 0x2e4e26780e309ad 0x2e5611282d313a5 0xf8a5cbc453091d 0x262c1f24b99940a)) (q (w 0x2e6e07082149317 0x140427f84bf1435 0x286e18d830a8a03 0x24da5cec62b0c4a) (w 0x129c31549378956 0x189418d862a973f 0xc2c3154ba1894e 0x262a5d0c4a71742)))) (q (q (q (w 0x95411f498b86a2 0xf8a5d1c5850b16 0x27fa5d2c39d03a2 0x10345d149ff82d6) (w 0x269e4d38382974f 0x213e2e1884f0b75 0x101a280c4210a01 0x118429e4ba9881a)) (q (w 0x186a5d5c6810cfe 0xbdc1974bad8ed2 0x2ec621184d6975f 0x296418e83ef06f1) (w 0x10dc54443ef8cce 0x2ed616089669767 0x181a5dbc5950b0d 0xebc33f4bb98b3e))) (q (q (w 0x1dfc18b87890ba2 0x1894074866714b2 0x170a5ddc6390c4e 0x1e125dec5bd08ae) (w 0x1e52040c0810116 0x20604087f700fa 0x223c3f981c70f21 0x2f062538624977f)) (q (w 0x21d43fb81430fad 0x20040a187e09787 0x145c2a74bc59102 0x2f2608089ca978f) (w 0x101a5e5c5cd0b79 0x9b45de8b2f965e 0x199c18b87890efe 0x189c31280e914b2))))) (q (q (q (q (w 0x30c4a28bbe979b 0xf3c4874bcf836a 0x9b45e58bcd0b36 0x199c18b87890efe) (w 0x1894074866314b2 0x22c3f94bcd8c4e 0x2438d4bd19116 0x244094bd3801a)) (q (w 0x12ba5eac00f001a 0x1bd2279c4f3097e 0x2f5e0078009001a 0x24006800f102d) (w 0x183c22e85da97b3 0x2bdc32e4bdb8c12 0xc5c19c837a95ef 0x15942c54bdd84a6))) (q (q (w 0x2f862b2858697bf 0x4da513ca270ca1 0x17442de4037806e 0x193a5f2c26b17c7) (w 0x11f445d464f944e 0x29343074a2788f2 0x2fa62e4860897cf 0x150a515ca2b1179)) (q (w 0x19fa5f5c55b149e 0x117c03a4bed8c72 0x1bc25f7c0b90182 0x18b457e4bf1932a) (w 0x1004201854295fb 0x134c017812097e7 0x24c04786f497eb 0x1204243840697ef)))) (q (q (q (w 0x109c300848c8903 0x264c29e4bf988ba 0x1314578845b130a 0x2ff61358bca97f7) (w 0x10f45ffc16509fd 0x300e202848e9803 0x1542602c2570c11 0x20d42ab4c0788ee)) (q (w 0x161421089d09813 0x2f5a605c5a30b0e 0x4da606c2e305d2 0x30460fd8c0f8076) (w 0x1d92609c2010abd 0xfc260ac403149a 0x101a128c25304a2 0x2c6c50a4c17922a))) (q (q (w 0x2fec3414b1b8b92 0x16543044bfb8cfe 0x266e2eb899a9833 0xb4c60dc5f10fd9) (w 0x30762eb8a910fee 0x1fda60fc57d099d 0x5bc5c74c218be2 0x16c04b8441000e)) (q (w 0x2f2c4ed857f0572 0x18241df83af0516 0x130423f8bfb051e 0x19f45268645172a) (w 0x30843f68c1d130a 0x26fa611c9bf0bae 0x123c5cb845b15b2 0x276a611cc1d1846)))))) (q (q (q (q (q (w 0x25e44df84ed085e 0x142c0a585510e5a 0x17c0b74c2583aa 0x18dc27c8b8f184f) (w 0x16343e684e30f52 0x130431688050c12 0x1fe41f585230cfa 0x1fec20381d5184a)) (q (w 0x1fcc611848b0906 0xa3c1dc87f10f92 0x30745fd83af077e 0x198a3e6c5d708e2) (w 0x29342ab4c1d8c8e 0x30961e287f29847 0x13b2614c5c90cfd 0x10cc2764c2b8b6a))) (q (q (w 0x30be2448406985b 0x12bc57280070825 0x30ce1de86809863 0x2f3431383370ccd) (w 0x2ae45e64c358b6e 0x17943f64ab98aca 0x30de28487f88fdb 0x8cc185800b109d)) (q (w 0x2acc5eb8c39846a 0x1594312862b0c7a 0x30f62ce85869877 0x2f5c2cc8c390b0d) (w 0x170c58c828d1566 0x1f2261cc5650e2a 0x29c414c82970332 0x29c640385c50bba)))) (q (q (q (w 0x1bd261fc0e90eed 0x18461f8c418822 0x104425586f4987f 0x18461f862b1887) (w 0x1ddc6204c3f8aca 0x101c48a843d0946 0x159461f8bbd081a 0xf3c18289648eef)) (q (w 0x2f2c2d58a710fe2 0x245441a85bd17ae 0xc162b28bbd080e 0x16642c382331835) (w 0x132418282250bba 0x127c39186250c86 0x1ddc3fc844100be 0x16f45de840d080e))) (q (q (w 0x1fdc2b2842f187e 0x18943218c38860b 0x101448a849f0e46 0x9cc60d47778aca) (w 0x159418285c30fee 0x1ddc5828ad694e3 0x1c542b284111886 0xc162068a71060a)) (q (w 0x16742c380311875 0x159438a828d17ae 0xe344cc4777860a 0x2ef43bb845308ae) (w 0xc1431e863b080e 0x1dde621840d0aca 0x15943bb8c430c49 0x16f461a85c28eef))))) (q (q (q (q (w 0x1594182877704de 0x62419c866894e3 0x29c431d84070b36 0x2b045eb826f177a) (w 0x1594182877705fe 0x166c1e788468673 0xc2c5598bbd080e 0x142b2863b0c7a)) (q (w 0xce418287770016 0xc142b28339179a 0x211e5de8ba88673 0x29c62b28339122a) (w 0x29c4137875d17ad 0x1ddc19c86270c7a 0x101a182c565060a 0x2c6219cc5cb0b2e))) (q (q (w 0x190419c85ab0802 0xbfc31389150c7a 0x9bc38a8ba317ae 0x954002806104e6) (w 0xc1449385650b16 0xc142b2858b1726 0x1dde281868285ff 0x1832538c4ab0c55)) (q (w 0x17244cc47cd8f9a 0x2ace2b282ff0b7a 0x8a411c83cf0615 0x100c32a86270fda) (w 0x249c2c582550b56 0x17741148801060a 0xbfc2de8ab3177a 0x166c59742398aca)))) (q (q (q (w 0x2ef418289270472 0x2b211cc56505fe 0x2f2c19c8bd70c86 0x249c2c582550472) (w 0x159417f85bd060a 0x2f5c1818914815b 0x162c12a8bcb0672 0xbfc2de8305124e)) (q (w 0x24ca11cc0ad0aca 0x101a3f6c4030c76 0x1fb456b8ab38b36 0xc0c3128bd70ba2) (w 0x249c2c5825501d2 0xbfc5de85bd060a 0x2b611c80ad0aca 0x1fb65eb85d10ca9))) (q (q (w 0x1fb411486410bb9 0x189c48a84070b36 0x16f45de8239015a 0x249c2c5825505fe) (w 0x135a056c565060a 0x138c3d44239868a 0x1884074830c85ff 0x101424843058636)) (q (w 0x25a4338430d8806 0x133c2118774868b 0xedc1d98bd68fdb 0xb9c1708bd692d3) (w 0x2c1624580809583 0x189407083411435 0x286e48a849f09a6 0x27a258cc0ad1005)))))))) (q (q (q (q (q (q (q (w 0xf543f849e9836e 0x7743fd4b2f879a 0x2db24a2c9450f0a 0x156a60dc2df05ca) (w 0x11742e04c358a42 0x3cc09f4c3988a6 0x30fe045885c9877 0x2182325c64b080d)) (q (w 0x31063f781c70ab6 0x310e42e83c916e9 0x4dc18e81b10321 0x203a0d8c0f31876) (w 0x13ca622c109021a 0xf1c62144f381ce 0x25ae2f8896a9887 0x2efa1b0c3611711))) (q (q (w 0x43c6224945928a 0x2b9e31f8ae6821f 0x1e224e1c5f11385 0xfdc24d4789801e) (w 0x2e260ce8bce8937 0x163a0d8c1df0361 0x1404d41df8ade 0x14dc55240998132)) (q (w 0x163e200895a8137 0x256e46f81bd0fcd 0x195648a86550c4d 0x2a96002800702dd) (w 0x169a5dfc4810ab1 0x16041204bcf8752 0x11e43d242418062 0x11e43eb4c459182)))) (q (q (q (w 0x10042ed4c478f06 0x312e22984409893 0x1f4a2d4cc490b51 0x6242d54c49839e) (w 0x18413b4c4d8b0e 0x2b7a627c5bd0b76 0x4543d44c518746 0x16f45de85dc98a7)) (q (w 0x34007873898ab 0x175c3e64c578012 0x316626084d28f9b 0x19ca62dc0df0241) (w 0x1d24c0cabf1302 0x193c11b446588ca 0x124c3f64c5d8bae 0x260c3178bd298bf))) (q (q (w 0x24006800f0e72 0x3400782168e73 0x3c1084c618012 0x194e260865298c7) (w 0x31963f2850d119d 0xca2361c6c30de5 0xba379c4c30982 0x59c27f4c67894e)) (q (w 0x2b8e21e8ae298d3 0x1bd2635cad30ccd 0x193c33f4c6d80ae 0x31c6322866698df) (w 0x31b2639c4270cd1 0x16a45ed4c6d804e 0x13ac57e86728b53 0x31d62f087fc95fb))))) (q (q (q (q (w 0x200c63bc0ad0ffd 0x31ee17b833098f3 0x1eaa1a2c3450c31 0x31f6004800d001e) (w 0xe1a535ca6b0d01 0x13e40a08493175a 0x243a04bad89fe 0x84a63fc00f001a)) (q (w 0x206a640c00f0012 0x320e007800d0012 0x19e633286790c11 0x1832642c5a10cd1) (w 0x191420385d517f6 0x17546388406990f 0x19a42cf8c870cfe 0x19fc301866498e3))) (q (q (w 0x17bc2f588ea8c07 0x32260a187d8990f 0x31c2645c1a71282 0x16544b246038c06) (w 0xb842f58afa991b 0x241098a1318fe 0x191c630800f001a 0xb8464283c90c06)) (q (w 0xf2457d460398e2 0x284c63f85eb15f7 0x340048c610426 0x180c1da83b9001e) (w 0x99c0a187de98e3 0x1ad437483810706 0x10cc4614c859916 0x5546444c8f9166)))) (q (q (q (w 0xb9c2d086789913 0x156a301c60318e2 0x10cc5314679930a 0xdb42eb8afa94c7) (w 0x31fc2f5860306e6 0xdcc1b685c90bae 0x17bc3864c718c06 0x180c1b9836d0012)) (q (w 0x180c1b68373001a 0x180c1b9836d001e 0x31841b1829d191a 0x2bec301836d06e6) (w 0xd8e301837306da 0x180c3048661046d 0x31c41b183b905c2 0x3c0048820846f))) (q (q (w 0x1440394363801a 0x1f221b9c19b032a 0x1f42301c14b02aa 0x70c3cb4661828a) (w 0x340084afb837e 0x3c004870c98e3 0x3c5e94c91801a 0x324e211890897a7)) (q (w 0x1fb264ac4211211 0x101c41a89090afa 0x129c27e8a391926 0x32660a189e8992f) (w 0x2f8a64dcb9b09a5 0xb0c1f14be384da 0xd440e083e08587 0xe0c0268268993b)))))) (q (q (q (q (q (w 0xd7c0904c9f8702 0x3286005800506de 0x272a651c41d0b25 0x22e2652c2c100fa) (w 0xbba653c5f10bd6 0x2c18542ef84ae 0xea428689809953 0x32ae4be84ec9303)) (q (w 0x32b60aa807d034d 0x1c2a3a4c7490b8d 0xd745534caf8a1e 0x294e1d28a52954f) (w 0x32c6289850f0e1d 0x2a7a659c43d0b85 0x144c6574a9f89be 0x32d61238208995f))) (q (q (w 0x1a4a104c01d0411 0x248a65bc355069a 0x19c0c849238c5a 0x32ee24986169973) (w 0x199265ec1510d09 0x8cc61e46658b2a 0x1b063608b3c987b 0x2a3259ec48b0c19)) (q (w 0x122c3074a8d82aa 0x126624c861c997f 0x33062e584370b81 0x157c2ad852f0901) (w 0x19d42d984ec9987 0x33165428a4c8b67 0x2bf64ca89af15f9 0x331e1c2897f0355)))) (q (q (q (w 0x332631e836d0ccd 0xae2665c1050d09 0x105c3824ccd84ca 0x11425e80c70032) (w 0x153c2a88673089a 0x5ec0bc81a7034a 0x1ac434b87330ee6 0x145c1c186ef125e)) (q (w 0x1d1a022c3a30286 0x2fa2063c1550a12 0x2a4457841798b32 0x264a20bc5d70d06) (w 0x1dc666444d9522 0x33362858b548d63 0x1a3225ac4b50ae5 0x167c5f345738d96))) (q (q (w 0x33463168a14999f 0x2882669c6390d01 0x183266ac6f7125e 0x1a645104aab9556) (w 0x8bc1974cd78e6e 0x53465e422f86aa 0x332e0818cca997b 0x30622a6c4df0a99)) (q (w 0x1b1c1154cd98b8a 0x12d430e4cdb8d1a 0x1b1c3af822b0c32 0x2eea25ac68d0d26) (w 0x299c51246938aca 0x8ac31986188ebf 0x1a3a66ec73b043a 0x1a0266fc0870106))))) (q (q (q (q (w 0x17243064ce18c7e 0x7ac245855c99c7 0x14240aa8afc99cb 0x1702673c155131a) (w 0x28a2674c2890526 0x1766306860f0bb2 0x1764514c483185d 0x33ae03580be985f)) (q (w 0x33b6190831d0cfd 0x2892677caef07d5 0x12243074cf18912 0x3cc0ca4cf38b2e) (w 0x2c8e6788b2299eb 0x2502426c84d0c19 0x7f42ad4cf78116 0x23dc2f488bc99f3))) (q (q (w 0x33ee1a987ce91ef 0x233a36dc6db05f9 0x55a67ec9070a12 0x1ad20abc68b0d5a) (w 0x24440d346ad95fa 0x83406986da99ff 0xd3c16483e481a7 0x20040568c748db7)) (q (w 0x1b0c1d549bb9376 0x1b0e28486728757 0x170263ac07d12c5 0xea43eb45d38ba6) (w 0x26fc05689bc9a03 0x18843118bcc9a07 0xa5c1478c188c47 0x31d61608c749a0b)))) (q (q (q (w 0x22ea683c5f11165 0xfa684c5e90bbe 0x11dc3cf4d0b8856 0x22da513ca270f2a) (w 0x297a686c5f10bde 0x16742c44a5f828a 0x30fe61f87ee8b3b 0x2d6e5008b5b0f5d)) (q (w 0x28065008a2d0f65 0x28b63db85e90f7d 0x199a640c00d1901 0x2252687c64706de) (w 0x17942f588970b92 0x20042e487fe9a23 0x297a689c5e50bd6 0x172446c4a5f8a16))) (q (q (w 0x17942e488ba9a2b 0x22ea68bc5f1194e 0x1e3268cc5f10bca 0x170268dc7a306a6) (w 0xba40bc4d1d887a 0x346464188b71a3f 0x34862f88ca70bde 0x232a61bcc37100d)) (q (w 0xf8a691c7e1028a 0x1ba437b83850542 0x1f5a692c6b50d66 0x2d9a693c8b10296) (w 0x34944a082a50552 0x225a5b3c39f02aa 0xa7c1c244b18962 0xa7e37f86ef07c6))))))) (q (q (q (q (q (q (w 0x33aa694c5950cd1 0x1ac0cb4ceb85c6 0x34b601c80b89a57 0x32c2697c4710185) (w 0x3c6384d3194a6 0xc6c3c44c718012 0x34d61cb829a9a67 0x34aa69bc06d0325)) (q (w 0x3d40c94d39877e 0x3cc09a4d3b8a4a 0x3cc1de81949a7b 0x5940b0881a9a7f) (w 0x41e35281069a83 0x2082352c6f71295 0x4d20afc16302be 0x7743c141638072))) (q (q (w 0x11d42a6494b83aa 0xdbc31e86668a9b 0x351626381369a87 0x22fa67dccfb0fc9) (w 0x4fa6a3c85d06a6 0x3c39a4d4981ea 0x1caa6a5c00d0012 0x35360068009001e)) (q (w 0x24c26a7c1d50fad 0x24c641588e51156 0x3546304829717b5 0x354e47d85091191) (w 0xa561e182950325 0x189431380e90efd 0x35563be867281d3 0x1f4a6abcb970719)))) (q (q (q (w 0xa246404d59837a 0x1e526aec25b1ab7 0x3182656c7f7195a 0x1e0a6afc3b9076a) (w 0x201a6b0c1bd038e 0x2e343c2495b92b6 0x22c3f84b8d9ac2 0x2fc43064d6190ea)) (q (w 0x358e0dc87da97e3 0x35960e481c30f65 0x359e0e481db0f51 0x3c0068009103d) (w 0x70c0de87a6903f 0x1ea40e787c89ad3 0x172459d4d699ad2 0x1edc27188be9ad7))) (q (q (w 0x1e8c27187809adb 0x153c2a88d6d08f2 0x1f1c27189069adf 0x1f5c28b88c09ae3) (w 0xb7c1758d4c9ae7 0x71c0ec87a89aeb 0x1e140e187809aef 0x297448c4d779aee)) (q (w 0xb7c1f84a5d8a12 0xecc5e94d7983ea 0xedc1d9881e9af7 0x21d452e88b09afb) (w 0x35fe3c489aa94bb 0x29726c0c5c9189d 0x35e252ec8c11ada 0x5544684d79876e))))) (q (q (q (q (w 0x116c29d4d83910e 0x2bd61db8af49b0b 0x361e43a8cad1161 0x318a22bc45709fd) (w 0x22c2631c00d0012 0x6940458d6102aa 0xee45284d618352 0x194662c865094a3)) (q (w 0xfc20fac1f50329 0x21da62cc1f115ea 0x24643ec4d89828a 0xa642324d8b950e) (w 0x6be0d78c6c8533 0x3172232c2e51ae9 0x15c45934c5d8452 0x1b062b886c0964f))) (q (q (w 0x330a636c403199d 0x71463a4ccf83de 0x32960e28ca498eb 0x6ba022c1bd0089) (w 0xb8c61741af81be 0x297e0de8a5e985f 0x105a55dc1d51575 0x100c6014417877e)) (q (w 0xa361468c809807 0x264c34088530c95 0x363613f83809aeb 0x1f426c7c14b0fcd) (w 0x1e0a6c8c8770a1a 0x6e45c54d93837e 0x1e9446887e700fa 0x2a2c3d44d95900e)))) (q (q (q (w 0x201c0db87e69517 0x20040db87e09b2f 0x366e1d983629b33 0x364a6cec3b307e1) (w 0x231a6c9ca8b036e 0x22ea6cfc7dd0296 0x23b648688ed0bda 0x243647d85e711e5)) (q (w 0x22ca2d4c5a913a5 0x23026d0c8d50bda 0x17b43cd4da38bda 0x358c3fd4da580fe) (w 0x21f25c6cb8d0f2e 0x1f026b1c87f0bce 0x6dc3ed4d999b32 0x36a628488c69b4f))) (q (q (w 0x25e41c18aff16a9 0x50c1c14aff925e 0x12026d6c3a31b57 0x10c420349f793ee) (w 0x36c62a284069b5f 0x36ce26b8a4f1751 0x157a628c50d18a1 0x17a445b4db5960a)) (q (w 0x368e6d188f29b6f 0x2a2c3e481cb0f09 0x178443e4a8b9b26 0x25ec6164d939102) (w 0x25ee0a5850b180e 0x36e63018c890ff1 0x23c26ddc2e507e1 0x31526dec8ff0bc2)))))) (q (q (q (q (q (w 0x4644d14dbf8426 0x35946b387f29b83 0x7660ec87909b87 0x1c3639585e10e19) (w 0x32e26e2c4c50c51 0x7643d94cb983de 0x3bc0f7813483b3 0x6541de800e9b8f)) (q (w 0xe401d8af11a72 0x35643f94dc981de 0x372e01c800c9ab3 0x18a2659c2731965) (w 0x7bc0c84dcd893e 0x1c0448f8ad09b9f 0x2482568c7370e62 0x2b442a985ff0bf6))) (q (q (w 0x7540e487c89243 0x7243fb4ad19ab2 0x14ac27e4d599116 0x224c0e487fc9ba3) (w 0x205c0e486f49ba7 0x375e01d80ba9bab 0xa23f2c52b0fc9 0x20942034dd9990e)) (q (w 0x37661e98dd8904b 0x3172183c30714e1 0x29c66c08a130516 0x88c10a8a130ca9) (w 0x2e526edc2170426 0xa2c6c04ddd8b9a 0x18bc3624ddf9426 0x113633d844c8d8b)))) (q (q (q (w 0x378643e85ed10e9 0x2de26f1c4a91305 0xaec4b34b798636 0x23ae6db88ea9bcb) (w 0x17bc6dbc3d30051 0x1b161d186c49bcf 0x23ac2f385ed1171 0x37a618e83c091d7)) (q (w 0x37c6f5c0e709a5 0x7740ed87809bdb 0x20945d889589bdf 0x37ce0ea87349be3) (w 0x1e426fac8350a75 0x252e4a587d303a6 0x37de374839f19cd 0x134a6e6c63f1b99))) (q (q (w 0x10e427c4df9893e 0x37f626181369bf7 0x110a6ffc4230825 0x8e42c44dfb9bf6) (w 0x13e2700c597081a 0x185a701c443087a 0x1da430e49e393c6 0x3ec26c47699442)) (q (w 0xac4011823e89b3 0x183c2c4842d13a2 0xb8464040238b2e 0x2b5c5a1884893a3) (w 0x26845f94e05906a 0x1e02703c1f3025e 0x6d42af4e0983a2 0x101425184429c17))))) (q (q (q (q (w 0x7340eb87829c1b 0x384608b8b309c1f 0x36fa704ce090f4d 0x6b45d84dbf8442) (w 0x385631785a69c27 0x103c2684e178752 0x36fe10b8dbe9c33 0x189a5d4cba91211)) (q (w 0x29263338a591492 0x21d470dc5e31101 0x7a60f4855a9c3b 0x2a1470fc49f0ee9) (w 0x19241bc86689c43 0x388e563875d0b2a 0x3832712c421099d 0x32545184e279462))) (q (q (w 0x1dd42b28b9c9c53 0x38b625f8a9a9c57 0x4dc09e831f01f1 0x38be2e48ae881f3) (w 0x21fa704ce0f1c11 0x38c643a8e0f8bd2 0x2342500ca0110b1 0x115421f4d8f9b1e)) (q (w 0x22542f4888a887f 0x34242f188f49c67 0x280e50183849c6b 0x38de015802709ad) (w 0x1f5c3ec8c2d0fbd 0x1ba44d783850746 0x38e66448d8b0d6a 0x1e0e0e281bb0f05)))) (q (q (q (w 0x1e9271dc15509d5 0x1c8471d4e3d80fe 0x165c4754e3f9232 0x38fa720ca7316d2) (w 0x3902721c0fb0926 0x3612720c52f149a 0x2c0462f4d859806 0x22c42818a5d1c7e)) (q (w 0x323c5a787fa94bb 0x2d3e43088d70f76 0x1ffc3ce81550dcd 0x35bc39b86bd0bd2) (w 0x17a44644c5f969e 0x1fea62fcc5f1adf 0x2bee6bb87bb15f6 0x22526accd591165))) (q (q (w 0x22326bbc8d70392 0x7743ca4e458392 0x1fe2723c8b31116 0x35dc3ff4e459c8a) (w 0x10cc3018caa9c93 0x1fe40dd87d89c97 0x1ecc0db87f29c9b 0x7043d34e4f8fa6)) (q (w 0x394e65380289ca3 0x2c044754e5587ae 0x25c2710ce21149a 0x150a72bcb6903c6) (w 0xe3c2b28461106a 0x18342d0878a9cb3 0x11540be8a3d0b82 0x150c2aa81eb156a)))))))))) (q (q (q (w 0x39643ba84bf17d6 0x395c1e583d717e6 0x18b457f478b9caa 0xe8c19e85a70dee) (w 0x396e5b38db69caf 0x260272ec1bb1a8e 0x19a4316859500e2 0x395c1a48e5d0cce)) (q (w 0x6d46da40718376 0x134c07d8e39198e 0x1bbc5708b550926 0xf2401489dd04ce) (w 0x22e41d180711116 0x22c43fb87d71a4e 0xd4c72b40719182 0x1f7c47c88670376))) (q (q (w 0x180c1e985e90ffe 0x27761338e4a9303 0x321467b82f10d59 0x1ffc3ef808b0376) (w 0x1ab61cf860313ba 0x1ab40148e211301 0x1e2c2818bf300e2 0x2fcc0388d6f1c66)) (w 0x356c5030f16 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(15,515043509127709532471063355532),(17,8892371089404626256054),(20,1425454),(23,1720455),(25,53199119357155448965939336),(27,7416311777694326096007),(34,2535548817783202240660741470543901),(56,2810224689523245682026743579577913563855568955),(64,86871082655759),(76,95668115996815),(77,1139544310682984601),(86,1094503917570736158),(88,121510733349021),(91,111838699131638170830815282),(99,309514329630138465305336471574),(105,282270278373146871828672757766),(107,111838108835827811588194388),(109,8117414157133615882380),(113,116009685147786),(114,70124486732194071539032209),(116,9003105606937009922230),(124,64078972100324597892792456),(127,1139547611097555113),(131,14462490561363849658374),(135,716156463526002742),(150,133055538405577),(167,122407096840658888262115334),(171,1825580289944514897476308764278790),(175,8264983604474263158880),(177,55616823422429918951276689),(184,981886983952629915),(185,3383607),(188,9335137998015349260457),(190,8892389116998885998797),(195,5050916748228279694518374927663136),(196,127008761258150),(208,136904701657289),(215,85222285762590),(216,6678437513345541177480),(236,7084234350619175419937),(239,2454431560583041301546289728946210),(243,1135041812513849533),(244,123709823377561),(250,66498041368780108440174737),(259,80273610948643),(260,10847144907794660253719),(264,91819019944070),(265,94018043199622),(266,98416089710726),(267,124804368777350),(270,14905419600110310195234),(271,92918531571846),(272,95117554827398),(273,99515601338502),(277,194620672491619),(279,11437526291494759424041),(280,1090000867430719627),(283,139104932995265),(284,13289054375),(287,819750800968704134),(288,128106460790951),(289,1035927981531652230),(295,29319808829428677921341469),(296,869298093518282912),(308,10994736874783114616842),(312,1062978718233223343),(315,837765199746654346),(326,130304208887976),(330,41875144472763757057525538908229812372),(332,130302598029450),(335,1059696320886729280101571313679),(353,11806425149670160719904),(359,2271877479334687806636249575604240),(375,8855301948225745174700),(381,11289920813158069854226),(382,11289920815357093109778),(383,5829855740962542395422),(384,76171477315286115515269330),(386,134704335896755),(387,133605830877331),(389,837769598330101906),(390,131955691233424),(391,1089973376620322962),(394,819750800968704151),(412,8892398125847945208020),(414,11806479192865622130720),(415,9335137998015416770772),(418,37783212025555599678210098),(432,869296444452053046),(433,1008905284121591904),(435,136904768413865),(441,544755279439118145865691332752),(443,136904768299161),(454,1121528814205984976),(455,8966180598543021744346),(469,2515266397298923014271456770277404),(501,9335174027361318961352),(503,9187577530932499062936),(509,13289054361),(510,851282595832750218),(511,14794739153262386675778),(522,15503376519),(523,1139543208688459933),(536,15503794326),(538,2028466290842674116885172300431366),(543,128657693294795),(545,1053963273782313164),(550,9335137990317962666160),(555,1067474072664383642),(562,869293696008462448),(576,123709286916241),(588,916177787546131378790954582034),(589,34458075586179676921987090),(598,1094495670428213395),(600,76473228997194221915807808),(602,4125806661722910743014263376384913609589063714),(618,1094507216374653129),(620,127007686975511),(628,720663361889706126),(632,121510733373638),(633,133055739748507),(635,120410147610774),(640,986403230916862106),(654,1139540462862180509),(671,1135030266232520860),(672,16309248150),(674,15503868105),(677,1089994819513163936),(678,12987052816778924777545),(689,1621353595046060072),(691,15705358563),(692,16242229475),(693,16242262243),(694,3579064710499651502097),(697,10884029392041627942946),(711,76473487400253688167137481),(712,132506990485703),(713,13282160193960348811304),(718,1121523314097201318),(722,136905573867689),(723,37783211921949166198521888),(724,623996742093032377854448730280),(729,7708172341677700124820318760296474),(739,13429734148749316948012),(745,1058458625931321514),(748,9187564032779745624237),(761,14905473672996545216558),(769,711654509138894875),(773,1139543212648186057),(785,9187573052623585460403),(792,13872496542212319518776),(794,2515308503280075497729613917339700),(795,14295441555),(805,1139545409590984885),(807,9150688575525389566132),(808,1117027414004105366),(809,1135041812513841332),(810,9298276039463032750258),(816,6862891406993494630427),(818,1121530463808970936),(828,139103322046624),(834,14351864145614343323654),(835,13651153631026661179442),(836,14499438098204019736582),(837,14647012050793696149510),(838,14315123789751604543522),(839,14942159955973048975366),(840,15089733908562725388294),(841,9335174031210683621558),(842,3449143),(843,3514655),(844,3547451),(845,37782916774058281973399612),(847,3481873),(850,1855580357618237472),(852,3514649),(853,3547417),(854,343045006045318076419390983664371774758971),(855,3416349),(856,792729752825061391),(857,3383583),(861,9150593972441799458873),(862,3547423),(863,14499591230488700059682),(864,277331515939561726010775109666),(865,14020088509750865256508),(866,2535600816706162261670368614023197),(867,3187043),(868,990912324880752787),(869,3186983),(873,3383599),(874,134704336044232),(875,3186995),(877,11806208971389213605905),(878,36574286156372784414244886),(880,1292586425543950368),(882,3547447),(883,10551893412126692425745),(884,3416379),(888,1711498158918041660),(889,7859263338288086687922),(890,711649014735487006),(896,3547457),(897,8892199941622528737425),(898,2028448957264014187361744988487686),(899,14647165200672710262850),(900,623996742166823858300951838766),(901,14942313105852063088706),(902,1080990364205138054),(903,15052993570294320398402),(904,3383631),(905,3481935),(906,1094504467595583690),(907,3187027),(909,1089951383434608754),(911,2842945),(912,2842911),(913,139104530219221),(914,136905573802167),(917,1080944184179867760),(921,3514721),(922,702641815480746012),(924,76171477310752275358351477),(928,1053922586415644778),(931,29319845686869884500394006),(932,14905473674646081077292),(934,72844901912760708811284618),(935,1094498417932353582),(936,69823804961424090900816010),(937,1860050425496748082),(938,3416435),(939,3449203),(940,626471110829865676385589756092),(942,136904701657257),(943,1085497268072161446),(944,623996742093032377856596467912),(946,9298244509318174605513),(947,3088737),(948,284755830743754298146871984154),(951,11585118278274758623261),(952,837771247530205330),(954,15436759240),(955,139104060145757),(959,837771247731761298),(961,702640711069343775),(964,98968060395688),(965,76171292838832680935833759),(981,684627416971264024),(997,11806208973589243494429),(998,9335137965575863779358),(1010,9335169515515353694236),(1013,1085489020191482032),(1014,15638249682),(1028,679959),(1029,131956496572573),(1031,819735405792378934),(1033,837749804301860922),(1035,864771402066083904),(1037,80273610948686),(1039,981883686357368922),(1040,1008886590141939808),(1042,76473708761179823500034248),(1044,10588994098295986184221),(1046,1720343),(1048,1562766664964194318),(1050,133605831188693),(1052,1135006073687965820),(1054,37782916796576829731733536),(1058,1121529913650503881),(1059,8671010170416454492330),(1060,9298240006267967611082),(1061,940939013525403965817992208413),(1062,8892389106002628772016),(1063,8670987639222433071242),(1065,9335169527061703000269),(1066,1139539913106366621),(1141,1917158),(1142,1966310),(1147,16242262130),(1156,16309248198),(1157,16644964472),(1158,138554170458236),(1159,16108011694),(1160,2629919),(1161,1445673074652561430),(1162,133605831123122),(1163,9150666047626010296409),(1164,10551947470165694996502),(1165,1589806406348177440),(1166,1292568830941724704),(1167,3449209),(1168,36574175444400737622622240),(1169,1445790178681356344),(1170,36574286156377732283760672),(1171,1094503917638443206),(1172,36574286124865180886564896),(1173,29319845686869884500393998),(1174,36574286084320138514333728),(1175,3383611),(1176,594245071879327059109264850984),(1177,74962367014719950362837190),(1178,133605428519114),(1179,133605830647955),(1180,9039999100585275711690),(1181,8855139778499468304443),(1182,13288808583),(1183,16108011627),(1184,10551947470165694996494),(1185,86441775180659589822799886),(1186,1008911880251637793),(1187,601707171482019217629267410998),(1188,11437526296992653131814),(1189,864776900026572833),(1190,14027399318),(1191,10551974489564368805902),(1192,1228883),(1193,139104596893867),(1194,2629947),(1195,309514328670813196232205615135),(1196,1139543212648366288),(1197,9298167906338033598497),(1198,2028478672963555933725056765018140),(1199,1139547611231568050),(1200,1139543212648317130),(1201,19647258394216945615552526),(1202,8560329705972183711912),(1203,11806479192865622065184),(1204,7121294485151041167390),(1205,136904835448911),(1206,1445708812874547232),(1207,9298280542513911357651),(1208,132506252288160),(1209,309517654212968340240143351840),(1210,309521584070549411513952895005),(1211,707150362641645626),(1212,3383643),(1213,279806791223248854758038175773),(1214,1562782060006162458),(1215,2580767),(1217,1134987379708313724),(1218,139103322218696),(1219,29319845722916825407553568),(1220,2629943),(1221,19647073926779507122053142),(1222,1414228693312036890),(1223,1292563883072208918),(1224,2547999),(1225,139103053766856),(1226,3416445),(1227,14315123807345938333762),(1228,16107421726),(1229,1139543210836074669),(1230,12885827648),(1231,16107700288),(1232,139104933011640),(1233,14698070163),(1234,4612208486017445355549),(1235,18136064262251954405949466),(1236,18136064257745605194104854),(1237,1139547611231699122),(1238,1094504467595583658),(1239,3416411),(1240,139104933011688),(1241,1139543210634641553),(1242,1085494517078286505),(1243,5050916748228279694518374927654944),(1244,121508719665298),(1245,133606770196510),(1246,15436333086),(1247,15704768542),(1248,1134992872366907451),(1249,1139525068424331343),(1250,9298212941231439749181),(1251,12885426223),(1252,12886327360),(1253,19647110820264355939139598),(1254,1139547610493149365),(1255,14295416979),(1256,8892199937224012554408),(1257,9150670557827942449320),(1258,8486340030308973068315),(1259,16108044462),(1260,9298244509318241714380),(1261,129206173802669),(1262,3205006987011381251101328037863471),(1263,11806208971939372072977),(1264,3383667),(1265,1445719259778662482),(1266,1445719259778662450),(1267,7084382987553988771984),(1268,10551785325185745502233),(1269,130306826453197),(1270,120410684883144),(1271,3039543),(1272,7674750867052342616200),(1273,3121463),(1274,1855518784631537696),(1275,1013424825862111377),(1276,13872496542762679066649),(1277,9298275992726473170974),(1278,9150639008432972570679),(1279,8265127720761850642528),(1280,9150449851754151936057),(1281,19647258443769736394440730),(1282,1445688469694529562),(1283,1085496718383489169),(1284,3121467),(1285,2150183021712667094620374800023562),(1286,129207784136843),(1287,8892393616199057277072),(1288,11806461178466844147744),(1289,1139543212648317098),(1290,1139544862318485724),(1291,7084261359569871495198),(1292,13651108582383788974135),(1293,133605831123130),(1294,139102986403957),(1295,139104060407989),(1296,11585073225236054728730),(1297,58336906516558436010918024),(1298,1085497268072218825),(1299,131951059804241),(1300,132505379938449),(1301,1135040155125456974),(1302,15704719384),(1303,15503450247),(1304,123709890977992),(1305,7084252354570109820987),(1306,837765199746654363),(1307,8560154010057016500288),(1308,120410617782426),(1309,128108205932745),(1310,9150670557827942711496),(1311,7084401006900703273116),(1312,1013430876666159254),(1313,121510196510920),(1314,1135044011537268948),(1315,123709823377559),(1316,75264635376617603538010264),(1317,1121530463741853896),(1318,132506252378321),(1319,15101173920),(1320,1139544861915488429),(1321,123617277192009961460531234),(1322,1094498968963555482),(1323,1013430326775750810),(1324,16712106153),(1325,127558852616358),(1326,1544935864179909287624018828967767630418009491356321570838),(1327,3579078226246335963158),(1328,1094498968359362743),(1329,264946977058585753522872246294),(1330,309504657042854804172140847118),(1331,127007620407462),(1332,1099011915513651410),(1333,139104597278893),(1334,16926990841650492131688462),(1335,11806479192865420607517),(1336,626472622208528154501192302766),(1337,9298244509318241820880),(1338,9003002016999626956948),(1339,1085497268139204777),(1340,1121528813870252208),(1341,132505110650929),(1342,113647919311233919278841905),(1343,10551893412126692392977),(1344,29319698112917294823981078),(1345,29319698112917294823981070),(1346,1121529914053157077),(1347,10551803340134145040406),(1348,950371685185945738),(1349,711654513233231905),(1350,104576695519583047600529439),(1351,29319845736440270149648410),(1352,132506990485680),(1353,900821639964467334),(1354,1139539913509396685),(1355,1950088878576943126),(1356,16926990841650492131721238),(1357,14094164121),(1358,1085494518957400233),(1359,12987052816778052313120),(1360,14698586262),(1361,15503401095),(1362,837756402579759239),(1363,11806461196059701379097),(1364,986399382491603098),(1365,106394364519677170971017248),(1366,1121530463809020113),(1367,71032730754029767500349595),(1368,76473708765686172778922184),(1369,1121524415823773900),(1370,15906644173),(1371,15503646855),(1372,9187577560622870356153),(1373,4612122915974116999197),(1374,1085495067505336465),(1375,12765709898993713274909),(1376,8892199937224012447774),(1377,1121529913046130869),(1378,1135044011537268957),(1379,136905574195431),(1380,596758433233301074223644999712),(1381,1139547611231781084),(1382,9298280542513911357661),(1383,62870046267194771252543623),(1384,864778000343506977),(1385,1711502556964552764),(1386,12765561280205473407007),(1387,9298276039463033012434),(1388,1139539913106604205),(1389,136904701190297),(1390,1135044011537342665),(1391,14020088512500852293692),(1392,3514715),(1393,1058466323049701515),(1394,133055538430150),(1395,1139544312226996437),(1396,1062978719844090060),(1397,1697892797673570336),(1398,1139544312227045589),(1399,1085496717980950733),(1400,139103053611165),(1401,132506990280809),(1402,869298643206905995),(1403,36574286124867380446691360),(1404,123709286867144),(1405,1008893188151312417),(1406,1032515441575152628765896966170),(1407,8377239354492949303023205873852442),(1408,76171514199766513923891408),(1409,133605764063437),(1410,8892344068353730928655),(1411,62871706699349633019265160),(1412,126458669998280),(1413,126458669924552),(1414,1950094376806318112),(1415,544757697290793403921059741836),(1416,1292568831210225696),(1417,284744042757759830836367278102),(1418,1139544860908806301),(1419,136904768495769),(1420,1058472916629209118),(1421,1139543212648267957),(1422,8265136760399987286172),(1423,1139544860908806325),(1424,1135044011537080521),(1425,76473450484245341574242449),(1426,9335169527061367455956),(1427,277331515939597768003812868140),(1428,2271889873848535090615370251567138),(1429,16308953235),(1430,1062978719844114637),(1431,12281397278),(1432,16308682899),(1433,1085495067505270953),(1434,1666456664415027250),(1435,851282596369686674),(1436,133056410894537),(1437,1085497268072095913),(1438,1085497267669303441),(1439,132506655146185),(1440,1139543212648112304),(1441,121510196502728),(1442,1044962120432017543),(1443,5903674262249538740366),(1444,309521584070535900715876286496),(1445,720660062952120456),(1446,58337349238422802915295372),(1447,318541518243896330974702087366794931560480),(1448,16926990841650492131713038),(1449,136904768495785),(1451,15704965174),(1452,6715331001493094449206),(1453,1116992773347090489),(1454,309514329630138468605683433504),(1455,1094503917571096746),(1456,14020088505352482938909),(1457,123615100291544634567647238),(1458,11806479223652350337056),(1459,37782289463144991374442527),(1460,123709890822301),(1461,122105197422654854925770786),(1462,819754099772031030),(1463,1139540463198052540),(1464,1044962120431968431),(1465,12214657078),(1466,100067235717174),(1467,131953610448950),(1468,139102986346675),(1469,14020088509751536091179),(1470,120960977551507),(1471,1044962122311000233),(1472,1085496716772876464),(1473,7121294492848293650486),(1474,70427603630808318149271692),(1475,139102986313901),(1476,554660008826812758685718421535),(1477,10551947455322220896270),(1478,1008893188419747873),(1479,1139531116342476954),(1480,616564261504849560192244039702),(1481,13288923274),(1482,9150670557827942441133),(1483,1008921229120831632),(1484,19647258443765338347929626),(1485,98416425255046),(1486,8966135548799832473746),(1487,133605831172274),(1488,8966135553747634798738),(1489,8523413684433464967302),(1490,11806208973588706598929),(1491,8523413686082732408966),(1492,1094501717742616780),(1493,76473561110659443088392348),(1494,544759813427198308464242081834),(1495,11437499272096421175334),(1496,15638012054),(1497,8670956118973984866442),(1498,96718677547955175890878481),(1499,1121528813870399654),(1500,1121528814205796553),(1501,9335174031210683580598),(1502,129207784546474),(1503,1013430876665806993),(1504,134156727894235),(1505,837756402579128347),(1506,8855274911783164182555),(1507,12987070831177165439005),(1508,160949132097932079029763121166),(1509,1085496717980573866),(1510,9187577560622870315190),(1511,37783211921949165929889821),(1512,864777994169081871),(1513,1089970077414260850),(1514,837768498281513018),(1515,810742502202261534),(1516,864790096045736000),(1517,9298244509318241452204),(1518,1116998273120755879),(1519,1094503917571063974),(1520,1094503917638443174),(1521,1139539913509134509),(1522,1139539913509036205),(1523,1085495068646342832),(1524,1139543212648366256),(1525,9298172442926768193692),(1526,1139547611231781052),(1527,435806883542358030672054009992),(1528,126039408962314107372666940),(1529,1135028616763613340),(1530,945855987910377618),(1531,6457072074813548388382),(1532,130307766091985),(1533,1139540462124204220),(1534,1085496717980590253),(1535,990912328102027403),(1536,1058466873409249419),(1537,123159598211216),(1538,1085497268139139241),(1539,12987016787981905813536),(1540,1094498969366208720),(1541,1085494518957547689),(1542,8892141388778314014750),(1543,7416311777694326096017),(1544,7416460396482029322385),(1545,123709018349713),(1546,9298244509318174744777),(1547,1094498967956816050),(1548,1121528814205984944),(1549,7121262966551994310710),(1550,139104932921525),(1551,128108608643282),(1552,10603585566),(1553,132506252443860),(1554,102814940921886),(1555,7490215850328657715346),(1556,1139544862318485692),(1557,12765628834750780497946),(1558,12765628834750780792858),(1559,1121528812594897041),(1560,8929260079450714431688),(1561,1139544860908757149),(1562,123709756276893),(1563,9298140884736309698590),(1564,129206643695786),(1565,6789217058629136621704),(1566,1121523315976298665),(1567,819741997224288271),(1568,66497635414310240307650577),(1569,1581110),(1570,1134986279256858705),(1571,702640713217220636),(1572,7084252339176946802713),(1573,119860794843274),(1574,9150666051479267508390),(1575,8707921672960638042284),(1576,114852565094406981922807837),(1577,824245603361079320),(1578,9298240006267967209642),(1579,1116991675178483832),(1580,58337459990950886725853323),(1581,6715326496793754263686),(1582,9335169527061702738093),(1583,2765610946136041165881403768111936402981609504),(1584,124806650757288),(1585,98967590600871),(1586,9150566931049000927325),(1587,16309248135),(1588,990912328102273181),(1589,14020646993489933598780),(1590,1121528813467541680),(1591,9335169527061367193780),(1592,810742502202146832),(1593,136903225057464),(1594,2398346971400487747601),(1595,1094501713648107550),(1596,1040418382992457758),(1597,11437499272096421175318),(1598,810742502202212376),(1599,1053941280395296874),(1600,98967590625448),(1601,98967590600782),(1602,38884340828257813667862648739894386702),(1603,15705358383),(1604,981870484633411611),(1605,86446239585456102966550542),(1606,75264524642109965081100456),(1607,1008926170479853643),(1608,1035926881885814886),(1609,133606300934345),(1610,133605361328329),(1611,133606300934298),(1612,10551803352778528759833),(1613,115460734533766),(1614,11806208974138932191257),(1615,777516413555760094553181634604),(1616,9187311814154826997899),(1617,13282160193960348950568),(1618,2398328957001978265617),(1619,1916975),(1620,837769598330101899),(1621,27808651491857247890653210),(1622,708149460354184458774054821920),(1623,122408351372412926619615298),(1624,123315045737123898500644930),(1625,1058470171944280203),(1626,10847144909444330348550),(1627,123617129618052973334986786),(1628,56825306493165181198278795),(1629,1666447868389384290),(1630,117570471193471488694116358),(1631,1085495068646047889),(1632,1085496717511073962),(1633,123705796829329),(1634,9187573055923462873297),(1636,136905506693301),(1637,117570471175457090184601610),(1638,12765583798204147130397),(1639,123705595469969),(1640,1139543212648267893),(1641,1139547611231649980),(1642,11843327642267988451354),(1643,13023919262985399754778),(1644,1121528813869989997),(1645,262474119626695491017844785186),(1646,549957784193497929607120731413282958934050),(1647,122406174417886809864421391),(1648,1139544311153205436),(1649,1139543212648169648),(1650,1085491220019667089),(1651,8458542304514273450104985848602655),(1652,129206173704365),(1653,72845455256526777952116878),(1654,139104060121269),(1655,626472924403067052012930293960),(1656,1085497268072161425),(1657,1085494517279621265),(1658,66497856869815823421882521),(1660,123709823328401),(1661,9150404801458388541468),(1662,9298276025712023183453),(1663,1445673074652561422),(1664,702630266581557309),(1665,16308748318),(1666,1121528813870096557),(1667,15033172015),(1668,1966187),(1669,1049431081818857606),(1670,1884207),(1671,139104932503705),(1672,1139541010738053167),(1673,1139541008456212510),(1674,9335119983616369492064),(1675,16980484143),(1676,1966127),(1677,9150404794861318774800),(1678,1062978719373934731),(1679,9335137998015349203089),(1680,1139509673315147823),(1681,8855419025868774957083),(1682,86742825904327641916506138),(1683,981870485908709403),(1684,136905372786872),(1685,66497856833787026402918545),(1686,53198971783200660266270860),(1687,6493974569610130817105),(1688,20771215915288153484462613428554760226),(1689,134702188298408),(1690,8707655931444491026493),(1691,66498483964537087903039633),(1692,76472675437228434505547921),(1693,66196547657538609962229900),(1694,55617266144289887205113992),(1695,76472675473257231524511897),(1696,986374640459890766),(1697,136905506594969),(1698,8154420235271450837128),(1699,1116992768381034553),(1700,7859141725703172726920),(1701,810742502202245148),(1702,1080962878159519856),(1703,702614873418768417),(1704,9298244509318241558704),(1705,9298212975316300472413),(1706,1945623766286172220),(1707,616566986052654815771297906832),(1708,1008911880251097121),(1709,98967926169768),(1710,128105185681579),(1711,1139535513248047272),(1712,708167595791306904534069272598),(1713,128658297012282),(1714,864774697848676383),(1715,711652310518341665),(1716,711654513232846881),(1717,9335137998015349399721),(1718,1116976276981882958),(1720,9298275989428407902297),(1721,1134992874514653262),(1722,626472622208528145703354466485),(1723,8634085138372831223839),(1724,869295894763380881),(1725,73147133381172415805235314),(1726,8043649714780571410522),(1727,76473745663672969002844328),(1728,76473450479738993033724076),(1729,9298140900131283918875),(1730,9298167940976811319440),(1731,708167595791306957863470358560),(1732,8043618117555973234715),(1733,86446239585456102966550550),(1734,11585046203638290464813),(1735,9298140883638609731611),(1736,8043618171438351753274),(1737,131956831895610),(1738,708177872841365309530366246959),(1739,9297870667660967288857),(1740,8855148809893817745441),(1741,67706967192906584519057504),(1742,7121271974300937879709),(1743,8486484144393913065499),(1744,15436873824),(1745,16913318012),(1746,1035907084434268175),(1747,8264843959342521901081),(1748,8486484127351483146333),(1749,11584825526706189361181),(1750,11585118260681968443421),(1751,127007821758614),(1752,127007821807820),(1753,1040455223209099414),(1755,1499182),(1756,981871590654828571),(1757,7121289990348245041297),(1758,136355549855864),(1759,9298240006262598221958),(1760,14698340499),(1761,864778000075071521),(1762,1094496219781808306),(1763,55616380669045303061651592),(1764,626446022704158281875865084041),(1765,6641602569793717756041),(1766,139104530112690),(1767,56825306493165181198278796),(1768,1139531116342124698),(1769,8486367051903113371681),(1770,58034269170230913495998497),(1771,62871558931738411075223692),(1772,15705358519),(1773,74962367019223544285446278),(1774,9150670557278186627245),(1775,76473450479738993235148974),(1776,15436562490),(1777,9298145417475747004540),(1778,11806713413031996907552),(1779,1499239),(1780,7084401006901038776476),(1781,10403102867),(1782,1269907),(1783,684626314707607585),(1784,626472622171607642006290563222),(1785,47153494035810483368894497),(1786,76171292771278136769462476),(1787,1032515439619671655611617468447),(1788,16309198998),(1789,1053963273782313099),(1790,7859263322892843270280),(1791,128108541304966),(1792,132506654941367),(1793,990912328639283339),(1794,623996742166846378499186073800),(1795,5050921698178590426475167734767767),(1796,702645114417717281),(1797,15101198369),(1798,1094503367077224661),(1799,128655343345722),(1800,16308756627),(1801,128106594836639),(1802,309521584070553915114385768480),(1803,309521584070553915114117136413),(1804,115462211027079),(1805,131953878229050),(1806,16107651130),(1807,133606099558600),(1809,616566985868164850988013240472),(1810,14094573769),(1811,8966171585845403492552),(1812,1094498419342008529),(1813,73450914457169251246981266),(1814,121510330359961),(1815,9335137998015014060236),(1816,15704997946),(1817,15705047104),(1818,16108044367),(1819,1171591),(1821,12765561280206010277919),(1822,9297807599670978142223),(1823,27808651527885493341773846),(1824,9298244509317772058781),(1825,63776408315763146707173407),(1826,8043645194133748531233),(1827,1008911879311573025),(1828,8634085138376321482785),(1829,3205006987011381251101328037863466),(1830,8043492070646436339745),(1831,7084261378817700397089),(1832,5756068733877083168796),(1833,1917102),(1834,1917087),(1836,76171292811814381706494108),(1837,55312968343251016309014559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2557794,get4 s2557794 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2557794 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab44c0c3c91ca5 0x29cc12082b88d5b 0xf4c26b848b05ba 0xa403b80fb0f4a) (w 0x250453186e704ca 0x27040dd8e4b13ba 0x1c9c35e87e7100e 0x90628188fb185a)) (q (w 0xa46ca848b1825 0x1af4120889d0792 0x23446c78c2d0e4e 0x140c03886ad11f6) (w 0xf62038cbf30f16 0xabc3338c6106be 0x168430f828907da 0x28f42dd85c10c1a))) (q (q (w 0x155455a845502fa 0x1dd425f8beb0a86 0xdf45f980711cb2 0x40448940718f16) (w 0x24445da417d993a 0x21741e98029195a 0x7dc3db879502fa 0xe7c4b881b503e6)) (q (w 0x1fdc4458b6902aa 0x33fa120c8c11162 0x5545ad833d1b4a 0xb5c31e83788d5b) (w 0x167c63686630cd2 0x7dc5b484d50d5a 0x6d468183d303e6 0x244e2f688928d5b)))) (q (q (q (w 0x2da44b884d50d5a 0x231e2f688c68d5b 0x1ab65b484d50d5a 0xa2531c98d15f9) (w 0x1ab63568b558be2 0x1ab4479c5ed11e5 0x39045b484d50482 0x25c40fc80710f16)) (q (w 0x14ea038c07116d2 0x2b1a120c4010806 0x75c3cb46ad8c7a 0x38aa3c5cdef0f76) (w 0xe3c6864c139c22 0x304c25f853b08c2 0xdf41eb802907aa 0x304e72a80710482))) (q (q (w 0x2d52636c3d71391 0x32b64608c9d87ae 0x134c2be810b1739 0x317c52e4cc7899e) (w 0x134c66380fb169e 0x2c04609837d0a06 0x183252ec0711b0a 0x1c9c23087011bca)) (q (w 0x124c25f8e3b0a76 0x3614539850314ba 0x17a44584a5d80e2 0x38cc52e8b019192) (w 0x25141e98d0311d6 0x1c46098ca70052 0x2d3e37c833c94bb 0x317e4598d471bee))))) (q (q (q (q (w 0x2b8435e829f1281 0xa7e0aa8e3b0e4e 0x18a422d84bf0a75 0xbc431685c50c1a) (w 0xe0c339867505ba 0x99c34c87730052 0x30b4655872712f2 0x140c6bb81550866)) (q (w 0x2a146178bda8867 0x39144614c2d8b2a 0x37dc1a98b4e998f 0x17a446b886711f2) (w 0x329c01483d318be 0x2d3c2198d58969f 0x2c04719839f1a06 0x23ac01482dd185a))) (q (q (w 0x304c0388a5d194e 0x15942308df48867 0x2fc43974a5d871e 0x11e45ae85510576) (w 0xe7c3fd87f70f0a 0x1a644c68628969f 0x14ec3be84bf098a 0x140c2e284610cea)) (q (w 0x1be44978a62931b 0x183415d89670dee 0x36145a78155131a 0x1b9a531c39f0a06) (w 0x31aa5a7c4790dc2 0x116c3f54b5d8692 0x26343978aaa8fd7 0x554281839f1bee)))) (q (q (q (w 0x244e489888a8e5f 0x72453182dd0e5d 0x263646388b08e5f 0x368401489130e5e) (w 0x10cc52e89bd1a1a 0x38ea219c0711826 0x35da397c15512fa 0xa24becd590bd2)) (q (w 0x118451e4a638792 0x33a43f54aab88b6 0x34345314bf188aa 0x10cc4c08a5d1827) (w 0x17a447d443380e2 0x16841b34c2d9182 0x30b452e88f298bf 0x1c621988c100e2))) (q (q (w 0x22e2219c3d510b9 0x1c4479cd091c6a 0x124c217869a98d7 0x171441a8ad71092) (w 0x140c476838f0aca 0x2b5e445839f0d37 0x225a67bc4870abd 0x2b5c34d85e3073e)) (q (w 0x23b234dcc6b00e2 0x89418a4ad794ba 0x38140c483c91b66 0x14bc1c785650bba) (w 0xc2a18ac1f90a66 0xc5472c45338956 0x31ac03883c711da 0x1c46358ad70d36)))))) (q (q (q (q (q (w 0x232c2f188b0862b 0xc5618a80710d37 0x211472c8b6914b9 0x1c4476831518d6) (w 0x2b5e0708770862b 0x339a04cc09900c5 0x118c5c24c6b8dd2 0x15f43124b8588b6)) (q (w 0xdb42994ce78cc6 0x1c9433386250c4e 0x1c9667384ce8a67 0x2302567ce37159d) (w 0xc54684c9010bc6 0x178c480407180e2 0x35be0dd8e50862b 0xa26c2ca3d11d9))) (q (q (w 0x116c6c24d8f87ae 0x178c47f4d8588c2 0x36d615780289b2b 0x379645985e911ad) (w 0x7341ae82671405 0x1f5c3db88b9073a 0x280e44588bf1a4e 0xa40be83d310b9)) (q (w 0x1edc3fb8a03073a 0x280e4458d270fae 0x349e2c482390045 0x23ac6f7c597081a) (w 0x1c44c2852d149a 0x22c471f87f69beb 0x121c0fe855e9bef 0x37d66fa88f29c0b)))) (q (q (q (w 0x38865d88e430fd9 0x32aa715c40f1279 0x323c133814b073a 0xa7a133c8d70fb6) (w 0x45401484d30926 0x30ac1c2429f87a6 0xf8437b892f12f2 0xe74501829f1a8e)) (q (w 0x1f5c45c87f71ab2 0x2bfa14fc6031116 0x26cc37b853d098a 0x1e741a982dd07c2) (w 0xf4c1ce8b4f10ce 0x235c3ef88f91aee 0x329c68185e90052 0x140c301829f1c66))) (q (q (w 0x39546fa80711602 0x1f6c0dd87fa853f 0x23ca3cecad1111e 0x37bc578429f853e) (w 0x2e74070862a9407 0x25345784b4f89a6 0x1af44be81a501f6 0x5542498e3b0e4e)) (q (w 0x23ac6818db11406 0x14e472a8df50a06 0x2c04038829f0a6e 0x263c0d2429f91e6) (w 0x263e16e8cf292fb 0x2e9a501c0ef1695 0x1c8c1eb840707aa 0xe3c2b28a2f08c2))))) (q (q (q (q (w 0x25c4709833e9697 0x30ae6868028974f 0xa7c5a58c8f87ae 0x3ec71f4cab80e2) (w 0x36c4206849309ae 0x38846814db1815a 0x36c44768407067e 0x140c298852d080e)) (q (w 0x34541c7433f80e2 0xcfc4598da10bc6 0xcfe655829f00e2 0x11843918db1080d) (w 0x1c4281838f0aca 0x1184391853c9a07 0x236268ac38f0aca 0x22cc26a8db18bc6))) (q (q (w 0x2d2c5d388ec9beb 0x2e9e038852d130a 0x3ec42f835312f9 0x62426b822d0472) (w 0x231c4678565081a 0x14d45d387f91912 0x22c444688c3130a 0xcfe14f8071067e)) (q (w 0x14f2463c4011639 0x231c3ba84bf1b0a 0x151c14f80711a2a 0x2a5c42f4b1d867e) (w 0x8b411c873701f6 0x62460382f109ae 0x2bc44658627081a 0x340c2e486771162)))) (q (q (q (w 0x1c4281838f0aca 0x2ba41de8c60952f 0x2d046ee82d70eb2 0x23b401485c90c16) (w 0x2e9e29c8af11a1a 0x2c746558a9700e2 0x14f219fc29f067e 0x26143ba8aab097e)) (q (w 0x2a5c4b888c6952f 0x249a58ec5c9071e 0x157c4c284270842 0x1c458e88ed1a2a) (w 0x2c7619f81b5053e 0x14d45788df51b41 0x301e14f8071163a 0xba409f878b03b1))) (q (q (w 0xefc630825704b2 0x2d043ac83bd031e 0x172457484070c16 0x14dc29c8547036a) (w 0x1e2401d8c3a83b3 0x370c493825517ba 0x174433b8627128a 0x15945a5840d0b16)) (q (w 0x1e262a381b5071e 0x23b23c5c08f1ba9 0x2c740ec8af10f12 0x1c414f833f180e) (w 0xf5c3ce83e083b3 0xe740148aff0dee 0x223c3ed82670296 0x2922133c6391186))))))) (q (q (q (q (q (q (w 0x157c70386270676 0x166c2138bb10ace 0x18e433189a1130a 0xc740888378853f) (w 0x37342be8bab09ae 0x26841ea877f1356 0x384431c8a590cc6 0xf543bf86268677)) (q (w 0x18e4708833b0ace 0x264110433b9342 0xde455b83d3170a 0x200204cc463040a) (w 0x38fc3e487ff12f6 0x1fe46448746867f 0x37dc0618a27067e 0x135c07d8131025e))) (q (q (w 0xda43bf89ab0afa 0xf0414789530132 0x2eac22d8463063a 0x124c25584bf0a7a) (w 0x10fc52c85950e4a 0x198c4d0834904ce 0xcec0b885030c72 0xdf403881d9053e)) (q (w 0x1fdc4ee87fe8133 0x7c0408c850ff2 0xf041028029051e 0x118c1cb836907a6) (w 0xbc43bf831708b6 0x189c255853d1756 0x2642b387750e46 0x18e452c89a10a06)))) (q (q (q (w 0x76414f88c70676 0xcec3ce837d00e2 0x1c40ec829f06fa 0x189c2558770803f) (w 0x166c5d885670fda 0x26841be801f15e2 0x1c40ec86390cc6 0x26631c8ab8803f)) (q (w 0x1fcc393839d1619 0x180c71f84eb0f92 0xe745888a86840b 0x81444687d90ff2) (w 0x157c07d81b5035a 0x140c4c284271762 0x26841a486390cc6 0xc744ed83c0840b))) (q (q (w 0x8144638bab1686 0x124c4d0863906fa 0x167c4764205897e 0x2643f6820515e2) (w 0x18e433189a1003e 0x260400fc07103b2 0x25c41f68b408133 0x7662e4838f152e)) (q (w 0xe3c0ec88c7152d 0xb45d141d98b92 0x1594206818909ae 0xa40ec8d18840b) (w 0x1c400f80990792 0x1d64305840683b3 0xeec68c82678b92 0xa40ec85390a6e))))) (q (q (q (q (w 0x1c400f80990792 0x7665fd8a3c8133 0x15f420384bf099d 0x2fb42b384610b36) (w 0xdb46308d5f14a2 0x26843318a590a66 0xdf400f80990c72 0x353c445401f80e2)) (q (w 0x231c68a8aaa80e3 0xa7e49d88968133 0xcee46c85e31165 0x1d3a19fcb5b07c9) (w 0x14fc71883cf194e 0x1f221b6c01f17e6 0x393c6b787a9039a 0x118e68088c0887f))) (q (q (w 0x39644768aab1615 0x2272299cbf306da 0x1d3a392c7e70376 0x17043f582af1a1a) (w 0x150c23087751686 0x2fcc1b68e591612 0x24e4525453f8a7e 0x2d0c2a184610a7e)) (q (w 0xdb472c87751612 0x38c21b6cbf30a66 0x3712299c01f079e 0x14cc729453f897e) (w 0x1d3e00f8e308a67 0x1d6617182e917a9 0x162a2cec2330b39 0x37823b8c4110476)))) (q (q (q (w 0x14bc5268b691bde 0x1e2452e8de08f13 0x386c00f853306da 0x9c23c4c01f10ea) (w 0x1e22138c46108aa 0x8146154939879e 0x14cc1e68b691277 0xdb61b689390f12)) (q (w 0x30aa49cc1c50dcd 0x2c2429d878904e2 0x14cc1b6824114ba 0x8b407d897c84e3) (w 0x1594206818909ae 0x258c03f878e86db 0xe5c15d82dd01f6 0x29341338b411be2))) (q (q (w 0x38741eb87f110ea 0x1fc40a281bb06da 0x22141a9887707ae 0x1f4442b887516aa) (w 0x1acc352426790e2 0x5144f48299017a 0x1fc45f68ca11c6e 0xfbc1bc81210406)) (q (w 0x6d470387b1035a 0x109c3f6855f0956 0x198c1a48bb10856 0x18e442289a10b4a) (w 0x215c43b887104ce 0x1f444c2852d0a62 0x9c443a8e0f0a6a 0x17c443a40bd803e)))))) (q (q (q (q (q (w 0xa66014801f04cf 0x386a05ec0bd0792 0x7c13888750132 0x264584853c8133) (w 0x2f413888c71a2a 0x135470d40998e9e 0x9c400f8af110ea 0x2f45d38270817b)) (q (w 0x64204cc74f0132 0xf245aa40bd8256 0x37821f7c87506db 0x7c3a780990d26) (w 0xf3c729401f84e2 0x17a447c4099803e 0x121c0f5855e884f 0xf3c1028406890f))) (q (q (w 0x159468a87230a62 0x1e12102c01f04e2 0x21a2299c7c903a2 0xf3c61545a58bc6) (w 0x81604c8205003e 0x24ea038c0711165 0x7c5788099079e 0x201200fc271040a)) (q (w 0x1fba04cc8dd0392 0x2742102c8610392 0x17240ec427185ce 0x1a966308d7e83b3) (w 0x1d3e44589cb0fed 0xf3400f83d30531 0x1e0c299401f803e 0x6d42af848b0533)))) (q (q (q (w 0x1dd45848c308a67 0x28ac45f4783803e 0x109e21388be8f13 0x1dbe6288a090edd) (w 0x2b7a49dcb3916d1 0x24aa4a9c3831412 0x1542234c46d08d2 0x1af439681a708d6)) (q (w 0x11a4276872712f2 0x1e0e518878288d3 0x1dfa495c5a116a5 0xb6c0144337866e) (w 0x176617085d892f7 0x18e4331859f1309 0x11fc3008ae89357 0x1ad44d784ea8c03))) (q (q (w 0x69448c866093a3 0x277615c80288cc3 0x64a513c4bf1b65 0xf3c0144a2b80ce) (w 0x202640484ee9493 0xde249dc5211275 0xf2444c43798642 0x29461e588989497)) (q (w 0x29764a089110679 0x2e92161c2c31b6d 0x134a54bc14319fe 0x289e08a855b144e) (w 0x167c36a4aff83fa 0xc1236ac6690cce 0xc163338347079a 0xd1e203864917a5))))) (q (q (q (q (w 0x2c2623985070aa1 0x1e82585c143034d 0x3543824b0d85ba 0x32438240d58966) (w 0xa5c0cb44b38976 0x16641b280e48977 0x191456340e5846a 0xe341498a78846b)) (q (w 0xd962e68c188527 0x3240d2470585c6 0x22f2064c0fd024a 0xf5c07ec8510be2) (w 0x2d0e0e48803163b 0x23f25a5ca290175 0x3d45a54b538bca 0x28a46eb4b4b8252))) (q (q (w 0x29425c2c53715e2 0x288c5e94a519686 0x6161db83b3030a 0x2e46bc82e517a5) (w 0x288e094812b01e6 0x2e9e44c82eb16a5 0x2e401c813118b1 0x15c5258851174e)) (q (w 0x1e843e1889900ce 0x2e9e1b58bd29497 0xb7c5d5c2e5027e 0x22f25eeca230172) (w 0x1ac5d54c078bc6 0x2e9a5d5c7e30302 0x2eac1f88ba786e2 0x840c28bdd00d6)))) (q (q (q (w 0x37c525871b004e 0x1f8c3d087c31132 0x616085871a8043 0x292e3f180670226) (w 0xecc5e982e51a59 0x292c5118191076e 0x34644284a238fc6 0x3d438d8a29011e)) (q (w 0x9c061813f01b2 0x292c02781849497 0xfc41d98bd30072 0x2d320c2cba7004e) (w 0x2941728bd301e6 0x2f46bc4185830a 0x288c0c2806b076e 0x1f0c3d087e30042))) (q (q (w 0x200c0e181c7037a 0x2d0c44c81b514a2 0x2f64a684068043 0x131c09980c308b6) (w 0xedc6bc81970322 0x4f20c2c2df00d6 0x2e9c0798bd30072 0xe46bd4a23830a)) (q (w 0x2e9c51181350322 0x36ec5e94a23830a 0x292e5d380f30316 0xe40578d9d17a5) (w 0x2e9c5118a4b026a 0x6f43d087e3030a 0x6d41e58803038e 0x2be0108b431132)))))))) (q (q (q (q (q (q (q (w 0x2e402b8e370e35 0x134a0c2c13301de 0x35e40c2819b09e6 0x61616f806b076e) (w 0xecc0c1816317a5 0x3cc09c4163974e 0xfc41728bd30e37 0x1f8c0c28ba702c6)) (q (w 0x6d40e381bd0f42 0x2bc0108b431132 0x2be1e588028043 0x865a188990042) (w 0x843e181c3015d 0x6aa010cb431132 0x6e405741638282 0x8470588da815f))) (q (q (w 0x2da405787e2830b 0x61424587a10ab6 0x8446d81b512e2 0x61629a855a815f) (w 0xf24428c5e510a1 0x23f2057c0af11fa 0x1f8c5b48971180e 0x8446d81b503a2)) (q (w 0x288e3d080af1132 0x6ec40183d710a1 0x8446d8ccf0fc6 0x214651180af1132) (w 0x214447e848b1c15 0x2146511802111b6 0x2144511c1b50ab5 0x2da2428c02111b6)))) (q (q (q (w 0x200c01088db090e 0x1f8c0eb87a10382 0x226442887c3039a 0x33945a94a4b815e) (w 0x236c0e088031496 0x1f0c0eb87a10042 0x363c057889910a2 0x21443e181c11006)) (q (w 0x64a010c0af1132 0x205a057c06702b6 0x1a0208dc11b022e 0x191c3338851863a) (w 0x1c8639084ee9497 0x31ea528c4550881 0xbdc44049919322 0xa1413f83849687))) (q (q (w 0x28065ad8a00969b 0x119a5a9c53110a5 0x269a029c05300c2 0x7dc2ad446785ee) (w 0x36dc42c49a78a6a 0x7ac243867896b7 0x14d40f1855a83d7 0x2b1c3f68662974f)) (q (w 0x19e64b886789757 0xe325e9c00b0881 0x15542c74bdd949a 0x133a2c7c51f130a) (w 0x175c5dc4c318982 0x32862e48cee990b 0xdda28ec5d70a39 0x3fc2b543778b42))))) (q (q (q (q (w 0x3fe2d089b10eba 0x1c860aa87211281 0x15425eec23517b9 0x277c37f87330eee) (w 0x22cc72382d31086 0x2f7460c84710f2a 0x175c1498c2f1a0a 0x3fc11a888b1906)) (q (w 0x34a41a48ac70c8e 0x277e4c986808eef 0xc8c11184a50995 0x21e43e587da894b) (w 0x198443b4c2f911e 0x301433546619b16 0x179c46b4c058b42 0x32ae2e48bfa91af))) (q (q (w 0x33962dd845315d1 0x198c33e859f1325 0x34345fe884299df 0x33bc00f4d0191d6) (w 0x17242b486391596 0x19aa677c77711d6 0x320c6508ced0b3e 0x16ec50a8c0514a2)) (q (w 0xb5c5f4466b8b92 0x19ac3238c830b42 0x33bc6808a1304e6 0x1ddc4758d0d1086) (w 0x4040e0898a8cd7 0x5f60e0817c8eef 0x23b2421cd471115 0x1f5a4c5c8f30aca)))) (q (q (q (w 0x5144f44c058376 0x24c01a80c093d3 0x34065b4855a99df 0x14242a74d0392e2) (w 0x34b601381369a2b 0x64a6a7c5990c1d 0x15f43314d6f81de 0x198c1bc86689af7)) (q (w 0x11f623e855086f3 0x35fe67c8e051309 0x2614296859717cd 0x2ca61268b289b0b) (w 0x2492681c1f31a05 0x183430382bb0b1a 0x172407f8c6e924b 0x362e2b58569044e))) (q (q (w 0xe4e310839309f9 0x16be33a85af09d9 0x249c2b28421182d 0x305e518855a8c43) (w 0x28c24d2c62f1349 0x309c27e4d9d890a 0x1e0c2ab4c2789f2 0x36ee0dd87ca9b67)) (q (w 0x46608c811f0e55 0x21c208fce4d1119 0x22026e2c88506a6 0x223a6ebc8cb02aa) (w 0x113c3604d659aca 0x26545bd83809bbb 0x175c4e94b7b8dd2 0x20a44f44def844a)))))) (q (q (q (q (q (w 0x27a64bf8dac9053 0xcf264cc2f71932 0x20224c4cc7b1312 0x2132404c91902aa) (w 0xa2c2de484d9452 0x17ac0144df18d06 0xd4c69489029beb 0x381e1f28df78692)) (q (w 0x16845fe8bbd068d 0x34a433486670ad2 0xd241a9890315ba 0x36ba1a3c3d310d6) (w 0x23bc707c4d3093a 0x33040d485ed01f6 0x297437b88cd0d66 0x844828347067a))) (q (q (w 0xadc03b8b1d1006 0x240c4918a149c23 0x3064220852307c2 0x16c20383971bee) (w 0x16342298cab0ad2 0x2fa46718a130b82 0xadc70885c91682 0x21ac45e80210566)) (q (w 0x1b9c58642b387a6 0x2e3c2c6814117d2 0x285431684c10cb6 0x2c7440180211326) (w 0x1bec48f86f70d66 0xadc40488cc856f 0x846fb82351206 0xf4c4358b1d1006)))) (q (q (q (w 0x17042178a130ad2 0x1bdc4bc86b30b92 0x11541c68b24856f 0x170415b840708a6) (w 0xade50985690b92 0x16445a0859716e1 0xaec70345238b92 0x28422c8c02117d2)) (q (w 0x165415c89030576 0x148c15b85910afe 0x21ac0108a130ad2 0x328467242b787a6) (w 0x2d042e48c190ad2 0x264c50a452399c6 0x196c0aa862d119a 0x1bec497891f070a))) (q (q (w 0x240c1a983e10dee 0x163465583970a46 0xabc5a08be919c6 0x200c01082b704ca) (w 0xf4c43588bd163a 0x2ecc27e42b78566 0x2c42c8caa90a47 0x5540a188cd0fc6)) (q (w 0x200c49783850282 0x37723f1c265163a 0x18b433886730506 0xd2c1a989030cce) (w 0x259c19e83490496 0x8441786f70ee6 0x9cc3f14809873e 0x134c66089ec8fc7))))) (q (q (q (q (w 0x250407d88cd105f 0x200c010807f14fe 0x2a3446d4903963a 0x170c67c88cd085e) (w 0x134c2c184bf093a 0x3ec08087c309ae 0x213415c822d0666 0xd1c48187a105ba)) (q (w 0x21ac58e88030fc6 0x24141cf82b307a6 0x25e40b986b3056e 0xace45e85ed11de) (w 0x2534011c40d0045 0x263c3d08a7f01f6 0x1acc2f688ef0566 0x21ac15b89051012))) (q (q (w 0x2c74401802107a6 0x2d542d688bd11fa 0x220c60388f7117a 0xace0fc81848043) (w 0x8444c836d1179 0xade67f83e28043 0x2c1a1a3c04f00e9 0x37c36447a188a6)) (q (w 0x1f0e0f78c0e8d93 0x25623f1c80b0919 0x13e212dcce304b6 0xd445e44809893a) (w 0x14d40f9855c909b 0x338c5a08caa8abb 0xd440e08b5090d7 0x7ee0fd80c29107)))) (q (q (q (w 0x359244cc7570c31 0x1eec3fd88bd8382 0x130425748cd9b86 0x23be21d85c091b7) (w 0x251247bcc370ff5 0xa4a47ec1b50172 0x18f43324903998a 0x27a4543435f86be)) (q (w 0x248e29388528ccb 0x277e201864513bd 0x27a6201849d171d 0x1e72546c5a10c1d) (w 0x6e43c84b079ba2 0x2c3614c87d30fe6 0x22f2335c2370cd5 0x9b45e548bd8246))) (q (q (w 0x39617480e4963b 0x2132057c1e1015d 0x6746b0484d8382 0x2aae2008aaa96e3) (w 0x2a5a505c20b1415 0x15bc5944a978376 0x2ece2ea86829653 0x352192c3250949)) (q (w 0x100c3f140d587ee 0x1f8e0f78b4a894b 0x12925a5c1ef1709 0xb0415b44a5880a) (w 0xdac004407d80fa 0xeb463042b786e2 0x285c3f74b85875e 0x2f2630f84ce942f))))))) (q (q (q (q (q (q (w 0x1f6a603c1f90ab5 0x32246c44c0f8296 0x331671e88069943 0x145c27f89770fa1) (w 0x18a24bbc4e70a06 0x18ec6734ad795ae 0x35a46d387ba99cf 0x35860a2846899ff)) (q (w 0x21fa6b2c3c91aed 0x2c042348155079e 0x35de2f880290bd2 0x354c28584170fbd) (w 0xa41698d651aee 0x17a458088f30be2 0x20c427544179bca 0x18346ae860689d7))) (q (q (w 0x20c65de85cb19ca 0x5d40b880510335 0x5c614a819480a3 0x1fdc458815510e9) (w 0x32a66548276852b 0x357625583090c55 0x25a6b2c05702e9 0x226a04bc0070016)) (q (w 0x285c40240998132 0x36266e288569aef 0x21a444b835311fd 0x37164188e2e9b4f) (w 0x17545148421091d 0x2b2a6fbc6090c1e 0xcf2703ccd3052e 0x42c6e34e1186a6)))) (q (q (q (w 0x384e0f78a029b8f 0x3aa710c5091181 0xea444340eb8216 0x30ca4e0c9c10fa2) (w 0x35940cc4c338c82 0x1440ca4e35809e 0x388671088b080a3 0x38e645f85ed11e1)) (q (w 0x101c31f83890d01 0x38f62ab84cf0842 0x170a4b9c39f12e5 0x205a2e1c5bb051a) (w 0x24120b4c16b02d2 0xe141c3839f05ee 0xff61fe85c0920b 0x1f6c44781d10f2d))) (q (q (w 0x11dc445494b9296 0x276c5f64477912e 0x1d742e14e3f8ba2 0xb5c5464e418aca) (w 0x18f45618bcc951b 0x37c10b862a8c7b 0x10f426984fd1736 0x2b0e49a84a7005e)) (q (w 0x79601a81e5026d 0x32c2721c63d0b85 0x39162a7855308ea 0xe04026827b1415) (w 0x4746294e4b8706 0x2bc45d98406823b 0x314e1e488cc9767 0x2572726c4810abd))))) (q (q (q (q (w 0xd4019495d889e 0x1f2421f8a6e9c9f 0xd9c5eb4e518fe6 0x26ec1af85951206) (w 0x134c2c0830486bf 0x45608a836909ae 0x25e44ca884b165d 0xb0c37b86f9125e)) (q (w 0x20045628115087e 0x1fe41af8803159a 0xf1c3f983a91462 0x26144038b690f92) (w 0x1ea41ae8e50822b 0xb044ba42c38fe6 0xf4c0da87850052 0xf1c3f98a2715fe))) (q (q (w 0x2002182c8050ff2 0xaec2fe8299197e 0x196c1ef83e10b1a 0x1c0418282c28533) (w 0x1fcc1d48adf0efa 0x201440387c9078e 0x31dc1e98df48587 0x2da408a82c31006)) (q (w 0x4562818a31130a 0x1dba056c0ad137d 0x179401442c385ee 0xd7e1d48c24860b) (w 0x1fc44fd82991849 0x1f2408a87ef0586 0x1c0451887f916d2 0x2b7c3bc891f0efa)))) (q (q (q (w 0x2b3440285031006 0x26144038999015a 0xd9e1e28d768533 0x1fc41b3835f0531) (w 0x266456688050586 0x4543f780ad1006 0x26144038a310ff2 0x2b64de8b690f92)) (q (w 0x23ac717801f0ad1 0x13b208ac51f0a62 0x45447642998e3e 0xd7e2968e4c822b) (w 0x261428f801f0a95 0x219c50888f886cf 0xc7c09b4369912a 0x17a43ef43df827a))) (q (q (w 0x51430187d08a5b 0x3020a2cc8910ee 0x27440d24347868e 0x152e31c8a588a63) (w 0x222a296c52d0fad 0x1e322c0c7d7073a 0x31fa2fec859038a 0x152c35246038bd2)) (q (w 0x1dbe16b81788e3f 0x200e40081bb0fc1 0x2b72425c32110a1 0x17446f848518c26) (w 0x306422e8a7893a3 0x223c54b88789423 0x1a92513c7db0ff6 0x334c4d0854b063a)))))) (q (q (q (q (q (w 0x24de2b289368d4b 0x26861ce8a051b75 0x15942068b930311 0x127c64d8914940b) (w 0x2b7629b8ce094b3 0x199a418caef1061 0x7343ed40e981d2 0x2cbe1e7887095ff)) (q (w 0x197a5c9c6bd1232 0x1cdc3b685530bf6 0xa444d8a011726 0x12c444e4c258bca) (w 0x345432f8c2508e2 0x2e4c39b876d0aa6 0x22f4500889b09c6 0x1ecc42c81010a8e))) (q (q (w 0x6c02381568963 0x694064833318f6 0x1af435586e5129e 0x18bc5e3865d0eda) (w 0x154c2388959113a 0x22f427188151112 0x2cba064c1010a8e 0x2cbe08086e518f6)) (q (w 0x197c2c680c908ed 0x2cbc39b876d0aa6 0x216444d84e30962 0x1ecc2a388bd1402) (w 0x25642fd88968193 0x197c317858d113a 0x11c4271876d13f2 0x17ee20d84b28963)))) (q (q (q (w 0x494199801b0106 0x1b944a781a5024e 0x112c25886bd0d56 0x222444885530a9e) (w 0x151c45e84e3102a 0xaac19940838202 0x1cdc35e86e5129e 0x40406480290106)) (q (w 0x280442c889b0f66 0x3261eb89448107 0x12c60858113102d 0xbb245ecb6f1561) (w 0x28c2597cce304b6 0x381c3524b6f9c0a 0x17245968e2e8d4b 0x2e4e1308d0a965b))) (q (q (w 0x225c3cf81c51001 0x17f62fe87ee978f 0x13e2612ccab12b1 0x129c2478b9708b6) (w 0x4340d94c77992a 0xc8c0cb4c898122 0x3de005806701ee 0xc8e19e89111231)) (q (w 0xf941f082bb1a69 0xa6c23081969223 0x27dc2af4c9b80de 0x1e7458681b5197f) (w 0x305e7028c1699c3 0x3132685c5cd0b81 0x1f5a69ac58704be 0x17fc41e4d778bc6))))) (q (q (q (q (w 0x2340d945f98bf2 0x13345ce45ff82b6 0x2f2459f483d9746 0x21144ec84070842) (w 0x2a1456389b1080e 0x2eda422c5951422 0x199a4eccc6318c2 0x127c31d84d315ae)) (q (w 0x2ccc3344ad7880e 0x121470f45a18b42 0x100c70f4b33949a 0x37c671287749793) (w 0x133a702c1e10bfd 0xedc0074d7b9af6 0x339c2674e1f8766 0x15f45a74ce7880e))) (q (q (w 0x15f46ae4e25899e 0x135a712c4cf1c4a 0x1ec65e4dff9bfe 0x33f203dc1a9034a) (w 0x330a65ec5031636 0x36742af4e5183ee 0xf3c0104e538ab6 0xebc2eb86828043)) (q (w 0x395e0c6813e9cab 0x2cbe597899b18b9 0x2c2a010c02101f9 0x285207ecdad12fe) (w 0x1fc52e444d889a 0x36b60ff855e92ff 0x20fe1e383d3107d 0xf0a72cc1bf14fd)))) (q (q (q (w 0x52c3e94e5d9a0a 0x1edc2f187c09cbf 0x398e1e787b09cc3 0x25ee2f8897b0f65) (w 0xe8c3d983c50f61 0xf4c5004e658752 0x1ef42f687b69ccf 0x308c24f8df09cd3)) (q (w 0x379c3de4e6b8aae 0x1ecc0f687a89bcf 0x1c0435e8a6f14fe 0x242400f41ed836a) (w 0x28c42cb8d2694df 0x133c25f8a6f15ca 0x25d44bd4a6f8aae 0x25ee30789758576))) (q (q (w 0x25d2693c5f10f59 0xf245004975836a 0xa448f865b07a6 0x171433785f10ef2) (w 0x25ec2c689750c1a 0x8456687c50c5e 0x28c43d387b9003e 0x6d4537840d16d2)) (q (w 0x1f1c2ab855f0a06 0x2f3a3bcce690f6e 0x18bc1e487b31cce 0x1f14010850d036a) (w 0x25d63db8d270f8e 0xf3c3d88e6712fd 0x1ecc3d485f10052 0x25d43d38c0703c6))))))))) (q (q (q (q (q (q (q (q (w 0x1e043db81b50aaa 0x15563e387790916 0x20fc08e81d1150d 0xb0c3be87af0d7a) (w 0xa473180fb18a2 0x12fc3d384d30be2 0x1f142aa855b0a5e 0x122c3c08a4d0f6e)) (q (w 0x4763e380210ef2 0x14340f68e651aa9 0x329452487b083db 0x78c3d987a912fe) (w 0x1edc0f687a7180e 0x1f1c3bc848b0f02 0x134c07d855b036a 0x2b344b783490c5a))) (q (q (w 0x39a408e8d29158e 0x380c36487aa823b 0x28c424e84d3005e 0x1214526811d0f72) (w 0x2fd208ec77908fe 0x298441a8a471aba 0x134c51685651436 0x1de4526811d093e)) (q (w 0x147c00f411d9cd2 0x3841a0830a83db 0x127c5bc84d31c7a 0x155c611847f1b9a) (w 0xd0608e81ed83da 0x2c6c50a81ad0ca1 0x31f20d6c5e90f7e 0x1efc58d88550ede)))) (q (q (q (w 0x80c2f885e90052 0x26146118235035a 0x47433c84e71672 0x27c73487b70682) (w 0xbc06f87aa835b 0x12744f48e0309a6 0x147c2ab8c2308fe 0xfa445e4555823a)) (q (w 0x19e42f487bf0b92 0x261461182350f6e 0xd0473485551672 0x1e043dc81ad023a) (w 0x2ce44c285570916 0xd042aa8e69023a 0x6b62f187b6823b 0xcf208ec11d1cc1))) (q (q (w 0xe121a0c39f16ba 0x38a400f45559416 0x1eb42f887b68ef3 0x2f7c01047a787ae) (w 0x141428389968f57 0x3de07b80ae8f5b 0x359a45ecbbb0041 0x823d3c7bb0f4e)) (q (w 0x31ac0104975973e 0x1eee08e87ba92f7 0x25fe3c6807f10b9 0x291e3d1807f117d) (w 0x29863fb8a831165 0x13f2537c1010239 0x18ac0104a838a3e 0x18345488bfa8c57))))) (q (q (q (q (w 0x2d7664a8020950f 0x825cfca4d0c19 0xf2c3f74bbb9c4e 0xe3e1c78020979f) (w 0x2f7e1e28565189d 0x15a45fac3c5189d 0x825fdc2291992 0x1c0c57d495f92be)) (q (w 0x3a40104703836a 0x2cc6598802081d3 0x6d460b801f19f1 0x305e3ce843f161a) (w 0x29e442c82c31135 0x27242f882dd107e 0x35fc44e888b1226 0x6d4729888d0916))) (q (q (w 0x1f4c3ce843f161a 0x305e60b8021133e 0x1ab614986ad13b1 0x16ba602cc051115) (w 0x21d22d7c9af132a 0x17c446088b116ce 0x2a36546802896cf 0x21c2635c7a70f65)) (q (w 0x32643eb4c17982e 0x23043db885d10ea 0x117c1b94c958fee 0xc7e18f831d0336) (w 0x1e063c281c10f01 0x1e040eb81c50f51 0x5541cf83828f03 0xc043218a688f0b)))) (q (q (q (w 0xbdc1a58e4a8c87 0x1b8453f4c998496 0x26b401046e188f2 0x349e2b2863c935b) (w 0x8217fc2ff1009 0xc0c01044a7894e 0x190632080208607 0x82313c6270041)) (q (w 0x18a401046258c4a 0x15962b280208c53 0x15aa326c6130c99 0x187c010456b8c26) (w 0x12be30984ae8c3f 0x8231cc6390041 0x127c010463f8c7e 0x128e2518020893f))) (q (q (w 0xc3a255c4ab0041 0x18ec010430f8c26 0xc2618480208c77 0x15a2118c6130461) (w 0x184c52245698c26 0x295652a8020948b 0x82565cacb0041 0x2c0c0104aed95da)) (q (w 0xc0618080209607 0x2b92592c6131649 0x2a140104ae58c26 0x1c8e3918020950b) (w 0x8226ac4d50041 0x26c0104927924e 0x1c2638480208137 0x8241ac8350041)))))) (q (q (q (q (q (w 0x2b9c0104915922a 0x2b363098acc95cf 0x2ce238ac7150041 0x24240104b398c26) (w 0x2c863098b209213 0x82096c6130259 0x184c5584b2b9656 0x214e30988529563)) (q (w 0x82499c9330041 0x2e8401044ad895a 0x2f365e680209743 0x820f3c61303cd) (w 0x184c5624947928e 0x193e309864e958b 0x82279c61309e5 0x30240104ab99572))) (q (q (w 0x195632a80209813 0x82633cc670041 0x184c62e4bc19782 0x1ce6309873898bb) (w 0x825f6cbed0041 0x184c6374a1b9436 0x2e765ce802098df 0x8264bcc970041)) (q (w 0x324c01045418a82 0x334e66980209927 0x8257ecafd0041 0x2d7c01046938d26) (w 0x26ee4dd802096bf 0x82328c6130ca1 0x184c6ba4a6994d2 0xc1e18380209aab)))) (q (q (q (w 0x248a538c61314e1 0x376c01049238c26 0x7e00f80209acf 0x825a7cb4f0041) (w 0x24d40104d759c1a 0x2ea65d48020926b 0x1e22311c6230041 0x184c4b747898c26)) (q (w 0x2d4e3098b5292df 0x824d8c9b10041 0x332401049ab9356 0x163e309858e9993) (w 0x82329c6130ca5 0x2f8401046218c42 0xe4e1c9802097c3 0x826c5c6131b15))) (q (q (w 0x184c46d49039206 0x3736703802091b7 0x826edce3f0041 0x2b0c010471f8e3e) (w 0x381e72080209587 0x82619cc330041 0x184c482463d8c7a 0x152e2a58020920b)) (q (w 0x826aecd5d0041 0x2b740104e0d9c86 0x2816502802095bb 0x8249bc9370041) (w 0x184c5974ce799ce 0x20f641e8020965f 0x82599cb330041 0x296401046a58d4a))))) (q (q (q (q (w 0x37e66fc802094b3 0x8263bcc770041 0x2f240104845908a 0x389671280209793) (w 0x82309c6131275 0x14fc010493b9cd6 0x7b60f680208a7f 0x823bcc7790041)) (q (w 0x2f7c0104ad795ae 0x1ab6356802097bf 0x826a1cd430041 0x190c010498b9316) (w 0x8669380208c87 0x33e268dcd1b0f21 0xa7c4404b6f96de 0x12bc3798c629a4f))) (q (q (w 0x385e1a98e168de7 0x14341d185b30709 0xb4400643a38296 0x5cc63d42d185aa) (w 0x175432542d58dee 0x65a2d9c6830d02 0x29ba2eac0db02ea 0x76c3d3464b83fe)) (q (w 0x389e1e588588f4f 0x6f45e74e298fde 0x38fe6bf878c9c7b 0x18bc56f895d0ce1) (w 0x3906621885892bb 0x129c2298ac30885 0x8147204e43926a 0x1f3c0e788609c83)))) (q (q (q (w 0x38a2725caf1130a 0x1fba731c1c303b6 0x72c0db878d090e 0x398c43085350f9e) (w 0x2182725c7af1c96 0x7540e88e3f9c7e 0x6f40dc8e3e9ccb 0x2f3e7328859179e)) (q (w 0x7747144e3f9c96 0x1f3c29a8861038e 0x38ac4074e299c7e 0xec0888e130bfe) (w 0x2ec033810e8bff 0x17fc5784e138366 0x14d4714878d1c82 0x6d47258e3f0f9e))) (q (q (w 0x38a66bf8e408bff 0x2445ac8d6f101d 0x13a4053c0a7011a 0x2e1c177813c9c7f) (w 0x38fc0ad810f07ae 0xbbe1e580f51452 0x43c5b682570269 0x66c05783bd077e)) (q (w 0x2be05380b905de 0x2d6409ac18103c9 0x2bc033810f0366 0x43c0f240a7814e) (w 0x384c0338b590302 0x4da053c0a70176 0x244087880f01de 0x2db2053c0a7011a))))))) (q (q (q (q (q (q (w 0xe45ac8d391a7e 0x6d471480a7006a 0x2f3c3e740a78bfe 0x7ac43040a7814e) (w 0x1f3c0db81cf0fde 0x2182057c0a70f5e 0xf2c42c81db134e 0x6de05780a70f5e)) (q (w 0x1fbc0e1818510c1 0x29c3d780af036e 0x6d462040a7836a 0x2be053878d0bfe) (w 0x2e9c43041858796 0x2bc0c2885903ba 0x2182057c0a70f1a 0x74c3d787ef03d2))) (q (q (w 0x2bc3e781cb0372 0x29e2ff80a70f1a 0x363a057ce3d10c1 0x2bc3e741858bca) (w 0x6de2d2885c815f 0x73e0da855f0916 0x1f3c05781b90f1a 0x2faa057c3cb0fde)) (q (w 0x1ebc5b78cf91c5a 0x29c0dd87ef039a 0x21840e8878d036a 0x1f3c057885903aa) (w 0x6ee72b8558815f 0x21620e9c1b5027d 0x60460d8e13040a 0x3040dd81d301e6)))) (q (q (q (w 0x6ee05781b50176 0x203c42c8c890409 0x62c0c080ef07e2 0x4fc0578067036a) (w 0x120205ac0b5036a 0x2bc0da80b51a92 0x62e0da84e8816b 0x62c0ad810f0279)) (q (w 0x3cc60d8859040a 0x2d405c8ccf03a6 0x2d605781b50376 0x62e0468091101d) (w 0x3d40ddca29036d 0x9c40741e5815e 0x4fa177c05701be 0x8120f2c1b503ca))) (q (q (w 0x306c42c85ff9986 0x9c40780670186 0x62c07981e5036a 0x2d405781d301de) (w 0x203a05ac1b5027a 0x4dc07781811912 0x2bc03381b5021e 0x3d40c68bbe83a7)) (q (w 0x44c085880e83cb 0x2bc0f2813700ce 0x21640e98205036a 0x2d4057806b06c2) (w 0x79614783c283a7 0x2e41e881b11b9e 0x814087808d02b6 0x29c0da83db039e))))) (q (q (q (q (w 0x2d409581d3015e 0x2e41778190814f 0xdac1b88c1b1706 0x6c609580af036a) (w 0x2162177cb7510b9 0x74c05a81b1014e 0x74c0dd80ba814f 0x6d4053813701ea)) (q (w 0x62c2ff41b1815e 0x29c09b80ef0362 0x2e20c5c0af036a 0x62c42c8c1b1c6e) (w 0x6d405381d307be 0x15c64d80bc8363 0x2e40d8880f00b2 0xd8460d8b830186))) (q (q (w 0x3bc0c5885906e2 0x29c09b83df01ea 0x2bc0da80b503a6 0x203c02c8c9a814f) (w 0x64407a80ef080e 0x2dda05ac0af036a 0x2e0c42c82050c1a 0x2d605780b5052e)) (q (w 0xbba0c5c5f110b9 0xecc42c8205012a 0x2d45b680f31b9e 0x37b44074095815e) (w 0xd401d809500ae 0x28c05480ab0072 0x2560578ccf014e 0x13a2055c31d06f5)))) (q (q (q (w 0x2e0c42c820516b2 0xe401a80af036a 0x2d60e78095014e 0x6cc0948cb9021d) (w 0xd405781b516b2 0x390405a8095014e 0x25345b44095839e 0x2184088855b0abe)) (q (w 0x6d41e5885903ba 0x29e04a878d015e 0x2540538c430bf9 0x1fbc0eb8e26812b) (w 0x2543d7878d037e 0x398c43040a7839e 0x25604a87af014e 0x25442c8a010679))) (q (q (w 0x1484096801e814f 0x157c057c55b16d2 0x1e32087c1e3016b 0x178443441b19ca2) (w 0x2dcc43241bb90ca 0xd2419e886e839f 0x74e04a8d29046a 0x21bc0ebc39710d5)) (q (w 0x280405382bb07c2 0x216404a81d3067e 0x3ec550885e83a7 0x1bdc3598a7f1282) (w 0x301c611885703a6 0x73c04a8613079e 0x17c441d85e910ce 0x1fbc728897f0f1a)))))) (q (q (q (q (q (w 0x178c4348d03021e 0x265433841d390ba 0x7a14bc6f9040b 0x2a1449d42ef8a42) (w 0x6dc0e982ef1846 0x2504728897e86c3 0x215c08787ef012a 0x50437381b086f7)) (q (w 0x1fbc04a84a709fa 0x217c0e98521021e 0x156a0d8c85d06f6 0x1bdc05381f305de) (w 0xd840e981b10d66 0xbbc60340a790ae 0x21a2053c0a703a6 0xe5c15d82cd10d6))) (q (q (w 0x219c37b83e1067e 0x217c4a085e90d66 0x25450085571c86 0x25fc3c6885d10ae) (w 0x216408787ef1ca2 0x21bc0e985350566 0x156a087c361014e 0x14d408781b183e6)) (q (w 0x2592053c0a710de 0xf3c5ba410f879e 0x14b2053c0a710ba 0x181a159cb010a16) (w 0x264c2eb8c9316ba 0xd861478dee867f 0x28a45268b971269 0x1a0c1478a911336)))) (q (q (q (w 0xcfe2eb8ae7067e 0xa41bdc5f10cd5 0x175c4c98a9105a6 0x15a450988ea8787) (w 0x175c3418d050516 0x31721e1c3c3067e 0x13a619f83c306c2 0x29ac59284c10885)) (q (w 0x175c54889231326 0xcfc1e18c5d051e 0x113461884068a5b 0x182429685bd0afa) (w 0xa3c14584e91522 0xcfc1e1892318ba 0xebc637433f8bae 0x2d5403843c38452))) (q (q (w 0xefc3ce807187ae 0x13a60da86790772 0x2a1a296c1b50cf1 0x1a0a2dec5d705c2) (w 0x175c62e85fd803e 0x23aa2ffc33f09d2 0x252c171886b1832 0x175c2ff823709d2)) (q (w 0x2fb409686108f5f 0xb4c5aa46118b3e 0x1474578866b0c22 0xcfc3d784e90bae) (w 0x3232274c52d0bfe 0x14b61128c1905a6 0x184628e8c8515e1 0x2fb42b48b2d11d5))))) (q (q (q (q (w 0x312a3d7c3bf0bae 0x1d7c674823f000a 0x14b457882d30ad6 0xcac30887af1832) (w 0x175c5f6833f044a 0x3172308c51d077e 0x17f2308c611077e 0xa23d7c3bf0bae)) (q (w 0xcfc3d7483b85a6 0xee42de46118c22 0x1f2c1ce8cd48773 0x1f7c44a887f0296) (w 0xb4c6fa45bd9192 0x2f8c6438a488f5f 0xf3c6b148c990fa 0x23242f7802917fa))) (q (q (w 0x19ac5ca48c98ad2 0x175c2f685ef0052 0x23c42f4866a934f 0xd2c1a78353096a) (w 0x24bc3ab86f70f96 0x23841ce8a210dd6 0x367c3ee88931046 0x13a413c866d134e)) (q (w 0xbdc19f83b90c22 0x397c44642799192 0x1a0c24288c6869f 0xe34682856b184a) (w 0x12162eb852d0b2a 0x140c6c2855110f1 0x1ccc32d862d0cfa 0xf8437d86ff123e)))) (q (q (q (w 0x16344428d8910e2 0x303c46144b58c12 0x24bc3998a210aa2 0x335a296c6f70dfe) (w 0x22343e985510296 0x14b629683e1185e 0x33ec1a9814b119d 0x1cdc34c8a21069e)) (q (w 0xcac29686bb0aa2 0x11c425a85031b0a 0x31741cb828f1336 0xcfc30884850786) (w 0x175c27483b904f2 0x2bac32d414b8656 0x210c45f888b069f 0x291c68d865a8a5b))) (q (q (w 0x1a5c48f8c8b0dce 0x36e451086ef0dd6 0x17c401483d70f9a 0x18242c68b3d0a5a) (w 0xa3c4cd8471096a 0x12141e18c5d072e 0xee413c833f0c22 0x18b419585d709d2)) (q (w 0x2262449c14b14d6 0x288471786eb0ac2 0xf5c3e68db9082e 0x12d417b85f10052) (w 0xe5c147899b08e2 0x13a41dc83c318ba 0x9e424288530bae 0x18b4195833f0c22)))))))) (q (q (q (q (q (q (q (w 0x14b4449814b14d6 0x16340a58a6b0c5a 0x31741cb828f0c12 0x175c1958279090a) (w 0xee430884e9067e 0x9e61a9834e8297 0x38ca1a7c5ed0cd5 0xee4274842704f2)) (q (w 0xa2c4d686090b1a 0x52c2eb8def150e 0x175c4cd8bec8787 0x376c5e9830a890b) (w 0x3a429e85670a7e 0x373431c848508b6 0x8a419583c31832 0x52c308833f0bae))) (q (q (w 0x52c00f40e986fa 0xa3c341837d867e 0x9e2074c5d701d2 0x1a0c442828f15e6) (w 0xf0e27485d71caa 0x21fc13c87af15e5 0x9e447c4485910a 0xf3c303858d1bea)) (q (w 0x19fc262853d08b6 0xcfc2eb8485075e 0x3a41e1861109d2 0x30a45348360890b) (w 0x2fc429e863f097e 0x184419f83c3090a 0x17f21b0c0e90296 0x175c1b08871075e)))) (q (q (q (w 0x3a40a583b9067e 0xebc1a7887c86c3 0x3a41b08bed1a0a 0x7a074c14b0bae) (w 0x175c33e834f867e 0x3a60a580e90c5a 0xdf4341828f173d 0x52c07485d715da)) (q (w 0xe5c1a7868281d3 0x3a60a585d701d2 0x52e1988209065d 0x280a104c5e710c9) (w 0x6d4578828f8076 0x30a197c8cd128a 0x3021a7c2e300d6 0x28a455e842b013a))) (q (q (w 0x1c17583c91766 0x3a1b0c3bb0016 0xdf609c836b06e2 0x1cc077819101be) (w 0xeec2ff836115f6 0x14dc29c832f046e 0x7ea06fc00b036a 0xbac51484070076)) (q (w 0x42c078837c83f7 0x2c03a80f183f6 0xd8617589b2865f 0x2e341b0832f19fd) (w 0x1e7411b85ff036a 0x3c46b4432f81be 0xd8403a832f0ff6 0x1e745c682370bfe))))) (q (q (q (q (w 0x37e0da800b01be 0xadc078c035027d 0xdac1b8800c865f 0x4fc1da8dca86fb) (w 0xcbc37a837d07e2 0xec1a3432f898e 0xcbc514840703f6 0xbac06f87fb1ad2)) (q (w 0x17fc0da8b8d06c2 0x4fa197c79d046e 0xed4304800d04c2 0xdf41f8867b1372) (w 0x20840de8734868f 0x35140138bee875f 0x1d41d7803503f6 0x17fc1978cff068e))) (q (q (w 0x2e3411b82eb06c2 0x1d606f81b50f3a 0xadc0fdc5eb0e81 0xf2443583f10052) (w 0x71c008432f85d6 0xb9c1f840119042 0x3cc00882b70012 0x5d419780730322)) (q (w 0x14e429580df036a 0x17fc03a83c50776 0x10945724011846e 0x1ce079813f003e) (w 0xd1c20382e7001a 0x37c0da801106fa 0x1d429c852b0a6e 0x189a008c2370bfe)))) (q (q (q (w 0x19dc2b3842315ca 0x28a45438cf3157a 0xcdc29c8537080e 0xbac435870301be) (w 0xeec57d83c50a56 0x46008817580ea 0x19c6ea80270f85 0x6d45c480c1031a)) (q (w 0x233401d807501be 0x34446764027928a 0xa45ec80f3027e 0x72401382dd05d2) (w 0x2514466803b069e 0x2082013c1b500ea 0x63403381370226 0x44c0af8d64865f))) (q (q (w 0xef407983df0322 0x2e245a582e906c6 0xec1a7852b065e 0x28a401381b5119a) (w 0x14e406f8407128a 0x4600880750a6e 0x19c5fb8d2d0139 0x9e06180c1031a)) (q (w 0xa461d8d1319d9 0xec01382dd181a 0x6d44a288cd1452 0x14e4008840701be) (w 0x1ca013c0750a6e 0x1ce2038ac106d6 0xd1c1f882b70de9 0xeec0ba85ff00e6)))))) (q (q (q (q (q (w 0x6d40088027046e 0x14e4295853701be 0x94411f401180ea 0x1ff42068ae4804f) (w 0x26ec40084070bc2 0x14e429585370022 0x9e1e3802680e7 0x236403ac3c90609)) (q (w 0x67429a8011119a 0x2a2c1af8cfe81bf 0x37a0afc19d036a 0x1f0206fc15f0386) (w 0xa400880df0bca 0x57c29a88cd0792 0x31b44664011833a 0xf2c03940df8a6a))) (q (q (w 0x270a039c5350022 0x101c45983d7025a 0x233463580df03b6 0x14dc295853900e6) (w 0x76c57f40738a6a 0x37c624888e81bf 0x121c3c840df98d6 0x1f4c3d989850396)) (q (w 0x57e03980df087e 0x37c0af81eb1c11 0xf2c0afc073087e 0x2b467b8a8a82eb) (w 0x1cc00881b502ea 0x7ae6b487fa82eb 0x4403981750796 0xf2c5c6401182be)))) (q (q (q (w 0x6d41b340739296 0x35fc008407380e6 0x2a0c583407380e6 0x25d4070854082bf) (w 0x82443341759742 0x25d41c98bc08413 0x2b8c104425182ea 0x28e46338ba9101e)) (q (w 0x5d44ba8309094e 0x5b46338946860b 0x20d4182416d82ea 0x21920b6c25102da) (w 0x5b42b282518bda 0x17a4433416d90ba 0xcf20b6c85d02da 0xb7450843058692))) (q (q (w 0x21d46948e1a8613 0xbdc1a48d891bc2 0x205a197c3350666 0xc844ec43379be6) (w 0xb5c1698d29158e 0xd3e67e88dc868f 0x23cc16b86031905 0xd861a983e086bf)) (q (w 0xd9e4e08a331139 0x32421c9c7730681 0x58c0d743af8bde 0x20820b1c07701f6) (w 0x235c46a41af9baa 0x15402f8192876b 0xee60f78a2a80ab 0x21c21e1c1c9112d))))) (q (q (q (q (w 0x1fca1b3c3671382 0x1543ce40838106 0x34645314055836a 0x121668c80288847) (w 0xc3c295864d0651 0x12bc00f43299212 0x127c01e8406890f 0x18841218df104c6)) (q (w 0xf401c848e896b 0x101c6008b38807b 0x98c07a818f0486 0x172c25a803d027e) (w 0xf1c53b8d510c1e 0xeec1e48d03000a 0x7c41b882e707e2 0xf42cc8d0c807b))) (q (q (w 0xf1c11383c50616 0x30ea01ec3c90052 0x30ea0c7c0051726 0x121a121c005007e) (w 0x4fc21284cf0652 0x90c200840306e6 0x34079818f0cd2 0x31641e282eb05c2)) (q (w 0x4fe57a81f1078e 0x17c02e8d0b194d 0x4ac1be80690322 0xa401e8af5027e) (w 0x4840f884230792 0x206a01ec3c7000a 0xf2401e811316aa 0x274c2e585a880bb)))) (q (q (q (w 0xb6c5fd827080bf 0x11543f58aab0b82 0x15a45fa40698b96 0x4fe1148cc90792) (w 0x1bc1f88375161d 0x4fc1388c81076e 0x175209fc5cb080a 0xa41d783b30796)) (q (w 0x114c30685d905b6 0x33042e084590876 0x172c202892b027e 0xb6c51a413f80d2) (w 0xecc58d805f032e 0x170422f82270452 0x172c2008a3d08a6 0x2c01e8dfe80bf))) (q (q (w 0xf241e58277000a 0x9c44e98609044a 0x28f422985c100be 0x172c2008069027e) (w 0xb6c5aa405f878a 0x16fc2298c830c1a 0x172c59d8c8118c2 0x88402e841480d3)) (q (w 0xa6c06d8b0f04de 0xedc03787eb0796 0x17c202806905c2 0x120c18f40698b96) (w 0x8a43f5860d07e2 0x8c413b406f8766 0x18140cb89650b82 0xf1c229845f08b6))))))) (q (q (q (q (q (w 0xecc11485cb1676 0x11642ea413f85b6 0x172c13b8cc10b82 0x63c02988ee831f) (w 0xecc11485cb0796 0x8a416d8bdf027e 0xf1402f806900de 0x101457240538b96)) (q (w 0x14c2948bf50afa 0xb6c5ef813f0c0e 0xf14034822900de 0x29ca029c5cb00be) (w 0x17ec093405f88b6 0x227a034c44b024a 0x5840ca406f8bd2 0x7dc2af413f8162))) (q (q (w 0x14842ab418f8916 0x21cc23887211142 0x1ae438983cf08de 0x1e4c03f81bf1cb2) (w 0x340c3da8a6f031e 0x63e1fb83f507e6 0xe74162834b0aa9 0x22245d286db1b76)) (q (w 0x1acc1e486e90dee 0x21cc0a18b0b0d6a 0x229403f81b9079e 0x13f2000c29d0002) (w 0x22840a08a31093a 0x1ed41d4882902fa 0x7f419c88af1112 0x2cf43078ce30402)))) (q (q (q (w 0x122c16e898f0abe 0x63c3ea80010f26 0x63e03788a907ee 0x1274316862f14d1) (w 0x163419c88af04f2 0x183c3068ce3115a 0x80603788a914f2 0x309c07d85030e8d)) (q (w 0x28a424e863709a6 0x5f43da820108e2 0x6741e48889073a 0x21cc0a182dd037a) (w 0x3582100c7d5079e 0x6f410088a10a16 0x43c9818f1146 0x1cba000c06f0faa))) (q (q (w 0xe7c5de850904ca 0x5d444484071142 0x159426a83c91436 0x8061e7887307ee) (w 0x259a121c3c91111 0x22241cf833d1932 0x1d6c38086990792 0xfe410082f70c3a)) (q (w 0xa7419583f7114a 0x63c45183cf10e6 0x3062100c06f1152 0x75a131c5c9068e) (w 0xd4c1f283610576 0x2bc4668827883af 0x21ac5a0858d072e 0x26b2137c5c90c12))))) (q (w 0x278413782af1432 0x98c45681d70dee 0x22bc2e483c91112 0xfe41e788730402) (w 0x403788a907ee 0x3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,596756920858352284342453272607),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1139532211961094177),(15,14832844914),(16,1121525515335147634),(17,1085494517749588150),(19,7121289984850552684678),(20,1425454),(23,1720455),(25,53199119357155448965939336),(27,7416311777694326096007),(30,7121154867514808877195),(34,2535548817783202240660741470543901),(40,4462669911486872350414054800654482),(41,8892389102153331114141),(42,554663636010172039685301428257),(46,7121154867514943135890),(47,9298244509318241820877),(52,209530010150096005081521412084636491548285924710367238),(56,1008911880318844961),(57,9335065932719696273441),(58,1581169),(61,7890565457472423925014783756255249),(62,19647258389713345988214801),(64,86871082655759),(65,5030619471559233061865463296565312),(74,12214255649),(75,86871284777103),(76,9150593972440189042721),(77,1139527814250438770),(83,123707273224246),(85,9150449855604658192552),(86,1013431425616298014),(87,123709085188253),(88,121510733349021),(90,15100805277),(91,111838699131638170830815282),(94,116562259968150),(99,309514329630138465305336471574),(100,1008911881392488481),(105,282270278373146871828672757766),(106,2028471242300489109506482273075206),(107,111838108835827811588194388),(109,8117414157133615882380),(111,1008911880117485601),(113,116009685147786),(114,8892371075658583056529),(116,139104395567159),(117,7748434236364347834515),(120,6789122479188067098759),(123,4462655047742924050855373231497355),(124,64078972100324597892792456),(126,37781108803955435071840270),(127,1139547611097522345),(131,14462490561363849658374),(135,8560329705972519321768),(138,139103657795805),(140,1080964526017429616),(141,864778549764112448),(142,15100739608),(143,8043645194137707954209),(150,119860794826867),(154,393712388550350597679081431175),(159,66196068168295132548989075),(162,8043618172539943247899),(165,767611684168065468537604784168),(167,122407096840658888262115334),(171,1825580289944514897476308764278790),(175,76472638710391065552306209),(177,157240565883023),(180,8080538682834816122944),(182,120408737988662),(184,5111711971772808855189187672096916),(185,3383607),(186,1017933924792713330),(188,9335137998015349260457),(190,2398346975798534291481),(194,1302641),(195,5050916748228279694518374927663136),(196,127008761258150),(197,12214255663),(199,596756922703459043875511263263),(208,136904701657289),(214,10201473048),(215,67706930159792552986853409),(216,123709823361177),(219,16107618358),(221,131956831862838),(231,15436529718),(233,1013409982253522998),(235,792358098593123057195991621664),(236,76473708761182573486997692),(239,2454431560583041301546289728946210),(242,9298023808194401697969),(243,1135041810500395123),(244,123709823377561),(245,8264852999535111446558),(246,139104395993202),(250,66498041368780108440174737),(253,1053922586415644719),(258,1878069771875745852),(259,80273610948643),(260,128658296979510),(264,91819019944070),(265,94018043199622),(266,98416089710726),(267,124804368777350),(270,14905419600110310195234),(271,92918531571846),(272,95117554827398),(273,99515601338502),(277,194620672491619),(279,11437526291494759424041),(280,1062974317032202355),(282,1139547611097522389),(283,139104932995265),(284,13289054375),(287,819750800968704134),(288,1135030266232520905),(289,11744600128),(295,29319808829428677921341469),(296,126456051654710),(301,1139543212648169641),(307,12482723887),(308,10994736874783114616842),(311,5132046387853694033956232042569760),(316,36574286156377732552253472),(326,130304208887976),(327,7416311779893550669969),(329,1121528813870252205),(330,981886983951990811),(331,1445724207648178236),(332,1445706064028319770),(335,8855301932278463569979),(345,1053962170041901149),(347,869296444452053127),(353,37783396492986988307603485),(359,2271877479334687806636249575604240),(360,810745251450986635),(362,11843327641718031310870),(375,123709890470002),(381,11289920813158069854226),(382,11289920815357093109778),(383,9150296712870456139806),(384,76171477279255118197964914),(385,99517816004722),(386,11806749441829015871520),(387,124257096065138),(388,9187564043224904753297),(390,131955691233424),(391,837769598262722675),(394,138554572243023),(401,309512515282083774287235506198),(402,66499000712079526019022982),(407,767580859659285786415587442710),(411,58034195383254618657792033),(412,8892398125847945208020),(413,16107962464),(414,11806479192865622130720),(415,139104395944109),(416,940931153109499728499986358304),(418,37783212025555599678210098),(419,1121528813869998255),(423,9298276029017134923869),(431,1053941280730898604),(432,11806461178467179749408),(433,1008905284121591904),(434,9187564045425672847533),(435,1135012671697158205),(436,792356587177400500631468638240),(438,1581135),(443,136905372278937),(444,9187523489386238115992),(445,139104932995119),(454,1121528814205984976),(455,8707921675711766282354),(457,1020159315623764066093530308640),(465,940939013525403961419945697309),(469,2515266397298923014271456770277404),(474,128658297323616),(476,66496713050082214595928203),(481,8855301908088200896543),(495,815239503753166984),(501,9335174027361318961352),(503,12953534522),(509,13289054361),(510,71335294236808805858263178),(511,14794739153262386675778),(522,15503376519),(523,8634085152670979055647),(529,1966273),(531,16644915320),(536,15503794326),(537,10670948406),(538,2028466290842674116885172300431366),(543,864778000343957537),(545,1053963273782313164),(550,76473561187229983072297136),(555,1067474072664383642),(561,1134992873239355453),(562,869293696008462448),(563,34758831188952601950732314),(564,29319845736435318991872026),(571,1080969470195408960),(574,12987016787981905428497),(576,123709286916241),(578,1966254),(579,995415378645115026),(588,916177787546131378790954582034),(589,34458075586179676921987090),(591,14295916658),(593,120410819158130),(594,131955691233437),(595,14698569842),(597,14161174642),(598,990912325082046578),(599,981901281160478835),(600,864775251229229120),(601,16617236399593237087901235419493253126),(605,71636972158769917806723212),(618,1085496718316347506),(620,127007686975511),(629,27808651527870649867649038),(632,121510733373638),(633,121510196109427),(635,120410147610774),(640,986403230916862106),(654,1139543211641249949),(657,71032509456151828464091274),(662,614076294640027436117242904608),(664,27808651527870649867649046),(665,8892344040316050350113),(672,14698070130),(674,15503868105),(677,139104932405362),(678,12987052816778924777545),(686,1139534414742790297),(689,1621353595046060072),(690,129208120270962),(692,15436898419),(693,15705333875),(694,3579064710499651502097),(697,10884029392041627942946),(704,864776895597092923),(711,76473450479738445626613875),(712,71032509456150176310968458),(713,13282160193960348811304),(718,1121523314097250473),(720,136905372598441),(722,131953609793590),(723,37783211921949166198521888),(727,126035128862779262621941786),(729,9335137989766931775669),(734,38884340917427581238689006064270499872),(737,1058470170803470504),(739,13429734148749316948012),(745,1058458625931321514),(746,4462669911486872350414054800588938),(761,14905473672996545216558),(764,37783101264017565484982304),(768,72846451650959024357851345),(773,1139543212648186057),(777,1040455223813054579),(783,134705409843314),(785,9187537010630480781426),(786,134155586912370),(787,134155586650226),(788,134154512908402),(789,124258908258418),(792,13872496542212319518776),(794,2515308503280075497729613917339700),(795,14295441555),(796,139104933027954),(797,136905641074802),(798,1121525514999603314),(799,139104664330354),(800,139104664068210),(801,76171477279255118063509618),(805,8301904116411758010391),(807,9150688572223633391731),(808,1117027409843110003),(809,1135041810433212531),(810,9298276030114096889970),(816,86446239720617418101612566),(818,37781108803955435071840278),(828,139104395993248),(834,14351864145614343323654),(835,13651153631026661179442),(836,14499438098204019736582),(837,14647012050793696149510),(838,14315123789751604543522),(839,14942159955973048975366),(840,15089733908562725388294),(841,9335174026812368273522),(842,3449143),(843,3514655),(844,3547451),(845,16107913306),(847,3481873),(850,139104932823154),(852,3514649),(853,3547417),(854,9187564043225106022514),(855,3416349),(856,792729752825061391),(857,3383583),(861,9150593972441799458873),(862,3547423),(863,14499591230488700059682),(864,277331515939561726010775109666),(865,14020088509750865256508),(866,2535600816706162261670368614023197),(867,3187043),(868,120960977133715),(869,3186983),(873,3383599),(874,1121528812528042168),(875,3186995),(878,36574286156372784414244886),(880,29319845682366284872990737),(882,3547447),(883,10551893412126692425745),(884,3416379),(888,1711498158918041660),(889,36225742939086399965909053313461141619),(890,711649014735487006),(896,3547457),(898,9187564045425672822929),(899,14647165200672710262850),(900,623996741871657927175801028654),(901,14942313105852063088706),(902,1080990364205138054),(903,15052993570294320398402),(904,3383631),(905,3481935),(906,1062978720179503218),(907,3187027),(909,6789217058629136621718),(911,1139547607003398258),(912,27506087995559712257204238),(913,139103389261938),(914,9298023790048297885727),(917,1080944184179867760),(921,3514721),(922,702641815480746012),(924,76171477031524700146016371),(928,1053922586415644778),(931,29319845686869884500394006),(932,14905473674646081077292),(934,72844901912760708811284618),(935,475416730533405106881914126350),(936,69823804961424090900816010),(937,1860050425496748082),(938,3416435),(939,3449203),(940,8892168412026620747834),(942,136904701657257),(943,1085497268072161446),(944,623996742093032377856596467912),(946,9298244509318174605513),(947,3088737),(948,284755830743754298146871984154),(951,9335137998015349252265),(952,127008761045127),(954,15436759240),(955,2398324453952576544793),(956,123709890895986),(959,837771247731761298),(960,711652313672458273),(961,126458938499272),(962,94905288935630121780789279),(964,1135043453391888462),(965,3894655970672827581642032573849633),(974,1008911880251736097),(976,7564079388915934544008),(979,1008889885924794401),(981,1058472919313989746),(982,117269494288334069109948482),(989,10201333784),(993,7416298266895443984529),(997,11806208973589243494429),(1009,596734554919356978718689050764),(1010,9335169515515353694236),(1014,15638249682),(1025,8855148809891133005857),(1028,120960977641674),(1029,131956496572573),(1031,819735405792378934),(1033,837749804301860922),(1035,864771402066083904),(1037,80273610948686),(1039,981883686357368922),(1040,1008886590141939808),(1042,76473708761179823500034248),(1046,1720343),(1047,8892389109850382352534),(1048,1085496717980836020),(1050,124259646742642),(1052,1135006073687965820),(1053,132503030833198),(1054,4685796223563058870448514441199730),(1055,12281446446),(1057,1116998272918601785),(1058,1121528813869990002),(1059,8671010170416454492330),(1060,9298240006267967611082),(1061,139102986379445),(1062,2398324453952106733582),(1063,8670987639222433071242),(1064,1135044011469906035),(1066,1139539913106366621),(1077,1139543212648005808),(1089,2398324455051618361358),(1118,9335174026812032729202),(1126,1008911880251703329),(1133,1103501769634365555),(1141,1917158),(1142,1966310),(1145,1966314),(1147,9298167939323516395550),(1150,554655172533157426116802183201),(1153,9187564043226246914162),(1154,777502511240898437642916806682),(1156,14698463346),(1157,16644964472),(1158,138554170458236),(1159,16108011694),(1160,792352958149339777467081490464),(1161,15436611648),(1162,124259109585010),(1163,9150666047626010296409),(1164,10551947470165694996502),(1165,1589806406348177440),(1166,1292568830941724704),(1167,3449209),(1168,36574175444400737622622240),(1169,9335169526510470668403),(1170,596758433233301089616807788576),(1171,1058473471284658290),(1172,36574286124865180886564896),(1173,136905372475561),(1174,36574286084320138514333728),(1175,3383611),(1176,594245071879327059109264850984),(1177,74962256311735308865028210),(1178,120960977551474),(1179,1058472916428152946),(1180,10551893430268634284049),(1181,1085493969134780530),(1182,13288808583),(1183,16108011627),(1184,10551947470165694996494),(1185,86441775180659589822799886),(1186,1008911880251637793),(1188,11437526296992653131814),(1189,1008911880117420065),(1190,14027399318),(1191,10551974489564368805902),(1192,1228883),(1193,309521584070553912365539541018),(1194,2629947),(1195,309514328670813196232205615135),(1196,1139543212648366288),(1197,9298167906338033598497),(1198,4237311749011185027091816076414821594164592668),(1199,1139547609016713330),(1200,1139543212648317130),(1201,19647258394216945615552526),(1202,8560329705972183711912),(1203,11806479192865622065184),(1204,7121294485151041167390),(1205,136904835448911),(1206,1445708812874547232),(1207,9298280541963484291187),(1208,132506252288160),(1209,37782916774043986778521632),(1210,124259512238194),(1211,542278794823679445675146977338),(1212,3383643),(1213,1032479775902164654429017956383),(1214,16926990787607296603275286),(1215,819734300642762767),(1216,1917121),(1217,1134987379708313724),(1219,29319845722916825407553568),(1220,309519768837001462063827255318),(1221,16107987058),(1222,15436824666),(1224,10588949044705781800982),(1225,139103053766856),(1226,3416445),(1227,14315123807345938333762),(1228,16107421726),(1230,12885827648),(1231,16107700288),(1232,19647221536763092773609498),(1233,14698070163),(1234,37783396492986989851140125),(1236,18136064257745605194104854),(1237,9335174030110500823154),(1238,1062978720179241074),(1239,3416411),(1240,139104932921458),(1242,1085494517078286505),(1243,5050916748228279694518374927654944),(1246,15436333086),(1247,15704768542),(1250,9298212941231439749181),(1251,12885426223),(1252,12886327360),(1253,19647110820264355939139598),(1254,1139547610493149365),(1255,14295416979),(1256,1139539913509404845),(1258,8486340030308973068315),(1259,16108044462),(1260,9187564043223227007144),(1261,129206173802669),(1262,792727004046802990),(1263,1139547609620979900),(1264,3383667),(1265,1445719259778662482),(1266,1445719259778662450),(1267,7084382987553988771984),(1268,139102919499930),(1269,130306826453197),(1270,120410684883144),(1271,3039543),(1272,7674750867052342616200),(1273,3121463),(1274,1855518784631537696),(1275,1013424825862111377),(1276,13872496542762679066649),(1277,9298275992726473170974),(1278,9150639008432972570679),(1279,8265127720761850642528),(1280,1116998272919207993),(1281,720662262310920328),(1282,1058472919515086962),(1283,1085496718383489169),(1284,3121467),(1285,262473513392659557448776220682),(1286,129207784136843),(1287,8892393616199057277072),(1288,1121528813870227632),(1289,1139543212648317098),(1290,1139544862318485724),(1291,7084369466306188484638),(1293,124259109650546),(1294,139102986403957),(1295,139104060407989),(1296,11585073225236054728730),(1297,15101296673),(1298,1085497268072218825),(1299,4543735176413940246811616043212814),(1300,132505379938449),(1302,15704719384),(1303,15503450247),(1304,123709890977992),(1307,8560154010057016500288),(1309,128108205932745),(1310,9150670557827942711496),(1311,7084401006900703273116),(1312,1013430876666159254),(1313,121510196510920),(1314,1135044010866016371),(1315,1116971880478400527),(1316,1531950),(1317,139104932823221),(1318,132506252378321),(1319,15101173920),(1320,121510666264714),(1321,123617277192009961460531234),(1322,1017933926604423282),(1323,1013430326775750810),(1324,1017930623036211314),(1325,127558852616358),(1326,309512515282083774287235506190),(1327,3579078226246335963158),(1328,554644893416712428833380450318),(1329,1581102),(1330,309504657042854804172140847118),(1331,127007620407462),(1332,1099007517198532722),(1333,139104597278893),(1334,16926990841650492131688462),(1335,1013393482733314071),(1336,626472622171607639805522198643),(1338,9003002016999626956948),(1340,1121528813870252208),(1341,132505110650929),(1342,113647919311233919278841905),(1343,10551893412126692392977),(1344,29319698112917294823981078),(1346,1121528813870293106),(1348,950371685185945738),(1349,711654513233231905),(1350,1121528812326428718),(1351,29319845736440270149648410),(1352,132506990485680),(1353,900821639964467334),(1354,1139539913509396685),(1355,19647221500728248306376718),(1356,16926990841650492131721238),(1357,14094164121),(1358,1085494518957400233),(1359,12987052816778052313120),(1361,15503401095),(1362,837756402579759239),(1363,11806461196059701379097),(1364,986399382491603098),(1366,1121530463809020113),(1367,71032730754029767500349595),(1368,76473708734155476956676211),(1369,1121524415823773900),(1370,15906644173),(1371,15503646855),(1372,9187577556224555032690),(1373,4612122915974116999197),(1375,12765709898993713274909),(1377,129207382007922),(1378,1135044010866090099),(1379,136905574195431),(1380,596758433233301074223644999712),(1381,1139547610761887858),(1382,9298280541963484373107),(1383,7674566194725924208775),(1384,864778000343506977),(1385,1711502556964552764),(1386,12765561280205473407007),(1387,1121508470824583282),(1388,1139539913106604205),(1389,136904701190297),(1390,1139527816330846322),(1391,14020088512500852293692),(1392,3514715),(1393,1058466323049701515),(1394,119860996128883),(1395,1139540462795399282),(1396,1062978719844090060),(1398,1139540463198052466),(1399,1085496717980950733),(1400,139103053611165),(1402,869298643206905995),(1403,36574286124867380446691360),(1404,123709286867144),(1405,1008893188151312417),(1406,1032495794575179479632694444058),(1408,15705260122),(1409,123709756645490),(1410,8892344068353730928655),(1412,12986944727088460570656),(1413,10551803340134145040398),(1414,864778000343892001),(1416,1292568831210225696),(1417,284744042757759830836367278102),(1418,1139544860908806301),(1419,136904768495769),(1420,1058472916629209118),(1421,1139543212648267957),(1422,1085496717980688557),(1423,1139544860908806325),(1424,1135044009322422387),(1425,76473450484245341574242449),(1426,9335169523761758765171),(1427,277331515939597768003812868140),(1428,277330306866150144393750085666),(1429,12282126450),(1430,9335137998015014084826),(1431,5132063720829809704225343093735539),(1432,10067533938),(1433,1085493969134690418),(1434,1666456664415027250),(1435,851282596369686674),(1436,127008224387187),(1439,132506655146185),(1440,1139543212648112304),(1441,8855274888140710928435),(1442,1044962120432017543),(1443,5903674262249538740366),(1444,309521584070535900715876286496),(1446,1414190210337841178),(1447,1017928976990388338),(1448,16926990841650492131713038),(1449,9335169526510873321587),(1450,1425487),(1451,15704965174),(1453,105557411676206),(1455,1058472919582457970),(1456,14020088505352482938909),(1457,123615100291544634567647238),(1458,11806479223652350337056),(1459,76170370253843043344187423),(1460,123709890822301),(1461,122105197422654854925770786),(1462,819754099772031030),(1463,123709756219537),(1464,86446239720557494717898774),(1468,139102986346675),(1469,126035128903319903525101618),(1470,120960977551507),(1471,1044962122311000233),(1472,1085496716772876464),(1474,1139535512979595432),(1477,10551947455322220896270),(1479,1139531116342476954),(1480,616564261504849560192244039702),(1482,9150670557827942441133),(1483,1008921229120831632),(1484,19647258443765338347929626),(1485,98416425255046),(1486,8338874179505261527154),(1489,8523413684433464967302),(1492,1040451924674576498),(1493,136905574195410),(1494,544759813427198308464242081834),(1495,11437499272096421175334),(1496,15638012054),(1498,96718677547955175890878481),(1499,1121528813870399654),(1500,1121528814205796553),(1501,8634089656823047585906),(1502,129207784546474),(1504,134155586986098),(1505,837756402579128347),(1506,8855274911783164182555),(1507,8855301933380123099169),(1508,15436783730),(1509,1085496717980573866),(1510,9187577556224219463794),(1512,864777994169081871),(1513,119860459298963),(1514,837768498281513018),(1515,810742502202261534),(1516,864790096045736000),(1517,9298244509318241452204),(1518,9335174030111239102689),(1520,1058473471284396146),(1522,1139539913509036205),(1523,1085495068646342832),(1524,1139543212648366256),(1526,1139547610761625714),(1529,1135028616763613340),(1532,130307766091985),(1534,1085496717980590253),(1535,990912328102027403),(1536,1058466873409249419),(1537,123159598211216),(1538,864776895596863519),(1539,123709823656093),(1540,1017937225139748978),(1541,1085494518957547689),(1544,7416460396482029322385),(1545,1884353),(1546,9298244509318174744777),(1547,7084387480707046834209),(1548,1121528814205984944),(1550,139104932921525),(1551,128108608643282),(1552,10603585566),(1553,132506252443860),(1554,9335137998015416565948),(1555,66499000698567076326113426),(1556,1139544862318485692),(1557,1884334),(1558,16913350780),(1561,1139531664151781490),(1562,123709756276893),(1563,9298140884736309698590),(1564,129206643695786),(1566,1121523315976298665),(1567,819741997224288271),(1569,1581110),(1570,1134986279256858705),(1571,702640713217220636),(1574,9150666051479267508390),(1575,8707921672960638042284),(1576,114852565094406981922807837),(1577,1008902534402867233),(1578,9298240006267967209642),(1579,1116991675178483832),(1581,6715326496793754263686),(1582,9335169526508390031475),(1583,136905372393641),(1584,124806650757288),(1585,98967590600871),(1586,9150566931049000927325),(1587,14697947250),(1588,990912328102273181),(1589,1008911879848075288),(1590,12886204480),(1592,810742502202146832),(1593,136903225057464),(1594,2398346971400487747601),(1595,1008926727081164914),(1596,1040418382992457758),(1597,11437499272096421175318),(1598,810742502202212376),(1599,1053941280395296874),(1600,98967590625448),(1601,98967590600782),(1603,15705358383),(1604,5903674260600472608903),(1606,75264524642109965081100456),(1607,1884319),(1608,1035926881885814886),(1610,623978001565770236149292228686),(1611,128107802738802),(1612,427413762655321143917864083924467887513646),(1614,1302607),(1615,777516413555760094553181634604),(1616,8043618171432042995739),(1617,13282160193960348950568),(1618,2398328957001978265617),(1619,1916975),(1620,56221766037669437796352171),(1621,9335137998013873062076),(1622,16912736380),(1623,122408351372412926619615298),(1624,123315045737123898500644930),(1625,1058470171944280203),(1626,10847144909444330348550),(1627,123617129618052973334986786),(1629,1666447868389384290),(1630,614091105937131996633853861981),(1631,123705796771985),(1632,1085496717511073962),(1633,123705796829329),(1634,9297870661063897899023),(1635,8265123235304366096417),(1637,117570471175457090184601610),(1638,12765583798204147130397),(1639,123705595469969),(1641,1139547609687883890),(1642,11843327642267988451354),(1644,1121528813869989997),(1645,262474119626695491017844785186),(1646,549957784193497929607120731413282958934050),(1647,122406174417886809864421391),(1648,864778000343941153),(1649,1139543212648169648),(1650,1062978719844090065),(1651,9187518995683692052594),(1653,72845455256526777952116878),(1655,62870636662092568835793031),(1656,1085497268072161425),(1657,1085494517279621265),(1658,66497856869815823421882521),(1660,123709823328401),(1663,8264852999535111446559),(1664,123708481208477),(1665,132506251927705),(1666,1121528813870096557),(1667,15033172015),(1668,16913399932),(1670,1884207),(1671,139104932503705),(1674,12987070831177367224352),(1675,16980484143),(1676,1966127),(1678,1062978719373934731),(1679,9335137998015349203089),(1680,1139509673315147823),(1681,8855419025868774957083),(1682,86742825904327641916506138),(1683,8855301948774091194429),(1684,136905372786872),(1685,66497856833787026402918545),(1687,6493974569610130817105),(1688,20771215915288153484462613428554760226),(1689,134702188298408),(1690,9150666051479267647654),(1691,66498483964537087903039633),(1693,66196547657538609962229900),(1694,55617266144289887205113992),(1696,986374640459890766),(1697,136901345615986),(1699,1116992768381034553),(1701,810742502202245148),(1702,1080962878159519856),(1703,1085494517749383337),(1705,9298212975316300472413),(1706,626472622171535567917967384691),(1707,616566986052654815771297906832),(1708,1008911880251097121),(1709,98967926169768),(1710,124257364500594),(1711,1139535513248047272),(1712,29319845736435318991872029),(1713,128658297012282),(1714,8043618172539877081231),(1715,74962293205176722878677106),(1717,9335137998015349399721),(1718,1116976276981882958),(1719,66496823744058005826723980),(1720,9298275989428407902297),(1721,1134992874514653262),(1722,1053963273782337650),(1723,10469908508),(1724,869295894763380881),(1725,1121530463137849554),(1726,8043649714780571410522),(1727,139103321661585),(1728,76473450479738993033724076),(1729,9298140900131283918875),(1731,708167595791306957863470358560),(1732,9150449853955188408377),(1733,9335137993614417010803),(1734,11585046203638290464813),(1735,1302574),(1736,8043618171438351753274),(1737,131956831895610),(1738,136355548954703),(1739,9297870667660967288857),(1740,8855148809893817745441),(1741,67706967192906584519057504),(1742,1085491220087267537),(1744,15436873824),(1745,16913318012),(1746,1035907084434268175),(1747,9150666030035837517881),(1748,8486484127351483146333),(1749,11584825526706189361181),(1750,123709018349721),(1751,127007821758614),(1752,131956428505167),(1753,126458938392776),(1754,11879669806),(1755,1499182),(1756,981871590654828571),(1757,11806208973589243486237),(1758,136355549855864),(1759,9298240006262598221958),(1760,14698340499),(1761,864778000075071521),(1762,9335137998015014060212),(1763,6789108968389117878408),(1764,626446022704158281875865084041),(1767,56825306493165181198278796),(1768,1139531116342124698),(1769,8486367051903113371681),(1770,58034269170230913495998497),(1771,8855419042361449373723),(1772,15705358519),(1774,277331515939638287204440408098),(1775,76473450479738993235148974),(1776,15436562490),(1777,9298145417475747004540),(1778,15705309280),(1779,126456119361560),(1780,7084401006901038776476),(1781,10403102867),(1782,1269907),(1784,15436759249),(1786,1425515),(1787,76473450466227096385020080),(1788,14295416946),(1789,1053963273782313099),(1790,7859263322892843270280),(1792,132506654941367),(1793,990912328639283339),(1794,716158662482206859),(1795,9187537021626939244658),(1796,702645114417717281),(1797,15101198369),(1798,9187537018878160076914),(1799,127008291520662),(1800,96718677800160054364004384),(1802,309521584070553915114385768480),(1803,309521584070553915114050027549),(1804,115462211027079),(1806,16107651130),(1807,869298643206906003),(1808,1135026959375114318),(1809,616566985868164850988013240472),(1810,8597223185323509571698),(1813,13490135175),(1815,9335137998015014060236),(1816,15704997946),(1817,15705047104),(1818,36558191914900458220800452084559372427),(1819,1171591),(1820,16644882552),(1821,12765561280206010277919),(1826,8276094665860160089353458796740640),(1827,1008911879311573025),(1828,8634085138376321482785),(1830,123709286514833),(1831,435807185773817442327222927495),(1832,15100780689),(1833,132506252435616),(1834,1139543211641364653),(1837,55312968343251016309014559),(1838,623997044324473749823011897524),(1840,16107372568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2557794 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228c00081c90485 0x227a000c89f031e 0x63e420806f8be2 0x131456140018002) (w 0x13545778bc1080e 0xf5c0c742018aca 0x227a000c0010fea 0x600088a70bda)) (q (w 0x445585e3113d 0x15941e781748003 0x41e9885a831f 0x100c28f8c228003) (w 0x98e1ce8daa8487 0x2aa4058843d0a45 0x1bc000884084e3 0x170c5de84408003))) (q (q (w 0x18ac5ce831b0722 0x1449382550c4a 0x1eac11e8565000e 0x188c300893280df) (w 0x159420189151812 0x118c2964277924e 0x7dc31685f11392 0x6d41f682ed0c4e)) (q (w 0xce430687510512 0x24cc5de847f0ab6 0x9dc00f8a05080e 0x249c12a858d00de) (w 0x8ec01480050aca 0x2be2037c7ab047a 0x2f342cd8e0d0c76 0x249c12a856500de)))) (q (q (q (w 0x318a037c7ab047a 0x28144e889331636 0x8f40378693003e 0x249c12a8565000a) (w 0x7c51d40058f56 0xad450d8bbd080e 0x2e8c49387ab079e 0x1eaa002c0050aca)) (q (w 0x211a002c0050472 0x199a037c0050aca 0x8e6037863b1572 0x217211ec49f00dd) (w 0x2c142f8884314da 0x155c07d81b51632 0x134c2ad83c507a2 0x16645bf8b9d0e12))) (q (q (w 0x20d45e58d33153a 0x1894037891505e2 0x95611c823d0aca 0x16ac1a1810f1739) (w 0x177411284d3189a 0x100c5de89ad04aa 0x8e42b2806f122a 0x2ef45af8bd3047a)) (q (w 0x202c1e0410f8aca 0x2de42ad83e90712 0x284c2e8863f0d02 0x1bc48a8835021e) (w 0x155a037c565135a 0x43e2b28ce5071e 0x159448a83911435 0x2ad4203406f80de))))) (q (q (q (q (w 0x12037c06f021e 0x69a002c06f081a 0x1a92037c08502a6 0x28a4306410f803e) (w 0x8f658881a48473 0x95645b89390f35 0x2ca213bc91d034d 0xa6e32f865d0c66)) (q (w 0x38c54485970b11 0xb860178411082a 0xb9e27f8b7d02dd 0x84a185ce2b080d) (w 0x12fc269431b8956 0x6fc3f9431f8a76 0xca63c087b30f22 0xce66868a8d11d9))) (q (q (w 0xdce0ee891b08f9 0x428385050c69 0x237c72887a486fb 0x201c6cb81c3037e) (w 0x134c20a831a837f 0x2ef42e787150876 0xc6e2b287231b5e 0x2c2558a590601)) (q (w 0x37e46d743898aca 0xa42e58d18871f 0x84c03082730e2a 0xe3c5de84150712) (w 0x18f470340618aca 0x1842b2838f0876 0x89465440618636 0x2f8418182b5047e)))) (q (q (q (w 0x35741838e250c56 0x105403082130956 0x1862b2838f177a 0x1dd20f0c1e1168d) (w 0x79c2018225893a 0xc0e5968b1a83cf 0xc1e321864114d1 0x291218dc62d0c4d)) (q (w 0xe4653c838f9806 0x37121d7c5170d89 0x2ec452d43038606 0xb420887aa87d3) (w 0x97409c43f3882a 0x97607781f31406 0x12c143868f0e91 0x19d406880190892))) (q (q (w 0x69455f84ed02f6 0x1acc4bc86af132a 0x428686f70df2 0x225c693817c81a3) (w 0xa1e40083c902f7 0x6e446c8b6f0f3d 0x1f844008d99037a 0xfde3a2859287eb)) (q (w 0x26221fcc5f11491 0x10961a881010382 0x134a143cbc5050d 0xfe445d443b8216) (w 0x11f668c8db688a7 0x21a414385450161 0x134c21d81190f82 0x23b468c802909fa)))))) (q (q (q (q (q (w 0x114c6f6800b0952 0xa1e16a87ca8233 0x46416ac1171345 0x275c002890e8233) (w 0x11fe1eb848488a7 0x2cc208bc11700c1 0x14479448f8216 0x131e08c84b591da)) (q (w 0x157a26acca51491 0x280c12e803f0852 0x7cc667810b007f 0x184c476425d800e) (w 0x2c4a274c4c70ab6 0x1e7a286c8811bae 0xd4428681f709aa 0x6d43e081f9112e))) (q (q (w 0x21a412e8a6f09d2 0x11fc40084c708fa 0xa7c51041f78232 0x348c1e788810792) (w 0x46423f880103ee 0x6940fcc6b50dd2 0x200408c81f71a46 0x225a12ec48508fe)) (q (w 0x7dc12e88030846 0x7f465f425d88fe 0x200412e8a6f01f6 0x7e4014425d88fe) (w 0x1e7c0dc85f10dce 0x348c3f088bb04ba 0x11fc400811903ee 0x7e423e886883f3)))) (q (q (q (w 0x114a12ec48f03f3 0xf3c0bd44c78792 0x348c22983d310d2 0x200412e84c70f82) (w 0x11fc0fb81f90232 0xc4c20c837c82f7 0x197432f854f1a2a 0x1adc359891f0e5a)) (q (w 0x7de0d28a811532 0x23fc0fb84ab1059 0x464465817b11b2 0x21a423f880111ca) (w 0x10ec3e041f79656 0x21a40fb835703f3 0x7de59588ff0956 0x20040e1848f0f81))) (q (q (w 0x7dc0bd88d908fe 0x7dc21d891683ef 0x13b20fbc4ab02f6 0x1ad424d89af088e) (w 0x14240d285310e8e 0x24040e184dd09c2 0x384085895f0f82 0x239406284d301f6)) (q (w 0x236423f88011196 0x7dc08c84ab02f6 0xeec0be8896818b 0x140c4808cd3072e) (w 0x1f84396854f1a2a 0x4040d28a5f0d66 0x7dc06281f90386 0x232c59588690956))))) (q (q (q (q (w 0x236423f88010232 0x434540c582f6 0xe000800281c3 0x1a420bdc0010d1d) (w 0x438341f78002 0x97600083fe83f3 0x265a1bec0010e15 0x438743ff8002)) (q (w 0x123e000868488a7 0x53a24dc0010d11 0x45b1414f8002 0x77e00081de8957) (w 0x32ba263c001164d 0x465844d58002 0x116000804489bb 0x332a270c00119bd))) (q (q (w 0x40ab44e98002 0x34e00080d282af 0x3912259c0010965 0x403d45178002) (w 0x148e0008d3080f7 0x257229bc0010f59 0x403445398002 0x1a61e784848003)) (q (w 0x3282242c19d19fd 0x6740a2453d82ee 0xf6005803c828b 0x1e9a0f5c48503d5) (w 0x71c37044858a8e 0x15160de8d608a7f 0x4e22aac00b1c69 0x159e2618dfd1526)))) (q (q (q (w 0x225443f8e1111f1 0xcd22d4c8fb10ce 0x2140fb45ab85f2 0x176625384fc8b87) (w 0xbe42f0c48f07fd 0x227217cc3310c62 0x151c0e4895b007a 0xadc69e45fb900e)) (q (w 0x2e417282df1072 0x1e9444e803500da 0x237c4ad81c70392 0x101c5278807036a) (w 0x37e40da89831c56 0xb7e59881bf0f8e 0x260a172c5f11181 0xb7e16f8b311c6e))) (q (q (w 0x17f624182eb1701 0x22722ffc1b5149d 0x201c46f81c906da 0x260a300c8c10bfe) (w 0x3d406e8407081e 0x9431b89828c07 0x180c3e18137080e 0x6d44ad84d709a6)) (q (w 0x27dc6d640258c02 0x237a012c1b5004a 0x227439281c91ca2 0x6fc3e38807004a) (w 0x280c25784d0804b 0x2da429784290842 0x237c6038dad0a42 0x7140e387e7113a))))))) (q (q (q (q (q (q (w 0x1f1c01287a50372 0x201c0da82df037e 0x6fe2088b44804b 0x154a0e2c1651551) (w 0x27c62281dd1236 0x16541a3839085bf 0x27542f68bc28723 0x37844b98da289a3)) (q (w 0x37842688b988a5f 0x14bc48946019226 0xe0402683828a5f 0x236466787c0809b) (w 0x200c5e381c90382 0xf8a301c8971002 0x2f14401860599aa 0x181e44088971a4e))) (q (q (w 0x18461a881010a19 0x69c236895109dd 0x232c45d81a501f6 0x2884377869715c2) (w 0x12ca277cdd71102 0x154c20d80150a0e 0x1ccc09381250a9e 0x2a6402386e30d52)) (q (w 0x4040e18b510662 0x540a98000808f 0x6944a7854f0aa6 0x1aa434b8733024e) (w 0x2a3a000c1010386 0xbf40a985070c2a 0x1a8c36b848f04ba 0x32c25e80ed0d42)))) (q (q (q (w 0x49c092841f002e 0x34a00ac3130386 0x6c283841905f2 0x253c2a7855302a6) (w 0x1aac3598737034a 0xccc18980150d4e 0x1dac37189f90cbe 0x70c08080470002)) (q (w 0xf5c629400189c6 0xa200ac1230a8e 0x6e1e580179842 0x76c4e481c3002a) (w 0x178c3954015802a 0xf2400d40479036 0x32e2f887948037 0x71c1e480d38052))) (q (q (w 0xa9c01440ed8036 0x61444b41238702 0x3b406480d2824b 0x31b44a240c98a8e) (w 0x151c07680c903ba 0x2ac0548dc68193 0x172c2ca8dcf0c1a 0x28a42038a0700da)) (q (w 0x8fc07783e90c6e 0x2a401c81368153 0x56407783d503c2 0xf5c01485f10fae) (w 0x327440d40a98212 0x1f5c0888e048157 0x2ac1eb80290be2 0x2a663581b50152))))) (q (q (q (q (w 0xba417183df0011 0x4d405c40d3806a 0xa42f887d701a6 0x43401a83d71912) (w 0x31b40ea80a90122 0x3242a3801518d6 0x15945ce4091836a 0x246048847e8153)) (q (w 0x1e2a069c3c31001 0xe5c1a240938126 0x133c51b81310de6 0x21c444e82f709ae) (w 0x2e400a8c6b0392 0xc3c2b08233012a 0x2fa41e983cf0aca 0x16dc0e285cd0b8a))) (q (q (w 0x9cc15c857f0c12 0x6d403380bf0912 0x34c16e8ad10126 0x35642f880290bc6) (w 0x42604880c90a8e 0xe7c1c18a090ce9 0x1fc44038c3705ee 0x18c0a081090fe6)) (q (w 0x2fa42e285b7038a 0xf3c2b2857f0c12 0x9cc1e980950572 0x2b4403380bf0912) (w 0xa416e8093036a 0x178c06980c90be2 0x18e04885471ab2 0x32cc6728bf90b09)))) (q (q (q (w 0x2b4403380bf00c6 0x34c16e8093036a 0x35642f880290bc6 0x18e06480910a8e) (w 0x17ec33a89f3065d 0x140c18f839701f6 0x38bc1dc81910b8a 0x286c6598a0d19ca)) (q (w 0x28a407a80630b06 0x2fc04a822d0906 0x9cc03383d30572 0x5463581b51baa) (w 0xb7404983cf15a2 0xa406485e301a6 0x2442a38d590be2 0x17c4014877100c7))) (q (q (w 0x42604885471ab2 0x16e4304857d1279 0x18c11d82b90212 0xa406982dd0126) (w 0x3246ac85f10bc6 0x2442a3801518d6 0x21c40e487f080c7 0x201c0e4889c8123)) (q (w 0x42616e8be88193 0x43603583bf0335 0x2fc67780671ba9 0x24c5688dc3036a) (w 0x2762049c547128a 0x49e56383770c92 0x151c4a28a290125 0x4c61398d1c8127)))))) (q (q (q (q (q (w 0x222a09acb4310d1 0x6161cf815508d2 0x36a20e1c1011531 0x7167108da30bda) (w 0x71e6948321158d 0x1a6c28483151c41 0xbdc1ab81c283ab 0x28844aa836083b7)) (q (w 0x8ce274853683bb 0x1a5c399806f153e 0x8ee284883711d2 0x12c24a84df0bc1) (w 0x33342a78551088e 0x2b8439981a715aa 0x6a2025c50b0d2e 0x15441ff846b09d2))) (q (q (w 0xbe634b87331612 0x1dac1f28b290cb5 0x221a17ec2f90dfe 0xc3e28185091636) (w 0xc4e1de8af10b65 0x353a18fc56b167d 0x55443842e985d2 0x126c0834357911a)) (q (w 0x1bc4a089190112 0x44c01a83de820f 0x24e16e809286ef 0xefe00a836d0f6d) (w 0xc5e19083170c51 0x366a1e1cd070051 0xf0a1eac3f11af2 0x39441df83df8792)))) (q (q (q (w 0x106e26687aa877f 0x15944b2441f80c2 0x3664245855e888f 0x6d41df81eb00ea) (w 0x4b42af40758796 0x6d41778b690a42 0xf2c03a8afb1516 0xf2c03a8afb0ab6)) (q (w 0x4b41774075836a 0x35dc3f0412d96d2 0x293c5f9849083d7 0x2d42ad80730abe) (w 0x178c3ca4073836a 0xfd40f589990372 0x1ce0da80b500e6 0x17c43ca81b90fad))) (q (q (w 0x25c405683c90052 0x6d405a855b00e6 0x157c3bc855a80e7 0x108a039c1b500e6) (w 0x6d4039855f0916 0x44c01e821e80e7 0xe41b88dc7027a 0x2f2056c1b500ea)) (q (w 0x4ac05c80c100da 0xfc402880f50266 0x3bc086800e817b 0x65c033809c821b) (w 0x43405e8e371aca 0xeec1e483f106d6 0xdac0358838821b 0x20e20dcc3f1032e))))) (q (q (q (q (w 0x92177c3b3076e 0xdc66b280570216 0xdc403580db0179 0xfc40dc836b1072) (w 0x1d4056810d05de 0x15c05e41b9836a 0x1ac0cb85d501b6 0xfc41b5881f00af)) (q (w 0xedc02b40db9afa 0x14241ea836b06c6 0x1d403981b901b6 0x15e28180ad036a) (w 0x1c3206dce370441 0x4cc0618a291a6a 0x58a0dcc19b01ea 0x60409b80fb1322))) (q (q (w 0x318c0ba81b90146 0x36c63082b717aa 0xdac1ba8349078e 0x28e0b2816107e2) (w 0x1d0402e84f7109d 0xadc1e480290bd6 0x58403a836b18c2 0x393c110416382ca)) (q (w 0x5840b280a302c6 0x140c05683c7012a 0x1d40da83f100ae 0x3041e4809c8147) (w 0xadc20384d70842 0x19c07a81330256 0x65c0fa806d00d6 0x6d403a83f10146)))) (q (q (q (w 0x9fc36040a38a06 0xd542d885f70257 0x197432c8671069a 0x1a643b187730702) (w 0x1ce4343875b13c2 0x194c33382f718ae 0x25ac6a041638926 0x32420c0c3c9162e)) (q (w 0x18642c685770b0e 0x60462b87390cb2 0x2884375891f0eae 0xf9c0b184fd0282) (w 0x5d417b82070a92 0x2463183630a26 0x387c1778c6117aa 0xeec1d983b715ea))) (q (q (w 0x140c02b80a3072e 0x1cc03a83c7012a 0xf240914057815a 0x67c3728699066a) (w 0x28e56f89530efa 0x1d046df89d903cd 0xdd401486670bd6 0x315a091c0090792)) (q (w 0x5d417b81230146 0x387c1778c6117aa 0xecc1db896915ea 0x25403a83970776) (w 0x28e02b80ad078e 0xf2401485f11905 0x28c1f8836b015a 0xca091c075036a)))))))) (q (q (q (q (q (q (q (w 0xce110803501b6 0x2c4099894d0185 0xf40b281970322 0x1d4091806b0066) (w 0xce0da80a307e2 0x42c0778c11027d 0x6d403a80a30066 0x1ac6f58dce8067)) (q (w 0x28e08580ef001e 0x14426984bf090d 0x35946958c608187 0x121c08680bd0caa) (w 0x30c07a84d3095e 0xdac051877f06ea 0x28c02e83c707e2 0x6d403a83f106d6))) (q (q (w 0xa202ec033015a 0x1a5c0d583c90556 0x288417b86ef1352 0x22c40d40a382aa) (w 0xf2435a80290356 0x2407d80a315fa 0x1b0a051cbd502aa 0x1a643b98a210636)) (q (w 0x318471d872712f2 0x28c4a88bd502aa 0x35f459b82ef06c6 0xedc4b48af51c3e) (w 0x1741cb83bb0766 0xf1c04a80570066 0xce1e280ad00e6 0x15e079810b0271)))) (q (q (q (w 0x15c111803d0271 0x15e1b580f301e2 0x1d402b85e508c9 0xcc16c8029036a) (w 0x15e249862a8067 0x17607c8dfd09a5 0x1d603981bd07bd 0xf2401485f10fad)) (q (w 0x5a019c03300ea 0x264c61340178792 0x24242a0840d0216 0xcc00b4075894e) (w 0x8bc66d8618802f 0x3b403983c28067 0xda00bc3c9002e 0xf2c00b40378226))) (q (q (w 0x1ce2f88e46802f 0x28e060845f0171 0x1f4a056ca2f191d 0x2f670487910396) (w 0x101c004840f13e1 0x2b3a004c06d00d6 0x157c4a240c1836a 0x2b400b81b50182)) (q (w 0x30e2af88cc8183 0x2b400b81b50182 0x5c0da80c28183 0x63401b40c3815a) (w 0x2201bc55916d2 0xddc09e813701ea 0x44c01b8945006a 0x5c0da80c10186))))) (q (q (q (q (w 0x157c3ce4009815a 0x2b400b81b50012 0xde6e988d48013 0xca2048c09110f1) (w 0x2334060c43f1ca2 0x25146808b0c8187 0x10a40568017036a 0x394421f40db8012)) (q (w 0x5c06d8035119a 0x5c0604035815a 0x121c70c40c1815a 0x3d42ad852116d2) (w 0x3040898137000e 0x44c02e8035036a 0xd400381b50182 0x1762e08e48800f))) (q (q (w 0x356c22e87a10bbe 0x28c1bb813d04ae 0x180c71b8e2b080e 0x44c09b80f51452) (w 0x243ce88cd006a 0x1c0da8017128a 0x178c3014007815a 0x13ea01acd590013)) (q (w 0x6ba051c4a902c2 0x1e7400380a317fe 0x28a421640ad802e 0x368446c8597081a) (w 0x2514466803b0bc6 0xa2060c0171ab2 0x178c2f880d30126 0x5c6ac89450182)))) (q (q (q (w 0x1e7405680b10a4a 0x1f0c0584093802e 0x2b4049810b01de 0x5c4a2879d119a) (w 0x5840af80248127 0x2334005810b0952 0x237a005c0170f3a 0xb445aa40258192)) (q (w 0x3564203803b0172 0x16c21c80f301ea 0x6bc295806700aa 0x1c0da800b004a) (w 0x5c4a2879d119a 0x3cc0f2400b8126 0x15603383b9032e 0x2ec05c842109e2))) (q (q (w 0x10e469d84070076 0x23340da806700b6 0x19b400b89450f3a 0x2e614780b0815b) (w 0x2e40ca831902e1 0x6bc07784a901d6 0x233400381b5015a 0x19b400b89450f3a)) (q (w 0x5940b081ae815b 0x1e74049800b015a 0x288a005c007002e 0x2c32049c00b0a42) (w 0x24c00b843f16de 0x3824092400b8016 0x157c28d8e530902 0x295c00b81b50ab6)))))) (q (q (q (q (q (w 0x472049c4d30222 0x5a439a81cd1536 0x5c049816b02ba 0x156a049c2d5000e) (w 0x24c25381b509e6 0x31f45b78c70815b 0x88410f81d1039a 0xb5400387350446)) (q (w 0x135c280855e8173 0x30608881b300b6 0x2e40608e4d1c11 0x39343c840b9836a) (w 0x205c060811d0396 0x1c00b80b90fa6 0x2b461a81b505aa 0x24e0da8093093a))) (q (q (w 0x2aa056c5f11035 0x2e600582d5000e 0x5c0888e0500e5 0x341a039c3d70052) (w 0xf5c0148c6b002a 0x24c00b80b900e6 0xcdc41040738016 0x252c08881b3011a)) (q (w 0x1c00b807301be 0x2c04981b505aa 0x57419b89fe80e7 0xb54049807302d6) (w 0x2e00380170016 0xf0a038c01700e1 0x121408d407387ae 0x2b2049c0170222)))) (q (q (q (w 0xf5c0148a9b0942 0x273c40b40b9800e 0x5c04980b9090a 0x31aa05cc073000e) (w 0x38140888015802a 0x1cc03880170172 0x2fc12c80408173 0x56c07b40418176)) (q (w 0x90422d80408177 0x2ec00f80110a76 0x444049808d00ce 0x52020c007036a) (w 0x5646b74015802e 0x2ef42f48740811b 0x23410b82131036 0x1b47028007036a))) (q (q (w 0x84c2df81fa811b 0xff46534093842e 0x24c0ac80ef1b9e 0xa40468a5108c2) (w 0x3814003801507ae 0x1b400580b90082 0x183c68c401580e2 0xa406e8193014a)) (q (w 0xf5c269894d1762 0x6d40f08159080e 0x2c25784d2811b 0x1c04680aa8127) (w 0x2c05c80411c0a 0x280a046c01500e2 0x4404981591b92 0x54046801f0a76))))) (q (q (q (q (w 0x1c400581b50082 0x391a008c0730172 0x460088017193a 0x4b42ad40158bfe) (w 0x2a6c4a68a428083 0x2f408e40718222 0x156c00b804100e2 0x6d400a855f036a)) (q (w 0x11fa00ac0110016 0x382c00880150916 0x178c60240118022 0x305c00ac8031332) (w 0x1c62458011002e 0x1c603881b51985 0x2c3400581b50081 0x1c600b801100e2))) (q (q (w 0x116c22f8d6f095d 0xf4c5aa4073880a 0x440388d59011b 0x28542464093802e) (w 0x29625788db080a 0x3562055c5e91c91 0x23dc56f40b98bd2 0x278434c87730f0a)) (q (w 0xbdc317861b0eb6 0xe7c26980610926 0x1fec37487848177 0xbdc63d80630dbe) (w 0x42c26680a906a6 0x24446680bb01f6 0x9404a800b198e 0x49a05dc0170022)))) (q (q (q (w 0x1174203848d0b9a 0x2b3407a83b8817b 0x4a447e40c19452 0x30e41dc805500b2) (w 0x8c4060848d08b6 0x19c46681b519ca 0x6bc05489450f3a 0x26405e810b099a)) (q (w 0x104c00580930176 0x5c4668421000e 0x12ba02ac01100e2 0x1014039c07301ce) (w 0x134c030896f091a 0x6d405d809900aa 0x1c209879d119a 0x5c00580930842))) (q (q (w 0x3564055801100e2 0x156008801700e2 0x215456d8c6119c9 0x2ae5788d0f017a) (w 0x2c941ec81090949 0x2ac67285650afa 0x356457885e91c92 0x251421080070826)) (q (w 0x1c400b88cd0f3a 0x1232055c00b0022 0x3924055845d0b92 0x446ac80930bd2) (w 0x1c42108055002e 0x1aec1cb846680ab 0x2944b78051045a 0x25424f84bf0572))))))) (q (q (q (q (q (q (w 0x554514848905ba 0x1fec46c83d30fc6 0x9cc04784d7099e 0xdc724802900c6) (w 0x178c2f685e90be2 0x331c04888cd036a 0x19c02a8d590016 0x25143ce8007035e)) (q (w 0x24e00b801100e2 0x154049810b09ad 0x5c0088071119a 0x24e2f1889680ab) (w 0x356402a89451452 0x296008801700e2 0x38ca055c0171225 0x2ac31b80bb80c6))) (q (q (w 0x4400b88cd111e 0x1560388055014a 0xf4c04a40719c16 0xda04ac2f70052) (w 0x5c0388d590bda 0x39c69b40378022 0x3bc31b84d3080e 0x17a402e40a58216)) (q (w 0x64418e800f0516 0x134c09c803901ce 0x3bc08581b51406 0x115400880171ab2) (w 0x2da4203806d08c2 0x6d43e180a50c6e 0x2512007c0ef0216 0x5c0da800f007e)))) (q (q (q (w 0x33840858011000e 0x3e00880170216 0x25201fcacd1b61 0xfc04c89530be2) (w 0x356466381c902aa 0x94048839f0a06 0x2c00f8b3915e2 0x44038879d006e)) (q (w 0x18c4df4025802e 0xdc00780250ff6 0x9600b801100e2 0x3c01280bb111d) (w 0x9601b801700e2 0x4400b80710069 0x18346b284ba806b 0x2d5201fc2e319d6))) (q (q (w 0x64c6b280bf05ba 0x3cc174800c80bb 0x6d401a803f00ba 0x6bc0338d5900aa) (w 0x25143ce8007001e 0x9400b801100e2 0x4406180370016 0xfe46ac4007802e)) (q (w 0x382c005c007002e 0x122c004888a801f 0x2600b800b001e 0x2c00480b51619) (w 0x52004c017036a 0x2c00b80090a66 0x2c0da855f015e 0x2e020855e8013))))) (q (q (q (q (w 0x1e00383d10011 0x2ea2004ccb70cb5 0x46673800f8806 0x1c04340839706c1) (w 0x154c49487370c5a 0x18bc58a88fa802b 0x11ec26a40178c5a 0x91c10e83ab059e)) (q (w 0xccc14082f30546 0x1c0437283690662 0x24b432e89290eda 0x238c413887f002e) (w 0x248432b85030656 0x1f7c4c08895000e 0x197c2388a7a802f 0x1bdc3b1855306d2))) (q (q (w 0x31ec37181730e66 0x248447a86570656 0x964c08895000e 0x1bdc3b18a7d06d1) (w 0xd632b8981000e 0x5cc19982a31491 0x164a01bc32b006a 0x9242bc837d0e86)) (q (w 0x1bec48f865f0832 0x5cc199803707ca 0x23ec00a8471006a 0x5c55d85110a2a) (w 0xcac471802510fe 0x1c49088f50a06 0xa200bc981112a 0x9612282d70ac6)))) (q (q (q (w 0x2ebc12485790b25 0x9463f8b1f10fe 0xdf407487430c1e 0x1064238844b11f6) (w 0x154c316862f0b1a 0x1ccc32e865f0c62 0x1bec37f8173123e 0x23d428188e30dee)) (q (w 0x260444a80071242 0xd42388552804b 0x1c37181730e66 0x15ec3a98034806f) (w 0x1a040a584710c5a 0x91c34686cb002a 0x209c17b8baf0546 0x248447a803711c6))) (q (q (w 0xcac4c08895000e 0x4043ff40358622 0x4ec01483d70f7e 0x183c2cb842b190e) (w 0x212c2d9832708e2 0xd443f8b1f002a 0x2254003892111ea 0xd615d80fb1302)) (q (w 0x11c456484570bb5 0x16a431781671252 0xd447d8d53138a 0x248447a85030452) (w 0xd841408397002e 0xcac0128369112a 0xd64c080070cae 0xcc14682f10729)))))) (q (q (q (q (q (w 0xa44f08ac90bde 0x24a41e7876308e2 0x18bc1d281670cba 0x23ec6a989c50b52) (w 0x238c4138c7f01d2 0xda41b08281072e 0x23d401b8657004a 0x260444a80071242)) (q (w 0x31a2019c0350656 0x354c4e285a90ec2 0x140c4c08895000e 0x1a04264813a806b) (w 0x4043df8035104a 0x321c01483d70ffe 0x353c2d1826104be 0xaec07d85030c1e))) (q (q (w 0xe5c32b832b06d2 0x260444a800706c2 0x18bc00a88fa806b 0xcc01a84711252) (w 0x5c49088f50a06 0x260444a8007004a 0x26c42cd8992802f 0x167401440258d4a)) (q (w 0xd6041888e8067 0xc0a01bc39f1691 0x30cc159403f8aca 0x2d9c4e440418a06) (w 0x178c6a640558052 0x326202ecc8313b2 0x2c6c5eb406387ba 0x23c42f388f880db)))) (q (q (q (w 0x77405387ce80e3 0x1ad2041c39f134a 0x8e2048c39f12f6 0x29943d1409585ba) (w 0x1d9204cc885100a 0x140c058855108e2 0x154401d8d2e8157 0xee0f785030162)) (q (w 0x182057c5730295 0x89c17640b581f6 0x21ac6148b230c9e 0x318205dc5c918ba) (w 0x288205ec51d143e 0x226c4368907073e 0x3066818a6e817f 0x47c0e08d030f71))) (q (q (w 0x11a2061c88d033a 0x11a2064c8dd069e 0xbe2069cde51aa6 0x153c2a6806f09b6) (w 0x1bfc18786b30e66 0x1dbc0eb8bd50dee 0x21ec2f8802901d2 0x1be2f4887f1022)) (q (w 0x54c26f84db05f9 0x11a457b83a5074e 0x221c31785090b4e 0x221442b8d8900de) (w 0x21e443d881110e2 0x315a037c5f50aea 0x11a43b780e9197a 0xa446e842710da))))) (q (q (q (q (w 0x3a43e740db8be2 0x142c58d80bd1a96 0x2f62e484690a06 0x31843ed8b390625) (w 0x21840ee80e9073a 0xa4181876f017a 0x1c8205ec1550be2 0x134c2748493010a)) (q (w 0x41426f84350a6e 0x2a6400b80fb0206 0x11a417b83530a0a 0x379441388e316ae) (w 0x5e0aa85e9017a 0x1dbc5ec8503143d 0x38cc07484690b92 0x36c00b8859111e))) (q (q (w 0x1bc0aa85f10052 0x91c0574017811a 0x1bfc37183e5175e 0x2a641cd83990476) (w 0x21bc17b835303ba 0x11a4284883711d2 0x772057c1550be2 0x237c43080bd873e)) (q (w 0x11a2057c155015e 0x223c44e80db8a12 0x5c06480af01bb 0x15d4046806f02aa) (w 0x163c33c4017800e 0x1dbc0748c611636 0x1cfc651406f8606 0x247c35f865b0cba)))) (q (q (q (w 0x1adc17982c50592 0x1fc53f88831396 0x1ec45378e510f1e 0x204443d85f51a06) (w 0x1f446c88e16815f 0x1bc443862f015e 0x221443f88571b12 0xa42f4857510e2)) (q (w 0x2be04680170be2 0x37e213806f10d9 0x110402d857f0571 0x28fc14589db17d2) (w 0x163c58d868316da 0x2d4c0378679014e 0x16e2e483030ede 0x76c2de8d030f7d))) (q (q (w 0x37c02d8b5713fa 0x16e2f880290bd2 0x2504632846d09d9 0x1f1434b8ae11a06) (w 0x241c05f84250dde 0x37e0aa889b10da 0x125c3be86bd020d 0x21bc3e7808318a2)) (q (w 0xd741a980a7101a 0x34452e408382aa 0xf84406886f0f9e 0x39e0aa836703ba) (w 0x29c17b80c11531 0x17a42fa808301ce 0x1f4a041c0df02aa 0x76c16187b31a06))))))))) (q (q (q (q (q (q (q (q (w 0x37c0418859113a 0x234057815500b6 0x1f8a00bc007002e 0x1e3c04783b900ce) (w 0x3ec085853f1ace 0x1ec400f806107e6 0x15140a081450002 0xfc443850908d2)) (q (w 0x221443f88571b12 0x17a443c887b1022 0x17c400b8db70052 0x8f407d8df88003) (w 0x26d46fb8add072e 0x10463f835f0b32 0x2d5c23489fd0566 0xfc20b8de51c66))) (q (q (w 0x5c6db80290bd2 0x10600081550be2 0x16e43080db10dd 0x8b4030841b169d) (w 0x2d42b2806792fa 0x34a041c35302aa 0x20c06e408f8bd2 0x104064805b011e)) (q (w 0x5c6db800102aa 0x340c3ef40018be2 0xc8c52e8a6f01a2 0x7b461685a9073e) (w 0x209c5ab89fd02aa 0x40028e331c62 0x17c42f485f51b6e 0xc4a000c007002e)))) (q (q (q (w 0x3ec11687d907d2 0x24bc63d8baf04c6 0x75c63086f702e6 0xbdc18180e90ede) (w 0x14e200bc85f06a6 0x265429e84ab09ba 0x4140ee841d096e 0x9e449685a70df2)) (q (w 0x18bc7088989073e 0x217c1a9801711a2 0x21dc462881d07a6 0x30c6634017919e) (w 0x106c0544041833a 0x1841f98389045a 0x2d437b81730666 0xe7c42f836106a6))) (q (q (w 0x5c01f88d107a6 0x223458088cf0082 0x17c4014800110ee 0x22fc0eb885c8003) (w 0x384446040179116 0x222c43a88bf10ba 0x349415489428083 0x309415d83971732)) (q (w 0xfec59c857d17d2 0xf4c01483031ada 0xe5c591858080b7 0x25042388d25165e) (w 0x1724445819d14c2 0xe5c05d40838052 0xaa41278b990fae 0x22cc4458083054a))))) (q (q (q (q (w 0x222c1e9805b0052 0x22cc0ce829510ea 0x329c6db405b8002 0x361a02dc05b0107) (w 0x1a0c24583971a4a 0x345c33c858f0aae 0x16c1e98029194e 0x6744458875052a)) (q (w 0x1d7c578405b8002 0x9bc05d86830562 0xc4c328408f8b92 0x15ac59f8af10d02) (w 0xe5c2c080fb011e 0x210c17b81dd1532 0x21d414a88bf10ba 0x16c000819d1116))) (q (q (w 0xf4c0ee885c80b7 0x22fc4608055073e 0x6744458875052a 0x318202dc00100b6) (w 0xa62057c51d1866 0x1f5c4d08dbb0b6a 0x35b205dc8b90566 0x11c46fb80150136)) (q (w 0x320c6a78599136a 0x22cc05d8c3306be 0xfc45c8df5117e 0x210c0f6801f01d2) (w 0xfc6538db710ba 0x6744458875052a 0x230200ac05b0002 0x22ca04dc88b1cb6)))) (q (q (q (w 0x16bc3eb8e211a06 0x25e44ca88b90746 0x1be43db80b5125e 0x1040be83230dee) (w 0xe7c04d885d1086 0x222c43a82951182 0x5402d8001033a 0x600380011162)) (q (w 0xb24498401588fa 0x1fc2b6827709be 0x12bc261805080b7 0x7bc2698b39014a) (w 0x141c02d879f0137 0x3ec23485030a0a 0xe5c14f839b0732 0x18440ee850d0f82))) (q (q (w 0x5540ce88691b4e 0x16e2f180011b2a 0x9dc1b980790465 0x2bc404d8795059a) (w 0x230426f80fb1672 0x2a643db83970b02 0x76c0ee80bd1242 0x22fc42e884305ee)) (q (w 0x16c45d88b51032 0x5470e8155033a 0x1a6c000833b0002 0x23443a405b8002) (w 0x1244186807280f3 0x7cc6bf8b3909a6 0xa7c48080fb0aba 0x77405e850d0f82)))))) (q (q (q (q (q (w 0x5544348da70c22 0x402d80151c3a 0x1ce0008d950bc6 0x1edc46085350361) (w 0x7740ed80bd0b02 0x55403988bf10ba 0x16c00080151c3a 0x267c00380010d36)) (q (w 0x8b420f40158002 0x23cc05a80a912fa 0x22ec04688691b4e 0x540008dd7018a) (w 0x2d4033405b8bc6 0x217442188f31316 0x11f40ce805b052a 0x60038001002a))) (q (q (w 0x10f428186f10b81 0x5604e80591802 0x16623985130aa1 0x1ac6758d3b1451) (w 0x27a4592405b83de 0x1dec399803a80cf 0x27402780151802 0x11342608b8e802b)) (q (w 0x248c4358b41080e 0x2a7c25584dc8077 0x15443c38799034a 0x22403f86b30e66) (w 0x258c37b86ff08d6 0x2c92027c39f12ce 0x1724597852b1806 0x1cec00e817a80e7)))) (q (q (q (w 0x185c1bf822b055a 0x26e27e84930c36 0x27844ca8adf0a06 0x5040a8814d0da6) (w 0x1f463a86f70df2 0x1e24460839f176a 0xb0454b87d700e6 0x20440c88bf0f2a)) (q (w 0x6741e980290be2 0x1e400085ad0aea 0x1f636484d280e7 0x1304690851d184e) (w 0x264c2038a151636 0x27649185c919e2 0x5040a8814d0135 0x1acc2d681a712c6))) (q (q (w 0xf8c37b89e10da6 0x2ee11580d68137 0xe14255873d0e3a 0x143c04d80870552) (w 0x27844ca86730a06 0xf8c37b86f9125e 0x21e1cf85ad09ce 0x19c43398b651bb9)) (q (w 0x1ad435989950dee 0x16c38d8c828137 0x3940f78013002a 0x2dac1a487b702f6) (w 0x6745b2833d154e 0xe7c40c88b50052 0x377200ac0fb0576 0xe04338867305ea))))) (q (q (q (q (w 0x1bdc37c892f132a 0x5440a68bc3002a 0x26c0d381a90282 0xafc15e82a50542) (w 0x1e24460839f010e 0x206445f88b3013a 0x1cc1e980290be2 0x16b42ba819d00f2)) (q (w 0x154200ac5f50002 0x2f543998b1b0a06 0x75c3b7833f0dfe 0x11bc217897680e7) (w 0x1c4439984090aa2 0x1bdc37f841509ae 0x1e64e583e501f6 0x2ca42a887670cb5))) (q (q (w 0x24a426f83a50a46 0x164c26a8742813b 0x27413c85a70183 0x137c03c82c50592) (w 0x15d4443862f1252 0x2214408887b0002 0x11e403f8d8910ae 0x2d5203cc87910ea)) (q (w 0x1e3c23c807900e6 0x21d4442885710f2 0x1ce00a85f50002 0x315c54b87e51635) (w 0x75a03cc7a3148e 0x14ac3e78c4712da 0xe5c1ce86830a06 0xc4c638409d8b92)))) (q (q (q (w 0x11c423c8c47144a 0x154428180668187 0x69c58581410186 0x7740d1833080cf) (w 0x30e4bf82f706a6 0x2174062c10502f5 0x3340a888190be6 0x30c4b181a700ce)) (q (w 0x1bfc35981730e66 0x15d404e83e30dee 0x1e42e485f50b5a 0x289c2958b1a80cf) (w 0x22cc3cb836300fe 0xa743b782d300ce 0xaec0398015033a 0x449185c9141e))) (q (q (w 0x19e00a819d07b2 0x16434e827d00c9 0x1ccc27483810142 0x1bfc0a8892f0d3e) (w 0x2644b186f70dfa 0x11e454b839f12ce 0x1e8c523890705ee 0x1960ce883310da)) (q (w 0x114c05084510aa1 0x136c255869f0e66 0x41437e86ff09be 0x9dc4e583e505be) (w 0x23a43d28c4506a6 0x2ea050c86f106e 0x9741be87190e76 0x2a7c28785710187))))))) (q (q (q (q (q (q (w 0x1ccc56f867100b2 0x1be437f89e1132a 0xe7c31789670dee 0x68c02740a18142) (w 0x2844bf8cc5017a 0x312027c19d00ca 0x24bc0268065829a 0x2f44c4839f0be6)) (q (w 0x210c46086f705ee 0x206445f804110ba 0x42738575009e 0x1a5c274807a809b) (w 0x18c1a586ef0d1a 0x1b42027c2c9058a 0x41403dc26902f6 0x13c4c489570143))) (q (q (w 0xb1404c8151029a 0x1e8c523890705ee 0x674473883310da 0x33744f7814a809f) (w 0x378c26940998d9a 0x2640bd8043082a 0x29b407d8103020a 0xbdc1a982c50592)) (q (w 0x21bc41b88e90f4a 0x300440740c58aea 0x134c20684a90162 0x1f3c064c4d7082a) (w 0x26c53f8b0b01f6 0x20343c682c50592 0x542fa85ad0002 0x26e3178073073e)))) (q (q (q (w 0x82c13d84d50131 0x169c2b7824d083a 0xd4c13c89571692 0xe7c317809b05ee) (w 0x13c0008575018a 0x1cc03385f5009a 0x262204dc5ad002a 0x33141a980bd0346)) (q (w 0x13c0ce809b12fe 0x1cc03385f5009a 0x19204dc5ad002a 0x2f44c485f302a2) (w 0x206442e88431182 0x15d4026804f0136 0x1cc00a85f50b5a 0x265429c404d80ce))) (q (q (w 0x13e37c84b7083a 0x3f45a485a704f2 0xe7c31782f71c22 0x237c43086bb00fe) (w 0x234c46e88b30f2e 0x2304160808680cb 0x17c440c87950f12 0x1cc0338065009a)) (q (w 0x5400084e70aea 0x1d640bc8bd4809b 0xcfc67889931636 0x1c5c05d40658b92) (w 0x30a033c3ff0e76 0x197402c8a9f09b6 0x1bfc4f0891f0e66 0x15d41f286f70df6))))) (q (q (q (q (w 0x21d443d800109ce 0x1ce442862f10f2 0x12744098a2919dd 0x55c02184d30952) (w 0x139c1b383a903de 0x302043c8871022 0x169c13c84df049a 0x154204dc62f1692)) (q (w 0x11ac0fb80bb89ba 0x1ec404381a7010a 0x40c0828101153e 0x1b7435b873101f6) (w 0x934123865b123e 0x27c2fa8029059e 0xe9415d881110f6 0x26c2f88887074e))) (q (q (w 0x194443862f00e6 0x221442b8d8910f2 0x16b42ba887b10ea 0x13400a85f50002) (w 0xa43b78c5680cb 0x1ce45f85f1067e 0x2fa45b68c1f17c9 0x17c401482dd0ede)) (q (w 0x50403981dd10ba 0x1a0c260839709fa 0x264c2038a151636 0x1ce49185c919e2) (w 0x22423a840b08dd 0x8ac39d817b09aa 0x13fc249842f0c3a 0x21e2d6850309fa)))) (q (q (q (w 0x12e413f8475098d 0x261c33989730aa2 0x1ccc1c08059010e 0x24bc38889e1132a) (w 0x1bfc0a08151029a 0x259c30286f70df2 0x3061cf82f70b5a 0x1dcc14180870ce9)) (q (w 0x24bc16787130eae 0x18c1a586ed0dd6 0xe7c17b85ad0496 0x18e0a681510282) (w 0x255c4c4827b0141 0x16b40a8814d00c6 0x1262031c0c105ee 0x1cf438e850f0456))) (q (q (w 0x11ac08181f70aa2 0x69c0d280850112 0x1bac34b87330eae 0x139c03180bf0dde) (w 0x241c41988e70b5a 0x22fc2f8886d05ee 0x143c26a806680c7 0x1ccc56f8059153e)) (q (w 0x1be437f89e1132a 0x19e31788630dee 0x22423584ab0175 0x6a407d80c8810f) (w 0x2a7c0a187cf010e 0x1af434c8733070a 0x9ec338877d0ef6 0xcf412582cf0506)))))) (q (q (q (q (q (w 0x18bc0338b6512ce 0x218c406886f073e 0x19e2d684e70aea 0x2412044cc010b21) (w 0x2240a082770d62 0x3ec3f383e90162 0x252463d8263045a 0xf9437b8173125e)) (q (w 0x33d2050c35305ee 0x16c2a888390a06 0x16e0f7807708d6 0x3ec26b840d04e1) (w 0xa6c6b8805b14da 0x5cc3998763153e 0x9141238baf0dc6 0xe5c1cd8399059e))) (q (q (w 0xbdc04f85f50aea 0x504474883706a6 0x26202dc1430fce 0x74123827b02f6) (w 0x24bc4a48c7b0702 0x16c1b086f702e6 0x16b42ba8151029a 0x23a441b835305ee)) (q (w 0x2414042807a80b7 0x1b7c34b86e9034e 0xb3c1238baf0dc6 0xe6c1cc8103020a) (w 0x28402d81dd1532 0x17d42d6883711d2 0xbdc01482dd013e 0x7dc26e405b86a6)))) (q (q (q (w 0x41426f856f00ef 0x169c0a8814d0416 0x255c4c48b4904f2 0x1ee1cf862f017a) (w 0x19c17b835300b6 0x19403980630be2 0x17d400a804d013e 0x35202dc5750002)) (q (w 0x41434384df0a26 0x27845a485a702a2 0xbdc1cf80bd1312 0x210c3c488c10dee) (w 0x22d440c804110ba 0x17d42ba806300b6 0x1340328073013e 0x13a02dc001002a))) (q (q (w 0x2d2413c85a70286 0xe7c31780bd1c22 0x237446f88610d76 0x194039805b11a6) (w 0x42738015009a 0x1052026ce1d002b 0x1cac0b98c7b01f6 0xf942958c010dee)) (q (w 0x13e08c819d0c0e 0x1b944a48d191969 0x1b34115861d0eb6 0x4c255817b0e7a) (w 0x14ac60084930e56 0x5440a68bc51ba2 0x20ac2d6819d0282 0x2a8c39540138232))))) (q (q (q (q (w 0xa7c3e0852b1802 0x13c00981dd03b6 0x46409a88691b4e 0x178c2ba8d950002) (w 0x4e0268015011a 0xfa42958d410111 0x8b407d87d7082a 0x24bc5d78c7b04c6)) (q (w 0x35a027c2f702e6 0x52c36f8755143a 0x1b1c36587170456 0xe642c0868d0a56) (w 0xd8416382cb072e 0x136c02786f707ca 0x217442182f71242 0x22fc68c802907a6))) (q (q (w 0x4c45d88b51032 0x42d684e70aea 0x26a009c04d002a 0x369c48080c1073e) (w 0x365441588e510d2 0x42ba847d0bc6 0x13e009804d002a 0x14b437c85f70409)) (q (w 0xe7c01483d30082 0x22ec3c488c11a32 0x13400a8013009e 0x2ea2009c0150676) (w 0x42b28a950e46 0x129c50d8300802b 0x4c00080150aca 0x2f845068c968027)))) (q (q (q (w 0xfcc4ba83431736 0x56000856500c2 0x264c2e082af1521 0x1b94197404d8b92) (w 0x186407d822d0eb6 0x10342b084d70b12 0x1f4c0588597167e 0x13444e862f008a)) (q (w 0x216417b8891102a 0x1724592404d90e2 0x33041858816809f 0x2eb43e982651802) (w 0x13c44e862f008a 0x1345be84f9093a 0x226c44888150002 0xd4438885905ee))) (q (q (w 0x6744e38029107e 0x205a026c013111e 0x12c417084d30952 0x10f44e3883f006a) (w 0x40ce804d086e 0x24c00082010026 0x308a009c0131116 0xd67008a311012)) (q (w 0x10f46e08ab70159 0x11f41e980350052 0x28c201ac0010026 0x5ba011cd9d0046) (w 0x380c3648c5b1a06 0x127427e802f09a6 0x8e0118c23080a 0xd40ce80010026)))))))) (q (q (q (q (q (w 0x10f40718a66809b 0x13fc27e8a411562 0x387202dc55713d2 0x7740db4063809a) (w 0x147c0f583670286 0xa7a032c0010a42 0x19e2d281dd0bc6 0x74c0f981db0239)) (q (w 0x21742c081dc80e7 0x156c0a0807300ce 0x7742d2405b80b6 0x19e0f583670286) (w 0x36fa039c9890629 0x135c20884d30952 0x30041a9807301f6 0x4009806703a6))) (q (q (w 0x9e42fb867080cf 0x230437c839f132a 0x22ec42e80410f12 0x18c032805b00ce) (w 0x13448580010026 0x5600a8035806a 0x295425189370151 0x540ba404d8aca)) (q (w 0x5600080350aca 0x8c0494035938e 0x540ce80010026 0x544458035107e) (w 0x560418013800e 0x109c61683531c29 0x2cfc4c9836716ae 0x428180130ad6)))) (q (q (q (w 0x8e00988f3002a 0x2c44798013063d 0x8e00980010046 0x67401180b91c91) (w 0x127400040238026 0xd459f8406806b 0x15ac00089230886 0x2cfc4f640358026)) (q (w 0x16e2b589230886 0x18e471882700ed 0xd4c02d807b1859 0x38c40418b5705ee) (w 0x447984271bca 0x8e00380230026 0x2a7c22984db0a2d 0x8c719405980b2))) (q (q (w 0x4c21340238026 0xf644da80ae80cb 0x4c71840678a56 0x85410b897480e7) (w 0x14ac2568dfb00ef 0x1d43df407b894e 0x1f7c0a1839d02fa 0x19a041c5e9033a)) (q (w 0x19e0ba807b0822 0x16040be80750f6d 0x19c041819d1786 0x6a2033c16d033a) (w 0x1d604384ab020a 0x69c08281030b85 0x209c02c8075047a 0xd4c2f48a9f11c6))))) (w 0x1ccc37b86b3073e 0x2cce110dfe 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150625511933514039327),(1,1805962143481282566),(2,1058472921126355058),(3,33),(4,8296436495377361965758123587502114),(5,123709689168029),(6,98967590600843),(7,1040451924137681010),(8,9187519000631897063538),(9,9150643533478849101855),(10,9150625497639460200479),(11,6490997545790706143284233966829600),(13,1581086),(15,14832844914),(16,1121525515335147634),(17,74961924220780944775077919),(18,1139547610426335346),(19,7121289984850552684678),(20,1425454),(23,1720455),(25,1121523314097201198),(26,5132063720829662184315949750837279),(27,309521584070535900715809177632),(29,626472622171607635956560248947),(30,869281600038428811),(31,9335137998015349604466),(32,792357796619728951528634564640),(34,309515236545769524621889232925),(35,131951194357894),(37,321026965525019457111936381779941646952060755439140870),(38,71032915284526946693070962),(39,76473708761182572816007283),(40,4462669911486872350414054800654482),(41,8892389102153331114141),(42,76170370280931170084716575),(43,124256760250451),(44,38882454477520054614305361263858024479),(45,626472622171603138956955967603),(46,1121523312889266344),(47,9298244509318241820877),(48,129208119640178),(49,4746393364304425531284703336808454),(50,9150625497639459684383),(51,2821372338700440267686052382262446118171795487),(52,1966267),(54,626470506329994801637519245342),(55,5132046387855723482102448450854967),(56,136355147202680),(57,9150625497639459176479),(59,986368592005087346),(60,23112760260770772417799782882279324776116856946719),(62,120960977617043),(64,86871082655759),(68,8670960626971457069210),(71,23112760260770772661238221772779503024629979996192),(72,710615365687965782955581202463),(74,1085497266796880017),(75,86871284777103),(77,11419330893280690195792429581101360963097230450720),(78,2821372338866350286621850630917256252188221472),(81,990912328102027411),(82,66498299497096350740406417),(83,123707273224246),(85,58491143578514248248106271646279278624),(88,121510733349021),(90,129208119345175),(91,111838699131638170830815282),(94,309521584070432314625576140826),(96,11802293822167368935827891598122790287963871852444646073696287),(99,309514329630138465305336471574),(101,9664061456),(104,3579439764158967585178246059538173872339894287),(109,37782510941178460310331418),(112,1787947744971800582),(116,139104395567159),(127,1139547611097522345),(135,139104932806770),(138,139103657795805),(139,1058472916696588402),(147,9187564043225441599641),(149,277331515939561726010708000802),(152,1062978719373975691),(162,981886983817388059),(165,767611684168065468537604784168),(167,14942272545964605792262),(182,120408737988662),(185,3383607),(186,1017933924792713330),(189,1823976541990764550),(190,2398346975798534291481),(194,3894532158230787802892022227140639),(195,5050916748228279694518374927663136),(196,127008761258150),(197,12214255663),(199,8671010166566150332530),(208,136904701657289),(214,10201473048),(219,16107618358),(221,131956831862838),(223,127558852468871),(225,16926990841650492131721241),(226,1135033564565086301),(227,136905372786869),(231,15436529718),(233,1013409982253522998),(234,1135039062123225181),(235,792358098593123057195991621664),(236,76473708761182573486997692),(237,299616248301339463385859964953),(238,299616248522722925113529073690),(239,299613227610234533879222730786),(244,123709823377561),(251,1841990940500246534),(252,1787984033285242952),(256,1085496718316494962),(260,128658296979510),(264,91819019944070),(265,94018043199622),(267,124804368777350),(271,92918531571846),(272,95117554827398),(274,126458535780552),(277,194620672491619),(282,1139547611097522389),(283,139104932995265),(286,19647258430245742634549270),(287,819750800968704134),(289,1139543211977171145),(296,126456051654710),(298,86446682253294318181933082),(301,1139543212648169641),(307,12482723887),(308,10994736874783114616842),(311,5132046387853694033956232042569760),(316,36574286156377732552253472),(323,284745856257174233466464870422),(329,1121528813870252205),(330,981886983951990811),(331,1445724207648178236),(370,16912449583),(371,66499000662538279307149450),(372,1085494517749325969),(381,11289920813158069854226),(383,9150296712870456139806),(385,1139543212648317146),(386,11806749441829015871520),(387,9150643533480057020530),(388,9187564043224904753297),(395,115461137539186),(401,309512515282083774287235506198),(402,66499000712079526019022982),(412,136904634400937),(413,16107962464),(414,11806479192865622130720),(416,940931153109499728499986358304),(418,37783212025555599678210098),(419,1121528813869998255),(427,8043645209524696244251),(432,11806461178467179749408),(434,9187564045425672847533),(435,1135012671697158205),(438,1581135),(444,9187523489386238115992),(445,139104932995119),(454,1121528814205984976),(455,76171514159228618242392179),(456,623997044324473767414258073715),(457,1020159315623764066093530308640),(471,309521584070576445756839034909),(474,128658297323616),(495,15033966688),(500,127007083249814),(501,9335174027361318961352),(503,12953534522),(505,129208119517298),(507,15053047625036465766440),(522,15503376519),(529,1966273),(530,37783174906860529969782809),(531,16644915320),(536,15503794326),(537,10670948406),(541,14094114963),(547,71032952232041246404968562),(553,1837523629186318408),(561,1134992873239355453),(564,29319845736435318991872026),(571,1080969470195408960),(575,1966239),(595,14698569842),(602,131956496613490),(611,33853944816845430664527916),(616,1035930179481075739),(620,127007686975511),(624,14942074387581001416719),(629,27808651527870649867649038),(631,4868318102952823195200553453092895),(662,614076294640027436117242904608),(663,623991300118846952941665255456),(664,27808651527870649867649046),(668,517249969361716922252418954640481151582236),(672,14698070130),(677,139104932405362),(682,4462669911486872341406305186078859),(690,129208120270962),(691,527426234951974958342899630214),(692,15436898419),(693,15705333875),(720,136905372598441),(723,37783211921949166198521888),(725,11437499269896189689875),(739,13429734148749316948012),(745,1058458625931321514),(748,120960977158258),(764,37783101264017565484982304),(766,1085496716571451537),(768,4665429634035850269335508341833760),(770,284745856294081232413839851546),(773,1139543212648186057),(777,1040455223813054579),(783,134705409843314),(788,134154512908402),(789,124258908258418),(795,14295441555),(796,139104933027954),(797,136905641074802),(799,139104664330354),(805,8301904116411758010391),(809,1135041810433212531),(816,86446239720617418101612566),(818,37781108803955435071840278),(828,139104395993248),(841,9335174026812368273522),(842,3449143),(843,3514655),(844,3547451),(845,16107913306),(854,9187564043225106022514),(857,3383583),(862,3547423),(864,277331515939561726010775109666),(868,120960977133715),(874,1121528812528042168),(884,3416379),(890,711649014735487006),(896,3547457),(898,9187564045425672822929),(911,1139547607003398258),(921,3514721),(934,72844901912760708811284618),(935,475416730533405106881914126350),(938,3416435),(942,136904701657257),(943,1085497268072161446),(948,284755830743754298146871984154),(951,9335137998015349252265),(952,127008761045127),(954,15436759240),(955,2398324453952576544793),(961,126458938499272),(962,94905288935630121780789279),(964,1135043453391888462),(989,10201333784),(997,11806208973589243494429),(1014,15638249682),(1037,80273610948686),(1046,1720343),(1047,8892389109850382352534),(1048,1085496717980836020),(1053,132503030833198),(1054,4685796223563058870448514441199730),(1057,1116998272918601785),(1058,1121528813869990002),(1060,9298240006267967611082),(1062,2398324453952106733582),(1064,1135044011469906035),(1077,1139543212648005808),(1118,9335174026812032729202),(1141,1917158),(1142,1966310),(1145,1966314),(1147,9298167939323516395550),(1153,9187564043226246914162),(1158,138554170458236),(1159,16108011694),(1160,792352958149339777467081490464),(1161,15436611648),(1164,10551947470165694996502),(1167,3449209),(1169,9335169526510470668403),(1170,596758433233301089616807788576),(1171,1058473471284658290),(1173,136905372475561),(1175,3383611),(1178,120960977551474),(1181,1085493969134780530),(1183,16108011627),(1188,11437526296992653131814),(1195,309514328670813196232205615135),(1196,1139543212648366288),(1200,1139543212648317130),(1202,8560329705972183711912),(1203,11806479192865622065184),(1207,9298280541963484291187),(1213,1032479775902164654429017956383),(1216,1917121),(1220,309519768837001462063827255318),(1222,15436824666),(1225,139103053766856),(1226,3416445),(1228,16107421726),(1230,12885827648),(1231,16107700288),(1232,19647221536763092773609498),(1237,9335174030110500823154),(1238,1062978720179241074),(1239,3416411),(1243,5050916748228279694518374927654944),(1246,15436333086),(1247,15704768542),(1251,12885426223),(1254,1139547610493149365),(1260,9187564043223227007144),(1262,792727004046802990),(1263,1139547609620979900),(1264,3383667),(1265,1445719259778662482),(1266,1445719259778662450),(1267,7084382987553988771984),(1268,139102919499930),(1269,130306826453197),(1274,1855518784631537696),(1277,9298275992726473170974),(1280,1116998272919207993),(1285,262473513392659557448776220682),(1286,129207784136843),(1287,8892393616199057277072),(1288,1121528813870227632),(1289,1139543212648317098),(1290,1139544862318485724),(1291,7084369466306188484638),(1295,139104060407989),(1300,132505379938449),(1302,15704719384),(1304,123709890977992),(1310,9150670557827942711496),(1313,121510196510920),(1314,1135044010866016371),(1316,1531950),(1317,139104932823221),(1318,132506252378321),(1319,15101173920),(1320,121510666264714),(1321,123617277192009961460531234),(1326,309512515282083774287235506190),(1329,1581102),(1332,1099007517198532722),(1333,139104597278893),(1334,16926990841650492131688462),(1335,1013393482733314071),(1336,626472622171607639805522198643),(1338,9003002016999626956948),(1340,1121528813870252208),(1346,1121528813870293106),(1354,1139539913509396685),(1361,15503401095),(1362,837756402579759239),(1364,986399382491603098),(1366,1121530463809020113),(1367,71032730754029767500349595),(1369,1121524415823773900),(1370,15906644173),(1378,1135044010866090099),(1379,136905574195431),(1381,1139547610761887858),(1382,9298280541963484373107),(1385,1711502556964552764),(1387,1121508470824583282),(1388,1139539913106604205),(1389,136904701190297),(1391,14020088512500852293692),(1393,1058466323049701515),(1394,119860996128883),(1395,1139540462795399282),(1396,1062978719844090060),(1398,1139540463198052466),(1399,1085496717980950733),(1400,139103053611165),(1402,869298643206905995),(1408,15705260122),(1409,123709756645490),(1413,10551803340134145040398),(1419,136904768495769),(1420,1058472916629209118),(1421,1139543212648267957),(1422,1085496717980688557),(1424,1135044009322422387),(1433,1085493969134690418),(1434,1666456664415027250),(1436,127008224387187),(1440,1139543212648112304),(1446,1414190210337841178),(1451,15704965174),(1453,105557411676206),(1456,14020088505352482938909),(1461,122105197422654854925770786),(1462,819754099772031030),(1464,86446239720557494717898774),(1469,126035128903319903525101618),(1470,120960977551507),(1471,1044962122311000233),(1474,1139535512979595432),(1477,10551947455322220896270),(1480,616564261504849560192244039702),(1482,9150670557827942441133),(1483,1008921229120831632),(1489,8523413684433464967302),(1493,136905574195410),(1494,544759813427198308464242081834),(1499,1121528813870399654),(1500,1121528814205796553),(1501,8634089656823047585906),(1502,129207784546474),(1505,837756402579128347),(1508,15436783730),(1510,9187577556224219463794),(1512,864777994169081871),(1515,810742502202261534),(1517,9298244509318241452204),(1518,9335174030111239102689),(1520,1058473471284396146),(1522,1139539913509036205),(1523,1085495068646342832),(1524,1139543212648366256),(1526,1139547610761625714),(1534,1085496717980590253),(1536,1058466873409249419),(1539,123709823656093),(1541,1085494518957547689),(1545,1884353),(1546,9298244509318174744777),(1548,1121528814205984944),(1550,139104932921525),(1552,10603585566),(1553,132506252443860),(1555,66499000698567076326113426),(1556,1139544862318485692),(1557,1884334),(1558,16913350780),(1564,129206643695786),(1566,1121523315976298665),(1567,819741997224288271),(1569,1581110),(1575,8707921672960638042284),(1578,9298240006267967209642),(1583,136905372393641),(1584,124806650757288),(1585,98967590600871),(1587,14697947250),(1593,136903225057464),(1595,1008926727081164914),(1596,1040418382992457758),(1600,98967590625448),(1601,98967590600782),(1606,75264524642109965081100456),(1610,623978001565770236149292228686),(1615,777516413555760094553181634604),(1618,2398328957001978265617),(1619,1916975),(1621,9335137998013873062076),(1622,16912736380),(1625,1058470171944280203),(1627,123617129618052973334986786),(1629,1666447868389384290),(1632,1085496717511073962),(1644,1121528813869989997),(1649,1139543212648169648),(1650,1062978719844090065),(1651,9187518995683692052594),(1656,1085497268072161425),(1657,1085494517279621265),(1660,123709823328401),(1665,132506251927705),(1666,1121528813870096557),(1668,16913399932),(1670,1884207),(1671,139104932503705),(1676,1966127),(1679,9335137998015349203089),(1684,136905372786872),(1696,986374640459890766),(1697,136901345615986),(1699,1116992768381034553),(1706,626472622171535567917967384691),(1707,616566986052654815771297906832),(1709,98967926169768),(1710,124257364500594),(1711,1139535513248047272),(1713,128658297012282),(1715,74962293205176722878677106),(1717,9335137998015349399721),(1718,1116976276981882958),(1721,1134992874514653262),(1722,1053963273782337650),(1725,1121530463137849554),(1728,76473450479738993033724076),(1729,9298140900131283918875),(1733,9335137993614417010803),(1734,11585046203638290464813),(1735,1302574),(1736,8043618171438351753274),(1737,131956831895610),(1744,15436873824),(1745,16913318012),(1746,1035907084434268175),(1753,126458938392776),(1754,11879669806),(1755,1499182),(1756,981871590654828571),(1758,136355549855864),(1759,9298240006262598221958),(1768,1139531116342124698),(1772,15705358519),(1775,76473450479738993235148974),(1776,15436562490),(1778,15705309280),(1779,126456119361560),(1780,7084401006901038776476),(1784,15436759249),(1786,1425515),(1790,7859263322892843270280),(1793,990912328639283339),(1799,127008291520662),(1800,96718677800160054364004384),(1806,16107651130),(1808,1135026959375114318),(1809,616566985868164850988013240472),(1816,15704997946),(1817,15705047104),(1820,16644882552),(1833,132506252435616),(1834,1139543211641364653),(1838,623997044324473749823011897524),(1840,16107372568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2557794 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x35cc5b085b11341 0x1d60ce87d71786 0x8f203dc0ab0bb1 0x1ec0a08d4109b2) (w 0x1ccc02c88b900ea 0x384437c86ff132a 0xd4c0338c2d073e 0x4039816d094e)) (q (w 0x5403280230026 0x4c47980131bca 0x4c7194023800e 0x147c01a40238046) (w 0x28c201ac0230002 0x8c000851f182a 0x2dec3ef40598026 0x77431786f90286))) (q (q (w 0x2d5c61682f706c2 0xd41b384271c62 0x30b201ac0150026 0x29bc02d8e311312) (w 0xd40e98d031402 0x5400980230002 0x5600988f300b2 0xd628f8d751845)) (q (w 0x30545dd8a311845 0x540118013006a 0x38cc00988f30002 0x29c2000c0070026) (w 0x73c000856907a6 0x5600088eb0002 0x13d455283250781 0xec4358a0f1452)))) (q (q (q (w 0x3782011c5c919c6 0x27430040358002 0xb5c16e80791b42 0xcac0ce80230576) (w 0x4c400a80e9152a 0x17242dd830314e2 0x42b48a1304ca 0x9bc71c4023806a)) (q (w 0x14ac58d8c8105ae 0x29c450983030046 0x5407480010ad2 0x23b200ac00111d6) (w 0x5600a80238002 0x1c041e982510081 0x2b7c2d3877d06a6 0x38e43178d0d0052))) (q (q (w 0xee6f08da3073e 0x26a02ccd0d1b6d 0x208c43280c106a6 0x16e1cf85ed11c2) (w 0xbdc2bc81731291 0x22dc42e852d0dee 0x71402c805b0082 0x3684317839f0076)) (q (w 0x46f08da31c72 0xee01185f5002a 0x560008015121a 0x166000803b00e1) (w 0x10740828b7b00c5 0x169c37c8151029a 0x2f413c80371312 0x82417b83531c22))))) (q (q (q (q (w 0xe7c02c862f1bb2 0x401d8d63002a 0x56000803b076a 0x1ef201dc0011c71) (w 0x294202cc7dd1a06 0x17240ec86830486 0x5fc6e8405b84e6 0x155c1e084c119ca)) (q (w 0x45450a8b1b009e 0x25845fe867900b6 0x15a42e48a711426 0x46d180150002) (w 0x13c00088ea809f 0xf82027c00111da 0x18e2e2805b852e 0x1961ae8de71401))) (q (q (w 0x5dc5a681550a71 0x122c20e8203098e 0x265448f85570cb6 0x15c4227855b125e) (w 0x1be437d8503096e 0xcf42d3805b0dee 0x151c0ce8065006e 0xe7c31785ad0bea)) (q (w 0x1804105812a80cb 0x26543388673089e 0x18bc2fa89670df2 0x19e1ad8359073e) (w 0x12413d88b51415 0x13440d383851b4a 0x1af434c819d1a1a 0x19c40fe877d00e3)))) (q (q (q (w 0x16b430685c50abe 0xd6c1ac839f0c5e 0x83c30c40738576 0x113c14186c1041a) (w 0x1d6c3be86710ce6 0x19c039848b00e2 0x18bc2d685f5033a 0x13c01a8065073e)) (q (w 0xd6c1ac8001002a 0x77c12a40678076 0x122c5a6820d05ea 0x155c26883830cb6) (w 0x113c359892f123e 0x12dc37b86fb0a06 0xdc19e85a700b6 0xe7c0328d0300ce))) (q (q (w 0x67401d862f006a 0x23ac02780150002 0xf4c0dd403b8002 0x1964878dbd06a6) (w 0x1ca40aa81430a31 0x107426381f9169a 0x24bc48f865b0bee 0x1bdc37d8571089e)) (q (w 0xcf42d3805b096e 0xe7c49f8065006e 0xec6de862f1b26 0x400a8547009e) (w 0xee0008912802b 0x182c51e4015802a 0x19663b804f8b92 0x19e08a8aed1845)))))) (q (q (q (q (q (w 0x318430f8df104b5 0xc0c00f8b1b142a 0x944421407191d6 0x2e54038407386a6) (w 0x23ac68685c90052 0x19a038c001002a 0x1c401140678b92 0x192011c0011b46)) (q (w 0x2b9c04a8065894e 0x34342e480670052 0x54011800111d6 0x46d1800111da) (w 0x25ec37c80408047 0x5402a839f07a6 0xd44c6815508d2 0x8c3368001038a))) (q (q (w 0x340c2f687d680cf 0xbec0be8a6f00b2 0x1b3c36c82690436 0x12406880e10006) (w 0x1e141c2820d019e 0xc8c37b8019125e 0xf4c039833d14ba 0x26340aa80671b42)) (q (w 0x38e468680550b5a 0x19b400a800111d6 0x17d401a8023073e 0x2b4a001c00111da) (w 0xbc42ec86290a06 0x129c11e83310282 0x6407d85408033 0x1bdc0b9839f02da)))) (q (q (q (w 0x1cc19e86f9132a 0x8c0018e3907a6 0x30ac0008015006a 0x6003803b0002) (w 0x256433186451451 0xb744e68c8c8007 0xa4c53c82e913b2 0x8d451440158b2a)) (q (w 0x17346314015802a 0x2f844188ae90eba 0x662ca80210aca 0x2b5a011c5a10d59) (w 0x183430785cb0b3e 0xee16e8a29006b 0x13f2024c5c91595 0x134a02ccacd12de))) (q (q (w 0x3502033cac70ca6 0x1c62ca8059037e 0x2f0a039c84909fd 0x3a03ac1410112) (w 0xa24435400f8802 0x1e66ef8a131b02 0x1ee25386391755 0x1654001856b0029)) (q (w 0x30642eb8b6c802b 0x34a41a3837906de 0x3062041c59501fe 0xe7c1a4862d00c6) (w 0x21bc6948ac7068e 0x19a436a87ec80c7 0x8b42498b90810b 0x10c42c484cf01f6))))) (q (q (q (q (w 0x37a2043c59b081a 0x132c2e886670306 0x19144ef89e9093a 0x2264c9840707d6) (w 0x85a046ca950342 0xbc26286c91c06 0xbe24e8d7b09a6 0xbe0178ab31489)) (q (w 0x27ac49a83091aad 0x1654673805f07b2 0x15940078025094e 0x12fc2a1400f82ea) (w 0x134c2ad8a4f0016 0x42005c0fb0c96 0x394a008c4a71606 0x302c223402583fe))) (q (q (w 0x13457784070b2e 0xf240148ca70aca 0x19c2026c3c70846 0x1ba44ca83a11b1a) (w 0x6a453686b5196e 0xf4089881a80bf 0x10dc1328bac807b 0x1f5c29489811982)) (q (w 0x248c3c488c1075e 0xbdc45f80fb1c1e 0x2da049c3c710ba 0x17c35a873d0eaa) (w 0xf202fc2f70352 0x7c42fe8e0f014a 0xf61758cf30162 0x2c434b80750349)))) (q (q (q (w 0xbac19a8cf30dc6 0x1f5c02f80810556 0x15d43c488c1075e 0xbdc45f8819116a) (w 0x108c04983c710ba 0x329c6fa819d009a 0xb401340758052 0x21ac6aa83ed0ebe)) (q (w 0x35ac6418d5f1c1e 0x248c07485c914e2 0x1340148ca700ea 0xf241e3885d0846) (w 0x206c02181f6804f 0x134c22284a908a6 0x40c0828e0f082a 0xb640c88b501f6))) (q (q (w 0x17c3eb803d0101 0x6743c488c1008a 0x22fc40c88b50aea 0xf61e3885d05ee) (w 0x44c6aa823f0ebd 0x35ac7078c831abe 0x248c07485c914e2 0xa46fa8ca7007a)) (q (w 0x137c26d802d0846 0x21740138d6d117e 0x21d41e4804d078e 0x184c603402786da) (w 0x1eec0ed8bc3005b 0x217445f88b3004a 0x1340138423078e 0x9e1f7836d033a))))))) (q (q (q (q (q (q (w 0x1a541c382a70669 0x2dc435a86b70dd2 0x6742f8829510ea 0x14401c8af4807b) (w 0x159c6fe84bf1036 0x14c203863701ea 0xe1a01cc4d303e2 0x12c27586ef0552)) (q (w 0x124c01c87d70a16 0x41459c841509a6 0x1edc01e80fb0206 0x22c414a82f703b6) (w 0x21d440c885d117e 0x17c468c8ca7116a 0x9c0ce83c70052 0x15c29840398792))) (q (q (w 0xfc01e8e2105e2 0x22c414a8565016a 0x17c468c8ca710ba 0xf1c01c8a63033a) (w 0x10e1ef8039804e 0xf4005864b0cf1 0x10c62182f714c6 0x22021c423004e)) (q (w 0x171c304874b0b1a 0x19cc22485c5050a 0x265448f84ed0cde 0x198435a86b7135e) (w 0x2c01681451b22 0xb6c03788870c5e 0x38c42f485f10052 0x21dc43a885710f2)))) (q (q (q (w 0x10c43d8811110a 0x9c1e384230bea 0x12d419d40098072 0xf7c00289808017) (w 0x2601380390012 0x306459082eb172d 0x9e11b85b7071a 0x101c508874d1981)) (q (w 0x13e43eb849d1802 0x22d44598027008a 0x217417b88c11032 0x21445668875078e) (w 0xb464a4027846e 0x17c46538027004a 0x6741e3802912ca 0x108c4958595046e))) (q (q (w 0x1eda012c3c90012 0xbdc01e8101162e 0xf1c2f8887510ba 0x108c2ca802514c6) (w 0x80400c40258012 0xa4013cca70033 0xb416d8844805b 0x1c00480250846)) (q (w 0x12a421d40099826 0x124c59a8a0c804b 0x1bd421e84f909fe 0x12a403e402d804a) (w 0x26004801a8073 0xa200dcaa30059 0xb5c014402d84d6 0x10e14e82ec807b))))) (q (q (q (q (w 0xa2022c29d07b1 0xa744f3404b856a 0x14614e8aae809b 0x3232029c29d1745) (w 0xa746274057853a 0x1be14e807880bf 0xa203accb30051 0x1dc40144079987a)) (q (w 0x24e5f2802880fb 0x20f204acb7f0051 0xd1c0144099853a 0x2760c780288137) (w 0x15204fc3910051 0x4c40144055853a 0x2963b780288143 0xa2041c0830051))) (q (q (w 0xec014406380c6 0x2400089bc8053 0x23dc00385a68077 0xea054c807073e) (w 0x28a4027403b9b1e 0x17245738065094e 0xee686803a809f 0x70a032c5f90c09)) (q (w 0x1bdc1c940ab86a2 0x131c4978d8c815b 0x2b649780ac815f 0x2de1cb86471851) (w 0x2d041c0803d1ab6 0x172450983eb04ca 0x89420340b995de 0x36d45a040bb90a2)))) (q (q (q (w 0x2bbc2e48a1307d6 0x15a4577803b0176 0x2448940bb91da 0x368c0568784817b) (w 0x36844de898d038a 0xec6f082f7017a 0x23b42b480bb0606 0xe5c61440bb800e)) (q (w 0x356c05b83e2817f 0x2d0437b82bb007a 0x284c05c83eb125e 0x2ea01ecaef0b92) (w 0xc5c04240b79b1e 0x20ec6da8c611982 0xa463b8339006a 0xcac5e48175094e))) (q (q (w 0xa601d88ed016e 0x1ad419e832d0349 0x2b44bd83830df2 0x43c6d181c5073e) (w 0x26f4014898d02aa 0x246d089131bc2 0x1c01d80b71b1e 0xf418140299a1a)) (q (w 0x13045568ce4807b 0x36cc3ba8c23044a 0xbdc01e88510f06 0xec05e8de10ad2) (w 0xf6686802911da 0x14ba024c9ab0091 0x140c5dc82bb0b8a 0x2ccc49d8db3006a)))))) (q (q (q (q (q (w 0xa401e80490012 0xa6003803b11da 0x2401480131331 0x27ec05440359b1e) (w 0x23c1de8bd68077 0x1fcc40280e9014a 0x2784281801a807b 0xdc37b85a705fe)) (q (w 0x27ec01d8e11073e 0x201450b803d100e 0x1fec17b87f30656 0x9941f4882e8037) (w 0x24bc4a48381045a 0x1bdc07d8db902e6 0xe743e5828703ba 0x201450b801b0f92))) (q (q (w 0x1c17b87f30656 0x14d4052806c8037 0x113c057403b81d2 0x169c37b84b709ca) (w 0x38441cf803700b6 0x1ea401d880713f6 0x20142fa85ad1a06 0x86464f403785ee)) (q (w 0x5ec36686d10296 0x5cc4978949003a 0x77437b8149028e 0x1f241ce87cb050e) (w 0x20142ba85ad006e 0x6c00382f70fd2 0x201450b87f10fe6 0x2401480130656)))) (q (q (q (w 0x346400dcd8f006a 0x244e3801a803b 0x18b405f8380806b 0x27844a48619054e) (w 0x75c37b8173125e 0x1bc2b088bf05ee 0x742f88875006a 0xa9c4a4401d8036)) (q (w 0xe7c0b9892f0702 0x2402088c10dee 0x6c17b85f10656 0xdc2f888be806f) (w 0x17c401a8875003a 0x140c2d3401b8036 0x6e003801a803b 0x240098d8f1631))) (q (q (w 0x26201ac01b0052 0x15941f98061022e 0x4c58c8035006f 0x6c19580290012) (w 0x2404680288027 0x244ce401b8026 0x19142be8ae4806b 0x225a01dc6670cd2)) (q (w 0x398201ac009006a 0x343c0aa82f70156 0x4c02e869b1c3a 0xa400980790052) (w 0xd400d89990126 0x6e1958009008a 0x4c00480870111 0x1044019403d8052))))) (q (q (q (q (w 0x28c56c821718c2 0x10dc0508a1f05ce 0x11401e85cf0a4e 0xcac00480130052) (w 0x35ea01ec01b0ac2 0x191c59c8a4b1486 0x13bc0be81ac8083 0x19fc5788397028a)) (q (w 0x10420085cf143e 0xa400986471a1e 0x29ac25f8d7a8083 0x12659c84070c8a) (w 0x244417b862d13c9 0x115422c8e1d14d6 0x174401685c10092 0x1262b080290026))) (q (q (w 0xbdc0558adb1cc1 0xa434d8e1d02aa 0xd2401d406d8026 0x1040368c610092) (w 0x2402280290026 0xf400d80350656 0x30744ec401b9332 0x6c2ca80e9014a)) (q (w 0x4c1958009008a 0xee23f801b8052 0x2fa4001804d1a51 0x363c01d859501d2) (w 0xa400980090036 0x255c3e94003800e 0x29d41a486650162 0x199c6df80fb01b2)))) (q (q (q (w 0x101c03a807d1c1e 0x342470e899905ee 0x101c32480070676 0x12c640858b0312) (w 0x99402f8d8f00f2 0x4c0048c550bba 0x84200dc0290006 0x2b3402c8039141a)) (q (w 0x16545db85850062 0xa400180130036 0x14403e82128037 0x1cc4248b7d141a) (w 0x6c5778437177a 0x85a00dc0030052 0x6a018c0251546 0xa40098003005e))) (q (q (w 0x25bc56684f88073 0x10940188e608077 0x342470e899f1332 0xc01480091b1e) (w 0x1da2018c01b0142 0x38744cf82f7073e 0x124c27f81411a12 0x2401889eb08c2)) (q (w 0x10dc00d85610006 0x10dc01d8d190072 0xc01480130072 0x13bc0aa80648037) (w 0x267c4cc81d5030a 0x2434d833b1a12 0xc66c780031c3a 0xe668c80070036)))))))) (q (q (q (q (q (q (q (w 0x13240cc80b30329 0x26c563809f14f2 0xee4288acd080e 0x165401d84051489) (w 0x14240c38367072e 0x1fc423481410012 0x21c401c80130052 0x21e428488750012)) (q (w 0x6c43b8003110e 0xd5c06d403b9b1e 0x223c44e888d1116 0x291201ec0090fe6) (w 0x1f1c020c595024e 0xe44038d830156 0xf401d82f70052 0x12600980030036))) (q (q (w 0x1fe421280410f71 0x14628489b68097 0x24bc37b83050cd1 0x12c02887fb0f0a) (w 0x6c001803d0092 0x4c01480390b2a 0x1c6c7803b05ee 0x2b6c1b789d88077)) (q (w 0x25bc269403d9a52 0xec00182e48093 0x22cc71089b68097 0x12c4e382670be2) (w 0xc00980290012 0x1c01d80390036 0x10f42e9802e8037 0x94551822100ea)))) (q (q (q (w 0x363c4cc84251cc2 0x342468c899f005a 0x4c001801b1c3a 0xc2016c0090052) (w 0xe3a016c02d1a32 0x1654149836505c6 0xc0148013005a 0xba00dc0070036)) (q (w 0x11c03a80a1156a 0x151c3dd80251546 0x38746848999084a 0x6c00180130052) (w 0x140c67c402d806a 0x1dcc16683410f2a 0x398449786050dee 0x10943c281550bc6))) (q (q (w 0x34244cc839f09de 0xc70e82f70d36 0xb401a80130036 0x11fc1958009008a) (w 0x1fc4168a6c805b 0x158466c8344805f 0xde4711836704ae 0xbc3f981e903c6)) (q (w 0x2274445879105ee 0x18b4195800910e2 0x156c522896f158e 0x155c2458d290692) (w 0xa42ca8003158a 0xbe00d802d0026 0xac2aa8097043d 0x16e42db84f913ba))))) (q (q (q (q (w 0x1e412980330406 0xd9460c805d007a 0x122c0048e5d0136 0xc8452284c90aae) (w 0x25bc2ad8ac71a52 0x165400d8003158a 0x1140148013005a 0x32b2015c0090656)) (q (w 0x95c60c85c500b6 0x7a40f1837906ce 0x156c1a4802f0056 0x2b1c562862d1a52) (w 0xcac004802d0b2a 0x4c00d80030052 0x2744464003800e 0x223c44e8477018e))) (q (q (w 0xa4001809c8037 0x24448c402b8656 0xac005869b1a12 0x4c34980090036) (w 0x31e470e80b50656 0x346401480030b5a 0x2c01b8d8f0017 0x2e19580290006)) (q (w 0x4c00580110009 0x2e00380030052 0x18ec20384210045 0x845e689271062) (w 0xc2b2800b0b2a 0xe19580290026 0xc4df400b91e6 0x466c780090002)))) (q (q (q (w 0x460088003194d 0x43a009c0ff00ad 0xc475401b80f6 0x27643238ac68043) (w 0xcac2b58013012a 0x442ca80e90006 0x2c010801b0016 0x294c1fb401b8022)) (q (w 0x388c09780668053 0x16546948be7038e 0x13240f7819a8057 0x27c5228d0500d6) (w 0xb62ca8041158e 0x94016896f184d 0x840088425145a 0x26fc00d8c2d0016))) (q (q (w 0xc71880091c66 0x26dc5808503001e 0x38cc6f28e3100a2 0xc1958009185a) (w 0x44010801b0016 0xc65380071b1e 0x156c04d802a801f 0x2f6a015c56b159a)) (q (w 0x329c01589030136 0x840088595001e 0xcac001800b0036 0x36dc3f740038012) (w 0x2e00480010006 0x34646db8003036d 0xc0048b5a801f 0x1fdc2f8800a8023)))))) (q (q (q (q (q (w 0x73a000c0090002 0x2e6868db70006 0x6e0018db710ad 0xc0048db70105) (w 0x36dc0314021801e 0xc00d80110042 0x244e34011801e 0x6e000800b0022)) (q (w 0x2c008837b001d 0x1c46b940218002 0x217445988c1136e 0x6c01080550be2) (w 0xc004801104ce 0x86007800b0002 0x3c422809b001d 0x40078021004e))) (q (q (w 0xd244fa40218016 0xe745858d290d66 0x215c0538c3f0f9e 0x3c001800910b2) (w 0x175c4ec40098022 0x16544e68c5f17ba 0x3ec65280ca804f 0x25bc245834909a6)) (q (w 0x4456685571a52 0x2c0108009004e 0x2600d800f0002 0x245428a4d0045) (w 0x3c00580010042 0x2c2f880108013 0x1c00487f70002 0x10ca004cd8f0003)))) (q (q (q (w 0x400180090be2 0x2001c3c50003 0x1a400040099492 0x3e1d680008017) (w 0x2008c26d0001 0xec4000401b84ea 0x8e1e680008043 0x2013c3d10001)) (q (w 0x2b8c000402b8716 0xbe5c28000805b 0x2018cb1d0001 0x395400040339aba) (w 0xd668680088003 0x196c32e841d0051 0xd4c37b876306c2 0xde08185aa8053))) (q (q (w 0xd4442682a30665 0x9341f240398202 0xa631780288077 0x22022cca70011) (w 0x1bdc00b40479842 0x12e0d485f10d66 0x23a028c9231c1d 0x1acc5c587d70042)) (q (w 0x22fc00b88b10dee 0x3ec02885f10006 0x271c00480030096 0x11c01a80030012) (w 0x18b44924017808a 0x862e48c291956 0x840078d1f1905 0x20445f884319e2))))) (q (q (q (q (w 0x2400b808b17a2 0x3a402380350006 0x30e2007c0450b92 0x362c63984070056) (w 0x198c021804d0c8a 0x30641c68595002a 0x3a42e4800f0026 0xd402280030012)) (q (w 0x22007c0091a32 0x3e00780138316 0x17341b282911221 0x19a402083490022) (w 0x1a5437b80390f6e 0x17c42ca86b70d66 0x6a407d80488023 0xc4e380090022))) (q (q (w 0xc4e340118012 0xafc01440158012 0xf6c0d4874f0d66 0x196a00bc819116a) (w 0x247c37b80290076 0x72010c6b70d66 0x10dc55484ff08c6 0x764608e0f0802)) (q (w 0x2dac24989e307c9 0x14242d383a509a6 0x1cec681822b1166 0x22c45c5814f0fae) (w 0x16b42ba8009003a 0x1e244608819116a 0x1edc01081a70282 0x5c07d8101020a)))) (q (q (q (w 0x23046a38789117e 0x542f888b51032 0xd42ba80090022 0x308400585f5001e) (w 0x1c1401e40118012 0xaac15287770f6e 0xd4001888b1a32 0x44004808b0102)) (q (w 0x134c1158cba802b 0xccc27080fb0e76 0x1bdc0b989e1006e 0xc445884307ca) (w 0x22c40c85ad0aea 0x543c482ab054a 0x4400780350116 0x1140048c210012))) (q (q (w 0x9c00380230026 0x18401981208007 0x28a45cb40078aca 0xac12d860b0b82) (w 0x1a0c630863f0c3e 0x7c58d8001142a 0xc2e4804f0606 0xc1f980068003)) (q (w 0x329c01180091a1a 0x2fb2003c0270012 0x152c38f802f0ba2 0x3e00380031a86) (w 0x129c012802d00ed 0x1e001800718ce 0x3e001800f1179 0x2008c003007d))))))) (q (q (q (w 0x1c0058011001e 0x343400180188003 0x19ba007c0090016 0x17c445988c11c42) (w 0x8b419a86df132a 0xbc42e2859917c2 0x18ac4d6862d001a 0x133400d8a69060e)) (q (w 0xcc07d80531ace 0xc4004806107e6 0x2c00380030aca 0x240c5800f0002) (w 0xd2000c023006a 0x40018007000a 0x8a 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h55 h59 h95 h97 h103 h107 h108 h114
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2557794 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3977,(R u1 Z14 1),(R u1 Z14 1)⟩,Z823,(R u98 Z1735 98),Z2897⟩,⟨⟨Z310,Z4061,Z310,Z310⟩,(R u18 Z1087 18),Z2052,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z518,Z4164,Z518,Z518⟩,Z1268,(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨Z702,(R (R Z1469 u31 31) u61 61),Z2630,Z3895⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4000,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z902 82),(R u98 Z1826 98),Z2948⟩,⟨⟨Z377,Z4083,Z377,Z377⟩,(R u55 Z1133 55),(R u107 Z2094 107),Z3412⟩,⟨Z559,(R u82 Z1329 82),Z2359,Z3735⟩,⟨Z726,Z1509,Z2691,Z3915⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4020,(R Z191 u66 66),(R Z191 u66 66)⟩,Z967,(R (R Z1900 u97 97) u103 103),Z2998⟩,⟨⟨Z404,(R Z4113 u103 103),Z404,Z404⟩,Z1190,(R u98 Z2151 98),Z3489⟩,⟨Z618,(R u95 Z1379 95),Z2379,Z3795⟩,⟨Z783,Z1547,(R (R Z2750 u119 119) u125 125),Z3936⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4041,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1012 82),(R u98 Z1948 98),Z3112⟩,⟨⟨(R u65 Z446 65),Z4141,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1223,Z2241,Z3575⟩,⟨Z651,Z1426,Z2488,Z3854⟩,⟨Z805,(R (R Z1629 u31 31) u64 64),(R u63 (R u55 Z2811 55) 63),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3981,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R u1 Z833 1) 18),Z1746,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z318,Z4065,Z318,Z318⟩,(R u82 Z1103 82),Z2056,Z3319⟩,⟨Z539,Z1280,Z2332,Z3635⟩,⟨Z713,(R u95 Z1474 95),(R (R Z2645 u119 119) u123 123),Z3899⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z910 82),(R u98 Z1838 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z385,Z4093,Z385,Z385⟩,(R u55 Z1145 55),(R u107 Z2103 107),Z3437⟩,⟨Z593,Z1337,Z2364,Z3745⟩,⟨(R (R Z749 u31 31) u47 47),Z1516,(R Z2697 u114 114),Z3919⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4026,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z974 18),(R u34 Z1911 34),Z3007⟩,⟨⟨(R u1 Z411 1),Z4128,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1199,(R u98 Z2163 98),Z3496⟩,⟨Z626,Z1394,Z2448,Z3816⟩,⟨Z787,(R u127 (R u95 Z1588 95) 127),Z2781,Z3940⟩⟩,⟨⟨⟨Z281,Z4046,Z281,Z281⟩,Z1046,(R u55 Z1961 55),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4151,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1227,(R (R Z2297 u47 47) u61 61),Z3591⟩,⟨Z657,Z1430,(R (R Z2538 u97 97) u114 114),Z3861⟩,⟨Z810,(R u95 Z1635 95),(R u63 (R u55 Z2820 55) 63),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3985,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R u65 Z859 65) 82),(R u107 Z1792 107),(R Z2911 u128 128)⟩,⟨⟨Z331,Z4071,Z331,Z331⟩,(R u82 Z1114 82),(R Z2060 u103 103),Z3327⟩,⟨(R u107 Z545 107),Z1288,Z2342,Z3680⟩,⟨Z718,(R u95 Z1484 95),Z2656,Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,Z940,Z1854,Z2968⟩,⟨⟨Z393,(R Z4104 u103 103),Z393,Z393⟩,(R u95 Z1160 95),Z2117,Z3456⟩,⟨Z599,(R (R Z1364 u31 31) u59 59),Z2369,Z3760⟩,⟨(R u95 Z762 95),Z1536,(R u55 Z2704 55),Z3924⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4031,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z997 82),(R u34 Z1923 34),(R Z3015 u114 114)⟩,⟨⟨(R u1 Z421 1),Z4132,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1211,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3524⟩,⟨Z632,Z1400,(R (R Z2459 u47 47) u64 64),Z3830⟩,⟨Z791,(R u127 (R u95 Z1595 95) 127),Z2788,Z3945⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4050,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1064,Z2011,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z489,Z4156,Z489,Z489⟩,Z1235,Z2307,Z3596⟩,⟨Z667,Z1437,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨Z815,(R Z1658 u128 128),(R u63 (R u55 Z2826 55) 63),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3993 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z890 18),(R u34 Z1811 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z350 u103 103),Z4076,(R Z350 u103 103),(R Z350 u103 103)⟩,(R u82 Z1121 82),(R Z2086 u43 43),Z3339⟩,⟨(R u107 Z554 107),(R u82 Z1319 82),Z2351,Z3703⟩,⟨Z722,Z1501,Z2680,Z3910⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,Z961,Z1887,Z2992⟩,⟨⟨Z400,(R Z4109 u103 103),Z400,Z400⟩,(R Z1178 u119 119),(R u34 Z2131 34),Z3464⟩,⟨(R Z614 u108 108),Z1369,Z2375,Z3765⟩,⟨Z779,Z1541,Z2733,Z3930⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4035,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1008 82),(R u98 Z1938 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4137,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1216,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3559⟩,⟨Z645,Z1407,(R (R Z2483 u108 108) u111 111),Z3840⟩,⟨Z795,(R u95 Z1600 95),Z2795,Z3951⟩⟩,⟨⟨⟨Z302,Z4056,Z302,Z302⟩,Z1076,Z2020,Z3221⟩,⟨⟨(R Z510 u66 66),Z4160,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1251,(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨Z694,Z1441,(R u55 Z2601 55),Z3876⟩,⟨Z819,(R u34 (R u1 Z1669 1) 34),(R u55 Z2863 55),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3978,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z824,(R u98 Z1736 98),Z2898⟩,⟨⟨Z314,Z4062,Z314,Z314⟩,(R u18 Z1089 18),Z2053,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z524,Z4165,Z524,Z524⟩,Z1271,Z2329,Z3620⟩,⟨Z703,(R (R Z1470 u31 31) u61 61),Z2636,Z3896⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4005,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z903 82),(R u98 Z1828 98),Z2958⟩,⟨⟨Z380,Z4085,Z380,Z380⟩,(R u55 Z1136 55),Z2096,Z3417⟩,⟨Z565,(R u82 Z1331 82),Z2361,Z3737⟩,⟨Z735,Z1510,Z2692,Z3916⟩⟩,⟨⟨⟨Z194,(R Z4022 u103 103),Z194,Z194⟩,Z969,(R (R Z1901 u97 97) u103 103),Z3001⟩,⟨⟨Z405,Z4124,Z405,Z405⟩,Z1191,(R u98 Z2152 98),Z3491⟩,⟨Z621,Z1381,Z2380,Z3799⟩,⟨Z784,Z1548,(R (R Z2752 u119 119) u125 125),Z3937⟩⟩,⟨⟨⟨Z244,Z4042,Z244,Z244⟩,Z1021,(R u98 Z1949 98),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1224,Z2242,Z3578⟩,⟨Z652,Z1427,Z2511,Z3858⟩,⟨Z807,(R (R Z1630 u31 31) u64 64),(R u63 (R u55 Z2814 55) 63),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3982,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z836 1) 18),Z1753,(R Z2908 u119 119)⟩,⟨⟨Z320,(R Z4067 u103 103),Z320,Z320⟩,(R u82 Z1107 82),Z2057,Z3321⟩,⟨(R u107 Z542 107),Z1282,Z2333,Z3637⟩,⟨Z714,(R u95 Z1475 95),(R (R Z2646 u119 119) u123 123),Z3900⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4009,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z386,Z4095,Z386,Z386⟩,(R u55 Z1148 55),(R u107 Z2106 107),Z3439⟩,⟨Z594,Z1341,Z2365,Z3756⟩,⟨(R (R Z750 u31 31) u47 47),Z1525,(R Z2699 u114 114),Z3921⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4028,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z981 18),(R u34 Z1916 34),Z3010⟩,⟨⟨(R u1 Z414 1),Z4129,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1200,(R Z2166 u108 108),Z3498⟩,⟨Z628,Z1395,Z2453,Z3817⟩,⟨Z788,(R u127 (R u95 Z1589 95) 127),Z2782,Z3942⟩⟩,⟨⟨⟨Z287,Z4047,Z287,Z287⟩,Z1053,(R u55 Z1968 55),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,Z1228,(R (R Z2299 u47 47) u61 61),Z3593⟩,⟨Z659,Z1432,(R (R Z2539 u97 97) u114 114),Z3863⟩,⟨Z812,(R u95 Z1638 95),(R u63 (R u55 Z2821 55) 63),Z3962⟩⟩⟩,⟨⟨⟨⟨Z88,Z3986,Z88,Z88⟩,(R u82 (R u65 Z862 65) 82),(R (R Z1795 u97 97) u103 103),Z2912⟩,⟨⟨Z332,Z4073,Z332,Z332⟩,(R u82 Z1115 82),Z2064,Z3328⟩,⟨(R u107 Z547 107),(R u18 Z1297 18),Z2343,Z3684⟩,⟨Z719,(R u95 Z1485 95),Z2670,Z3904⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,Z950,Z1866,Z2969⟩,⟨⟨Z394,(R Z4105 u103 103),Z394,Z394⟩,(R u95 Z1163 95),(R u34 Z2122 34),Z3460⟩,⟨Z605,(R (R Z1366 u31 31) u59 59),Z2370,Z3762⟩,⟨(R Z772 u111 111),Z1538,Z2710,Z3925⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4032,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z998 82),(R u98 Z1932 98),(R Z3016 u114 114)⟩,⟨⟨(R u1 Z423 1),Z4133,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1212,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3536⟩,⟨Z633,Z1401,(R (R Z2460 u47 47) u64 64),Z3833⟩,⟨Z792,(R u127 (R u95 Z1597 95) 127),Z2789,Z3946⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4051,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1065,Z2013,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z497,Z4157,Z497,Z497⟩,Z1239,Z2309,Z3602⟩,⟨Z668,Z1438,(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨Z816,(R u34 (R u1 Z1663 1) 34),(R u55 Z2829 55),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3994 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z894 18),(R u34 Z1812 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z351 u103 103),Z4077,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1126,(R Z2088 u43 43),Z3341⟩,⟨(R u107 Z556 107),(R u82 Z1323 82),Z2356,Z3704⟩,⟨Z723,Z1502,Z2681,Z3912⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,Z962,Z1888,Z2994⟩,⟨⟨Z401,(R Z4110 u103 103),Z401,Z401⟩,Z1182,(R u34 Z2135 34),Z3465⟩,⟨(R Z615 u108 108),Z1370,Z2376,Z3773⟩,⟨Z780,Z1542,(R (R Z2747 u119 119) u125 125),Z3931⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4036,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1009 82),(R u98 Z1942 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4138,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1217,Z2235,Z3560⟩,⟨Z646,Z1412,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3841⟩,⟨Z796,Z1606,(R Z2804 u114 114),Z3952⟩⟩,⟨⟨⟨Z305,Z4057,Z305,Z305⟩,(R u18 Z1077 18),Z2029,Z3223⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,Z1259,(R Z2324 u111 111),Z3616⟩,⟨Z695,Z1442,(R u55 Z2607 55),Z3878⟩,⟨Z820,(R u34 Z1719 34),(R u55 Z2865 55),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3979,(R u65 Z24 65),(R u65 Z24 65)⟩,Z826,(R u98 Z1739 98),Z2904⟩,⟨⟨Z315,Z4063,Z315,Z315⟩,(R u18 Z1094 18),Z2054,Z3317⟩,⟨⟨Z529,Z4166,Z529,Z529⟩,Z1274,Z2330,Z3632⟩,⟨Z705,(R (R Z1471 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3897⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z906 82),(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z382,Z4087,Z382,Z382⟩,(R u55 Z1139 55),Z2097,Z3424⟩,⟨Z588,(R u82 Z1332 82),Z2362,Z3739⟩,⟨(R (R Z747 u31 31) u47 47),Z1513,Z2693,Z3917⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4024,(R u1 Z195 1),(R u1 Z195 1)⟩,Z970,Z1905,Z3003⟩,⟨⟨Z406,Z4125,Z406,Z406⟩,Z1196,(R u98 Z2160 98),Z3493⟩,⟨Z622,(R u95 Z1384 95),Z2381,Z3800⟩,⟨Z785,(R u127 (R u95 Z1583 95) 127),Z2753,Z3938⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4044,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1023,(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4145,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1225,Z2243,Z3579⟩,⟨Z653,Z1428,Z2525,Z3859⟩,⟨Z808,(R (R Z1631 u31 31) u64 64),(R u63 (R u55 Z2815 55) 63),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3983,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R u1 Z838 1) 18),(R u107 Z1780 107),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z328,Z4069,Z328,Z328⟩,(R u82 Z1109 82),(R Z2058 u103 103),Z3323⟩,⟨Z543,Z1286,Z2339,Z3639⟩,⟨Z715,Z1478,Z2647,Z3901⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R u65 Z128 65),(R u65 Z128 65)⟩,Z917,(R Z1850 u108 108),Z2965⟩,⟨⟨Z389,Z4099,Z389,Z389⟩,(R Z1150 u31 31),Z2109,Z3445⟩,⟨Z596,Z1344,Z2367,Z3758⟩,⟨(R u95 Z756 95),Z1533,Z2700,Z3922⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4029,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z983 18),(R u34 Z1918 34),(R Z3012 u114 114)⟩,⟨⟨(R u1 Z417 1),Z4130,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,(R u107 Z2211 107),Z3505⟩,⟨Z630,Z1398,(R (R Z2456 u47 47) u64 64),Z3823⟩,⟨Z789,(R u127 (R u95 Z1592 95) 127),Z2783,Z3943⟩⟩,⟨⟨⟨Z288,Z4048,Z288,Z288⟩,Z1058,(R u55 Z1974 55),Z3177⟩,⟨⟨(R Z484 u2 2),Z4154,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1229,(R (R Z2300 u47 47) u61 61),Z3594⟩,⟨Z664,Z1433,(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨Z813,(R u95 Z1640 95),(R u63 (R u55 Z2823 55) 63),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3987,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z864 65) 82),Z1799,Z2922⟩,⟨⟨Z334,Z4074,Z334,Z334⟩,(R u82 Z1119 82),Z2070,Z3333⟩,⟨(R u107 Z548 107),(R u18 Z1299 18),Z2344,Z3686⟩,⟨Z720,(R Z1498 u125 125),Z2678,(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z172,Z4014,Z172,Z172⟩,Z952,Z1867,Z2990⟩,⟨⟨Z395,(R Z4106 u103 103),Z395,Z395⟩,(R u95 Z1166 95),(R u34 Z2125 34),Z3462⟩,⟨Z612,(R (R Z1367 u31 31) u59 59),Z2371,Z3763⟩,⟨Z777,Z1539,(R u55 Z2716 55),Z3926⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4033,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1000 82),(R u98 Z1936 98),(R Z3017 u114 114)⟩,⟨⟨(R u1 Z424 1),Z4135,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1214,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3546⟩,⟨Z634,Z1403,Z2476,Z3835⟩,⟨Z793,(R u127 (R u95 Z1598 95) 127),Z2793,Z3947⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4053 u103 103),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1069,Z2016,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z498,Z4158,Z498,Z498⟩,Z1242,Z2311,Z3613⟩,⟨Z670,Z1439,Z2594,Z3874⟩,⟨Z817,(R u34 (R u1 Z1666 1) 34),Z2859,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3997,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R Z352 u103 103),Z4078,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1129,(R u107 Z2091 107),Z3372⟩,⟨(R u107 Z557 107),(R u82 Z1325 82),Z2357,Z3706⟩,⟨Z724,Z1503,Z2682,Z3913⟩⟩,⟨⟨⟨Z187,Z4018,Z187,Z187⟩,Z963,Z1898,Z2995⟩,⟨⟨Z402,(R Z4111 u103 103),Z402,Z402⟩,Z1184,(R u34 Z2137 34),Z3467⟩,⟨(R Z616 u108 108),(R u95 Z1372 95),Z2377,Z3774⟩,⟨Z781,Z1545,(R (R Z2748 u119 119) u125 125),Z3934⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4038 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1010 82),(R u98 Z1943 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4139,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1218,Z2236,Z3572⟩,⟨Z648,Z1413,(R (R Z2485 u111 111) u128 128),Z3848⟩,⟨Z797,Z1617,(R Z2805 u114 114),Z3955⟩⟩,⟨⟨⟨Z308,Z4059,Z308,Z308⟩,(R u18 Z1082 18),Z2031,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z513,Z4162,Z513,Z513⟩,Z1260,(R (R Z2325 u111 111) u125 125),Z3617⟩,⟨Z699,Z1447,Z2623,Z3879⟩,⟨Z821,(R u34 Z1723 34),(R u55 Z2866 55),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,Z830,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z317,Z4064,Z317,Z317⟩,(R u18 Z1095 18),Z2055,Z3318⟩,⟨⟨(R Z536 u43 43),Z4167,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1277,Z2331,Z3633⟩,⟨Z709,(R (R Z1473 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3898⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4007,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z907 82),(R u98 Z1837 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z383,Z4091,Z383,Z383⟩,(R u55 Z1142 55),(R u107 Z2102 107),Z3432⟩,⟨Z590,(R u82 Z1334 82),Z2363,Z3741⟩,⟨(R (R Z748 u31 31) u47 47),Z1515,(R Z2696 u114 114),Z3918⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4025,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z971 18),(R u34 Z1906 34),Z3004⟩,⟨⟨(R u1 Z408 1),Z4127,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1197,(R u98 Z2161 98),Z3495⟩,⟨Z624,(R Z1391 u123 123),Z2435,Z3813⟩,⟨Z786,(R u127 (R u95 Z1586 95) 127),Z2776,Z3939⟩⟩,⟨⟨⟨Z275,Z4045,Z275,Z275⟩,Z1038,Z1955,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1226,Z2276,Z3589⟩,⟨Z654,Z1429,(R (R Z2537 u97 97) u114 114),Z3860⟩,⟨Z809,(R u95 Z1633 95),(R u63 (R u55 Z2817 55) 63),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z840 1) 18),(R u107 Z1781 107),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z329,Z4070,Z329,Z329⟩,(R u82 Z1113 82),(R Z2059 u103 103),Z3325⟩,⟨Z544,Z1287,Z2341,Z3641⟩,⟨Z716,Z1481,Z2655,Z3902⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,Z922,Z1852,Z2966⟩,⟨⟨Z391,Z4101,Z391,Z391⟩,(R u95 Z1157 95),(R Z2115 u97 97),Z3452⟩,⟨Z597,(R (R Z1363 u31 31) u59 59),Z2368,Z3759⟩,⟨Z761,Z1535,(R u55 Z2703 55),Z3923⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4030,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z985 18),(R u34 Z1922 34),(R Z3013 u114 114)⟩,⟨⟨(R u1 Z420 1),Z4131,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1205,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3521⟩,⟨Z631,Z1399,(R (R Z2458 u47 47) u64 64),Z3824⟩,⟨Z790,(R u127 (R u95 Z1594 95) 127),Z2787,Z3944⟩⟩,⟨⟨⟨Z293,Z4049,Z293,Z293⟩,Z1059,(R Z1980 u47 47),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z486,Z4155,Z486,Z486⟩,Z1230,(R (R Z2302 u47 47) u61 61),Z3595⟩,⟨Z665,Z1436,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨Z814,Z1644,(R u63 (R u55 Z2824 55) 63),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3988,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z348 u103 103),Z4075,(R Z348 u103 103),(R Z348 u103 103)⟩,(R u82 Z1120 82),Z2083,Z3337⟩,⟨(R u107 Z551 107),(R u82 Z1316 82),Z2345,Z3697⟩,⟨Z721,Z1500,Z2679,Z3909⟩⟩,⟨⟨⟨Z176,Z4015,Z176,Z176⟩,Z953,Z1886,Z2991⟩,⟨⟨Z399,(R Z4108 u103 103),Z399,Z399⟩,(R u95 Z1169 95),(R u34 Z2128 34),Z3463⟩,⟨(R Z613 u108 108),(R u95 Z1368 95),Z2374,Z3764⟩,⟨Z778,Z1540,Z2732,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4034,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1007 82),(R u98 Z1937 98),Z3071⟩,⟨⟨(R u1 Z426 1),Z4136,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1215,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3553⟩,⟨Z643,Z1404,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3837⟩,⟨Z794,(R u127 (R u95 Z1599 95) 127),Z2794,(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z300,Z4055,Z300,Z300⟩,Z1070,Z2019,Z3220⟩,⟨⟨(R Z509 u66 66),Z4159,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1248,Z2320,Z3614⟩,⟨Z671,Z1440,(R u55 Z2595 55),Z3875⟩,⟨Z818,(R u34 (R u1 Z1668 1) 34),(R u55 Z2860 55),(R Z3969 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3998,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z901 82),(R u34 Z1815 34),Z2946⟩,⟨⟨Z353,(R Z4079 u103 103),Z353,Z353⟩,Z1132,(R u107 Z2093 107),Z3395⟩,⟨(R u107 Z558 107),(R u82 Z1328 82),Z2358,Z3733⟩,⟨Z725,Z1504,Z2690,Z3914⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4019,(R Z190 u66 66),(R Z190 u66 66)⟩,Z964,(R (R Z1899 u97 97) u103 103),Z2997⟩,⟨⟨Z403,(R Z4112 u103 103),Z403,Z403⟩,Z1187,(R u98 Z2148 98),Z3488⟩,⟨(R Z617 u108 108),(R u95 Z1373 95),Z2378,Z3794⟩,⟨Z782,Z1546,(R Z2749 u119 119),Z3935⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4040,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1011 82),(R u98 Z1944 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4140,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1222,Z2240,Z3574⟩,⟨Z650,Z1424,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3849⟩,⟨Z804,(R (R Z1628 u31 31) u64 64),(R u63 (R u55 Z2808 55) 63),Z3956⟩⟩,⟨⟨⟨Z309,Z4060,Z309,Z309⟩,(R u18 Z1083 18),Z2051,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z517,Z4163,Z517,Z517⟩,Z1265,(R (R Z2326 u111 111) u125 125),Z3618⟩,⟨Z700,Z1464,Z2624,Z3881⟩,⟨Z822,(R u34 (R Z1729 u2 2) 34),(R u55 Z2869 55),Z3976⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
