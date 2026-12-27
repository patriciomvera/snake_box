import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 155655) (lf 495421800352890894) (lf 68725987057741) (lf 3318163)) (node (lf 43433863536651) (lf 35738222026781) (lf 1117024664621465768) (lf 126454307012636)) (node (lf 32437673615379) (lf 120410416455883) (lf 133605831098546) (lf 524346)) (node (lf 1859747) (lf 1728595) (lf 139104597409980) (lf 128657893703776))) (node (node (lf 4764917767) (lf 63225878454323) (lf 4722803383716452892704) (lf 3219847)) (node (lf 7674638256168252850312) (lf 576496490458251296) (lf 68727060930667) (lf 827422)) (node (lf 86322065875085) (lf 7315497035) (lf 136905641074869) (lf 14630469696)) (node (lf 127004935774343) (lf 16443416787) (lf 8658034801) (lf 131957099724906))) (node (node (lf 92919001391241) (lf 16443187381) (lf 827491) (lf 133050571571216)) (node (lf 7748434236364146507923) (lf 56630687883271) (lf 7584211051) (lf 704547)) (node (lf 1318945) (lf 114363102478478) (lf 4722911483303528562776) (lf 16241279043)) (node (lf 15637881001) (lf 53332287348821) (lf 3178789) (lf 15637881001))) (node (node (lf 13624270987) (lf 12416524441) (lf 127008761233574) (lf 131951596797976)) (node (lf 31338296188951) (lf 3837319128084159971336) (lf 132506990739632) (lf 16912449571)) (node (lf 53330676293657) (lf 132505178595529) (lf 8255332411) (lf 15435874390)) (node (lf 11879686315) (lf 4501428942933745877018) (lf 3350935) (lf 11879686315)))) (node (node (node (lf 1335431) (lf 35737416622097) (lf 6510338127) (lf 3342691)) (node (lf 113809185431691) (lf 68723839311925) (lf 1925227) (lf 136349911810076)) (node (lf 50031738740763) (lf 120410282221707) (lf 68727329415253) (lf 14630469690)) (node (lf 1482915) (lf 102158438020455122562727954) (lf 1056863) (lf 138553498501216))) (node (node (lf 10134610055) (lf 16308920467) (lf 15101198496) (lf 10939924496)) (node (lf 3422740499) (lf 680003) (lf 132507057873069) (lf 16241279006)) (node (lf 720662262378037388) (lf 13758980237) (lf 1135041812513849524) (lf 15704342592)) (node (lf 3288670247) (lf 65426915254355) (lf 8657969217) (lf 133057014022256))) (node (node (lf 1138699) (lf 12416606375) (lf 1892455) (lf 10200793112)) (node (lf 117108525703317) (lf 127007486189767) (lf 7449960551) (lf 15033720928)) (node (lf 53328528793629) (lf 53331750412365) (lf 136905641238713) (lf 119860592590926)) (node (lf 32438747504683) (lf 53332287348761) (lf 3309861) (lf 32438747504683))) (node (node (lf 7453250302387237781643) (lf 136901614182553) (lf 108807456308923179341512744) (lf 10469228572)) (node (lf 720660063086346376) (lf 15638077641) (lf 1085497268139327664) (lf 548910)) (node (lf 123705863938193) (lf 132505178595473) (lf 2072701) (lf 16643981398)) (node (lf 12685025453) (lf 14698561738) (lf 3260741) (lf 12685025453)))) (node (node (node (lf 89070240874630) (lf 62126769446929) (lf 6376087583) (lf 3342701)) (node (lf 2951695242168969052172) (lf 139100905906333) (lf 4501501008774590709802) (lf 376862)) (node (lf 119857237680274) (lf 129206509461643) (lf 139104933028083) (lf 15704342586)) (node (lf 98967590600866) (lf 133605361344659) (lf 974959) (lf 16241279077))) (node (node (lf 13355901063) (lf 4094074931) (lf 63229100089443) (lf 9664225296)) (node (lf 10403094675) (lf 1679561) (lf 139104396091597) (lf 1335342)) (node (lf 846764701413179532) (lf 44535523139655) (lf 8121147479) (lf 16912449600)) (node (lf 3825606697) (lf 65426915254295) (lf 3195139) (lf 138554706460786))) (node (node (lf 2885902347) (lf 101167016493206) (lf 4353927053985891008550) (lf 10201071640)) (node (lf 47830836387863) (lf 113263121064070) (lf 7449927727) (lf 15704342563)) (node (lf 35736342749201) (lf 62127843434513) (lf 136905574121656) (lf 128656685744206)) (node (lf 58827831861259) (lf 66526963769369) (lf 3260711) (lf 58827831861259))) (node (node (lf 112710479126669) (lf 67623924883483) (lf 132506789404841) (lf 10469457948)) (node (lf 828750302635262088) (lf 1663051) (lf 4501537041969656250418) (lf 15033172014)) (node (lf 1335331) (lf 132506252353737) (lf 4722929499901061201980) (lf 126458467762266)) (node (lf 15906349229) (lf 120410617757850) (lf 3342663) (lf 15906349229)))) (node (node (node (lf 1543626759) (lf 131953275011240) (lf 1843297) (lf 3277173)) (node (lf 6493974569610265067656) (lf 35738222010401) (lf 129758144512170) (lf 13825064990)) (node (lf 33537051025421) (lf 1053962173263995018) (lf 139104664576181) (lf 16912449594)) (node (lf 10846892702916925472774) (lf 1744981) (lf 8658067577) (lf 131956831289446))) (node (node (lf 84122371432583) (lf 12416622771) (lf 133606435250403) (lf 123154966773776)) (node (lf 14161207443) (lf 1630279) (lf 1135039063399416012) (lf 1335360)) (node (lf 423355959239458838) (lf 4058707078016750108686) (lf 2039929) (lf 15033172035)) (node (lf 15637749927) (lf 4353854988144777773126) (lf 3326211) (lf 15637749927))) (node (node (lf 11476770955) (lf 66524816023577) (lf 127008828350631) (lf 119856968712216)) (node (lf 10268893331) (lf 5436416071) (lf 132507057856721) (lf 16241279011)) (node (lf 35736342732817) (lf 123709085573325) (lf 8389615707) (lf 138552290541646)) (node (lf 1417261) (lf 51133398212635) (lf 3309875) (lf 1417261))) (node (node (lf 43432789811215) (lf 549471593488007194) (lf 136905372803241) (lf 10469687324)) (node (lf 32437673631771) (lf 58829979607051) (lf 133605898215603) (lf 16107044910)) (node (lf 811043) (lf 8855446076609906966728) (lf 139104597409980) (lf 136354072559706)) (node (lf 61026184060943) (lf 53332555816989) (lf 3342667) (lf 61026184060943))))) (node (node (node (node (lf 9518817198302440800262) (lf 1450033) (lf 68725987057693) (lf 3162467)) (node (lf 25840603750407) (lf 68723839311931) (lf 1080992019110232232) (lf 128653330300956)) (node (lf 50029859659795) (lf 129206509478091) (lf 2007157) (lf 548922)) (node (lf 10773348927599370633250) (lf 50033618231379) (lf 1056891) (lf 131956428636256))) (node (node (lf 9597689991) (lf 11289920812058490978322) (lf 1843408) (lf 83572547584016)) (node (lf 7674638256168252833928) (lf 576496490189815840) (lf 110016824881924623227781164) (lf 15435874334)) (node (lf 103914386186389) (lf 6241787981) (lf 139104664330421) (lf 15033172032)) (node (lf 15503515783) (lf 14295916693) (lf 8658034785) (lf 133056611369066))) (node (node (lf 110511187435657) (lf 16443220149) (lf 860261) (lf 136349106503696)) (node (lf 86321931657363) (lf 98530627489893313900199942) (lf 7584211047) (lf 1335382)) (node (lf 18144022470681) (lf 114363102445710) (lf 4722911483303528562744) (lf 16643981379)) (node (lf 15637749897) (lf 66526426882133) (lf 3195173) (lf 15637749897))) (node (node (lf 11476885643) (lf 16711622825) (lf 1908841) (lf 133051108442136)) (node (lf 48929945346057) (lf 14027399367) (lf 1085497268139327664) (lf 16912769148)) (node (lf 53330676293649) (lf 114912858284177) (lf 8255266907) (lf 15704342614)) (node (lf 12684992683) (lf 4501428942933745811482) (lf 3178821) (lf 12684992683)))) (node (node (node (lf 1204363) (lf 62126769446959) (lf 6510338079) (lf 3211625)) (node (lf 113809185431687) (lf 68723839311901) (lf 4501501009324950700106) (lf 138548935098396)) (node (lf 120407060603027) (lf 129206375243915) (lf 112434528969722038816768052) (lf 15033172026)) (node (lf 1417385) (lf 133605361361107) (lf 1007735) (lf 15435874405))) (node (node (lf 11208351879) (lf 1089970077883973778) (lf 15101198496) (lf 9664053264)) (node (lf 5570224147) (lf 811075) (lf 139104127639757) (lf 16643981342)) (node (lf 846764701413228692) (lf 15906513101) (lf 1135043461982617780) (lf 16107044928)) (node (lf 3825541159) (lf 48934106587159) (lf 8657838145) (lf 136355548954736))) (node (node (lf 1812062219) (lf 1515687) (lf 65427854647335) (lf 10939990040)) (node (lf 954862087519248530) (lf 113812943986823) (lf 7449960527) (lf 1335397)) (node (lf 18144022437905) (lf 53331750412361) (lf 16712106216) (lf 123159127523406)) (node (lf 58827831877675) (lf 66526426882121) (lf 3326245) (lf 58827831877675))) (node (node (lf 86321394720907) (lf 33539064422427) (lf 108807751488355205353373736) (lf 10469269532)) (node (lf 828750302635278484) (lf 14027399305) (lf 1990771) (lf 13825065006)) (node (lf 123705863905425) (lf 132506252353741) (lf 68727732084829) (lf 16912449622)) (node (lf 11879686285) (lf 120410617757850) (lf 3293509) (lf 11879686285)))) (node (node (node (lf 1105927) (lf 132503030833297) (lf 6376054863) (lf 3211631)) (node (lf 2951695242168969052168) (lf 103915929829532) (lf 130307900334283) (lf 475166)) (node (lf 119857237680266) (lf 129207314768011) (lf 136905641320661) (lf 16107044922)) (node (lf 1368103) (lf 119860996235410) (lf 974943) (lf 16643981413))) (node (node (lf 13356032135) (lf 7852171315) (lf 106993846205060452603936802) (lf 113259361976336)) (node (lf 14161191059) (lf 1745097) (lf 139104396091565) (lf 475171)) (node (lf 18144022454295) (lf 4058707078566841499718) (lf 7986896999) (lf 13825065027)) (node (lf 7046897705) (lf 47834326425623) (lf 3227907) (lf 138555109113976))) (node (node (lf 5033385995) (lf 1515577) (lf 128108608643271) (lf 10201096216)) (node (lf 47830836371475) (lf 126457260597382) (lf 7449731119) (lf 15704809578)) (node (lf 53328528793617) (lf 62128917192781) (lf 16712007864) (lf 131955220676686)) (node (lf 90068884478223274941366282) (lf 1794139) (lf 3309863) (lf 90068884478223274941366282))) (node (node (lf 918828891648401546) (lf 549472143847866410) (lf 136904835915977) (lf 10469507100)) (node (lf 1269787) (lf 50033081294923) (lf 134706483716307) (lf 827438)) (node (lf 319523) (lf 123709085524113) (lf 4722929499900524331068) (lf 128657491050586)) (node (lf 15906218125) (lf 53332555817045) (lf 3162443) (lf 15906218125)))) (node (node (node (lf 2617368583) (lf 131953275011216) (lf 4722803383716721393744) (lf 3309941)) (node (lf 7674566190327676371080) (lf 35738221944865) (lf 129758144315562) (lf 704542)) (node (lf 51131384569883) (lf 1679437) (lf 134706483601589) (lf 548928)) (node (lf 10847144904496058220550) (lf 5973385299) (lf 8658067569) (lf 133056342933606))) (node (node (lf 92918464454791) (lf 12685058227) (lf 128658297348258) (lf 126453501706256)) (node (lf 12013756563) (lf 47834058006599) (lf 1080994218401956012) (lf 1335363)) (node (lf 423355959239458830) (lf 114912858300615) (lf 66528440393785) (lf 15435874371)) (node (lf 12416589993) (lf 4353854988144777773078) (lf 3350935) (lf 12416589993))) (node (node (lf 13624254603) (lf 11511308765289616048152) (lf 127558852821190) (lf 123155503644696)) (node (lf 10268893319) (lf 5973286983) (lf 132507057856689) (lf 16241680498)) (node (lf 53330676293661) (lf 132505178595533) (lf 8389615675) (lf 14630469718)) (node (lf 3288703019) (lf 67626206978075) (lf 3326259) (lf 3288703019))) (node (node (lf 43433863553039) (lf 1548349) (lf 132506789159081) (lf 119857237147676)) (node (lf 50029859676187) (lf 99739700883462732043010058) (lf 134156727894226) (lf 16241279022)) (node (lf 1368227) (lf 8265082710607389065360) (lf 16980541628) (lf 138553095848026)) (node (lf 495422350444281894) (lf 68725718605853) (lf 3162451) (lf 495422350444281894))))) (node (node (node (node (lf 1138823) (lf 35737416622125) (lf 6510338139) (lf 3228003)) (node (lf 43432789794823) (lf 68723570860085) (lf 1117020816129196200) (lf 131951865233436)) (node (lf 32437673615371) (lf 113813212455051) (lf 68727597867123) (lf 13825065018)) (node (lf 1384611) (lf 63228026216531) (lf 1056887) (lf 133055940280416))) (node (node (lf 11208302727) (lf 16308936883) (lf 15101198496) (lf 85771570872336)) (node (lf 1204243) (lf 581699) (lf 139104396091627) (lf 15704342558)) (node (lf 103914654638229) (lf 14027432139) (lf 1135043461982863540) (lf 827456)) (node (lf 1035920284480454790) (lf 16443416725) (lf 8658034753) (lf 136355146301546))) (node (node (lf 110512261243017) (lf 16443154581) (lf 893029) (lf 138548129792016)) (node (lf 99516339626131) (lf 98531217785703672605851654) (lf 7584211023) (lf 14630469667)) (node (lf 18144022470673) (lf 113813011087502) (lf 4722911483303528431672) (lf 16912449603)) (node (lf 8560118009301034123400) (lf 53332287348809) (lf 3227941) (lf 8560118009301034123400))) (node (node (lf 13624369291) (lf 16711622809) (lf 66528037642343) (lf 136349643374616)) (node (lf 48932092846103) (lf 15638012103) (lf 132506990543024) (lf 475182)) (node (lf 88521223381137) (lf 132506252353743) (lf 8255266875) (lf 16107044950)) (node (lf 11611234445) (lf 4501428942383386017818) (lf 3195205) (lf 11611234445)))) (node (node (node (lf 1335435) (lf 62125695688721) (lf 6376087639) (lf 3309929)) (node (lf 79174434898054) (lf 95509714816837451367415836) (lf 4501501009324950700074) (lf 286750)) (node (lf 120407060603019) (lf 129207314800843) (lf 112434676543674628493180980) (lf 827450)) (node (lf 1482921) (lf 120410819158163) (lf 1007727) (lf 15704342629))) (node (node (lf 13355835527) (lf 1482805) (lf 15101198496) (lf 9664151568)) (node (lf 3422773267) (lf 630857) (lf 139104127639725) (lf 16912449566)) (node (lf 846764701413228684) (lf 15906480269) (lf 8121147507) (lf 16241279040)) (node (lf 2751782921) (lf 52232775721031) (lf 3162371) (lf 138554572243056))) (node (node (lf 2885804043) (lf 1466535) (lf 4353927054535982596166) (lf 10200924184)) (node (lf 1237015) (lf 127007083520135) (lf 7449960495) (lf 15435874339)) (node (lf 35736342749209) (lf 62128917192783) (lf 136905574121656) (lf 13825253454)) (node (lf 32438747488267) (lf 66526426882073) (lf 3162407) (lf 32438747488267))) (node (node (lf 112709673787531) (lf 67624059232299) (lf 136905372803303) (lf 10940022812)) (node (lf 828746454143238280) (lf 15638012041) (lf 65428660052019) (lf 704558)) (node (lf 88521156264080) (lf 123709085556881) (lf 4722929499901061333084) (lf 123159932829786)) (node (lf 15906250925) (lf 14698561690) (lf 3342661) (lf 15906250925)))) (node (node (node (lf 1006706695) (lf 132503030800529) (lf 6376054815) (lf 3285391)) (node (lf 79724190736521) (lf 138551150149804) (lf 130307900137643) (lf 524318)) (node (lf 119857170497674) (lf 981897982156300426) (lf 136905641320629) (lf 16241279034)) (node (lf 56628003282983) (lf 133055135768722) (lf 909407) (lf 16912449637))) (node (node (lf 7305658333200028598407) (lf 4094107701) (lf 106994141352965631956762658) (lf 9664380944)) (node (lf 10403111059) (lf 1745101) (lf 132507057627309) (lf 1335354)) (node (lf 18144022421519) (lf 4058707078566841499662) (lf 7986896983) (lf 704579)) (node (lf 11879653543) (lf 65426781003799) (lf 3260675) (lf 11879653543))) (node (node (lf 5033517067) (lf 66524816023605) (lf 128108608643239) (lf 113259898847256)) (node (lf 47830836371463) (lf 126457663250566) (lf 110620845065368920025317422) (lf 16107044899)) (node (lf 53330676293663) (lf 62128917192777) (lf 8389615731) (lf 133054732320846)) (node (lf 129204227498123) (lf 51133398278219) (lf 3244331) (lf 129204227498123))) (node (node (lf 1171471) (lf 549472143847866394) (lf 136904835915945) (lf 10469531676)) (node (lf 17044376608787) (lf 58829979639883) (lf 134706483716275) (lf 15435874350)) (node (lf 352291) (lf 132505178546321) (lf 139104664527037) (lf 131956025983066)) (node (lf 26941189349391) (lf 53332555817037) (lf 3195211) (lf 26941189349391)))) (node (node (node (lf 4764852231) (lf 131953274978448) (lf 4722803383716721393696) (lf 3252619)) (node (lf 7674638247921714299016) (lf 576496490458316848) (lf 129207784521898) (lf 14630469662)) (node (lf 88521223397525) (lf 5436448843) (lf 139104933028053) (lf 13825065024)) (node (lf 11342766215) (lf 6241820755) (lf 8658067553) (lf 136354877866086))) (node (node (lf 92919001325703) (lf 16443154611) (lf 133056343859362) (lf 128652524994576)) (node (lf 14161240211) (lf 56630687948871) (lf 1135037413930401964) (lf 13825064995)) (node (lf 423355959239426062) (lf 114912858300559) (lf 66528440164409) (lf 15704342595)) (node (lf 11879653513) (lf 4353854988144777674774) (lf 3211529) (lf 11879653513))) (node (node (lf 10403045515) (lf 12416622745) (lf 127558852821158) (lf 126454038577176)) (node (lf 83573018345606) (lf 5973352521) (lf 132507057660081) (lf 16643981347)) (node (lf 35736342700049) (lf 114912858316945) (lf 8255332459) (lf 15033172054)) (node (lf 4094009387) (lf 67626072629275) (lf 3211577) (lf 4094009387))) (node (node (lf 25840603750411) (lf 35738222026805) (lf 136904835670185) (lf 123155772080156)) (node (lf 32437539397651) (lf 99740291179273090748661770) (lf 134156727894194) (lf 16643981358)) (node (lf 1400995) (lf 8855378520966094717072) (lf 16980476092) (lf 15033213024)) (node (lf 495422350444281870) (lf 68725987057749) (lf 3277139) (lf 495422350444281870))))) (node (node (node (node (lf 1204359) (lf 35737416622121) (lf 6510338135) (lf 3309923)) (node (lf 43433863667727) (lf 68723570860061) (lf 1117024664621220008) (lf 133051376877596)) (node (lf 50029859659787) (lf 129207314784459) (lf 66528306159669) (lf 704570)) (node (lf 1417379) (lf 50033618214931) (lf 1056879) (lf 136354475212896))) (node (node (lf 13355786375) (lf 133602810945683) (lf 1843360) (lf 9663922192)) (node (lf 1812127763) (lf 614467) (lf 132507057873101) (lf 16107044894)) (node (lf 6936696433977169445004) (lf 15906480331) (lf 1117027414004367540) (lf 15435874368)) (node (lf 1384489) (lf 48934106587207) (lf 8657969249) (lf 138554169589866))) (node (node (lf 900812294115631238) (lf 1515699) (lf 958565) (lf 85772107743256)) (node (lf 99516339658901) (lf 98531217821732469624815622) (lf 7584210991) (lf 14631067738)) (node (lf 35736342749213) (lf 1712209) (lf 4722911483302723125304) (lf 13825130574)) (node (lf 1400875) (lf 66526963769431) (lf 3260709) (lf 1400875))) (node (node (lf 13624500363) (lf 136901614280857) (lf 66527500755017) (lf 138548666662936)) (node (lf 6789122479188201341064) (lf 13490512009) (lf 132506722107568) (lf 524334)) (node (lf 123705863938201) (lf 123709085573265) (lf 8255135803) (lf 16241279062)) (node (lf 15906218155) (lf 120410684874907) (lf 3227973) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 62126769446957) (lf 6376087631) (lf 3178861)) (node (lf 113259295359110) (lf 139100905971869) (lf 4501501009324950503466) (lf 1335326)) (node (lf 85772310036618) (lf 120410416439435) (lf 112434676557187076642734132) (lf 15435874362)) (node (lf 1482925) (lf 133604958691475) (lf 1007711) (lf 16107044965))) (node (node (lf 11208417415) (lf 3825639475) (lf 1859683) (lf 9664200720)) (node (lf 5570256915) (lf 11953940565911115726914) (lf 130307900154029) (lf 376867)) (node (lf 846763051944411276) (lf 1695823) (lf 8121147495) (lf 16643981376)) (node (lf 7046766631) (lf 48934106488855) (lf 3187075) (lf 136355683172466))) (node (node (lf 5033287691) (lf 1466519) (lf 4353927054535982366758) (lf 10201022488)) (node (lf 17044108140551) (lf 127007486173319) (lf 7449927759) (lf 15436374118)) (node (lf 53328528793625) (lf 53331750412305) (lf 16712106168) (lf 126457662455886)) (node (lf 58827831894059) (lf 66526963769417) (lf 3211559) (lf 58827831894059))) (node (node (lf 95118293082253) (lf 67624059232283) (lf 132506789404873) (lf 10469359644)) (node (lf 828750302635278472) (lf 1044949476249747592) (lf 4501537042520553046098) (lf 14630469678)) (node (lf 123156108116112) (lf 132505178579089) (lf 4722929499901061333052) (lf 14630559834)) (node (lf 12684992653) (lf 14698496154) (lf 3162439) (lf 12684992653)))) (node (node (node (lf 2617319431) (lf 97318323159184) (lf 6375989279) (lf 3178869)) (node (lf 97317584773263) (lf 35738222010417) (lf 129758144512202) (lf 548894)) (node (lf 33537319477275) (lf 1053955576194228362) (lf 139104664576213) (lf 16643981370)) (node (lf 56628003266567) (lf 133055538421906) (lf 576527830432464990) (lf 128658296356966))) (node (node (lf 9740205152083657170950) (lf 7852204085) (lf 106994141370980030466244642) (lf 119856431841296)) (node (lf 12013723795) (lf 14228750536) (lf 139104127393965) (lf 524323)) (node (lf 17044242358287) (lf 4058707078566841466894) (lf 7986798679) (lf 14630469699)) (node (lf 11342766217) (lf 65426780905495) (lf 3293443) (lf 11342766217))) (node (node (lf 10403029131) (lf 66524816023593) (lf 128108608413863) (lf 10201251864)) (node (lf 10256524826167014998022) (lf 1646665) (lf 1974385) (lf 16107462768)) (node (lf 35736342732825) (lf 62128917192721) (lf 8389615723) (lf 136353267253326)) (node (lf 94569476931722) (lf 51133398278171) (lf 3162419) (lf 94569476931722))) (node (node (lf 25840603766799) (lf 549472143847800858) (lf 136905372803273) (lf 113260167282716)) (node (lf 17044376608779) (lf 50033081278475) (lf 134706483585203) (lf 15704342574)) (node (lf 417827) (lf 132506252353681) (lf 16980541676) (lf 133055537627226)) (node (lf 61026184060971) (lf 68725987057755) (lf 3244363) (lf 61026184060971)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 4722803383716721328160) (lf 3187075)) (node (lf 7674638256168252850316) (lf 576496490458316832) (lf 1941613) (lf 15033171998)) (node (lf 103914654638235) (lf 6241755211) (lf 139104933028021) (lf 704576)) (node (lf 15503532199) (lf 7852433491) (lf 8658067521) (lf 138553901154406))) (node (node (lf 110511187370119) (lf 12685090997) (lf 133056612294818) (lf 131951059927056)) (node (lf 14161436819) (lf 47834057990151) (lf 1135039063399170220) (lf 13825761358)) (node (lf 423355409148067854) (lf 114363102478534) (lf 66528305946681) (lf 16107044931)) (node (lf 15637815465) (lf 4353854987594686316566) (lf 3277079) (lf 15637815465))) (node (node (lf 11476787339) (lf 16711622837) (lf 127558852591782) (lf 128653061865496)) (node (lf 1253401) (lf 5973286921) (lf 132506990739664) (lf 16644333688)) (node (lf 53328528744465) (lf 123709085573321) (lf 8255332443) (lf 827478)) (node (lf 4094042157) (lf 4501428942933745877066) (lf 3277117) (lf 4094042157))) (node (node (lf 43432789794827) (lf 35738222026797) (lf 1117024664621465800) (lf 10469810204)) (node (lf 50031738724379) (lf 99740291233316286277107722) (lf 134156727763122) (lf 16912449582)) (node (lf 1466531) (lf 8855446076609772716176) (lf 139104597409980) (lf 126458870415456)) (node (lf 495422350444249102) (lf 53332555767837) (lf 3342675) (lf 495422350444249102))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed610682110dcd 0x1ed4315820b0c5d 0x131420483328f6b 0x13143a747b7869a) (w 0xd1c1a047b98986 0xd1417183408f77 0x1efe297844c8f7b 0x1f063cc84c70de9)) (q (w 0x1f0426184d10df1 0x1f0e03b81fc8f83 0x4e23e2c2090545 0x10140aa87c78212) (w 0x1de435587170f93 0x1f3602f808c8f97 0x116a3e7c1090e15 0x14bc2a047d18872))) (q (q (w 0x96415147d388ca 0x55420584208fab 0x1f662b385968faf 0x1f6e3cc83570c75) (w 0x165a3eec2290021 0xc341f447df8986 0x1f8e0dc84868fc3 0x1f961ae8363056d)) (q (w 0x10823f3c2b90771 0x13cc24b47e9868e 0x82c15147eb87d2 0x1fbe14086848fdb) (w 0x1c223f8c4630a81 0x1d823f9c5630aca 0x1e623fac52f0a62 0x1da23fbc4c10992)))) (q (q (q (w 0x1fe63fa879d0a6e 0x5543fdc1090275 0x1bf429886ec8ffb 0x20060e781fc8fff) (w 0x201634888038d26 0x201e0aa81510c71 0x1c5c404c3c70841 0xd0a405c7070e16)) (q (w 0x187c2eb480d86ce 0x175e0c182230b82 0x115e17284570909 0x14aa407c2830539) (w 0x82c0fd48118482 0x205613682009027 0x205e0f181e70af1 0x137a40cc283053d))) (q (q (w 0x144427f481b894a 0x207e1b2842a903b 0x42410c4770a95 0x98407348238d86) (w 0x1a7c2d58694904b 0x19442d5865a904f 0x20ae206869c9053 0x20b6085810d0021)) (q (w 0x20be38485590e31 0x20c638085ab0e15 0x1c82419c59f0f11 0x1c2241ac76d0b56) (w 0x42416c6b5105a 0x1b8c00846c78d8e 0x1ae635c8010906f 0x42364c6c90021))))) (q (q (q (q (w 0xc041f746b58d6a 0x44c00581109073 0x44e1ac82b68223 0x10543b5483b8e3a) (w 0x10543a3483d8d5a 0x105438f483f8d32 0x104c34d48418d2a 0x1eca41fc83f082e)) (q (w 0x1e1a421c76b0a62 0x15c2422c75d0a62 0x1b0c0c848478aaa 0x21262f182ae8d87) (w 0x1c5a371c6e30321 0x1aaa425c7070a62 0x1a62426c69b0a62 0x172a427c6a7098a))) (q (q (w 0xfba2ddc1830b76 0x14442a745cb861e 0x1054203869e90a3 0x1c2c203870690a7) (w 0x1cbc296872c90ab 0x1c7c29a872c90af 0x216e05d801090b3 0x126242ec51109f9)) (q (w 0x101c20f485f8872 0x167c2cc872e90c3 0x1a542d286aa90c7 0xadc1b5842290cb) (w 0x153c2a9851d08ee 0x21a62d2876890cf 0x1cba435c5110a95 0x1d82436c5a10b52)))) (q (q (q (w 0x1e1a437c76508da 0x1cba438c5a10b4e 0x1e1a439c7230b46 0x21ce43985ab0b4a) (w 0x1be243ac47108bd 0x1bb243bc6f508da 0x23243cc691082a 0x21ee1a1833f00c2)) (q (w 0x1fcc38885670ee5 0x1bac20b86908fe7 0x20ae415869a90fb 0x20ac20a84110eb5) (w 0x21fe18783e89057 0x220635184cf0d31 0x220e356855b0d25 0x221614182810d15))) (q (q (w 0x221e34382810e29 0x2226337828b0dfd 0x1b9c445c4d30e39 0x1aac20a8768911b) (w 0x22463588010911f 0x1a6a35fc6bf0021 0x214e429875d0816 0x224e35484310d49)) (q (w 0x139a0d2c17b0349 0x121244ac1b50372 0x225e27284e105d2 0x226626484c30f41) (w 0x226e29b85330ecd 0x1c3c35180f90d01 0x1e0c2d187aa913b 0x133437c487190e2)))))) (q (q (q (q (q (w 0x130437b489f8f42 0x1bf244fc89f098e 0x1e02450c6ed078e 0x229637888a3899a) (w 0x229e0f181f10935 0xdfa454c32b097d 0xd0a1bfc2b3056a 0xa2c14f48ab859e)) (q (w 0x22be0e78276915b 0x22c602c805f0131 0x139c270832b0979 0x22d60dd82169167) (w 0x80245bc20303f9 0x187c2d648b9839e 0x60c00185c11177 0x22fe14582a0917b))) (q (q (w 0xa460c20903f9 0xb4a2d6c5af0b5a 0x12842b945af85c6 0x231601883429187) (w 0x16be1a285af0681 0xa7a463c2030541 0x80c15148c984f6 0x233621884909197)) (q (w 0x233e38b81cf0df9 0x15c2468c361056d 0x60421e48d3850e 0x18c032849c887b) (w 0x235e186834491ab 0x236602f80610939 0x15da46dc4a50931 0x9ec2bd48dd8a06)))) (q (q (q (w 0x2386252857691bf 0x2372471c07503f9 0x15da46ec4ef093e 0xfa2472c57d0486) (w 0xe841ca48e78716 0x23ae1b0834291d3 0x137a26ec4dd0975 0x9ec15048ed88de)) (q (w 0x23c624f84de91df 0x17ca2fdc61f0bf5 0xd9421145f38c3e 0x23d618683f091e7) (w 0x18fa47bc51d0af5 0x82c47cc6f90412 0x23e63da88f891f7 0x20ea47ec2c90685))) (q (q (w 0xd0241dc71d06be 0xa1c33948ff80ba 0x240e23285429203 0x1212469c50511a5) (w 0x241626f84e5037e 0xa4a483c49f091d 0xb8c15b490983d2 0x24360e787009217)) (q (w 0x152c2a982410a51 0x8740c5821a8a53 0x87603d81fc8437 0x120a46ec8dd0915) (w 0x243e2a5854f0382 0x2002089c35f0225 0xd9419f49118b2a 0x192e32580109227))))) (q (q (q (q (w 0xabc00188bb0bc5 0x6160c280108bc7 0x7fa45dc371056d 0x10343774915841a) (w 0xfec2b949178dda 0x1bac20486f09233 0x16742d587309237 0x247e1ab8420923b)) (q (w 0xfba490c0650689 0xe2c1f64923860e 0x249e14082a0924b 0x152a494c30d067d) (w 0x7042a7492b88fa 0x163c09c492d8a96 0x7c424984ba925f 0x15ec2bb84fb064e))) (q (q (w 0x24ce06881389263 0xa0c13a4935882a 0x24e62968596926f 0x24ee202859d0b2d) (w 0xbce17982f70bc5 0xbde17482e308bd 0x24d249ec43909f5 0x7c42bb493f81f2)) (q (w 0x19418b49418af6 0x6424a1c3ed07d2 0x24b42bb823f03e2 0x167c45649458a9e) (w 0x8f427b8526915b 0x25262d2829e928f 0x108c213816906f9 0x165a4a5c2b50566)))) (q (q (q (w 0x140c2a0494d8b52 0x122a4a8c463129f 0x254e2ab84c10942 0xf8a4aac46d09cd) (w 0xe0c2f149578212 0xdac45d4383870e 0xbd407d83e2870f 0x1e409d48bb8ac6)) (q (w 0x256e07c813892b3 0x25762a4824b08b9 0x257e2ac83f707c5 0x25861a1802b10f5) (w 0x165a47fc06511fd 0x1ed4151496389a6 0x16e42f085f892cb 0x151a2fcc00305fa))) (q (q (w 0x14bc2cb496784b2 0x25ae3e086f512d3 0x121a4b6c4ab092d 0x146c28981910952) (w 0x1e41a7833492df 0x25ce1a3833292e3 0x1bfa4bac0790279 0x12a40c84977894a)) (q (w 0x153c496890f0472 0x16644bb86f88473 0x53c49a49778b42 0x25ee1fc841c92f3) (w 0x11724bec5590dfd 0x26060cf897f88e2 0x10724c1c34b0841 0x129437f898587ee))))))) (q (q (q (q (q (q (w 0x1bd429b85970f82 0x6d40d249878ace 0x262e0a7864c9313 0xfec13d812f0cdd) (w 0x15b24c6c56d0ade 0x100c20e498f87ee 0x264e26785969323 0x25224cac0f31269)) (q (w 0x263c37f499784a6 0x145c4be85030a2e 0x17b62f682ae92fb 0x3840a080eb0c99) (w 0x26662ad859681c3 0x25fa4cdc97d0de1 0x6860c884bf0342 0x25bc22d803308b9))) (q (q (w 0x146c28b81a10316 0x25fe15a843909f6 0x23cc3e9c7d30df1 0x1efe23287be933b) (w 0x263a4cfc6f90f82 0x1bfc2ac8503093e 0x267c37a498f8a2e 0x26861a3841e933f)) (q (w 0x243c4d1c4d90a95 0x2696169833f0a26 0x1bfc4d3c3f70835 0xa0c37249a98a2e) (w 0x261a4d6c6e71357 0x224348862b02a6 0x13fc11480110dca 0x22844d486ed0d62)))) (q (q (q (w 0xb4c19f8345068e 0x15642cb4987934a 0x26a63ec86e4934b 0x1bc448989af8f82) (w 0x245c1698537130e 0x244e37786f50dda 0x133c20785371351 0x119422649878dea)) (q (w 0x26ce20789929363 0x244c37589870dd9 0x10bc22649138dde 0x26d629b8596930f) (w 0x13ea489c3e91225 0x1bd24c7c493131e 0x264c375499d933a 0x263c378899d136f))) (q (q (w 0x144c37e852f0a06 0x1bfc37785590dea 0x263e24984fb0a2e 0x23cc4dcc7c10b2d) (w 0x26f637f85591377 0x1944c6c5591319 0x1bc44de831500b6 0x1bbc48b898f1142)) (q (w 0xe9428182b5093e 0x1bf429785170dfe 0x1bd424984fb0a26 0xc4c42d83ec931f) (w 0x124c3588501131e 0x1f4c37a49139226 0x263e15e83328fa7 0x26f614380ff04e9))))) (q (q (q (q (w 0x18ac4dfc079066d 0x270e13285509383 0x1bd44dac9b50dd9 0x27163778559122e) (w 0x271e1a0802d067d 0x26924e4c3470835 0x9942a749cb8a6e 0x272e4e586ec939b)) (q (w 0x269c45085131345 0x271c1a383650de2 0x16543e084cf0dd6 0x1bbc48986f5138a) (w 0x1bb429b89ae934f 0x1bfc48b86f5094a 0x1bc24d3c6ef134e 0x1bf4281897d133a))) (q (q (w 0x26ec378497d8a26 0x245c2ac897d1142 0x144c28b87f90dfe 0x269c249831509f6) (w 0x1415a849f0dde 0x266437249139226 0x26761f4891292fb 0x1fe437f887d12f9)) (q (w 0x1bac2898517099e 0x2674249830d09f6 0x267a489c6f51226 0x180415c8607086e) (w 0xabc04585eb0686 0xd541ab83530c56 0x1bcc35786e9068e 0x269e1b289c6933b)))) (q (q (q (w 0x116c16883110fb9 0x62c0f3896f093a 0x23cc4cd496f8872 0x644238845b05a2) (w 0x127c377896f097e 0x146c358897f056a 0x10e427d85170a02 0x19442d496f9226)) (q (w 0x14044b7892507d2 0x1ac4489843912fe 0x13fc21c823890b7 0x25dc37e851309f6) (w 0x165a11cc6b110b6 0x271c169485b8b36 0x166c4e54913867e 0x10143e086f50df2))) (q (q (w 0xadc25586ff094e 0x17c0eb496f8472 0x266e4b486fc92ff 0xcac4b784230de1) (w 0x108a4b7c239056e 0x271615b89af8656 0x1bba4e5c06303ad 0xadc193896f07d2)) (q (w 0xd3420d496f8472 0x27460cf845c939f 0x64429589d388ea 0x10e427d8501047a) (w 0xadc25584af12de 0xf8211cc6b10472 0x101437286910212 0x2756132864c92df)))))) (q (q (q (q (q (w 0x1bfc2ac83f712dd 0x275e11c83810956 0xadc4ecc3a1121d 0x275e11c89d713b7) (w 0x14bc2d384050b2d 0x1bfc2ac86f50dfa 0x1bc44eb87c10956 0xaf41dc49dd8df2)) (q (w 0x94c06680e093bf 0x3862a383bb0842 0x277c3758913068e 0xadc1d186ed1142) (w 0x1bf4297846513ba 0xe0437c85a713ae 0x1bc420286f50472 0x244c4d986ea93af))) (q (q (w 0x1bfc2ac859d1346 0x1bd43768537094a 0x167420289c89367 0x277c37549dd87ee) (w 0x22844ee89e19226 0xe8437685371366 0x129425386ff056e 0x1bd411c838113ae)) (q (w 0x8e24d9c6f1080a 0x267437c49d793b2 0x1bac188801101c2 0x1bf4450846513be) (w 0x1ac437c85a713ae 0x10141c0848909d6 0x14dc1d1838f0732 0x8e419382b70dda)))) (q (q (q (w 0x54c34840e18dea 0x15641fb83de933b 0xbc407084a50dfe 0x8e41c084051366) (w 0x101c1dc40e18de2 0x13cc4e5849c9367 0xc9c25783ef0d62 0x384377838b056e)) (q (w 0xadc253890f0472 0x8e407086ef0716 0x27662ad86e493af 0xcac4eb88a113c1) (w 0xadc29b8407064e 0x384377838b0dda 0x1bd411c83810de2 0x3844d789da81c3))) (q (q (w 0x268c21149d78472 0x275c25382b70742 0x3824ebc0e10472 0xf341dc49e1935e) (w 0x279617883de93c7 0xa824f3c5670dc9 0x14bc4d449e98f6a 0xadc1c586ef122e)) (q (w 0x25dc11c87c113c2 0x278637a89d70dfa 0x245c4798559136d 0x1bfc15b838b0dde) (w 0x14bc4f084a5094e 0x3844eb86fd12ee 0x1072070c6f50472 0x91c2a749b79142))))) (q (q (q (q (w 0xadc257819093af 0x153c4f0c3a10a2a 0x13f24f5c43913a6 0x89427e49ed848e) (w 0x25142bd49ef8a2a 0xf244ea49458a22 0x12744e583ee93ab 0xe2c15b8327095e)) (q (w 0x179c15749cb8872 0x27ac4f089ec8bcf 0x8e4070843913a6 0x272c37749e18d62) (w 0x27ae11281909397 0xcc008831105a1 0x121c24e845b08ba 0xb424f8c18b03ce))) (q (q (w 0x116c4f9c45d0066 0x116c3f1846093eb 0x13f4281898c8fc7 0x2f405f80b30dfe) (w 0xadc1c984ab065a 0x38421c8239093e 0x42413b498d87a6 0x1ffc45089b293ef)) (q (w 0xae411c83810dda 0x38421c89e10fc6 0x1b9c1b389e89367 0x131413d81410dd6) (w 0x26a42bd8423084e 0xe3c1d089f1097e 0x8e4358898d056a 0x1bc43ff83d3122e)))) (q (q (q (w 0x38437c84391366 0x8e435889cb13c2 0x11b42a5498d81c2 0x12744bf83409367) (w 0x272e21c80110622 0x11844f0c02b0685 0x272e21c89cb059e 0x10e44fa847113d5)) (q (w 0x1bc445089dc93d3 0x12a435888f31396 0x26cc4f484a50dfe 0xe2c1d086ef09fa) (w 0x12a425382b7071e 0x10e411c86b1131a 0xe842a5498d81c2 0x1be4253846d056e))) (q (q (w 0x1bf44a286ff0b36 0x1ac4070898d12ee 0x4e434840e18472 0x25160b084208473) (w 0x26924bbc5110aed 0x262c348498d8f82 0x1bfc288890e9317 0x277618383e89397)) (q (w 0x44c21149e98dde 0x27c6084827893d7 0x25dc37f49f98dca 0x58c31549fb8b36) (w 0x263629b898c93fb 0x44c4ffc3031225 0x101c4be4a01856e 0x27ec37685370f82)))))))) (q (q (q (q (q (q (q (w 0x101e37a80e10df2 0x280e28a822509fd 0x1bc4500887d1319 0x1be44fd86ed080e) (w 0xadc4f486f501c2 0x15644cd44079396 0x17ae2f582ae931b 0x13ec280823d0a55)) (q (w 0x14bc2d085409337 0x16842cb49cb88ca 0x245c4f386fd0a5e 0xadc37a89dd0dde) (w 0x101e37c84070f82 0xd0427281e112fd 0x25fe181835b0936 0x113422881af08d5))) (q (q (w 0x15642ce89b4835f 0x1bac20786f5099e 0x38415b840712fe 0x7840eb44518d62) (w 0x261c24b84990616 0x118c3768537057a 0x1bc41b584df09ca 0x25fc37584cf08a2)) (q (w 0xadc37a80e10d62 0xdac4824451880e 0x133c2d189a888d7 0xe1c37586f11236) (w 0x1bf4482852f06b6 0x38422886ff12ee 0x101e20382b70dea 0x106a228c0790669)))) (q (q (q (w 0x101c4f4491b8b46 0x144c4874407856e 0x261e15086e692ff 0x26a634881550dcd) (w 0xda4315899d083d 0x275c27f499d868e 0x27a62038513136b 0x255a502c2bd0f6d)) (q (w 0x272448249578ace 0x38445087d31393 0xfdc28189e90dfa 0x1f4e20385170dfe) (w 0x1edc37c89731209 0x1bac26786ed057a 0x1bbc1f482f1061a 0x1bd44f480e10fa6))) (q (q (w 0x15643f086ee8fa7 0x25f24b9c8f312d6 0x25cc3758a07899e 0x1bf429787d30de2) (w 0x145c37f86f513d2 0x1f8443e47d3880e 0x1f4e3e98973922e 0x27e610f81c713f1)) (q (w 0x25aa504c52f1371 0x27e43484a0b8ab2 0x272450549f98ab2 0x272637e80e107ee) (w 0x26943e083651209 0x1bd4267898c934b 0x1bf429789a4931b 0x27a44c686eb0dea))))) (q (q (q (q (w 0x22844e4498d81c2 0x26364f4898d0de2 0x26344d2c5770dfd 0x281a4c6c7d301c2) (w 0x269437a86fd0a5e 0x263437787e10dd6 0x1f4e3e989e901c2 0x1f4a4c6c4110d21)) (q (w 0x19c18a47d392e6 0x15da4b9c499092e 0x166437f89c98a2e 0x282e1fb89a4940f) (w 0xd1c4e0491b9236 0x281c3e949c186ee 0x38420389e90dfa 0x1f4e0a48138880f))) (q (q (w 0x246e48283471235 0x75c0c5848713e9 0xb3c3ee49e980ce 0x13ec28987e313d2) (w 0x75a3eec0670a02 0x24dc37349e983c6 0x281e07986e50ab6 0x87c033831507da)) (q (w 0x145c3ee86ff11e6 0x13ec28086b1056a 0x283619284228fbb 0x125c3ee8a0f856e) (w 0x384203885f0872 0x27d445087f09423 0x144c28186fd0ffe 0x1bba3f8c6f109f6)))) (q (q (q (w 0x1bfc3f8830d13f2 0x13ec280885f0a2e 0x101c0708439092e 0x27e437f47f19422) (w 0xadc18386ef0afa 0x125c03389e90fe2 0x101c42f84390a02 0x137a3f8c6b101c2)) (q (w 0x166c37c89f988da 0xc942be86ff1336 0x19c4f487dd056e 0x144437f46b18d62) (w 0x1bc42d1859d0dfa 0x13ec24b87f10d62 0x384203843910be 0x1ac629b89de880f))) (q (q (w 0x19bc20780fb07c1 0x25623eec6ff0ab2 0x9dc37247f181f6 0x27ec2d086fc93d3) (w 0x284603c862a93f7 0x156437a85371325 0x284c4dd86ea9427 0x245c37a86ed0a6e)) (q (w 0x15dc37f86ef0ab2 0x101c07082b70742 0x10ee0c0843a9377 0x10fa115c17f0455) (w 0x5f40eb443f8302 0x74e0ba81d283af 0x1432234c44308d1 0x16ac3eb450d888e)))))) (q (q (q (q (q (w 0xb1e15282c68faf 0xbf217fc2a705fd 0xa9c17d42fd854e 0x143e223850e85f7) (w 0x88a285c4470a15 0x5cc0cc422382ee 0x128e22284a28333 0x66a1c4c2a90711)) (q (w 0xa94162419b82e6 0xb0e15282c2858b 0x10ca21ac1790869 0x5e421b443382f2) (w 0x1f1e20887c6886f 0x247a4afc40512bd 0x102c3fe491f8b4e 0x175e0bb85d68ffb))) (q (q (w 0x17e249dc5591275 0xa9c17945f9854e 0x284e2ac83de85e7 0x24da50ac5ab0839) (w 0x102421049378ab6 0x286620b8958942f 0xe0a50dc4051309 0x102c09c43838552)) (q (w 0x287620283e08817 0xa0d0c0090341 0x16e400145b78b6e 0x16c62d880028b73) (w 0xa2d9c5b30005 0x17040c140038b6a 0x17062e181828b6b 0x60a2e1c5c50305)))) (q (q (q (w 0x17240c145c58b8e 0x171e2f282ae8307 0x1352157c5e9055d 0x187c30144d58c26) (w 0x179630f85ee8b93 0x17d22e6c61f0b99 0x18842d845e98c42 0x170631085c08b63)) (q (w 0x18122e3c6210b8d 0x18742d945ef8c3a 0x170e30e85c28b67 0x17422f3c61d0bcd) (w 0x185400145d18c2a 0x171630a85c48007 0x16da157c615055d 0x18042f545b78c02))) (q (q (w 0x176e2f085da8bd7 0x422dcc5e10b71 0x624008417b82f6 0x6060c080108313) (w 0x420b8c1710021 0x5fc008417d82fa 0x61e0c3801082ff 0x422f0c6bb0021)) (q (w 0x1a3c00845f58d96 0x180e36780108c03 0x42302c6db0021 0x19b400846138dae) (w 0x187636f80108c2b 0x4230fc6d30021 0x240c840118c52 0x3600681908013))))) (q (q (q (q (w 0x10d2007c00f0321 0xaac21941918556 0x10d615584368867 0x10ca0c8c4410321) (w 0x110421a44338882 0x10de0dc8456886b 0x137222bc3a1128d 0x167c40744dd8656)) (q (w 0x18a620889568c43 0x24fa336c4c71025 0x54c50c468f8286 0x1b2e2ce8a1a8d77) (w 0x1ac2367c58d1029 0x215440546b18826 0x1b5e2cf86e68da7 0x15dc37f838b1376))) (q (q (w 0x38420382b70742 0x1bf4235899e8db7 0x10bc22684630a96 0x14dc36d80e109fa) (w 0x283424b446b8dea 0x1b6c070846b09e6 0x1bac26782bd080e 0x1bb41c98a01017e)) (q (w 0x1b6c15a86f5080e 0xd0402f889088d7 0x1bac181849b138e 0x1bd43e084cf06d6) (w 0x202e15c833e8dbf 0x25f2407c6d70dfd 0x1bfc36b86f50a6e 0x125c43e84f30aee)))) (q (q (q (w 0xc1c3768a010dbe 0x101c070846b0722 0x1182235c6db056a 0x5f436dc2cf0346) (w 0xadc1c5838f062a 0x101c42f8a0d00ce 0x11ac0708439092e 0x1b7e05f839288d7)) (q (w 0x204e26482f5131d 0x158c40ac4c90b2d 0x14dc42ac46b0dee 0x1baa43ec6f50dda) (w 0x204e1a383651026 0x7b40c5848509cd 0x10ec27d4485897a 0x26342cb493f88d6))) (q (q (w 0x1bfc37e852f0b32 0x132449f85170a26 0x1bbc2b182b70dea 0x1b9a49fc46b0dee) (w 0x204c4ed49478b4a 0x108c43e89470dfa 0x11ac37b86ef0dea 0x204e49f89170dda)) (q (w 0x1664479887912d5 0x144c37f86fd0aae 0xe2c27d89430a2e 0x1bdc21d82b71026) (w 0x940d2481388d6 0x34004817e90fb 0x24fe0848934922f 0x5040b3864d0d22))))))) (q (q (q (q (q (q (w 0x2634297885492af 0xa7c46f86fe90ab 0x25ae2b1859691bf 0x1bf437a88550ddd) (w 0xe4c05f84fc90ab 0x13f415a86de92fb 0x204c235843b09f6 0x263e2588904931b)) (q (w 0x1ed44cfc2830541 0x1be437289bb8dce 0x1bfc211836d06d6 0x109c0a088550a22) (w 0x1a4242ac98d1026 0x1bf24edc3bb01a2 0x14444074947928e 0x203e4c68855128e))) (q (q (w 0x108a42ac30907dd 0x2864348498d86b2 0x18ac1f786eb01e6 0x5041b6832506b2) (w 0x244a506c4270846 0x28344074a1f8602 0x27ec37c480f9026 0x204e211832b06d6)) (q (w 0x14024b2c9650dcd 0x1bf2506c4fd0742 0x145c28986ff0b32 0x288e265896a9443) (w 0x165a512c9d70ffd 0x132c2cb4a27913e 0x28ae09d86909453 0xd0c19f80610631)))) (q (q (q (w 0x28965128596945b 0x28be27f85630996 0x165a518c7ff0b2d 0x11ac37b84cb0a62) (w 0x28bc28986fd0dda 0xcbc4a186ef0ac6 0x28be23582b70dee 0x13fc479889f1449)) (q (w 0x289623586f70ac6 0x137c27381ed0979 0x28ce12c829e897b 0x28965178a250dd5) (w 0xd94214811f021d 0x281c37f857b1262 0xfa41f6887f0176 0x13fc10f8a250dde))) (q (q (w 0x28c2498ca2f0dd6 0x23cc37f889f0aae 0x1bac49885170a26 0x11ac15b86f7145e) (w 0x281e068895a9263 0x19bc32686910dca 0x26cc2a7894b04ca 0xe843758a230ffe)) (q (w 0x1bdc1c586ef0dda 0xadc49884270282 0x1bda512c46b101e 0x12ea517c89f12d6) (w 0x15dc2bd8a3583e2 0x153c1298964946f 0xd9c37c8a2f0ffe 0x1bbc1d08a2511e6))))) (q (q (q (q (w 0x109c0a084230716 0x21e423582b71262 0x222644482a09263 0x26ca48cc2871231) (w 0x68c0bd4a258a26 0x26ee1b389ba9473 0x22ee33783fb1175 0xd1c1bb8a110669)) (q (w 0x18ac22886909423 0x132c211834706da 0x11ac37b893105ea 0x11444c686ea88a3) (w 0x5a421444519262 0x22ee45d8690931b 0x1b924abc9570dc9 0x232c27248199032))) (q (q (w 0x28ee2dc85fe9197 0x3400780091121 0x26be4d78976947b 0x24d251fc0fb1269) (w 0x231c2734a41829a 0x15942cb48c788da 0x11ac521c6f70dca 0x11ac1b5889f0ffe)) (q (w 0x7a410b4a459262 0x137c272857d08e2 0x9ec4a44a478962 0x29142114a498afa) (w 0x123402a82fa948b 0x57449a869080ab 0x59c44442fb81e6 0xbec32684270282)))) (q (q (q (w 0xdac31583ef11f2 0x289a17dc36d064a 0xe041f64a4b8aae 0x34449a83bb01e6) (w 0x1b9c17d8422949b 0x293e19283e885f7 0x291437689af05f5 0x21e449884510dde)) (q (w 0x28dc25c89fa85f7 0xadc510846b0df2 0x28944a3445185f6 0x203c17d82b708a2) (w 0x13ba17dc2fb1026 0x157c2cb44518862 0x12e60a28a1888d7 0x24ca407c4c50b2d))) (q (q (w 0x204e348864d01f6 0x24c62b9849f09c9 0xd0a499c0ff07c1 0xc64030800505a6) (w 0x3441dd49af9226 0x59c3268691079a 0xdf40b5881293f7 0x1ed449348138282)) (q (w 0x204c1b386e50dce 0x109c0a089fb0cde 0xe1437c852d0846 0x204e37e82fb0df6) (w 0x15ea510c3a10af5 0x204c3764a4591de 0x12740f384be9027 0x1bf2529c49714a3)))))) (q (q (q (q (q (w 0x5741514a559272 0x296615d82f294af 0x296e4b984d913e9 0x10bc52ec50309dd) (w 0x9644d5894894bf 0x12944b948df91be 0x1a443f8866e9357 0x1fc60b581670c56)) (q (w 0x29860a083cd0c9a 0x19323f8c1410fe1 0xe1453087f113b6 0x1bb447986eb0a5a) (w 0x237a3f8c2fb0df6 0x1fc421348df84b2 0xee23f8c6fd1026 0x157451348138702))) (q (q (w 0x14b43f089db8dee 0x22fe0a088be94c3 0x22fe45f8a450dfd 0xdf43378a610742) (w 0x5ac0b386e70f6a 0x1bec15b83cd0c9a 0x298e0a086f905f6 0x5ac3488a4d0c99)) (q (w 0xbec37d852d06fa 0x108c3768a630282 0x15742cb4a63884e 0x1b9c3da88be94cb) (w 0x27ec33783670282 0x14b437c8a610702 0x1bb45318a610742 0x1bec15b84270846)))) (q (q (q (w 0x94c15148bf85f6 0x2986296880e93f7 0x271c4484a638dfa 0x1bf2533c3e711fe) (w 0x22fe3f886ef117e 0xddc315814112b1 0x1bac1f680f30d22 0x29a6211842711e6)) (q (w 0x1b9246fc8df0c99 0x504375895901f2 0x18ac34881670cde 0xe8437388df06ee) (w 0x50447982b714d2 0x1bf445f8423084e 0x165a3f8c7f10dde 0x21e43f848bf8ac2))) (q (q (w 0x237e14189488fe3 0xebc1798103027d 0x28444e082bf0576 0x18ac03c86af0de6) (w 0x297c52d42f386ee 0x203c37c49599366 0x840698a589383 0x2844179813d0772)) (q (w 0x18ac03c86af0de6 0x256437a42f386ee 0x13ba179c2f3099e 0x13b44de4959870a) (w 0x11ac37287dd0abe 0x1314337869107f6 0xbec37d86f91296 0x13b62b482b70dd6))))) (q (q (q (q (w 0xe64376838505e5 0x1bec2af84270282 0x1bbc27686eb05f6 0x1a443f882b70846) (w 0x13b629a86ec85e7 0xbce17d86fb05e6 0x15ec256823f1479 0x1474496854f0aee)) (q (w 0x26f6068813c8fbb 0x1fc43ee82f30dfd 0x252c45d42f3856e 0x1a4245dc2b70dd6) (w 0xbd426588bb1422 0x28d245dc4230dd6 0x14742bb857b1346 0x1fc421188bb0dfe))) (q (q (w 0x165a45dc6f7056e 0xbcc45d4a118a6a 0x17c416242f38dde 0x255c37648bb8b72) (w 0x1b9c37c87b51112 0x108c3ee814106ce 0x26ec372488991e6 0x109c21186f90282)) (q (w 0x28da4abc2f311e6 0x255c37f89bb8a3a 0x23cc37784271112 0xbce15b87f105e6) (w 0x155437585351381 0xfba444c2fb0df6 0x28d6178895781e6 0x206612988190dcd)))) (q (q (q (w 0x133c37a846d0aa6 0x1bfc2aa88890b2e 0x14d421381410fba 0x1bec15b87f10dda) (w 0x28a2444c6eb05f6 0x1bac44486f70aba 0xbec37d86ed0a6a 0x1bfc40c854e9113)) (q (w 0x5043f087dd0742 0x296628e85769033 0x2224479881913b5 0xbec37d86ed0a6a) (w 0x1fc415b82f3084e 0x1fc61868a5285e7 0xbca40cca290ded 0xfec1f042f390f2))) (q (q (w 0x14144d2488981f6 0x90c2be49a58a06 0x15f4121852693b7 0x1f5c3484a538aee) (w 0x1f5e37c834d0dce 0x27f41504a5b8dd6 0x138426f820306de 0x29a640c86ea93fb)) (q (w 0x13cc14881d70931 0xfe4505857d0cde 0x10e4279891a94d7 0x246e20380e10dfa) (w 0x125c1858a6b13c9 0x101c1c0891b12e6 0x1bec3778a6901c2 0x13ea185c6ff0ffe))))))))) (q (q (q (q (q (q (q (q (w 0x11c44fe491b8a2e 0x9ec14886e7147a 0x12c4505857d0a32 0x28524fec3f90cde) (w 0x12c42bb4a0b82b6 0x29ae4f2849694d3 0x1bbc4f3830b14b5 0x14405385b88617)) (q (w 0x296e17a848f07ca 0x138426f821506f5 0xcc420d4a6d88e2 0x2982198c3b907be) (w 0x2952530c6fd0abe 0x29b451e4a558abe 0x29b629182b50522 0x12944708a530afa))) (q (q (w 0x133c26586f50dee 0x19bc53086f914aa 0x13ac37586f107f2 0x6ce0d9846894ab) (w 0x1072234c55f1451 0x1bc452a8a299352 0xe141984a558dfe 0x1bc452a830a8663)) (q (w 0x26a420f430b8dde 0x10e41c08a6a94ab 0x7a42be4a61880e 0xc2a537c4e514d7) (w 0x15e2185c6f11142 0x56c281866f051e 0x118c51e86e70a82 0x139426f82150426)))) (q (q (q (w 0x106c1a3834f0c56 0x29c629686ff083a 0x854539c2131479 0x29de237845a94eb) (w 0x29c637f84a514e1 0x15042b6846311e1 0xd1c2968a710a0a 0x14b445088190836)) (q (w 0x23c653186f90dfa 0x1bda538c2b314a5 0x1ba424f84a514b6 0x29c41854a5b8d5e) (w 0xafc15d85ed14b6 0x1bb41c283bb0772 0x106419786e90de6 0x1bf429684eb07a6))) (q (q (w 0xfdc37f83f307ea 0x228453186f911e2 0x15f41598a6c8617 0x1bdc2528a530aee) (w 0xc2c26784cb0dea 0xfdc1fc86ff0cde 0x13ac53186f911e2 0x137a185c419065e)) (q (w 0x1382478c2e505c6 0x75a52dc4e505d2 0x22845144a6383c2 0x29c621c899a94db) (w 0xafc1de80190671 0x29e63e886f6857f 0x143253dc439092d 0x117a11bc547046e))))) (q (q (q (q (w 0x8dc2a0450d833e 0xee41ea87b6846f 0x1bd45118a7894fb 0x8dc23182bd0df6) (w 0xae415d82af0c32 0xfd437486f314fa 0x26aa15dc3f307ee 0x165c26586f70872)) (q (w 0xf4c19786f513fa 0x1bb415d86f90df6 0x1bfc37e830b1142 0x1bda511ca6d07ee) (w 0x29e624f84a5091e 0x29e42be827b13d1 0xce41a58383009a 0xf541eb82bf0666))) (q (q (w 0x288c26782bd0772 0x1bcc37682bb0df2 0x1bfc1fa86fd0d5e 0x22841858a6d07ee) (w 0x89428c84fc8577 0xaee3ff82ba857f 0x113c0d680150331 0xd2c23382e1066e)) (q (w 0x1ba437985d1055e 0x24e41c44015899e 0xcca00ac0150bfa 0xdea0ccc323063e) (w 0xad426f84e114ea 0x15042318a530566 0x15f42bb85030486 0x642dc42e18dfa)))) (q (q (q (w 0xc2e19b8333009e 0xe7405581990029 0x133c15e83b9077a 0x1ffc37682bb0dfa) (w 0x2ac1c440159142 0x1b9a0ccc3b9077a 0xc2c2ff432382b6 0xee41de80ab0712)) (q (w 0x38423787d08617 0x11c447887d08707 0x145c1838a3d056e 0x217c53d81e30486) (w 0xf56252857d0aee 0xacc15c88131335 0x1ffc37680e10706 0x1bdc1ea84391142))) (q (q (w 0xe2c20343838996 0xb34448444f856e 0x11bc4cd87d10722 0x19c183844f0566) (w 0xf541c1885f14f6 0xe0e26586f70872 0xcbc37f84a505c1 0xb8645087ff0832)) (q (w 0x182c2a081b30a89 0x135c37486f30b8e 0x10820d9c5050802 0x6cc1a588a11352) (w 0x1bf437d88a10ffe 0x1bdc377838305c2 0x5437a8a310996 0xf5452941b38576)))))) (q (q (q (q (q (w 0xe641fe86ff094a 0x28c426586f70366 0xaec37780150dea 0x6ce1478a3c802b) (w 0x270215dc10b1121 0x116a00ac7ff002a 0x125a170c4ef085e 0xbfa1c1c4a7060e)) (q (w 0x171e19b8333009e 0x28a22e8c307089d 0xa0c2b84015802a 0xa7a2fec6e70dca) (w 0x78c0eb45ff82aa 0x5645080148c17 0x1bec4f4c5610dc9 0x712518c0151447))) (q (q (w 0x140c4e54a758082 0x29f64ec86fe94f3 0xac425f43d587aa 0x29ec24e80e103ce) (w 0xb342304a7f8872 0xfbc031849c9503 0x2a02542c3131507 0x2a1e4488a818346)) (q (w 0x228400a83d50fad 0xb9422e43d59462 0xd3421047d788c2 0x1bdc2b286e49513) (w 0xf5600a83d51517 0x296c28c847b14e5 0x1be425288e11036 0x285c3158347069a)))) (q (q (q (w 0x1a4437381550d76 0x1bdc1f680f3080e 0x1b942ad85650dfe 0x204c00a88a11462) (w 0x162c1ea86f5057a 0xf5645086ed002a 0x541ea89e70ddd 0xf5607c87d2802b)) (q (w 0xe52060c0c30181 0x108a3e9c3ef017a 0x2a361598a31870e 0x1b9c34881470541) (w 0x2a461c38428951f 0x2a4e18a800b0725 0xbca54ac53f0ae1 0xdc6211837106d6))) (q (q (w 0x294a54bc0150de2 0x27a44074a998962 0x1bec29683710df2 0x2a6e00a86f10dfa) (w 0x2f418bc31707dd 0x2a764a183950016 0x2a5c37c87ff101d 0xaf44df8690901f)) (q (w 0x1be426287d10dea 0xb8c1748347152e 0x2a6c17d83730c56 0x108c54580150de2) (w 0x1bb440780150de2 0x203e201841e802b 0x26fe15984770a51 0x231a545c253053d))))) (q (q (q (q (w 0x17540e948c79342 0xd3420f41d38b86 0x1bd429989928b87 0x264e0dd85528bab) (w 0x138428f81e9147a 0x1294470846d0afa 0xe0417888dc9343 0x14a246ec3ed07de)) (q (w 0x2a5e23689b30742 0x2a6e22e824b0aa5 0x137c0dd8a7306f5 0xfa42498a7389c2) (w 0x2a5c15982b50a42 0x2a6c4d985290aa6 0x131437a86f908da 0x2a7e00a832f099e))) (q (q (w 0xada550c4a7092d 0x2a7c2cb4aa388ee 0x18c0eb4a9f8dde 0x125c24e84af154b) (w 0x1bec2768a9e954f 0x28462628a10953f 0x106a554c47308b5 0x102a555c3fd0782)) (q (w 0x129c26f4aad81a2 0x2ac607c8276955f 0xfa2559c1bb1479 0x229c2be47d38fa6) (w 0x26844e04ab5895a 0x2ade37d84ed002a 0x2ae62be84ab056d 0x2a9655a8aa50939)))) (q (q (q (w 0x2a7c37d8ab70ba9 0x24c071813c953f 0x2ade08583ec81c7 0x2a6a40cca9f1031) (w 0x13b440c4a9f88da 0x97c2a648198df6 0xc1c4b64abb8a3e 0x2a9655283ee92db)) (q (w 0x14a240cca231031 0x1bb2511c2b305d2 0xdc437c86fb1422 0x206637d89e91032) (w 0x29cc13484a91479 0x26fc29485530a42 0x1bd437c846d1366 0x27a619784cf098a))) (q (q (w 0x1be415a846d0a51 0x133c26289e90dea 0xf2432680151276 0x14d437f83f70662) (w 0x1bc437d88190abe 0x11ae23586fa8663 0x153a198c3310dd9 0x284629089e984be)) (q (w 0x12b4539c2910af9 0x26864d08014957b 0x6ce2bd892d0365 0x11d455fc2630aa5) (w 0x6cc28f8a3d1583 0x29541fc866f157a 0x20644d086f9069a 0x6ce19880150de2))))))) (q (q (q (q (q (q (w 0x129423c899309c1 0x264e02080ee8663 0x17524d0c51f1479 0x1bec40c855f0366) (w 0xad417941b386e2 0x6cc4e042f38566 0x206437d85350abe 0x133c26288768367)) (q (w 0x6ce0d986ec8bab 0x206a43bc51f13d1 0x11a440c49c1870e 0x6ce0d986f70df6) (w 0x11a614782911479 0x6cc40cc4ed0df5 0x19bc234857a8367 0x2af43374ac387f2))) (q (q (w 0xe1c5574ac587f2 0x11cc0708a60955f 0x1bfc1fb858b14c3 0x27a628a89e8958f) (w 0x2b2637a85370dd9 0x2b1e0d98015158e 0x162c2a585030bf9 0x541fb8ac70bfb)) (q (w 0x174453f4ac78dfe 0x14dc37a846d08e6 0xe4428045d18dda 0x2b3621c8a9a9597) (w 0x174437685370dea 0x1bc400a8ac70dde 0x3844bb45d18366 0x14442a58ac908e6)))) (q (q (q (w 0x174600a81b30ba2 0x2b1e25a821309d1 0x15ea463c283118d 0x4244af4acf83e2) (w 0x2b4e25a8a3c95a3 0xd3c25e8ac70c55 0xc8c3374ad5868e 0xc9c1f4432388d2)) (q (w 0x2b66178895295af 0x193437383c91289 0x26b42b7494584ca 0x12844a2854f0a06) (w 0x5423686f9069a 0x251400a49ad8dea 0x26b41a68553128b 0x1bfc00a86ed0a6e))) (q (q (w 0x28f256dc58b0dee 0x2b044f4894515aa 0x26b456d86f90aa6 0x1bfc37685370dea) (w 0x1bdc2c580150366 0x28f45678976928b 0x2514288892d13d2 0x1bc400a81b30ba2)) (q (w 0x99c4c545d18b2e 0x2b3437b4945947a 0x133c26585d50dea 0x17460d980150ba2) (w 0x2aca04cc06f0131 0x175626f84e70952 0xa7a2e8ca7d0ba1 0x15ec129827b0646))))) (q (q (q (q (w 0x153c49686f10dce 0x542e881b30a22 0x262e25985788ba3 0x25da191c9450646) (w 0xe2c4d6c2b70962 0x25f64be84fa94fb 0xbec559c2e90845 0x2592567c1b30ba2)) (q (w 0x108c21383730282 0x54567855304a6 0x1be40d985d105f6 0x5b200ac5d106e2) (w 0x17242da416d84ca 0xbc440541b3886a 0x1f4a17dc3b907be 0x114c1b8c7f1056a))) (q (q (w 0xc34489833f08da 0x227c23686f4886b 0xee22e4c6f70992 0x1d451545d1870a) (w 0x259618087d29017 0x17e42f882ad0589 0x75a156c0a70b72 0x10c42264a2b83ce)) (q (w 0x2b5628e890e959f 0x2b5256dc7dd056d 0x2241a24ad58566 0x2b7e1d082b695bb) (w 0x2b8604580891121 0x2b8e42485f305f9 0x49c0b1806f0c55 0x19bc4a280c90dce)))) (q (q (q (w 0x9ec08b854f125a 0x15b42b982b70a06 0x50407986ff1446 0x13c4119850e822f) (w 0x1424277423389de 0x135421983550bce 0xbf42fb85e90bde 0xf7c1f0831d00a6)) (q (w 0x29542af86e90de6 0x11242448385002a 0xb2418d8ada85fb 0xbc4029833f15c6) (w 0xf7c1f083c50782 0x1bac37486f305f6 0x10cc11944d58912 0xabc2f586190c0e))) (q (q (w 0xbf426a86fe855f 0xbf61c2855f002a 0xee41dd80210559 0xc8408b42ad80a6) (w 0x19340298ae30636 0xf141e483df07c2 0x1bfc555841f0836 0x157c37886e90de6)) (q (w 0x45e1a386fb070a 0x11cc2a58a5f1535 0xabc18d87dd056e 0xf8415683c50782) (w 0x1abc37486f307be 0x12241c2855f0a72 0xbf408b85690892 0x2064376846b0df6)))))) (q (q (q (q (q (w 0x45e24486f1002a 0x1bac4df89e51225 0x1bec1c2855f002a 0xab6376846b0f82) (w 0x784157c31103ad 0x129424c849709ca 0x10f400a86eb055a 0x1f044ce846b0f82)) (q (w 0x1bac40c846b022e 0xee208bc6f1002a 0xae4132864d0792 0x13242a986f508b6) (w 0x45c37b843f0b92 0x2064376838508d6 0x1f4a08bc6fb0de2 0xe843f042ad8fba))) (q (q (w 0x10d42a5852905fb 0xc3419f82c9055a 0x2b84229834487bf 0xe341bf87f10a96) (w 0x1f4c54b82b50742 0xc341ef82ad0fc2 0x45c37780150dd6 0xf7e1328552855b)) (q (w 0x1bdc2ae84ed0b2d 0x10d64dd82b68837 0x10d4235c2b512c9 0x10fc54d847308da) (w 0x106c2e48a9a89ab 0xab637d82ad087e 0xc3448982b30fa5 0xadc17e89a28837)))) (q (q (q (w 0x2a941958a231152 0x125c24e81e70836 0xada20dc43d061a 0x157440a450994b2) (w 0x106c294c6f70a1f 0x1bbc27682ad0dea 0x1bec00a86eb022e 0xab61868370822f)) (q (w 0xb121b8c0f31015 0xb161dd83b90042 0xd0217dc38505f5 0xc4424e841b80be) (w 0x1bc408b8a6c89db 0x15ce1818aa0822f 0x299a17dc55f05f5 0x1f841f785c9817a))) (q (q (w 0x26942a045e9861a 0x17be296846309b2 0x1bd230cc505108d 0xae41704819902a) (w 0x8bc2eb42e18772 0x22a61788340908f 0x101c4a2c38f056d 0x259616782c91122)) (q (w 0x142a4d2ca290de1 0x1722285c5eb0c36 0xc3453f49bb8656 0x288e52586f693cb) (w 0xb243e882e9067d 0x10e4186896d089e 0x292e05d83ec9453 0x156437b89e50ddd))))) (q (q (q (q (w 0x224252ac6ff0aae 0x101c15b838f0346 0x25943e8846108e6 0x10e453f83030622) (w 0x64402a895294cf 0x17ac42486070be6 0x25bc4d4841f06a6 0x13ac37486f30752)) (q (w 0x1bb41e083c50892 0x289c37f84a1002a 0x295437c8a670dee 0x15600a86eb0dfa) (w 0x1bbc4b28a610fa1 0x29fc4f283030622 0x1bac52a8055113e 0xd0202ac6fd002a))) (q (q (w 0x144c27d41918622 0x276456489b88753 0x45c4d286ff00aa 0x275437640558de2) (w 0x154288854f0de2 0x15637e89a5022e 0x269402a85391141 0xc9c26f40558de2)) (q (w 0x181e181833e8be7 0x12f2468c35b11a1 0x259615b836108ee 0x205637b85571029) (w 0x14dc37a846d0bf9 0x11b456645fd8dfe 0x269615889fe92df 0x152c2a985150ba9)))) (q (q (q (w 0x14540dd8ad28bab 0x154c26f84e7097a 0x13ea4eac46d1366 0x275440c49d98716) (w 0x284a4ffc6f70aae 0x244c1c086ef05e2 0x175423b8407089e 0x54375896f134a)) (q (w 0x1bb42fe86ff13fe 0x2b42d6444f8dfa 0x1bc44ce844e8bab 0x15400a86eb022e) (w 0x17f60dd84e6889f 0x267628889a312ed 0x153c49683230839 0x7a42bc43238a22))) (q (q (w 0x99c51e84b309ca 0xc8c37683c90c9a 0x14442a7892d133a 0x45c37886fd089e) (w 0xc9c242405580aa 0xc8e2f984bc822f 0x26da08bc1171209 0x15437889a90a72)) (q (w 0x146411384fe80ab 0x22540158a3d1122 0x11bc26f845f0966 0x113e2528a5a844f) (w 0x28944ea835b12c9 0x17ce29a8a26890b 0x1bd421c87dd12f9 0x1bb43ff85370a22)))))))) (q (q (q (q (q (q (q (w 0x2b841678344912b 0x2f4086837f1122 0xab41f787d3087a 0x289c2f487e1061a) (w 0x5437586ed0a6a 0x100c33783f70dde 0x1bec2aa86f100aa 0x108437842ad8dfe)) (q (w 0x5437585e9068e 0x127425481d6933b 0x22844d9843d092e 0xadc08682fd133a) (w 0xc341ad836107de 0x1bbc201866f0bd2 0x1bac378805507ee 0x10fc54f45e9802a))) (q (q (w 0x21fc15d83ec934b 0x116c17082cf0702 0xaee29a854108c6 0x2244079838d07d9) (w 0x1d401582b70276 0x116c1a1846108de 0x100c15d866e85c3 0x1bac2aa83f70dde)) (q (w 0x1bc402a8505002a 0x10fc37689a50dfa 0x1bec15686ff0bd2 0x14d437b85551032) (w 0xab437f85e90dda 0x12c2ea42bb8df6 0xb04278813d0272 0x13240d783a7075e)))) (q (q (q (w 0x183454f86f50862 0x22841e288490bd6 0x1bb429a82bb078e 0x135c2f486f7087e) (w 0x1abc37486f3055a 0x1bc402a840107fa 0x1a4437f86fb0aaa 0xfdc4ce86ee835f)) (q (w 0xab637880550dfe 0xc041c88a87056d 0xfbc1f68925061e 0x42c36d88908577) (w 0x117a15dc2bb021a 0x224423982cb0346 0xc041c58391056e 0xb061f783ed061e))) (q (q (w 0x254c178880b0689 0x4340858891059e 0xaec21782c101e6 0x19bc3ff85370dea) (w 0x1bfc1fb86ef0806 0x5437586f100aa 0x1bdc37c86ed035e 0xe4455b42ad855a)) (q (w 0x68c167845e8577 0xb040868891074f 0xaec3ff82ad08da 0xfdc37784030cde) (w 0x1bac02a86f10dfe 0x117a156c1af002a 0xb3c1b0846f13c2 0xc041c58891056e))))) (q (q (q (q (w 0x17561f783ed061e 0xb3c079880b0685 0x288c2ea810d1122 0x6bc15d82ad133a) (w 0xfdc37784030cde 0x1bac02a86f10dfe 0xab637887e9002a 0x1bd429b899d1029)) (q (w 0xfdc37786ed055a 0xab602a86f10dfe 0x1bd416080f30471 0x5437585370762) (w 0x1bac4f28a268473 0x25bc24242c1802a 0x1bac372855b0582 0x1bfc1fb86ef002a))) (q (q (w 0x2052160c0550de2 0x1bac37f83ef061a 0xa141114485802a 0x16e4026827904ee) (w 0x176c09c80d30276 0x224434880130ab6 0x1214079810d0dca 0x17b411c82c10dea)) (q (w 0xaec15688a1078a 0x19bc0d784eb0dda 0x100c1fe84010dde 0x1ba437986ff07ee) (w 0x6be02a86f10d5e 0x2b1424b82af0931 0xa164dc8239894a 0x179416242ad887a)))) (q (q (q (w 0x1ba437982af9092 0xb061c28535002a 0xfd416083550841 0x1bb437c844907e6) (w 0x1bc402a86fb0dde 0x121613d89868583 0xabe2108355055d 0xb0411c8a5f11c1)) (q (w 0x14d437880550abe 0x1bbc37d86ed070a 0xab40d780150dd6 0x157c0d780150dd6) (w 0x1bb429a86f100aa 0x116a156c6ef0df6 0x2a62160c46d0fce 0x1f9c51645db856a))) (q (q (w 0x157c51382c10bb6 0x1bbc1c282ad087e 0x6bc37686fb0a6a 0x28f2160c0150dd6) (w 0xadc2be85230966 0x11c423784691586 0xb022f4c3f90cde 0x1bdc40c86f10fd2)) (q (w 0x1bb429a855f055a 0x154a156c6ef0df6 0xb0623a826984d2 0x183656289a11585) (w 0xf7c236855f144d 0x15437d82c10c1a 0xa1437542c18de2 0x6bc29a855f002a)))))) (q (q (q (q (q (w 0x8ca142c0550de2 0x10f414286f70862 0x193430d82c10dea 0x22841e283c90bd6) (w 0x14d41c282ad078e 0xfd41f9855f0dda 0x1bc437486f30dde 0x1bec0d7856900aa)) (q (w 0x1f4c3ee88a08467 0x1bac378830d133a 0xa160d78233002a 0x1532156c2c91551) (w 0x11b428e845d0496 0xb061568435056e 0xa1437b855d0be5 0xfb22f9c6fb0dda))) (q (q (w 0x8cc1c0837186e2 0x186c2f783428c37 0xb0437e86fb08b6 0x10fc1c083e90602) (w 0x8cc0d785f3050a 0x9422f7c0150dd6 0x1b943738281132e 0xc0416086fd086e)) (q (w 0x2d41f48285087e 0x2244085866f0176 0xfb443f85ef059e 0x6bc00a86eb0702) (w 0xa0454742c18466 0xb0427382030dce 0x42c33786e50be6 0xcec167887f1122)))) (q (q (q (w 0xe041f683e90bde 0xb0600a86eb0466 0x14d434882e1144d 0x1bdc2ae843f0dda) (w 0xc0418786fb050a 0x8cc00a86eb067e 0x1bec37685350fce 0xb0637887e90582)) (q (w 0xa1416084d51141 0x1bac11981af0de2 0xc345524285802a 0x1bac11981af0a52) (w 0x1bd4299843d002a 0xada119c6fb050a 0x6e451e42858656 0xb243eb823d08b6))) (q (q (w 0x10e4203850109f6 0xb041c082ae8583 0x8e437c86ed112a 0x1ba437984490872) (w 0xfcc1fa80150dd6 0x1bc43778055158a 0x382157c1af0466 0x14444bb860d1256)) (q (w 0x386377852f0dfa 0x101c23d83611035 0x23842be84f308d2 0xfe43378239094a) (w 0x1f0407085968473 0x8e415786f513ce 0x1540d782330dde 0x38600a86eb0de2))))) (q (q (q (q (w 0x8e623a82630a99 0x1bc43ff85111586 0x1bbc0d7823300aa 0x145c242857a855f) (w 0x139c1648203056e 0x17a400a86eb145a 0x3841578a2f13fa 0x1540d786ef0466)) (q (w 0xabe37887e90de2 0x2b0a160c327067d 0x1bf4170c511125a 0x1bd426485970a5e) (w 0x1540d78233055e 0x38437b85630de2 0xb8445040e18dde 0x1543778233035e))) (q (q (w 0x2b5a02ac0e10de2 0x7c425d88391376 0x14444bb80e18af6 0x3842bb42af9452) (w 0x17241f440e19452 0xdc2170c3011072 0x247c3158ae10722 0xb8415b82c90686)) (q (w 0x1bac02a82330de2 0x38428b87e9002a 0x8cc0d786f10df2 0x38600a86eb00aa) (w 0x28f416781a310e9 0x13fc05d823b1122 0x17221b8c87f07da 0xe4415b85d506c2)))) (q (q (q (w 0x12cc25883710716 0x89a1b8c5770af6 0xd0c22d830f09e6 0xadc164846f067e) (w 0x145c468851705c2 0x1540d780e106e2 0x38611980150dd6 0x228428889b3055d)) (q (w 0x1bc400a86eb01c2 0x38602a8233035e 0x267437b84c91485 0x1bd402a86ed0a6e) (w 0xb2c1a1405581c2 0x99c0f8829281c3 0x153c326857b08d2 0xf242888977125a))) (q (q (w 0x8cc02a86ed1142 0x1bc44d486f1035e 0x6be06480e880ab 0x165a113c3850775) (w 0x13ac4df42338ff2 0x1bac17989ea855f 0x1b9a00ac055002a 0x5202ac6f10b56)) (q (w 0x1b9a170c6ff0dae 0xdc600a86f90b52 0x101e00a842300a9 0xe1c28e84d90aed) (w 0x10de1c3851d0a96 0xb841b88407128e 0x15c200ac01500aa 0x2e40bd40558806))))))) (q (q (q (q (q (q (w 0xfdc50a402f805e 0xdc60e381fc85c3 0x101e186839107e1 0x230a234c4390939) (w 0x21c09d44858aae 0x14a610582a089ab 0x172608081050b71 0x175612a8289053d)) (q (w 0x17a610282070b69 0x60a2f7c3f91415 0x22fa2f9c205040e 0x95c2dd460d8a66) (w 0x18ae104899e8c37 0x17e2326c23b0af5 0x2f41f4466f809e 0xa3c2bd46af87de))) (q (q (w 0x1b961b384288daf 0x2c609680b10261 0x1bbe0f481ed0af9 0x1bc653d843914a1) (w 0x89a379c1e909c9 0x7bc03942278a6a 0x4ea0f7c1290256 0xada37ac0fb0822)) (q (w 0x73c24646f78592 0x164c2ca88dc8df3 0x127c24646ff8b1e 0x1f7647f83ee891b) (w 0x1f9e150827b0af1 0x126a3f4c1cf0921 0xc941bd437186e2 0x2de05b817e8fff)))) (q (q (q (w 0x1e020eec1dd1179 0x249a405c277039e 0x30c075481582b2 0x21d61b486389033) (w 0x154a448c2f10921 0x28ac24b489585d2 0xc3424e48a1893a 0x65c0ca88bc9187)) (q (w 0x8ac11e854c832b 0x23760e78272917b 0x24ae015802d08c1 0x7ea4a3c20b03f9) (w 0x1d448849878326 0x265e178848e9223 0x1fc63f88aa707dd 0xada475c2cb11d5))) (q (q (w 0x28841f6499d924a 0x2696236845c9343 0x214a4d4c2090541 0xb9416949b7884e) (w 0x26ee2c487d49373 0x12724eac47709bd 0x26624f2c499064e 0x21c31349e78b36)) (q (w 0x1dc31949fd80f6 0x2a224ffc9fd0d32 0x21c09e4a0b8b4e 0x1a540a9862e9427) (w 0x3e433b4a238e46 0x1a12513c7050d32 0x28a638986a701f2 0x1eb2517c4a90931))))) (q (q (q (q (w 0x21c34a4a3d8b52 0x243024a438e3a 0x2435a4a51801a 0x180252ac00f001a) (w 0x297e0078009001a 0x24006800f0d71 0x299e1fd856c94c3 0xd2536c3810d61)) (q (w 0x1f5c1684a7f859e 0x2a3e21c8460950f 0x2a6639382bd0e3d 0x126254dc43908b9) (w 0x15f42924aa1895a 0x19c44bd87088a4b 0x2a961c384e692f7 0x2872554c4a509c1))) (q (q (w 0x14442bc4aab87ee 0x2b0e2898112956f 0x2b160b184270d3d 0x2b261b68373056d) (w 0xfba566c1e714bd 0x2b6e1898ad3821a 0xda570c3f70ae1 0xdea00bc2df002e)) (q (w 0x22c3004037856a 0x85452f42df8112 0x13d421e4ae38426 0x2b9e02180e895cb) (w 0x2ba62c785830841 0x276e25289db11c1 0x2bae35285650d25 0x15f2576c46d09c1)))) (q (q (q (w 0x7a452d4aef8966 0x1a92578c4b315de 0x1ffc0fe81cf156a 0x27fc34c84d30d26) (w 0x2bc434a86270412 0x1474432881495e7 0x82457983870aee 0xa4433486270d26)) (q (w 0x1a44259857d0d2a 0x1aac404869a95e7 0xd6c1a388098a12 0x16ac1b2869f10a6) (w 0x56457983650d3e 0x1a5414886690c4e 0x2bce2598af10afa 0xfa41f68065021d))) (q (q (w 0x56c2d5880895eb 0xddc1b788530d3e 0xa44334869515e6 0x12cc1a38af10afa) (w 0x24ce2b389329013 0x2afa578c5ab0b2d 0x21dc52f4af388f2 0x224257ccaf315ef)) (q (w 0xdd415b4891839e 0x106442982e095f7 0x275e4eb84fc85c3 0x10e44f64afd8926) (w 0x13f421c890e93db 0x22c4562862695ff 0x6fc0eb899f0282 0x126c241818b0386)))))) (q (q (q (q (w 0x1a44105869314f6 0x22c635386950b52 0x1a742118ae10d3d 0x16a44588307064a) (w 0x156c34a82830d4e 0x144c35682b70d26 0x22c657f85030a22 0x297a562c3f70d39)) (q (w 0x10e427d8515033e 0x2bfe4e98a5e95c3 0x2bfa580c4390a2a 0x10e458084fd044a) (w 0x180418189449603 0x2c040f381d514f6 0x18024a2c2c9059e 0x279418882b7071e))) (q (q (w 0xb3c21c8945093a 0x11d422e49458592 0x12bc570cae114be 0x145415b830314f6) (w 0x10e44a284fb0a26 0x299c33444af8592 0x2f434e812f0ab2 0x13b430049458722)) (q (w 0x14ac121894489db 0xe44059897d0a06 0x12ac356899b09da 0x168424f832d0656) (w 0x15cc18186a714f6 0x13b63558439056a 0x23cc34f83c70771 0x131c2cb49458de2)))) (q (q (w 0x251425286a70b42 0x29ec34986910ace 0x1a7441586010622 0x1a6c1c0838b071e) (w 0x79c4c08a5e928b 0x10e453d849d0de2 0x7c4097866894cf 0x127c25f891903e6)) (w 0x48cc6ad0ab2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,770094),(11,9740281713278329225225),(23,116009685147786),(27,8265100726655300206736),(42,38690238463189493702164509),(76,53199119357155448965939336),(88,846764701413171340),(91,98416425255046),(96,63475173277808086433841299),(112,936862535436583047),(113,1906766880250537241395865460023310),(136,14631010459),(137,123709286916303),(139,623996742093032377856596467912),(182,1121498022846627984),(184,80273610948643),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(200,1058460275534053515),(202,17115838850114959986196219847254360074),(204,6855746634341390205314186816946246),(205,1324114368224616454),(208,623993417178057513059625566343),(210,126455112851590),(215,7859033637662579933320),(217,282282369181081190045405478946),(233,2150183021712667094620374800023562),(235,11544125578),(238,16616688737389691836617105506075492358),(247,61661120465599488792330378),(269,16107577488),(270,4058639506978097152017),(273,1378164161628233746),(275,4243174525351855054870),(277,133052988022930),(281,9150620958851165175902),(283,7545373322689643506665528954126420),(284,136905574113449),(308,136904768299161),(322,130306356682952),(342,1121523315976560841),(343,1135044011469906035),(349,133605360902291),(351,139104530219189),(352,1067467474789310662),(353,12027664488512367419398),(354,6612357715470792692375182931247176),(355,12027736550504451858438),(367,932325396946477086),(368,4612122917624928018464),(377,123709353361454),(379,127007620407462),(381,4219253740403366448772298970955863),(382,1103511116020621519),(383,12175328519691929477130),(389,10779845867531586967069407935416130267112863711266),(395,8634062628077853425802),(401,9298244509318241714379),(408,1139547611097555113),(440,71335294236765365886902286),(447,1080987070167130256),(449,1085496717980950733),(451,132506252378321),(452,12470512453668838203410),(467,127558852665479),(468,1121529913046376658),(490,3579091721102299471894),(495,16712007833),(515,8966176086145690189971),(517,436866758121570326),(525,936862535503929483),(537,194620672491619),(538,9335174029561348849864),(539,1139547611097473233),(541,15705358563),(542,16242229475),(543,16242262243),(551,1139543212648112304),(552,36876591452328371157786706),(555,136355885244595),(564,1094503917571096746),(565,133055605498061),(578,4722929494952654897212),(582,8744306190573187645482),(593,13429788193594314162220),(599,75264598447103408885784606),(604,355801414938869777),(606,9298244509318241714380),(618,3468343696068628963354),(622,1067481768574460076),(630,614091710400100365042952749086),(644,1139547610761756872),(645,2434178864865468816033824912195636),(646,127558852591785),(647,4722897970854775021662),(658,9150688575525389566132),(660,4722875425365692899360),(697,1085496717980852429),(726,14351864145614343323654),(727,1035941727305842822),(728,14499438098204019736582),(729,14647012050793696149510),(730,14315123789751604543522),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(736,14499591230488700059682),(737,38689795628729639025369120),(738,14794739135668052885538),(739,6693467548053696636604553487810630),(740,123615100291544634567647238),(741,120410416038027),(742,3186983),(744,35667554853156912508887110),(746,4722929499347882516512),(747,34458075442046894512341010),(749,1139547061408899277),(752,80273610948675),(753,2028448957264014187361744988487686),(754,3187015),(755,14647165200672710262850),(756,117269494144196338226946082),(757,14942313105852063088706),(758,15052993570294320398402),(759,3579091738698311016477),(761,122105197422654854925770786),(762,80273610948709),(764,262466865186225991416331452422),(765,3187027),(766,1085495067505270953),(767,4722803367771655045151),(768,80273610948638),(769,1035908187906162790),(770,1089951383434608754),(771,1058460275534569670),(773,12684976266),(774,4722884457306845331515),(777,1080944184179867760),(778,702641815480746012),(780,4722929499351238279228),(781,1012671525831125987457279295522),(782,1116972981198831736),(783,1053922586415644778),(784,562985691509096496),(788,414381198463688735),(789,38690238206452975504982033),(805,684627416971264024),(806,139104596959411),(822,508942495175229478),(823,262466865186225991416331493382),(839,391845605254864921),(855,14698496147),(856,463919145969926223),(858,80273610948666),(860,80273610948672),(861,436892596644823057),(863,927821796849270862),(865,98967590600790),(867,981864992377716826),(868,1008886590141939808),(869,563003285842886688),(871,4538173794148566745102),(873,9150593937250581954592),(875,139104596959389),(877,127008761307271),(879,119860996235443),(881,1135006073687965820),(882,123708950970513),(887,16979992749),(888,76171292834334579537576138),(889,1085497266528559277),(890,409845160357371918),(891,1040448076048335047),(892,36876296268389996135145519),(895,76472638458147151798878303),(986,9664602161),(987,508960089509019718),(988,126457662546031),(989,113813010628689),(990,113813011112078),(991,4464621033075656900678),(992,16108011631),(993,4058499894839557218321),(994,4722659247634904252433),(995,409860003831472150),(996,3579078213603831308310),(997,9150566911255912128534),(998,94017909022854),(999,1008859099196284955),(1000,1094503917638443206),(1001,133055605539018),(1002,4722911454161906434073),(1003,127008761258150),(1004,4722897968105123438651),(1005,8855473062466563088465),(1006,986402681496617099),(1007,4722915986902954598494),(1008,129207314825423),(1009,9150666051479267770566),(1010,116562259992721),(1011,76473561164653150727438368),(1012,36876296263881447094837295),(1013,9039999100585275777226),(1014,4722875425365424463904),(1015,8855139778499468304443),(1016,76171182131347190535807178),(1017,15705260155),(1018,15436030071),(1019,131956831281259),(1020,16644882551),(1021,3468397745861227175950),(1022,3579078213603831308302),(1023,8265082710607321956496),(1024,4058765613815044628494),(1025,4058765607767663427598),(1026,495454786104311822),(1027,1008885485730537503),(1028,1139543210903052318),(1029,579423642732894320425240485914),(1030,1013423728900579470),(1031,38690238350587407248916509),(1032,1135043461982617785),(1033,7785057475544413298758),(1034,4722659249284238778385),(1035,139104596893867),(1036,6789122481387425939603),(1037,1139543212648366288),(1038,1139547611231568050),(1039,132506252337312),(1040,136905574195401),(1041,80273610948694),(1042,6235720156976914792584),(1043,15033442334),(1044,123155503915032),(1045,1785951),(1046,707150362641645626),(1047,138553095839802),(1048,15033442362),(1049,1135030260057505857),(1050,123159933100122),(1051,1134987379708313724),(1052,120410416455834),(1053,1013426478417297472),(1054,16912449631),(1055,1687647),(1056,778304),(1057,138555109113975),(1058,136354475204704),(1059,34458075464564892649193490),(1060,14315123807345938333762),(1061,16643973178),(1062,16643973150),(1063,131955220668446),(1064,139104933011640),(1065,1835103),(1066,120410281820299),(1067,136355683164224),(1068,16241320000),(1069,4612235522460697346142),(1070,1139547611231699122),(1071,1094504467595583658),(1072,4722803382616874156064),(1073,16644055165),(1074,16644055070),(1075,1139547611097473208),(1076,136348099592257),(1077,139104933011688),(1078,16644055153),(1079,1121524407836917846),(1080,136355549806721),(1081,16644833409),(1082,8892339564757392293904),(1083,16980582581),(1084,778286),(1085,936862535235272838),(1086,126455112851593),(1087,120410617798795),(1088,126457662529566),(1089,16912441374),(1090,1134992872366907451),(1091,1089956879381569597),(1092,37783433291899545095233565),(1093,113257147269167),(1094,13825335360),(1095,16643981407),(1096,61357486846451205206925359),(1097,1089999759597133854),(1098,136903225057464),(1099,9150670557827942449320),(1100,131957099716711),(1101,16241320039),(1102,126454307012635),(1103,16108044399),(1104,129207784521866),(1105,1053965465556877359),(1106,128657893744736),(1107,129206173802669),(1108,114363101986891),(1109,1040445877024571527),(1110,562985691307573277),(1111,4501487472134567878682),(1112,5050921702712615728931026895257630),(1113,9298244509318241452204),(1114,101716705247376),(1115,797197610338566158),(1116,4058765613814977445902),(1117,2068998919981883390543564107759622),(1118,9187568547372878684306),(1119,4722897970854976274491),(1120,4058576456033222402062),(1121,1058470171944542378),(1122,936862532081139847),(1123,338961285132181299076296216168329539706912),(1124,851250702679736352),(1125,72846488431803294284185632),(1126,36876480744837932821069866),(1127,136347495784491),(1128,132505379938511),(1129,316950433490470860304020889629),(1130,129207784136843),(1131,1058466322848465038),(1132,129207784038539),(1133,1139543212648317098),(1134,4501487472134567903279),(1135,4612230989720387518496),(1136,139104597450987),(1137,644075223075119146),(1138,16980476085),(1139,133605361361098),(1140,134706416476306),(1141,1085481323139809415),(1142,1085497268072218825),(1143,851250702679670816),(1144,132506990485703),(1145,16175079631),(1146,1058466323049865370),(1147,139104932765884),(1148,131951059542065),(1149,1080943079768596527),(1150,1040445877025054862),(1151,114363102093451),(1152,702630265642000443),(1153,38690090871222506590363704),(1154,9150670557827942711496),(1155,8744306190573187448874),(1156,103915929870492),(1157,116562259968199),(1158,58828167438379),(1159,1121530463741853896),(1160,5276250742471822540847),(1161,1035942277397692616),(1162,4169459582458442948622),(1163,810746350761476242),(1164,41875550232374965917706043951478693918),(1165,1139544311555858642),(1166,16912490593),(1167,4169401061505165950993),(1168,932353984919879819),(1169,129207314784410),(1170,133605361361050),(1171,4722659249284238802973),(1172,1058466322915647686),(1173,127008760782983),(1174,16712106153),(1175,553960348433203222),(1176,596749969572003696644192960572),(1177,3468402267056396263453),(1178,391830761847865369),(1179,562985691509047322),(1180,4722915988552356315230),(1181,563014831990120539),(1182,1099011915513651410),(1183,3357699267020460384281),(1184,16980541613),(1185,1053962723422486732),(1186,2709860445432155447860534994626155434373333022),(1187,4169459592354651783182),(1188,544971293066723360),(1189,1080987619922919581),(1190,4501537040870950027329),(1191,9039481123398356893784),(1192,9039954005207722934360),(1193,563012083009732682),(1194,1121528813870252208),(1195,14698496027),(1196,36876591452328370553708631),(1197,3468253615829677219862),(1198,1121531012893655225),(1199,563003285842771994),(1200,936862535235461264),(1201,4722915986901679333423),(1202,76171514199766512648708300),(1203,38690090871215907842564121),(1204,4722915988552020713566),(1205,4722897968105995878491),(1206,1139539913509396685),(1207,1121529914053189863),(1208,33249039131134402605867025),(1209,8707921672962785788108),(1210,3468343687822224572433),(1211,139104933011692),(1212,436896994691334169),(1213,539789009958194154110284415008),(1214,1099011914909565140),(1215,9187573055373639852232),(1216,132506655146153),(1217,38689205319405182030258208),(1218,38690238350587407987572768),(1219,752161614132011050),(1220,126455716831366),(1221,1139544862318100653),(1222,123709018054801),(1223,76473708761179823231574216),(1224,38690238350587407785787421),(1225,6789163015433339715729),(1226,698105773145972761),(1227,7489927593561005318186),(1228,4722929497701635309627),(1229,9298276039463033012434),(1230,1094495119666118810),(1231,4722929468561154244640),(1232,1139531116543705242),(1233,1121530463809020113),(1234,1121528813870399654),(1235,1085491219147604103),(1236,4722659249833927507985),(1237,76473450479738995181469900),(1238,9335174031211086119112),(1239,70730646931628794983317704),(1240,36574359983911165934452806),(1241,136905574195431),(1242,136905574211794),(1243,1310815),(1244,128108541304966),(1245,4464539943539661078553),(1246,3468379716619243560974),(1247,1135044011537342665),(1248,9335137998015416770772),(1249,136905574121625),(1250,130307229122760),(1251,114363102478471),(1252,139104530301141),(1253,544999334170386520),(1254,16712106137),(1255,38689795628729639025442895),(1256,127558852821161),(1257,136904701657257),(1258,1121528814205796553),(1259,136905574211810),(1260,1099011914909573333),(1261,139104396075189),(1262,129207314825421),(1263,35667112131297494145056847),(1264,936862535235461255),(1265,36574359898330127221178393),(1266,129207784546474),(1267,4612217505313207337019),(1268,16712097973),(1269,15101231311),(1270,1099011915513651385),(1271,136905506963637),(1272,4501415413990170116127),(1273,8560329705973794537671),(1274,1044962122311254216),(1275,4501415414540529909791),(1276,1121528814205984976),(1277,833236304170188832),(1278,79170139185167),(1279,113259361722383),(1280,8671005666267071373512),(1281,136905506832565),(1282,4169428084752130891850),(1283,28412966760142583349092377),(1284,72544035255679487509848158),(1285,4169401061505166336032),(1286,133605831123122),(1287,123709286867144),(1288,16711852213),(1289,3468343696068628963350),(1290,3579091739248066830368),(1291,4722803380417381130272),(1292,355801964828901393),(1293,4722929486155488100384),(1294,4501442453732627988506),(1295,8486488676587890385096),(1296,139102516830396),(1297,123154966511649),(1298,1121529914053157077),(1299,113260167282715),(1300,131951865233435),(1301,15906201738),(1302,8634058125577939419334),(1303,1085496717980573866),(1304,16175079636),(1305,4722911454162711740441),(1306,14697455643),(1307,1139544862251368652),(1308,127004801384586),(1309,12507189738243388162054),(1310,1135039056150757441),(1311,3357699252176986284057),(1312,391848903789723673),(1313,113253993013263),(1314,9335151449979218165792),(1315,9335137995814782738576),(1316,9335115417333908570144),(1317,120410617569427),(1318,542253403987059442421978095641),(1319,120410617815245),(1320,8929034874177625145458),(1321,1139547061408858324),(1322,98967590600762),(1323,4722659247634971303953),(1324,139104932954325),(1325,132506990485680),(1326,9039454100151123853394),(1327,98967590600734),(1328,98967590600768),(1329,11879669898),(1330,4722897970854976381022),(1331,623995230714383405592677351454),(1332,139104597450957),(1333,139104060055725),(1334,950316152130297935),(1335,1139543212715278509),(1336,76171477315286115515269330),(1337,139104060022941),(1338,70124486732194071539032209),(1339,1085494518957547718),(1340,1103448436743397464),(1341,1094504467595583690),(1342,76473745663681217957617864),(1343,69823103782471361639809159),(1344,127008761258119),(1345,1058470171944501387),(1346,129207784661131),(1347,8523413688832652263558),(1348,38689795628729638756933664),(1349,833236304170287136),(1350,16175079625),(1351,1094503917571063974),(1352,132506252378272),(1353,8043735295270669877451),(1354,316950433490470847659435851833),(1355,9298280542513911357651),(1356,126449139376192),(1357,1094503917638443174),(1358,8929278094398979686604),(1359,136905372786914),(1360,1139539913509019818),(1361,1121528814004502732),(1362,1085495068646342832),(1363,1058470171004977307),(1364,1139543212648366256),(1365,4612235510914348630042),(1366,3579060181061500878873),(1367,8892389116998885998797),(1368,4501275802401184669725),(1369,15638208713),(1370,139103993151661),(1371,1139547611231781052),(1372,1139539912569716924),(1373,139104932921525),(1374,139103992914077),(1375,16712007849),(1376,16711999657),(1377,9187582064221826457807),(1378,981853444753825822),(1379,8892375593004521857169),(1380,123709286916241),(1381,1094498968963268755),(1382,1067452079210299422),(1383,35667554925223303713710150),(1384,4612122917623988445215),(1385,120410080518283),(1386,1139547611030405333),(1387,130306826453197),(1388,914299451417124962),(1389,129207314391179),(1390,932356186828841099),(1391,134704336044232),(1392,5050921701201273946426960959078430),(1393,1085466478122246174),(1394,134705611301043),(1395,7416311777694326096017),(1396,553996086386753568),(1397,15704481822),(1398,1121528814205984944),(1399,139104395690157),(1400,4501537039220810170433),(1401,16712081577),(1402,120410617381010),(1403,1139547606466494494),(1404,1139547611097038878),(1405,1085484072456257681),(1406,9187577560623004606667),(1407,9187519004478174232606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc44580c2290c01 0x13ec28d851714ce 0x13b415b8a0d128a 0xb2425786ab109a) (w 0x12be15c8439059e 0x15f427281e914bd 0x62c0eb44ed88e2 0x25f428c84ed090e)) (q (w 0xad419286df1336 0xb344fa8495062a 0x12bc03382290c02 0x258c34844ed8872) (w 0x145c35688830b32 0xc1c15b838b09f6 0xb3441f884d09da 0x1a6421c82290c02))) (q (q (w 0x13b603386ab095e 0x1b7e16880070725 0x18024a2c2b7060e 0xac416689730722) (w 0x13b42808a0d128a 0x12bc21c849500ce 0xe44189860089db 0x27f419c49639526)) (q (w 0xbc446c805b013a 0xc54525860093fb 0x297c0da869113fa 0x8f425284ad109e) (w 0x258c27d85011336 0xb3417387d7107e 0x1a6415c82b305c6 0x13b44f28499095e)))) (q (q (q (w 0x1c16849fd8872 0x62c51784869497 0x292c30081a113ea 0xe2c27d851b0a2e) (w 0xadc24c84af0626 0x10e427689e513fa 0xc5400282d09497 0x27944fe8a4b14cf)) (q (w 0x13b6257843909da 0xadc36f84ab1335 0x8940d046df8872 0xad424e8a7b03ce) (w 0x19224fec439141a 0xe041d180ed13c6 0x145c24384fb0382 0xc436f89fd094a))) (q (q (w 0x21344fa82d1004e 0x10e434e840f0d36 0x1aac25786990572 0x682207c4ed14f6) (w 0xe2c27d851b0a2e 0xf2c2f341a1856a 0x171c1dc85f70786 0xe0404e862706a2)) (q (w 0x213c243899b037e 0xcb419584ab0d4e 0x68415b831b0706 0x27d4168892b004e) (w 0x1a5c34d883f109a 0x1a6415c84890d42 0x29ec0f386ab095e 0xf4c21c84ed093a))))) (q (q (q (q (w 0x80c04e4027881e 0x134c10081fb13fe 0x1a6446c80590d22 0xb8c276849d038e) (w 0x1f5c0c984af05ce 0x13b44508439004e 0x79c57f40278872 0xb344b18a7b093a)) (q (w 0x144c25784390562 0x2b3202cc0270a2a 0x27d44f28a7b08ea 0x10e402c82b7128a) (w 0x9c28a8513095e 0x29ec0f38ae080b3 0x1a7a0d0c0270872 0x1a6415c84230f6e))) (q (q (w 0xc9419389f90d4e 0xadc4f281a105e2 0x9c28a8513095e 0xb3458041a18872) (w 0x10e402c85010342 0x16421c89d680b3 0x2bf424e4059804e 0x9c02c81d50932)) (q (w 0x9242a941a18872 0x144c15b84730fae 0x297c0ea89e50342 0x9c02c822513a6) (w 0x27944b141a18872 0x16400284af093a 0x10e40d08a0d0a02 0xb462118852859b)))) (q (q (q (w 0x145416681d515fd 0x9c02c81a109fa 0x11bc15b40278872 0xac43784059894e) (w 0x145428c8059090e 0x297c11284fd141a 0x6e403381d514f6 0x9c3e8843908c2)) (q (w 0x75a166ca2b0343 0x22c218dc1a1031e 0x13dc295847308da 0x1f4418d82cd0742) (w 0x68c30043c3804e 0x13f2207c0bf0797 0x15a40d0840f0786 0xf0e013843908c2))) (q (q (w 0xf2e23082290795 0x1ab40f182cd0af9 0x6841e585010786 0x11840dc831b14be) (w 0x68601387d10872 0x6e425682bf14bd 0x126401387d108c2 0x2452166c4390342)) (q (w 0xc4404e862713fe 0x11840c983cb11b2 0x10e40d0849d004e 0x14ac27e8691098e) (w 0x121c15982e905da 0x9c3e884610372 0x7cc0f6818f0d4e 0x126416689e5097e)))))) (q (q (q (q (q (w 0x24620f9c4390342 0x1a7434983cb00ca 0x283427d838b0746 0x7cc23982b70a26) (w 0x9c3e886a70b36 0x68424e89e50932 0x7ce16686ad0872 0x16452f82251419)) (q (w 0x11840dc81f3145e 0x68424c80270fa2 0x19408a40278872 0x686186834080b3) (w 0x7ce48e88330e45 0x193a166c2910b01 0x121a18dc717079a 0xf3432d43c385d2))) (q (q (w 0xf243c343cb878e 0x195a1e5c3cb0cca 0x1922207c75d07a2 0x2fc11544af87a2) (w 0xdf205fc23d09ee 0x1da2276c2b3056a 0x1d1a207c3cb081e 0x1e1228dc6550792)) (q (w 0x27fa2c0c6630792 0x1aa22e3c36506ee 0x14b435185e7804e 0x11e445946918a5e) (w 0x189c0b1869e8dbf 0x146436b4807900e 0x20ce07c813a8daf 0xada458c0c701e1)))) (q (q (q (w 0x133440045238a46 0xa040ad82a09167 0x13760f684dc922b 0x5a403c8071445) (w 0x167c4cf4017835a 0x24661b78ac6835b 0x275248bc00f122d 0x166430c491d86c2)) (q (w 0x12162cd84848c33 0x22224a2c40d044d 0x10443fd48898822 0x174629a85d08ff7) (w 0x17524b1c143147d 0x102450545998b32 0x170e2d385c28bab 0x142a37cc5650df1))) (q (q (w 0x62c36f450b888e 0x266e1588a1e8dbf 0x28ca4cfc59b133d 0x10341f249d78b46) (w 0x27f6202841e93c7 0x26f20cac1730329 0x130442d49bd882a 0x282e20983b890b7)) (q (w 0x1b4a50fc5a30841 0x169446546d390e2 0x22262ac888890e3 0x170a2e8c40d0ba1) (w 0x133437c45c38812 0x17be20285ee8df3 0x251a315c59f0c55 0x167440748cb898e))))) (q (q (q (q (w 0x275e0b089d6901f 0x143a42dc55710b5 0x16a43f6450f8a66 0xbee20682fa9447) (w 0x2992206c5ab118d 0x14ac27e48c78a6a 0x1c0874a2b941a 0x2b242124a33800a)) (q (w 0x1efe26187be947f 0x27ca525c03108bd 0xfba4f9c7d10872 0xaf45054a65861a) (w 0x1d6415e879e9527 0xd0417889e2958f 0x11743eb8486959b 0x2bf642a899c95c3))) (q (q (w 0x2bfe24b806703ad 0x19c5314b018932 0x1532531c85f14f6 0xe144f142438486) (w 0x12644f284be9607 0x34007861c960b 0x2a1c2304b078012 0x1418885ae950f)) (q (w 0x137c19684bc9613 0xfee1fd8618865b 0x149625985251315 0x24006800f0301) (w 0x2c36007817a9617 0x12122e2c5c50bbd 0x17430045df84f6 0x2c461e68944961f)))) (q (q (q (w 0x2c3a589c51d0a9d 0x8343134b0f8052 0x2c5e0cf8a86962b 0xc2a58cc2bd0d31) (w 0xc34489430b857a 0x1aa401386a49227 0x97c1318b0a804f 0xede1db813c9637)) (q (w 0x3c00680090c3d 0x3c004817c963b 0x3400486be963f 0x2c4c15b4b21801e) (w 0x134426687969647 0x2c9e07c867a964b 0x1532594c13b0ff6 0x13342474b2b8a22))) (q (q (w 0x9da247c565039e 0x24d432e4b2d8aca 0x2c9e0848b26965f 0x1c422a4c5490af1) (w 0x1b22598c5610aba 0x2cce006800f0012 0x3fe07f81090cd1 0x1c1a59ac0fb0ce1)) (q (w 0x2cde327869301a2 0x2ce60a5814f0c71 0x3400780090c05 0x29460078a509677) (w 0x139a59ec0771165 0x105c19c4b3f86d2 0x2d0e105829c9683 0x2d1612c814d1445))))))) (q (q (q (q (q (q (w 0x138a5a1c27b1685 0x147c43944e386d2 0x21c3a54b4783e6 0x2d2e03b813c9693) (w 0xada5a6c46d0aa5 0x214c2cb4b4f855a 0x23ec3da872a96a3 0x134c266875091f7)) (q (w 0x16a42d287aa96a7 0x2d5e25086f896ab 0x27c04d81bd0431 0xaf4267833696b3) (w 0x9f412a829c96b7 0x16ac4774b5d8b0a 0xd943ae816316bf 0x4ea5b0c3690c6a))) (q (q (w 0x2d960848b6380ee 0x1fea5b3c59f0e3d 0x1dc34d4b6980ea 0x2db61fe85ea96d7) (w 0x6ce2b0827f0365 0x2dbe20083fd0bd9 0x2db25b8c3cf1305 0x6c0cd44018802)) (q (w 0x186a00dc1fb03fa 0xa843f6827f04fa 0x21c34d461b8416 0x2dce03a81a096db) (w 0x6a5bac7d7056d 0x1c1a00dc5b50b9a 0x98458545b5835a 0xd34494874696ef)))) (q (q (q (w 0x2db41614b79868e 0x2dee1298a2296db 0x1fe429684390ecd 0x22c4554b7d8ed2) (w 0x22a603a88a896ff 0x100c3ad82bb0cf1 0x13044f34b8187ee 0x2e1618686ae9707)) (q (w 0x261a5c3c9c71045 0x5940504987838e 0x2e2e18689c69713 0x15c229dc53b053d) (w 0x124229dc53b0b16 0xd022b8c277146a 0x27da51ac089061e 0x16b24fbc2830ab6))) (q (q (w 0x80c0d64b8d820a 0x2e46236854c971f 0x2e4e141859f053d 0x1d6a5cac99b12c9) (w 0x2b46178830d15a2 0x2e041f7810d170d 0x126a5c3c3f70eb6 0xc3c4114b978606)) (q (w 0x5042154b9996fe 0x2e7643785529737 0x5040aa84270eb9 0x14045068392973f) (w 0x2e8e51283869743 0x1b0a5d2c3591335 0x2aa25d3c28f0522 0xbac2734ba988e2))))) (q (q (q (q (w 0x16ac15042eb85da 0x2eb60b384269757 0x3cc08483ef0eb5 0x2ec62d482a2975f) (w 0x24525d9c5111259 0xddc21649158b56 0x2ed62b28762885b 0x1d9a5dbc5110af5)) (q (w 0x13442cb4bb98ac2 0x2ef610581ac9777 0x2efe141859f1515 0x123a5e0c42f0df1) (w 0x1be2247c4a105ea 0x11cc2a94bc3893e 0x2b465688468978b 0x17fa5c6c1011719))) (q (q (w 0x145c4ec4bc78b56 0x2f2e25882b69793 0x152c5e6c51d11a1 0x21bc3a384a513f2) (w 0x1d8426384d30eca 0x23b2437c4cd0ec6 0x18c45048ed85ee 0x1d1c186846907de)) (q (w 0x2f3e21c86ed010e 0x16da5e8c2b50869 0x15ea5e9c08300fa 0x12942724bd58a2e) (w 0x18d40b48a9097af 0x2a4610582090eca 0x2dd621c851716e9 0x27aa5ecc3771319)))) (q (q (q (w 0x9ec5db4bdb8a2e 0xa0c5e3875c97bb 0x1d925f0c70717bf 0x2a044114be3977a) (w 0x24941838313056e 0x2f3c09d80f3175e 0x2a063fc870716fa 0x2d425becbe10ed5)) (q (w 0x2bc25a8c75d0b56 0x2df434d4bcf8ab6 0x2a1e21c8a8696fb 0x2b425f0c53b0b2d) (w 0x1d842668763038e 0x2b46269874709a2 0x2f961868a831141 0x10e456889f70eb6))) (q (q (w 0x134c3b187610e8e 0x1bb438384cd09a2 0x2e1c489811695a3 0x18d4200836905ae) (w 0x82c10485f30eca 0x1b043af8735035a 0xfdc3ad84030cf2 0x1da4429855b17c2)) (q (w 0x1dac3ae85ab0506 0xda45cc8b86822f 0x82c10487650c6a 0xfdc3ad84030cf2) (w 0x95408b81ad1702 0x156c5688be10dda 0x1da434d815510a6 0x1d7438385ab0506)))))) (q (q (q (q (q (w 0x17ca08bc76b16fa 0x8142eb4b878802 0x29c0e788b304e6 0x2a0409e813b0ec6) (w 0x45c3a38087179e 0x95412b875f1702 0xfdc3ad86ed09d6 0x156c5be8ad117c2)) (q (w 0x1da434d815510a6 0x1d7438385ab0506 0x14b45e741178ed6 0x27dc0fb82a09503) (w 0x7de0aa82830b56 0x36c46b802301d9 0x3240868823059e 0xc343e983ef0d5e))) (q (q (w 0x1d6c30c84030cf2 0x1d8c3b0874703ee 0x1bb426684d109a6 0xa0c3ae88531502) (w 0x1a6c3b387690e0e 0x94c12c8657022e 0x45e3b5876916fa 0x1dac3ae8ad10d35)) (q (w 0x97c13186c283ef 0x1b0c1c58a0293ef 0x129c23c8477056e 0x280e27284e70952) (w 0x24c2540c5130a9d 0x18ac101863506d2 0x156c2d583f7035a 0x24c63ae81550506)))) (q (q (q (w 0x1a6c3ae8155171d 0x1f82568c7070ed6 0x280c4688b7d8716 0x65410381fa9703) (w 0x8bc08281010bae 0xa0c2ad8273165a 0x144c4ec4195839e 0x1b0c0ec819493b3)) (q (w 0x2e74224843b13de 0x1d8c36f8bdf04a6 0x24c43ad8ad11702 0x1c1c3af873509ae) (w 0x7dc27581170ed6 0x126a0cac6ed0d36 0x14a20ecc1e103da 0x2f8a498c5ab0506))) (q (q (w 0x554383876b032a 0x656376875d0d36 0x1dac34d81550359 0x26d2568c7070eba) (w 0xadc4dac5130716 0x18d41b783751703 0x2b4410182091406 0x1d1c04387fb0eb6)) (q (w 0x1a6c0aa86ed032a 0x280e383875d022e 0xa0c34d82530bfd 0x1c1c3ae85ab0ed6) (w 0x139c25a8aa28bff 0xdbc57d44b589ca 0x2a0425ac4b515a3 0x112421d89ef0d86))))) (q (q (q (q (w 0x45c36f85ff173a 0x18d40fe820309ae 0x280c3b181cf1182 0x1d1c043870703ee) (w 0x656376869b032a 0x1bb40ca85290ec9 0x1dac141869b02aa 0x656383875d0b56)) (q (w 0xa0c3ae85ab1515 0x211a0fbc7070ed6 0x2b613b8273015a 0x183204fc06f013d) (w 0x7dc5ce85ff89a2 0x1c1c3ae85ab10a6 0x1bb40ca8767022e 0x1d742d585290e3e))) (q (q (w 0x1bb4383876b0506 0x55434d41178e3e 0x1d7438f8117032b 0x90411f8578822f) (w 0x1b7e49c876683ef 0x211e3b3852d117d 0x22fe3b3852d16a1 0x165a460c3830a11)) (q (w 0x14b43b349399136 0x2a0606c88229407 0x15f257dc60d0ecd 0x94c2d584a51192) (w 0x27460e089d09733 0x94c5cc87ed0ec9 0x3b25ccc75d0b56 0x14643f34b9d8086)))) (q (q (q (w 0x2bfc46d47e78b56 0x225c10187e7087a 0x1c7c3ae818d031e 0x1d723f3c117094a) (w 0x2f3e38f8aff96be 0x80c08b84a50afa 0x18d41048bce97bf 0x238428b82b706de)) (q (w 0x2f7c5eb8a5b0afa 0x1bb408b84a50e3e 0x75c0f18524979f 0x10f446d849700ce) (w 0x45c25287e7179e 0x2f3e21c82be8fcf 0x15f25efc9db022d 0x2ea43618be183c6))) (q (q (w 0x298e2528a6310be 0x2f9e2d588ef0af9 0x2fa610184a50eba 0x2fae2cb84d30e8d) (w 0x1d742d5885316c2 0x18d41b48bea96c3 0x2f5c2be8b610412 0x1d9c296856117d2)) (q (w 0x12943f38bdf14c6 0x1d742d588530e0e 0x1c7c08b86ed0ed2 0x16ac28c8a448fcf) (w 0x82c57f4a638416 0x2d86376871f15ff 0x2de457483cf16d9 0x7f44d881970572)))))))) (q (q (q (q (q (q (q (w 0x17c413681b303f6 0x1fb412a861b0542 0x1d6c2d58219034e 0x1fe41058af10ace) (w 0x1d7c3608489098e 0x1d943b487610e0e 0x1bb438f88530eba 0x12b453543cf8fce)) (q (w 0x18d21e7c117079e 0x71403d82e91712 0x64c0cb80750586 0x19e40fd81fd089a) (w 0x17c4140826d0366 0x195c30d82a1008a 0xadc12c825505ae 0x15ec25585170fda))) (q (q (w 0x1b0c5b081a70afa 0x15843b38a630b56 0x1224263820b15e2 0x1194383875f0d82) (w 0x214c3ae81170dda 0x12b45f340458e3e 0x1d843fc83cf008a 0x45c5cc87690eba)) (q (w 0x1c7c3f387650416 0x12ac5ba40458dda 0x9ec2be857b032f 0x16ac361819f0542) (w 0x217a0d9cbcf0416 0x62c2568ae1130e 0x82c26384390366 0x131c02288470eca)))) (q (q (q (w 0x214c38387e70eca 0x45c38f875d0b56 0x8ca022c7690dda 0x15943ae85ab10a6) (w 0x6ce3b184cd0e0e 0x1334383856516a1 0x2d7c5e185788467 0x1c1c28c82bf085e)) (q (w 0x124419084a28587 0x9fc00d42d78df2 0xb0c36181a71756 0x1b043af823316ba) (w 0x73c26687690eba 0x2bba0d3c4490e0e 0x16ac0d382a104f6 0x16ac42986df0eba))) (q (q (w 0x13342b287690eba 0x3f42eb41a78e0e 0xa3c33c827304ee 0x73c2b2875f045a) (w 0x2f0207ec4eb0e0e 0x67c270845d093e 0xdd4273422d88e2 0x3f42bd423388de)) (q (w 0x1c1c11686c30a32 0x12c428b82b681fb 0x9ce13d857d0af6 0x13941b789c9056d) (w 0x8cc13980fd0966 0x81c1028635117e 0x1da40d382030412 0x1c1c3b184cd0aca))))) (q (q (q (q (w 0x133400d40fd8366 0x95c15141a7839e 0x9f413f820b034e 0x1d942d584490a52) (w 0x1d7c36087070ed2 0x1143b181b301fa 0x1bb408b875d0e3e 0x16ac4778ab6808b)) (q (w 0x16ac3838afb094a 0xdbc28440fd8ec2 0x2f5c52d8635034f 0x129407e82030412) (w 0x27da07ec76109a2 0x6ce28888511316 0x1344150827b1272 0x2142139c7070aca))) (q (q (w 0x184425142c39516 0x1be424885bb0642 0x1d9c21888dd0442 0x15a4360875f0586) (w 0x73c2b284d109ae 0x9cc10282070e0e 0x1d9c21882d68443 0x9f42dd81b30c22)) (q (w 0x81c102822104f6 0x1d8c2b281cf04e6 0x1d7c3b084d101fa 0x15a42d587070d82) (w 0x27dc2a940fd89ae 0x2aa42be81e90367 0x88607e846d094a 0x2bb4259822d0d85)))) (q (q (q (w 0x2aec38382a10406 0xb32116c76308da 0x27e447889f5179a 0x274c22d86c30966) (w 0xa0433c8bb7087e 0x2aec110822d04f6 0x214c38380fd08da 0x1d9207ec75d0b56)) (q (w 0x1c7c02280fd15fe 0x2bea110c1170dda 0x214c38389f710a2 0x8b63b0875d0b56) (w 0x8b42568ab715f5 0x16ac42987070ec2 0x3f43b284c70eba 0x147c56086c2845b))) (q (q (w 0x23dc15b42738af2 0x12ac0d984730587 0x12b42be41b384e6 0x114110822d0366) (w 0x6ce376871f022e 0x2bea110c20b16bd 0x1d942638761176e 0x1b0c28f857a845b)) (q (w 0x8b45db843f13a6 0x16ac07e87650442 0x9ce38388530eba 0x7ec0c987d70585) (w 0x2edc21f857d096e 0x73c110822d04e6 0x131c10581b30ec6 0x1bb402280fd0eca)))))) (q (q (q (q (q (w 0x1d742d588530e0e 0x2f12022c1170e3e 0x65402240fd84ca 0x1c7a022c71f0eba) (w 0x5ac21541178b6a 0x6ce04387fa832b 0x1daa110c3671319 0xddc2114117822e)) (q (w 0x45c104822d8c6a 0x45e37680450e3e 0xd9c5d78b630c69 0x9ce383830d0846) (w 0x1c1c3b5811717c5 0x1c1a08bc6ed0e3e 0x2a4459e42c3975e 0xfb40b4838b0c6a))) (q (q (w 0x3cc07c8679084e 0x195a16bc1cf165a 0xa0412c8679175a 0xc862d282a10546) (w 0x2b2a1b7c47b056d 0x8b43b243cf8452 0x1bb4190820b0412 0x11438f87070ed2)) (q (w 0xc861b38422845b 0x21c03b87470c6a 0x1c1c34d87fb0dda 0x21ba22ec0450eb6) (w 0x27dc428457989a2 0xb0a2dac5111282 0x21c19a813b05e2 0x9cc2118747068e)))) (q (q (q (w 0x9ce37685790d36 0x1f4a161cbdd05ad 0x15f428e849f132e 0x274c5d342d78af6) (w 0x3e421886790ec2 0xb5c13d82770ae2 0x73c1618767087e 0x15e413987630aca)) (q (w 0x1c1c22e869b0dda 0x8b408b80450e3e 0x12cc4fb886684e7 0x1bbc0df86c285af) (w 0x20fc1b284e509be 0x27aa16bc2d711ca 0x18462bb85798a3a 0x153a30dcad513d5))) (q (q (w 0x1f844fb86af11d2 0x184425685b5061a 0x10fc15684348b6b 0x16d43b182c308d6) (w 0x20fc37682d70c36 0x9cc116845d0d36 0x11438f8707022e 0x45e0b58426808b)) (q (w 0x1a6a0b5c5790af5 0x11638f8045173e 0x1a2a116c25d1161 0x1e5a139c6870a0a) (w 0x1eba161c7f71132 0x2cfa16bc5310a6a 0xd4c285445d88e2 0x142e26688c686a7))))) (q (q (q (q (w 0x1e8a146c5c50519 0x2bb22bcc5570aaa 0x260a2dac1f103d2 0x13043a945c5878a) (w 0x13443a746118996 0x854273465789a6 0x1b7e1b484790d83 0x284a376c5d50e39)) (q (w 0x3458f47e781a2 0x147c133854e8fdb 0x1fde288897c84cf 0xf82423c4ab172d) (w 0x85448b43ab8756 0x12943d243e18426 0xeac09c486f8f56 0xf5c1dd43ab883a))) (q (q (w 0x1a9a1ebc41d0272 0x82410e48999512 0x134c2638752843b 0x1d3c10a8ba89163) (w 0x2d4c26888b11642 0xfdc4fe48bf89a6 0x24e656286ac91bb 0x260e34280fb0ee9)) (q (w 0x1c7a307c5ad0c1d 0xeaa4c3c75d0b56 0x20ca1d5c1090ace 0x249c33b4833810e) (w 0x26c601386a2931b 0x1fea4fbc55b0ef5 0x249c33d49fd80ee 0x9dc0fa87fa924f)))) (q (q (q (w 0x159c0848283035a 0x111c221854083eb 0x290c3fd87208887 0x7ea2a0c7010d2a) (w 0x84c04f41fb8356 0x107c18e83e2813f 0x68c53f43e387ea 0x298e01c80db0116)) (q (w 0x1b2a535c06f0259 0x8f448b4a7f878e 0x1400381149517 0x1f0421c889e9523) (w 0x1eb42ad8712958b 0x29ae1488a6a9597 0x1eb44ccc9990e25 0x2bbe064812895d3))) (q (q (w 0x2cf257dc0c701cd 0xa3c0954aff8412 0x159c4fb4b1f818e 0x233e46787a493ef) (w 0x1d525a8c47109cd 0x9844c94b5d8a5a 0x12b41488ab69327 0x31e06380ea956f)) (q (w 0x14a222ec21508b9 0x13344b54b5f8b52 0xb5c501876892d7 0x2d8606c86009407) (w 0x2d8e21d81a30301 0x2db6148828f14a9 0x226c3b085350f35 0x1aac29786a29137))))))) (q (q (q (q (q (q (w 0x2de606480ea96eb 0x34004800f0c25 0xc2c1ce83b89713 0xaf41e3834d139e) (w 0x21f60db887c873b 0x273e3d383f70ee5 0x8da5cbc4d112d1 0x524339423788ce)) (q (w 0x27c60e789f088cf 0x2d325ccc3f90ce5 0xbe41f24b9f84ca 0x1c0217cc563020e) (w 0x7843f64ba78ac2 0x159458e4ba9837e 0x15943d14bab94aa 0x1e9a5d7cb310e2a))) (q (q (w 0x2d9431e4bc18aba 0x1d425b2c7110d4a 0x1c5a5e1c7050aca 0x240e38787131206) (w 0x2f1638b85650f49 0x2e8258acb150d4d 0x156c3884bdd922e 0x15942ab871897bf)) (q (w 0x1c14459875097c7 0x1c4c0e787a097cf 0x1c14043869297d3 0x2fb6459869297d7) (w 0x1aa25f7c5330f2d 0x27dc4174bf18ac2 0x1c224fbc597105f 0x1a725f9c6710dea)))) (q (q (q (w 0x1b8a5fac6930ace 0x1ec2371ca550ab6 0x1c525fbc5610ab6 0x2fe65fb87190aaa) (w 0x1dca5fdc5310ead 0x159c38a4b6596ca 0x53c3284bfd8abe 0x15843bb4bff82aa)) (q (w 0x1922600cbfd0e12 0x193a0b0c15502c2 0xf5a601c6590ace 0x29821ebc3c901a2) (w 0x2c2c5ee4c05851e 0x243634bdd801e 0x1992603c00f001a 0x19da604c53101a2))) (q (q (w 0x3443f3870507aa 0x1954419864e87ab 0x1e621eac3d50c8e 0x21c4de47e7857a) (w 0x226644c86989067 0x29ea1e8c3d10e2d 0x193a605c46903ce 0x289c49a43d187a2)) (q (w 0x100c3ac4c0d8caa 0xf243b54c0f8cee 0x14c43614c118cce 0x54c0af86489827) (w 0x189c0a7862282bf 0x2fec3a3415f82be 0x1d6c29b87708e8f 0x1dac29b879e97f7))))) (q (q (q (q (w 0x305e1e4865c982b 0x1d6e3bc85310eb5 0x306634485310cf1 0x306e3b285310f55) (w 0x22825efcbe317bd 0x1f1c3a44c1d861a 0x245c42e4c1f8e0a 0x307e5098c1e9843)) (q (w 0x1e84611c5650e25 0xf240a78a4c984b 0x309e2528b00949b 0x1ec2614c8d91611) (w 0x2dfa2bcc5791782 0x2f7c3d34bc1868e 0x15943cb4bdf97c6 0xbf44084be38e1e))) (q (q (w 0x14ae17e852a9023 0x30ae38c81090ef5 0x30b6387852f0e2d 0x1dc31b81090c59) (w 0x1e6a617c13d0272 0x1eba618c52d0a5e 0x14b43214c338a66 0xd3c3204c358c82)) (q (w 0xd346074c378eaa 0x1fc261cc41d0842 0x30cc3ce47f1861a 0x30ee2cb8c339862) (w 0x1d5a61ec52d0f55 0x14cc3cc4b5d96ba 0x1d3c2998754987f 0x2ed65da87069883)))) (q (q (q (w 0x2c3600680091619 0x1d22621cb250b2d 0x8aa622c7050ace 0x247c3134c47847a) (w 0x312e4b486a29893 0xcda626cbf90b2d 0x13442cb81ff0896 0xe743cf444b841a)) (q (w 0x1d143d687b30eb2 0x1f042b3855b0dc2 0x313e01981a4873b 0x31464ad87c70cf5) (w 0x1272629cbb90e0d 0xe8c0764c5582fa 0x316629a869a98af 0x316e3cb85370ec5))) (q (q (w 0x31763cc85370ec9 0x19e634085370cf1 0x317e32783c90e0d 0x3186316891f0e25) (w 0x318e322891f0f59 0xbe25adc41316b5 0x164c1db42f98822 0x10262048b70876f)) (q (w 0x1b92292c18f0a49 0x594213459382ca 0x876269821c96e3 0x2d2a632c1511351) (w 0x158c4f84b4b82a2 0x319e2d1854493e3 0x284a634c4d303f9 0x10141134417882e)))))) (q (q (q (q (q (w 0xbee29a82fa844f 0x38a202c5850a75 0x132446640e38296 0x15c62b285708a77) (w 0x2c3a185c4130615 0x168c2044413816a 0x233628b8a368813 0x14ea25ac2130969)) (q (w 0x10444b5453b8aba 0xc2e29b830a8823 0x1fb201bc2b3006d 0x14c4321496b83ce) (w 0x304c5834a138c6a 0x2c6658c86a2961f 0x304e32183cd0c45 0x31ae38782bd0e09))) (q (q (w 0x31b632085610c59 0x31be33185610c9d 0x31c632f85650c9d 0x31ce31685670c6d) (w 0xfea18dc31b0e0d 0x2e42804287850e 0x1d8c1e6865e87f7 0x1c1c1e3870a98eb)) (q (w 0x1e64267875298ef 0xbac02347b98f72 0x1e4267863a808f 0x31e61e389ca85d7) (w 0x19743408a070d45 0x1daa503c7610e1e 0x1c3a63dc789078e 0x18ea63ec7110992)))) (q (q (q (w 0x279a63fc799041a 0x3cc50c4c818a5e 0x1a9458a8bec9907 0x8343e14b1593fe) (w 0x3216621801497db 0x175c2e780010335 0x1be2000c1770b82 0x6a40008441088a)) (q (w 0x2cb410081df0462 0x60e788b313e2 0x1a920efc4cb0e9d 0x159c3b84231900a) (w 0x130c3bf44458e1e 0xf1c59945cf8f06 0x1a62361c6c3160e 0x2fc43494805981a))) (q (q (w 0x29542b08a50960f 0x1c2c2b0878497e3 0x3126624869e981b 0x1ea4643c5610e25) (w 0x1ebc2b087169913 0xf1c5dc8c769917 0x1c5a5dccc0d1916 0x159463a4c7798ee)) (q (w 0x1e0218dc31b178a 0x32363858c758aca 0x288a582c17d1609 0x184c3258c8f84b2) (w 0x9643254c918d72 0x58434a464b8d72 0x6dc0d2416197fe 0x1fe43e08c4c836f))))) (q (q (q (q (w 0x319e12c8c6697ff 0x6b450f83570c5d 0x5463188fb18c2 0x2ba63e08ae898c7) (w 0xc3c44c8a4d0ca9 0x103c3fc8a8907de 0x2ba44fb80450832 0x2262526c7f90f82)) (q (w 0x19408685af07aa 0x27dc0228a4d00ba 0x106420787c1002a 0xe441f643d58ff2) (w 0x9440c681a4949b 0x30e4295c8110a56 0x10ec52680b50216 0x8a41c884ff0a02))) (q (q (w 0x2ba44fb83d51922 0x103c5ff87c1002a 0xf560b087f90832 0x1c022b5c56b1429) (w 0x204639387311902 0x30b429789310f3d 0x312a498c8110b2e 0x54408893102aa)) (q (w 0x15ac4e5870e9263 0x224584456b8ab6 0x11441b839d1397 0x1c645ef858b01b2) (w 0xe4429584fe93ef 0x16bc04481810452 0x1141ce830d0fe2 0x20bc5ef858b09d6)))) (q (q (q (w 0x318c2b5871913ee 0x1f04498881109d6 0x220a1cec3d517fe 0x2044498839d02aa) (w 0x25a4393439d8f82 0x14bc3e0899887ab 0xe761ce87ad0f32 0xe742b5c3c70089)) (q (w 0x1fc6647865c873b 0x1c9c408c56712d1 0x172c38e49318f82 0x300c4b449999512) (w 0xfba4fbca2304b2 0x15943948a158626 0x272c3f94a8992d2 0x272c5754ae998e6))) (q (q (w 0x226620c8c491132 0x1c9c38088110e41 0x27dc00a48118f82 0x6423f8c0150fe2) (w 0xd3462281918112 0x31cc3f98421068e 0x15ac297891f129a 0x1ac5358b5893ef)) (q (w 0xd1c3ed808902ca 0x1a04210834d0e9e 0x14f451145ef8bde 0x159c2f7853d8b2e) (w 0x1fc44fb870f0ee2 0xe7400a87c11022 0x1fc62b589988bdf 0x1c142b28a150ea1))))))))) (q (q (q (q (q (q (q (q (w 0x2534210834d0b96 0x1d3a4ccc56b0a5e 0xfbc1878b598baa 0x17bc3f889990ad6) (w 0x2fd462545ef8f82 0x1fc63e0881102aa 0x1f043938a890e01 0x2bac4b448118fe2)) (q (w 0x55435183ef0626 0x1f042f787f11022 0x1ca4203872c8bdf 0x1bb44b485650ac2) (w 0x1c043ec87210ad6 0x4aa376c6b90a5e 0x1060208a6b180a 0x3c0378291024d))) (q (q (w 0x104073825d04c2 0x3640a486730186 0x5040b088070d2a 0x106439386b90dda) (w 0x1062f787c1073a 0x49e35a85670d8d 0x39e061816501cd 0x39c4bd8567124d)) (q (w 0x8a406c8251036e 0x30046398c03024e 0x31bc2038c708d8f 0x2c72203c64b0caa) (w 0x6241f78565061a 0x1ad435f8185030e 0x5ec128464b81b2 0x30745d746ed82fe)))) (q (q (q (w 0x23d421d47f1887a 0x1fc411483910a02 0x6940dc82ee9023 0x267412882d50086) (w 0x1d443aa89230452 0x1c1431985650ac2 0x101c32586ed1022 0x9641a3834d0d8e)) (q (w 0x288c48f842104a6 0x15ac00a89690416 0x101e3fa894c85ab 0x15843b88a4d0f35) (w 0x1c3c30184070ace 0x1042f787c105aa 0x2fd415d8b0685ab 0x55430086691896))) (q (q (w 0x17bc02082d502b6 0x64438e40418f82 0x18bc2108347069a 0x1594394856b123e) (w 0x13fa16ac70107aa 0x158439683d594f2 0x2ec05e856b12d2 0x1c9c38082d50d72)) (q (w 0x434498872085ab 0x1c0434a81490ce6 0x1a520a4c7c105aa 0x17be085846788ce) (w 0x1ae42f787d90e41 0x1c0429782d50292 0x165a0a4c7c10e4e 0x9e216ac7c10fea))))) (q (q (q (q (w 0x27dc2224279843e 0x33449788988bdf 0x15940d0863c8c97 0x2723cdcc610c66) (w 0x94204ec989036e 0x1d5424e83e909f2 0x1c142b285610ea2 0x192c3cd809d0682)) (q (w 0x10841298347069a 0x1940798a23123e 0xb542f7806300ae 0x1f0400a814900ba) (w 0x101a04ec56b0082 0x6de02081490f82 0x288c12982590d8d 0x54105856b123e))) (q (q (w 0x2d4497860085ab 0x1fc2203c0f3019a 0x263438243d587aa 0x43c05d80bd07aa) (w 0xf5408586ec87ab 0x1084129834d080e 0x2d621eac20b1446 0x180c5f180bd0fc2)) (q (w 0xb542b5801507aa 0x1040a4809d036e 0x2fd40868668813b 0x1804085866885ab) (w 0x5540db82d517ea 0x1040a4809d02b6 0x1dd450a87a08083 0x1f044b485670aca)))) (q (q (q (w 0x27602087990e26 0x1e820a4ca090f31 0x6de38985651612 0x1a9c0db84d50ea5) (w 0x274079805d0292 0x1ea204ec041002a 0x159c2b08775149a 0x526309871312d2)) (q (w 0xa4c1f484930af9 0x94c12881a50316 0x1a1428c82811292 0x1ea4085850109fe) (w 0x15942b087750f42 0x2d405e89690ace 0x27430981490176 0x1c4c39587c1073a))) (q (q (w 0x1a9a04ec0410f32 0x104395809d02aa 0x1c042b387208083 0x10ec1e78bae813b) (w 0x6de2b087048293 0x19a216acb990e41 0x119c0adc15b02aa 0x1c740aa8698873b)) (q (w 0x1c9c0aa86a287ab 0x1ae40aa8600880f 0x17be0aa809c88cf 0x192e38985670ee9) (w 0x1e743fc87df0f55 0x159c38b46c78082 0x1de450a8bc48ddb 0x1bb43bc479b8dda)))))) (q (q (q (q (q (w 0x1bb45268c8a8ddb 0x1b1c020879b0c3a 0x1bf40438b5a8f37 0x1da45848757069a) (w 0x1eac02e86ab0f3a 0x1cbc29486fc8ed3 0x187408586890502 0x2f142b387790ed2)) (q (w 0x1eac3cd86c70e2e 0x1aaa363c0410e5e 0x1cbc36386fd82aa 0x5e427840418082) (w 0x1324394417982ee 0x19c20d44f18e4e 0x180c264861e80cf 0x1b1e6198c848837))) (q (q (w 0x21222fcc5f913c5 0x34c2d68617046e 0x1c0c359869301aa 0x1fe464242378886) (w 0x1da64c782b68c2f 0x546168bbb0e1d 0x1c9c0fa86a28f37 0x1e6c00a893b09a2)) (q (w 0x545dd879e8f37 0x254440d479b8f36 0x15ac50f834711c2 0x1fd430b80410f36) (w 0x236c0f185248f37 0x236c51547d9984e 0x6040be818902fe 0xad41ad87688fe3)))) (q (q (q (w 0x20464c287308feb 0x226600a8b970ee1 0x12942be479b8f36 0xfd411b892e924f) (w 0x12420e83f307b6 0x11142af85590b16 0x94211bc5670d26 0x2aa444b81b90382)) (q (w 0x7dc5bb4559894a 0x26240f48251184e 0x8a406c89270ab2 0xf5c6018237024e) (w 0x1a4c252858b008a 0x159c020882f0fe6 0x9444c4855883ef 0x2ff463b81f6846f))) (q (q (w 0x7de3cd84190ace 0x307a498c27b0af9 0x2fd40668c6515d2 0x236c0f18c26929b) (w 0x3644a6812692a3 0x94c4a88ae5046e 0x300c470857d053e 0x1294390893113ae)) (q (w 0x10441787f3002a 0x1cb20fbc79b03ee 0x2e1a2ffc7010bfe 0x1c3c3cf81ad0b32) (w 0x30a4450479b8d9a 0x1344269874f061a 0x1b1c00a843d0b2e 0x1932363c1f71866))))) (q (q (q (q (w 0xb9c076464d847a 0xaf43cd8a9885cf 0x180a3cdc2a5008a 0x165c2688b250626) (w 0x2a6438e4931802a 0xe443fc8930929b 0x7dc36383ed07de 0x77e0ef87968d8f)) (q (w 0x2eba498cbf90d8d 0x10f436380410fb2 0x277c5e149319262 0x1141f7858b061e) (w 0x2eaa4bdcbe30702 0xf1c4bd8187030a 0xafc0a483ed008a 0x24c40fb86c717be))) (q (q (w 0xfb40fb41498876 0x2b1c2ad8c6a8d8f 0xe4450a87f092f7 0x24c40fb80410d8e) (w 0x15e462141498292 0x19ca2bccc33002a 0x2aaa363c7310806 0x134400a4931870a)) (q (w 0x313440882e10f3e 0x15ac5fc88991866 0x1afc1868c5485c3 0x10f43018969099e) (w 0x1b1c469481197f2 0x1c0439687310ce6 0xa2c02a46c797f2 0x133c3f0867680ab)))) (q (q (q (w 0x9ca02ac0550d02 0x1565fc80551322 0x1e7c26787e10eb1 0x42c62686c700aa) (w 0x10f446a8811017a 0x5242bc82e10ad6 0x133c3a840559866 0x520efc1df0992)) (q (w 0x2ebc61d4273964a 0x19402e85ae85c3 0xb9e17382d28af3 0xa4a139c27305c1) (w 0x1f6413942e1847e 0x156020843d00aa 0x9ce07984d515d5 0x135630f85650d69))) (q (q (w 0x13542bc82731785 0x9ce0a480150c2e 0x135605d80bd0a01 0x52402a843b04e6) (w 0x17143cd881284e7 0x1074607844307d2 0x1d62221c045078e 0x2fac04385c58ab6)) (q (w 0x220c09d86179106 0x1fe458484428d8f 0x18c086849b094a 0x543f8806500ba) (w 0x15413980410292 0x1b1c2cb444383ee 0x14ae00a852b0cae 0x15640dd86ef1615))))))) (q (q (q (q (q (q (w 0x14aa11bc519046e 0x135427f82370ff2 0x110c05d80b5017a 0x9cc0a480f30082) (w 0x2fd202ac1f700aa 0x14bc2cb80bb8bde 0x64205ec40709a2 0x2f402a414986d2)) (q (w 0xc3c19f40bd802a 0xae44a681f786d2 0x542ff8406846f 0x7dc34c427380aa) (w 0x1a4a0fbc2b9057a 0x9cc0aa86a90c1a 0x15400a840709a2 0x11411b83b884e7))) (q (q (w 0x5540fb83b8846f 0xe0402283c7046e 0x14bc20c880707da 0x36406041f7880e) (w 0x7dc23383910452 0xe740b0804104e6 0x119a020c055017a 0xe74020810d0216)) (q (w 0x28d2020c055017a 0xbc45a0405586d2 0x7de10184e2817b 0x20f211bc4150089) (w 0x6b441e4273933e 0x6b40b586ac8887 0x5a431382090282 0x5ae4208853136e)))) (q (q (q (w 0x21e40b5811f136d 0x15ea0b5c6931466 0x5aa295c9410526 0x214a0b5c83f046e) (w 0x1d8a11bc83f0c36 0x20f22acc6a5082a 0x50411b86a7177a 0x105434988f3136e)) (q (w 0x20fc43c8841008a 0x20e421a45ef90a6 0x29942ac8b570d5a 0x10bc20a86a70d26) (w 0x1184022847308da 0x17bc0d182cf08be 0x20ac41f887902d6 0x117e12c87c482d7))) (q (q (w 0x5040b389bb0c91 0x10f22f7c41510a6 0xc3446b88a1059e 0x29e42bd45ff800a) (w 0x1b1e51986fe8c37 0xada37fc11f0af5 0x28ca3cdc11301c2 0x204649289b70bde)) (q (w 0x1ab436385ef136d 0x2044354889316ae 0x214c5d286a30f36 0x82c2ac888f107e) (w 0x1ab22f7c4150d4e 0xd640898b57119a 0x1184455842f087e 0x1a9c2f781a3059e))))) (q (q (q (q (w 0x210441f816b10a6 0x11420a869310f2 0x241c48245ef8ab2 0xd9447582f11156) (w 0x163c2ca85ef134e 0x73c0b5883f10a6 0x105434988790ab2 0x824118416b808a)) (q (w 0x5ac03a808b0c4e 0x21e4420883f0b2a 0x9ca0b5c045082a 0x109c0a0811f0af6) (w 0xfbc10582fd1466 0x269c4e386a70226 0x1054349816b061a 0x214c420804510f2))) (q (q (w 0xeb430d416b907e 0x50415087bf04f6 0x1952118c8410b12 0x7640eb4273829a) (w 0x20aa1d6c4e50936 0x24442d7416b82d6 0x1a9c300820b061e 0x11443c84150d26)) (q (w 0xf3c0b585591082 0x1a4a2f7c83f0876 0x23ec0a08415035a 0x20f44db8841008a) (w 0x15e41f7461b90f2 0x307435781808d8f 0x1b1c2f7830d02d6 0x20fc2f7816b061a)))) (q (q (q (w 0x1e6e18983e88bdf 0x18022f7c5ef1055 0x1a8a408c823082a 0x1a9a3b0c761082a) (w 0x26da409c765082a 0x223c5ab883d0462 0x8c643c88410416 0x26dc11b81410885)) (q (w 0x105434988930462 0x210402288790416 0x156440987610bde 0x20ac0b58811170a) (w 0x23a451b4231907e 0x20ac41f846b10fe 0xc3c36342378016 0x20fc0b582311056))) (q (q (w 0x105618188a08463 0x3a2221c30907d1 0x73c59645ef8746 0x163c2ca848a8d8f) (w 0x8c447988528b1f 0xc3c3ee4231907e 0x110e22189428b2b 0x20fa3b0c79b1285)) (q (w 0x1e6e168885306ca 0x1c1c34989350c9d 0x1f760a089b68e0f 0x20fc1b3879b0c35) (w 0x1aba30dc85305a2 0x8dc3f188110676 0x1e6c0b5843f086a 0x20fc1ac835f0462)))))) (q (q (q (q (q (w 0x186c415885305a2 0x8c417e8a448463 0x44c3da88410fba 0x162430d882b1026) (w 0xb4441f83670f36 0x10bc2c7423190a6 0x20f417884a1079e 0xfa42ac88cd1022)) (q (w 0x44c1c587e110fe 0xd64118882b1026 0x5ac429879b107e 0x2334089416b85a2) (w 0x964438423186b2 0xad41c58942846f 0x6040c38b0485a3 0x162613d88ae8ab3))) (q (q (w 0x235a242c2830909 0x5ac2cb458f859e 0x184426287a08b2f 0x1e6e0e78c688c37) (w 0x18923eec16b18a1 0x1a7a408c151028e 0x57e0af865b1672 0x1ca21eac3d50e95)) (q (w 0x1c82409c78102aa 0x58c319482b82aa 0x1a720b1c74b0e3a 0x204c352482b9056) (w 0x1a740a3867a907b 0x19440a18694907f 0x53432341438ce6 0x214e0b589e69083)))) (q (q (q (w 0x170a438c16b0839 0x14544d9487982aa 0x224e5c784e4911f 0x5ac20e8a95178d) (w 0x20ae415876c883b 0x226610a8213180d 0x234e38e84cf0e4d 0x1c9a46ac479180d)) (q (w 0x1d42483c72f0a5e 0x1caa308c6110c36 0x13ea2cdc59b0b3e 0x107a30dc54b08a6) (w 0x51c420441f82d6 0x1d241a687749083 0x1a640a886329223 0x16943ab49858e3a))) (q (q (w 0x169439049898e3a 0x2d54395498d8ef2 0x6cc00a486d90da 0xa0445741b382d6) (w 0x19f40a3869e931f 0x1e021cec39d0e46 0x4e24c8c74b0996 0x5ac578413982d6)) (q (w 0x5ac32b80149333 0x169c2d5872a936f 0x1fbe3f7872a9377 0x218c3d985a50e61) (w 0x19240ab866890c7 0xdc20a1c1431082 0x23ec0fe437191f6 0x5ac3ef484193fe))))) (q (q (q (q (w 0x24608c80908fbf 0x4ea08cc16b12e1 0x85452a413b82d6 0x55434949718426) (w 0x18e24efc7010e16 0x3cc09d49e38f8a 0x166c51e873093cf 0x27de0a88a188b37)) (q (w 0x25d2504c0870275 0x564313497582d6 0x1bf43c341598cd2 0x28d65858c208dfb) (w 0x23ba481cc2d1205 0x20440ac48ef8282 0x1d5c26587a482b3 0x4f60b5813c947b))) (q (q (w 0x10821dcc16b0771 0x5ac09f442182d6 0xef60b583bc827f 0xeea1dfc16b077d) (w 0x5ac1f243bb82d6 0xcd60b5833487cb 0xcca19bc16b066d 0x5ac19c433382d6)) (q (w 0x247e0b5891e8673 0x6624adc16b12b5 0x5ac206419982d6 0x203e0b5880e881b) (w 0x52306c16b0c19 0x5ac162401582d6 0x24ce0b58932858b 0x143a42dc16b10b5)))) (q (q (q (w 0x5ac50f450f82d6 0x231e0b588c6943f 0x2e0a526c16b1651 0x5ac2854a6b82d6) (w 0xeae0b583aa8a17 0x2d2a1f1c16b07c5 0x5ac0714a7982d6 0xf5e0b583d681c7)) (q (w 0x2d924b4c16b12d1 0x5ac2254a8982d6 0x2a560b58c2e8897 0x102503c16b140d) (w 0x5ac29e404182d6 0x10de21b842282d7 0x1daa29ec0f90275 0x167c333476b96ce))) (q (q (w 0x167c3934a998ca2 0xe041dc4aab8f3e 0x2ba61c083ba958f 0x208628888211359) (w 0x1c72578c2bd0671 0xefa582c7590b3e 0x7642724b298702 0x167c34a41d98952)) (q (w 0x99454c4b398d5a 0xbc41994a9981a2 0x2d56066813c9697 0xbba2cfc59f0c89) (w 0x2fca011c02d0046 0xbc419a4b59949a 0x1c3a5b3c3e916cb 0x197434086a30d1e)))))))) (q (q (q (q (q (q (q (w 0x2e0e15e83bc96ef 0x2e1e1b584d912e5 0x2cd609c87c71669 0x18d25cbc0770279) (w 0x1ac094463596d6 0x2e662c2842096d7 0x80c1098a570c81 0x27d421f84a915da)) (q (w 0x99452888f30cc6 0x26fc39682530482 0x16142a989b315e6 0x12cc4fc49bf88da) (w 0x2bcc28e8a51070e 0x11b44df8abb1366 0x3cc09c49bf9136 0x2eee03a813c94af))) (q (q (w 0x221c5f9c5290029 0x26fc3d485850e5a 0x1bea4dfc4270282 0x198c32080d114f2) (w 0x26fc0b381690e5a 0x26fe3548767084e 0x109a1dbc3b7066d 0x5743e24bff8282)) (q (w 0x1ebc22f8662980b 0x30d437d86a902a2 0x117e2c289bf0e5a 0x117c0b388150d0d) (w 0x30d438a86fb0412 0x109c2c289bf0e5a 0x303e044834288bf 0x964354814d0545)))) (q (q (q (w 0x1cb422f81170cc6 0x307e4df87af0b0a 0x10ac0b48887053d 0x307c10587a906ee) (w 0x45c331814d04b2 0x1cb4354845f0df6 0x117e2c289bf0f5e 0x1cb24dfc327056d)) (q (w 0x54c09e4c1f8416 0x308403b80149843 0x309e22f87850c82 0x1d54614c0870029) (w 0x153c474887e985f 0x1cb43e48714986b 0x1ddc22f83b10f0a 0x9945318605186a))) (q (q (w 0x16041d88c271136 0x1816354845f05ae 0x117c3c281550e59 0x181461747c9827a) (w 0x18161d886a90f92 0x256c34381651031 0x36439681550e2a 0x1f2622f878504ca)) (q (w 0x1f2432080771841 0x16041d886050df6 0x1aa422f878505ae 0x153c23b8ade85af) (w 0x2fc12845818aa6 0x2cc09746058a9e 0x20665c787b08f93 0x3724adc3470841))))) (q (q (q (q (w 0x1aa256fc0050016 0x6ac0ee4b8f82aa 0x7f40538051003e 0x8d409e813b03fe) (w 0x280c2368b3e8357 0x82432082031136 0x1e120eec72d0df6 0x1c5211ac45f1732)) (q (w 0x21c25ccc72d04fa 0x16dc07b828d16de 0x105c0538585171a 0x9ac38a428d8b76) (w 0x17a4146801f0402 0x1e4414f8b990be6 0x16442c286d90e82 0x1e1411a834b010e))) (q (q (w 0x1cb4102820708be 0xa363aa86fb082e 0x2f2a202cb6f0809 0x10143d884e50466) (w 0x1e143a087911862 0x1c52202c72d08be 0x101412d80cf171a 0x17042f585dd0732)) (q (w 0x1e442f985e90b76 0x81c10186d90e82 0x1cb414b86fb040a 0x1ebc4aa889a819f) (w 0x105c14680cf04aa 0x1bec61b83470e5a 0x8d43aa83490696 0x33e101845f0f0a)))) (q (q (q (w 0x12c45288a11056d 0x8d623c84770966 0x1bec04380cf0275 0x6ac15040cf8eaa) (w 0x1d043c881ab8546 0x1cb42c885850db2 0x33c3aa86fb010e 0xa8c1298b4c819f)) (q (w 0x96e501872d0b0a 0x30cc2be82350aa5 0x1ec40d68714846b 0x94c13d825b046a) (w 0x1cb42c282a30542 0x96e25986f2846b 0x1aa406781dd0469 0x33c16b8766819f))) (q (q (w 0x77623b84e6819f 0x67c238826114e9 0xa3628e89b2846b 0xa5e4fc81ed12a9) (w 0x6a0b5c16b0841 0x2b04528401b83f6 0x1e8c55e857b0a3e 0x1e44151801b039e)) (q (w 0x307c2c885850db2 0x33c3d484490df6 0x9f413f888704f6 0x1cb438a82830f62) (w 0x1cb42c285290f5e 0x33e37d80cf0f52 0x226c06785391405 0x7ee04381aa819f)))))) (q (q (q (q (q (w 0x1e143968b8f019d 0x131c2cb40cf88be 0xe66269859685af 0x1cb2202c109027d) (w 0x544354445f971e 0x1aa22ddc6410e5a 0x1e145b88687028e 0x117e2dd872d08be)) (q (w 0xb5a2ddc3771735 0x53435445c18b52 0x117e396845f0cc6 0xfa22eecadb1801) (w 0x21c5a040bd817a 0x1a1e2638bec8bd7 0x194236cc3470665 0xd4419b46f38296))) (q (q (w 0x1ebe020872e8e83 0x287a508c2f10671 0x157c2cb4a75868e 0x69e1ba81a68abf) (w 0xdac55784710ed1 0x27021b5c2b1056a 0x424380436f86de 0x270650480148ed3)) (q (w 0x166a251c60f0945 0x7ca307c1f311e6 0x2d2c1f44aaf8846 0x167e2cf862e9697) (w 0x183c5828587066d 0x25d25b7caaf068e 0x1dac4318b4d1532 0xddc2cf84270282)))) (q (q (q (w 0x2c140f9859b155e 0x2dbc15e8aab0c1e 0x183c582876b00f2 0x166c55783770b3e) (w 0x2cca0f9cb3903e6 0x21ca2cdca610b56 0x2d1c2cd459f91e6 0x11dc307c4b30a96)) (q (w 0x1c8a3b5c1f3123a 0x218e4dd87830b52 0x167c436497593d6 0x1dfc2d587268b3f) (w 0x2a6621188629377 0x2aae3c085ab0e51 0xd6c15b8a5903e5 0x14744d1859f06c2))) (q (q (w 0x167c1b0835b056e 0x11e42fe4aaf83e6 0x12c423b89ae8bfb 0x2f5c272895509ce) (w 0x96c11f859a935f 0x136c2a44b0583e6 0x183c26f4549935e 0x17f40f98b050a92)) (q (w 0x1526479859f155e 0x166a26dc4db0aa5 0x7cc2be88e504b6 0x137c23c84230c1f) (w 0x2abc4d7854909b6 0x298226dc59f03e6 0x2a622a4cb890b52 0x5b42a749af89b6))))) (q (q (q (q (w 0x7cc213859f0a3a 0x26bc1af8359056e 0x2c0a0b6c4db10c6 0x2af421a4a9985e2) (w 0x24b42a7825f0a92 0x7cc2cf851d02da 0x26bc1af8359056e 0x15220b6c4db10c6)) (q (w 0x23cc2a4425f847e 0x153c4a0823f0b36 0x7cc28e857b125a 0x26be2fe855289b7) (w 0xc0415b84770ed6 0x23cc46888210fa6 0x136c4ba84db03e6 0x1e142d5872c89b7))) (q (q (w 0x8e01188ea8ed7 0x5b62cf84db02d9 0x136e08587c907d9 0x167e43985fd1609) (w 0x199633285a50ca1 0x1e1634485a50ce5 0x1f2638985a90e01 0x25d634285a90ce5)) (q (w 0x2abe39085a90ee9 0x2c1635385a90d29 0x2ce633085a90ca1 0x2dbe38f85a90ec9) (w 0x2d1c2bd859f0a9d 0x1b7c30784b30b36 0x5b4211887310c6 0xd9c431459f83e6)))) (q (q (q (w 0x1c7a0b6c16d06d2 0x5b42cf460f90d2 0x1c742d5874a82db 0x72c251459f82da) (w 0x144454e41cb83a2 0x128e5aa825083a3 0x2aac1c0850308a1 0x160c1c183e90aee)) (q (w 0xdec19587ff0b0a 0x5b401b89ad0ed6 0x114643981f310c6 0x1d4a434c14d1065) (w 0x2d1e0b6871d0b52 0x2ce25aac169084d 0x2d544ba811712c6 0x3ec25c496390c6))) (q (q (w 0x2ce225cc9630c5e 0x12e44ba8167137a 0x1e443184270282 0x12e65b789630c5e) (w 0x2b2431780790669 0x108c17883470b0e 0x24b412f496390c6 0x14744d089410a9e)) (q (w 0x2abc1f7886d12c6 0x4e212fc1f30972 0x3cc43184270282 0x258c3e9425f84be) (w 0x45c13284ed10a2 0x2dbc12f80d10ca2 0x108c557886d02da 0x2c1443181f30972))))))) (q (q (q (q (q (q (w 0x286408487c884bf 0x2abc2138141160a 0x218c12f85a90c7e 0x8fc25685488973) (w 0x7cc2bd8577086a 0x14742a7892d10da 0x7cc1b9836d1592 0x12e4431842310da)) (q (w 0xdce64183ee86db 0x2c141b9807916c9 0x109c0a083470b0e 0x108c564863f06da) (w 0x97e12f85a910c6 0x2504170c2e10a9d 0x97c4a5851d0af6 0x218c436816d03e6))) (q (q (w 0x26ec22884e884bf 0x15f42da81e9087a 0x21cc43582b11232 0xe1c4fc41e983e6) (w 0x21940a089e686db 0xfba1b9c873084e 0xd1c2c3837316ca 0x19940b3878486e7)) (q (w 0x21cc09e86f501a2 0x21941b9898d0282 0x108c3078873084e 0xdce4328c2910e6) (w 0x209a25cc46d13e9 0x97c0f984371852 0x1bbc22744ed86e6 0x2aec54e859b0a93)))) (q (q (q (w 0xac415984771042 0xdcc57981f302da 0x7a415b45b584be 0x152c2cd851d0966) (w 0xdcc57981f31576 0x69c22841e984be 0x11b426c89bb087a 0x16d45b38a7d03d2)) (q (w 0x13b41b9825f0b0e 0x7420d3c34703e6 0x11b44fc881b0962 0x23020e8c9b3051a) (w 0x2b3c5554451894a 0x29f43b5843d08a2 0x16d40f48463017a 0x69c0e889bb057a))) (q (q (w 0x97c0b685870b0a 0x209c0f984ed06e6 0x12cc53940bd930e 0x5840a68722834f) (w 0x7a6413882903a3 0x97c0f984370179 0xcc421f40bd86e6 0xcc623c886b13a6)) (q (w 0x10de1b98af304bd 0x7a40d382670b35 0x97c0f98bff073a 0x20c20f4c43706e6) (w 0x209c0f484ed0ff6 0xcd22cdc0bd106a 0x161c2dac423068e 0xbd42cd84ed0b0f))))) (q (q (q (q (w 0x1a9437a86828c1f 0x28c428e88e1059a 0x13b40f984b30c1e 0x97c1b9859b03d2) (w 0x183e52c8a3083d3 0x129426c8abb1639 0x161a332c4230c1e 0x166c0f4866505ea)) (q (w 0x97c1b984ed086e 0xa341b641e983e6 0x15ec11f886686db 0x97c2cd83730a3e) (w 0x12cc30744ed83e6 0x166c0f484ed180e 0x97c1b980bd086e 0x183c0f940bd83e6))) (q (q (w 0x2d1c0b689890b3e 0x28c428e89a3017a 0x167c0b689890846 0x2f60f980bd168e) (w 0x18cc0b187c50dd5 0x2c8425984b506da 0xcc414680bd0e3a 0x2d3412989b30a3e)) (q (w 0x2c2c2588b4e82c7 0x58c468829713f2 0x26cc14683310a3e 0x5b605e859682c7) (w 0x7ce2ae81e98a66 0x2c745288b3b0836 0x147c007800d0012 0x154c2a584b30bfa)))) (q (q (q (w 0x97e435881b09be 0x29442ae85330b2d 0x2c7459d841b10ba 0x3c0068009122e) (w 0x2f425984a51616 0x2942146c25f08f2 0x2c2c48b885d03e6 0x2cec46d841b0c3e)) (q (w 0x3c00680090fda 0x7ce12f84791616 0x7ca12fc0770275 0x7ce43b828d14de) (w 0x7ca146c91d0a11 0x2cd438441f382c6 0x268c14643318fba 0xa360f98bcd06b6))) (q (q (w 0xdce24b832512e5 0x19dc0ab88c91315 0x94c13282cd0caa 0x21dc59084b30a9e) (w 0x195c375415795e6 0x106e2b08596859b 0x31043aa82cd0e0a 0x58c38e81570a22)) (q (w 0x165a0abc28d017a 0xb8c22d41638a6e 0x51c33b42cd93ea 0xed61da8138886f) (w 0x4fe09f83b30671 0x20921d9c36909c9 0x4ea276c03d01b6 0xa4074455d80ea)))))) (q (q (q (w 0xe405180a10242 0x161e4fd80ee8243 0x652121c23f0485 0xc0437b419586ce) (w 0x166e3f283410686 0x13a22cfc4cd0b2d 0x155c2cf44e995a2 0x183e26885968bfb)) (q (w 0x2ac1cd804f0bc5 0x641f189330c52 0xb7407c81390276 0x17b2027c41f10e2) (w 0x108216ec3c1078a 0x9845c445e3817a 0x20fc390462984ba 0x1bae266816c8ccb))) (q (q (w 0x1bd63ba81090e25 0x1dae0c584b3112d 0x1e1660081a1175d 0x5b23e4c0bd0c1d) (w 0xf1c43847dd819e 0x33c16b80149043 0x114c4824825817a 0x206c47881570fb2)) (q (w 0xd0c37587a3094a 0x7d43d88369065e 0x1c5441287a9002a 0x2da4067845f0d52) (w 0x209e38a86a908be 0x114c59f881b1031 0x117c60e8929087a 0x206602a83690e2a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943730269941452245670596312761057294),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,46),(11,1188999232510689289),(13,18278953995427402691493735433433858082),(17,8892375593004656304263),(19,127001244287006),(23,116009685147786),(27,1008923428546789520),(32,9150620962150102802529),(34,86),(35,8892123369431062618246),(39,1427413767118334867879931445728785172833493021),(42,1085487920612253835),(44,119860391796882),(51,114363102224523),(72,198088844175441529287697637390),(76,53199119357155448965939336),(78,14630740032),(79,72845455256526777952116878),(86,2474736252199820223822533220450344),(88,846764701413171340),(91,98416425255046),(93,119855022612513),(94,129),(95,16443400371),(96,63475173277808086433841299),(99,6789217058629136621718),(103,16241320050),(112,936862535436583047),(113,26901551181667118887346190),(115,55616380669045303061651592),(126,136904701452441),(127,85768014356507),(136,14631010459),(137,123709286916303),(139,15100747921),(140,4058720588815631900689),(144,515036254982446491992696430727),(147,981864992377716859),(156,17594266632214),(157,17594266632206),(158,17594266599438),(159,272373105841875619952715841550),(161,10470228001),(164,1085496716705276043),(171,139104932995150),(172,85771571175457),(173,85768417058849),(175,123155504037921),(176,10201341985),(177,576527829895536727),(181,21270122686145945190439363693699784736),(182,8188248174),(184,80273610948643),(188,549504033443430435),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(200,1058460275534078091),(202,123708950913169),(203,76473598089726430331855014),(204,836883134074858718549053702214),(205,1324114368224616454),(208,1058466322915647630),(210,126455112851590),(211,139104395567261),(213,174242850776866923983668606799832529756174),(214,562985691509030944),(215,7859033637662579933320),(217,409871000759697439),(219,113257952993358),(229,168798665395774055638519414805783537401862),(232,1008889881629548569),(233,2150183021712667094620374800023562),(235,11544125578),(236,1085496716772851885),(238,1121528812326690992),(239,128658297176175),(244,67077927714919),(247,61661120465599488792330378),(249,1139547611097333838),(250,37782289463144991374442527),(251,8892393620597304860721),(253,174242850776899110727548675399889912594463),(269,16107577488),(270,355820107844632593),(272,123708950945937),(273,1378164161628233746),(275,4243188036150737166358),(277,133052988022930),(278,815239504021627016),(280,76473524289237686672826575),(281,1085494517279621265),(282,8892371071810292359313),(283,72846488431799445993291801),(284,136905574113449),(289,136904768463029),(301,1139543210836074669),(303,211686776753045521),(307,139104932503705),(308,136904768299161),(313,7600743148397011410975),(316,806211407468380186),(322,130306356682952),(323,4612231017210325721117),(326,1139547611097325646),(331,1121528813870252205),(342,1121523315976560841),(343,1135044011469906035),(349,133605360902291),(351,139104530219189),(352,1067467474789310662),(353,131957100691567),(354,807172572689278726433099333704),(355,12027736550504451858438),(358,1044962122311278798),(360,1094503367010066638),(362,981870487184056384),(363,576527830432489519),(366,123314123386405015691821122),(367,932325396946477086),(368,1121530460318826652),(371,69520577260728968090386566),(373,8486150853280932290575),(377,123709353361454),(379,127007620407462),(380,481935193410887691),(381,62871780089971773629202519),(382,1103511116020621519),(383,12175328519691929477130),(389,155187038290201026915322813789035655872546),(395,8634062628077853425802),(397,1117021360649887833),(400,15101190289),(401,9298244509318241714379),(406,9298244509318241714317),(408,981870482821472278),(409,495439944778072134),(410,495439944778072078),(411,495439944778039310),(412,495439394686681102),(425,19940793260981850029514220887196844084),(437,76473708761182573151494313),(438,9335174030111239102689),(439,76473450479738445022986409),(440,594282554151219316013324951566),(441,8707921672962785812686),(447,1080987070167130256),(449,1085496717980950733),(451,132506252378321),(452,12470512453668838203410),(460,576527830432210991),(462,15033663521),(467,127558852665479),(468,1121529913046376658),(469,316941969902793790093026131999),(470,8892393622246639878282),(473,1085497266461343889),(474,4390716948342334808090),(475,294662978020053707956804640782),(476,531473140380483654),(477,531473140380483606),(478,531473140380385302),(479,531472590289027094),(481,1117024664621293736),(485,1117015863091470423),(487,133605831172243),(488,1116976276981882938),(490,123159127375905),(491,316948316947814207631476908057),(495,16712007833),(496,1085466478256726161),(497,38690127670121315522838554),(498,549489187821797402),(509,1094498966211584147),(512,122408351372412926619615298),(514,409860003764289550),(515,126450683093025),(516,544988886527975456),(517,436866758121570326),(518,5050916748228279694518374927654944),(519,136354475475033),(520,4722897966455654309919),(521,85222285762590),(522,1058470171139219594),(523,355810211233259542),(525,576525631207882811),(526,21270183535853053596022753182343233567),(527,576514084792041504),(528,576514084523606048),(534,132506251952273),(537,194620672491619),(538,9335174029561348849864),(539,7600761162795520892959),(541,15705358563),(542,16242229475),(543,16242262243),(545,1053962723422486667),(546,126458467934310),(549,2596450520792954240776185957195790),(551,1139543212648112304),(552,76473745654670720637821128),(555,136355885244595),(558,1085494517682217105),(559,16241279009),(563,657601420891791393),(564,1094503917571096746),(565,133055605498061),(578,4612194984015327404091),(582,8744306190573187645482),(583,37783101309053013278023727),(593,6789203551120399785998),(599,684613670324084766),(602,1121528812594897041),(604,9187564043226314293448),(606,9298244509318241714380),(618,133605830647955),(621,986391683024445580),(622,130307833077937),(625,8892393620597305114769),(628,8892393620597640659089),(630,761196308224704647),(632,128658296397888),(644,1139547610761756872),(645,576523981403381807),(646,127558852591785),(647,70376462573671),(653,927825092632322126),(657,1139545409590984885),(658,9335169527061702738093),(660,4722875425365692899360),(661,139104596951196),(669,517972787932512298),(670,265729972281516046),(672,981897972759781408),(676,1139543212648112301),(684,9298240006262598221958),(686,78617229123610),(687,576525631207882843),(693,8120967257),(696,66192747389536203641937962),(697,1085496717980852429),(700,1035941724151701638),(704,1121528812528042168),(707,396187059518557729568946782240),(708,6973418757844581605402),(711,8671010166567827783815),(713,1013423726149181585),(714,120410483581067),(715,70376932425838),(716,563016478237302816),(717,8523382166934332252302),(719,576527830432440367),(726,14351864145614343323654),(727,1035941727305842822),(728,14499438098204019736582),(729,14647012050793696149510),(730,1013370394600095758),(731,14942159955973048975366),(732,15089733908562725388294),(733,132506251829281),(736,549504033309073455),(737,508960090381475872),(738,1135020364050055227),(739,1085491219280551951),(740,123615100291544634567647238),(741,120410416038027),(742,3186983),(743,1080990369439408224),(744,517963990832963654),(746,508960090113040416),(747,34458075442046894512341010),(749,1139547061408899277),(750,1090000312977154171),(751,851249056633938012),(752,80273610948675),(753,53332220182560),(754,3187015),(755,129208119345182),(756,117269494144196338226946082),(757,4058639521273291857951),(758,15052993570294320398402),(759,7859263322892843270280),(761,122105197422654854925770786),(762,80273610948709),(764,1360489751955675714276866335415876081542053894),(765,3187027),(766,576529479699882031),(767,8929282597998270988423),(768,80273610948638),(769,1035908187906162790),(770,1121512318041374870),(771,1058460275534569670),(773,12684976266),(774,576523981604839483),(775,576527830432407599),(776,131957100494959),(777,1080944184179867760),(778,702641815480746012),(779,1135020364049801231),(780,563016481593065532),(781,9187577560622601748679),(782,1116972981198831736),(783,1053922586415644778),(784,562985691509096496),(788,1080965626938466416),(789,4611978784841914384401),(794,79170608947215),(805,131956026073200),(806,16980025523),(811,126457662529583),(818,119857237147681),(822,508942495175229478),(823,262466865186225991416331493382),(828,126454307151900),(835,508932599234945041),(839,391845605254864921),(840,129200737411102),(855,14698496147),(856,463919145969926223),(858,80273610948666),(860,80273610948672),(861,436892596644823057),(863,927821796849270862),(864,1085495067505139857),(865,9150593965844059193433),(867,481918149437284378),(868,1008886590141939808),(869,563003285842886688),(871,4538173794148566745102),(873,9150666047621178015776),(875,139104529850525),(876,941312800562167878),(877,127008761307271),(879,1121528812259319953),(881,1135006073687965819),(882,123708950970513),(885,67078129016879),(886,136354072584312),(887,16979992749),(888,76171292834334579537576138),(889,684582329947250705),(890,1080983764852793371),(891,1040448076048335047),(892,486447590205251631),(894,1117015860943790113),(895,1139544856949137563),(899,83566776287258),(928,4169459600052776476686),(931,136353267245134),(941,136354072551514),(944,986403780941152395),(948,50032074285083),(949,9335169526511208628397),(962,1089985472925646971),(973,3947959048583220944910),(983,9150620962150102605888),(986,9664602161),(987,508960089509019718),(988,131956832059503),(989,113813010628689),(990,113813011112078),(991,544997684231815238),(992,16108011631),(993,4058499894839557218321),(994,4722659247634904252433),(995,409860003831472150),(996,67078128984111),(997,9150566911255912128534),(998,94017909022854),(999,1008859099196284955),(1000,1094503917638443206),(1001,133055605539018),(1002,4722911454161906434073),(1003,127008761258150),(1004,9335169527061703123170),(1005,8855473062466563088465),(1006,133049095176302),(1007,576527830432489575),(1008,129207314825423),(1009,9150666051479267770566),(1010,116562259992721),(1011,8855473044873370263623),(1012,36876296263881447094837295),(1013,9039999100585275777226),(1014,98967590625448),(1015,1080949679992578107),(1016,74962367019223544285446278),(1017,15705260155),(1018,76473708761179823164465352),(1019,9335174031210079535316),(1020,16644882551),(1021,409860003831472142),(1022,3579078213603831308302),(1023,8265082710607321956496),(1024,4058765613815044628494),(1025,4058765607767663427598),(1026,7600761203478927884320),(1027,15033565217),(1028,1139543210903052318),(1029,579423642732894320425240485914),(1030,1013423728900579470),(1031,563003285104230429),(1032,702640711069343775),(1033,1053965465220816927),(1034,4722659249284238778385),(1035,139104596893867),(1036,599235825465711951230020763713),(1037,1139543212648366288),(1038,1139547611231568050),(1039,132506252337312),(1040,4722911471757045719072),(1041,80273610948694),(1042,133049095176305),(1043,73147649691820604653264961),(1045,123159932780577),(1046,707150362641645626),(1047,16913219707),(1049,3210089279036695240729),(1051,1134987379708313724),(1052,120410416455834),(1053,1013426478417297472),(1054,128657893703713),(1056,8855364976076042657834),(1057,138555109113975),(1058,136354475204704),(1059,1139539912234213546),(1060,14315123807345938333762),(1061,16643973178),(1062,16643973150),(1063,131955220668446),(1064,139104933011640),(1065,563014832191553595),(1066,120410281820299),(1067,136355683164224),(1068,16241320000),(1069,68727396507755),(1070,1139547611231699122),(1071,1094504467595583658),(1072,4722803382616874156064),(1076,3210089288933306523673),(1079,9335169524304802873450),(1080,576514084792107040),(1082,8892339564757392293904),(1083,16980582581),(1084,4169401060405050613791),(1085,936862535235272838),(1086,15436406921),(1087,120410617798795),(1088,126457662529566),(1089,16912441374),(1090,1134992872366907451),(1091,1089956879381569597),(1092,562999986703556637),(1093,113257147269167),(1094,13825335360),(1095,1121529914053157045),(1096,61357486846451205206925359),(1097,72846488431801645016768544),(1098,136903225057464),(1100,8892312527214696603738),(1101,16242229367),(1102,126454307012635),(1103,16108044399),(1104,129207784521866),(1105,1053965465556877359),(1106,128657893744736),(1107,129206173802669),(1108,114363101437967),(1109,1040445877024571527),(1110,562985691307573277),(1111,4501487472134567878682),(1112,131955220668463),(1113,481917598943272974),(1114,101716705247376),(1115,797197610338566158),(1116,4058765613814977445902),(1117,2068998919981883390543564107759622),(1118,9187568547372878684306),(1119,76472158959926164293804079),(1121,1058470171944542378),(1122,936862532081139847),(1123,576523981604872279),(1125,508942495175229454),(1126,9335147007963584700620),(1127,136355146301483),(1128,132505379938511),(1129,126457662529600),(1130,75264524651112766155096154),(1131,1058466322848465038),(1132,129207784038539),(1133,1139543212648317098),(1134,4722929486155488034848),(1135,4612230989720387518496),(1136,139104597450987),(1137,644075223075119146),(1138,16980476085),(1139,133605361361098),(1140,134706416476306),(1141,1085481323139809415),(1142,1085497268072161446),(1143,851268848849526832),(1144,132506990485703),(1145,16175079631),(1146,1058466323049865370),(1147,139104932765884),(1148,131951059542065),(1149,131951059410991),(1150,1040445877025054862),(1151,114363102093451),(1152,702630265642000443),(1153,74962256289160680241053752),(1154,9150670557827942711496),(1155,136354877857856),(1156,103915929870492),(1157,116562259968199),(1158,58828167438379),(1159,1121530463741853896),(1160,8855419053355559501905),(1161,8671005662968268054728),(1162,436884901942657053),(1163,98968060395688),(1165,1139544311555858642),(1167,508960090112655377),(1168,932353984919879819),(1169,129207314784410),(1170,133605361361050),(1171,139104396075196),(1172,1058466322915647686),(1173,127008760782983),(1174,16712106153),(1175,553960348433203222),(1176,37783433386478436409335834),(1178,391830761847865369),(1179,562985691509047322),(1180,1135026959375114270),(1181,563014831990120539),(1182,1099011915513651410),(1183,3357699267020460384281),(1184,16980541613),(1185,1053962723422486732),(1186,517963990832963606),(1187,4169459592354651783182),(1188,544971293066723360),(1189,1080987619922919581),(1190,126457662201920),(1191,9039481123398356893784),(1192,1139543212648317117),(1193,563012083009732682),(1194,1121528813870252208),(1195,14698496027),(1196,36876591452328370553708631),(1197,941322697374892064),(1198,1121531012893655225),(1199,563003285842771994),(1200,936862535235461264),(1202,76171514199766512648708300),(1203,38690090871215907842564121),(1204,576527830633791591),(1205,130304208887976),(1206,1139539913509396685),(1207,1121529914053189863),(1208,1085466478122246202),(1209,8707921672962785788108),(1211,139104933011692),(1212,436896994691334169),(1213,9298194954321861992519),(1214,1099011914909565140),(1215,9187573055373639852232),(1216,132506655146153),(1217,8855419025868774957083),(1218,113259361976353),(1223,36876185394244378199040026),(1224,1053965471932342368),(1225,761196308224721041),(1226,698105773145972761),(1227,7489927593561005318186),(1228,549504033108009025),(1229,1035948324778795213),(1230,1094495119666118810),(1231,4612194960923368488992),(1234,1121528813870399654),(1235,1085491219147604103),(1236,4722659249833927507985),(1237,76473450479738995181469900),(1238,9335174031211086119112),(1239,1121528813937361065),(1240,62679277158430),(1241,136905574195431),(1242,136905506906325),(1243,15436726383),(1244,128108541304966),(1246,391830761847857166),(1247,130306356633800),(1248,43432857034778),(1249,136905574121625),(1250,130307229122760),(1251,114363102478471),(1252,139104530301141),(1253,1058472370161983627),(1254,16712106137),(1255,9298212975316300472413),(1256,127008761127081),(1257,136904701657257),(1258,1121528814205796553),(1259,544988885588344857),(1260,1121529913046425813),(1261,139104396075189),(1262,129207314825421),(1263,15032860705),(1264,936862535235461255),(1265,554640663652155353976856240160),(1266,129207784546474),(1267,85214298890254),(1268,16712097973),(1269,15101231311),(1270,1099011915513651385),(1271,136905506963637),(1272,3948013091778883608607),(1273,8966176093294126809288),(1275,355820106770759697),(1276,1121528814205984976),(1278,3357573159633824243729),(1279,113259361722383),(1280,8671005666267071373512),(1281,16644980855),(1282,4169428084752130891850),(1283,1035913686403563552),(1284,355810211233259546),(1285,4353827965996922167366),(1286,133605831123122),(1287,123709286867144),(1288,914291202797912078),(1289,136349106495504),(1290,129207314366603),(1291,4722803380417381130272),(1293,4722929486155488100384),(1294,4501442453732627988506),(1295,544988887132012576),(1296,139102516830396),(1297,508942495779250208),(1298,1121529914053157077),(1299,113260167282715),(1300,131951865233435),(1301,9298276039463032750258),(1302,8634058125577939419334),(1303,1085496717980573866),(1304,16175079636),(1305,10470252679),(1306,9335174031206992150696),(1307,1139544862251368652),(1308,127004801384586),(1309,12507189738243388162054),(1310,1117021364273741935),(1311,123709286514833),(1312,391848903789723673),(1313,113253993013263),(1314,9335151449979218165792),(1315,9335137995814782738576),(1316,9335115417333908570144),(1317,1044962118284271751),(1318,8043483010116975058958),(1319,120410617815245),(1321,1139547061408858324),(1322,98967590600762),(1323,85214298890262),(1325,132506990485680),(1326,9039454100151123853394),(1327,98967590600734),(1328,98967590600768),(1329,1040445323644903559),(1330,129207314800794),(1331,8043708269824413597895),(1332,139104597450957),(1333,563014832191529019),(1334,950316152130297935),(1335,1139543212715278509),(1336,76171477315286115515269330),(1338,941318849084194848),(1339,1085494518957547718),(1340,292759816382890001),(1341,1094504467595583690),(1343,4612231007314721300512),(1344,689133765377704022),(1345,1058470171944501387),(1346,129207784661131),(1347,8966176092742692946054),(1348,8634058090386788048928),(1349,134702188298408),(1350,16175079625),(1351,1094503917571063974),(1352,14631002247),(1353,4353895520541424107599),(1354,8043428960324376846358),(1355,9298280542513911357651),(1356,7489927596308643373082),(1357,1094503917638443174),(1359,136905372786914),(1360,1139539913509019818),(1361,1121528814004502732),(1362,1085495068646342832),(1363,1058470171004977307),(1364,1139543212648366256),(1366,3579060181061500878873),(1368,4501275802401184669725),(1369,15638208713),(1370,139103993151661),(1371,9335174031210683146397),(1372,1139539912569716924),(1373,139104932921525),(1374,139103992914077),(1375,16712007849),(1376,16711999657),(1377,9187582064221826457807),(1378,133606770761839),(1379,950324398467506246),(1380,123709286916241),(1381,138554572234864),(1382,515045623493308057539496787994),(1384,132505379938449),(1385,120410080518283),(1386,1139547611030405333),(1387,130306826453197),(1388,914299451417124962),(1389,129207314391179),(1390,932356186828841099),(1391,10201784459),(1392,9150666051479267508390),(1393,1085466478122246174),(1394,134705611301043),(1395,7416311777694326096017),(1396,950324398467506198),(1397,15704481822),(1398,1121528814205984944),(1399,7859033637662647066764),(1400,4058747614811778531342),(1401,16712081577),(1402,120410617381010),(1403,1139547606466494494),(1404,1139547611097038878),(1405,55617266144289887205113992),(1406,1094495119397306507),(1407,3947895998188370518033),(1408,129758144512172),(1409,4501523517975896342554),(1411,16241352734),(1412,1058472370161959051),(1413,124806650757288),(1414,98967590600871),(1415,1116991675178483831),(1416,4464630029828476837910),(1417,139104932765880),(1418,8855491110952751194142),(1419,1040455772562333830),(1420,1035941169831927838),(1421,136904432885932),(1422,1053941280395296874),(1423,9334867740801054752921),(1424,927840490828922958),(1425,1139547608614240440),(1426,128658296397871),(1427,981870484633411611),(1428,950324398400258070),(1429,1139547611231748280),(1430,481918149437243418),(1431,69518842897454578144632858),(1432,15704481907),(1433,1008905284121591904),(1435,10201022487),(1437,1035926881885814886),(1438,3947868970543292342289),(1439,1085495067438088337),(1440,4058639521273291726862),(1441,6973445782741283438639),(1442,4464621008332886630425),(1444,8265069139324829949967),(1445,8080619720685040296006),(1446,136905372786872),(1448,1085494517749383337),(1449,128656685785135),(1450,15100780689),(1451,4612194984015730008111),(1452,981870482821472270),(1453,463918595744325646),(1454,1117025762320244814),(1455,508942496047685664),(1456,689133765377703966),(1457,1053967118582825098),(1458,914291202865094670),(1459,8080619720685040295950),(1461,5903665253400882323595),(1462,1139514620849135674),(1464,123705595469969),(1465,1058466322915647503),(1466,136354877857822),(1467,1035913686403563607),(1468,7859141725703172726934),(1469,833228057832972320),(1470,1094503916765880527),(1471,1040445877024596103),(1472,1121529912576540872),(1473,4353895520541424082966),(1474,129207314800787),(1475,596758131924656327539518218446),(1476,1080962878159519856),(1477,1058466322915647623),(1478,117570471193471488694116358),(1480,1121530463808970936),(1481,562985691509096480),(1482,5111783787106199810167835981381839),(1483,211686776753012753),(1485,15101198369),(1486,7416419864085382987921),(1487,136905372786841),(1488,1094498968896159890),(1489,9187573055923462873297),(1490,1035951624051876045),(1491,8255332416),(1492,128105185681579),(1493,1053941280395296891),(1494,15100780697),(1495,16242262139),(1496,508942495779258400),(1497,139104933011625),(1498,15704481878),(1499,139104933011644),(1500,1117025763528237145),(1501,78617229123606),(1502,4612194960923368480800),(1503,833234654902837280),(1504,1040445323107950673),(1505,128656685883470),(1506,136355146326136),(1507,436884902009831455),(1508,1139544311555907797),(1511,1139544312159985845),(1512,9335174029561348923592),(1513,122406174417886809864421391),(1514,139104530112700),(1515,1139543212648169648),(1516,132506251927697),(1517,1139545412208435407),(1518,1094494568299462824),(1519,16913350779),(1520,139104060022955),(1521,128658296496230),(1522,129207784661199),(1523,8634004010903483572238),(1524,1080992560945946667),(1525,113253590360079),(1527,1053968764628787306),(1528,1089970077414260859),(1529,576522879072960544),(1530,14630739998),(1531,138554706452539),(1532,16913416315),(1533,126458467901530),(1534,16241352795),(1535,1843233),(1536,16242131067),(1537,119856968982552),(1538,4722659247634904195089),(1540,9150269673130078494743),(1541,1094503917571096749),(1542,133055940354144),(1543,936862535235281035),(1544,1134990677303369817),(1545,9150269686874108518416),(1546,138553901154423),(1547,8486186877131357364311),(1548,136349911801884),(1549,136355548946544),(1550,1058470171944542346),(1553,131949650641003),(1554,131957099815024),(1556,5301854223),(1557,1135026961186545691),(1558,136354877857850),(1561,136355684073591),(1566,1117024656970113136),(1567,1080990362393010288),(1568,1089997567486255182),(1570,119860592861262),(1571,134706416214162),(1575,126457193234599),(1577,16241352790),(1578,8670987639219748421766),(1579,7859263336086982803592),(1580,7986896926),(1581,128658296463466),(1582,131956831346800),(1583,83569393999930),(1586,4722659249833927499793),(1587,36574359997414816984080409),(1590,133050571644944),(1591,133051108515864),(1592,128653062004760),(1593,119856432111632),(1594,1053965466362183739),(1595,136354474958906),(1596,4464634545523806445655),(1597,1135030259722166361),(1598,128658296397882),(1599,8855473062466562695215),(1603,131949650665584),(1604,133057014095984),(1605,136355683197048),(1606,128657893843040),(1607,4464621008332886638617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ddc40c86eb0f45 0x1ea40678015104e 0x1bac00a4777904a 0x1e8e06787a3104f) (w 0x1ec4414c27b124d 0x54104862b0542 0x1e8c05e871508be 0x20943d487770c82)) (q (w 0x10f422883728c83 0x2f5c22784a515da 0x5426987dc88a3 0x265a320c6410eaa) (w 0x190439647778942 0x234417e88e08c83 0x1e144e387cc8f47 0x126c39688190f46))) (q (q (w 0x2ebc2528c01061a 0x7f23c2c64117f2 0x9b415047b18b1a 0x1f362c180870f62) (w 0x1aa422f87dd8df6 0x80c3c287550e2a 0x19045d78bf917ae 0x21c37d48198e5a)) (q (w 0x238452983a116ce 0xd1c3aa84a508a2 0x117c10187dc88a3 0x1cb43208b070e2a) (w 0x163422887850eaa 0x3004583871517ee 0x20643c28641175e 0x1e1610587cc88a3)))) (q (q (q (w 0x1c543aac7550df6 0x1cb43208b0708be 0x2a0a3eec4510f52 0x2f943ee4819861a) (w 0x1f763208baf1802 0x60456d88870a51 0x3cc09d80750bfe 0xc3437d83ef0d5e)) (q (w 0x3004583858308be 0x1ea43968641175e 0x1ea43aa87dd08a2 0x117c583872d08a2) (w 0x252a228c7150c82 0x2ebc1f788e1061a 0x3b222fc3a11802 0x5945734529807e))) (q (q (w 0x1bee15e8b4a8c83 0x206a1bcc94b06f1 0x319a38acbd7037e 0xcd21e8cc6f07a2) (w 0xbc4382834d1852 0x30042c683e90fc2 0x28845d784a50e26 0x15f42288561160e)) (q (w 0x12941bc84228eab 0x30342bd857d05fa 0x30045d782b50eaa 0x1c3a1bccbaf1572) (w 0x282c15c82bd0fc6 0x24b46298bb90e0a 0xe0422f830d0926 0x30042c583ed07de))))) (q (q (q (q (w 0x3a222fcbaf094a 0x24bc63780cd007a 0x314c6068155126a 0x48c08f8b07084e) (w 0x15d422f80f3105a 0x3a65b6870117fa 0x31ba22fc3a10aed 0x2524129825901e2)) (q (w 0x1c1435d8c6d0076 0x5545d78c010fc2 0x109c606403b9916 0x47c583845f0076) (w 0x2ff4079882d0246 0x14245b6870104f6 0xfb201dc2b501d2 0x3004074803b08be))) (q (q (w 0xee228856106f2 0xc1c074c1d70935 0xa4401d82b70956 0xee6008baf06f2) (w 0x541bcca090e09 0x2ce05980ec88bf 0x2afa134c47d04d1 0xacc52986bb88fa)) (q (w 0x11442b08b6d0076 0x1cc0b283d08eab 0x322c2c5812f0256 0x322c2c583d08f53) (w 0x1d563aa857c87a3 0x20b420580cd0a51 0x2ff40aa87a901e6 0x303438082b1160e)))) (q (q (q (w 0x15845d78abd175a 0x1d542ba850308a2 0xacc29382450482 0xc343de42418076) (w 0x15841e88700848b 0xf46120850308a2 0x31b438082110fa9 0x303421381690282)) (q (w 0x322c1208c6f07a2 0x2ebc25287130b06 0x9063aa84510ac2 0x2af428f86bb17e1) (w 0x9065d7803b0482 0x15ea039c16500e5 0x47c27643d18482 0x2db45fe882d0246))) (q (q (w 0x1c145dc85d4823f 0x47c1f78269061a 0x2db45d68c0d02aa 0xec60083d10e02) (w 0x2ebc3aa84a50e26 0xa8201dc4510ac2 0x5208fc14d0b06 0x9ec380811f0416)) (q (w 0x2ebc3aa84a50e26 0xec63784510ac2 0xee58382410af6 0x7ea08fc1670851) (w 0x6aa091c58d0b06 0x36c54041fb80ee 0x9a647183408483 0x10821e8c7e511f9)))))) (q (q (q (q (q (w 0x1f042cb44ed878e 0x7b44ea821a8a3f 0x196c0e8869e83db 0x14d4067416182c2) (w 0x74656a8112819f 0x18ea293c9390d3d 0x2f439386a318ca 0x14be29787de8aeb)) (q (w 0x196e387855b0f3d 0x28fa35dc5670ed9 0xed4444475582d2 0x2d3435343b581f6) (w 0xa2c12983b517e6 0xed435547a9915a 0x1a8a3d4c5310f52 0x1ea629b87a9076a))) (q (q (w 0x2f43d483b50d29 0xe3c02c812e876b 0x10e449e897d0746 0x1ea61fb83aa80b3) (w 0x1fec03b8b550c5d 0x2f43d487230dce 0xed433986950e02 0x1f765d182968fab)) (q (w 0x15323efc2030355 0x2f722a6c25109ea 0x18b23f1c9e91582 0x2fac03b83430fca) (w 0x114c289813d00ea 0x33400a85530a9e 0x14dc38780cf04a2 0x209629887170d26)))) (q (q (q (w 0x1d45f58ad90689 0x54229820b0356 0x2e44389824f0a9a 0x1a4c2c8882509ea) (w 0x1c0c29887170d66 0x10e4388842f0e1a 0x153629b870f019e 0x20961fb8c5f10e1)) (q (w 0x545aa8a790c59 0x99459b88250e16 0x1a4c29887170a9a 0x2f43ea83b50ce2) (w 0x1c2c1fb88608a9b 0x1f7614b87dd068e 0x94c3ee8a230e25 0x1c5c3f187d5017a))) (q (q (w 0x5406783d30a62 0x1c5a3eec5370e1e 0x11543ee85310aa6 0x153629b870f0a9a) (w 0xb344f4829714a9 0x23423eec98108da 0x223c52a8297144a 0x108a3eec9810fba)) (q (w 0x20962a587e39586 0x1c2c50d83df18bd 0x14c438b80cf104a 0x1a4c5f581aa904b) (w 0x82c38687030d66 0x164400a8825105b 0x14dc38787dd0e26 0x209606785310e2e))))) (q (q (q (q (w 0x15b41e083c506a5 0x1c2c1fb8a1b083e 0x1dc144862d0442 0x162c2c881ab17e6) (w 0x1c0c29886b30a6a 0xa26389820b0e1a 0x78c15b851300b1 0x302c24c830303ca)) (q (w 0x16624f84a10e22 0x1a4c02c82890029 0x295423987dd0e26 0x14dc387882508ea) (w 0xf4c298871713de 0x20b400a4059819e 0x15343ee871300b2 0x2f438786710e2e))) (q (q (w 0x14c429b80cf0b22 0x3ba02cc7d5076a 0x1f1c066825110fa 0x1fe449f865d04ca) (w 0x162c13a821f0a6e 0x14dc39382830212 0x7940b38b2e83cb 0x1ea43bf83b50cf2)) (q (w 0x14dc35185850212 0x44c0708a0083cb 0xd4e00285788513 0x14dc5fd81e50f3d) (w 0xd14192834283cb 0x69462789e0876b 0x1dc60986348783 0x9ce13986988943)))) (q (q (q (w 0x14a22a6c3670c5d 0x1e4048456d84ca 0x1e84274863c80f3 0xfb2048c20b0412) (w 0xd416582b718ae 0x23aa274c839007a 0x159439445798116 0x31d463b45858e02)) (q (w 0x18d629c8045078e 0x19e6068858b0775 0x140c28885451789 0x160c33c838109fe) (w 0x2bac5ef8baf0b16 0x94c63880450fab 0x14444a08b1a8fbb 0x2ebc3ee831b10ba))) (q (q (w 0x21445d747dd97be 0x1f523eec7dd17be 0x31c45da831b04b2 0x1f563ee8585178a) (w 0x2f7c5d7826510a1 0xe2c27f47dd8faa 0x162c57448258a2e 0x20c6607887a905b)) (q (w 0x160c416894f09fd 0x2ebc3ee8bc50b16 0x13cc2bb482d88c6 0x44c1958443106b) (w 0x18d45598423056e 0x3640228181105a 0x115412880cd01b6 0x20943ee8bc50faa))))))) (q (q (q (q (q (q (w 0x10ec5d78bdf0fe6 0x204447c82a08887 0xe7409d44558b06 0x2f0c0438455022e) (w 0x29a413d832b0b2a 0xfa4279857b0aee 0x2bf418480f3021a 0x2f7c3f98aeb175e)) (q (w 0x942184c0150b0a 0x10ec5b181811496 0x82c6118090905b 0x45c1ce82a08123) (w 0x9ec37784550122 0x14642be84df001e 0x13fc56b8325033e 0xe4435782bb04a2))) (q (q (w 0x54184882d01b2 0x110c21d87d515d6 0x2f7c3f98825056e 0x2462c18585175e) (w 0x8040ff820b17d1 0x159438543098b1a 0x110e2c2881302aa 0x115631685650c79)) (q (w 0x1dc0438bc30b36 0x204e21d87f300ea 0x80c10482330c79 0x160c2b286cf0542) (w 0x18b410481aa8d9f 0x54575858d0b06 0x20b638687030d66 0x1c3441687df0465)))) (q (q (q (w 0xc2436786b30e06 0x2442c2858d0326 0x5440985830886 0x2f7c3f988250876) (w 0x204c2518aeb175e 0x2f7c4128aeb0886 0x8ce5d780150fe6 0x44c51b84f31285)) (q (w 0xac411984231462 0x2f7c3f988250122 0x44c4a14091975e 0xac451b842309e6) (w 0x20444a44233975e 0x12dc2be827b0522 0x28c41194309856e 0x293a119c1170612))) (q (q (w 0x1bbc2bb84e509e6 0x12cc12588ed056e 0xadc25b8a488613 0x2eac11986348947) (w 0x94c2c2826104ba 0x2f145d788250122 0x1fcc57587d50fba 0x140c51b44b797be)) (q (w 0x128c158843b0612 0x2eac57582330886 0x1f542c2826104ba 0x2f14412809104a6) (w 0x2ebc5ef87f30fba 0x94c2c585830a8a 0x24425b87dd178a 0x162c2c185448123))))) (q (q (q (q (w 0x1acc091423384a6 0x8243e687030e1a 0x2bac184c11708aa 0x128e00a85850faa) (w 0xaf425186350771 0xe045e2858b17c6 0x2ebc0488bb50a02 0x12cc53744a38fba)) (q (w 0x30941a389811756 0xfbc17885d5066a 0x1fcc2c6813b01e6 0x21c5ef8baf057e) (w 0x2445e28c8d0c6a 0x128c00a8aeb0fba 0x16143ea8aeb0612 0x6741e04309802a))) (q (q (w 0x256c2ca817b0346 0x27ac31a8c8d04a2 0xf3c06683091786 0x2445e28bdf104a) (w 0x160c3ee8baf0fe6 0x27ac31a85030466 0x209427e83091786 0x1fcc0488bc517be)) (q (w 0xeea119c7dd175e 0xc245e189eb0c6a 0x2f7c4128bc50b16 0x2445da85010702) (w 0x8cc3ee8baf0fe6 0x11540a885848123 0x50422184291592 0x1fcc57588250122)))) (q (q (q (w 0x1a0a048cbaf17be 0x18ba119c6710aca 0x5643398695028a 0xc2606d8b60828b) (w 0x8d2221c2b51199 0x134c2f54235842a 0x12de26287408947 0x1d82020c5a30081)) (q (w 0xd8401145a390fe 0x7ce19781f28047 0x157a2d3c5a70841 0x2f43d7455f8a6a) (w 0x74e0ba81d28bd7 0x2e0a090c1650241 0xacc1e846cf8a6e 0x1bbe002883087a3))) (q (q (w 0x151a0a7c14f07ad 0x16844b443d78b42 0x16a62d48bf28e83 0x72a225c3510895) (w 0x133c18541cb82ea 0x10762d5841c8617 0xa822d2c5a50b2d 0x14e402045ab817a)) (q (w 0x14be2d0852e8083 0x2e1a29cc4c70e81 0x36c2b645a186ca 0x112e03d844a8adb) (w 0x2208c0bd0821 0x159438640018212 0x159438147418f1a 0xf3433c47618e7a)))))) (q (q (q (q (q (w 0x47608e80ca8cf3 0x108a3d7c03d0389 0x15723eac8f30462 0xa141a047dd81e6) (w 0xbc436c42858f7a 0x204629e87168fbf 0x281a409c19f032d 0x156c38548258a6e)) (q (w 0x14dc34d482d8f12 0x14dc2ba48318d46 0x14dc0f2870e8aeb 0x30441fb8658907f) (w 0x2186210841f0792 0x137a30dc5130c35 0x129c1b984e51752 0x15c098486393ca))) (q (q (w 0x1c5a02bc1150222 0x1c12088c64f04b2 0x219634c87490212 0x1dd438987fd0e55) (w 0x7c448b48678f06 0x217642e8bb712ee 0x21ae0a0812d0739 0x26aa37ec6fd0e5d)) (q (w 0xb8c1bd486390c6 0x138427384b115a2 0x2edc0f8897690db 0x219e43386a683e3) (w 0x189a439c1ad0f11 0x137a43dc6a70422 0x1a7a26fc4e5037e 0x21c3a9487d9692)))) (q (q (q (w 0xa2c38c487f8d4e 0x4aa145c8850ce2 0x82431b405780ae 0xc3447381128257) (w 0xbc05948859252 0x2ce18683110726 0x221e24b896b0939 0x5b244bc30f15a5)) (q (w 0x130c39348ad8982 0x1f9c3a948c18e56 0x78c01d82928fcf 0x126c2be88e500c6) (w 0x300418384ab1246 0xea464cbf9175e 0xee5fc8baf0bba 0x2fe22eec60b0935))) (q (q (w 0x12b4170460b90ee 0xadc284851d11ee 0xec4648bf9175e 0x2ebc5508bf085c3) (w 0x12b45f0843d17f2 0xb84239847d17e2 0xb863058bf9175e 0x11f638085610e59)) (q (w 0x2fe42c18b430af9 0x12b4644801508fa 0x2ebc5fc860b17e2 0x1476170855304a6) (w 0xb8628e82e1157d 0x142452d89090af9 0xec30582e1094a 0xb865d78bf91192))))) (q (q (q (q (w 0x1b8a03dc07b0029 0xacc25a83750d82 0x14542a5437588ee 0x199c2ad864e8a13) (w 0x10e4226865a8a2b 0x2f7c2c5858d085e 0x1cac1a6871c889b 0x160e4bd80448a3b)) (q (w 0x2f7c17082b90fa2 0x17162e287048c17 0xb8423b850906e9 0x10e44e9888686eb) (w 0x1136231844c8a13 0x1912360c34d1595 0x20b2371c62d0ab6 0xbc40228423140a))) (q (q (w 0x2f7c186865b0b8a 0xbc42c686d9105e 0x2f7c18685830b8a 0x474077465b905e) (w 0x10e432d411d807e 0x275232dcbdf05c2 0xadc32d8acb0db2 0xbc42c684ff0a26)) (q (w 0x160c24985c5060e 0x20bc5ef830d0872 0x11342a5465b85c2 0x10e42c1865b09ea) (w 0x20bc5ef830d05c2 0x20b41ba86c08a97 0xd1c03d84230dc6 0xbc42c683330672)))) (q (q (q (w 0x20bc5ef830d0b8a 0x36c132811c86eb 0x11cc305411d8ada 0xadc1ba804512f6) (w 0xb842a583a906eb 0x20bc5ef830d060e 0x152c1c583748a97 0x2f7c186830705c2)) (q (w 0x2b1c1f44375905e 0x20b41e483750b16 0x145628a882f008a 0x1b8c2e2807b096d) (w 0x28c456481131596 0x145421183e90716 0x1ee1ba82e1105e 0x25ec21c89ef0a11))) (q (q (w 0x20bc5ef8045110a 0x142615c837505c2 0x1f442368aa70de1 0x4ec44145158872) (w 0xd143f2807502be 0xe2c28a85831252 0xdd41f783e901e6 0x2f7c03d85090572)) (q (w 0x97a03dc2e1105e 0x1b8c00a888302a6 0x160c49487e502a7 0xfa4079838b0a2a) (w 0xae4284882d07de 0xdd4170882f17be 0x1f940a9882c82bf 0x2f7c4178929110a)))))))) (q (q (q (q (q (q (q (w 0xdd44508bde82a7 0x57c22685508a13 0x20bc1ba83e909e6 0x14240afc26505c2) (w 0x12745ef444d80f6 0xdd41f7844d00c6 0x1ee03d815f105e 0x1ea0afc9ef110d)) (q (w 0x21421bac2e11766 0x2edc1ba8a35047e 0x1ee170807b03e2 0x3c09342e18dda) (w 0x1aaa006c00d0012 0x26a21bac64904b2 0x131c00a444d817a 0x14262668014893b))) (q (q (w 0x5228ac5c10029 0x2c9400a454b89a2 0x160e05e855e8adb 0x19c2305c4c502d9) (w 0x2c9c38480fb01fe 0x19dc140871c81f7 0x196e178813e81ff 0xdbe25289c906dd)) (q (w 0x1b0639081510c6d 0x1b6638e88330ca1 0x1bb635381470d09 0x158c17a813f07c9) (w 0x26c10d413f810e 0xf3432441eb83d6 0x9cc38e45638d56 0x2bb4195895484e7)))) (q (q (q (w 0xadc46881dc8657 0x23264da88d083bb 0x28d2466c0770a79 0x2edc4288bb3047e) (w 0x135621c84d491c7 0xafc0f88293176d 0x2f5c38a821691cf 0x23b61e383ba842f)) (q (w 0x1c9a18bca69062d 0x23de38f80bd02c6 0x1c9c38f85370f91 0xb4547809d002a) (w 0x152c39348fd8056 0x24664838596922f 0x1a5403a89e714c9 0x4ec34a491d91fa))) (q (q (w 0x3cc50883ee9253 0x14f433949299252 0x1c744a68928925b 0x23f448b8075123a) (w 0x2476015802d151e 0x24a6212834716b5 0x1c9c38f88850e3a 0xfa2497c141151e)) (q (w 0x4cc54983810cb6 0x4ce29b83c7077a 0x4cc3978ab711c5 0x1c042ad88f68267) (w 0x1c9c38f81330e62 0x253438e839d0e46 0x24bc34a88070116 0xb4547891711fa))))) (q (q (q (q (w 0x4ce48e80750056 0x196e02e810b0d71 0x1c74099832f011d 0xfc403088f791ea) (w 0x1ae232dc1330cb6 0x4cc32d839115b6 0x23f629e87008cb7 0x23da48bc06107dd)) (q (w 0x4cc48b86b90722 0x504494839c91ef 0x1a5403a871d11fa 0x1ae41c887e10ce6) (w 0x4cc32d88f700ba 0x23641e786b88cb7 0x4cc32d87270872 0x2f448c465b8e3e))) (q (q (w 0x238e0f888e291ef 0x23f61b3836511f5 0x1cac31f81510d4d 0x24665ff8806922f) (w 0x1bce3178bad0de5 0x5340a88bad0c45 0x13b439746f38de6 0xf1c53a44ed817a)) (q (w 0x543da8b3c923b 0x2a3c394862f0e02 0x11b439582cf0346 0x1cbc29b8727074e) (w 0x224400a47b58a62 0x118421783450e02 0x224604582cf0346 0x2a3c39486950f6a)))) (q (q (q (w 0x14dc39381a3059e 0x1c7c2c8858b10b2 0x16142cb47b58d72 0x1ca42c2859e925f) (w 0x1ca420887209267 0x271c15b83030602 0x1a5404587e501c2 0x2f44994411802a)) (q (w 0x19424a6c0151293 0x6ba4a7c69512f2 0x253c06d803902ca 0x1c8408482210e46) (w 0x13a4a7c6950e02 0x45c391839d05aa 0x1adc38d8725017a 0x13e33987210d2a))) (q (q (w 0x256e3288143127d 0x1c8404e894f009e 0x1c7c208894d16fa 0x1a52027c7010d2a) (w 0x13442af441192b6 0x1c842088a630e4e 0x14ec3934411817a 0xbc42668891039e)) (q (w 0x104453283ef0e52 0x54380871f1466 0x1046027847d0e5a 0x253c2ff859f0e51) (w 0x54045871f017a 0x1046208804f08fa 0xc0c39481cf0a75 0x271c15b872705e2)))))) (q (q (q (q (q (w 0x10443f280e11156 0x1c0400a804f0e5a 0x13e3da86b90116 0xe14070c10907c9) (w 0x1046186872105e2 0x134405e847d0b2d 0x2f4497453b802a 0xa2406481ee8abf)) (q (w 0x52c40381450ca2 0x1c8454887fb0282 0x1dc3808303061a 0x157c09986950c5e) (w 0x14ec224801509a2 0x14e44bf872e83df 0x269c5be872b013a 0xa2609984490512))) (q (q (w 0x2df4468828506e1 0xa2440387fb0e42 0x4cc0f789c70f7a 0x1c04268853b0abe) (w 0x1a54317801500ee 0x4ec4ab87208267 0x5403b89190ff6 0x287a0f7c6950c5e)) (q (w 0x7bc3804289878e 0x1cb423e8411009e 0x1a54380871f0872 0x1c9c16781a308c2) (w 0x1ae43da804f0266 0x1ed405e80151266 0x4ce10481fa809f 0x1d8c3528a410cbd)))) (q (q (q (w 0x1d9c520866283df 0x25643af41fb8d52 0x111c220876f0f22 0xf1c1dc43719802) (w 0x1106268893a8823 0x1a9a223c6c10d39 0x147a29cc63f00ee 0x264c10c451f817a)) (q (w 0xe406d80a103d6 0x2f416b40a18116 0x1a9c0aa878283d7 0x2144115421983d6) (w 0x165a133c00704ce 0x14ee592804503ca 0x18b20b1c1630f3d 0x1a4c38186b30266))) (q (q (w 0xf84403853b0e1a 0x167e59280bd09ca 0x1c3c331c53702d9 0x62c14a886b0a76) (w 0xca4548859f0906 0x2f41808327064a 0x5459282b1008a 0x1c3c29b82d6852b)) (q (w 0x2344403853b0e26 0xa544e383e906ba 0x181427a86db082a 0x2f411285530a9e) (w 0x1ec0228007009e 0x9441338005002a 0xa5615a826501b6 0xa54115823d0a9d))))) (q (q (q (q (w 0x99406d8251000e 0x219c41f81ea852b 0x3bc1f680750282 0xbb423b811d0686) (w 0x1b6c15b82cb05d2 0x8f411584f50a26 0xa542a9854f0c0a 0x5403d8045000e)) (q (w 0x99406d825104ce 0x153c1d282b6823b 0xf041da80ed112a 0xac13280db047b) (w 0x94019819d0346 0xa0c0b1411d823a 0x58e07980450e0e 0x14dc3878bbd0f3d))) (q (q (w 0x1a4a133c04518ba 0xa5615c83bd01a2 0x1a9c37a8a410cc1 0xc9e2e08782864b) (w 0x147a194c07b02d9 0x11b41d343a580f6 0xd1c14a83428783 0x22aa14ac0bd0842)) (q (w 0x1c4c29dc5a7068e 0xa5429b870f0782 0x2cdc349813d00ea 0x114327870b18be) (w 0x21441334295823a 0x1c02784d70a76 0xf2400a80cf000a 0x4741924267808a)))) (q (q (q (w 0x1140028007009e 0x26fc19f453b8782 0x14ec22185770226 0x2a3c1e084730a22) (w 0x11406781a3059e 0x22cc00a453b874e 0xed45bf807511f2 0x1fea2cfc2cf06b2)) (q (w 0xd141b38075122e 0x142cf8319145a 0x167e3ba87a1059e 0x4743c181610f51) (w 0x2f429d87ad0b3e 0x2a3c0028007009e 0x11406781a3059e 0x1a9c1e087750e26))) (q (q (w 0x144c27f453b8782 0x93c1da82b70716 0xe9c23982cf0052 0x1e0c55686608b3f) (w 0xed45c046058d4e 0x1aa616783a708e6 0x1812360cbbd0c89 0x58412882531762)) (q (w 0xd6407984f9023a 0xc044e383ef07d2 0x23ec02780451702 0x542cf86a90116) (w 0x11cc36d8007000a 0xd661d381a30782 0x1a9c33089171379 0x23a406782d7139a))))))) (q (q (q (q (q (q (w 0x1d405e8007008a 0x22c1e0801500f6 0x10fc16788d70fc2 0x1e221acc6db06b2) (w 0x82c14a81ad10c2 0x14003804f017a 0x4740b08015008a 0x1bd4302429586b2)) (q (w 0x58414a859f8d4e 0xd6408e804510a2 0x94c5d842958782 0x82c08e8161052a) (w 0x540028007009e 0xa427a8250852b 0x1b6c0d188ab0a9e 0x13c14a834716f6))) (q (q (w 0x58400a8005000e 0x53c3534295823a 0x1e0c33087750a76 0x11405e811d052a) (w 0x165a14ac3c106b2 0x109c0a08bb10a76 0x153c1298ac511f2 0x108c1b381130a26)) (q (w 0x13c36d80bd052a 0xd6403d8005000e 0x1bd412f42958782 0x5416b86a70c7e) (w 0xb5c48b453b80f6 0x2f41b380150a76 0x11414a80cf00f6 0x11229dc3c106b2)))) (q (q (q (w 0x58400a82d70b3e 0x2f429d82d7823a 0x11414a80cf00f6 0xb5a29dc3c106b2) (w 0x1ec14a8045019e 0x108c05e83c106b2 0x9411e42958a76 0x944015819d0066)) (q (w 0x9613280db052a 0x2fc62383a913d5 0x9942a7802515ca 0x243a012c295000e) (w 0xa544f582b311e6 0xbc44e3402b8fc6 0x97c31183671606 0x4240fd8935002a))) (q (q (w 0x14003804f00f6 0x2d5454a40bf808a 0xca20fdc13901f6 0x8f601582951136) (w 0xa5435180bf0ee1 0x8f2015c0250056 0xae00a802b09a2 0xac59b81fb0d25)) (q (w 0x965ff8015004a 0x18ec08b822116ed 0x540e7820b0f86 0x20c462e8c5b0e1e) (w 0xca416180450a6e 0x5447e84228057 0x271c186802a817f 0x13c01282950f82))))) (q (q (q (q (w 0x1912015c005000e 0x59c0b141fb80ee 0x50457a83ed0542 0x744213890f0742) (w 0x1f0403d80bd056e 0x9414a8ba5017e 0xd7c0028007009e 0x22f2012c8f30056)) (q (w 0xa445a825110a2 0x23ac2bc81ed12c2 0xadc0ee82cb08ee 0xc344cd800712ca) (w 0x2312015c295138e 0x276406740bf8052 0x10ec022802b0652 0xa544e3830d164a))) (q (q (w 0x24fc333402b802a 0x1dc2067c77b0d5a 0x20fc022416383ea 0x58e0b186a283a3) (w 0x1c220eec32f0519 0x193c3858693029e 0x58a0a7c025017a 0x7440a780cf0c1e)) (q (w 0x540b0802b03ba 0x13c022811d00f6 0xa5405e8007000a 0x1f14311402b804a) (w 0x2f44f184210792 0x13c0158369068e 0x540228005000e 0x33e012811d02c2)))) (q (q (q (w 0x1141e4860f0cb9 0x53c307877e829f 0x2f42a785131136 0x14dc307414f80f6) (w 0x53c210807b0efe 0x58446880cf04a6 0xd1c022811d002a 0x9414a80bd0056)) (q (w 0x11408e8c168057 0x2f42108025052a 0x33e14a802b0fb6 0x33c0a7c5370089) (w 0x33e14a802b074a 0xac1d28a2318b9 0x19720f6c253052a 0x3174022853704ce))) (q (q (w 0x9414a811d074a 0x33c0f6808b0056 0x1d7429b83a4819f 0x5401280cf0efe) (w 0x1402782950056 0x4740b0402b800e 0x2bea012c0250056 0x6bc3f2402b84ba)) (q (w 0x2204dc06f0136 0xe74015809b1326 0x504403808b0072 0x9c412f400981b6) (w 0x86a067c7b10137 0x2f42c3411d8116 0x1c027800901b6 0x1aaa0d7c203000a)))))) (q (q (q (q (q (w 0x26e32187170136 0x1a7c31c80cf0e15 0xc0c18087f2819f 0x8f64ca83ec83db) (w 0x53402286790702 0x16145e28c7115d6 0x2fe2133c0250fe6 0x271c3d188d116fa)) (q (w 0x12942ee428d861a 0xa34002882f124e 0xadc28b88e0852b 0xa540f6882f1802) (w 0x15e410b4295851a 0xa34417829506c2 0xa842a482948543 0x29ba146c28d105e))) (q (q (w 0x2ebc25989c911a2 0x234426f429597be 0x8c15b42a19392 0xe9c21d8bc9037e) (w 0x8e15084b1037e 0x267415b83e71235 0x2d4423d843b05af 0xa8425889c709ce)) (q (w 0xc0426c81c48603 0x2eac01e82a10046 0x2f7c1268247052a 0x2ebc0488267044a) (w 0xfa2011c28d0fe6 0x1b6c01a84f9067a 0x94174847f059e 0x15f201ec1c3033a)))) (q (q (q (w 0x14a407780cb024a 0x7b425d89c9056e 0x1c06d803d138e 0x70c5ef87f30046) (w 0x2441128bab0382 0x2d14638403d975e 0x2f142c28aeb007a 0xf60118c25004a)) (q (w 0x9641eb80250635 0x11942c2858b18e2 0x8c6128025178a 0x32c13087ae8197) (w 0x5401e83a717c6 0x2441128bab033a 0x45c0d7403d975e 0x13a4519821b02ca))) (q (q (w 0x6ec08e819d01b6 0xe9c5f180cb037a 0x8c5d5803d037e 0x2ebc04882250fe6) (w 0x1b6c27a8940807b 0x2ebc048803d17be 0xb2c01f82ee8197 0x5042138008807f)) (q (w 0x323431a85a6823b 0x2f7c5d783470462 0x7b416b4125984a 0x1fcc092803f138e) (w 0x32c0c584810876 0x4740118025178a 0x2ebc5ef803d04ce 0xfe35d870a807b))))) (q (q (q (q (w 0x118c23283a70889 0x32e17080230c96 0xfa004c00902c1 0x2402282e10512) (w 0xadc25580e8824b 0x3a600283e90716 0x5447c809b0f61 0x3a4122836300ea)) (q (w 0x13c01180250ad6 0xc340048005000e 0x108401e8347024a 0x25b425588348137) (w 0x3a61f4838b056e 0x1d400a88f9019d 0xc34074824506c6 0x241a381250136))) (q (q (w 0xf40028007009e 0x15fa04dc0bd0046 0x26c45384ad0fd6 0xd1c01e8125061a) (w 0x50428b8a448137 0xd9c213811311f2 0x1405e804f0136 0x109a04dc023000e)) (q (w 0xe84108857b11de 0xd9c08987e118da 0x2ee42f140cf9802 0x33c6068009004a) (w 0xd1c04d8c8908fa 0x26e01e8023017a 0x45c5ac807718e5 0x964601842702ce)))) (q (q (q (w 0x3a610582e11762 0x3a40a6811d1805 0x192c092801517ea 0x26c5c5809d0046) (w 0x26c211411d807a 0x944112852a824b 0x284511816504a6 0x300a050c517002a)) (q (w 0xf1c15b80a112ce 0xd0c02282cb0066 0xfc1ab8c730116 0x7b408e81250012) (w 0x162c05e80bf138e 0xb84011864b1802 0x26c5c580cb013a 0x255c0a9409b807a))) (q (q (w 0x22c016888506fe 0x20bc5c5830d17f2 0x543e18882805b 0x1b8c24d8211038e) (w 0x2b2c2c687e5050a 0x13c0168b8b061a 0x8c4178005000e 0x20bc5be803d0136)) (q (w 0x1e01e809b17f2 0x300418686af02f9 0x242011c007175e 0x8c016c229170a) (w 0x192c0c9866c807b 0x7b415b844f0fae 0x8a40488c0b0872 0x288a04dc82f013a))))))))) (q (q (q (q (q (q (q (q (w 0x944325825317fe 0x1040d2876b007e 0x78440b85170136 0x20bc00a81d70316) (w 0x8a401e82e1013a 0x8c0e3807b000e 0x187a011c00702fa 0x60435a85651186)) (q (w 0x8c016803d824e 0x27ac01f402d800e 0xb8400385170082 0x8a4048882f0872) (w 0x234190803e8137 0xb840038041050a 0x8a4048802d0936 0xe3c0038023007a))) (q (q (w 0x24421c809b09fe 0x1c011803d0452 0x2f6c01f408d805a 0x23424980410aee) (w 0xf411480910872 0x20bc17080070046 0x204c020408d805a 0x12b400789eb007e)) (q (w 0x13f45068499057e 0xb4170882f011a 0x8c01e82290122 0x2e14600402d800e) (w 0x8c01e802d175e 0x2ee41dc4023800e 0x322402282b9019e 0x165402e87a311ae)))) (q (q (q (w 0x11f41f4838107de 0x162c05e8baf17f2 0xb6011830f00f6 0x14aa01ec4691611) (w 0x2445ef822508ae 0x434031805d007a 0xc3c03d83e907de 0x300a016c02d0046)) (q (w 0xee40e183cd01da 0xe8c0cf89d11536 0x13ec0228b090702 0xd1414282b90a2e) (w 0xafc46c8497110e 0x300441782e10b16 0x8c01687f30622 0x1294074864a807b))) (q (q (w 0x17c639849b02a2 0x20bc04e8b091396 0x545fa805f8622 0xb840038041007e) (w 0x300401e84390046 0x13ea011c02d0fe6 0xae40cb80451652 0x2f3c006819f151e)) (q (w 0x8c066858b0872 0x20bc3f984ad1802 0x45c5a28c02801b 0x545fa8a7918e6) (w 0x192c0068041007e 0x8c0668007094a 0x1fcc417809d05c2 0x36402f8126801b))))) (q (q (q (q (w 0x8c04e8b451806 0x10401f8bf5002a 0xb617087f3000e 0xf618880670935) (w 0x300c325814d046d 0xf409380d9005a 0xfc4e4811317ea 0xb8401180070082)) (q (w 0x34600882f013a 0x2dc1fd402d8fe6 0x10e453d8311024e 0x30043f9800d005a) (w 0x23d2006c023000e 0x2282016c0b9016a 0xb418680070302 0xfa2003c023001a))) (q (q (w 0x235c15c802d9652 0x1c02283ef00ba 0x8c066858b061a 0x93c0114007801a) (w 0xe72003c0070122 0x2e6c1ce400d97fe 0x8e1ce814506ce 0x1a201ec1470c29)) (q (w 0x23fc182806d00ce 0xf435c405f8112 0xbb40e18486807b 0x2c3458589a480c7) (w 0x1a623c89ae80cf 0x20dc3098bbd0d71 0x2361128ba080db 0x16f204dc59d11b9)))) (q (q (q (w 0x2f43e240a18b62 0x32e05e82a2816b 0x40c09c80ab07c9 0x279c5b283f0819f) (w 0xfbc079825e81d3 0x85c12d852481db 0xd341d78336823b 0x14c41de41258baa)) (q (w 0x131c3734127879a 0x65e14188ae82a7 0x16a20cec2090c45 0xa042d441a58506) (w 0x6f65478450835f 0x6fe1f983f51091 0xd020e1c13b0d31 0x140422841c586ca))) (q (q (w 0x7b6168845083c3 0x51210bc81d08a1 0x45c0a2421b8dca 0x223c03342258286) (w 0x16ec1ce4231852e 0x7040784237828a 0x1c72078c063090e 0x7d43824245886e)) (q (w 0x1caa123c7590e92 0x534311424f864a 0x54432442618c4e 0x27ca0aec26102ba) (w 0x52130c4390b42 0x142d7426789a6 0xd02146c30f0112 0xa343a742958fca)))))) (q (q (q (q (q (w 0xa8642f8450851b 0x106a151c80f0c49 0x10e44f742cb817a 0xb5e05e839885a3) (w 0x8aa170c4af0d55 0x1464228422b89d6 0xbbe27e845085db 0x1142180c4fb08a1)) (q (w 0x10e4228430389fe 0xc6e275843e860b 0xa72192c4f308a1 0x2f4438429d817a) (w 0xcf62888450866f 0x15121abc51708a1 0x2f42a34359817a 0xd8605e854286bf))) (q (q (w 0x11421bfc38b08a1 0x13ac1ca438b871e 0xe562758396871f 0x11421c8c39108a1) (w 0x2f42b7439789ee 0xebe05e841e8733 0x11421dec51308a1 0x2f414f42298452)) (q (w 0xf062758858853f 0x10f21e4c4eb10ad 0x249422843cd89d6 0xf9e05e8a1687af) (w 0x11421f8c9c908a1 0x29c422843fb8886 0x107e2758a528837 0x1142210ca2508a1)))) (q (q (q (w 0x283422844378fa2 0xbce05e82f28873 0x114221ec96f08a1 0x13ac3e9443f94f6) (w 0x11164be84508887 0x183222bc9e908a1 0xaec2284465817a 0x11e637884508577)) (q (w 0x205223dc99d08a1 0x2f4287447d817a 0x12064f6845088ff 0x231a24bca2b08a1) (w 0x27cc2284499817a 0x12be27585248937 0x114225dcb2b08a1 0x2edc22844d992ee))) (q (q (w 0x13a6428845089bf 0x1142279cbcf08a1 0x27bc22842bf857e 0x13de5d0845089eb) (w 0x142a234c46908a1 0x2f41d544f9817a 0xf8e05e83e28757 0x319227dcac508a1)) (q (w 0x13ac50144fd817a 0x1406275889a89ff 0x1142285c0bd1205 0x13ac619450f9816) (w 0x144e2758c408a23 0x112a28bc4eb16b9 0x24f4228444b817a 0x14962758bf88a33))))) (q (q (q (q (w 0x1f621e7c3cf08a1 0x13ac2ed452989d6 0x150e3f884508a77 0x17fa2a2c4eb160d) (w 0x13ac54b454789d6 0x6ae05e81aa8a93 0x11422b7cbdd08a1 0x26b422845798fee)) (q (w 0x161e05e8c048aff 0x17f22caca9b08a1 0x2f44104597817a 0x167e05e87a88b3b) (w 0x11422d0c88f08a1 0x13ac23545af8faa 0x16c62758c0088d7 0x11422ddc61b08a1))) (q (q (w 0x7c422843a98752 0x16f651a845083e3 0x11421b7c36f08a1 0x217422845db8dae) (w 0xee275803a8bbb 0x11422fec8c908a1 0x2f54228415f82be 0x4ce05e81328bff)) (q (w 0x1142046c08d08a1 0x196c22844d589aa 0x476275811c8c0b 0xdc205ec0bd02d5) (w 0x238c228416b89d6 0x13ae473845086e3 0x1142306cb7d08a1 0x8c4228460f950e)))) (q (q (q (w 0x98613084508463 0x1c4a168c2d108a1 0x27c439444518fde 0x185639086950e02) (w 0x5b230dc52d02d9 0x2cc40b6462383be 0x1c1426587108c6b 0x15ec25885228c93)) (q (w 0xf1c3bc45238afa 0x314097465b8eda 0x168421d84f4818b 0x2c408a812c8d53) (w 0x45629a816c8163 0xe62096c89f02d9 0xd542d34399893e 0x1b5e4788a768d77))) (q (q (w 0x16aa371c2030195 0x1bc05146f184f6 0x7ac35340a38426 0x1c7e16b80148e0f) (w 0xd34185839f1525 0xfc436b82b68617 0xe7e1828383094a 0x178a26cc4a509b1)) (q (w 0xe1416246d7868e 0x1cb636b89f8858b 0x1cc2157c2af0971 0x523aec28b1202) (w 0x20c40b6475f83d6 0x1d9e23386c88ec7 0x1d8a3c8c8070112 0x5400386a309a2))))))) (q (q (q (q (q (q (w 0x316440180268f53 0x1a54313820902da 0x9c1f783948f5f 0x104c03a87af0a12) (w 0xa405c860100c2 0x18600387a9002a 0x180418480250ac5 0x158e3e480148827)) (q (w 0xeea300c6a3000e 0x3742098025109a 0x1a6c1c080cd15be 0x213447644138172) (w 0xe844e6869b0d56 0x2e41c080cd0726 0xd9438347af8d3e 0xae400380150dde))) (q (q (w 0x1a6c2098309077e 0x182377c0cd0702 0xefc15c834505be 0x33437787af061e) (w 0xc2434d80b90702 0x113431340618826 0xa0434f815b002a 0x1a543d788970cd2)) (q (w 0x56e20983090d26 0xdfc0ad80890b35 0x104c18487a90f5e 0x27aa0adc06118b2) (w 0x56c4e682df877a 0x104c0308c59109a 0x1c3c29981ea80c3 0xd9c207415b8e26)))) (q (q (q (w 0x5409e83bb0942 0x9405f87f9008a 0x2e41c080cd01ba 0x120c4e1430980c2) (w 0xda41b186c30742 0xd0c1dd83670fca 0x4f409980750022 0x614027838109a2)) (q (w 0x61c2f081710bea 0x5430185370312 0x33418480db0482 0x103a0b8c0610172) (w 0x1141dd8a950642 0x6040128381002a 0xdfc15b424188c2 0x2fc1da831b05ee))) (q (q (w 0xa6014846111ae 0x9043ad87c71095 0x60401280db0052 0x2e4066817108c2) (w 0x572014c02f00c2 0x2fe0b0814316aa 0xf436485930021 0x5540a880bf01b6)) (q (w 0x18405c804f0052 0x109c3c883448053 0xf60a08005061e 0x201c03589210251) (w 0x340a080050f22 0x16c032812882e3 0x504213817080b7 0xf601e83930746))))) (q (q (q (q (w 0xcc402d81651529 0x2b7c01e80cd002a 0xa41c983a300c2 0x2b7454a40658172) (w 0x2eec1a24171802a 0x33403281708483 0x2e40308029007a 0xf4066824080cb)) (q (w 0x19418780b900c2 0x3409c40298052 0xc3c1f780f3021a 0x19629a83be807b) (w 0xf603080cd0079 0xcc40b8c16516d5 0x1c2a120c13901e6 0x87c30a827502aa))) (q (q (w 0x3cc229801509ee 0x16042a8847904f6 0x15c0b8826509d2 0x50401186fd00b6) (w 0xe8c00385310482 0xb4c15a80450742 0x6541ca83930566 0x1141c082b9077e)) (q (w 0x5c650983be80b7 0x1b9c38080770809 0xe04223817102a2 0x2a5400a4171808a) (w 0xe4c1d089cd02e2 0x184066803d00b6 0x2e401880dd0572 0xe542b7403d8052)))) (q (q (q (w 0xf40c48187030a 0x16e05c80290062 0x6140b8cb0f077d 0x9060c481871046) (w 0x1b42de8b13071d 0xb4e0c48187030a 0x26e44cd81f30979 0x4416989a506d2)) (q (w 0x1ad460e8015172e 0x1b240aa824104ca 0x60402782b90702 0x27341d089ea8023) (w 0xf4017805b0022 0x184014803101ba 0x6240b880cd0172 0xf40c28823030e))) (q (q (w 0x33401482b90062 0x1eca008c0b90702 0x13b4391402998f6 0x1d741458700805f) (w 0xf63e5872e8063 0x1cba02dc82f02d9 0x5b2030c651024e 0x141401440b98076)) (q (w 0xe22014c36106be 0xefc1cd80af1476 0x12c04282bd0d9e 0x26c2042c13d0272) (w 0x2be00a850909a2 0x7c05380a1002d 0x4f409d809302e6 0x83448f80e303fe)))))) (q (q (q (q (q (w 0x24e4598702802f 0xa9c00a85090fd1 0x1c0c24487610556 0x37625186e88143) (w 0x38615482a701c1 0x38e15382a50945 0xa9420841278e66 0x159c07041718552)) (q (w 0x61638180e18d2e 0x1cfc15582a712a5 0x6260f5873e830f 0x7ce15582a50f7d) (w 0x5b2106c7b70e71 0xc145f242418ace 0xd5c49b874485a7 0x17840d187d7056e))) (q (q (w 0x168c381821f01e6 0x14644ee81e107da 0xc2618283cf0e36 0x1f5c15b83071141) (w 0xc141e785e10346 0xc14184837f150a 0xc86050873c8613 0x7cc39d43098612)) (q (w 0xcc603d85c083e7 0x7cc3a186e90e36 0x14dc39a41f38612 0xd7e184873b03e6) (w 0x1ba409383651225 0xc241af873f0d2e 0xc841af873f151a 0xf3c40c817c8613)))) (q (q (q (w 0x5f6182830d08d2 0x18c42cd83d117a1 0x82c049807500ee 0x61c3a286970dd2) (w 0x1ccc012817d0e7a 0x1cec29887430e36 0x1cd439f81f30a6e 0xa9c184820c8127)) (q (w 0x24e39f8093054a 0x1ce439a853102e1 0x115c58541718612 0xc345f281d915e6) (w 0x1cf4399817d8bfa 0x24c34b80a101c6 0x24e0b887430dd2 0x24e04981850e6d))) (q (q (w 0x28615382a50671 0x1c6c14f82810e05 0x18c41b4818881c7 0x1a5c03a80770342) (w 0x5c44ab813a82e3 0x1ce438d869702aa 0x3860708737061a 0x24c07085350e69)) (q (w 0x4452b88f481c3 0x3843814171819a 0x192070c697024e 0x19604982a9054a) (w 0x38637480e10641 0x38400380dd0e65 0x37615382a50d2e 0x28605080870d2d))))) (q (q (q (q (w 0x2d433a8b550c61 0x38606e871b01c6 0x3943a189cd0ca5 0x140c1dc80e10a7e) (w 0xa9429a806509de 0x1c04982a90556 0x19639a80a10e66 0x1ba40328bff01b9)) (q (w 0x1ccc47980dc80cb 0x19426384d30e7e 0x68c0de40658dd2 0x2861c583a88127) (w 0x6f4182824d03c1 0xc14126843881bb 0x2c06e8393037a 0x78c2be849681bb))) (q (q (w 0x75c1148495031e 0x24c182817b1142 0x57a070c0dd037a 0x6e41828473141e) (w 0x38621b81bd01c2 0x38e21c822902f5 0x11a44f289eb0629 0x24c06e80e301c2)) (q (w 0x106a049c305037a 0x9245458553095a 0xadc3eb82a1033e 0x13dc1c9830513ca) (w 0xb9418a84450016 0x279423482b70592 0x153a06ec093060a 0x38606e83bd0902)))) (q (q (q (w 0xcc0bd83110935 0x12fc0c58ae1090e 0x23cc5334033860a 0x11a4150838b0066) (w 0x374159809313ca 0x2a2a072c0e1060a 0x37421c8a2f1302 0xcc07283050602)) (q (w 0x24c4f284690542 0x38418280dd0566 0x39619d842281c3 0x11a4070800b062a) (w 0x386182809313ca 0x108c19d894b0525 0x12b41ab857b0c9a 0x37421c80e111b6))) (q (q (w 0x24c18282a108d2 0x2d541ab852a81bb 0x1934171837d056e 0x30240f540e18846) (w 0xbcc2f3824f152a 0xd9c149800702ce 0xd5c211864d0af6 0x109c15b80450282)) (q (w 0x3740f380e10592 0x24c2558371094a 0x10e4485842281c3 0x24c18284ab01c2) (w 0x108c089837281c3 0xc1407083f1024f 0x49e182812681c3 0x49c15a80e512e5)))))))) (q (q (q (q (q (q (q (w 0x3960498305087e 0x11e447982610845 0x125407082b3056a 0x392093c0dd01ca) (w 0x75a0afc127138a 0x6d454584f70016 0xb9423c8aa5088a 0x24c18282b10fae)) (q (w 0x3940f3849501c2 0x24e0af812701ba 0x1fe03f81070275 0xde206ecad109c9) (w 0x38600a80070ac2 0x3961f786af021d 0x1944317814b0d29 0xc1424b410782ba))) (q (q (w 0x40c00e88ba821f 0x4e41df83c50096 0xe1429a8945027a 0x133c331404b80ca) (w 0x52e1448756824f 0x57638a89db1641 0x2cb20afc9db10c5 0x3cc26a87a117d2)) (q (w 0x5408584510e26 0x61e29a8764830b 0x14f40c4c1f90b55 0x3cc070818702da) (w 0x114434287130d4e 0x614085872b0dda 0xbc40724185802a 0x1d4c3f3887f1682)))) (q (q (q (w 0x31740b680070eca 0x1f0408586a70016 0x321c0b6418f802a 0x6160c2818e836b) (w 0xa0c13b8be90029 0x306c182833d0f5a 0xe4411483cf0606 0x61c39587130b16)) (q (w 0xa7c0d880ac831f 0x61c15d40ad8b56 0x61e62e818f1452 0x63e1c8818507d9) (w 0x4b20d8c5970029 0x29940c78c87030e 0x105c00a4185830a 0x6d445880148373))) (q (q (w 0x61e0c78185030e 0x63e44f80930f81 0x6d63dc80930c21 0x520ecc641056d) (w 0x18fc35381e784be 0x61c35386f503e7 0x83621381690282 0x4ea124c1f50029)) (q (w 0x1bb40f3424d8a72 0x61c10689830e56 0x34433081170c7e 0x1a9c4c181390d4e) (w 0x83439586ed030e 0xcf44e641e78eca 0xadc02180b2841b 0x10540f084391142))))) (q (q (q (q (w 0x94400584fb113e 0x94c0b680d90452 0x192c5048753178e 0x5412f863f030e) (w 0x1cac0f3878302aa 0x167a059cc1b0d4e 0x1eb43b2824f82aa 0x1dd4132871309d2)) (q (w 0x79c3c186a7030e 0x59412642618e56 0x1cac0aa801501d6 0x3640f387830d4e) (w 0x1bc058424d8186 0x61c00581f302ca 0x1e0c353872b02aa 0x984059827b03ce))) (q (q (w 0x2cc228824d0c52 0x29043b240b384c2 0x1a9c39580b30cc2 0x93603285b28167) (w 0x16da001c0650005 0x1942dc426180ca 0xa9e0328848854b 0x16b2154c0650bd9)) (q (w 0x1942e442ab80ca 0xb8e03284008567 0x2e32172c06517a5 0x1940d542f380ca) (w 0x72e03281ca8357 0x48a16ec06505b9 0x194099412380ca 0x6fe03281be8267)))) (q (q (q (w 0x212180c0650615 0x19400b408580ca 0x19626481e8802f 0xa20f2c1e50089) (w 0x132c09f402989fe 0x4962628124827f 0xc2600381150ec9 0x6340e0822b04a1)) (q (w 0xe9c5c581c18786 0x943e0889f0346 0x8ae3ba81850612 0x11440c4c1890275) (w 0x1a9c079810d0dda 0xc3c39583ef002a 0x1dd40c2822b0c26 0x18fc3f288fe830b))) (q (q (w 0x5407986a704be 0x31fc23e863a8457 0x1c3c3938681051a 0xa3600a810d065e) (w 0x16a413d857d0515 0x1c8c03b80168517 0x44c145862f0d2a 0xd04142859b068e)) (q (w 0xc3c0248537051a 0x8ac263805d008a 0x541bf810d001a 0x3411584c702da) (w 0x1c00a837f021a 0x5c4688340802f 0x5e1bf830f00ba 0x213450988cd1095)))))) (q (q (q (q (q (w 0x24b438040499832 0x4ca145c6950457 0x19ac340828d89a2 0xa32184c6250cfe) (w 0x18b4386870f0d66 0x1d8a146c3090a7a 0x34145828d015e 0x9ac0fe40af802a)) (q (w 0x18f2135c13b0b56 0x2bd2145c6a504be 0x2c2e5810d002e 0x201c3798144802f) (w 0x18e412f869e851b 0x191412f86ac8613 0x97c40786688617 0x54184830b0546))) (q (q (w 0x23fc0a281c5068e 0xfbc079810d00ba 0x1120a2c30f00aa 0x5c40c242a38a6a) (w 0x1704353816d113e 0x5c00383d30546 0x214a0b8c015028a 0x1c0439883c102a6)) (q (w 0x51400b81710e56 0x178a0a2c8970046 0x5bc18480ef0796 0x1540e28237008e) (w 0x11645f28a3709ba 0x8ec43b823f04a2 0x15dc2bd852b031a 0x4340798015000a)))) (q (q (q (w 0x110c1d0804508d6 0xfa40088353068a 0x1741878017028a 0x172c47f83470b96) (w 0x11e288816c802f 0xfa202ac37f0b75 0x2bac0b6405d8a92 0x545f28b24828b)) (q (w 0x5c5c28c5482df 0x5c635780170302 0x1cc20c2c2ab054d 0x636356878902aa) (w 0xf9a0e2c5b103d1 0x1fe40b64237868e 0x8fe12c85868477 0x5b2153c0590e31))) (q (q (w 0x21a4327430f9102 0x5b2190c7050d26 0x133c51343538a02 0x2dc4330435f913a) (w 0x245c0aa814d0f06 0xd8639586a70dda 0x5c21b1c90d0e51 0xde65c58373861a)) (q (w 0x4c603782910261 0x5b2148cb0b110d 0x133c5784389800e 0x1d2426287748717) (w 0xe56289816c871f 0x6fa1cdc28f0a45 0xc7c1d7435586aa 0x2d4218fc349066a))))) (q (q (q (q (w 0x17cc00a4349842a 0xee610581aa876b 0x1c821ddc015010e 0xaac0df43cb8ed2) (w 0xccc19a801d05b6 0x7603f810307b2 0x3a03fc0c9056d 0xeca064c0c30262)) (q (w 0x131c16541038952 0x7ae0f587828263 0xfa16dc4070efd 0x99c165403f8176) (w 0x1a4a1e8c9df0177 0x18f20a3c671028e 0xc0a1ecc02702a2 0x51c5d343e7877a))) (q (q (w 0x86a0a3c03b0ac2 0x2fe0a080bf175a 0x20f210dc4c70771 0x17dc17f44018832) (w 0x2efc5a6424d849a 0x101627f816c85ff 0x1dc2203c5830e41 0x10463628bfb010a)) (q (w 0x5b2209c53102d9 0x140c1ac4419813a 0x14c433c83810a32 0x21140b6435984b2) (w 0x11163f9816c8837 0xea2226c30502bd 0x167c02c43a986fe 0x89e113870888a3)))) (q (q (q (w 0x5444684d3048d 0xb142f281be848f 0xcdc2f185d105b2 0x11660d28782858b) (w 0xaaa230c4210969 0x9ec2d442f985f2 0x120613085d288f3 0x4ea241c7cf0ed9)) (q (w 0x121e1f18b030cde 0x1dfa24ac1870c25 0xa9223fc78108fe 0xf8c16e80d301aa) (w 0xeaa162c2c50096 0x1e9224bc773139e 0xbe224dc79d0992 0xeac0df80d301aa))) (q (q (w 0x1aac3d286dd070a 0xf1c63b865b007a 0x17ca17cc045078a 0x5cc10043c584c2) (w 0x160c022417382ea 0x1286375877282eb 0x1de434483f90755 0x11429888450e2e)) (q (w 0x12f612986e28957 0x121225fc8c102d9 0x121634a818d0a4e 0x1326646899102d9) (w 0x8a406c810b0181 0x198c16d40c18722 0x13761d885e289ab 0x73c056c2050159))))))) (q (q (q (w 0x128400a4205835a 0xe7407d89c08943 0x1bf40d9871689db 0x2c2a27dc52d0ef2) (w 0x5b2291c1a711ca 0x128a27dc5b109f6 0x2954238850d0572 0x1c4417a85db034e)) (q (w 0x113400a84ed0212 0x21c09d84fb065e 0x42442542f5802a 0x13b600a80870276) (w 0x11202dc2f500b6 0xfc37e82f58826 0x22dc270405b80b6 0x138605681fc8827))) (q (w 0x1134222452b839e 0x13ec02d875b065e 0x166417183b4888b 0x6b4141841d0812) (w 0x1de4222882f0ef6 0x1db441587090e42 0x16e02d86c50ede 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312467073967462432332836463960078),(1,1805962143481282566),(3,1695867),(4,123159194951713),(6,1277985),(7,98967590600851),(8,14161666199),(10,46),(11,14698537099),(13,18278953995427402691493735433433858082),(14,1226677114984728586487083120407210679096041499),(17,13892812833),(18,16711803015),(19,127001244287006),(20,76171477229655042646933560),(21,6678442016945168629896),(22,8080583696286537531414),(23,9150593914710593634336),(24,16912711741),(25,2810231495004491473314439260366349970583994482),(27,1008923428546789520),(29,10537099379),(30,1117012562409168918),(31,123159933050913),(32,126452830773345),(34,86),(35,1117019159613300846),(36,9150287701274630938656),(37,19109721485375612037220243545558081558),(39,113809252499520),(42,9187519000632098349170),(43,8043627180838777684114),(44,4612221996816663003168),(45,614091105789585085982235549727),(46,76171514199764863850987635),(47,936862535705043083),(48,9150269655536751869974),(49,136355549880457),(50,67077927690343),(51,9187564043223227007144),(52,136905372598441),(54,623994320736079376242646048800),(57,61661563205473305934012554),(60,1622788381256230504685617648197649),(61,2039931),(63,918844285683703957),(66,19608425387565177549578421801301827606),(70,1017933374701060210),(72,15704932475),(73,1058472921126355058),(76,53199119357155448965939336),(77,563003285842821152),(78,14630740032),(79,72845455256526777952116878),(80,1121520566324584562),(81,72845455256526777952116872),(86,20273039378022438467731208524186075168),(87,8486204914621288955918),(88,8043627180838777618570),(89,1080944732324888602),(90,292764765259038737),(91,98416425255046),(92,86319582568558),(93,64878904205371),(94,2474753587291223978450729214271520),(95,123708950192161),(96,986374640325779570),(98,6936791009569344217228),(99,6789217058629136621718),(100,626452067739111748440538898577),(101,35737886392352),(103,4501415422235299274771),(110,1085497266796888209),(112,554005978232905754),(113,8338887679855830286450),(114,120410080510090),(115,55616380669045303061651592),(116,542281209871170356056636514318),(118,8080583657250183438353),(120,74962256302711064495333524),(125,119857236664347),(126,136904701452441),(127,927827290380279867),(129,8892389103251701997713),(131,10201727009),(135,76171477279255116050219122),(136,1116976274834145337),(137,123709286916303),(138,67077927714903),(139,15100747921),(140,4058720588815631900689),(142,76473708761182572010143859),(143,123709018054809),(144,62870636581025026764054663),(145,2494983993135695768517623094181919),(146,34155733464320174276665358),(147,67077122220111),(149,8043428983966091583535),(150,131957099806838),(152,531487985532100655),(153,272377034186562443665748516881),(156,17594266632214),(157,17594266632206),(158,17594266599438),(159,32342123373969347006685210),(161,10470228001),(162,128650780196894),(163,8255332385),(164,1085496716705276043),(165,74961001311562375147143200),(167,974951),(169,7584211008),(171,139104932995150),(172,85771571175457),(173,8855473050372807278639),(174,76473450479729098771234894),(175,9335137998015014060238),(176,15033630753),(177,569518309140589345071086034976),(181,119854687215717),(182,8188248174),(183,1035952173807689839),(184,1058466322848497798),(185,60476293931022),(186,7718420571),(188,549504033443430435),(189,91819019944070),(190,9187564045424867795058),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,247613398103517339262421909510),(195,131956093378672),(196,33550089841277360153026586),(198,138553498501153),(199,1080987620257710191),(200,1058460275534078091),(202,123708950913169),(203,37783433350432045056516122),(204,836883134074858718549053702214),(205,1324114368224616454),(206,5608458752491461664792),(208,1058466322915647630),(210,563012080190840864),(211,139104395567261),(213,2231312664056356490545854004060174),(214,562985691509030944),(215,508942495980453917),(216,8389574763),(217,409871000759697439),(218,8855450585157335924847),(219,113257952993358),(220,43432857034774),(222,1058472919313989746),(223,14315123814493904920648),(224,614090803631849576040752103539),(225,927784406339502094),(226,119854485848167),(229,2515296122368783587787465577086982),(232,1135033564565266464),(233,262473513392659557448776220682),(235,11544125578),(236,64080595418306683960721553),(238,139104932995279),(239,128658297176175),(240,124258908258418),(242,9298194960918663094304),(243,131956496031856),(244,67077927714919),(245,8855446028775244693551),(246,1053962723623813234),(247,1053925882802479130),(248,139104932438130),(249,1080943082922573850),(250,37782289463144991374442527),(251,8892393620597304860721),(253,9297807599668830658575),(258,20771662170393627430296682595959037984),(262,139104932274290),(267,1139547609016713330),(268,72543813867726802449195041),(269,279804674422274725315143262222),(270,355820107844632593),(272,123708950945937),(273,1378164161628233746),(274,15100772385),(275,65890700357031791423864854),(276,12013690994),(277,702596728389623822),(278,815239504021627016),(280,9187564043225106022514),(281,128653330440220),(282,1085494515131949201),(283,941305654340608032),(284,136905574113449),(285,136354877882478),(286,8080619708037434957849),(287,544971292194054161),(288,64878568759355),(289,136904768463029),(290,927827290380050463),(291,9298140911125527789599),(292,4612095881731566207007),(294,262470491963684835303855570950),(295,37782510941182860571664415),(301,1139543210836074669),(303,211686776753045521),(304,1823976541990764550),(307,909391),(308,62871780481794833929068586),(309,272366455864284397522408169486),(313,113259898847265),(316,806211407468380186),(322,1067469673812541582),(323,4612231017210325721117),(324,544988887064903712),(325,8633724803119682158618),(326,9663946783),(328,1058456975187476648),(330,954876934013198478),(331,1121528813870252205),(334,35738154893360),(335,35738154893344),(336,1062978720179241074),(337,974963),(338,1841990940500246534),(339,9297694991538889113632),(340,1837523629186318408),(341,1751918947952836614),(342,1121523315976560841),(343,76171514199764864320782451),(345,15089702383366206349318),(349,120407060537458),(351,139103388999794),(352,1067467474789310662),(353,131957100691567),(354,91302018131244536030228861472214830333925914247905290),(355,12027736550504451858438),(357,64878904459323),(358,1044962122311278798),(360,1121525515335147634),(361,1058472920723611762),(362,981870487184056384),(363,67078128787503),(365,126458870415393),(366,15052993577442018517068),(367,1121531012490846322),(368,1116976276981882910),(369,14942425704640249831496),(370,14942074387581001416719),(371,69520577260728968090386566),(373,8486150853280932290575),(374,139104664068210),(375,134155586650226),(377,14351832620417824284678),(378,8188272750),(379,127007620407462),(380,5030617005351889019911881496404000),(381,62871780089971773629202519),(382,1103511116020621519),(383,75264524642054431891218464),(384,160632719458595809547941885957516760309794),(385,134154512908402),(386,129208120270962),(388,8264789916147932987418),(389,9297807599668830666778),(391,1035941172181123102),(395,626471413245783517729771438218),(397,15705333875),(399,4058720588815833235470),(400,7600743153344813940783),(401,9298244509318241714379),(402,134705409843314),(403,72543813867726804529717295),(404,16711073902),(405,1121528813870227632),(406,9298244509318241714317),(408,1121461185985126447),(409,495439944778072134),(410,495439944778072078),(411,53332488683552),(412,495439394686681102),(414,139104933027954),(420,1085494517749325969),(425,126452025417838),(426,117269973917192983598030929),(427,139104664330354),(428,39050757917370171178918167774606123033),(431,1035941174462767131),(432,16107044897),(433,128647155802155),(437,76473708761182573151494313),(438,9335174030111239102689),(439,76473450479738444485828722),(440,16980582514),(441,129207314800774),(442,1116976274834137118),(444,129207314809039),(447,120410819158130),(449,1085496717980950733),(451,132506252378321),(452,13892501614),(453,463918595677175822),(455,1080983771161682010),(456,120410684416114),(458,8486430082507559780430),(459,134704335839346),(460,1067421839351775292),(461,1139543210299138205),(462,15033663521),(463,9335137998015349612658),(466,136905305669750),(467,127558852665479),(468,1121520566727778418),(469,29319845736439718850330655),(470,8892393622246639878282),(471,53332488618016),(473,1085497266461343889),(475,294662978020053707956804640782),(476,2292184662246825320349705143836686),(477,279807698028239979278388953119),(478,136905641074802),(479,531472590289027094),(480,7986896960),(481,1117024664621293736),(482,2028401908288117789427740214116358),(484,136347428741184),(485,119851062648859),(486,15436898419),(487,124259511984242),(488,1008871195435196449),(490,123159127375905),(491,120410818691186),(492,70730683491798886151364641),(495,16712007833),(496,1085466478256726161),(497,4501442453181932240922),(498,549489187821797402),(499,1121513419297931378),(504,139104060350578),(509,1139542662825287794),(512,128649974784033),(514,136347630067822),(515,981847948068053056),(517,436866758121570326),(518,5050916748228279694518374927654944),(519,136354475475033),(520,4665493985154719288114523450630166),(521,72846488539879788528353294),(522,1058470171139219594),(523,355810211233259542),(524,119854687174720),(525,1117015861078376544),(526,2535603294399629561840217857720351),(527,1139547061006008435),(528,1121528813870293106),(534,132506251952273),(537,194620672491619),(538,9335174029561348849864),(539,1058473471284658290),(540,124259109585010),(541,15705358563),(542,1121528814138876018),(543,1062978720179503218),(544,4612217499814776758319),(545,120410751975539),(547,119856431841313),(549,4501514517373174276113),(550,76473450479741743960539250),(551,1139543212648112304),(552,37783322624945902055587871),(554,128652525133840),(555,16711590002),(556,72543813881225506703499296),(558,1085494517682217105),(559,927773411223265306),(560,9187564043222757023858),(562,63229301415995),(563,657601420891791393),(564,1058472919582457970),(565,120410416455795),(572,103911432658976),(573,986400482003206258),(574,292766414593564689),(575,1053968771675218016),(576,1328580582980009990),(577,1008926169741123611),(578,623989487689019459506031304734),(579,11145232421792892571975234841137797478884422336518),(582,8744306190573187645482),(583,37783101309053013278023727),(586,1080984316354281584),(587,5111746641948974820441273131073567),(588,63229301448791),(589,1117021365884354671),(590,925807),(592,1053962167760371802),(593,355825057190502431),(597,74961665939322519370858527),(599,9335169526508390031475),(602,1121528812594897041),(603,508950193299922958),(604,9187564043226314293448),(605,1139547610493157490),(606,101716704370720),(607,1080990362594361408),(612,1053965471932399712),(618,8486511147300516716577),(620,1139547611097555058),(621,986391683024445580),(622,4390761986540853002263),(623,139104932561010),(624,166076738787670569278114954131277940523022),(625,8892393620597305114769),(628,139104932528242),(629,1139547610090274930),(630,9150121038948675616799),(632,128658296397888),(633,1139539913844629618),(634,136904365744242),(635,1017933374499733618),(636,63229099958319),(638,292766964282286097),(639,16643973235),(640,15436013683),(644,909419),(645,9150666050922128818232),(646,127558852591785),(647,1058472919582482546),(648,136354877857907),(649,1035941171979771982),(650,67078129066049),(651,1117005965272440910),(652,1099007517198532722),(653,927825092632322126),(654,1080977166776803392),(655,131956831371382),(657,9335137998564836573341),(658,16912441459),(659,1135030266030170142),(660,9335169526511544582259),(661,166076738787687911016950343034065935138830),(663,67078330392679),(669,1139547061341495411),(670,265729972281516046),(672,981897972759781408),(673,74962293205176722878677106),(674,8255332382),(675,8670956116770867437683),(676,9298280541963484291187),(677,909415),(678,1013424829015523344),(684,9298240006262598221958),(686,78617229123610),(687,128650780196928),(689,8188248167),(693,8120967257),(694,15705358447),(695,981883686357368946),(696,66192747389536203641937962),(697,1085496717980852429),(698,8486150857679515910191),(700,9335174021863693779058),(703,9335174030109628235890),(705,63229301317719),(706,15704481856),(708,6973418757844581605402),(711,8671010166567827783815),(714,1058473471284396146),(716,563016478237302816),(717,8523382166934332252302),(718,544988887400505376),(719,37782510941182860168790047),(720,1121528813870030962),(722,549505682912428097),(723,508960090113048608),(724,62126769537056),(725,35738154827808),(727,1139539363686375538),(728,14630740083),(730,1013370394600095758),(736,549504033309073455),(737,508960090381475872),(738,138552290533454),(739,1085491219280551951),(742,3186983),(743,1080990369439408224),(746,508960090113040416),(747,34458075442046894512341010),(749,139100368904306),(750,9335174021861143281778),(751,851249056633938012),(753,53332220182560),(755,129208119345182),(756,117269494144196338226946082),(757,1117019160418459712),(759,7859263322892843270280),(761,122105197422654854925770786),(764,1360489751955675714276866335415876081542053894),(765,3187027),(767,139102516641906),(768,126457729695774),(769,1035908187906162790),(770,1058466318552809536),(771,1058460275534569670),(773,67078129066063),(774,1058466323251191922),(775,8671010159418250674290),(776,131957100494959),(777,1080944184179867760),(779,1135020364049801231),(780,563016481593065532),(781,67078330409070),(782,1116972981198831736),(783,1053922586415644778),(784,562985691509096496),(785,1053968770467315830),(789,4611978784841914384401),(794,128650780237934),(804,128656685785146),(811,126457662529583),(817,67077592113239),(818,119857237147681),(822,508942495175229478),(835,508932599234945041),(839,391845605254864921),(840,129200737411102),(852,1121528814071357554),(856,463919145969926223),(858,80273610948666),(860,80273610948672),(861,508960090112991264),(863,927821796849270862),(864,623965305298594712272333176848),(867,481918149437284378),(868,1008886590141939808),(869,563003285842886688),(871,463919145969901590),(873,9150666047621178015776),(875,114905475383328),(876,62265287912200165308760095),(877,127008761307271),(879,1121528812259319953),(882,123708950970513),(885,67078129016879),(888,103908211294240),(890,1080983764852793371),(891,1040448076048335047),(892,486447590205251631),(893,66196436751864495025553487),(894,136354475212833),(895,1139544856949137563),(906,1139543212648169641),(911,8188248143),(918,75264524664630706292064288),(928,15704481893),(931,136353267245134),(938,123709286490257),(941,136354072551514),(943,8188248177),(945,126452025376798),(947,1008886590141939745),(949,9335169526511208628397),(955,61357597580962142333263914),(962,304567404733485990960005644319),(968,8265073670418691309601),(973,3947959048583220944910),(977,9335137998014544224463),(980,15436734494),(988,131956832059503),(989,113813010628689),(992,16108011631),(995,409860003831472150),(998,304557128347483404903075020831),(1003,127008761258150),(1006,85221747982367),(1007,941363929933275206),(1008,129207314825423),(1010,116562259992721),(1014,98967590625448),(1017,15705260155),(1018,76473708761179823164465352),(1020,16644882551),(1021,409860003831472142),(1022,3579078213603831308302),(1023,8265082710607321956496),(1024,4058765613815044628494),(1026,7600761203478927884320),(1027,15033565217),(1028,1139543210903052318),(1029,579423642732894320425240485914),(1030,1013423728900579470),(1032,9150125510109488717838),(1037,1139543212648366288),(1039,132506252337312),(1042,8486204919019133919264),(1043,8188248171),(1044,139104396075069),(1045,123159932780577),(1046,138553498493024),(1047,16913219707),(1049,3210089279036695240729),(1052,120410416455834),(1053,1013426478417297472),(1054,128657893703713),(1056,8855364976076042657834),(1057,138555109113975),(1058,136354475204704),(1059,1139539912234213546),(1061,16643973178),(1062,16643973150),(1063,131955220668446),(1066,120410281820299),(1069,68727396507755),(1074,119860592492571),(1078,626470506219332373586554446000),(1079,9335169524304802873450),(1081,76170591209447962200899616),(1082,8892339564757392293904),(1083,16980582581),(1084,4169401060405050613791),(1085,1080943079768596510),(1086,1008919572671488015),(1087,1080977167783157775),(1088,126457662529566),(1089,16912441374),(1091,1058470170803470504),(1092,562999986703556637),(1093,113257147269167),(1097,72846488431801645016768544),(1100,8892312527214696603738),(1103,16108044399),(1104,129207784521866),(1105,1053965465556877359),(1106,128657893744736),(1108,114363101437967),(1109,1040445877024571527),(1110,67078129066091),(1111,4501487472134567878682),(1112,131955220668463),(1113,481917598943272974),(1116,4058765613814977445902),(1119,76472158959926164293804079),(1125,508942495175229454),(1127,136355146301483),(1128,132505379938511),(1129,126457662529600),(1130,75264524651112766155096154),(1132,129207784038539),(1135,4612230989720387518496),(1136,139104597450987),(1138,16980476085),(1141,1085481323139809415),(1145,16175079631),(1147,1117019159613259840),(1148,131951059542065),(1149,131951059410991),(1151,114363102093451),(1154,9150670557827942711496),(1155,136354877857856),(1156,103915929870492),(1160,8855419053355559501905),(1162,436884901942657053),(1163,131951059927073),(1164,1179681),(1166,941318849084186656),(1169,129207314784410),(1171,139104396075196),(1172,8301755465740365455374),(1173,127008760782983),(1176,37783433386478436409335834),(1178,391830761847865369),(1180,1135026959375114270),(1181,563014831990120539),(1185,1053962723422486732),(1186,517963990832963606),(1187,4169459592354651783182),(1188,128650779820079),(1192,1139543212648317117),(1194,1121528813870252208),(1198,1121531012893655225),(1199,563003285842771994),(1202,76171514199766512648708300),(1206,1139539913509396685),(1208,1085466478122246202),(1212,436896994691334169),(1213,9298194954321861992519),(1216,132506655146153),(1218,113259361976353),(1223,36876185394244378199040026),(1225,761196308224721041),(1228,549504033108009025),(1231,4612194960923368488992),(1234,1121528813870399654),(1241,136905574195431),(1243,15436726383),(1244,128108541304966),(1246,391830761847857166),(1248,43432857034778),(1253,1058472370161983627),(1256,127008761127081),(1257,136904701657257),(1258,1121528814205796553),(1259,544988885588344857),(1261,139104396075189),(1263,15032860705),(1266,129207784546474),(1267,85214298890254),(1269,15101231311),(1275,355820106770759697),(1276,1121528814205984976),(1278,3357573159633824243729),(1279,113259361722383),(1284,355810211233259546),(1289,136349106495504),(1290,129207314366603),(1294,4501442453732627988506),(1297,508942495779250208),(1299,113260167282715),(1300,131951865233435),(1302,8634058125577939419334),(1304,16175079636),(1305,10470252679),(1307,1139544862251368652),(1308,127004801384586),(1310,1117021364273741935),(1313,113253993013263),(1315,9335137995814782738576),(1318,8043483010116975058958),(1322,98967590600762),(1326,9039454100151123853394),(1327,98967590600734),(1328,98967590600768),(1330,129207314800794),(1333,563014832191529019),(1334,950316152130297935),(1338,941318849084194848),(1343,4612231007314721300512),(1346,129207784661131),(1348,8634058090386788048928),(1356,7489927596308643373082),(1359,136905372786914),(1361,1121528814004502732),(1364,1139543212648366256),(1368,4501275802401184669725),(1370,139103993151661),(1373,139104932921525),(1374,139103992914077),(1376,16711999657),(1381,138554572234864),(1382,515045623493308057539496787994),(1384,132505379938449),(1386,1139547611030405333),(1387,130306826453197),(1389,129207314391179),(1392,9150666051479267508390),(1393,1085466478122246174),(1397,15704481822),(1399,7859033637662647066764),(1401,16712081577),(1403,1139547606466494494),(1404,1139547611097038878),(1407,3947895998188370518033),(1408,129758144512172),(1409,4501523517975896342554),(1413,124806650757288),(1414,98967590600871),(1415,1116991675178483831),(1416,4464630029828476837910),(1418,8855491110952751194142),(1419,1040455772562333830),(1420,1035941169831927838),(1421,136904432885932),(1422,1053941280395296874),(1423,9334867740801054752921),(1424,927840490828922958),(1425,1139547608614240440),(1426,128658296397871),(1432,15704481907),(1433,1008905284121591904),(1435,10201022487),(1437,1035926881885814886),(1439,1085495067438088337),(1446,136905372786872),(1448,1085494517749383337),(1449,128656685785135),(1450,15100780689),(1451,4612194984015730008111),(1453,463918595744325646),(1455,508942496047685664),(1457,1053967118582825098),(1464,123705595469969),(1465,1058466322915647503),(1466,136354877857822),(1468,7859141725703172726934),(1471,1040445877024596103),(1474,129207314800787),(1476,1080962878159519856),(1481,562985691509096480),(1482,5111783787106199810167835981381839),(1486,7416419864085382987921),(1487,136905372786841),(1491,8255332416),(1493,1053941280395296891),(1494,15100780697),(1496,508942495779258400),(1502,4612194960923368480800),(1504,1040445323107950673),(1505,128656685883470),(1506,136355146326136),(1507,436884902009831455),(1515,1139543212648169648),(1516,132506251927697),(1519,16913350779),(1522,129207784661199),(1523,8634004010903483572238),(1524,1080992560945946667),(1525,113253590360079),(1527,1053968764628787306),(1530,14630739998),(1535,1843233),(1540,9150269673130078494743),(1544,1134990677303369817),(1546,138553901154423),(1549,136355548946544),(1554,131957099815024),(1556,5301854223),(1557,1135026961186545691),(1558,136354877857850),(1566,1117024656970113136),(1567,1080990362393010288),(1570,119860592861262),(1579,7859263336086982803592),(1580,7986896926),(1582,131956831346800),(1583,83569393999930),(1593,119856432111632),(1595,136354474958906),(1596,4464634545523806445655),(1598,128658296397882),(1603,131949650665584),(1606,128657893843040),(1607,4464621008332886638617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c41dac61b0e2d 0x10b414644098366 0x16c204842d8282 0x1fcc276816c8813) (w 0x10b402d84090126 0x16c430d440980b6 0x5345d68658888b 0x18da276c7210cca)) (q (w 0x73c526821d16aa 0x1c843848015010e 0x1114049877309da 0x16e204805b0ef2) (w 0x19ca0f1c1e30161 0xa1e1438651175a 0x16a204c4ed1055 0xb14022405b84ce))) (q (q (w 0xb1443a8340888b 0xe14581817905e2 0x1f403b804502d6 0x16c422487fb00ea) (w 0x16c4202416b8212 0xb1663b86ca82f3 0x70c0fc88290b55 0x21940bc80150e3a)) (q (w 0x2d4c00a41c380b6 0x70e0bc81c309db 0x16c427dca5d11c1 0x14a40228385085e) (w 0x1c4229cc1790b22 0x1f42fc453f8a12 0x34c06a83f50ff6 0x1b441e38945143a)))) (q (q (q (w 0x5445285090f4a 0x14fc0848045070a 0x5e42d8805b0a72 0x114c04b880c8a73) (w 0x14a440d8bd7023a 0x654544409786ca 0x11408489350cbe 0x25c00a85090e22)) (q (w 0x5e40e18539084e 0xb16162870a8387 0x2eb43278b371621 0xe144448671058a) (w 0x70c38c8717008a 0x1cbc12487b2858b 0xda40fd813a8a73 0x29fc03a8acd002a))) (q (q (w 0x7ee1c281090ff6 0x199c0ca830b0029 0xc2e08482490f12 0xc2c39182870e61) (w 0x16c4022893503f6 0x9243d341fb8212 0x7ec29c42878e52 0x5e40e18247058a)) (q (w 0x69c2ed8b0a8387 0xb1617285d883f7 0x311400a87470dd5 0x16c0e1844d0ea2) (w 0x1136238850c8617 0x14360d385db14a9 0x14e6003884b02d9 0xc142a8c951124d))))) (q (q (q (q (w 0x14e426687110b03 0x14e618581c3002a 0xeac3c0898f0cf9 0x15ba2c3c1090ace) (w 0x291c27288e50426 0x13962268a2d0962 0x202a2c9c6eb0d05 0x161c2c983f90502)) (q (w 0x5425581090ace 0x65460443f9808a 0x11400a87c70092 0x2a240ca81ee8093) (w 0xfe40248241099a 0x14e42c080150212 0x17fa024c1c30616 0x291c10182b70de2))) (q (q (w 0x69c2b7845d16a2 0x139416480490736 0x1260e1830b0b02 0x15ec13d88af0515) (w 0x1241b488d106ae 0x14e400a81090ace 0x1260e1830b0b02 0x1cbc39485310dd5)) (q (w 0x5402285810092 0x12629c85670386 0x1c1438e82490eb1 0xa420f7c04900b6) (w 0x2c188808d0a1e 0x11bc21b408d860a 0x8a421c82b70592 0x1b6c2b9808d0a86)))) (q (q (q (w 0x6c2120c3051302 0x90438c87111096 0x6c60e1804903de 0xa2e12488430dd5) (w 0x1f1c0ca80d10ca1 0x1cc4317859f0e46 0xa1c3fd828b00ee 0x20bc0d88045002a)) (q (w 0x70c02481ef0482 0x4744ed88988093 0x1de43b6891d17ae 0x25e04b84268363) (w 0x13e43b941c38362 0x1d2402280150386 0x12820e1c05b0092 0x1c0e185810eb6))) (q (q (w 0x70e02d80490e92 0x1c44985050731 0xe6444941ef8506 0x1de2145c5050506) (w 0x1db448e870903de 0xa2a0f7c0450ef2 0x1de40f7830b86ca 0x7be3bd8709000e)) (q (w 0x9043b982050029 0x70c3bd828303de 0x16c3a4876f000e 0x12602487210e12) (w 0x9cc1ea8bad0489 0x129429185288387 0xf9445488b283df 0x7bc41e88af0536)))))) (q (q (q (q (q (w 0x109c22e89df0906 0x5401183690282 0x16c4146805b0386 0x5540228409070a) (w 0x2eb432742058092 0x118c014424593be 0x3c254821309c6 0x364075825304ba)) (q (w 0x5040a487670186 0x58411a836916fe 0x22bc41e40298dfa 0x540c682830052) (w 0x81412281090856 0xda42048141029a 0x16c0e18023051a 0x2c2014c5b10092))) (q (q (w 0x32413d802b012a 0x1e4404488af01b2 0x1c8c0f78401159a 0x504213845d02c2) (w 0x16c400a836916fe 0x3263808045070a 0x10a402289310e45 0xa41e580c90e62)) (q (w 0xda420481410b62 0x16c0e18023051a 0x69c59940298092 0x504213845d0bb6) (w 0x6340cb883c8193 0x324120842b002a 0x5540a682450212 0x8c1b484090282)))) (q (q (q (w 0x70c0038029051a 0x2982064c05b0092 0x3ae22e85db034e 0x1844af8bad0e45) (w 0xd0c1a082b905e2 0x13340008075026a 0x3ac12087310e52 0xa406483cb0e02)) (q (w 0x1142248023002a 0x70c14683690812 0x52000c05b0092 0x1c4c262834d017a) (w 0xa638287170e16 0x22c405e40498b62 0x1d4c28b875e80b7 0x16c00a40618366))) (q (q (w 0x1db4075c34d0193 0x16c43a487790eea 0x16c4000804900c2 0x18630587128093) (w 0x1820a4c38f02d9 0x438287170a5a 0x2d544ff40618b62 0x1fec2d480ff002a)) (q (w 0x403081b30ea6 0x186c3bc40498092 0x16c40008049071e 0x5403e84448093) (w 0x1c4c24e83b480c3 0x1fea0e1c5b10002 0x424197844900c2 0x7ce08481f280c3))))) (q (q (q (q (w 0x1e0c36a878f00c1 0x12740ba42058b62 0x12400082050483 0x5e2102c4ff0386) (w 0x41028775093a 0x227c0c8861282f3 0x5b40f9836716fe 0x16c41208c3d03ce)) (q (w 0x402481790386 0x18dc11f80148093 0x19ec5d68b550cb2 0x1dd43bc85a90502) (w 0x40e181790092 0x5e614480448093 0x1d41a08a990089 0xd820c8c1090ff6))) (q (q (w 0x160a0e1c0490002 0x1141ea882b098a 0x70a0f9c1c30092 0x2dc432c41c38482) (w 0x70c3328205888e 0x7ce0f98049029a 0x20ac0aa82410f05 0x160a11fc0490002)) (q (w 0x2dc43274241898e 0x65432c42458c5a 0x7cc11f81c3088e 0x1532024c049029a) (w 0x1b9c3fd819100ee 0x54c2c141918e02 0x43958721008a 0x6cc38940498092)))) (q (q (q (w 0x1d4c0008775032b 0x3ac38541c38002 0x3ae2c587050e2e 0x1120f9c1b30ead) (w 0x3ac0f9823f8a62 0x1db448880c881d7 0x3262c580eb0ef2 0x27042ea801d075d)) (q (w 0x1acc385834d098a 0x1d7a00ec1b30e1a 0x76064801d188a 0x524075c7850029) (w 0x32400e87490e12 0xee200ec1c30002 0x1acc00a80c997d6 0x40da81c30e1a))) (q (q (w 0x5260d98049003a 0x18cc0f9caff0029 0x1d442d480ff16aa 0x24c0e181490e0a) (w 0x1d220a4c049003a 0x524362876f0776 0x7400081b50386 0x1aec0df401d8092)) (q (w 0xeac069807d0556 0x6402280150762 0x1b743c3803d0ffa 0x460d884b0f26) (w 0x7cc321403d847e 0x16a4140868916aa 0x306c425823f0f4a 0x124000803d0126))))))) (q (q (q (q (q (q (w 0x315c330403d8eb6 0x25e428c8063019a 0x1141ab85950816 0xa44142819f13a2) (w 0xc4446c850f087e 0xc1427986db0c26 0x1e820a4c7830166 0x9243d68149104e)) (q (w 0x52600387130dea 0x5220dac0070ebd 0x1c02480010ebe 0x5b20a4c03d003a) (w 0x40a48007031e 0x52601e801d0092 0xf400e81b50ee9 0xeaa00ec0010292))) (q (q (w 0x1c94391802f06aa 0x5265ab8730807b 0x194415581170079 0x1f406880d30c5e) (w 0x1fec3e380770106 0x1c8435b86e7008a 0x400e872b0e02 0x3412289de803b)) (q (w 0xf600e814d02a2 0x11a44f280050629 0x7f40c981c70c1e 0x1314105808703fe) (w 0xc141ea8783002a 0x520c7c1550126 0x1141ea883d027e 0x2dc432f41bf8212)))) (q (q (q (w 0x70e0a6800d07b2 0x4fc13981171309 0x63c0df80150386 0x114000803d0212) (w 0x20aa01ec01d0092 0x534006803d040a 0x2942eb403d803a 0x9dc10f81c909ee)) (q (w 0xa6412a825704ea 0x1f5c03f80f0827f 0xa8203fc3050b2a 0x19b458681c7095a) (w 0x3c62798193033e 0x63e1ae805f0829 0x188403f80f10319 0x54105813f031e))) (q (q (w 0x201c3c184830efa 0xc140b089df0dfa 0x340a080010126 0x1c00e81550092) (w 0x22b441e40f1807a 0x5540008783108a 0x3c401e8007003a 0x182a01ec01d17fe)) (q (w 0x27438e80450a62 0xf439780010e56 0x36406181d881e3 0x67c046846701c6) (w 0x504004818f00fe 0x201c0b08305001a 0x12404987230126 0x3c400e803d0002))))) (q (q (q (q (w 0x1ca426082f4803b 0x274397872b003a 0x23a000c001007a 0x2bbc568401d95b6) (w 0xf60b2806f013e 0xadc47083a107d9 0x48a024c53b089e 0x5407980490406)) (q (w 0x6dc070870d0d66 0x12600085610a4a 0x12420282670e09 0x47401b841e80df) (w 0x18ac3ac4037894a 0x542698633006e 0xde0378049080a 0x96c047c34702f1))) (q (q (w 0x12944ed857d117e 0x2c8204ec4d30eae 0x4c00e803d018e 0x1954130823502ca) (w 0x2e4c4eb85f304a6 0x1af43a680150b32 0x40451380cd0506 0x4ec09e80f3020a)) (q (w 0x2743ac81ad03f2 0x5426987570e96 0x124202806f006e 0x158416b401d8002) (w 0x19c408d85c2806f 0x16a438980e10076 0x1c4c382870b0052 0x3cc4e04029803a)))) (q (q (q (w 0x131427f82ca807b 0x22c413540498f56 0x740148c29002a 0x17cc28384ee80df) (w 0x9843048433002a 0xe0430980130566 0x40451483ed15b6 0x122422480f3020a)) (q (w 0x1e3c36a852d0ac2 0x403789c1030e 0x14b43058029003a 0xa42b0801d0092) (w 0x145c09880148093 0xa400e80490ea6 0x66c0288200803b 0x35406985cd0556))) (q (q (w 0x105c09d82070bd2 0x134c16b81230b32 0x1c34224801517d6 0x212c38c87170d66) (w 0x74000839f008a 0x1acc38680c88053 0xa43898015098a 0x68c50a85428053)) (q (w 0xe0c1eb82b70fae 0x12601e8305079e 0x4f2028c53105ad 0x17a409d82f301aa) (w 0x74024800080df 0x1b741dc87aa8093 0x28e204ec0870f26 0x28a423d87d715b6)))))) (q (q (q (q (q (w 0xc144b683cf01e6 0x11402887850276 0x27e00a80870002 0x11402887851595) (w 0x54458809d013e 0xa60248029003a 0x54024c0870435 0xb8c16c8198813b)) (q (w 0xff42f485f30bf6 0x2f1c0d6841d04aa 0x27e1e382830512 0x1d62037c1f900dd) (w 0x1af43ab809f813e 0x1d1c00a83d30e9a 0x41cf85c5008a 0x1d7c3a940c78e0a))) (q (q (w 0x68c35f40c98e8e 0x21040b28adb00fe 0x12741e7826d01fe 0xc144b680150ea6) (w 0x3242e287530b52 0x4382874b018e 0x1952070c01d0052 0xf1c06480e106b2)) (q (w 0x1d2c0638757008a 0xeb200ec01d0052 0x5c18684a50f46 0x31e1b483788053) (w 0x190c12f80f314c9 0xde2064c0c7002a 0x38e1e380e194ea 0xda418440f1808a)))) (q (q (q (w 0x541f7837901e6 0x418680c901e2 0x131c4cc40c9803a 0x1e1c3d584ff002a) (w 0x3c6064801d000e 0x131c05e80750f75 0x1c3435987130436 0xfbc3ee85468237)) (q (w 0x47600b830d092a 0x2f4135834716e5 0x46c08e84c70416 0x540788007061a) (w 0xc9c000801d0192 0x324078852d002a 0x74169801d000e 0xdc380401d8002))) (q (q (w 0xde00a83c90e3a 0xb5c38e40bd803a 0x11429886e70ab6 0x405e839f0e62) (w 0x2f600e872f0e02 0x1c8c28e802f0089 0x13a017c01d017a 0xbc05ec017170a)) (q (w 0xfba00ec01d0002 0x18ca017c705007a 0x3cc1bb8a0904be 0xf600a83ef0846) (w 0x4cc59b81170c59 0x134c359870d082e 0x32600e80150e0a 0x3c604384d30b69))))) (q (q (q (q (w 0x19dc5d689bd0ca9 0xddc319820908fa 0x32407884230b8e 0x11400a803d05e2) (w 0x1d4a01ec01d0002 0x5450480f18b82 0xbc2b083ef01e6 0xbe00084ff007a)) (q (w 0x1acc382809d0e25 0xd1c212409d8e1a 0x1a14330833502ca 0x3e4068820b11f2) (w 0x22c4504841704d6 0x11400e8c29002a 0x32401782f1007a 0xbc28a8752805f))) (q (q (w 0x13fc01e80c90ac2 0x2c5c5aa8a32805f 0xba41e1847b06fa 0xc144b68423059a) (w 0xcc0c58b008193 0x68c0de87d715c2 0xf3c4508559060e 0x3245428033860a)) (q (w 0xc14000801d007a 0xbf437f402f805e 0x109c4f583ef01ca 0x70201ec017061a) (w 0x441bc8b8511e6 0x5c40d183a70fc2 0x15741a240e5861a 0x5c41f782cf01e6)))) (q (q (q (w 0xbe000802f061a 0xb1c068811f0ca1 0xb6401082b30be2 0xbc419a84a3068e) (w 0x282411580f307de 0x1124521841709a6 0x1c0435b801d0002 0xbc373802f0e3a)) (q (w 0x76000802f017a 0xf540aa884507a1 0xe42f74021803a 0x1f840b884430022) (w 0x4010802f861a 0x7440381610282 0x2ccc1f080988043 0xe411a822d021e))) (q (q (w 0x46e1cf83051256 0xcc0d1896d00fd 0x1b2408d807f860a 0x5040008adb0576) (w 0x554403839d02c2 0x2e2010c021003a 0x261448b811b898a 0x46c330411d89fe)) (q (w 0x53408e811704e6 0x7427f8225085a 0x401080e50042 0x2b6c06480328237) (w 0x841128033885a 0x32608d8001003a 0x1f841bc837f0225 0x4010811b0192)))))))) (q (q (q (q (q (q (q (w 0xbc01bc0370043 0x201c0b081410002 0x264530402f803a 0x8d4116810f07c2) (w 0xe43028141073e 0x1c8c15d8adb08ce 0x40178021001a 0x1fc00e8161100e)) (q (w 0x456d82bb08ce 0x1c8c0b0800d0282 0xbe0178021003a 0x401780e5006d) (w 0x340178033006f 0x1ae42c78001003a 0x2b6c01b86050576 0x400e8021001a))) (q (q (w 0x745988404803b 0x7c240819a8043 0x6bc38b401f8352 0x233c0438946805f) (w 0x543ab87ab0067 0x742768020806f 0x13fc05c839c80ff 0x22cc00f88b88133)) (q (w 0x290c20b81050202 0x1264022401f9382 0x32628487a48173 0x42c26d8073163d) (w 0xa042578683163a 0x14ec03785ab04f6 0xc6c36d861f1302 0x1bc0d64073802e)))) (q (q (q (w 0x142432f80730f4e 0x11412c8255002a 0x32c13e806e80e7 0x14fc0398015053e) (w 0x1e32037c0c9008a 0x142436840738a12 0x8444f807300de 0x86000807f003a)) (q (w 0x7441e85090131 0x133405c40218042 0x8400e87290dce 0x233c04384e08043) (w 0x1be3d98283002a 0x7ec238848d0825 0x233c04388110d12 0x1d5c3d28bc5002a))) (q (q (w 0x1e4c037842f147a 0x28f43ab8bc50e2e 0x1ce00e80210dfa 0x21c40881a70d11) (w 0x260415f8b0f002a 0x2f1438b879300de 0x1cc0b68a3d0eae 0x28f45e286fd0042)) (q (w 0x7451e8037003a 0x114c0fb826a806f 0x1be419f8075093e 0x190c17883690682) (w 0x233c28481330922 0x1b743c9842f002a 0x743d28bc50e2e 0xf3c36d861c80df))))) (q (q (q (q (w 0x103c2d34073802e 0x22ac01a834701b6 0x1d44654035859e 0x2d8c1d38063006a) (w 0x5446782bb0c3a 0x1bc3d5802f0d12 0x401b801700e6 0x743c386fd0042)) (q (w 0xd2c1ff8184805f 0xc7c07a80f701aa 0x270420b8289066e 0x540228c77010e) (w 0x1acc386802f0ce2 0x74324870b0e0a 0xde10181aa806b 0x21c238844d10da))) (q (q (w 0x1c3400a81ed0a1a 0x18e32487050d66 0x212c0318bdf0e3d 0x1c140008021006a) (w 0x2fac00a4035803a 0x1c4c1a686d280c7 0xd6382870b006a 0x289c07f88af0029)) (q (w 0x8ca037cbc30ea2 0x5402880870a7a 0x1be00e806f003a 0x80c238886d0899) (w 0x176c02887cd1756 0x40d3801d03da 0xbc01a804500de 0xd2431940738042)))) (q (q (q (w 0x52c5908133068e 0x69c039874d0d7a 0x11400a806f0bb6 0x1be010802f006a) (w 0x1443a686bd013d 0xf4c00a806f17be 0xd4010801d0002 0x13b401780450a62)) (q (w 0x11429884c9003a 0x3c2037c02f003a 0x3092028c53100a2 0x1140288bc30f0a) (w 0xd4017801d002a 0x159420d403580de 0x20f41ea81550996 0xd600e803513be))) (q (q (w 0x14629880070b49 0x18b4037c1330029 0x146028804480e7 0xe2204cc7110a12) (w 0xe9c30f409f8a62 0xfb423d839108de 0x113205cc0171072 0xd5c15b8b1d0592)) (q (w 0x15ec25884b305da 0x9ec0c440c98afa 0x142405c80f30192 0x2f0431e40b9802a) (w 0x142400a84fd0512 0x100c34182bb0c3e 0x14243d382830b3a 0x7404c809f0172)))))) (q (q (q (q (q (w 0x2660008045002e 0x229401780510069 0xbc010801d0132 0x1c17a4051806a) (w 0xbc01a801d113e 0x3043b3402f80a2 0x5841ce800900a3 0xd400b8021005e)) (q (w 0xbd439740098002 0x7439484cd0b0a 0x1eaa004c0090dce 0x1e4c36e87570092) (w 0x1c4c5f5821a8043 0x28c2017c70d0d66 0x1fc004801d03da 0x14c401940358002))) (q (q (w 0x5402287471836 0x210a019c035003a 0x1264258c1b034a 0x82c47c81170cc1) (w 0x1694010407f802a 0x1acc0914021802a 0x1d0461287850416 0x5401a80211786)) (q (w 0x1c72010c033003a 0x1c0439486e7003e 0x112427680210d6e 0x109c004401f803a) (w 0x2200fc01f0282 0x4b4010c01f11e6 0x7c00e800709fe 0x7c00e85ae8067)))) (q (q (q (w 0x15c201ac0330012 0x1241c44099885e 0x227c01a801f0042 0x2b2024c021003a) (w 0x2fa404fc1ad0506 0x2b6389878f0f5a 0x1cac398853114d5 0x124380872f0e52)) (q (w 0x11400e8021006a 0x18741b38b7e8043 0x1141c485311426 0x54444f80170576) (w 0x8c21682bb009e 0x7c00b80330042 0x6004801d0002 0x5045d686e5020d))) (q (q (w 0x41e685288013 0x2cc42888622803b 0x5b200fc001003a 0x74598802198fa) (w 0x72a019c0010a22 0x64248848b019e 0x178a00cc7c70ff6 0xbc41a0834705f2)) (q (w 0x10c41f180750032 0x1e9424d81090ff6 0x43c987790f3a 0xd0200ccb3109ae) (w 0x23ac3fa8319011e 0x4ac1354035800a 0xd403a808b0ff6 0x640208015164a))))) (q (q (q (q (w 0x7400f85690002 0x74000847f0066 0xce00080468033 0x41e6816f1662) (w 0x6600f801d0032 0xca00fc0d3090d 0x6400087c10b62 0x2f9400c809c806b)) (q (w 0xb2c0008035079a 0xe2a01ac0010a22 0xe0417883bf026e 0xaf407983ed07de) (w 0x43e08034808f 0xb0c31a40358032 0x42888019006a 0x6429280328033))) (q (q (w 0x12600089b7006b 0x4027c54b0f39 0x42a5870e8117 0x2762a5879e811f) (w 0x6600c80350002 0x11453f854b0ee1 0xd404580010032 0x12400083cd02de)) (q (w 0x152c3bf4019806a 0x6600080350032 0x1e7a010c5110041 0x4288801d0ac6) (w 0xcc47981de803b 0x7600e80190002 0x400e87c10065 0x24243b58292803b)))) (q (q (q (w 0x142a01ac9db124e 0x15ec28185610222 0x1e44fb40498a4a 0x45c31683510422) (w 0xec338827b0092 0x2cc4292803d0e0a 0x12664385610b62 0xa7c088811700e5)) (q (w 0x1c3435980350092 0x2cc42b0803b0a4a 0x64000801d0b1a 0x742aa8032803b) (w 0xca01dc08b0067 0xc2c32a4049811e 0x155412c865d099e 0x1554145407391be))) (q (q (w 0x76c3a681d280f3 0x4ec13b82eb009a 0xd941bb865706be 0x12242aa81ad00f2) (w 0x7401980490506 0x95c12a80010032 0x1cc5d688df0076 0x4019803b0092)) (q (w 0x82024c01d0032 0xd9403c40218aaa 0xec010803303be 0x7400c80010092) (w 0x643e080328033 0x2e9c0b640198002 0x152c00085110032 0x6600080190e4e))))))) (q (q (q (q (q (q (w 0x5b200ec36b06dd 0x212010c001185a 0x8ea019c38b026e 0xd5c568403b8002) (w 0x1264708c730e2a 0x1c140af811903f6 0x64003882f0fe6 0x1c2c00e850c809b)) (q (w 0x20bc3f98019009a 0x1c43c8704803b 0xf6c1ee801d0dea 0x7601d80fb0e12) (w 0x18b4359870d00dd 0x3ec00e870b16aa 0x7ec10e8048803b 0x1c0af8865002a))) (q (q (w 0x12607d882f0fe6 0x1dd400380eb10c9 0x159c00c82710092 0xfb200ec03b003a) (w 0xbc4251404994da 0xaf4079801507de 0x7402280070e0a 0x136000870f0076)) (q (w 0x69c2bb83251601 0x2f14344886f07da 0x113c23d406f89ae 0xe5c18b40739246) (w 0x80c039809107da 0x3cc02080050b56 0x2542002c00704de 0x1294470857d064a)))) (q (q (q (w 0x2f6410e845480e7 0x1cc64686830ea2 0x54037800507da 0x9c407c856501e6) (w 0x1240224005800e 0x17143cf80f30ad6 0x8743224049800e 0x1243c48bd9002a)) (q (w 0x143d9868b0b8a 0x16003827101f2 0x1c3ab80eb0f55 0x175435887988093) (w 0x60c10785aa80df 0x98414f825504ae 0x1bc3a9874d0d7a 0x4c02283ed0702))) (q (q (w 0x41407980410ad6 0x34403f406f8202 0x1e143e684170f06 0x59c32a4079802a) (w 0x1d2c2138015191e 0x11403c87530cee 0x9bc07c804900de 0x640008005000e)) (q (w 0x16026801d0076 0x311200ec00708bd 0x1401d80071382 0x1ffc03983e88093) (w 0x113c5eb80dd070e 0x572026c4a507e2 0x1341f8821315a2 0x21c4ff8bc3094a))))) (q (q (q (q (w 0xec00380150276 0x12600c80050092 0xb940c1827f16bd 0x95412b813901a6) (w 0x1d3435e80151446 0x4ec61487570ea6 0x12400e8007008a 0x5200ec03b000a)) (q (w 0x1c024c13b0c2e 0x1601d8005003a 0x142b4882f0041 0x1be5d680fa803b) (w 0x10400983c50029 0x96432c806f0906 0x1dbc0d6829f04aa 0x41408087790d8a))) (q (q (w 0x52037c2830212 0x8bc111813b058a 0x4e413a81770152 0x74141806f053e) (w 0x142b4882f0002 0x6e4382401d8032 0x14c126406f800e 0x1e65ad8339063a)) (q (w 0x1bc053813701aa 0xf4c2b4804512f6 0x1c142ab870f0d66 0x840038049000e) (w 0x7400285690002 0x742ad803a803b 0x760478005800a 0x18ec47583691209)))) (q (q (q (w 0x10409d89fd00ea 0x12943b8877f0212 0x26dc00a8b2509a2 0x23cc3e040218f82) (w 0x7402789b70042 0x1404e8001000a 0x26dc00240218002 0x10ec0b740498002)) (q (w 0x400280490052 0x38c2e740498042 0x1ee41618045007a 0x4002804f0092) (w 0x14000809d0042 0xf626881628043 0x1400e8021002a 0x3b431d401d8002))) (q (q (w 0x1344186837906d2 0x1400e80150cae 0x14000856d0002 0x1600280010f82) (w 0x1400ec9070831 0x4393854b0002 0x1cc1f64021800a 0x1400088f68093)) (q (w 0x27040798048809f 0x1c74027855b0e62 0x6400280210e02 0x12428e81788093) (w 0x234c00287230e5e 0x840008005017a 0x11417880328093 0xf4c35b80f307de)))))) (q (q (q (q (q (w 0x241c00c871d1382 0x1401080010e4e 0x684306883a8067 0x1240198605065e) (w 0x6601080050032 0x241c00c84f10abd 0xea002c001000a 0xb6c2a58005007e)) (q (w 0x145ff80050002 0x10943ef83e88033 0x24a2010c3bf0702 0x50415e8021026a) (w 0xfc45684021808a 0x3ba019c4a50e2a 0xfb409081bb01b6 0xe40a083bf0702))) (q (q (w 0xb6c15e880702c2 0x3344c9403f808a 0x12640381610282 0xd1c19982f10059) (w 0x1d2c15e8049007e 0x1d9c16d87f9008a 0x2af459982bb15b6 0x20b4646800d0bb6)) (q (w 0x55400c803b028e 0x1f92016c001000a 0xb43f0837906fe 0x640aa8c8d100e) (w 0x66002803b028e 0xd1c139837f0df5 0x50421481170eaa 0x62016c00d008a)))) (q (q (q (w 0xb6a00cc00517fe 0x10b43e0403f8a96 0x140008019007e 0x64000801c8033) (w 0xac4c98a60803b 0xd1c28e80390146 0x33409a8b5b0bd6 0x58439381410d9e)) (q (w 0x1cbc39183c7100e 0x31e201fc71d008a 0x32024c3c70602 0x1400c8001007e) (w 0x18343f281a0807f 0xec0a385850c0a 0x14403801d007e 0x84393403b8032))) (q (q (w 0x43fc871d003a 0x2401d80050032 0x152c002800d0076 0x600080190e4e) (w 0x1603d82a302d9 0xc6c54f40198002 0x860348230803b 0x12f45a6403b8002)) (q (w 0xdec12582f6807f 0xec5a6803f0656 0x19a01dc0010032 0x6414b83490b42) (w 0x2b4201fc03b0002 0x6401d803f0842 0x5cc0d5403b8002 0x13e1a68194807f))))) (q (q (q (q (w 0x1c14034c1a50eb1 0x2444027806f8ea6 0x1c2c22c8788809f 0x1c2404d871880e7) (w 0x2160d9877480ff 0x2140d981a50ef5 0x1cc027806f00fe 0x1be23c84de809f)) (q (w 0x13a039c20b007d 0x401d801906e2 0x13e0e2870e8077 0x6cc000807b0729) (w 0x115c52a404f809e 0xdc40e8407f95e6 0xec027807b02da 0x7143b8404f8002))) (q (q (w 0x2822042c04f0076 0xaf406980d500f2 0x5404380450822 0x1d2436287710912) (w 0x54043852a80f3 0xa0c3a4876f00f6 0x1dcc38483710ef6 0x401d808500f2)) (q (w 0x82c400403b809e 0xdc554404f90fa 0x5423686b30e1a 0x279c2a483ec80f3) (w 0x10f400080790002 0x1e6000801517d6 0x7603c801d0001 0xcf40f8823900cd)))) (q (q (q (w 0xc944d940798b42 0xd1c16680e9010b 0xc941a380e88117 0xda047c9b30042) (w 0x255201bc6b30e1a 0x545f580370116 0x1c14000846d003a 0x1c341dc8014803b)) (q (w 0x7403187130d66 0x1e5401f401d8076 0xde043820b133e 0x6f43eb8055056d) (w 0xdc421e85590346 0x13d444383070626 0x15618289d3079e 0x54043808f153d))) (q (q (w 0x22e1b8800080c7 0x52047c10d10a9 0x1ec00a8037015a 0x4031808b00aa) (w 0xde01d801d0032 0x22e14180990971 0xac44a18085153d 0x1d6400a81cf0116)) (q (w 0x21602a875100f2 0x2143a9837100d1 0x400e8019006e 0x1ec1a9401d8076) (w 0x1ca01bc01d0002 0x49409e4069810e 0x21626e813c80e7 0x1c3c045c6630089))))))))) (q (q (q (q (q (q (q (q (w 0x98c25d409180f6 0x15fc14784770bba 0x15ec21d81ed09d6 0x2cea04cc33d09b2) (w 0x26e27384b5042a 0x27604389e707d9 0x275404d849309e9 0xfbc18382b708ee)) (q (w 0x26c29587968137 0x18ec1a3878b01e6 0x14dc0438085069e 0x2741bf813b0506) (w 0xd3462e8099182a 0x244043807b010a 0x5403d816d008a 0xec01b801d0002))) (q (q (w 0xdc045874e806f 0x76000807b003a 0x18e44aa81ed15a1 0x73c0fe821d0406) (w 0x1e043a5801510fa 0x13c00a403780aa 0xdc3c180550f02 0x11c50440378e16)) (q (w 0x543a580450a6e 0xec00c80370efe 0x153a00cc01d0002 0x2dc0f0401d877a) (w 0x15243f040118022 0x5421e8b52806f 0xecc1608a2c8077 0x11cc591404786d2)))) (q (q (q (w 0x1d5443d8bb0809f 0xa042bd866906ae 0x216353829f04f6 0x22e35184c30d4d) (w 0x2463538bbd0d59 0x2665de81f50ee9 0x153c2a9852111a9 0x7455185528137)) (q (w 0x1c642208708813b 0x1c9a051c70b0e1e 0x154a01ec4d1007a 0x64349404f809e) (w 0x1032053c9df0e02 0x134c05340a987ee 0x170438940a78e0a 0x36004800c816f))) (q (q (w 0x2c0508415056d 0x28623584348017 0x2e65af827b09bd 0x2f60f885db14c1) (w 0x30634a80b90d4d 0x3261d488d11729 0x23441c6833b07d5 0x6040bd89a48197)) (q (w 0x1a4c0458464819b 0xca2045c0010d46 0x16442d40cf8586 0x1c4438987190e12) (w 0x34629e864680b3 0x34e0008b750c01 0x10bc0d8838509f5 0x1a9c02285510052))))) (q (q (q (q (w 0x1c2f386910b82 0x34c3558695002a 0x25c2f340298002 0x1ab204bc00101a6) (w 0x1a9c1b280970516 0x1c2f386910b82 0x34c35586930d2a 0x24e204bc001002a)) (q (w 0x1ab4141861901c2 0x25c34f80290ad6 0x1a4c35580d30bce 0xe22014c0010d2a) (w 0x5401486a5099a 0xa6000884d0002 0x25e000884d0369 0xbea06ac1ef0739))) (q (q (w 0x15ac34e80d51272 0x1a7c1b48235018e 0x1143558161100e 0x1a9c06985e70052) (w 0x1a9c40f8001012e 0xa40a08001012e 0xa437586a48053 0x4003884d002a)) (q (w 0x1c03d815a800f 0x14cc25f4029802a 0x25e003807b0e4e 0x1c03d85010a3d) (w 0x34e1b88006818f 0xfa06ac7c10711 0x53c06a40dd80ea 0x2c6c27440e18e1e)))) (q (q (q (w 0x31e06380d281c7 0x396003802506e5 0x38407281e501a9 0x18439040c7818e) (w 0x1adc39286950e46 0x356003807b0e02 0x12c0418137003d 0x1a4c38587090436)) (q (w 0xcbc359870d0e26 0x7e003807b002a 0x1c02285350661 0x994027404b802a) (w 0x1e0c0308774809f 0x12c36a878f0d4e 0x11429a80d5003e 0x1c012807b06e6))) (q (q (w 0x7e06384490912 0x221c188817f09ed 0x274c15684f50016 0x31c00f830505a6) (w 0x1c8200fc007004a 0x1c03d86950322 0x2ad45608b8880c3 0x12c0f386130622)) (q (w 0x941b9887700c2 0x12e00f8007018e 0x1c012837300c1 0x2dc00a4061803e) (w 0x1c022853500f6 0x1eb4120877a816f 0x18405b80910132 0x39402280150096)))))) (q (q (q (q (q (w 0x7c06380e50126 0x1f9430382b6803f 0x30c5bc804305ce 0x272c3b380d901ce) (w 0x201c1ce8141004a 0x75a021c16104ca 0x211c1ae805f157a 0x101a025c007009e)) (q (w 0x7aa030c72b02a6 0x14d403d801502aa 0x1c02280e500c2 0x131c49d4099803e) (w 0x63404c86a70d3e 0x11400a85350096 0x10c403839d02c2 0x7c072882b000e))) (q (q (w 0x2c04687668097 0x12c18289d3055a 0x1c012804301ca 0x2e00f800d003e) (w 0x2c00fc89f0711 0x9fc00d8a228097 0x1b343c585ab04fa 0x2fbc299820b039e)) (q (w 0x2c44f804b187e 0x6e04b8029002a 0x180a014c0cf000d 0x9400b83cf029e) (w 0x6c005843b000e 0x2360a787268097 0x1c04bcad50af1 0x6c014804b0876)))) (q (q (q (w 0x6b43d3401b8016 0x12c00d81d08133 0x252200dc00b0052 0x522014c0150016) (w 0xf3c1c8842f042e 0x9400b86b90452 0xcf411c80bc8097 0xeac22882d50e62)) (q (w 0xf040258721008a 0x1cac39487230052 0x5400580070e02 0xa8c00f40298036) (w 0x166c316404b8016 0xef401f813300ea 0x1ad411483910606 0x82c0038025002e))) (q (q (w 0xfe38686b3002a 0x11205bc04b01a5 0x227c01f80b700b2 0xa4025801b0016) (w 0x8a41c88216807f 0x6040bf82ee80b3 0x9400b8059016f 0x1bc0034059867a)) (q (w 0x1b02037c04b0052 0x7f403a80770b36 0xc0c1de8099039e 0x5c03682290722) (w 0x82c44f8007004a 0x2ef461540bd802a 0x23fc60886d6818f 0xe8c02b812f02ca))))) (q (q (q (q (w 0x1bda02bc06b0726 0x1ae3f2834300be 0x15c13c800707ce 0x1dc13d80310c8a) (w 0x6b40fe85ab00ea 0x1b40e78873018e 0x1c012807b0132 0x2f400a820b113e)) (q (w 0xa4025803f00de 0x1e0202bc00b0036 0x1aec154406d892e 0xa941fa83f305ba) (w 0x1dec041807d0756 0x6b40fe86e10f2a 0x11403681cf10e6 0x1bc05e8057014a))) (q (q (w 0x2c44f820b007e 0x12c014801b002a 0x1ac15a8a36807f 0x1fec309863f00ea) (w 0x1bd43ba80b315fe 0x1c012833d00b2 0x2c3d08713002a 0x1dd4127804480af)) (q (w 0x2ca037c713002e 0x1bc30984950dea 0xfc3c180570f5a 0x1c01280290096) (w 0x316405c40298036 0x1a9c5de86ad0b82 0x1ec01486930d2a 0x1a014c015000e)))) (q (q (q (w 0x2ac4339403f800a 0x1a1c31782210062 0x1ec00a870106c6 0x7c40714057800e) (w 0x1be1fd80590af2 0x12c03780570e55 0x15e003800b0052 0x8a41c882df0605)) (q (w 0x25741284075800e 0x2dc0bf817b0022 0x9400b80750302 0xa9c3844011800e) (w 0x114005806f003e 0x12c00d8011000e 0x88432240118052 0x1e9c2d58aff0062))) (q (q (w 0x2c03781ad002a 0x44014804b000e 0x2b400a80570416 0x1ec025806f00ae) (w 0x4600a800b000e 0x1c03d8c590b81 0x4400a86a70d2a 0x6c03780908037)) (q (w 0x1c00886930d2a 0x192008c0150016 0x20f416d800700f6 0x2c200dc0110016) (w 0x20ac02f81090b12 0x13c050835d00e2 0x1c03d801b055a 0x5840118141002a))))))) (q (q (q (q (q (q (w 0xc6c41e89df100e 0xa5200dc0110016 0x2de40738129012a 0x1d9c06c80c30216) (w 0x201c0a08025002e 0x65a00fc16104ca 0x1ec41580610212 0x20f44ef8015000e)) (q (w 0x6c0c680450016 0x1ddc24a40298022 0x6340148017003e 0x1c012807b0036) (w 0x20f40e78023113e 0x444ef80150016 0x7e02c80968037 0xa6022889f09a9))) (q (q (w 0x13e0b0801700a1 0x2e7415b80710161 0x1d9c06c80c316f2 0x58413288070282) (w 0x1c0128011009e 0x22400e806a80a3 0x584132880700a2 0x1b1a028c0070022)) (q (w 0x20ac084805104f6 0x20f400d8029009e 0x9403d801513be 0x44011800b000e) (w 0x2600880230012 0x1a9c21d801f0909 0x941ce804f0d4a 0x63429385de8037)))) (q (q (q (w 0x13c00d820d00a2 0x940b0839d0096 0x1a943538011000e 0x2fc00486930016) (w 0x2600880090d2a 0x2f9438785330145 0xf3400481dd002a 0x13440ba400b800e)) (q (w 0x545f2877b0f3e 0x1c1e6800903ba 0x6e0f487268023 0x129c254809b056d) (w 0x18dc59f83b308ee 0xa7c101820904a6 0x2400a81ad03ea 0x6c00fc283000e))) (q (q (w 0x2f940058011007a 0xf34003807b002a 0x4659283288017 0x2e00380150016) (w 0x6e00381dd0011 0xd02005c5010015 0x2cfc191820301ba 0x1334099862d06d2)) (q (w 0x1acc38687110e02 0x90c0624023802a 0x32c14b832d00ce 0x103420186830216) (w 0x133445187290f4e 0x116c0bd8023007e 0x5c18d89a513a6 0x7742368025006e))))) (q (q (q (q (w 0x1c00480150016 0x2cdc62f82268053 0x1dea025c0450e16 0xcbc0b58721003e) (w 0x2e7c02580450a6a 0x2c00a81dd0052 0x1dca00fc0070012 0xfc025c4cd050e)) (q (w 0x774014801f0046 0x54003800b08da 0x5f4003400b8012 0x25c4081401f8012) (w 0x4cc316845700fe 0x1acc0038009002a 0x1c3c26887010e1a 0xe22014c00b002a))) (q (q (w 0x2c00f801b03a2 0x134401e879e807f 0x5400f8029007e 0x32200fc00b0036) (w 0x26e402340298876 0x8c099862d12e2 0x1acc3548b25004a 0x6c01487010e1a)) (q (w 0x2c0038009002a 0x7c008403d803e 0xf40f28007002a 0x1c00d801f0052) (w 0x27e2008c00b0012 0xef44b288d115ae 0x1e411483910606 0x5e0128017019a)))) (q (q (q (w 0x774011804b0711 0x54005843d002e 0x24003801108da 0x77421089648037) (w 0x24003800b087a 0xc8c134401f8022 0x11b4195835b0406 0x164403681cf003e)) (q (w 0x5c0ee80230036 0x442368045087a 0x1c00480150016 0x1a92008c7a90017) (w 0x10342668527006e 0x77462c86ad02da 0x1ab200dc69f0d2a 0x5c0ee869d0152))) (q (q (w 0x1a7c008801b0bce 0x1ec00586930d2a 0x23cc0048015000e 0x3c3b3400b8012) (w 0x74354805f096a 0x10c41e8065013a 0x584132802505b6 0x2d3440386df06d2)) (q (w 0x2403d816104ca 0x2c006800b000e 0x1a540398044800f 0x1c8c0038a430e3a) (w 0x2e00a80098e56 0x2bda006c9150cd1 0x297a007c475157a 0x3c55d8ac1157a)))))) (q (q (q (q (q (w 0x5b429986a3001a 0xd3402d86ab0416 0x1584353869f0d32 0x22c40058019014e) (w 0x640488007002a 0x5445880a70016 0x15ac2d3400d800e 0x1c34c834d0d56)) (q (w 0x304048400f8d4e 0x64349869f001e 0x54458800d0016 0x31640b6400d800e) (w 0x1844598800b0032 0x22005c007001a 0x1c00686110032 0x3043554009802a))) (q (q (w 0xd345de805b0d5a 0x1a64353869f15d6 0x5400486930d2a 0x26003800d0016) (w 0x22a005c52f0d55 0x1e2c034400d874a 0x30fc28986a30e4e 0x1c3dc800d0a66)) (q (w 0x9b45af400d802a 0x27fc31389470896 0x2440428375022e 0x1a4c34a86990d4e) (w 0x1ee400480010d46 0xca40068015000e 0x1a4a007c0070f72 0x4600a8007005e)))) (q (q (q (w 0x137c022827b0ae9 0x6b43cf87f916aa 0x23ec00880450a6e 0x34007808d16aa) (w 0x112008c009002a 0x27fc0574017904a 0x3c2c58017022e 0x240038015001a)) (q (w 0x1c2a0400d8022 0x15142f38aea801f 0x434a85c10023 0x4353800d002a) (w 0x1c00a88b10652 0x19a4140829c802f 0x6e08b8b5506ea 0x9c00d89ff0f35))) (q (q (w 0x1a5434c852d0416 0x1c35586a70d26 0x400b800d0012 0x12dc313401b802a) (w 0x8e1518016803f 0x19ca012c0550125 0x1c0434a86510d1e 0x20cc04380d08053)) (q (w 0xc45af8028805f 0x54011804506e2 0x245aa81170036 0x2c541db8be68053) (w 0x1c4ff88fb008a 0x6c01180250052 0x164400a8009001a 0xd1c2114017802e))))) (q (q (q (q (w 0x28a200bc009002e 0x87409d863f16aa 0x24011802517d2 0x1d4c395801b001a) (w 0x5c00a887f0d4e 0x159c0244009800e 0x1a7c00a8219028e 0x1a4c004884d008a)) (q (w 0x1c34c86950d1a 0x3600086ab0d46 0x240168bf50015 0x43518007109e) (w 0x7a005c08b001a 0x54005869913fe 0x400380451632 0x213c16585e68017))) (q (q (w 0x21340a280070d26 0x2c0038001109e 0x2c00086a68017 0x2426a80448017) (w 0x1c3dc800b00f6 0x360048141084e 0x1200bc9190011 0xd8400383d5098a)) (q (w 0x78a00dc00b0012 0x27944e987ed03aa 0x50402a830505a2 0xf3c0478766803f) (w 0x2d5c247842f1056 0x277c1ce800707aa 0x8e004883d031a 0x8c06d803901dd)))) (q (q (q (w 0x7415b8071003e 0x5400d820d01fa 0x5040b0839d04ca 0x240058361001a) (w 0x240a08427002e 0x43fc830e8013 0x134575400b800e 0x1514006cbf51106)) (q (w 0xe40158ae30016 0x1aac003804101b6 0x40048bad0d3e 0x1aac29680ba8017) (w 0x400386990d26 0x1a4c04f86ac802f 0x6e00086950d42 0x6c2ed81a714bd))) (q (q (w 0x5c0138015039e 0x400582350d26 0x400580110012 0x154401981fa8017) (w 0x5b42a2888315d6 0x1c00488810ff2 0x8dc1a440178002 0x6c2ed81a714be)) (q (w 0x6e2968027039e 0x109c34f82e10d56 0x1a6400a84d302da 0x1a4c00b8011000e) (w 0x2e00580010012 0x1a64269801b02d9 0x1aac0048011000e 0x1a7c1708017002a)))))))) (q (q (q (q (q (w 0x1a4c005816502d2 0xd3c0bc400b8002 0x189c34c86ab0d3e 0x2d200bc001000e) (w 0x5400b8bad06ea 0x400586270d2a 0x416b86988017 0xd45754017800e)) (q (w 0x400580091106 0x2e00a87f9002e 0x4008884d002d 0x2e00a800b0023) (w 0xe2c14d805304ed 0xc0e6808103fa 0x1ac405580d70b7e 0xe26980450d9e))) (q (q (w 0x2b8c00181470019 0x4c06d80390056 0x201c34f8041078e 0x1a4c3558009073a) (w 0x1c34c86950d1a 0x5400580450282 0xe06f80010d46 0xc5d6811702b1)) (q (w 0x600580010d2a 0x5840838bd90285 0x600580090002 0x600080110029) (w 0xca2001c0070031 0x53c005c0070cae 0x1c32b80030e4e 0x40058014801b)))) (q (q (q (w 0x140400e8a308017 0x5400682650016 0x112005c0090002 0xc5218651137a) (w 0x1c00a86570016 0x4600386d8801b 0x20cc1358b550339 0x18ca009c087005e)) (q (w 0x1d34402813316aa 0x4419080130d7a 0x195c0068011800e 0x1140058015000e) (w 0x2c44087628017 0x2e000807b000e 0xf04003888b0651 0x55a006c001002a))) (q (q (w 0x400a800909a6 0x403d8045022a 0x245cf851a8027 0x124c3964017800e) (w 0x1d2c157801700ba 0xc5a9824709a6 0x1c00a800d0026 0x36004800b0002)) (q (w 0xc38e8063001d 0x1c00680150076 0xe00580010012 0x2bcc1b684b300cd) (w 0x8f2006c46d1576 0x134c12386550a92 0xf7c00680450022 0x42368007002a))))) (q (q (q (w 0x3600180090016 0x3421083870041 0x2400580010006 0x2be440482968007) (w 0xbfc356400d8012 0x40058009001a 0xe00186950d26 0x5432b80050001)) (q (w 0x2e7c0b04005800e 0x400480050006 0x160018141084e 0x19a005c12705b5) (w 0x2c2d08461046a 0x1421383d502c2 0xc0a080451232 0x24003800100f6))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h91 h95 h97 h107 h108 h110 h114 h184
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1155 u31 31) u151 151),Z2343,Z3756⟩,⟨Z316,Z1503,(R Z2695 u114 114),Z3955⟩,⟨Z630,Z1880,(R (R Z2964 u123 123) u125 125),(R (R Z4050 u93 93) u96 96)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,(R (R Z3229 u110 110) u128 128),Z4136⟩⟩,⟨⟨(R u1 Z103 1),Z1242,(R Z2460 u176 176),Z3868⟩,⟨Z404,(R (R Z1630 u31 31) u160 160),Z2755,(R Z3973 u79 79)⟩,⟨Z702,(R u34 Z1911 34),Z3007,(R Z4069 u96 96)⟩,⟨Z953,(R u98 Z2151 98),(R u63 Z3269 63),Z4158⟩⟩,⟨⟨Z184,(R u82 Z1329 82),(R u34 (R u18 Z2551 18) 34),Z3915⟩,⟨Z455,Z1766,(R u63 Z2808 63),(R Z3995 u107 107)⟩,⟨Z777,(R (R Z2008 u111 111) u119 119),(R Z3092 u188 188),Z4097⟩,⟨(R u82 Z1011 82),Z2224,Z3488,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u91 Z1428 91),(R (R Z2646 u119 119) u123 123),Z3936⟩,⟨Z571,(R Z1824 u164 164),(R (R Z2907 u119 119) u128 128),Z4015⟩,⟨Z796,Z2043,(R u63 Z3137 63),(R Z4118 u107 107)⟩,⟨(R u82 Z1103 82),(R Z2299 u173 173),Z3613,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1190,(R u63 Z2390 63),Z3774⟩,⟨Z330,Z1513,Z2700,Z3959⟩,⟨Z634,Z1887,Z2971,(R Z4055 u93 93)⟩,⟨(R u82 Z903 82),Z2089,(R u63 Z3235 63),Z4140⟩⟩,⟨⟨(R u65 Z125 65),(R u91 Z1277 91),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3899⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1668 1) 34),Z2783,(R Z3978 u79 79)⟩,⟨(R Z719 u110 110),(R u98 Z1938 98),(R Z3016 u114 114),(R Z4074 u96 96)⟩,⟨(R u18 Z971 18),Z2173,(R u63 Z3273 63),Z4162⟩⟩,⟨⟨Z194,(R u91 Z1369 91),Z2594,(R Z3919 u79 79)⟩,⟨Z498,Z1778,(R u63 Z2817 63),Z4000⟩,⟨Z781,Z2013,Z3112,Z4104⟩,⟨Z1025,Z2230,Z3495,Z1025⟩⟩,⟨⟨Z244,Z1440,Z2670,(R Z3940 u79 79)⟩,⟨(R Z613 u108 108),(R u98 Z1837 98),(R Z2911 u128 128),(R Z4020 u87 87)⟩,⟨Z818,Z2047,Z3177,(R Z4122 u107 107)⟩,⟨(R u82 Z1113 82),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3637,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1202,(R u63 Z2398 63),Z3817⟩,⟨(R Z377 u136 136),Z1546,(R Z2726 u181 181),(R (R Z3963 u79 79) u87 87)⟩,⟨(R (R Z667 u79 79) u93 93),Z1894,Z2992,(R Z4060 u93 93)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2109,(R u63 Z3241 63),Z4147⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1293 18),Z2499,Z3904⟩,⟨(R u65 Z437 65),(R u98 Z1735 98),Z2793,(R Z3982 u87 87)⟩,⟨(R Z723 u110 110),Z1959,(R u63 Z3024 63),(R Z4078 u96 96)⟩,⟨(R u18 Z981 18),Z2180,Z3319,Z4166⟩⟩,⟨⟨(R u1 Z211 1),(R (R u91 Z1391 91) u123 123),(R Z2620 u179 179),(R Z3925 u96 96)⟩,⟨Z519,(R (R Z1794 u97 97) u107 107),(R u63 Z2824 63),Z4007⟩,⟨Z785,Z2021,(R (R Z3121 u108 108) u123 123),Z4109⟩,⟨Z1043,Z2242,Z3503,Z1043⟩⟩,⟨⟨Z288,Z1467,Z2680,(R Z3945 u93 93)⟩,⟨(R Z617 u108 108),Z1852,(R Z2938 u185 185),(R Z4025 u87 87)⟩,⟨Z830,Z2054,(R Z3200 u190 190),Z4127⟩,⟨(R u82 Z1120 82),(R (R Z2328 u111 111) u125 125),Z3651,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1230 u87 87) u96 96),Z2435,Z3847⟩,⟨Z400,Z1618,(R (R Z2748 u119 119) u125 125),(R Z3969 u79 79)⟩,⟨Z679,(R Z1903 u97 97),Z2998,(R Z4064 u93 93)⟩,⟨(R Z938 u27 27),Z2117,(R u63 Z3265 63),Z4154⟩⟩,⟨⟨Z172,(R u82 Z1316 82),Z2525,Z3909⟩,⟨(R u65 Z447 65),Z1746,(R Z2800 u114 114),(R Z3988 u96 96)⟩,⟨(R (R Z747 u31 31) u143 143),(R Z1984 u167 167),Z3071,Z4085⟩,⟨(R u82 Z1000 82),(R Z2191 u171 171),Z3327,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1413,Z2636,Z3930⟩,⟨(R u91 Z541 91),(R u34 Z1800 34),Z2897,Z4011⟩,⟨Z791,Z2039,(R u63 Z3127 63),Z4113⟩,⟨Z1076,Z2285,Z3560,Z1076⟩⟩,⟨⟨Z309,(R (R Z1473 u31 31) u157 157),Z2691,(R Z3950 u107 107)⟩,⟨Z621,Z1872,Z2958,(R Z4030 u87 87)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2058,(R (R Z3225 u125 125) u128 128),Z4131⟩,⟨Z1139,Z2333,Z3670,Z1139⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1182,Z2345,Z3765⟩,⟨Z317,Z1504,(R Z2696 u114 114),Z3956⟩,⟨Z631,Z1881,Z2965,(R Z4051 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2065,(R u63 Z3232 63),Z4137⟩⟩,⟨⟨(R u65 Z115 65),(R Z1259 u27 27),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3895⟩,⟨Z405,(R (R Z1631 u31 31) u160 160),Z2779,(R Z3975 u79 79)⟩,⟨Z703,(R u34 Z1916 34),Z3010,(R Z4070 u96 96)⟩,⟨(R u91 Z963 91),(R u98 Z2152 98),(R u63 Z3270 63),Z4159⟩⟩,⟨⟨Z185,(R u82 Z1332 82),(R u34 (R u18 Z2557 18) 34),Z3916⟩,⟨Z486,Z1768,(R u63 Z2811 63),(R Z3996 u107 107)⟩,⟨Z778,(R (R Z2009 u111 111) u119 119),(R Z3093 u188 188),Z4099⟩,⟨(R u82 Z1012 82),Z2226,Z3489,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u91 Z1429 91),Z2647,Z3937⟩,⟨Z574,(R u98 Z1826 98),(R Z2908 u119 119),Z4016⟩,⟨Z797,Z2044,(R u63 Z3138 63),(R Z4119 u107 107)⟩,⟨(R u82 Z1107 82),(R Z2300 u173 173),Z3632,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1191,(R u63 Z2392 63),Z3794⟩,⟨Z333,Z1516,(R Z2721 u181 181),Z3960⟩,⟨Z651,Z1888,Z2989,(R Z4056 u93 93)⟩,⟨(R u82 Z906 82),Z2096,(R u63 Z3237 63),Z4141⟩⟩,⟨⟨(R u65 Z126 65),(R Z1286 u93 93),(R (R (R Z2486 u108 108) u111 111) u128 128),(R Z3900 u87 87)⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1669 1) 34),Z2787,(R Z3979 u79 79)⟩,⟨(R Z720 u110 110),(R u98 Z1943 98),(R Z3017 u114 114),(R Z4075 u96 96)⟩,⟨(R u18 Z972 18),Z2174,(R u63 Z3274 63),Z4163⟩⟩,⟨⟨(R u1 Z205 1),(R u95 (R u91 Z1372 91) 95),Z2614,Z3921⟩,⟨(R Z510 u66 66),Z1779,(R u63 Z2820 63),Z4003⟩,⟨Z782,Z2016,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4105⟩,⟨Z1032,Z2231,Z3496,Z1032⟩⟩,⟨⟨Z275,Z1455,Z2673,Z3941⟩,⟨(R Z614 u108 108),(R u98 Z1838 98),Z2912,(R Z4022 u87 87)⟩,⟨Z821,Z2051,Z3183,(R Z4123 u107 107)⟩,⟨(R u82 Z1114 82),(R (R Z2324 u110 110) u111 111),Z3639,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨Z88,Z1224,(R u63 Z2399 63),Z3820⟩,⟨(R Z378 u136 136),(R (R Z1547 u93 93) u96 96),Z2732,(R (R Z3965 u79 79) u93 93)⟩,⟨(R (R Z668 u79 79) u93 93),Z1898,Z2994,(R Z4061 u93 93)⟩,⟨Z917,(R (R Z2112 u97 97) u107 107),(R u63 Z3242 63),Z4149⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1297 18),Z2511,Z3906⟩,⟨(R u65 Z441 65),(R u98 Z1736 98),Z2794,(R Z3985 u93 93)⟩,⟨Z725,(R Z1979 u167 167),(R u63 Z3029 63),Z4079⟩,⟨(R u18 Z985 18),Z2185,Z3321,Z4167⟩⟩,⟨⟨(R u1 Z212 1),Z1394,Z2623,Z3926⟩,⟨Z525,(R (R Z1796 u97 97) u107 107),(R u63 Z2826 63),Z4008⟩,⟨Z786,Z2025,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4110⟩,⟨Z1046,Z2276,Z3505,Z1046⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1469 u31 31) u157 157),Z2681,(R Z3946 u96 96)⟩,⟨Z618,Z1854,Z2946,(R Z4026 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2055,(R Z3201 u190 190),Z4128⟩,⟨(R u82 Z1121 82),Z2330,Z3661,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1232 u87 87) u96 96),(R Z2456 u176 176),Z3848⟩,⟨Z401,Z1620,(R (R Z2750 u119 119) u125 125),(R (R Z3970 u79 79) u107 107)⟩,⟨Z681,Z1905,Z3001,(R Z4065 u96 96)⟩,⟨(R Z941 u27 27),(R u34 Z2119 34),(R u63 Z3266 63),Z4155⟩⟩,⟨⟨Z173,(R u82 Z1319 82),(R (R Z2537 u97 97) u114 114),Z3912⟩,⟨(R u65 Z449 65),Z1751,(R Z2802 u114 114),Z3991⟩,⟨(R (R Z748 u31 31) u143 143),Z1985,Z3075,Z4091⟩,⟨(R u82 Z1007 82),(R Z2193 u171 171),Z3328,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1418 u27 27),(R (R Z2641 u119 119) u123 123),Z3931⟩,⟨(R u91 Z546 91),(R u34 Z1801 34),Z2898,Z4012⟩,⟨Z793,Z2040,(R u63 Z3128 63),(R Z4114 u107 107)⟩,⟨(R u18 Z1077 18),Z2286,Z3561,(R u18 Z1077 18)⟩⟩,⟨⟨Z310,Z1500,Z2692,Z3951⟩,⟨Z622,Z1874,(R (R Z2959 u123 123) u125 125),(R Z4031 u87 87)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2059,(R (R (R Z3226 u110 110) u125 125) u128 128),Z4132⟩,⟨(R (R Z1151 u31 31) u151 151),Z2339,Z3697,(R (R Z1151 u31 31) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1184,(R u63 Z2385 63),Z3769⟩,⟨Z318,Z1507,(R Z2697 u114 114),Z3957⟩,⟨Z632,Z1882,Z2966,(R Z4053 u93 93)⟩,⟨(R u82 Z901 82),Z2076,(R u63 Z3233 63),Z4138⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1265 91),(R (R (R Z2483 u108 108) u110 110) u111 111),Z3896⟩,⟨Z406,(R u34 (R u1 Z1663 1) 34),Z2781,(R Z3976 u79 79)⟩,⟨Z709,(R u98 Z1932 98),(R Z3013 u114 114),(R Z4071 u96 96)⟩,⟨(R Z966 u87 87),(R u98 Z2163 98),(R u63 Z3271 63),Z4160⟩⟩,⟨⟨Z187,(R u82 Z1334 82),(R u34 (R u18 Z2560 18) 34),Z3917⟩,⟨Z491,Z1769,(R u63 Z2814 63),Z3997⟩,⟨Z779,(R (R Z2010 u111 111) u119 119),(R Z3094 u188 188),Z4101⟩,⟨Z1021,Z2228,Z3491,Z1021⟩⟩,⟨⟨(R u65 Z238 65),(R u91 Z1430 91),Z2652,Z3938⟩,⟨Z575,(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),(R (R Z4018 u87 87) u93 93)⟩,⟨Z814,Z2045,(R u63 Z3139 63),(R Z4120 u107 107)⟩,⟨(R u82 Z1108 82),(R Z2302 u173 173),Z3633,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1192,(R u63 Z2394 63),Z3799⟩,⟨(R (R Z347 u79 79) u87 87),Z1525,(R Z2722 u181 181),(R Z3961 u79 79)⟩,⟨Z653,Z1892,Z2990,(R Z4057 u93 93)⟩,⟨(R u82 Z907 82),Z2097,(R u63 Z3238 63),Z4143⟩⟩,⟨⟨(R u65 Z127 65),Z1288,(R (R (R Z2487 u108 108) u110 110) u128 128),(R Z3902 u93 93)⟩,⟨(R u1 Z423 1),(R u34 Z1719 34),Z2788,(R Z3980 u79 79)⟩,⟨(R Z721 u110 110),(R u98 Z1950 98),(R u63 Z3019 63),(R Z4076 u96 96)⟩,⟨(R u18 Z973 18),Z2175,Z3317,Z4164⟩⟩,⟨⟨(R u1 Z206 1),(R u95 (R u91 Z1378 91) 95),(R Z2615 u179 179),(R Z3922 u87 87)⟩,⟨Z512,Z1782,(R u63 Z2821 63),Z4005⟩,⟨Z783,Z2019,(R (R Z3119 u123 123) u128 128),Z4106⟩,⟨Z1037,Z2233,Z3498,Z1037⟩⟩,⟨⟨Z277,Z1456,Z2678,Z3942⟩,⟨(R Z615 u108 108),(R u98 Z1841 98),Z2928,(R (R Z4023 u87 87) u107 107)⟩,⟨(R (R Z824 u79 79) u96 96),Z2052,(R Z3198 u190 190),Z4124⟩,⟨(R u82 Z1115 82),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3641,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1227,(R u63 Z2401 63),Z3823⟩,⟨Z380,(R (R Z1548 u93 93) u96 96),Z2736,(R (R Z3966 u79 79) u96 96)⟩,⟨(R (R Z670 u79 79) u93 93),(R Z1900 u97 97),Z2995,(R Z4062 u93 93)⟩,⟨Z924,(R (R Z2114 u97 97) u107 107),(R u63 Z3244 63),Z4151⟩⟩,⟨⟨Z139,(R u18 Z1299 18),Z2512,(R Z3907 u107 107)⟩,⟨(R u65 Z443 65),(R u98 Z1739 98),Z2795,(R Z3986 u93 93)⟩,⟨Z729,(R Z1982 u167 167),(R u63 Z3030 63),(R Z4081 u107 107)⟩,⟨(R u82 Z997 82),Z2186,Z3323,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1407,Z2624,Z3928⟩,⟨Z530,(R (R Z1798 u97 97) u107 107),Z2829,Z4009⟩,⟨Z787,Z2028,(R u63 Z3125 63),Z4111⟩,⟨Z1059,Z2281,Z3521,Z1059⟩⟩,⟨⟨Z300,(R (R Z1470 u31 31) u157 157),Z2682,Z3947⟩,⟨Z619,Z1866,Z2947,(R Z4028 u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2056,Z3221,Z4129⟩,⟨Z1132,Z2331,Z3663,Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1233 u87 87) u96 96),(R Z2458 u176 176),Z3854⟩,⟨Z402,(R (R Z1628 u31 31) u160 160),(R (R Z2752 u119 119) u125 125),(R Z3971 u79 79)⟩,⟨Z698,(R u34 Z1906 34),Z3003,(R Z4067 u96 96)⟩,⟨(R u91 Z951 91),(R u34 Z2122 34),(R u63 Z3267 63),Z4156⟩⟩,⟨⟨Z175,(R u82 Z1323 82),(R (R Z2538 u97 97) u114 114),Z3913⟩,⟨(R u65 Z450 65),Z1763,(R Z2804 u114 114),Z3993⟩,⟨(R (R Z749 u31 31) u143 143),Z1988,Z3081,Z4093⟩,⟨(R u82 Z1008 82),(R Z2195 u171 171),Z3352,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u91 Z1423 91),(R (R Z2642 u119 119) u123 123),Z3934⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 Z1810 34),Z2901,Z4013⟩,⟨Z794,Z2041,(R u63 Z3135 63),(R Z4115 u107 107)⟩,⟨(R u18 Z1081 18),Z2296,Z3582,(R u18 Z1081 18)⟩⟩,⟨⟨Z314,Z1501,Z2693,Z3952⟩,⟨Z624,Z1875,(R (R Z2960 u123 123) u125 125),(R Z4032 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2060,(R (R (R Z3227 u110 110) u125 125) u128 128),Z4133⟩,⟨(R (R Z1153 u31 31) u151 151),Z2341,Z3703,(R (R Z1153 u31 31) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1187,(R u63 Z2388 63),Z3773⟩,⟨Z320,Z1510,(R Z2699 u114 114),Z3958⟩,⟨Z633,Z1886,Z2969,(R (R Z4054 u93 93) u107 107)⟩,⟨(R u82 Z902 82),Z2077,(R u63 Z3234 63),Z4139⟩⟩,⟨⟨(R u65 Z118 65),Z1271,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),(R Z3897 u79 79)⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1666 1) 34),Z2782,(R Z3977 u79 79)⟩,⟨Z718,(R u98 Z1937 98),(R Z3015 u114 114),(R Z4073 u96 96)⟩,⟨Z970,Z2172,(R u63 Z3272 63),Z4161⟩⟩,⟨⟨(R Z190 u66 66),(R u95 (R u91 Z1368 91) 95),(R u34 (R u18 Z2561 18) 34),Z3918⟩,⟨Z497,Z1770,(R u63 Z2815 63),Z3998⟩,⟨Z780,Z2011,(R Z3096 u188 188),(R Z4103 u107 107)⟩,⟨Z1023,Z2229,Z3493,Z1023⟩⟩,⟨⟨(R u65 Z239 65),Z1436,Z2655,Z3939⟩,⟨Z612,(R u98 Z1829 98),(R (R Z2910 u119 119) u128 128),(R (R Z4019 u87 87) u96 96)⟩,⟨Z816,Z2046,(R u63 Z3140 63),(R Z4121 u107 107)⟩,⟨(R u82 Z1109 82),Z2320,Z3635,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1197,(R u63 Z2396 63),Z3810⟩,⟨(R (R Z352 u79 79) u87 87),Z1545,(R Z2724 u181 181),(R Z3962 u79 79)⟩,⟨(R (R Z665 u79 79) u93 93),Z1893,Z2991,(R Z4059 u93 93)⟩,⟨(R u82 Z910 82),Z2100,(R u63 Z3239 63),Z4145⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1290 18),Z2488,(R Z3903 u96 96)⟩,⟨(R u1 Z424 1),(R u34 (R Z1729 u2 2) 34),Z2789,(R Z3981 u87 87)⟩,⟨(R Z722 u110 110),Z1958,(R u63 Z3023 63),(R Z4077 u96 96)⟩,⟨(R u18 Z974 18),Z2179,Z3318,Z4165⟩⟩,⟨⟨(R u1 Z207 1),(R u95 (R u91 Z1379 91) 95),(R Z2619 u179 179),(R Z3924 u93 93)⟩,⟨Z517,Z1791,(R u63 Z2823 63),Z4006⟩,⟨Z784,Z2020,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4108⟩,⟨Z1038,Z2240,Z3500,Z1038⟩⟩,⟨⟨Z287,Z1457,Z2679,(R Z3943 u87 87)⟩,⟨(R Z616 u108 108),(R Z1850 u108 108),(R Z2933 u185 185),(R Z4024 u87 87)⟩,⟨(R (R Z827 u79 79) u96 96),Z2053,(R Z3199 u190 190),Z4125⟩,⟨(R u82 Z1119 82),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3642,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1229 u87 87) u96 96),(R u63 Z2402 63),Z3842⟩,⟨Z387,Z1617,(R (R Z2747 u119 119) u125 125),(R Z3967 u79 79)⟩,⟨Z674,(R Z1901 u97 97),Z2997,(R Z4063 u93 93)⟩,⟨Z936,(R (R Z2116 u97 97) u107 107),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z4153⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1303 18),Z2513,Z3908⟩,⟨(R u65 Z446 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2799,(R Z3987 u96 96)⟩,⟨Z735,(R Z1983 u167 167),(R u63 Z3035 63),Z4083⟩,⟨(R u82 Z999 82),Z2190,Z3325,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1412,Z2630,(R Z3929 u107 107)⟩,⟨(R Z533 u27 27),Z1799,Z2859,Z4010⟩,⟨Z789,Z2031,(R u63 Z3126 63),Z4112⟩,⟨(R (R Z1070 u87 87) u93 93),Z2283,Z3553,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨Z308,(R (R Z1471 u31 31) u157 157),Z2690,Z3949⟩,⟨Z620,Z1867,Z2948,(R Z4029 u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2057,(R (R (R Z3224 u110 110) u125 125) u128 128),Z4130⟩,⟨Z1133,Z2332,Z3665,Z1133⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,(R Z2459 u176 176),Z3866⟩,⟨Z403,(R (R Z1629 u31 31) u160 160),Z2753,(R Z3972 u79 79)⟩,⟨Z700,(R u34 Z1910 34),Z3004,(R (R Z4068 u96 96) u107 107)⟩,⟨(R u91 Z952 91),(R u34 Z2125 34),(R u63 Z3268 63),Z4157⟩⟩,⟨⟨Z176,(R u82 Z1325 82),(R (R Z2539 u97 97) u114 114),Z3914⟩,⟨(R u65 Z452 65),Z1764,(R Z2805 u114 114),Z3994⟩,⟨(R (R Z750 u31 31) u143 143),(R (R Z2005 u111 111) u119 119),Z3087,Z4095⟩,⟨(R u82 Z1009 82),(R Z2196 u171 171),Z3427,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u91 Z1424 91),(R (R Z2645 u119 119) u123 123),Z3935⟩,⟨Z565,(R u34 Z1814 34),(R (R Z2906 u119 119) u128 128),Z4014⟩,⟨Z795,Z2042,(R u63 Z3136 63),(R Z4116 u107 107)⟩,⟨(R u18 Z1087 18),(R Z2297 u173 173),Z3602,(R u18 Z1087 18)⟩⟩,⟨⟨Z315,Z1502,(R Z2694 u114 114),Z3953⟩,⟨Z628,Z1877,(R (R Z2961 u123 123) u125 125),(R Z4033 u87 87)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2063,(R (R Z3228 u110 110) u125 125),Z4135⟩,⟨(R (R Z1154 u31 31) u151 151),Z2342,Z3706,(R (R Z1154 u31 31) u151 151)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
